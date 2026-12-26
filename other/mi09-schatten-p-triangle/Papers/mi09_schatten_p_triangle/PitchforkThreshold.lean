module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Non-Frobenius Schatten-p Triangle Constants for the Arithmetic Symmetric
Modulus: Universal Upper Bounds, Fixed-Dimension All-p Lower Bounds, Parity Monotonicity, and a
Rank-One Pitchfork Bifurcation at Dimension Three",
Hexagon 2612.01739v1 (2026), https://hexagonmath.org/2612.01739v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/mi09-schatten-p-triangle-lean/tree/2ca647b91a4c42ac19665d06b14e366490ddf1fd
-/

public import Papers.mi09_schatten_p_triangle.LowerBoundsParity

/-!
# Dimension-3 Pitchfork Bifurcation: Analytic Setup and Endpoint Bounds
-/

namespace Papers.mi09_schatten_p_triangle

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix Real

namespace MI09.Lower


/-! ## Part 4: Analytic Dimension-3 Pitchfork Bifurcation & Concrete `p = 5/4` Witness (Theorem 3E)
-/

section PitchforkBifurcation

/-- Explicit `3 × 3` balanced real rank-1 family `(wit3A1 s t, wit3A2 s t)` for Theorem 3E. -/
noncomputable def wit3Up (s t : ℝ) : Fin 3 → ℝ := ![Real.sqrt (s + t), Real.sqrt (1 - t), 0]
/-- Auxiliary def `wit3Um`. -/
noncomputable def wit3Um (s t : ℝ) : Fin 3 → ℝ := ![Real.sqrt (s + t), -Real.sqrt (1 - t), 0]
/-- Auxiliary def `wit3Vp`. -/
noncomputable def wit3Vp (s t : ℝ) : Fin 3 → ℝ := ![0, Real.sqrt (1 + t), Real.sqrt (s - t)]
/-- Auxiliary def `wit3Vm`. -/
noncomputable def wit3Vm (s t : ℝ) : Fin 3 → ℝ := ![0, Real.sqrt (1 + t), -Real.sqrt (s - t)]

/-- Auxiliary def `wit3A1`. -/
noncomputable def wit3A1 (s t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  realRank1 (wit3Up s t) (wit3Vp s t)

/-- Auxiliary def `wit3A2`. -/
noncomputable def wit3A2 (s t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  realRank1 (wit3Um s t) (wit3Vm s t)

/-- Exact numerator `N₃(p, s, t) = c₁^p + (c₁ + c₂)^p + c₂^p` of the `n = 3, m = 2` rank-1 family.
-/
noncomputable def N3Fn (p s t : ℝ) : ℝ :=
  (Real.sqrt ((s + t) * (1 + t))) ^ p +
    (Real.sqrt ((s + t) * (1 + t)) + Real.sqrt ((1 - t) * (s - t))) ^ p +
    (Real.sqrt ((1 - t) * (s - t))) ^ p

/-- Exact denominator `D₃(p, s, t) = (s + t)^p + 2^p + (s - t)^p` of the `n = 3, m = 2` rank-1
    family. -/
noncomputable def D3Fn (p s t : ℝ) : ℝ :=
  (s + t) ^ p + (2 : ℝ) ^ p + (s - t) ^ p

lemma wit3_sum_symModulus {s t : ℝ} (h1 : 0 ≤ s + t) (h2 : 0 ≤ 1 - t)
    (h3 : 0 ≤ 1 + t) (h4 : 0 ≤ s - t) :
    symModulus (wit3A1 s t) + symModulus (wit3A2 s t) =
      Matrix.diagonal (fun i : Fin 3 => ((![s + t, 2, s - t] i : ℝ) : ℂ)) := by
  have hsq1 : Real.sqrt (s + t) ^ 2 = s + t := Real.sq_sqrt h1
  have hsq2 : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt h2
  have hsq3 : Real.sqrt (1 + t) ^ 2 = 1 + t := Real.sq_sqrt h3
  have hsq4 : Real.sqrt (s - t) ^ 2 = s - t := Real.sq_sqrt h4
  have hS1 : symModulus (wit3A1 s t) =
      (1 / 2 : ℂ) • (realRank1 (wit3Vp s t) (wit3Vp s t) + realRank1 0 0 +
        realRank1 (wit3Up s t) (wit3Up s t) + realRank1 0 0) := by
    have hA : wit3A1 s t = realRank1 (wit3Up s t) (wit3Vp s t) + realRank1 0 0 := by
      ext i j; simp [wit3A1, realRank1]
    rw [hA]
    apply symModulus_orth_pair
    · simp
    · simp
    · simp [Fin.sum_univ_three, wit3Up, wit3Vp, ← sq, hsq1, hsq2, hsq3, hsq4]; ring
    · simp
  have hS2 : symModulus (wit3A2 s t) =
      (1 / 2 : ℂ) • (realRank1 (wit3Vm s t) (wit3Vm s t) + realRank1 0 0 +
        realRank1 (wit3Um s t) (wit3Um s t) + realRank1 0 0) := by
    have hA : wit3A2 s t = realRank1 (wit3Um s t) (wit3Vm s t) + realRank1 0 0 := by
      ext i j; simp [wit3A2, realRank1]
    rw [hA]
    apply symModulus_orth_pair
    · simp
    · simp
    · simp [Fin.sum_univ_three, wit3Um, wit3Vm, ← sq, hsq1, hsq2, hsq3, hsq4]; ring
    · simp
  rw [hS1, hS2]
  have hsq1C : ((Real.sqrt (s + t) : ℝ) : ℂ) ^ 2 = ((s + t : ℝ) : ℂ) := by exact_mod_cast hsq1
  have hsq2C : ((Real.sqrt (1 - t) : ℝ) : ℂ) ^ 2 = ((1 - t : ℝ) : ℂ) := by exact_mod_cast hsq2
  have hsq3C : ((Real.sqrt (1 + t) : ℝ) : ℂ) ^ 2 = ((1 + t : ℝ) : ℂ) := by exact_mod_cast hsq3
  have hsq4C : ((Real.sqrt (s - t) : ℝ) : ℂ) ^ 2 = ((s - t : ℝ) : ℂ) := by exact_mod_cast hsq4
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hhalf]
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [realRank1, wit3Up, wit3Um, wit3Vp, wit3Vm, one_div,
      Complex.ofReal_inv, Complex.ofReal_ofNat, smul_add, Fin.zero_eta,
      Fin.isValue, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Nat.succ_eq_add_one, Nat.reduceAdd, diagonal_apply_eq, cons_val_zero,
      Complex.ofReal_add, Complex.ofReal_mul, Matrix.of_apply, Pi.zero_apply, mul_zero]
    ring_nf; simp only [hsq1C]; push_cast; ring
  · simp [realRank1, wit3Up, wit3Um, wit3Vp, wit3Vm]
  · simp [realRank1, wit3Up, wit3Um, wit3Vp, wit3Vm]
  · simp [realRank1, wit3Up, wit3Um, wit3Vp, wit3Vm]
  · simp only [realRank1, wit3Up, wit3Um, wit3Vp, wit3Vm, one_div,
      Complex.ofReal_inv, Complex.ofReal_ofNat, smul_add, Fin.mk_one,
      Fin.isValue, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Nat.succ_eq_add_one, Nat.reduceAdd, diagonal_apply_eq, cons_val_one,
      cons_val_zero, Complex.ofReal_mul, Complex.ofReal_neg, Matrix.of_apply,
      Pi.zero_apply, mul_zero]
    ring_nf; simp only [hsq2C, hsq3C]; push_cast; ring
  · simp [realRank1, wit3Up, wit3Um, wit3Vp, wit3Vm]
  · simp [realRank1, wit3Up, wit3Um, wit3Vp, wit3Vm]
  · simp [realRank1, wit3Up, wit3Um, wit3Vp, wit3Vm]
  · simp only [realRank1, wit3Up, wit3Um, wit3Vp, wit3Vm, one_div,
      Complex.ofReal_inv, Complex.ofReal_ofNat, smul_add, Fin.reduceFinMk,
      Fin.isValue, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Nat.succ_eq_add_one, Nat.reduceAdd, diagonal_apply_eq, cons_val,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg, Matrix.of_apply,
      Pi.zero_apply, mul_zero]
    ring_nf; simp only [hsq4C]; push_cast; ring

lemma wit3_sum_eq {s t : ℝ} (h1 : 0 ≤ s + t) (h2 : 0 ≤ 1 - t) :
    wit3A1 s t + wit3A2 s t = Matrix.of ![
      ![0, ((2 * Real.sqrt ((s + t) * (1 + t)) : ℝ) : ℂ), 0],
      ![0, 0, ((2 * Real.sqrt ((1 - t) * (s - t)) : ℝ) : ℂ)],
      ![0, 0, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [wit3A1, wit3A2, realRank1, wit3Up, wit3Um, wit3Vp, wit3Vm]
  · simp only [wit3A1, wit3A2, realRank1, wit3Up, wit3Um, wit3Vp, wit3Vm,
      Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.add_apply,
      Nat.succ_eq_add_one, Nat.reduceAdd, of_apply, cons_val', cons_val_one,
      cons_val_zero, cons_val_fin_one]
    rw [← Complex.ofReal_add]
    apply congrArg Complex.ofReal
    rw [← Real.sqrt_mul h1]; ring
  · simp [wit3A1, wit3A2, realRank1, wit3Up, wit3Um, wit3Vp, wit3Vm]
  · simp [wit3A1, wit3A2, realRank1, wit3Up, wit3Um, wit3Vp, wit3Vm]
  · simp [wit3A1, wit3A2, realRank1, wit3Up, wit3Um, wit3Vp, wit3Vm]
  · simp only [wit3A1, wit3A2, realRank1, wit3Up, wit3Um, wit3Vp, wit3Vm,
      Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Matrix.add_apply,
      Nat.succ_eq_add_one, Nat.reduceAdd, of_apply, cons_val', cons_val,
      cons_val_fin_one, cons_val_one, cons_val_zero]
    rw [← Complex.ofReal_add]
    apply congrArg Complex.ofReal
    rw [neg_mul_neg, ← Real.sqrt_mul h2]; ring
  · simp [wit3A1, wit3A2, realRank1, wit3Up, wit3Um, wit3Vp, wit3Vm]
  · simp [wit3A1, wit3A2, realRank1, wit3Up, wit3Um, wit3Vp, wit3Vm]
  · simp [wit3A1, wit3A2, realRank1, wit3Up, wit3Um, wit3Vp, wit3Vm]

lemma wit3_symModulus_sum {s t : ℝ} (h1 : 0 ≤ s + t) (h2 : 0 ≤ 1 - t) :
    symModulus (wit3A1 s t + wit3A2 s t) =
      Matrix.diagonal (fun i : Fin 3 =>
        ((![Real.sqrt ((s + t) * (1 + t)),
            Real.sqrt ((s + t) * (1 + t)) + Real.sqrt ((1 - t) * (s - t)),
            Real.sqrt ((1 - t) * (s - t))] i : ℝ) : ℂ)) := by
  set S := wit3A1 s t + wit3A2 s t
  have hS_eq := wit3_sum_eq h1 h2
  set c1 : ℝ := Real.sqrt ((s + t) * (1 + t))
  set c2 : ℝ := Real.sqrt ((1 - t) * (s - t))
  set dR : Fin 3 → ℝ := ![0, 2 * c1, 2 * c2]
  set dL : Fin 3 → ℝ := ![2 * c1, 2 * c2, 0]
  have hdR_nn : ∀ i, 0 ≤ dR i := by
    intro i; fin_cases i <;> simp [dR, c1, c2]
  have hdL_nn : ∀ i, 0 ≤ dL i := by
    intro i; fin_cases i <;> simp [dL, c1, c2]
  have hR_sq : Matrix.diagonal (fun i => (dR i : ℂ)) * Matrix.diagonal (fun i => (dR i : ℂ)) =
      Sᴴ * S := by
    change Matrix.diagonal (fun i => (dR i : ℂ)) * Matrix.diagonal (fun i => (dR i : ℂ)) =
      (wit3A1 s t + wit3A2 s t)ᴴ * (wit3A1 s t + wit3A2 s t)
    rw [hS_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_three, Matrix.mul_apply, dR, c1, c2, map_ofNat]
  have hL_sq : Matrix.diagonal (fun i => (dL i : ℂ)) * Matrix.diagonal (fun i => (dL i : ℂ)) =
      S * Sᴴ := by
    change Matrix.diagonal (fun i => (dL i : ℂ)) * Matrix.diagonal (fun i => (dL i : ℂ)) =
      (wit3A1 s t + wit3A2 s t) * (wit3A1 s t + wit3A2 s t)ᴴ
    rw [hS_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_three, Matrix.mul_apply, dL, c1, c2, map_ofNat]
  unfold symModulus
  rw [psdSqrt_eq_of_sq (Matrix.posSemidef_conjTranspose_mul_self S)
        (diagonal_ofReal_posSemidef hdR_nn) hR_sq,
      psdSqrt_eq_of_sq (Matrix.posSemidef_self_mul_conjTranspose S)
        (diagonal_ofReal_posSemidef hdL_nn) hL_sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dR, dL, c1, c2]
  ring

lemma wit3_beats_of_N3_gt {p s t : ℝ} (hp : 0 < p)
    (h1 : 0 ≤ s + t) (h2 : 0 ≤ 1 - t) (h3 : 0 ≤ 1 + t) (h4 : 0 ≤ s - t)
    (hgt : hernandezLPPow p * D3Fn p s t < N3Fn p s t) :
    hernandezLP p * schattenP (symModulus_add_posSemidef (wit3A1 s t) (wit3A2 s t)) p <
      schattenP (symModulus_posSemidef (wit3A1 s t + wit3A2 s t)) p := by
  set hN := symModulus_posSemidef (wit3A1 s t + wit3A2 s t)
  set hD := symModulus_add_posSemidef (wit3A1 s t) (wit3A2 s t)
  have hN_val : schattenPPow hN p = N3Fn p s t := by
    rw [schattenPPow_diagonal hN (wit3_symModulus_sum h1 h2) p]
    simp [Fin.sum_univ_three, N3Fn]
  have hD_val : schattenPPow hD p = D3Fn p s t := by
    rw [schattenPPow_diagonal hD (wit3_sum_symModulus h1 h2 h3 h4) p]
    simp [Fin.sum_univ_three, D3Fn]
  have hpow : hernandezLPPow p * schattenPPow hD p < schattenPPow hN p := by
    rw [hN_val, hD_val]; exact hgt
  have hr := Real.rpow_lt_rpow
    (mul_nonneg (hernandezLP_pow_pos p).le (schattenPPow_nonneg hD p))
    hpow (one_div_pos.mpr hp)
  rw [Real.mul_rpow (hernandezLP_pow_pos p).le (schattenPPow_nonneg hD p)] at hr
  exact hr

/-- Exact closed-form pitchfork bifurcation function `g(p) = (N₃''/N₃ - D₃''/D₃)|_{t=0}`. -/
noncomputable def gPitchfork (p : ℝ) : ℝ :=
  let a : ℝ := (2 : ℝ) ^ ((1 - 1 / p) / 2)
  p * (-a ^ (p - 4) * ((2 : ℝ) ^ p + 2 * a ^ (2 * p)) *
        ((2 : ℝ) ^ p * (a ^ 2 - 1) ^ 2 + 4 * (a ^ 4 + 1) - 2 * p * (a ^ 2 + 1) ^ 2) -
      8 * a ^ (2 * p - 4) * (2 * a ^ p + (2 * a) ^ p) * (p - 1)) /
    (4 * ((2 : ℝ) ^ p + 2 * a ^ (2 * p)) * (2 * a ^ p + (2 * a) ^ p))

/-- Reduced numerator `H(p)` with `g(p) = p * H(p) / (4 * a^4 * (2 + 2^p))`. -/
noncomputable def HPitchfork (p : ℝ) : ℝ :=
  (8 * p - 16) * (2 : ℝ) ^ (-2 / p) + 8 * p * (2 : ℝ) ^ (-1 / p) - 2 * p -
    (2 * p - 1) * (2 : ℝ) ^ p - 4 * (2 : ℝ) ^ (p - 2 / p) + 4 * (2 : ℝ) ^ (p - 1 / p)

/-- Exact algebraic factorization `H(p) = A y^2 + B y + C` with `y = 2^{1 - 1/p}`, `z = 2^p`. -/
lemma H_pitchfork_eq_quad {p : ℝ} (hp : 0 < p) :
    let y : ℝ := (2 : ℝ) ^ (1 - 1 / p)
    let z : ℝ := (2 : ℝ) ^ p
    HPitchfork p = (2 * p - z - 4) * y ^ 2 + (4 * p + 2 * z) * y + (-2 * p * z - 2 * p + z) := by
  intro y z
  have hy2 : y ^ 2 = 4 * (2 : ℝ) ^ (-2 / p) := by
    simp only [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show (1 - 1 / p) * (2 : ℕ) = (2 : ℝ) + (-2 / p) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hy1 : y = 2 * (2 : ℝ) ^ (-1 / p) := by
    simp only [y]
    rw [show 1 - 1 / p = 1 + (-1 / p) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  have hzy2 : z * y ^ 2 = 4 * (2 : ℝ) ^ (p - 2 / p) := by
    rw [hy2]
    have hmul : z * (2 : ℝ) ^ (-2 / p) = (2 : ℝ) ^ (p - 2 / p) := by
      simp only [z, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    linarith
  have hzy1 : z * y = 2 * (2 : ℝ) ^ (p - 1 / p) := by
    rw [hy1]
    have hmul : z * (2 : ℝ) ^ (-1 / p) = (2 : ℝ) ^ (p - 1 / p) := by
      simp only [z, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    linarith
  have _ := hp
  unfold HPitchfork
  have h1 : (2 * p - z - 4) * y ^ 2 = (8 * p - 16) * (2 : ℝ) ^ (-2 / p) - 4 * (2 : ℝ) ^ (p - 2 /
    p) := by
    linear_combination (2 * p - 4) * hy2 - hzy2
  have h2 : (4 * p + 2 * z) * y = 8 * p * (2 : ℝ) ^ (-1 / p) + 4 * (2 : ℝ) ^ (p - 1 / p) := by
    linear_combination 4 * p * hy1 + 2 * hzy1
  rw [h1, h2]; ring

/-- Exact algebraic reduction of `gPitchfork p` to `HPitchfork p`. -/
lemma g_pitchfork_eq_H {p : ℝ} (hp : 0 < p) :
    gPitchfork p =
      p * HPitchfork p / (4 * ((2 : ℝ) ^ (1 - 1 / p)) ^ 2 * (2 + (2 : ℝ) ^ p)) := by
  unfold gPitchfork
  dsimp only
  set a : ℝ := (2 : ℝ) ^ ((1 - 1 / p) / 2)
  set y : ℝ := (2 : ℝ) ^ (1 - 1 / p)
  set z : ℝ := (2 : ℝ) ^ p
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have hy : 0 < y := Real.rpow_pos_of_pos (by norm_num) _
  have hz : 0 < z := Real.rpow_pos_of_pos (by norm_num) _
  have ha2 : a ^ 2 = y := by
    simp only [a, y, ← Real.rpow_natCast a 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; norm_num
  have ha4 : a ^ 4 = y ^ 2 := by rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, ha2]
  have ha2p : a ^ (2 * p) = z / 2 := by
    simp only [a, z, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show (1 - 1 / p) / 2 * (2 * p) = p - 1 by field_simp [hp.ne'],
        Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  have hap : 0 < a ^ p := Real.rpow_pos_of_pos ha p
  have h2a : (2 * a) ^ p = z * a ^ p := Real.mul_rpow (by norm_num) ha.le
  have hap4 : a ^ (p - 4) = a ^ p / y ^ 2 := by
    rw [Real.rpow_sub ha, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ha4]
  have ha2p4 : a ^ (2 * p - 4) = (z / 2) / y ^ 2 := by
    rw [Real.rpow_sub ha, ha2p, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ha4]
  have hH : HPitchfork p = (2 * p - z - 4) * y ^ 2 + (4 * p + 2 * z) * y + (-2 * p * z - 2 * p +
    z) :=
    H_pitchfork_eq_quad hp
  rw [hH, ha2, ha4, ha2p, h2a, hap4, ha2p4]
  have hden1 : z + 2 * (z / 2) ≠ 0 := by linarith
  have hden2 : 2 * a ^ p + z * a ^ p ≠ 0 := by positivity
  have hden3 : (2 : ℝ) + z ≠ 0 := by linarith
  have hy2_ne : y ^ 2 ≠ 0 := (sq_pos_of_pos hy).ne'
  field_simp [hden1, hden2, hden3, hy2_ne, hap.ne', hz.ne']
  ring


/-- Certified binary exp(1/2^k) table for Theorem 3E bracket proofs (k = 14 .. -1). -/
lemma exp_ge_tay2 {u : ℝ} (hu0 : 0 ≤ u) :
    1 + u + u ^ 2 / 2 ≤ Real.exp u := by
  have h := Real.sum_le_exp_of_nonneg hu0 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma exp_le_tay3_small {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 3 := by
  have h := Real.exp_bound (x := u) (n := 3) (by rw [abs_of_nonneg hu0]; linarith) (by norm_num)
  have h1 : Real.exp u - (1 + u + u ^ 2 / 2) ≤ u ^ 3 * 4 / 18 := by
    have hle := (abs_le.mp h).2
    simp [Finset.sum_range_succ, Nat.factorial, abs_of_nonneg hu0] at hle
    linarith
  have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu0 3
  linarith

lemma exp_le_quad_small {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4) :
    Real.exp u ≤ 1 + u + u ^ 2 * (3 / 4) := by
  have h := exp_le_tay3_small hu0 hu1
  have : u ^ 3 / 3 ≤ u ^ 2 / 4 := by nlinarith [sq_nonneg u]
  linarith

lemma exp_mul_lo {a b al bl c : ℝ} (hal : al ≤ Real.exp a) (hbl : bl ≤ Real.exp b)
    (_ : 0 ≤ al) (hbl0 : 0 ≤ bl) (hc : c ≤ al * bl) : c ≤ Real.exp (a + b) := by
  rw [Real.exp_add]; exact le_trans hc (mul_le_mul hal hbl hbl0 (Real.exp_pos a).le)

lemma exp_mul_hi {a b ah bh c : ℝ} (hah : Real.exp a ≤ ah) (hbh : Real.exp b ≤ bh)
    (_ : 0 ≤ bh) (hc : ah * bh ≤ c) : Real.exp (a + b) ≤ c := by
  rw [Real.exp_add]; exact le_trans (mul_le_mul hah hbh (Real.exp_pos b).le (le_trans
    (Real.exp_pos a).le hah)) hc

lemma exp_sq_lo {a al c : ℝ} (hal : al ≤ Real.exp a) (hal0 : 0 ≤ al) (hc : c ≤ al * al) :
    c ≤ Real.exp (a + a) := exp_mul_lo hal hal hal0 hal0 hc

lemma exp_sq_hi {a ah c : ℝ} (hah : Real.exp a ≤ ah) (hah0 : 0 ≤ ah) (hc : ah * ah ≤ c) :
    Real.exp (a + a) ≤ c := exp_mul_hi hah hah hah0 hc

lemma exp_tab_14_lo : (500030518509 / 500000000000 : ℝ) ≤ Real.exp (1 / 16384 : ℝ) :=
  le_trans (by norm_num) (exp_ge_tay2 (by norm_num))
lemma exp_tab_14_hi : Real.exp (1 / 16384 : ℝ) ≤ (1000061037019 / 1000000000000 : ℝ) :=
  le_trans (exp_le_tay3_small (by norm_num) (by norm_num)) (by norm_num)
lemma exp_tab_13_lo : (1000122077761 / 1000000000000 : ℝ) ≤ Real.exp (1 / 8192 : ℝ) := by
  rw [show (1 / 8192 : ℝ) = (1 / 16384 : ℝ) + (1 / 16384 : ℝ) by norm_num]
  exact exp_sq_lo exp_tab_14_lo (by norm_num) (by norm_num)
lemma exp_tab_13_hi : Real.exp (1 / 8192 : ℝ) ≤ (250030519441 / 250000000000 : ℝ) := by
  rw [show (1 / 8192 : ℝ) = (1 / 16384 : ℝ) + (1 / 16384 : ℝ) by norm_num]
  exact exp_sq_hi exp_tab_14_hi (by norm_num) (by norm_num)
lemma exp_tab_12_lo : (125030521303 / 125000000000 : ℝ) ≤ Real.exp (1 / 4096 : ℝ) := by
  rw [show (1 / 4096 : ℝ) = (1 / 8192 : ℝ) + (1 / 8192 : ℝ) by norm_num]
  exact exp_sq_lo exp_tab_13_lo (by norm_num) (by norm_num)
lemma exp_tab_12_hi : Real.exp (1 / 4096 : ℝ) ≤ (1000244170431 / 1000000000000 : ℝ) := by
  rw [show (1 / 4096 : ℝ) = (1 / 8192 : ℝ) + (1 / 8192 : ℝ) by norm_num]
  exact exp_sq_hi exp_tab_13_hi (by norm_num) (by norm_num)
lemma exp_tab_11_lo : (1000488400467 / 1000000000000 : ℝ) ≤ Real.exp (1 / 2048 : ℝ) := by
  rw [show (1 / 2048 : ℝ) = (1 / 4096 : ℝ) + (1 / 4096 : ℝ) by norm_num]
  exact exp_sq_lo exp_tab_12_lo (by norm_num) (by norm_num)
lemma exp_tab_11_hi : Real.exp (1 / 2048 : ℝ) ≤ (500244200241 / 500000000000 : ℝ) := by
  rw [show (1 / 2048 : ℝ) = (1 / 4096 : ℝ) + (1 / 4096 : ℝ) by norm_num]
  exact exp_sq_hi exp_tab_12_hi (by norm_num) (by norm_num)
lemma exp_tab_10_lo : (1000977039469 / 1000000000000 : ℝ) ≤ Real.exp (1 / 1024 : ℝ) := by
  rw [show (1 / 1024 : ℝ) = (1 / 2048 : ℝ) + (1 / 2048 : ℝ) by norm_num]
  exact exp_sq_lo exp_tab_11_lo (by norm_num) (by norm_num)
lemma exp_tab_10_hi : Real.exp (1 / 1024 : ℝ) ≤ (2001954079 / 2000000000 : ℝ) := by
  rw [show (1 / 1024 : ℝ) = (1 / 2048 : ℝ) + (1 / 2048 : ℝ) by norm_num]
  exact exp_sq_hi exp_tab_11_hi (by norm_num) (by norm_num)
lemma exp_tab_9_lo : (125244379193 / 125000000000 : ℝ) ≤ Real.exp (1 / 512 : ℝ) := by
  rw [show (1 / 512 : ℝ) = (1 / 1024 : ℝ) + (1 / 1024 : ℝ) by norm_num]
  exact exp_sq_lo exp_tab_10_lo (by norm_num) (by norm_num)
lemma exp_tab_9_hi : Real.exp (1 / 512 : ℝ) ≤ (1001955033607 / 1000000000000 : ℝ) := by
  rw [show (1 / 512 : ℝ) = (1 / 1024 : ℝ) + (1 / 1024 : ℝ) by norm_num]
  exact exp_sq_hi exp_tab_10_hi (by norm_num) (by norm_num)
lemma exp_tab_8_lo : (250978472311 / 250000000000 : ℝ) ≤ Real.exp (1 / 256 : ℝ) := by
  rw [show (1 / 256 : ℝ) = (1 / 512 : ℝ) + (1 / 512 : ℝ) by norm_num]
  exact exp_sq_lo exp_tab_9_lo (by norm_num) (by norm_num)
lemma exp_tab_8_hi : Real.exp (1 / 256 : ℝ) ≤ (1003913889371 / 1000000000000 : ℝ) := by
  rw [show (1 / 256 : ℝ) = (1 / 512 : ℝ) + (1 / 512 : ℝ) by norm_num]
  exact exp_sq_hi exp_tab_9_hi (by norm_num) (by norm_num)
lemma exp_tab_7_lo : (1007843097017 / 1000000000000 : ℝ) ≤ Real.exp (1 / 128 : ℝ) := by
  rw [show (1 / 128 : ℝ) = (1 / 256 : ℝ) + (1 / 256 : ℝ) by norm_num]
  exact exp_sq_lo exp_tab_8_lo (by norm_num) (by norm_num)
lemma exp_tab_7_hi : Real.exp (1 / 128 : ℝ) ≤ (1007843097273 / 1000000000000 : ℝ) := by
  rw [show (1 / 128 : ℝ) = (1 / 256 : ℝ) + (1 / 256 : ℝ) by norm_num]
  exact exp_sq_hi exp_tab_8_hi (by norm_num) (by norm_num)
lemma exp_tab_6_lo : (253936927051 / 250000000000 : ℝ) ≤ Real.exp (1 / 64 : ℝ) := by
  rw [show (1 / 64 : ℝ) = (1 / 128 : ℝ) + (1 / 128 : ℝ) by norm_num]
  exact exp_sq_lo exp_tab_7_lo (by norm_num) (by norm_num)
lemma exp_tab_6_hi : Real.exp (1 / 64 : ℝ) ≤ (1015747708721 / 1000000000000 : ℝ) := by
  rw [show (1 / 64 : ℝ) = (1 / 128 : ℝ) + (1 / 128 : ℝ) by norm_num]
  exact exp_sq_hi exp_tab_7_hi (by norm_num) (by norm_num)
lemma exp_tab_5_lo : (1031743406721 / 1000000000000 : ℝ) ≤ Real.exp (1 / 32 : ℝ) := by
  rw [show (1 / 32 : ℝ) = (1 / 64 : ℝ) + (1 / 64 : ℝ) by norm_num]
  exact exp_sq_lo exp_tab_6_lo (by norm_num) (by norm_num)
lemma exp_tab_5_hi : Real.exp (1 / 32 : ℝ) ≤ (257935851943 / 250000000000 : ℝ) := by
  rw [show (1 / 32 : ℝ) = (1 / 64 : ℝ) + (1 / 64 : ℝ) by norm_num]
  exact exp_sq_hi exp_tab_6_hi (by norm_num) (by norm_num)
lemma exp_tab_4_lo : (33265451791 / 31250000000 : ℝ) ≤ Real.exp (1 / 16 : ℝ) := by
  rw [show (1 / 16 : ℝ) = (1 / 32 : ℝ) + (1 / 32 : ℝ) by norm_num]
  exact exp_sq_lo exp_tab_5_lo (by norm_num) (by norm_num)
lemma exp_tab_4_hi : Real.exp (1 / 16 : ℝ) ≤ (1064494459481 / 1000000000000 : ℝ) := by
  rw [show (1 / 16 : ℝ) = (1 / 32 : ℝ) + (1 / 32 : ℝ) by norm_num]
  exact exp_sq_hi exp_tab_5_hi (by norm_num) (by norm_num)
lemma exp_tab_3_lo : (1133148449647 / 1000000000000 : ℝ) ≤ Real.exp (1 / 8 : ℝ) := by
  rw [show (1 / 8 : ℝ) = (1 / 16 : ℝ) + (1 / 16 : ℝ) by norm_num]
  exact exp_sq_lo exp_tab_4_lo (by norm_num) (by norm_num)
lemma exp_tab_3_hi : Real.exp (1 / 8 : ℝ) ≤ (566574227133 / 500000000000 : ℝ) := by
  rw [show (1 / 8 : ℝ) = (1 / 16 : ℝ) + (1 / 16 : ℝ) by norm_num]
  exact exp_sq_hi exp_tab_4_hi (by norm_num) (by norm_num)
lemma exp_tab_2_lo : (1284025408937 / 1000000000000 : ℝ) ≤ Real.exp (1 / 4 : ℝ) := by
  rw [show (1 / 4 : ℝ) = (1 / 8 : ℝ) + (1 / 8 : ℝ) by norm_num]
  exact exp_sq_lo exp_tab_3_lo (by norm_num) (by norm_num)
lemma exp_tab_2_hi : Real.exp (1 / 4 : ℝ) ≤ (642012709703 / 500000000000 : ℝ) := by
  rw [show (1 / 4 : ℝ) = (1 / 8 : ℝ) + (1 / 8 : ℝ) by norm_num]
  exact exp_sq_hi exp_tab_3_hi (by norm_num) (by norm_num)
lemma exp_tab_1_lo : (329744250159 / 200000000000 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
  rw [show (1 / 2 : ℝ) = (1 / 4 : ℝ) + (1 / 4 : ℝ) by norm_num]
  exact exp_sq_lo exp_tab_2_lo (by norm_num) (by norm_num)
lemma exp_tab_1_hi : Real.exp (1 / 2 : ℝ) ≤ (1648721277681 / 1000000000000 : ℝ) := by
  rw [show (1 / 2 : ℝ) = (1 / 4 : ℝ) + (1 / 4 : ℝ) by norm_num]
  exact exp_sq_hi exp_tab_2_hi (by norm_num) (by norm_num)
lemma exp_tab_0_lo : (2718281762823 / 1000000000000 : ℝ) ≤ Real.exp (1 / 1 : ℝ) := by
  rw [show (1 / 1 : ℝ) = (1 / 2 : ℝ) + (1 / 2 : ℝ) by norm_num]
  exact exp_sq_lo exp_tab_1_lo (by norm_num) (by norm_num)
lemma exp_tab_0_hi : Real.exp (1 / 1 : ℝ) ≤ (2718281851479 / 1000000000000 : ℝ) := by
  rw [show (1 / 1 : ℝ) = (1 / 2 : ℝ) + (1 / 2 : ℝ) by norm_num]
  exact exp_sq_hi exp_tab_1_hi (by norm_num) (by norm_num)
lemma exp_tab_m1_lo : (461815983881 / 62500000000 : ℝ) ≤ Real.exp (2 / 1 : ℝ) := by
  rw [show (2 / 1 : ℝ) = (1 / 1 : ℝ) + (1 / 1 : ℝ) by norm_num]
  exact exp_sq_lo exp_tab_0_lo (by norm_num) (by norm_num)
lemma exp_tab_m1_hi : Real.exp (2 / 1 : ℝ) ≤ (7389056224081 / 1000000000000 : ℝ) := by
  rw [show (2 / 1 : ℝ) = (1 / 1 : ℝ) + (1 / 1 : ℝ) by norm_num]
  exact exp_sq_hi exp_tab_0_hi (by norm_num) (by norm_num)

lemma exp_Llo_hi : Real.exp (693147 / 1000000 : ℝ) ≤ (99999983 / 50000000 : ℝ) := by
  have h0 : Real.exp (2033 / 64000000 : ℝ) ≤ (500015883191 / 500000000000 : ℝ) :=
    le_trans (exp_le_quad_small (by norm_num) (by norm_num)) (by norm_num)
  have h1 : Real.exp (8829 / 32000000 : ℝ) ≤ (100027594457 / 100000000000 : ℝ) := by
    rw [show (8829 / 32000000 : ℝ) = (1 / 4096 : ℝ) + (2033 / 64000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_12_hi h0 (by norm_num) (by norm_num)
  have h2 : Real.exp (12227 / 16000000 : ℝ) ≤ (62547779989 / 62500000000 : ℝ) := by
    rw [show (12227 / 16000000 : ℝ) = (1 / 2048 : ℝ) + (8829 / 32000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_11_hi h1 (by norm_num) (by norm_num)
  have h3 : Real.exp (6963 / 4000000 : ℝ) ≤ (1001742266251 / 1000000000000 : ℝ) := by
    rw [show (6963 / 4000000 : ℝ) = (1 / 1024 : ℝ) + (12227 / 16000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_10_hi h2 (by norm_num) (by norm_num)
  have h4 : Real.exp (5647 / 1000000 : ℝ) ≤ (50283148733 / 50000000000 : ℝ) := by
    rw [show (5647 / 1000000 : ℝ) = (1 / 256 : ℝ) + (6963 / 4000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_8_hi h3 (by norm_num) (by norm_num)
  have h5 : Real.exp (68147 / 1000000 : ℝ) ≤ (1070522664631 / 1000000000000 : ℝ) := by
    rw [show (68147 / 1000000 : ℝ) = (1 / 16 : ℝ) + (5647 / 1000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_4_hi h4 (by norm_num) (by norm_num)
  have h6 : Real.exp (193147 / 1000000 : ℝ) ≤ (303265275671 / 250000000000 : ℝ) := by
    rw [show (193147 / 1000000 : ℝ) = (1 / 8 : ℝ) + (68147 / 1000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_3_hi h5 (by norm_num) (by norm_num)
  have h7 : Real.exp (693147 / 1000000 : ℝ) ≤ (1999999651123 / 1000000000000 : ℝ) := by
    rw [show (693147 / 1000000 : ℝ) = (1 / 2 : ℝ) + (193147 / 1000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_1_hi h6 (by norm_num) (by norm_num)
  exact le_trans h7 (by norm_num)

lemma exp_Lhi_lo : (1250001 / 625000 : ℝ) ≤ Real.exp (173287 / 250000 : ℝ) := by
  have h0 : (64002097 / 64000000 : ℝ) ≤ Real.exp (2097 / 64000000 : ℝ) := by
    have := Real.add_one_le_exp (2097 / 64000000 : ℝ); linarith
  have h1 : (1000276944049 / 1000000000000 : ℝ) ≤ Real.exp (8861 / 32000000 : ℝ) := by
    rw [show (8861 / 32000000 : ℝ) = (1 / 4096 : ℝ) + (2097 / 64000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_12_lo h0 (by norm_num) (by norm_num) (by norm_num)
  have h2 : (40030619191 / 40000000000 : ℝ) ≤ Real.exp (12243 / 16000000 : ℝ) := by
    rw [show (12243 / 16000000 : ℝ) = (1 / 2048 : ℝ) + (8861 / 32000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_11_lo h1 (by norm_num) (by norm_num) (by norm_num)
  have h3 : (1001743267147 / 1000000000000 : ℝ) ≤ Real.exp (6967 / 4000000 : ℝ) := by
    rw [show (6967 / 4000000 : ℝ) = (1 / 1024 : ℝ) + (12243 / 16000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_10_lo h2 (by norm_num) (by norm_num) (by norm_num)
  have h4 : (201132795869 / 200000000000 : ℝ) ≤ Real.exp (353 / 62500 : ℝ) := by
    rw [show (353 / 62500 : ℝ) = (1 / 256 : ℝ) + (6967 / 4000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_8_lo h3 (by norm_num) (by norm_num) (by norm_num)
  have h5 : (1070523731931 / 1000000000000 : ℝ) ≤ Real.exp (17037 / 250000 : ℝ) := by
    rw [show (17037 / 250000 : ℝ) = (1 / 16 : ℝ) + (353 / 62500 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_4_lo h4 (by norm_num) (by norm_num) (by norm_num)
  have h6 : (1213062307147 / 1000000000000 : ℝ) ≤ Real.exp (48287 / 250000 : ℝ) := by
    rw [show (48287 / 250000 : ℝ) = (1 / 8 : ℝ) + (17037 / 250000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_3_lo h5 (by norm_num) (by norm_num) (by norm_num)
  have h7 : (2000001604331 / 1000000000000 : ℝ) ≤ Real.exp (173287 / 250000 : ℝ) := by
    rw [show (173287 / 250000 : ℝ) = (1 / 2 : ℝ) + (48287 / 250000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_1_lo h6 (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h7

lemma log_two_bounds : (693147 / 1000000 : ℝ) < Real.log 2 ∧
  Real.log 2 < (173287 / 250000 : ℝ) := by
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact lt_of_le_of_lt exp_Llo_hi (by norm_num)
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    exact lt_of_lt_of_le (by norm_num) exp_Lhi_lo

lemma two_rpow_pos_lo {e x b : ℝ} (he : 0 ≤ e) (hx : x ≤ e * (693147 / 1000000 : ℝ))
    (hb : b ≤ Real.exp x) : b ≤ (2 : ℝ) ^ e := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine le_trans hb (Real.exp_le_exp.mpr ?_)
  have hL := log_two_bounds.1
  have : e * (693147 / 1000000 : ℝ) ≤ Real.log 2 * e := by nlinarith
  linarith

lemma two_rpow_pos_hi {e x b : ℝ} (he : 0 ≤ e) (hx : e * (173287 / 250000 : ℝ) ≤ x)
    (hb : Real.exp x ≤ b) : (2 : ℝ) ^ e ≤ b := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine le_trans (Real.exp_le_exp.mpr ?_) hb
  have hL := log_two_bounds.2
  have : Real.log 2 * e ≤ e * (173287 / 250000 : ℝ) := by nlinarith
  linarith

lemma two_rpow_neg_lo {a x bh b : ℝ} (ha : 0 ≤ a) (hx : a * (173287 / 250000 : ℝ) ≤ x)
    (hbh : Real.exp x ≤ bh) (hbh0 : 0 < bh) (hb : b * bh ≤ 1) : b ≤ (2 : ℝ) ^ (-a) := by
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have h2a : (2 : ℝ) ^ a ≤ bh := two_rpow_pos_hi ha hx hbh
  have hpos : 0 < (2 : ℝ) ^ a := Real.rpow_pos_of_pos (by norm_num) a
  have hinv : bh⁻¹ ≤ ((2 : ℝ) ^ a)⁻¹ := inv_anti₀ hpos h2a
  have hb1 : b ≤ bh⁻¹ := by rw [← one_div]; exact (le_div_iff₀ hbh0).mpr hb
  exact le_trans hb1 hinv

lemma two_rpow_neg_hi {a x bl b : ℝ} (ha : 0 ≤ a) (hx : x ≤ a * (693147 / 1000000 : ℝ))
    (hbl : bl ≤ Real.exp x) (hbl0 : 0 < bl) (hb : 1 ≤ b * bl) : (2 : ℝ) ^ (-a) ≤ b := by
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have h2a : bl ≤ (2 : ℝ) ^ a := two_rpow_pos_lo ha hx hbl
  have hinv : ((2 : ℝ) ^ a)⁻¹ ≤ bl⁻¹ := inv_anti₀ hbl0 h2a
  have hb1 : bl⁻¹ ≤ b := (inv_le_iff_one_le_mul₀ hbl0).mpr (by linarith)
  exact le_trans hinv hb1

lemma H_comb_pos {p e1 e2 e3 e4 e5 b1 b2 b3 b4 b5 : ℝ}
    (h1 : e1 ≤ b1) (h2 : b2 ≤ e2) (h3 : e3 ≤ b3) (h4 : e4 ≤ b4) (h5 : b5 ≤ e5)
    (hc1 : 8 * p - 16 ≤ 0) (hc2 : 0 ≤ 8 * p) (hc3 : 0 ≤ 2 * p - 1)
    (hval : 0 < (8 * p - 16) * b1 + 8 * p * b2 - 2 * p - (2 * p - 1) * b3 - 4 * b4 + 4 * b5) :
    0 < (8 * p - 16) * e1 + 8 * p * e2 - 2 * p - (2 * p - 1) * e3 - 4 * e4 + 4 * e5 := by
  have t1 : (8 * p - 16) * b1 ≤ (8 * p - 16) * e1 := mul_le_mul_of_nonpos_left h1 hc1
  have t2 : 8 * p * b2 ≤ 8 * p * e2 := mul_le_mul_of_nonneg_left h2 hc2
  have t3 : (2 * p - 1) * e3 ≤ (2 * p - 1) * b3 := mul_le_mul_of_nonneg_left h3 hc3
  linarith

lemma H_comb_neg {p e1 e2 e3 e4 e5 b1 b2 b3 b4 b5 : ℝ}
    (h1 : b1 ≤ e1) (h2 : e2 ≤ b2) (h3 : b3 ≤ e3) (h4 : b4 ≤ e4) (h5 : e5 ≤ b5)
    (hc1 : 8 * p - 16 ≤ 0) (hc2 : 0 ≤ 8 * p) (hc3 : 0 ≤ 2 * p - 1)
    (hval : (8 * p - 16) * b1 + 8 * p * b2 - 2 * p - (2 * p - 1) * b3 - 4 * b4 + 4 * b5 < 0) :
    (8 * p - 16) * e1 + 8 * p * e2 - 2 * p - (2 * p - 1) * e3 - 4 * e4 + 4 * e5 < 0 := by
  have t1 : (8 * p - 16) * e1 ≤ (8 * p - 16) * b1 := mul_le_mul_of_nonpos_left h1 hc1
  have t2 : 8 * p * e2 ≤ 8 * p * b2 := mul_le_mul_of_nonneg_left h2 hc2
  have t3 : (2 * p - 1) * b3 ≤ (2 * p - 1) * e3 := mul_le_mul_of_nonneg_left h3 hc3
  linarith

lemma cert_14154_m2_exp : (133147719 / 50000000 : ℝ) ≤ Real.exp (4897181 / 5000000 : ℝ) := by
  have h0 : (1280006461 / 1280000000 : ℝ) ≤ Real.exp (6461 / 1280000000 : ℝ) := by
    have := Real.add_one_le_exp (6461 / 1280000000 : ℝ); linarith
  have h1 : (500033042491 / 500000000000 : ℝ) ≤ Real.exp (42293 / 640000000 : ℝ) := by
    rw [show (42293 / 640000000 : ℝ) = (1 / 16384 : ℝ) + (6461 / 1280000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_14_lo h0 (by norm_num) (by norm_num) (by norm_num)
  have h2 : (100018817081 / 100000000000 : ℝ) ≤ Real.exp (60209 / 320000000 : ℝ) := by
    rw [show (60209 / 320000000 : ℝ) = (1 / 8192 : ℝ) + (42293 / 640000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_13_lo h1 (by norm_num) (by norm_num) (by norm_num)
  have h3 : (1000432387179 / 1000000000000 : ℝ) ≤ Real.exp (69167 / 160000000 : ℝ) := by
    rw [show (69167 / 160000000 : ℝ) = (1 / 4096 : ℝ) + (60209 / 320000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_12_lo h2 (by norm_num) (by norm_num) (by norm_num)
  have h4 : (125115124853 / 125000000000 : ℝ) ≤ Real.exp (36823 / 40000000 : ℝ) := by
    rw [show (36823 / 40000000 : ℝ) = (1 / 2048 : ℝ) + (69167 / 160000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_11_lo h3 (by norm_num) (by norm_num) (by norm_num)
  have h5 : (1002877832951 / 1000000000000 : ℝ) ≤ Real.exp (28737 / 10000000 : ℝ) := by
    rw [show (28737 / 10000000 : ℝ) = (1 / 512 : ℝ) + (36823 / 40000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_9_lo h4 (by norm_num) (by norm_num) (by norm_num)
  have h6 : (1010743501091 / 1000000000000 : ℝ) ≤ Real.exp (53431 / 5000000 : ℝ) := by
    rw [show (53431 / 5000000 : ℝ) = (1 / 128 : ℝ) + (28737 / 10000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_7_lo h5 (by norm_num) (by norm_num) (by norm_num)
  have h7 : (32588373223 / 31250000000 : ℝ) ≤ Real.exp (209681 / 5000000 : ℝ) := by
    rw [show (209681 / 5000000 : ℝ) = (1 / 32 : ℝ) + (53431 / 5000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_5_lo h6 (by norm_num) (by norm_num) (by norm_num)
  have h8 : (555042282699 / 500000000000 : ℝ) ≤ Real.exp (522181 / 5000000 : ℝ) := by
    rw [show (522181 / 5000000 : ℝ) = (1 / 16 : ℝ) + (209681 / 5000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_4_lo h7 (by norm_num) (by norm_num) (by norm_num)
  have h9 : (1257890604257 / 1000000000000 : ℝ) ≤ Real.exp (1147181 / 5000000 : ℝ) := by
    rw [show (1147181 / 5000000 : ℝ) = (1 / 8 : ℝ) + (522181 / 5000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_3_lo h8 (by norm_num) (by norm_num) (by norm_num)
  have h10 : (1615163497529 / 1000000000000 : ℝ) ≤ Real.exp (2397181 / 5000000 : ℝ) := by
    rw [show (2397181 / 5000000 : ℝ) = (1 / 4 : ℝ) + (1147181 / 5000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_2_lo h9 (by norm_num) (by norm_num) (by norm_num)
  have h11 : (665738595471 / 250000000000 : ℝ) ≤ Real.exp (4897181 / 5000000 : ℝ) := by
    rw [show (4897181 / 5000000 : ℝ) = (1 / 2 : ℝ) + (2397181 / 5000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_1_lo h10 (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h11

lemma cert_14154_m1_exp : Real.exp (48971881 / 100000000 : ℝ) ≤ (163185731 / 100000000 : ℝ) := by
  have h0 : Real.exp (216009 / 6400000000 : ℝ) ≤ (1000033752261 / 1000000000000 : ℝ) :=
    le_trans (exp_le_quad_small (by norm_num) (by norm_num)) (by norm_num)
  have h1 : Real.exp (303317 / 3200000000 : ℝ) ≤ (1000094791341 / 1000000000000 : ℝ) := by
    rw [show (303317 / 3200000000 : ℝ) = (1 / 16384 : ℝ) + (216009 / 6400000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_14_hi h0 (by norm_num) (by norm_num)
  have h2 : Real.exp (346971 / 1600000000 : ℝ) ≤ (1000216880677 / 1000000000000 : ℝ) := by
    rw [show (346971 / 1600000000 : ℝ) = (1 / 8192 : ℝ) + (303317 / 3200000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_13_hi h1 (by norm_num) (by norm_num)
  have h3 : Real.exp (184399 / 400000000 : ℝ) ≤ (15632204751 / 15625000000 : ℝ) := by
    rw [show (184399 / 400000000 : ℝ) = (1 / 4096 : ℝ) + (346971 / 1600000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_12_hi h2 (by norm_num) (by norm_num)
  have h4 : Real.exp (35939 / 25000000 : ℝ) ≤ (1001438594081 / 1000000000000 : ℝ) := by
    rw [show (35939 / 25000000 : ℝ) = (1 / 1024 : ℝ) + (184399 / 400000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_10_hi h3 (by norm_num) (by norm_num)
  have h5 : Real.exp (534381 / 100000000 : ℝ) ≤ (1005358113951 / 1000000000000 : ℝ) := by
    rw [show (534381 / 100000000 : ℝ) = (1 / 256 : ℝ) + (35939 / 25000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_8_hi h4 (by norm_num) (by norm_num)
  have h6 : Real.exp (2096881 / 100000000 : ℝ) ≤ (102119020069 / 100000000000 : ℝ) := by
    rw [show (2096881 / 100000000 : ℝ) = (1 / 64 : ℝ) + (534381 / 100000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_6_hi h5 (by norm_num) (by norm_num)
  have h7 : Real.exp (5221881 / 100000000 : ℝ) ≤ (263401564411 / 250000000000 : ℝ) := by
    rw [show (5221881 / 100000000 : ℝ) = (1 / 32 : ℝ) + (2096881 / 100000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_5_hi h6 (by norm_num) (by norm_num)
  have h8 : Real.exp (11471881 / 100000000 : ℝ) ≤ (1121558023737 / 1000000000000 : ℝ) := by
    rw [show (11471881 / 100000000 : ℝ) = (1 / 16 : ℝ) + (5221881 / 100000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_4_hi h7 (by norm_num) (by norm_num)
  have h9 : Real.exp (23971881 / 100000000 : ℝ) ≤ (158861467621 / 125000000000 : ℝ) := by
    rw [show (23971881 / 100000000 : ℝ) = (1 / 8 : ℝ) + (11471881 / 100000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_3_hi h8 (by norm_num) (by norm_num)
  have h10 : Real.exp (48971881 / 100000000 : ℝ) ≤ (1631857300717 / 1000000000000 : ℝ) := by
    rw [show (48971881 / 100000000 : ℝ) = (1 / 4 : ℝ) + (23971881 / 100000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_2_hi h9 (by norm_num) (by norm_num)
  exact le_trans h10 (by norm_num)

lemma cert_14154_p_exp : Real.exp (12263521 / 12500000 : ℝ) ≤ (33341749 / 12500000 : ℝ) := by
  have h0 : Real.exp (8251 / 3200000000 : ℝ) ≤ (1000002578443 / 1000000000000 : ℝ) :=
    le_trans (exp_le_quad_small (by norm_num) (by norm_num)) (by norm_num)
  have h1 : Real.exp (99719 / 800000000 : ℝ) ≤ (500062328261 / 500000000000 : ℝ) := by
    rw [show (99719 / 800000000 : ℝ) = (1 / 8192 : ℝ) + (8251 / 3200000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_13_hi h0 (by norm_num) (by norm_num)
  have h2 : Real.exp (61293 / 100000000 : ℝ) ≤ (1000613117887 / 1000000000000 : ℝ) := by
    rw [show (61293 / 100000000 : ℝ) = (1 / 2048 : ℝ) + (99719 / 800000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_11_hi h1 (by norm_num) (by norm_num)
  have h3 : Real.exp (225959 / 50000000 : ℝ) ≤ (502264703467 / 500000000000 : ℝ) := by
    rw [show (225959 / 50000000 : ℝ) = (1 / 256 : ℝ) + (61293 / 100000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_8_hi h2 (by norm_num) (by norm_num)
  have h4 : Real.exp (77073 / 6250000 : ℝ) ≤ (1012408028787 / 1000000000000 : ℝ) := by
    rw [show (77073 / 6250000 : ℝ) = (1 / 128 : ℝ) + (225959 / 50000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_7_hi h3 (by norm_num) (by norm_num)
  have h5 : Real.exp (544771 / 12500000 : ℝ) ≤ (1044545309677 / 1000000000000 : ℝ) := by
    rw [show (544771 / 12500000 : ℝ) = (1 / 32 : ℝ) + (77073 / 6250000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_5_hi h4 (by norm_num) (by norm_num)
  have h6 : Real.exp (1326021 / 12500000 : ℝ) ≤ (1111912694829 / 1000000000000 : ℝ) := by
    rw [show (1326021 / 12500000 : ℝ) = (1 / 16 : ℝ) + (544771 / 12500000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_4_hi h5 (by norm_num) (by norm_num)
  have h7 : Real.exp (2888521 / 12500000 : ℝ) ≤ (50398486057 / 40000000000 : ℝ) := by
    rw [show (2888521 / 12500000 : ℝ) = (1 / 8 : ℝ) + (1326021 / 12500000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_3_hi h6 (by norm_num) (by norm_num)
  have h8 : Real.exp (6013521 / 12500000 : ℝ) ≤ (10111396437 / 6250000000 : ℝ) := by
    rw [show (6013521 / 12500000 : ℝ) = (1 / 4 : ℝ) + (2888521 / 12500000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_2_hi h7 (by norm_num) (by norm_num)
  have h9 : Real.exp (12263521 / 12500000 : ℝ) ≤ (66683497811 / 25000000000 : ℝ) := by
    rw [show (12263521 / 12500000 : ℝ) = (1 / 2 : ℝ) + (6013521 / 12500000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_1_hi h8 (by norm_num) (by norm_num)
  exact le_trans h9 (by norm_num)

lemma cert_14154_pm2_exp : Real.exp (164407 / 100000000 : ℝ) ≤ (100164543 / 100000000 : ℝ) := by
  have h0 : Real.exp (182899 / 3200000000 : ℝ) ≤ (250014289597 / 250000000000 : ℝ) :=
    le_trans (exp_le_quad_small (by norm_num) (by norm_num)) (by norm_num)
  have h1 : Real.exp (143381 / 800000000 : ℝ) ≤ (100017924313 / 100000000000 : ℝ) := by
    rw [show (143381 / 800000000 : ℝ) = (1 / 8192 : ℝ) + (182899 / 3200000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_13_hi h0 (by norm_num) (by norm_num)
  have h2 : Real.exp (267003 / 400000000 : ℝ) ≤ (200133546231 / 200000000000 : ℝ) := by
    rw [show (267003 / 400000000 : ℝ) = (1 / 2048 : ℝ) + (143381 / 800000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_11_hi h1 (by norm_num) (by norm_num)
  have h3 : Real.exp (164407 / 100000000 : ℝ) ≤ (200329084611 / 200000000000 : ℝ) := by
    rw [show (164407 / 100000000 : ℝ) = (1 / 1024 : ℝ) + (267003 / 400000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_10_hi h2 (by norm_num) (by norm_num)
  exact le_trans h3 (by norm_num)

lemma cert_14154_pm1_exp : (163454119 / 100000000 : ℝ) ≤ Real.exp (6142027 / 12500000 : ℝ) := by
  have h0 : (3200093287 / 3200000000 : ℝ) ≤ Real.exp (93287 / 3200000000 : ℝ) := by
    have := Real.add_one_le_exp (93287 / 3200000000 : ℝ); linarith
  have h1 : (1000151233507 / 1000000000000 : ℝ) ≤ Real.exp (60489 / 400000000 : ℝ) := by
    rw [show (60489 / 400000000 : ℝ) = (1 / 8192 : ℝ) + (93287 / 3200000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_13_lo h0 (by norm_num) (by norm_num) (by norm_num)
  have h2 : (1001128420737 / 1000000000000 : ℝ) ≤ Real.exp (225557 / 200000000 : ℝ) := by
    rw [show (225557 / 200000000 : ℝ) = (1 / 1024 : ℝ) + (60489 / 400000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_10_lo h1 (by norm_num) (by norm_num) (by norm_num)
  have h3 : (1003085660381 / 1000000000000 : ℝ) ≤ Real.exp (308091 / 100000000 : ℝ) := by
    rw [show (308091 / 100000000 : ℝ) = (1 / 512 : ℝ) + (225557 / 200000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_9_lo h2 (by norm_num) (by norm_num) (by norm_num)
  have h4 : (1007011626557 / 1000000000000 : ℝ) ≤ Real.exp (174679 / 25000000 : ℝ) := by
    rw [show (174679 / 25000000 : ℝ) = (1 / 256 : ℝ) + (308091 / 100000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_8_lo h3 (by norm_num) (by norm_num) (by norm_num)
  have h5 : (102286975181 / 100000000000 : ℝ) ≤ Real.exp (70663 / 3125000 : ℝ) := by
    rw [show (70663 / 3125000 : ℝ) = (1 / 64 : ℝ) + (174679 / 25000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_6_lo h4 (by norm_num) (by norm_num) (by norm_num)
  have h6 : (263834780591 / 250000000000 : ℝ) ≤ Real.exp (673277 / 12500000 : ℝ) := by
    rw [show (673277 / 12500000 : ℝ) = (1 / 32 : ℝ) + (70663 / 3125000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_5_lo h5 (by norm_num) (by norm_num) (by norm_num)
  have h7 : (56170132317 / 50000000000 : ℝ) ≤ Real.exp (1454527 / 12500000 : ℝ) := by
    rw [show (1454527 / 12500000 : ℝ) = (1 / 16 : ℝ) + (673277 / 12500000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_4_lo h6 (by norm_num) (by norm_num) (by norm_num)
  have h8 : (1272981967029 / 1000000000000 : ℝ) ≤ Real.exp (3017027 / 12500000 : ℝ) := by
    rw [show (3017027 / 12500000 : ℝ) = (1 / 8 : ℝ) + (1454527 / 12500000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_3_lo h7 (by norm_num) (by norm_num) (by norm_num)
  have h9 : (1634541190783 / 1000000000000 : ℝ) ≤ Real.exp (6142027 / 12500000 : ℝ) := by
    rw [show (6142027 / 12500000 : ℝ) = (1 / 4 : ℝ) + (3017027 / 12500000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_2_lo h8 (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h9

lemma H_pitchfork_pos_14154 : 0 < HPitchfork (7077 / 5000 : ℝ) := by
  unfold HPitchfork
  have h1 : (2 : ℝ) ^ (-2 / (7077 / 5000 : ℝ)) ≤ (37552277 / 100000000 : ℝ) := by
    rw [show -2 / (7077 / 5000 : ℝ) = -((10000 / 7077 : ℝ)) by norm_num]; exact two_rpow_neg_hi
      (a := (10000 / 7077 : ℝ)) (by norm_num) (by norm_num) cert_14154_m2_exp (by norm_num)
      (by norm_num)
  have h2 : (61279867 / 100000000 : ℝ) ≤ (2 : ℝ) ^ (-1 / (7077 / 5000 : ℝ)) := by
    rw [show -1 / (7077 / 5000 : ℝ) = -((5000 / 7077 : ℝ)) by norm_num]; exact two_rpow_neg_lo (a :=
      (5000 / 7077 : ℝ)) (by norm_num) (by norm_num) cert_14154_m1_exp (by norm_num) (by norm_num)
  have h3 : (2 : ℝ) ^ (7077 / 5000 : ℝ) ≤ (33341749 / 12500000 : ℝ) := two_rpow_pos_hi (e := (7077 /
    5000 : ℝ)) (by norm_num) (by norm_num) cert_14154_p_exp
  have h4 : (2 : ℝ) ^ ((7077 / 5000 : ℝ) - 2 / (7077 / 5000 : ℝ)) ≤
    (100164543 / 100000000 : ℝ) := by
    rw [show (7077 / 5000 : ℝ) - 2 / (7077 / 5000 : ℝ) =
      (83929 / 35385000 : ℝ) by norm_num]; exact two_rpow_pos_hi (e := (83929 /
      35385000 : ℝ)) (by norm_num) (by norm_num) cert_14154_pm2_exp
  have h5 : (163454119 / 100000000 : ℝ) ≤ (2 : ℝ) ^ ((7077 / 5000 : ℝ) - 1 / (7077 /
    5000 : ℝ)) := by
    rw [show (7077 / 5000 : ℝ) - 1 / (7077 / 5000 : ℝ) =
      (25083929 / 35385000 : ℝ) by norm_num]; exact two_rpow_pos_lo (e := (25083929 /
      35385000 : ℝ)) (by norm_num) (by norm_num) cert_14154_pm1_exp
  exact H_comb_pos h1 h2 h3 h4 h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)


lemma cert_14155_m2_exp : Real.exp (97936843 / 100000000 : ℝ) ≤ (266277401 / 100000000 : ℝ) := by
  have h0 : Real.exp (379827 / 6400000000 : ℝ) ≤ (1000059350611 / 1000000000000 : ℝ) :=
    le_trans (exp_le_quad_small (by norm_num) (by norm_num)) (by norm_num)
  have h1 : Real.exp (192613 / 1600000000 : ℝ) ≤ (1000120391253 / 1000000000000 : ℝ) := by
    rw [show (192613 / 1600000000 : ℝ) = (1 / 16384 : ℝ) + (379827 / 6400000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_14_hi h0 (by norm_num) (by norm_num)
  have h2 : Real.exp (291619 / 800000000 : ℝ) ≤ (25009114777 / 25000000000 : ℝ) := by
    rw [show (291619 / 800000000 : ℝ) = (1 / 4096 : ℝ) + (192613 / 1600000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_12_hi h1 (by norm_num) (by norm_num)
  have h3 : Real.exp (170561 / 200000000 : ℝ) ≤ (1000853169629 / 1000000000000 : ℝ) := by
    rw [show (170561 / 200000000 : ℝ) = (1 / 2048 : ℝ) + (291619 / 800000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_11_hi h2 (by norm_num) (by norm_num)
  have h4 : Real.exp (280593 / 100000000 : ℝ) ≤ (250702467803 / 250000000000 : ℝ) := by
    rw [show (280593 / 100000000 : ℝ) = (1 / 512 : ℝ) + (170561 / 200000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_9_hi h3 (by norm_num) (by norm_num)
  have h5 : Real.exp (1061843 / 100000000 : ℝ) ≤ (1010675006579 / 1000000000000 : ℝ) := by
    rw [show (1061843 / 100000000 : ℝ) = (1 / 128 : ℝ) + (280593 / 100000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_7_hi h4 (by norm_num) (by norm_num)
  have h6 : Real.exp (4186843 / 100000000 : ℝ) ≤ (521378637719 / 500000000000 : ℝ) := by
    rw [show (4186843 / 100000000 : ℝ) = (1 / 32 : ℝ) + (1061843 / 100000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_5_hi h5 (by norm_num) (by norm_num)
  have h7 : Real.exp (10436843 / 100000000 : ℝ) ≤ (69375583893 / 62500000000 : ℝ) := by
    rw [show (10436843 / 100000000 : ℝ) = (1 / 16 : ℝ) + (4186843 / 100000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_4_hi h6 (by norm_num) (by norm_num)
  have h8 : Real.exp (22936843 / 100000000 : ℝ) ≤ (251561074087 / 200000000000 : ℝ) := by
    rw [show (22936843 / 100000000 : ℝ) = (1 / 8 : ℝ) + (10436843 / 100000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_3_hi h7 (by norm_num) (by norm_num)
  have h9 : Real.exp (47936843 / 100000000 : ℝ) ≤ (100940879269 / 62500000000 : ℝ) := by
    rw [show (47936843 / 100000000 : ℝ) = (1 / 4 : ℝ) + (22936843 / 100000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_2_hi h8 (by norm_num) (by norm_num)
  have h10 : Real.exp (97936843 / 100000000 : ℝ) ≤ (2662774007019 / 1000000000000 : ℝ) := by
    rw [show (97936843 / 100000000 : ℝ) = (1 / 2 : ℝ) + (47936843 / 100000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_1_hi h9 (by norm_num) (by norm_num)
  exact le_trans h10 (by norm_num)

lemma cert_14155_m1_exp : (32635993 / 20000000 : ℝ) ≤ Real.exp (979367 / 2000000 : ℝ) := by
  have h0 : (128007613 / 128000000 : ℝ) ≤ Real.exp (7613 / 128000000 : ℝ) := by
    have := Real.add_one_le_exp (7613 / 128000000 : ℝ); linarith
  have h1 : (62511347599 / 62500000000 : ℝ) ≤ Real.exp (11619 / 64000000 : ℝ) := by
    rw [show (11619 / 64000000 : ℝ) = (1 / 8192 : ℝ) + (7613 / 128000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_13_lo h0 (by norm_num) (by norm_num) (by norm_num)
  have h2 : (1000425776339 / 1000000000000 : ℝ) ≤ Real.exp (6811 / 16000000 : ℝ) := by
    rw [show (6811 / 16000000 : ℝ) = (1 / 4096 : ℝ) + (11619 / 64000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_12_lo h1 (by norm_num) (by norm_num) (by norm_num)
  have h3 : (15646925497 / 15625000000 : ℝ) ≤ Real.exp (5609 / 4000000 : ℝ) := by
    rw [show (5609 / 4000000 : ℝ) = (1 / 1024 : ℝ) + (6811 / 16000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_10_lo h2 (by norm_num) (by norm_num) (by norm_num)
  have h4 : (201064522629 / 200000000000 : ℝ) ≤ Real.exp (10617 / 2000000 : ℝ) := by
    rw [show (10617 / 2000000 : ℝ) = (1 / 256 : ℝ) + (5609 / 4000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_8_lo h3 (by norm_num) (by norm_num) (by norm_num)
  have h5 : (1021154140307 / 1000000000000 : ℝ) ≤ Real.exp (41867 / 2000000 : ℝ) := by
    rw [show (41867 / 2000000 : ℝ) = (1 / 64 : ℝ) + (10617 / 2000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_6_lo h4 (by norm_num) (by norm_num) (by norm_num)
  have h6 : (1053569051507 / 1000000000000 : ℝ) ≤ Real.exp (104367 / 2000000 : ℝ) := by
    rw [show (104367 / 2000000 : ℝ) = (1 / 32 : ℝ) + (41867 / 2000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_5_lo h5 (by norm_num) (by norm_num) (by norm_num)
  have h7 : (280379603931 / 250000000000 : ℝ) ≤ Real.exp (229367 / 2000000 : ℝ) := by
    rw [show (229367 / 2000000 : ℝ) = (1 / 16 : ℝ) + (104367 / 2000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_4_lo h6 (by norm_num) (by norm_num) (by norm_num)
  have h8 : (317711713507 / 250000000000 : ℝ) ≤ Real.exp (479367 / 2000000 : ℝ) := by
    rw [show (479367 / 2000000 : ℝ) = (1 / 8 : ℝ) + (229367 / 2000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_3_lo h7 (by norm_num) (by norm_num) (by norm_num)
  have h9 : (1631799651439 / 1000000000000 : ℝ) ≤ Real.exp (979367 / 2000000 : ℝ) := by
    rw [show (979367 / 2000000 : ℝ) = (1 / 4 : ℝ) + (479367 / 2000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_2_lo h8 (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h9

lemma cert_14155_p_exp : (266752091 / 100000000 : ℝ) ≤ Real.exp (98114957 / 100000000 : ℝ) := by
  have h0 : (6400060373 / 6400000000 : ℝ) ≤ Real.exp (60373 / 6400000000 : ℝ) := by
    have := Real.add_one_le_exp (60373 / 6400000000 : ℝ); linarith
  have h1 : (8000563767 / 8000000000 : ℝ) ≤ Real.exp (225499 / 3200000000 : ℝ) := by
    rw [show (225499 / 3200000000 : ℝ) = (1 / 16384 : ℝ) + (60373 / 6400000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_14_lo h0 (by norm_num) (by norm_num) (by norm_num)
  have h2 : (500096278619 / 500000000000 : ℝ) ≤ Real.exp (154031 / 800000000 : ℝ) := by
    rw [show (154031 / 800000000 : ℝ) = (1 / 8192 : ℝ) + (225499 / 3200000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_13_lo h1 (by norm_num) (by norm_num) (by norm_num)
  have h3 : (4002724207 / 4000000000 : ℝ) ≤ Real.exp (34041 / 50000000 : ℝ) := by
    rw [show (34041 / 50000000 : ℝ) = (1 / 2048 : ℝ) + (154031 / 800000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_11_lo h2 (by norm_num) (by norm_num) (by norm_num)
  have h4 : (200919521311 / 200000000000 : ℝ) ≤ Real.exp (458707 / 100000000 : ℝ) := by
    rw [show (458707 / 100000000 : ℝ) = (1 / 256 : ℝ) + (34041 / 50000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_8_lo h3 (by norm_num) (by norm_num) (by norm_num)
  have h5 : (506238381523 / 500000000000 : ℝ) ≤ Real.exp (1239957 / 100000000 : ℝ) := by
    rw [show (1239957 / 100000000 : ℝ) = (1 / 128 : ℝ) + (458707 / 100000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_7_lo h4 (by norm_num) (by norm_num) (by norm_num)
  have h6 : (104461622473 / 100000000000 : ℝ) ≤ Real.exp (4364957 / 100000000 : ℝ) := by
    rw [show (4364957 / 100000000 : ℝ) = (1 / 32 : ℝ) + (1239957 / 100000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_5_lo h5 (by norm_num) (by norm_num) (by norm_num)
  have h7 : (1111988181243 / 1000000000000 : ℝ) ≤ Real.exp (10614957 / 100000000 : ℝ) := by
    rw [show (10614957 / 100000000 : ℝ) = (1 / 16 : ℝ) + (4364957 / 100000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_4_lo h6 (by norm_num) (by norm_num) (by norm_num)
  have h8 : (1260047683601 / 1000000000000 : ℝ) ≤ Real.exp (23114957 / 100000000 : ℝ) := by
    rw [show (23114957 / 100000000 : ℝ) = (1 / 8 : ℝ) + (10614957 / 100000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_3_lo h7 (by norm_num) (by norm_num) (by norm_num)
  have h9 : (323586648443 / 200000000000 : ℝ) ≤ Real.exp (48114957 / 100000000 : ℝ) := by
    rw [show (48114957 / 100000000 : ℝ) = (1 / 4 : ℝ) + (23114957 / 100000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_2_lo h8 (by norm_num) (by norm_num) (by norm_num)
  have h10 : (2667520918807 / 1000000000000 : ℝ) ≤ Real.exp (98114957 / 100000000 : ℝ) := by
    rw [show (98114957 / 100000000 : ℝ) = (1 / 2 : ℝ) + (48114957 / 100000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_1_lo h9 (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h10

lemma cert_14155_pm2_exp : (20035683 / 20000000 : ℝ) ≤ Real.exp (178257 / 100000000 : ℝ) := by
  have h0 : (6400080323 / 6400000000 : ℝ) ≤ Real.exp (80323 / 6400000000 : ℝ) := by
    have := Real.add_one_le_exp (80323 / 6400000000 : ℝ); linarith
  have h1 : (250018397063 / 250000000000 : ℝ) ≤ Real.exp (117737 / 1600000000 : ℝ) := by
    rw [show (117737 / 1600000000 : ℝ) = (1 / 16384 : ℝ) + (80323 / 6400000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_14_lo h0 (by norm_num) (by norm_num) (by norm_num)
  have h2 : (250079444161 / 250000000000 : ℝ) ≤ Real.exp (254181 / 800000000 : ℝ) := by
    rw [show (254181 / 800000000 : ℝ) = (1 / 4096 : ℝ) + (117737 / 1600000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_12_lo h1 (by norm_num) (by norm_num) (by norm_num)
  have h3 : (1000806332313 / 1000000000000 : ℝ) ≤ Real.exp (322403 / 400000000 : ℝ) := by
    rw [show (322403 / 400000000 : ℝ) = (1 / 2048 : ℝ) + (254181 / 800000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_11_lo h2 (by norm_num) (by norm_num) (by norm_num)
  have h4 : (2504460399 / 2500000000 : ℝ) ≤ Real.exp (178257 / 100000000 : ℝ) := by
    rw [show (178257 / 100000000 : ℝ) = (1 / 1024 : ℝ) + (322403 / 400000000 : ℝ) by norm_num]
    exact exp_mul_lo exp_tab_10_lo h3 (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h4

lemma cert_14155_pm1_exp : Real.exp (49146679 / 100000000 : ℝ) ≤ (6538849 / 4000000 : ℝ) := by
  have h0 : Real.exp (18739 / 1600000000 : ℝ) ≤ (500005855989 / 500000000000 : ℝ) :=
    le_trans (exp_le_quad_small (by norm_num) (by norm_num)) (by norm_num)
  have h1 : Real.exp (102341 / 400000000 : ℝ) ≤ (1000255885269 / 1000000000000 : ℝ) := by
    rw [show (102341 / 400000000 : ℝ) = (1 / 4096 : ℝ) + (18739 / 1600000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_12_hi h0 (by norm_num) (by norm_num)
  have h2 : Real.exp (246483 / 200000000 : ℝ) ≤ (50061658739 / 50000000000 : ℝ) := by
    rw [show (246483 / 200000000 : ℝ) = (1 / 1024 : ℝ) + (102341 / 400000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_10_hi h1 (by norm_num) (by norm_num)
  have h3 : Real.exp (159277 / 50000000 : ℝ) ≤ (501595309643 / 500000000000 : ℝ) := by
    rw [show (159277 / 50000000 : ℝ) = (1 / 512 : ℝ) + (246483 / 200000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_9_hi h2 (by norm_num) (by norm_num)
  have h4 : Real.exp (709179 / 100000000 : ℝ) ≤ (251779249097 / 250000000000 : ℝ) := by
    rw [show (709179 / 100000000 : ℝ) = (1 / 256 : ℝ) + (159277 / 50000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_8_hi h3 (by norm_num) (by norm_num)
  have h5 : Real.exp (2271679 / 100000000 : ℝ) ≤ (127872097687 / 125000000000 : ℝ) := by
    rw [show (2271679 / 100000000 : ℝ) = (1 / 64 : ℝ) + (709179 / 100000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_6_hi h4 (by norm_num) (by norm_num)
  have h6 : Real.exp (5396679 / 100000000 : ℝ) ≤ (1055449550613 / 1000000000000 : ℝ) := by
    rw [show (5396679 / 100000000 : ℝ) = (1 / 32 : ℝ) + (2271679 / 100000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_5_hi h5 (by norm_num) (by norm_num)
  have h7 : Real.exp (11646679 / 100000000 : ℝ) ≤ (112352019889 / 100000000000 : ℝ) := by
    rw [show (11646679 / 100000000 : ℝ) = (1 / 16 : ℝ) + (5396679 / 100000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_4_hi h6 (by norm_num) (by norm_num)
  have h8 : Real.exp (24146679 / 100000000 : ℝ) ≤ (1273115176709 / 1000000000000 : ℝ) := by
    rw [show (24146679 / 100000000 : ℝ) = (1 / 8 : ℝ) + (11646679 / 100000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_3_hi h7 (by norm_num) (by norm_num)
  have h9 : Real.exp (49146679 / 100000000 : ℝ) ≤ (817356124363 / 500000000000 : ℝ) := by
    rw [show (49146679 / 100000000 : ℝ) = (1 / 4 : ℝ) + (24146679 / 100000000 : ℝ) by norm_num]
    exact exp_mul_hi exp_tab_2_hi h8 (by norm_num) (by norm_num)
  exact le_trans h9 (by norm_num)

lemma H_pitchfork_neg_14155 : HPitchfork (2831 / 2000 : ℝ) < 0 := by
  unfold HPitchfork
  have h1 : (1877741 / 5000000 : ℝ) ≤ (2 : ℝ) ^ (-2 / (2831 / 2000 : ℝ)) := by
    rw [show -2 / (2831 / 2000 : ℝ) = -((4000 / 2831 : ℝ)) by norm_num]; exact two_rpow_neg_lo (a :=
      (4000 / 2831 : ℝ)) (by norm_num) (by norm_num) cert_14155_m2_exp (by norm_num) (by norm_num)
  have h2 : (2 : ℝ) ^ (-1 / (2831 / 2000 : ℝ)) ≤ (61282033 / 100000000 : ℝ) := by
    rw [show -1 / (2831 / 2000 : ℝ) = -((2000 / 2831 : ℝ)) by norm_num]; exact two_rpow_neg_hi (a :=
      (2000 / 2831 : ℝ)) (by norm_num) (by norm_num) cert_14155_m1_exp (by norm_num) (by norm_num)
  have h3 : (266752091 / 100000000 : ℝ) ≤ (2 : ℝ) ^ (2831 /
    2000 : ℝ) := two_rpow_pos_lo (e := (2831 / 2000 : ℝ)) (by norm_num)
    (by norm_num) cert_14155_p_exp
  have h4 : (20035683 / 20000000 : ℝ) ≤ (2 : ℝ) ^ ((2831 / 2000 : ℝ) - 2 / (2831 / 2000 : ℝ)) := by
    rw [show (2831 / 2000 : ℝ) - 2 / (2831 / 2000 : ℝ) =
      (14561 / 5662000 : ℝ) by norm_num]; exact two_rpow_pos_lo (e := (14561 /
      5662000 : ℝ)) (by norm_num) (by norm_num) cert_14155_pm2_exp
  have h5 : (2 : ℝ) ^ ((2831 / 2000 : ℝ) - 1 / (2831 / 2000 : ℝ)) ≤ (6538849 / 4000000 : ℝ) := by
    rw [show (2831 / 2000 : ℝ) - 1 / (2831 / 2000 : ℝ) =
      (4014561 / 5662000 : ℝ) by norm_num]; exact two_rpow_pos_hi (e := (4014561 /
      5662000 : ℝ)) (by norm_num) (by norm_num) cert_14155_pm1_exp
  exact H_comb_neg h1 h2 h3 h4 h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)


/-- Elementary strict lower bound `2 * p < 2^p` for all `p > 2`. -/
lemma two_mul_lt_two_rpow {p : ℝ} (hp : 2 < p) : 2 * p < (2 : ℝ) ^ p := by
  set f : ℝ → ℝ := fun x => Real.exp (Real.log 2 * x) - 2 * x
  have hfderiv : ∀ x, HasDerivAt f (Real.log 2 * Real.exp (Real.log 2 * x) - 2) x := by
    intro x
    have h1 : HasDerivAt (fun t => Real.log 2 * t) (Real.log 2) x := by
      simpa using (hasDerivAt_id x).const_mul (Real.log 2)
    have h2 := h1.exp
    have h3 : HasDerivAt (fun t => 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    simpa [f, mul_comm] using h2.fun_sub h3
  have hcont : ContinuousOn f (Set.Icc 2 p) :=
    fun x _ => (hfderiv x).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f _ hp hcont (fun x _ => hfderiv x)
  have hξ2 : (4 : ℝ) ≤ Real.exp (Real.log 2 * ξ) := by
    have h1 : (2 : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ ξ :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hξ.1.le
    rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    exact h1
  have hL : (693 / 1000 : ℝ) < Real.log 2 := lt_trans (by norm_num) log_two_bounds.1
  have hdpos : 0 < Real.log 2 * Real.exp (Real.log 2 * ξ) - 2 := by nlinarith
  have hf2 : f 2 = 0 := by
    simp only [f]
    rw [show Real.log 2 * 2 = ((2 : ℕ) : ℝ) * Real.log 2 by norm_num; ring,
        Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    norm_num
  have hfp_pos : 0 < f p := by
    have hdiv : 0 < (f p - f 2) / (p - 2) := by linarith
    have hsub : 0 < f p - f 2 := (div_pos_iff_of_pos_right (by linarith)).mp hdiv
    linarith
  simp only [f] at hfp_pos
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Elementary lower bound `2 * p ≤ 2^p` for all `p ≥ 2`. -/
lemma two_mul_le_two_rpow {p : ℝ} (hp : 2 ≤ p) : 2 * p ≤ (2 : ℝ) ^ p := by
  rcases eq_or_lt_of_le hp with rfl | hgt
  · norm_num
  · exact (two_mul_lt_two_rpow hgt).le

/-- **Region `p ≥ 2`:** Pure algebraic identity `+4 A H(p) = (2 A y + B)^2 + 8(z - 2p)(z + 2)(p - 1)
    > 0`
with `A = 2p - z - 4 < 0`, proving `HPitchfork p < 0` for ALL `p ≥ 2`! -/
lemma H_pitchfork_neg_of_ge_two {p : ℝ} (hp : 2 ≤ p) : HPitchfork p < 0 := by
  have hp0 : 0 < p := by linarith
  set y : ℝ := (2 : ℝ) ^ (1 - 1 / p)
  set z : ℝ := (2 : ℝ) ^ p
  set A : ℝ := 2 * p - z - 4
  set B : ℝ := 4 * p + 2 * z
  set C : ℝ := -2 * p * z - 2 * p + z
  have hH : HPitchfork p = A * y ^ 2 + B * y + C := H_pitchfork_eq_quad hp0
  have hid : 4 * A * HPitchfork p =
      (2 * A * y + B) ^ 2 + 8 * (z - 2 * p) * (z + 2) * (p - 1) := by
    rw [hH]; simp only [A, B, C]; ring
  have hz_ge : 2 * p ≤ z := two_mul_le_two_rpow hp
  have hA_neg : A < 0 := by simp only [A]; linarith
  have hprod_pos : 0 < 4 * A * HPitchfork p := by
    rw [hid]
    rcases eq_or_lt_of_le hp with rfl | hgt
    · have hz4 : z = 4 := by simp only [z]; norm_num
      have hy_lt : y < 2 := by
        simp only [y]
        have : (2 : ℝ) ^ (1 - 1 / (2 : ℝ)) < (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
        simpa using this
      have hlin : 0 < 2 * A * y + B := by
        simp only [A, B, hz4]; linarith
      have hsq : 0 < (2 * A * y + B) ^ 2 := sq_pos_of_pos hlin
      rw [hz4]; linarith
    · have hz_gt : 2 * p < z := two_mul_lt_two_rpow hgt
      have hz_pos : 0 < z := Real.rpow_pos_of_pos (by norm_num) p
      have hterm : 0 < 8 * (z - 2 * p) * (z + 2) * (p - 1) := by
        have h1 : 0 < z - 2 * p := by linarith
        have h2 : 0 < z + 2 := by linarith
        have h3 : 0 < p - 1 := by linarith
        positivity
      nlinarith [sq_nonneg (2 * A * y + B)]
  nlinarith

end PitchforkBifurcation

end MI09.Lower

end

end Papers.mi09_schatten_p_triangle
