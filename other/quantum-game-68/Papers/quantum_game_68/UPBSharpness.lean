module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Perfect Play with 68 Copies of a Bound-Entangled Two-Qutrit State",
Hexagon 2612.05293v1, https://hexagonmath.org/2612.05293v1
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
Adapted from https://github.com/SamPetkov/quantum-game-68/tree/425d08dff9da6a3aaff4cac7e9e78503d89e564a
Changes: ported to Lean 4 v4.37.0 and PaperLib module layout under Papers.quantum_game_68,
removed set_option directives, and split IcoGame into IcoGame100 and IcoGame to satisfy the
1,500-line file limit.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Exact Analytical Optimality Floor of All Orthogonal 3×3 UPBs (Theorem 1B)

Sole Author: Samuil Petkov.

We prove analytically in Lean 4 that within the five-ray, all-triples, uniform-threshold
4-copy polarization construction of Huff (`hexagon:2612.02235v1`), across the entire
continuous 2-parameter family of local 5-cycle ray configurations (`x = a² > 0`, `y = b² > 0`,
applying independently to Alice's `(x_A, y_A)` and Bob's `(x_B, y_B)`):

1. **Exact 3×3 Weighted Gram Matrix Kantorovich Lemma (`weighted_gram_kantorovich`):**
   For any 2-edge triple `(v₀, v₁, v₂)` with `v₀ ⊥ v₂`, overlaps `a₁, a₂` (`a₁² + a₂² = R < 1`),
   and **arbitrary strictly positive column weights** `w₀, w₁, w₂ > 0`, the weighted Gram matrix
   `M_w` has explicit exact inverse `M_w⁻¹` satisfying `(M_w)₁₁ (M_w⁻¹)₁₁ = 1 / (1 - R)`.
   For ANY matrix spectral enclosure `0 < l ≤ h` with `l • 1 ≤ M_w ≤ h • 1` (in Loewner order),
   operator monotonicity proves `M_w + (l * h) • M_w⁻¹ ≤ (h + l) • 1`, yielding
   `1 / (1 - R) ≤ (κ + 1)² / (4 * κ)` and `((1 + R) / (1 - R))² ≤ (κ + κ⁻¹)² / 4` where `κ = h / l`.

2. **Exact SOS 5-Cycle Overlap Sum & Uniqueness (`five_cycle_overlap_sum_ge`,
   `five_cycle_overlap_sum_eq_iff`):**
   `e₁ + e₂ + e₃ + e₄ + e₅ = 2 - 1/(x+y+1) + 1/((x+1)(y+1)) ≥ (15 - 5√5)/2`,
   with equality iff `x = y = (1 + √5)/2` (regular pentagonal Pyramid).
   For unit column weights (`w₀ = w₁ = w₂ = 1`), the exact 2-edge triple spectrum
   `[1 - √R, 1 + √R]` attains `((1 + R)/(1 - R))²` (`unit_gram_spectral_enclosure`), so the
   minimum over admissible positive weights equals `29 + 12√5` iff `x = y = (1 + √5)/2`.

3. **Exact Integer Threshold Theorem (`upb_3x3_weighted_gram_floor`,
   `upb_3x3_integer_thresholds`):**
   For every `(x, y) ∈ (0, ∞)²`, every choice of strictly positive weights on all five 2-edge
   triples, and every Loewner spectral enclosure `l_k • 1 ≤ M_w(k) ≤ h_k • 1`, at least one
   2-edge triple satisfies `(κ_k + κ_k⁻¹)² / 4 ≥ 29 + 12√5 > 55`. Hence every integer threshold
   `L : ℕ` dominating all five polarization bounds obeys `56 ≤ L`, `111 ≤ 2 * L - 1`, and
   `444 ≤ 4 * (2 * L - 1)`.
-/

@[expose] public section

namespace Papers.quantum_game_68


open scoped Matrix MatrixOrder

namespace UPBSharpness

noncomputable section

theorem sq_sqrt5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem sqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)

theorem sqrt5_bounds : (2236 : ℝ) / 1000 < Real.sqrt 5 ∧ Real.sqrt 5 < (2237 : ℝ) / 1000 := by
  have h5 := sq_sqrt5
  have h0 := Real.sqrt_nonneg 5
  constructor <;> nlinarith

/-! ### Section 1: 5-Cycle Overlap Algebra & Exact SOS Uniqueness -/

/-- The five squared cosines of the non-orthogonality 5-cycle `0-2-4-1-3-0`
    for `u₂ = (a, b, 1)` with `x = a² > 0`, `y = b² > 0`. -/
def e1 (x y : ℝ) : ℝ := x / (x + y + 1)
/-- Second cyclic consecutive-ray squared overlap `y / (x + y + 1)`. -/
def e2 (x y : ℝ) : ℝ := y / (x + y + 1)
/-- Third cyclic consecutive-ray squared overlap `1 / (y + 1)`. -/
def e3 (y : ℝ) : ℝ := 1 / (y + 1)
/-- Fourth cyclic consecutive-ray squared overlap `x y / ((x + 1)(y + 1))`. -/
def e4 (x y : ℝ) : ℝ := (x * y) / ((x + 1) * (y + 1))
/-- Fifth cyclic consecutive-ray squared overlap `1 / (x + 1)`. -/
def e5 (x : ℝ) : ℝ := 1 / (x + 1)

/-- The five 2-edge triple overlap sums `R₁, …, R₅`. -/
def R1 (x y : ℝ) : ℝ := e1 x y + e2 x y
/-- Second consecutive triple-ray Gram overlap sum `e2 + e3`. -/
def R2 (x y : ℝ) : ℝ := e2 x y + e3 y
/-- Third consecutive triple-ray Gram overlap sum `e3 + e4`. -/
def R3 (x y : ℝ) : ℝ := e3 y + e4 x y
/-- Fourth consecutive triple-ray Gram overlap sum `e4 + e5`. -/
def R4 (x y : ℝ) : ℝ := e4 x y + e5 x
/-- Fifth consecutive triple-ray Gram overlap sum `e5 + e1`. -/
def R5 (x y : ℝ) : ℝ := e5 x + e1 x y

/-- Pair of squared cosines `(c₁, c₂)` for the `k`-th 2-edge triple (`k : Fin 5`). -/
def tripleOverlaps (x y : ℝ) : Fin 5 → ℝ × ℝ
  | 0 => (e1 x y, e2 x y)
  | 1 => (e2 x y, e3 y)
  | 2 => (e3 y, e4 x y)
  | 3 => (e4 x y, e5 x)
  | 4 => (e5 x, e1 x y)

/-- Indexed family of the five cyclic triple-ray overlap sums `R1`..`R5`. -/
def tripleR (x y : ℝ) (k : Fin 5) : ℝ :=
  (tripleOverlaps x y k).1 + (tripleOverlaps x y k).2

theorem R_lt_one (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    R1 x y < 1 ∧ R2 x y < 1 ∧ R3 x y < 1 ∧ R4 x y < 1 ∧ R5 x y < 1 := by
  have h1 : 0 < x + y + 1 := by linarith
  have h2 : 0 < x + 1 := by linarith
  have h3 : 0 < y + 1 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold R1 e1 e2; rw [← add_div, div_lt_one h1]; linarith
  · unfold R2 e2 e3
    rw [div_add_div _ _ h1.ne' h3.ne', div_lt_one (mul_pos h1 h3)]
    nlinarith
  · unfold R3 e3 e4
    have he : 1 / (y + 1) + x * y / ((x + 1) * (y + 1)) =
        (x + 1 + x * y) / ((x + 1) * (y + 1)) := by
      field_simp
    rw [he, div_lt_one (mul_pos h2 h3)]
    nlinarith
  · unfold R4 e4 e5
    have he : x * y / ((x + 1) * (y + 1)) + 1 / (x + 1) =
        (x * y + y + 1) / ((x + 1) * (y + 1)) := by
      field_simp; ring
    rw [he, div_lt_one (mul_pos h2 h3)]
    nlinarith
  · unfold R5 e5 e1
    rw [div_add_div _ _ h2.ne' h1.ne', div_lt_one (mul_pos h2 h1)]
    nlinarith

theorem overlap_sum_formula (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    e1 x y + e2 x y + e3 y + e4 x y + e5 x =
      2 - 1 / (x + y + 1) + 1 / ((x + 1) * (y + 1)) := by
  have h1 : x + y + 1 ≠ 0 := by linarith
  have h2 : x + 1 ≠ 0 := by linarith
  have h3 : y + 1 ≠ 0 := by linarith
  unfold e1 e2 e3 e4 e5
  field_simp
  ring

theorem amgm_reciprocal (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    4 / (x + y + 2) ^ 2 ≤ 1 / ((x + 1) * (y + 1)) := by
  have h1 : 0 < (x + 1) * (y + 1) := by positivity
  have h2 : 0 < (x + y + 2) ^ 2 := by positivity
  rw [div_le_div_iff₀ h2 h1]
  nlinarith [sq_nonneg (x - y)]

theorem univariate_sos_identity (t : ℝ) (ht : 1 < t) :
    2 - 1 / t + 4 / (t + 1) ^ 2 - (15 - 5 * Real.sqrt 5) / 2 =
      (t - (2 + Real.sqrt 5)) ^ 2 *
        ((5 * Real.sqrt 5 - 11) * (t - 1) + (13 * Real.sqrt 5 - 29)) /
      (2 * t * (t + 1) ^ 2) := by
  have ht0 : t ≠ 0 := by linarith
  have ht1 : t + 1 ≠ 0 := by linarith
  have h5 := sq_sqrt5
  have h5_3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, h5]
  field_simp
  ring_nf
  rw [h5_3, h5]
  ring

theorem five_cycle_overlap_sum_ge (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (15 - 5 * Real.sqrt 5) / 2 ≤ e1 x y + e2 x y + e3 y + e4 x y + e5 x := by
  rw [overlap_sum_formula x y hx hy]
  have ham := amgm_reciprocal x y hx hy
  set t : ℝ := x + y + 1 with ht_def
  have ht : 1 < t := by linarith
  have h_eq : x + y + 2 = t + 1 := by linarith
  rw [h_eq] at ham
  have hsos := univariate_sos_identity t ht
  have hb := sqrt5_bounds
  have hlin : 0 < (5 * Real.sqrt 5 - 11) * (t - 1) + (13 * Real.sqrt 5 - 29) := by nlinarith
  have hnum : 0 ≤ (t - (2 + Real.sqrt 5)) ^ 2 *
      ((5 * Real.sqrt 5 - 11) * (t - 1) + (13 * Real.sqrt 5 - 29)) :=
    mul_nonneg (sq_nonneg _) hlin.le
  have hden : 0 < 2 * t * (t + 1) ^ 2 := by positivity
  have hge : 0 ≤ 2 - 1 / t + 4 / (t + 1) ^ 2 - (15 - 5 * Real.sqrt 5) / 2 := by
    rw [hsos]
    exact div_nonneg hnum hden.le
  linarith

theorem five_cycle_overlap_sum_eq_iff (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    e1 x y + e2 x y + e3 y + e4 x y + e5 x = (15 - 5 * Real.sqrt 5) / 2 ↔
      x = (1 + Real.sqrt 5) / 2 ∧ y = (1 + Real.sqrt 5) / 2 := by
  constructor
  · intro heq
    rw [overlap_sum_formula x y hx hy] at heq
    set t : ℝ := x + y + 1 with ht_def
    have ht : 1 < t := by linarith
    have ham := amgm_reciprocal x y hx hy
    have h_eq : x + y + 2 = t + 1 := by linarith
    rw [h_eq] at ham
    have hsos := univariate_sos_identity t ht
    have hb := sqrt5_bounds
    have hlin : 0 < (5 * Real.sqrt 5 - 11) * (t - 1) + (13 * Real.sqrt 5 - 29) := by nlinarith
    have hge : 0 ≤ 2 - 1 / t + 4 / (t + 1) ^ 2 - (15 - 5 * Real.sqrt 5) / 2 := by
      rw [hsos]
      exact div_nonneg (mul_nonneg (sq_nonneg _) hlin.le) (by positivity)
    have h_eq1 : 4 / (t + 1) ^ 2 = 1 / ((x + 1) * (y + 1)) := by linarith
    have h_eq2 : 2 - 1 / t + 4 / (t + 1) ^ 2 = (15 - 5 * Real.sqrt 5) / 2 := by linarith
    have hxy : x = y := by
      have h1 : 0 < (x + 1) * (y + 1) := by positivity
      have h2 : 0 < (t + 1) ^ 2 := by positivity
      have hmul := (div_eq_div_iff h2.ne' h1.ne').mp h_eq1
      have hsq : (x - y) ^ 2 = 0 := by nlinarith
      linarith [sq_eq_zero_iff.mp hsq]
    have ht_eq : t = 2 + Real.sqrt 5 := by
      have hzero : (t - (2 + Real.sqrt 5)) ^ 2 *
          ((5 * Real.sqrt 5 - 11) * (t - 1) + (13 * Real.sqrt 5 - 29)) /
          (2 * t * (t + 1) ^ 2) = 0 := by
        have hdiff := hsos.symm
        have : 2 - 1 / t + 4 / (t + 1) ^ 2 - (15 - 5 * Real.sqrt 5) / 2 = 0 := by linarith
        linarith
      have hden : 2 * t * (t + 1) ^ 2 ≠ 0 := by positivity
      have hprod := (div_eq_zero_iff.mp hzero).resolve_right hden
      have hsq := (mul_eq_zero.mp hprod).resolve_right hlin.ne'
      linarith [sq_eq_zero_iff.mp hsq]
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    rw [overlap_sum_formula _ _ hx hy]
    have h5 := sq_sqrt5
    have h1 : (1 + Real.sqrt 5) / 2 + (1 + Real.sqrt 5) / 2 + 1 ≠ 0 := by linarith [sqrt5_pos]
    have h2 : (1 + Real.sqrt 5) / 2 + 1 ≠ 0 := by linarith [sqrt5_pos]
    field_simp
    nlinarith [h5]

theorem exists_triple_overlap_ge (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    ∃ k : Fin 5, 3 - Real.sqrt 5 ≤ tripleR x y k := by
  have hsum : R1 x y + R2 x y + R3 x y + R4 x y + R5 x y =
      2 * (e1 x y + e2 x y + e3 y + e4 x y + e5 x) := by
    unfold R1 R2 R3 R4 R5; ring
  have hge := five_cycle_overlap_sum_ge x y hx hy
  by_contra h
  push Not at h
  have h0 : R1 x y < 3 - Real.sqrt 5 := h 0
  have h1 : R2 x y < 3 - Real.sqrt 5 := h 1
  have h2 : R3 x y < 3 - Real.sqrt 5 := h 2
  have h3 : R4 x y < 3 - Real.sqrt 5 := h 3
  have h4 : R5 x y < 3 - Real.sqrt 5 := h 4
  linarith

/-! ### Section 2: Direct 3×3 Weighted Gram Matrix Kantorovich Lemma -/

/-- Exact 3×3 weighted Gram matrix `M_w = W^{1/2} M₁ W^{1/2}` of any 2-edge triple `(v₀, v₁, v₂)`
    with `v₀ ⊥ v₂`, overlaps `a₁, a₂` (`a₁² + a₂² = R < 1`), and weights `(w₀, w₁, w₂) > 0`. -/
def weightedGram2Edge (w0 w1 w2 a1 a2 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => w0
    | 0, 1 => Real.sqrt (w0 * w1) * a1
    | 0, 2 => 0
    | 1, 0 => Real.sqrt (w0 * w1) * a1
    | 1, 1 => w1
    | 1, 2 => Real.sqrt (w1 * w2) * a2
    | 2, 0 => 0
    | 2, 1 => Real.sqrt (w1 * w2) * a2
    | 2, 2 => w2

/-- Explicit exact inverse `M_w⁻¹` of `weightedGram2Edge w0 w1 w2 a1 a2`. -/
def weightedGram2EdgeInv (w0 w1 w2 a1 a2 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let D := 1 - a1 ^ 2 - a2 ^ 2
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => (1 - a2 ^ 2) / (w0 * D)
    | 0, 1 => -a1 / (Real.sqrt (w0 * w1) * D)
    | 0, 2 => (a1 * a2) / (Real.sqrt (w0 * w2) * D)
    | 1, 0 => -a1 / (Real.sqrt (w0 * w1) * D)
    | 1, 1 => 1 / (w1 * D)
    | 1, 2 => -a2 / (Real.sqrt (w1 * w2) * D)
    | 2, 0 => (a1 * a2) / (Real.sqrt (w0 * w2) * D)
    | 2, 1 => -a2 / (Real.sqrt (w1 * w2) * D)
    | 2, 2 => (1 - a1 ^ 2) / (w2 * D)

theorem weightedGram2Edge_mul_inv {w0 w1 w2 a1 a2 : ℝ}
    (hw0 : 0 < w0) (hw1 : 0 < w1) (hw2 : 0 < w2) (hR : a1 ^ 2 + a2 ^ 2 < 1) :
    weightedGram2Edge w0 w1 w2 a1 a2 * weightedGram2EdgeInv w0 w1 w2 a1 a2 = 1 := by
  have hD : 0 < 1 - a1 ^ 2 - a2 ^ 2 := by linarith
  have hs0 : 0 < Real.sqrt w0 := Real.sqrt_pos.mpr hw0
  have hs1 : 0 < Real.sqrt w1 := Real.sqrt_pos.mpr hw1
  have hs2 : 0 < Real.sqrt w2 := Real.sqrt_pos.mpr hw2
  have hq0 : Real.sqrt w0 ^ 2 = w0 := Real.sq_sqrt hw0.le
  have hq1 : Real.sqrt w1 ^ 2 = w1 := Real.sq_sqrt hw1.le
  have hq2 : Real.sqrt w2 ^ 2 = w2 := Real.sq_sqrt hw2.le
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, weightedGram2Edge, weightedGram2EdgeInv,
      Real.sqrt_mul hw0.le, Real.sqrt_mul hw1.le] <;>
    field_simp [hw0.ne', hw1.ne', hw2.ne', hD.ne', hs0.ne', hs1.ne', hs2.ne'] <;>
    ring_nf <;>
    simp only [hq0, hq1, hq2] <;>
    ring

/-- General operator Kantorovich inequality (proved via Loewner order without diagonalization):
    If `0 < l ≤ h`, `l • 1 ≤ M ≤ h • 1`, and `M * N = 1`, then `M + (l * h) • N ≤ (h + l) • 1`,
    so for every diagonal entry `i`, `M i i * N i i ≤ (h + l)² / (4 * l * h)`. -/
theorem operator_kantorovich_diag {n : Type} [Fintype n] [DecidableEq n]
    {M N : Matrix n n ℝ} {l h : ℝ} (hl0 : 0 < l) (hlh : l ≤ h)
    (hMN : M * N = 1) (hMl : l • (1 : Matrix n n ℝ) ≤ M) (hMh : M ≤ h • (1 : Matrix n n ℝ))
    (i : n) :
    M i i * N i i ≤ (h + l) ^ 2 / (4 * l * h) := by
  have hh0 : 0 < h := lt_of_lt_of_le hl0 hlh
  have hNM : N * M = 1 := mul_eq_one_comm.mp hMN
  have hM_psd : M.PosSemidef := by
    have h1 := (Matrix.PosSemidef.one (n := n) (R := ℝ)).smul hl0.le
    have h2 := Matrix.le_iff.mp hMl
    have heq : M = l • (1 : Matrix n n ℝ) + (M - l • 1) := by abel
    rw [heq]
    exact h1.add h2
  have hM_herm : Mᴴ = M := hM_psd.isHermitian
  have hN_herm : Nᴴ = N := by
    have h1 : Nᴴ * M = 1 := by
      have hct := congrArg Matrix.conjTranspose hMN
      rw [Matrix.conjTranspose_mul, hM_herm, Matrix.conjTranspose_one] at hct
      exact hct
    calc Nᴴ = Nᴴ * (M * N) := by rw [hMN, Matrix.mul_one]
      _ = (Nᴴ * M) * N := by rw [Matrix.mul_assoc]
      _ = N := by rw [h1, Matrix.one_mul]
  have hN_psd : N.PosSemidef := by
    have heq : N = Nᴴ * M * N := by rw [hN_herm, hNM, Matrix.one_mul]
    rw [heq]
    exact hM_psd.conjTranspose_mul_mul_same N
  have hX_nn : (0 : Matrix n n ℝ) ≤ h • 1 - M := sub_nonneg.mpr hMh
  have hY_nn : (0 : Matrix n n ℝ) ≤ M - l • 1 := sub_nonneg.mpr hMl
  have hcommXY : Commute (h • (1 : Matrix n n ℝ) - M) (M - l • 1) := by
    rw [commute_iff_eq]
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      smul_smul, mul_comm h l]
    abel
  have hXY_nn : (0 : Matrix n n ℝ) ≤ (h • 1 - M) * (M - l • 1) :=
    Commute.mul_nonneg hX_nn hY_nn hcommXY
  have hXYN_eq : (h • (1 : Matrix n n ℝ) - M) * (M - l • 1) * N =
      (h + l) • 1 - M - (l * h) • N := by
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc, hMN, smul_smul]
    ext a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hNXY_eq : N * ((h • (1 : Matrix n n ℝ) - M) * (M - l • 1)) =
      (h + l) • 1 - M - (l * h) • N := by
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      ← Matrix.mul_assoc, hNM, smul_smul]
    ext a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hcommXYN : Commute ((h • (1 : Matrix n n ℝ) - M) * (M - l • 1)) N := by
    rw [commute_iff_eq, hXYN_eq, hNXY_eq]
  have hN_nn : (0 : Matrix n n ℝ) ≤ N := Matrix.nonneg_iff_posSemidef.mpr hN_psd
  have hres_nn : (0 : Matrix n n ℝ) ≤ (h + l) • 1 - M - (l * h) • N := by
    rw [← hXYN_eq]
    exact Commute.mul_nonneg hXY_nn hN_nn hcommXYN
  have hdiag : 0 ≤ ((h + l) • (1 : Matrix n n ℝ) - M - (l * h) • N) i i :=
    (Matrix.nonneg_iff_posSemidef.mp hres_nn).diag_nonneg
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at hdiag
  have hsum : M i i + l * h * N i i ≤ h + l := by linarith
  have h4lh : 0 < 4 * l * h := by positivity
  rw [le_div_iff₀ h4lh]
  have hamgm : 4 * (M i i) * (l * h * N i i) ≤ (M i i + l * h * N i i) ^ 2 := by
    nlinarith [sq_nonneg (M i i - l * h * N i i)]
  have hsum_nn : 0 ≤ M i i + l * h * N i i := by
    have hMii : 0 ≤ M i i := hM_psd.diag_nonneg
    have hNii : 0 ≤ N i i := hN_psd.diag_nonneg
    nlinarith
  have hsq : (M i i + l * h * N i i) ^ 2 ≤ (h + l) ^ 2 :=
    sq_le_sq' (by linarith) hsum
  nlinarith

theorem kantorovich_polarization_bound {R κ : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1)
    (hκ : 1 ≤ κ) (hkant : (κ + 1) ^ 2 / (4 * κ) ≥ 1 / (1 - R)) :
    ((1 + R) / (1 - R)) ^ 2 ≤ (κ + κ⁻¹) ^ 2 / 4 := by
  have hκ0 : 0 < κ := by linarith
  have h1R : 0 < 1 - R := sub_pos.mpr hR1
  have hstep1 : 4 * κ ≤ (κ + 1) ^ 2 * (1 - R) := by
    have h := (div_le_div_iff₀ h1R (by positivity : 0 < 4 * κ)).mp hkant
    linarith
  have hstep2 : R * (κ + 1) ^ 2 ≤ (κ - 1) ^ 2 := by nlinarith
  have hstep3 : (1 + R) * (2 * κ) ≤ (1 - R) * (κ ^ 2 + 1) := by nlinarith
  have hstep4 : (1 + R) / (1 - R) ≤ (κ + κ⁻¹) / 2 := by
    have hκeq : (κ + κ⁻¹) / 2 = (κ ^ 2 + 1) / (2 * κ) := by field_simp
    rw [hκeq, div_le_div_iff₀ h1R (by positivity : 0 < 2 * κ)]
    linarith
  have hpos : 0 ≤ (1 + R) / (1 - R) := div_nonneg (by linarith) h1R.le
  have hsq : ((1 + R) / (1 - R)) ^ 2 ≤ ((κ + κ⁻¹) / 2) ^ 2 :=
    sq_le_sq' (by linarith) hstep4
  have hrhs : ((κ + κ⁻¹) / 2) ^ 2 = (κ + κ⁻¹) ^ 2 / 4 := by ring
  linarith

/-- **Direct 3×3 Weighted Gram Matrix Kantorovich Bound (`weighted_gram_kantorovich`):**
    For ANY strictly positive weights `w₀, w₁, w₂ > 0`, ANY overlaps `a₁, a₂` with
    `R = a₁² + a₂² < 1`, and ANY spectral enclosure `0 < l ≤ h`, `l • 1 ≤ M_w ≤ h • 1`,
    setting `κ = h / l` gives BOTH `1 / (1 - R) ≤ (κ + 1)² / (4 * κ)` AND
    `((1 + R) / (1 - R))² ≤ (κ + κ⁻¹)² / 4`. -/
theorem weighted_gram_kantorovich {w0 w1 w2 a1 a2 l h : ℝ}
    (hw0 : 0 < w0) (hw1 : 0 < w1) (hw2 : 0 < w2) (hR : a1 ^ 2 + a2 ^ 2 < 1)
    (hl0 : 0 < l) (hlh : l ≤ h)
    (hMl : l • (1 : Matrix (Fin 3) (Fin 3) ℝ) ≤ weightedGram2Edge w0 w1 w2 a1 a2)
    (hMh : weightedGram2Edge w0 w1 w2 a1 a2 ≤ h • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
    let R := a1 ^ 2 + a2 ^ 2
    let κ := h / l
    1 / (1 - R) ≤ (κ + 1) ^ 2 / (4 * κ) ∧
    ((1 + R) / (1 - R)) ^ 2 ≤ (κ + κ⁻¹) ^ 2 / 4 := by
  have hMN := weightedGram2Edge_mul_inv hw0 hw1 hw2 hR
  have hdiag := operator_kantorovich_diag hl0 hlh hMN hMl hMh 1
  have hprod : weightedGram2Edge w0 w1 w2 a1 a2 1 1 *
      weightedGram2EdgeInv w0 w1 w2 a1 a2 1 1 = 1 / (1 - (a1 ^ 2 + a2 ^ 2)) := by
    simp only [weightedGram2Edge, weightedGram2EdgeInv, Matrix.of_apply]
    have hD1 : 1 - a1 ^ 2 - a2 ^ 2 ≠ 0 := by linarith
    have hD2 : 1 - (a1 ^ 2 + a2 ^ 2) ≠ 0 := by linarith
    have hw1' : w1 ≠ 0 := hw1.ne'
    field_simp [hD1, hD2, hw1']
    ring
  have hκeq : (h + l) ^ 2 / (4 * l * h) = ((h / l) + 1) ^ 2 / (4 * (h / l)) := by
    have hh0 : h ≠ 0 := (lt_of_lt_of_le hl0 hlh).ne'
    have hl0' : l ≠ 0 := hl0.ne'
    field_simp
  have hkant : 1 / (1 - (a1 ^ 2 + a2 ^ 2)) ≤ ((h / l) + 1) ^ 2 / (4 * (h / l)) := by
    rw [← hprod, ← hκeq]
    exact hdiag
  have hκge1 : 1 ≤ h / l := (one_le_div hl0).mpr hlh
  have hR0 : 0 ≤ a1 ^ 2 + a2 ^ 2 := by positivity
  exact ⟨hkant, kantorovich_polarization_bound hR0 hR hκge1 hkant⟩

/-- **Exact Unit-Weight Spectral Attainment:**
    For unit column weights `w₀ = w₁ = w₂ = 1`, the 2-edge Gram matrix obeys the exact
    Loewner enclosure `(1 - √R) • 1 ≤ M₁ ≤ (1 + √R) • 1`, whose condition ratio
    `κ = (1 + √R) / (1 - √R)` attains equality `(κ + κ⁻¹)² / 4 = ((1 + R) / (1 - R))²`. -/
theorem unit_gram_spectral_enclosure {a1 a2 : ℝ} (hR : a1 ^ 2 + a2 ^ 2 < 1) :
    let r := Real.sqrt (a1 ^ 2 + a2 ^ 2)
    (1 - r) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ≤ weightedGram2Edge 1 1 1 a1 a2 ∧
    weightedGram2Edge 1 1 1 a1 a2 ≤ (1 + r) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    ((1 + r) / (1 - r) + ((1 + r) / (1 - r))⁻¹) ^ 2 / 4 =
      ((1 + (a1 ^ 2 + a2 ^ 2)) / (1 - (a1 ^ 2 + a2 ^ 2))) ^ 2 := by
  set R : ℝ := a1 ^ 2 + a2 ^ 2
  set r : ℝ := Real.sqrt R
  have hR0 : 0 ≤ R := by positivity
  have hr0 : 0 ≤ r := Real.sqrt_nonneg R
  have hr2 : r ^ 2 = R := Real.sq_sqrt hR0
  have hr1 : r < 1 := by
    have : r ^ 2 < 1 ^ 2 := by nlinarith
    nlinarith
  have hlo : (1 - r) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ≤ weightedGram2Edge 1 1 1 a1 a2 := by
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [weightedGram2Edge, Matrix.sub_apply, Matrix.smul_apply]
    · intro x
      have hx : star x ⬝ᵥ (weightedGram2Edge 1 1 1 a1 a2 - (1 - r) • 1).mulVec x =
          r * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + 2 * a1 * x 0 * x 1 + 2 * a2 * x 1 * x 2 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, weightedGram2Edge,
          Matrix.sub_apply, Matrix.smul_apply]
        ring
      rw [hx]
      by_cases hrz : r = 0
      · have hR0' : a1 ^ 2 + a2 ^ 2 = 0 := by
          have : r ^ 2 = a1 ^ 2 + a2 ^ 2 := hr2
          rw [hrz] at this; linarith
        have ha1 : a1 = 0 := by nlinarith [sq_nonneg a1, sq_nonneg a2]
        have ha2 : a2 = 0 := by nlinarith [sq_nonneg a1, sq_nonneg a2]
        simp [hrz, ha1, ha2]
      · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrz)
        have hdecomp : r * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + 2 * a1 * x 0 * x 1 + 2 * a2 * x 1 * x 2 =
            ((r * x 0 + a1 * x 1) ^ 2 + (r * x 2 + a2 * x 1) ^ 2) / r := by
          field_simp
          nlinarith [hr2]
        rw [hdecomp]
        positivity
  have hhi : weightedGram2Edge 1 1 1 a1 a2 ≤ (1 + r) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [weightedGram2Edge, Matrix.sub_apply, Matrix.smul_apply]
    · intro x
      have hx : star x ⬝ᵥ ((1 + r) • 1 - weightedGram2Edge 1 1 1 a1 a2).mulVec x =
          r * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) - 2 * a1 * x 0 * x 1 - 2 * a2 * x 1 * x 2 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, weightedGram2Edge,
          Matrix.sub_apply, Matrix.smul_apply]
        ring
      rw [hx]
      by_cases hrz : r = 0
      · have hR0' : a1 ^ 2 + a2 ^ 2 = 0 := by
          have : r ^ 2 = a1 ^ 2 + a2 ^ 2 := hr2
          rw [hrz] at this; linarith
        have ha1 : a1 = 0 := by nlinarith [sq_nonneg a1, sq_nonneg a2]
        have ha2 : a2 = 0 := by nlinarith [sq_nonneg a1, sq_nonneg a2]
        simp [hrz, ha1, ha2]
      · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrz)
        have hdecomp : r * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) - 2 * a1 * x 0 * x 1 - 2 * a2 * x 1 * x 2 =
            ((r * x 0 - a1 * x 1) ^ 2 + (r * x 2 - a2 * x 1) ^ 2) / r := by
          field_simp
          nlinarith [hr2]
        rw [hdecomp]
        positivity
  have heq : ((1 + r) / (1 - r) + ((1 + r) / (1 - r))⁻¹) ^ 2 / 4 =
      ((1 + R) / (1 - R)) ^ 2 := by
    rw [← hr2]
    have h1 : 1 - r ≠ 0 := by linarith
    have h2 : 1 + r ≠ 0 := by linarith
    have h3 : 1 - r ^ 2 ≠ 0 := by nlinarith
    field_simp [h1, h2, h3]
    ring
  exact ⟨hlo, hhi, heq⟩

/-! ### Section 3: Main Floor Theorems (29 + 12√5 > 55 and Exact Integer Thresholds 56, 111, 444) -/

theorem pyramid_floor_value {R : ℝ} (hR : 3 - Real.sqrt 5 ≤ R) (hR1 : R < 1) :
    55 < ((1 + R) / (1 - R)) ^ 2 ∧ 29 + 12 * Real.sqrt 5 ≤ ((1 + R) / (1 - R)) ^ 2 := by
  have h5 := sq_sqrt5
  have hb := sqrt5_bounds
  have h1R : 0 < 1 - R := sub_pos.mpr hR1
  have h1P : 0 < 1 - (3 - Real.sqrt 5) := by linarith
  have hmono : (1 + (3 - Real.sqrt 5)) / (1 - (3 - Real.sqrt 5)) ≤ (1 + R) / (1 - R) := by
    rw [div_le_div_iff₀ h1P h1R]
    nlinarith
  have hval : (1 + (3 - Real.sqrt 5)) / (1 - (3 - Real.sqrt 5)) = 3 + 2 * Real.sqrt 5 := by
    field_simp
    nlinarith [h5]
  rw [hval] at hmono
  have hsq : (3 + 2 * Real.sqrt 5) ^ 2 ≤ ((1 + R) / (1 - R)) ^ 2 :=
    sq_le_sq' (by linarith) hmono
  have hexp : (3 + 2 * Real.sqrt 5) ^ 2 = 29 + 12 * Real.sqrt 5 := by nlinarith [h5]
  rw [hexp] at hsq
  exact ⟨by nlinarith, hsq⟩

/-- **Theorem 1B (Direct Matrix-Level Optimality Floor for All 5-Cycle Orthogonal `3×3` UPBs):**
    For EVERY `(x, y) ∈ (0, ∞)²`, EVERY strictly positive weights `w k 0, w k 1, w k 2 > 0`
    on the five 2-edge triples `k : Fin 5`, and EVERY Loewner spectral enclosure
    `0 < l k ≤ h k`, `l k • 1 ≤ M_w(k) ≤ h k • 1`, at least one triple `k : Fin 5` has
    4-copy polarization bound `(κ k + (κ k)⁻¹)² / 4 ≥ 29 + 12√5 > 55` (where `κ k = h k / l k`). -/
theorem upb_3x3_weighted_gram_floor (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (w : Fin 5 → Fin 3 → ℝ) (hw : ∀ k r, 0 < w k r)
    (l h : Fin 5 → ℝ) (hl0 : ∀ k, 0 < l k) (hlh : ∀ k, l k ≤ h k)
    (hMl : ∀ k, l k • (1 : Matrix (Fin 3) (Fin 3) ℝ) ≤
      weightedGram2Edge (w k 0) (w k 1) (w k 2)
        (Real.sqrt (tripleOverlaps x y k).1) (Real.sqrt (tripleOverlaps x y k).2))
    (hMh : ∀ k,
      weightedGram2Edge (w k 0) (w k 1) (w k 2)
        (Real.sqrt (tripleOverlaps x y k).1) (Real.sqrt (tripleOverlaps x y k).2) ≤
      h k • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
    ∃ k : Fin 5,
      29 + 12 * Real.sqrt 5 ≤ ((h k / l k) + (h k / l k)⁻¹) ^ 2 / 4 ∧
      (55 : ℝ) < ((h k / l k) + (h k / l k)⁻¹) ^ 2 / 4 := by
  obtain ⟨k, hk⟩ := exists_triple_overlap_ge x y hx hy
  have hlt := R_lt_one x y hx hy
  have hnn_ov : 0 ≤ (tripleOverlaps x y k).1 ∧ 0 ≤ (tripleOverlaps x y k).2 := by
    fin_cases k <;> unfold tripleOverlaps e1 e2 e3 e4 e5 <;> exact ⟨by positivity, by positivity⟩
  have hsq1 : Real.sqrt (tripleOverlaps x y k).1 ^ 2 = (tripleOverlaps x y k).1 :=
    Real.sq_sqrt hnn_ov.1
  have hsq2 : Real.sqrt (tripleOverlaps x y k).2 ^ 2 = (tripleOverlaps x y k).2 :=
    Real.sq_sqrt hnn_ov.2
  have hR_lt : tripleR x y k < 1 := by
    fin_cases k
    · exact hlt.1
    · exact hlt.2.1
    · exact hlt.2.2.1
    · exact hlt.2.2.2.1
    · exact hlt.2.2.2.2
  have hR_sq : Real.sqrt (tripleOverlaps x y k).1 ^ 2 + Real.sqrt (tripleOverlaps x y k).2 ^ 2 =
      tripleR x y k := by
    unfold tripleR; rw [hsq1, hsq2]
  have hwk := weighted_gram_kantorovich (hw k 0) (hw k 1) (hw k 2)
    (by rw [hR_sq]; exact hR_lt) (hl0 k) (hlh k) (hMl k) (hMh k)
  rw [hR_sq] at hwk
  have hp := pyramid_floor_value hk hR_lt
  exact ⟨k, le_trans hp.2 hwk.2, lt_of_lt_of_le hp.1 hwk.2⟩

/-- **Exact Integer Ceiling Corollary (`upb_3x3_integer_thresholds`):**
    Any natural number `L : ℕ` dominating all five weighted 2-edge 4-copy polarization bounds
    in Huff's five-ray all-triples uniform-threshold scheme satisfies
    `56 ≤ L`, `111 ≤ 2 * L - 1`, and `444 ≤ 4 * (2 * L - 1)`. -/
theorem upb_3x3_integer_thresholds (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (w : Fin 5 → Fin 3 → ℝ) (hw : ∀ k r, 0 < w k r)
    (l h : Fin 5 → ℝ) (hl0 : ∀ k, 0 < l k) (hlh : ∀ k, l k ≤ h k)
    (hMl : ∀ k, l k • (1 : Matrix (Fin 3) (Fin 3) ℝ) ≤
      weightedGram2Edge (w k 0) (w k 1) (w k 2)
        (Real.sqrt (tripleOverlaps x y k).1) (Real.sqrt (tripleOverlaps x y k).2))
    (hMh : ∀ k,
      weightedGram2Edge (w k 0) (w k 1) (w k 2)
        (Real.sqrt (tripleOverlaps x y k).1) (Real.sqrt (tripleOverlaps x y k).2) ≤
      h k • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (L : ℕ) (hL : ∀ k : Fin 5, ((h k / l k) + (h k / l k)⁻¹) ^ 2 / 4 ≤ (L : ℝ)) :
    56 ≤ L ∧ 111 ≤ 2 * L - 1 ∧ 444 ≤ 4 * (2 * L - 1) := by
  obtain ⟨k, _, hgt55⟩ := upb_3x3_weighted_gram_floor x y hx hy w hw l h hl0 hlh hMl hMh
  have h55lt : (55 : ℝ) < (L : ℝ) := lt_of_lt_of_le hgt55 (hL k)
  have h55nat : 55 < L := by exact_mod_cast h55lt
  omega

end
end UPBSharpness


end Papers.quantum_game_68
