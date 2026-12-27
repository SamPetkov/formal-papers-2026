module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Noise-Induced Spectral Outliers and Non-Monotonicity in SNR for High-Dimensional
Mixture Models",
Hexagon 2612.01055v1 (30 November 2026), https://hexagonmath.org/2612.01055v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/small-snr-monotonicity-lean/tree/e3628960cc343105228fad220a247d0ea617bd0f
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Real

/-!
# Noise-Induced Spectral Outliers and Non-Monotonicity in SNR for High-Dimensional Mixture Models
(Part 1)

Part 1 of 17 of the Lean 4 formalization of Hexagon `2612.01055v1`.
-/

namespace Papers.small_snr_monotonicity

@[expose] public section

open Filter Topology
open scoped BigOperators Matrix

namespace SolveAll.SmallSNRMonotonicity

/-! ## Section 1: Self-Contained Complex Numbers `Cx` -/

section ComplexNumbers

/-- Complex numbers represented explicitly by real and imaginary parts. -/
@[ext]
structure Cx where
  /-- Field `re` of `Cx`. -/
  re : ℝ
  /-- Field `im` of `Cx`. -/
  im : ℝ

namespace Cx

/-- Auxiliary definition `ofReal`. -/
def ofReal (r : ℝ) : Cx := ⟨r, 0⟩
/-- Auxiliary definition `I`. -/
def I : Cx := ⟨0, 1⟩
/-- Auxiliary definition `conj`. -/
def conj (z : Cx) : Cx := ⟨z.re, -z.im⟩
/-- Auxiliary definition `normSq`. -/
def normSq (z : Cx) : ℝ := z.re ^ 2 + z.im ^ 2
/-- Auxiliary definition `abs`. -/
noncomputable def abs (z : Cx) : ℝ := Real.sqrt (normSq z)

instance : Zero Cx := ⟨⟨0, 0⟩⟩
instance : One Cx := ⟨⟨1, 0⟩⟩
instance : Add Cx := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance : Neg Cx := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : Sub Cx := ⟨fun z w => ⟨z.re - w.re, z.im - w.im⟩⟩
instance : Mul Cx := ⟨fun z w => ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩⟩
noncomputable instance : Inv Cx := ⟨fun z => ⟨z.re / normSq z, -z.im / normSq z⟩⟩
noncomputable instance : Div Cx := ⟨fun z w => z * w⁻¹⟩

@[simp] lemma zero_re : (0 : Cx).re = 0 := rfl
@[simp] lemma zero_im : (0 : Cx).im = 0 := rfl
@[simp] lemma one_re : (1 : Cx).re = 1 := rfl
@[simp] lemma one_im : (1 : Cx).im = 0 := rfl
@[simp] lemma ofReal_re (r : ℝ) : (ofReal r).re = r := rfl
@[simp] lemma ofReal_im (r : ℝ) : (ofReal r).im = 0 := rfl
@[simp] lemma I_re : I.re = 0 := rfl
@[simp] lemma I_im : I.im = 1 := rfl
@[simp] lemma conj_re (z : Cx) : z.conj.re = z.re := rfl
@[simp] lemma conj_im (z : Cx) : z.conj.im = -z.im := rfl
@[simp] lemma add_re (z w : Cx) : (z + w).re = z.re + w.re := rfl
@[simp] lemma add_im (z w : Cx) : (z + w).im = z.im + w.im := rfl
@[simp] lemma neg_re (z : Cx) : (-z).re = -z.re := rfl
@[simp] lemma neg_im (z : Cx) : (-z).im = -z.im := rfl
@[simp] lemma sub_re (z w : Cx) : (z - w).re = z.re - w.re := rfl
@[simp] lemma sub_im (z w : Cx) : (z - w).im = z.im - w.im := rfl
@[simp] lemma mul_re (z w : Cx) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] lemma mul_im (z w : Cx) : (z * w).im = z.re * w.im + z.im * w.re := rfl
@[simp] lemma inv_re (z : Cx) : (z⁻¹).re = z.re / normSq z := rfl
@[simp] lemma inv_im (z : Cx) : (z⁻¹).im = -z.im / normSq z := rfl

lemma normSq_nonneg (z : Cx) : 0 ≤ normSq z := by unfold normSq; positivity

lemma normSq_eq_zero {z : Cx} : normSq z = 0 ↔ z = 0 := by
  constructor
  · intro h
    ext
    · simp only [zero_re];
        nlinarith [sq_nonneg z.re, sq_nonneg z.im, show z.re ^ 2 + z.im ^ 2 = 0 from h]
    · simp only [zero_im];
        nlinarith [sq_nonneg z.re, sq_nonneg z.im, show z.re ^ 2 + z.im ^ 2 = 0 from h]
  · rintro rfl; simp [normSq]

lemma normSq_pos {z : Cx} (hz : z ≠ 0) : 0 < normSq z :=
  lt_of_le_of_ne (normSq_nonneg z) (Ne.symm (mt normSq_eq_zero.mp hz))

lemma abs_nonneg (z : Cx) : 0 ≤ abs z := Real.sqrt_nonneg _

lemma abs_sq (z : Cx) : abs z ^ 2 = normSq z := Real.sq_sqrt (normSq_nonneg z)

lemma abs_pos {z : Cx} (hz : z ≠ 0) : 0 < abs z := Real.sqrt_pos.mpr (normSq_pos hz)

lemma abs_eq_zero {z : Cx} : abs z = 0 ↔ z = 0 := by
  rw [abs, Real.sqrt_eq_zero (normSq_nonneg z), normSq_eq_zero]

lemma normSq_mul (z w : Cx) : normSq (z * w) = normSq z * normSq w := by
  simp only [normSq, mul_re, mul_im]; ring

lemma abs_mul (z w : Cx) : abs (z * w) = abs z * abs w := by
  rw [abs, normSq_mul, Real.sqrt_mul (normSq_nonneg z)]; rfl

lemma abs_ofReal (r : ℝ) : abs (ofReal r) = |r| := by
  simp [abs, normSq, Real.sqrt_sq_eq_abs]

lemma abs_neg (z : Cx) : abs (-z) = abs z := by
  simp [abs, normSq]

lemma abs_conj (z : Cx) : abs z.conj = abs z := by
  simp [abs, normSq]

lemma abs_re_le (z : Cx) : |z.re| ≤ abs z := by
  rw [← Real.sqrt_sq_eq_abs, abs]
  exact Real.sqrt_le_sqrt (by unfold normSq; linarith [sq_nonneg z.im])

lemma abs_im_le (z : Cx) : |z.im| ≤ abs z := by
  rw [← Real.sqrt_sq_eq_abs, abs]
  exact Real.sqrt_le_sqrt (by unfold normSq; linarith [sq_nonneg z.re])

lemma abs_add_le (z w : Cx) : abs (z + w) ≤ abs z + abs w := by
  have h1 : normSq (z + w) ≤ (abs z + abs w) ^ 2 := by
    have hcs : z.re * w.re + z.im * w.im ≤ abs z * abs w := by
      have hsq : (z.re * w.re + z.im * w.im) ^ 2 ≤ (abs z * abs w) ^ 2 := by
        rw [mul_pow, abs_sq, abs_sq]
        unfold normSq
        nlinarith [sq_nonneg (z.re * w.im - z.im * w.re)]
      exact le_of_sq_le_sq hsq (mul_nonneg (abs_nonneg z) (abs_nonneg w))
    rw [add_sq, abs_sq, abs_sq]
    simp only [normSq, add_re, add_im]
    linarith
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (abs_nonneg z) (abs_nonneg w), h1⟩

lemma abs_sub_le (z w u : Cx) : abs (z - u) ≤ abs (z - w) + abs (w - u) := by
  have h : z - u = (z - w) + (w - u) := by ext <;> simp
  rw [h]; exact abs_add_le _ _

lemma abs_sub_rev (z w : Cx) : abs (z - w) = abs (w - z) := by
  have h : z - w = -(w - z) := by ext <;> simp
  rw [h, abs_neg]

noncomputable instance : CommRing Cx where
  add := (· + ·)
  add_assoc a b c := by ext <;> simp <;> ring
  zero := 0
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  mul := (· * ·)
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one := 1
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

noncomputable instance : Field Cx where
  exists_pair_ne := ⟨0, 1, fun h => by have := congrArg Cx.re h; norm_num at this⟩
  inv := Inv.inv
  div := Div.div
  div_eq_mul_inv _ _ := rfl
  mul_inv_cancel a ha := by
    have hpos : normSq a ≠ 0 := (normSq_pos ha).ne'
    ext
    · simp only [mul_re, inv_re, inv_im, one_re]
      have : a.re * (a.re / normSq a) - a.im * (-a.im / normSq a) =
        (a.re ^ 2 + a.im ^ 2) / normSq a := by ring
      rw [this]; unfold normSq; exact div_self hpos
    · simp only [mul_im, inv_re, inv_im, one_im]; ring
  inv_zero := by ext <;> simp [normSq]
  nnqsmul := _
  qsmul := _

@[simp] lemma ofReal_zero : ofReal 0 = 0 := rfl
@[simp] lemma ofReal_one : ofReal 1 = 1 := rfl
@[simp] lemma ofReal_add (a b : ℝ) : ofReal (a + b) = ofReal a + ofReal b := by ext <;> simp
@[simp] lemma ofReal_sub (a b : ℝ) : ofReal (a - b) = ofReal a - ofReal b := by ext <;> simp
@[simp] lemma ofReal_mul (a b : ℝ) : ofReal (a * b) = ofReal a * ofReal b := by ext <;> simp
@[simp] lemma ofReal_neg (a : ℝ) : ofReal (-a) = -ofReal a := by ext <;> simp
@[simp] lemma ofReal_div (a b : ℝ) : ofReal (a / b) = ofReal a / ofReal b := by
  by_cases hb : b = 0
  · subst hb; simp [div_eq_mul_inv]
  · rw [eq_div_iff (show ofReal b ≠ 0 by intro h; exact hb (congrArg Cx.re h))]
    rw [← ofReal_mul, div_mul_cancel₀ _ hb]

lemma abs_inv (z : Cx) : abs (z⁻¹) = (abs z)⁻¹ := by
  by_cases hz : z = 0
  · subst hz; simp [abs, normSq]
  · have h1 : abs z * abs z⁻¹ = 1 := by
      rw [← abs_mul, mul_inv_cancel₀ hz]; simp [abs, normSq]
    have hpos : abs z ≠ 0 := (abs_pos hz).ne'
    exact eq_inv_of_mul_eq_one_right h1

lemma abs_div (z w : Cx) : abs (z / w) = abs z / abs w := by
  rw [div_eq_mul_inv, abs_mul, abs_inv, div_eq_mul_inv]

lemma normSq_inv (z : Cx) : normSq (z⁻¹) = (normSq z)⁻¹ := by
  rw [← abs_sq, abs_inv, inv_pow, abs_sq]

lemma div_re (z w : Cx) : (z / w).re = (z.re * w.re + z.im * w.im) / normSq w := by
  change (z * w⁻¹).re = _
  simp only [mul_re, inv_re, inv_im]; ring

lemma div_im (z w : Cx) : (z / w).im = (z.im * w.re - z.re * w.im) / normSq w := by
  change (z * w⁻¹).im = _
  simp only [mul_im, inv_re, inv_im]; ring

lemma abs_sub_abs_le (z w : Cx) : abs z - abs w ≤ abs (z - w) := by
  have h := abs_add_le (z - w) w
  have : (z - w) + w = z := sub_add_cancel z w
  rw [this] at h; linarith

lemma ofReal_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ofReal (∑ i ∈ s, f i) = ∑ i ∈ s, ofReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma sum_re {ι : Type*} (s : Finset ι) (f : ι → Cx) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma sum_im {ι : Type*} (s : Finset ι) (f : ι → Cx) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma abs_sum_le {ι : Type*} (s : Finset ι) (f : ι → Cx) :
    abs (∑ i ∈ s, f i) ≤ ∑ i ∈ s, abs (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [abs, normSq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (abs_add_le _ _).trans (by linarith)

end Cx

end ComplexNumbers

/-! ## Section 2: Self-Contained Exponential Function `rexp` -/

section Exponential

/-- Exponential series `rexp x = ∑' n, x^n / n!`. -/
noncomputable def rexp (x : ℝ) : ℝ := ∑' n : ℕ, x ^ n / (n.factorial : ℝ)

lemma summable_exp_term_norm (x : ℝ) : Summable fun n : ℕ => ‖x ^ n / (n.factorial : ℝ)‖ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * |x|)
  have hN_ge : ∀ n ≥ N, |x| / ((n : ℝ) + 1) ≤ (1 / 2 : ℝ) := by
    intro n hn
    rw [div_le_iff₀ (by positivity)]
    have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have htail : ∀ k : ℕ, ‖x ^ (k + N) / ((k + N).factorial : ℝ)‖ ≤
      (‖x ^ N / (N.factorial : ℝ)‖) * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show k + 1 + N = (k + N) + 1 by omega, pow_succ, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      have hfac_pos : (0 : ℝ) < ((k + N).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hkn_pos : (0 : ℝ) < ((k + N : ℕ) : ℝ) + 1 := by positivity
      have hstep : ‖x ^ (k + N) * x / ((((k + N : ℕ) : ℝ) + 1) * ((k + N).factorial : ℝ))‖ =
          ‖x ^ (k + N) / ((k + N).factorial : ℝ)‖ * (|x| / (((k + N : ℕ) : ℝ) + 1)) := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_div,
          abs_of_pos hkn_pos, abs_of_pos hfac_pos]
        field_simp [hkn_pos.ne', hfac_pos.ne']
      rw [hstep, pow_succ]
      have h1 := hN_ge (k + N) (by omega)
      calc ‖x ^ (k + N) / ((k + N).factorial : ℝ)‖ * (|x| / (((k + N : ℕ) : ℝ) + 1))
          ≤ (‖x ^ N / (N.factorial : ℝ)‖ * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) := by gcongr
        _ = ‖x ^ N / (N.factorial : ℝ)‖ * ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ)) := by ring
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) htail ?_
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

lemma summable_exp_term (x : ℝ) : Summable fun n : ℕ => x ^ n / (n.factorial : ℝ) :=
  Summable.of_norm (summable_exp_term_norm x)

lemma rexp_zero : rexp 0 = 1 := by
  unfold rexp
  rw [tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

lemma rexp_add (x y : ℝ) : rexp (x + y) = rexp x * rexp y := by
  unfold rexp
  have hx := summable_exp_term_norm x
  have hy := summable_exp_term_norm y
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hx hy]
  congr 1; ext n
  rw [add_pow, div_eq_mul_inv, Finset.sum_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    (x ^ i / i.factorial) * (y ^ j / j.factorial)) n]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hch := Nat.choose_mul_factorial_mul_factorial hkn
  have hch' : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) :=
    by
    exact_mod_cast hch
  have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfnk : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcn : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  rw [← hch', ← div_eq_mul_inv]
  field_simp [hfk, hfnk, hcn]

lemma rexp_ge_one_add_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 1 + x ≤ rexp x := by
  unfold rexp
  have hsum : (∑ n ∈ Finset.range 2, x ^ n / (n.factorial : ℝ)) ≤ ∑' n, x ^ n / (n.factorial : ℝ) :=
    (summable_exp_term x).sum_le_tsum (Finset.range 2) (fun n _ => by positivity)
  simpa [Finset.sum_range_succ] using hsum

lemma rexp_pos (x : ℝ) : 0 < rexp x := by
  by_cases hx : 0 ≤ x
  · linarith [rexp_ge_one_add_of_nonneg hx]
  · push Not at hx
    have hpos : 0 < rexp (-x) := by linarith [rexp_ge_one_add_of_nonneg (show 0 ≤ -x by linarith)]
    have hmul : rexp x * rexp (-x) = 1 := by rw [← rexp_add, add_neg_cancel, rexp_zero]
    nlinarith

lemma rexp_neg (x : ℝ) : rexp (-x) = (rexp x)⁻¹ := by
  have hmul : rexp x * rexp (-x) = 1 := by rw [← rexp_add, add_neg_cancel, rexp_zero]
  exact eq_inv_of_mul_eq_one_right hmul

lemma rexp_sub (x y : ℝ) : rexp (x - y) = rexp x / rexp y := by
  rw [sub_eq_add_neg, rexp_add, rexp_neg, div_eq_mul_inv]

lemma rexp_strictMono : StrictMono rexp := by
  intro a b hab
  have h1 : 1 < rexp (b - a) := by
    have := rexp_ge_one_add_of_nonneg (show 0 ≤ b - a by linarith)
    linarith
  have h2 : rexp b = rexp a * rexp (b - a) := by rw [← rexp_add]; congr 1; ring
  nlinarith [rexp_pos a]

lemma rexp_mono : Monotone rexp := rexp_strictMono.monotone

lemma rexp_ge_pow_div_fact {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k / (k.factorial : ℝ) ≤ rexp x := by
  unfold rexp
  have h := (summable_exp_term x).sum_le_tsum {k} (fun n _ => by positivity)
  simpa using h

lemma rexp_tail_bound {h : ℝ} (hh : |h| ≤ 1) : |rexp h - 1 - h| ≤ h ^ 2 := by
  have hsum := summable_exp_term h
  have hsplit := hsum.sum_add_tsum_nat_add 2
  have h01 : ∑ i ∈ Finset.range 2, h ^ i / (i.factorial : ℝ) = 1 + h := by
    simp [Finset.sum_range_succ]
  have heq : rexp h - 1 - h = ∑' k : ℕ, h ^ (k + 2) / ((k + 2).factorial : ℝ) := by
    unfold rexp; linarith
  rw [heq]
  have hsumm_tail_norm : Summable fun k : ℕ => ‖h ^ (k + 2) / ((k + 2).factorial : ℝ)‖ :=
    (summable_nat_add_iff 2).mpr (summable_exp_term_norm h)
  have hbound : ∀ k : ℕ, ‖h ^ (k + 2) / ((k + 2).factorial : ℝ)‖ ≤ h ^ 2 * (1 / 2 : ℝ) ^ (k + 1) :=
    by
    intro k
    rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    have hpow_le : |h| ^ (k + 2) ≤ h ^ 2 := by
      rw [pow_add, sq_abs]
      have hk : |h| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg h) hh
      nlinarith [sq_nonneg h]
    have hfac_ge_nat : ∀ j : ℕ, 2 ^ (j + 1) ≤ (j + 2).factorial := by
      intro j
      induction j with
      | zero => norm_num
      | succ m ihm =>
        rw [show m + 1 + 2 = (m + 2) + 1 by omega, Nat.factorial_succ, pow_succ]
        have : 2 ≤ m + 3 := by omega
        nlinarith
    have hfac_ge : (2 : ℝ) ^ (k + 1) ≤ ((k + 2).factorial : ℝ) := by
      exact_mod_cast hfac_ge_nat k
    calc |h| ^ (k + 2) / ((k + 2).factorial : ℝ)
        ≤ h ^ 2 / (2 : ℝ) ^ (k + 1) := by
          exact div_le_div₀ (sq_nonneg h) hpow_le (by positivity) hfac_ge
      _ = h ^ 2 * (1 / 2 : ℝ) ^ (k + 1) := by
          rw [one_div, inv_pow, div_eq_mul_inv]
  have hgeom : Summable fun k : ℕ => h ^ 2 * (1 / 2 : ℝ) ^ (k + 1) := by
    have : (fun k : ℕ => h ^ 2 * (1 / 2 : ℝ) ^ (k + 1)) =
        fun k : ℕ => (h ^ 2 / 2) * (1 / 2 : ℝ) ^ k := by
      ext k; rw [pow_succ]; ring
    rw [this]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hnorm_le : |∑' k : ℕ, h ^ (k + 2) / ((k + 2).factorial : ℝ)| ≤
      ∑' k : ℕ, h ^ 2 * (1 / 2 : ℝ) ^ (k + 1) := by
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hsumm_tail_norm).trans
      (Summable.tsum_le_tsum hbound hsumm_tail_norm hgeom)
  have hgeom_val : ∑' k : ℕ, h ^ 2 * (1 / 2 : ℝ) ^ (k + 1) = h ^ 2 := by
    have : (fun k : ℕ => h ^ 2 * (1 / 2 : ℝ) ^ (k + 1)) =
        fun k : ℕ => (h ^ 2 / 2) * (1 / 2 : ℝ) ^ k := by
      ext k; rw [pow_succ]; ring
    rw [this, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  linarith

lemma hasDerivAt_rexp (x : ℝ) : HasDerivAt rexp (rexp x) x := by
  rw [hasDerivAt_iff_tendsto]
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  refine ⟨min 1 (ε / (rexp x + 1)), lt_min zero_lt_one (by
    positivity [rexp_pos x]), fun y hlt => ?_⟩
  rw [Real.dist_eq] at hlt ⊢
  rw [sub_zero]
  by_cases hy : y = x
  · subst hy; simpa using hε
  set h := y - x
  have hne : h ≠ 0 := sub_ne_zero.mpr hy
  have hh1 : |h| ≤ 1 := (hlt.trans_le (min_le_left _ _)).le
  have hhe : |h| < ε / (rexp x + 1) := hlt.trans_le (min_le_right _ _)
  have hdiff : rexp y - rexp x - h * rexp x = rexp x * (rexp h - 1 - h) := by
    have : y = x + h := by dsimp only [h]; ring
    rw [this, rexp_add]; ring
  rw [abs_of_nonneg (by positivity)]
  have hrew : ‖y - x‖⁻¹ * ‖rexp y - rexp x - (y - x) • rexp x‖ =
      |h|⁻¹ * (rexp x * |rexp h - 1 - h|) := by
    simp only [smul_eq_mul, Real.norm_eq_abs]
    change |h|⁻¹ * |rexp y - rexp x - h * rexp x| = |h|⁻¹ * (rexp x * |rexp h - 1 - h|)
    rw [hdiff, abs_mul, abs_of_pos (rexp_pos x)]
  rw [hrew]
  have h1 : |h|⁻¹ * |rexp h - 1 - h| ≤ |h| := by
    rw [← div_eq_inv_mul, div_le_iff₀ (abs_pos.mpr hne)]
    calc |rexp h - 1 - h| ≤ h ^ 2 := rexp_tail_bound hh1
      _ = |h| * |h| := by rw [← sq, sq_abs]
  calc |h|⁻¹ * (rexp x * |rexp h - 1 - h|) = rexp x * (|h|⁻¹ * |rexp h - 1 - h|) := by ring
    _ ≤ rexp x * |h| := mul_le_mul_of_nonneg_left h1 (rexp_pos x).le
    _ < rexp x * (ε / (rexp x + 1)) := mul_lt_mul_of_pos_left hhe (rexp_pos x)
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith [rexp_pos x])]
        nlinarith [rexp_pos x]

lemma continuous_rexp : Continuous rexp :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_rexp x).continuousAt

lemma tendsto_rexp_atTop : Tendsto rexp atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  refine ⟨max 0 M, fun x hx => ?_⟩
  have hx0 : 0 ≤ x := (le_max_left 0 M).trans hx
  linarith [rexp_ge_one_add_of_nonneg hx0, le_max_right 0 M]

lemma tendsto_rexp_atBot : Tendsto rexp atBot (𝓝 0) := by
  have h : rexp = fun x => (rexp (-x))⁻¹ := by ext x; rw [rexp_neg, inv_inv]
  rw [h]
  exact tendsto_inv_atTop_zero.comp (tendsto_rexp_atTop.comp tendsto_neg_atBot_atTop)

/-- Alternating-series upper bound `rexp (-u) ≤ 1 - u + u^2 / 2` for `0 ≤ u ≤ 1`. -/
lemma rexp_neg_le_quad {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    rexp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  have hsum := summable_exp_term (-u)
  have hsplit := hsum.sum_add_tsum_nat_add 3
  have h012 : ∑ i ∈ Finset.range 3, (-u) ^ i / (i.factorial : ℝ) = 1 - u + u ^ 2 / 2 := by
    simp [Finset.sum_range_succ]; ring
  have htail_nonpos : ∑' k : ℕ, (-u) ^ (k + 3) / ((k + 3).factorial : ℝ) ≤ 0 := by
    -- Pair terms (2m + 3) and (2m + 4): each pair is ≤ 0 since u ≤ 1 ≤ 2m + 4
    have hsumm : Summable fun k : ℕ => (-u) ^ (k + 3) / ((k + 3).factorial : ℝ) :=
      (summable_nat_add_iff 3).mpr hsum
    have hpair : ∀ m : ℕ,
        (-u) ^ (2 * m + 3) / ((2 * m + 3).factorial : ℝ) +
          (-u) ^ (2 * m + 4) / ((2 * m + 4).factorial : ℝ) ≤ 0 := by
      intro m
      set r := 2 * m + 3
      have heven : (-u) ^ (r + 1) = u ^ (r + 1) := by
        rw [show r + 1 = 2 * (m + 2) by omega, neg_pow, Even.neg_one_pow (even_two_mul _), one_mul]
      have hodd : (-u) ^ r = -(u ^ r) := by
        rw [show r = 2 * (m + 1) + 1 by omega, pow_succ, neg_pow,
          Even.neg_one_pow (even_two_mul _), one_mul]; ring
      have hstep : u ^ (r + 1) / ((r + 1).factorial : ℝ) =
          u ^ r * u / (((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ)) := by
        rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
      rw [show 2 * m + 4 = r + 1 by omega, hodd, heven, hstep]
      have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
      have h1 : u ≤ ((r + 1 : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r + 1)
        linarith
      have hdiv_le : u ^ r * u / (((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ)) ≤
          u ^ r / (r.factorial : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hfac_pos]
        have hpow : 0 ≤ u ^ r := pow_nonneg hu0 r
        have hmul : u ^ r * u ≤ u ^ r * ((r + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h1 hpow
        nlinarith
      rw [neg_div]; linarith
    have hlim :
      Tendsto (fun N => ∑ k ∈ Finset.range (2 * N), (-u) ^ (k + 3) / ((k + 3).factorial : ℝ))
        atTop (𝓝 (∑' k : ℕ, (-u) ^ (k + 3) / ((k + 3).factorial : ℝ))) :=
      hsumm.hasSum.tendsto_sum_nat.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
    refine le_of_tendsto hlim (Eventually.of_forall fun N => ?_)
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = (2 * N) + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
      have hp := hpair N
      have h2 : 2 * N + 1 + 3 = 2 * N + 4 := by omega
      rw [h2]
      linarith
  unfold rexp; linarith

end Exponential

/-! ## Section 3: Real Symmetric Spectral Theorem and Unique PSD Matrix Square Root -/

section PsdSqrt

/-- A real square matrix `A` is positive semidefinite iff it is symmetric and `vᵀ A v ≥ 0`. -/
def IsPsd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A.IsSymm ∧ ∀ v : Fin n → ℝ, 0 ≤ v ⬝ᵥ (A *ᵥ v)

/-- A real square matrix `A` is strictly positive definite iff it is symmetric and `vᵀ A v > 0`
for `v ≠ 0`. -/
def IsPosDefMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A.IsSymm ∧ ∀ v : Fin n → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (A *ᵥ v)

lemma isPsd_transpose_mul_self {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    IsPsd (Mᵀ * M) := by
  refine ⟨?_, fun v => ?_⟩
  · simp [Matrix.IsSymm, Matrix.transpose_mul]
  · calc 0 ≤ (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      _ = ((M *ᵥ v) ᵥ* M) ⬝ᵥ v := Matrix.dotProduct_mulVec (M *ᵥ v) M v
      _ = (Mᵀ *ᵥ (M *ᵥ v)) ⬝ᵥ v := by rw [← Matrix.mulVec_transpose]
      _ = v ⬝ᵥ ((Mᵀ * M) *ᵥ v) := by rw [dotProduct_comm, Matrix.mulVec_mulVec]

lemma isPsd_submatrix {m n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsPsd A) (e : Fin m → Fin n) :
    IsPsd (A.submatrix e e) := by
  refine ⟨?_, fun v => ?_⟩
  · ext i j; exact congrFun (congrFun hA.1.eq (e i)) (e j)
  · classical
    let w : Fin n → ℝ := fun k => ∑ i : Fin m, if e i = k then v i else 0
    have hw : w ⬝ᵥ (A *ᵥ w) = v ⬝ᵥ ((A.submatrix e e) *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, w]
      calc ∑ k : Fin n, (∑ i : Fin m, if e i = k then v i else 0) *
              ∑ l : Fin n, A k l * (∑ j : Fin m, if e j = l then v j else 0)
          = ∑ k : Fin n, ∑ i : Fin m, (if e i = k then v i else 0) *
              ∑ l : Fin n, ∑ j : Fin m, A k l * (if e j = l then v j else 0) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1; refine Finset.sum_congr rfl fun l _ => Finset.mul_sum _ _ _
        _ = ∑ i : Fin m, ∑ k : Fin n, (if e i = k then v i else 0) *
              ∑ j : Fin m, ∑ l : Fin n, A k l * (if e j = l then v j else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
            congr 1; rw [Finset.sum_comm]
        _ = ∑ i : Fin m, v i * ∑ j : Fin m, A (e i) (e j) * v j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single (e i)]
            · simp only [↓reduceIte]; congr 1
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_eq_single (e j)]
              · simp
              · intro l _ hl; simp [Ne.symm hl]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro k _ hk; simp [Ne.symm hk]
            · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hw]; exact hA.2 w

lemma dotProduct_self_eq_zero_iff {n : ℕ} (v : Fin n → ℝ) :
    v ⬝ᵥ v = 0 ↔ v = 0 := by
  constructor
  · intro h
    ext i
    have hsum : ∑ j : Fin n, v j * v j = 0 := h
    have hi :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_self_nonneg (v j))).mp hsum i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  · rintro rfl; simp

lemma exists_unit_eigenvector_of_isSymm {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.IsSymm) :
    ∃ (u : Fin (n + 1) → ℝ) (lam : ℝ), u ⬝ᵥ u = 1 ∧ A *ᵥ u = lam • u := by
  let S : Set (Fin (n + 1) → ℝ) := {v | v ⬝ᵥ v = 1}
  have hS_closed : IsClosed S :=
    isClosed_eq (by unfold dotProduct; fun_prop) continuous_const
  have hS_sub : S ⊆ Metric.closedBall (0 : Fin (n + 1) → ℝ) 1 := by
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hle : v i ^ 2 ≤ 1 := by
      have h1 : v i * v i ≤ ∑ j : Fin (n + 1), v j * v j :=
        Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
      have hv' : ∑ j : Fin (n + 1), v j * v j = 1 := hv
      nlinarith
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
    exact hle
  have hS_compact : IsCompact S :=
    (isCompact_closedBall (0 : Fin (n + 1) → ℝ) 1).of_isClosed_subset hS_closed hS_sub
  have hS_nonempty : S.Nonempty := ⟨Pi.single 0 1, by simp [S, dotProduct, Pi.single_apply]⟩
  have hcont : Continuous fun v : Fin (n + 1) → ℝ => v ⬝ᵥ (A *ᵥ v) := by
    change Continuous fun v : Fin (n + 1) → ℝ => ∑ i, v i * ∑ j, A i j * v j
    fun_prop
  obtain ⟨u, huS, huMax⟩ := hS_compact.exists_isMaxOn hS_nonempty hcont.continuousOn
  have hu_dot : u ⬝ᵥ u = 1 := huS
  set lam : ℝ := u ⬝ᵥ (A *ᵥ u)
  refine ⟨u, lam, hu_dot, ?_⟩
  have hsymm_dot : ∀ v w : Fin (n + 1) → ℝ, v ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ (A *ᵥ v) := by
    intro v w
    calc v ⬝ᵥ (A *ᵥ w) = (v ᵥ* A) ⬝ᵥ w := Matrix.dotProduct_mulVec v A w
      _ = (Aᵀ *ᵥ v) ⬝ᵥ w := by rw [← Matrix.mulVec_transpose]
      _ = (A *ᵥ v) ⬝ᵥ w := by rw [hA.eq]
      _ = w ⬝ᵥ (A *ᵥ v) := dotProduct_comm _ _
  have horth : ∀ w : Fin (n + 1) → ℝ, u ⬝ᵥ w = 0 → w ⬝ᵥ (A *ᵥ u - lam • u) = 0 := by
    intro w hwu
    have hquad : ∀ t : ℝ, 2 * t * (w ⬝ᵥ (A *ᵥ u)) + t ^ 2 * (w ⬝ᵥ (A *ᵥ w) - lam * (w ⬝ᵥ w)) ≤ 0 :=
      by
      intro t
      set v := u + t • w
      have hvv : v ⬝ᵥ v = 1 + t ^ 2 * (w ⬝ᵥ w) := by
        simp only [v, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, hu_dot, hwu, dotProduct_comm w u]
        ring
      have hvv_pos : 0 < v ⬝ᵥ v := by
        rw [hvv]
        have : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
        positivity
      set r := Real.sqrt (v ⬝ᵥ v)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hvv_pos
      have hr2 : r ^ 2 = v ⬝ᵥ v := Real.sq_sqrt hvv_pos.le
      have hnormS : (r⁻¹ • v) ∈ S := by
        simp only [S, Set.mem_ofPred_eq, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        have : r⁻¹ * (r⁻¹ * (v ⬝ᵥ v)) = (v ⬝ᵥ v) / r ^ 2 := by ring
        rw [this, hr2, div_self hvv_pos.ne']
      have hle : (r⁻¹ • v) ⬝ᵥ (A *ᵥ (r⁻¹ • v)) ≤ lam := huMax hnormS
      have hscale : (r⁻¹ • v) ⬝ᵥ (A *ᵥ (r⁻¹ • v)) = (v ⬝ᵥ (A *ᵥ v)) / (v ⬝ᵥ v) := by
        simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        rw [← hr2]; ring
      rw [hscale, div_le_iff₀ hvv_pos] at hle
      have hexp : v ⬝ᵥ (A *ᵥ v) = lam + 2 * t * (w ⬝ᵥ (A *ᵥ u)) + t ^ 2 * (w ⬝ᵥ (A *ᵥ w)) := by
        simp only [v, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, hsymm_dot u w]
        dsimp only [lam]; ring
      rw [hexp, hvv] at hle
      linarith
    set b := w ⬝ᵥ (A *ᵥ u)
    set c := w ⬝ᵥ (A *ᵥ w) - lam * (w ⬝ᵥ w)
    have hb0 : b = 0 := by
      by_contra hne
      set t₀ := b / (|c| + 1)
      have hpos : 0 < |c| + 1 := by positivity
      have h1 := hquad t₀
      have h2 : 2 * t₀ * b + t₀ ^ 2 * c = b ^ 2 * (2 * (|c| + 1) + c) / (|c| + 1) ^ 2 := by
        dsimp only [t₀]; field_simp [hpos.ne']
      have hnum : 0 < 2 * (|c| + 1) + c := by linarith [neg_abs_le c]
      have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hne
      have hpos_all : 0 < b ^ 2 * (2 * (|c| + 1) + c) / (|c| + 1) ^ 2 := by positivity
      linarith
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm w u, hwu, mul_zero,
      sub_zero]
    exact hb0
  set r := A *ᵥ u - lam • u
  have hru : u ⬝ᵥ r = 0 := by
    simp only [r, dotProduct_sub, dotProduct_smul, smul_eq_mul, hu_dot, mul_one, lam, sub_self]
  have hrr : r ⬝ᵥ r = 0 := horth r hru
  exact sub_eq_zero.mp ((dotProduct_self_eq_zero_iff r).mp hrr)

lemma exists_orth_mulVec_e0 {n : ℕ} (u : Fin (n + 1) → ℝ) (hu : u ⬝ᵥ u = 1) :
    ∃ H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      Hᵀ * H = 1 ∧ H * Hᵀ = 1 ∧ H *ᵥ Pi.single 0 1 = u := by
  let e0 : Fin (n + 1) → ℝ := Pi.single 0 1
  have he0 : e0 ⬝ᵥ e0 = 1 := by simp [e0, dotProduct, Pi.single_apply]
  by_cases h : u = e0
  · refine ⟨1, by simp, by simp, ?_⟩
    rw [Matrix.one_mulVec]; exact h.symm
  · set v := u - e0
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr h
    have hvv_pos : 0 < v ⬝ᵥ v := by
      have hnn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
      exact lt_of_le_of_ne hnn (Ne.symm fun h0 => hv_ne ((dotProduct_self_eq_zero_iff v).mp h0))
    set c : ℝ := 2 / (v ⬝ᵥ v)
    let H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := 1 - c • Matrix.vecMulVec v v
    have hH_symm : Hᵀ = H := by
      ext i j
      simp only [H, Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, eq_comm (a := j) (b := i)]
      ring
    have hH_mul : H * H = 1 := by
      ext i j
      have hvv_mul : (Matrix.vecMulVec v v * Matrix.vecMulVec v v) i j =
          (v ⬝ᵥ v) * Matrix.vecMulVec v v i j := by
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct]
        calc ∑ k, (v i * v k) * (v k * v j) = (∑ k, v k * v k) * (v i * v j) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
          _ = (∑ k, v k * v k) * (v i * v j) := rfl
      have h1 : (H * H) i j =
          (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j -
            2 * c * Matrix.vecMulVec v v i j + c ^ 2 * (v ⬝ᵥ v) * Matrix.vecMulVec v v i j := by
        simp only [H, sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hvv_mul]
        ring
      rw [h1]
      have hc : c ^ 2 * (v ⬝ᵥ v) = 2 * c := by
        dsimp only [c]; field_simp [hvv_pos.ne']
      rw [hc]; ring
    have hHe0 : H *ᵥ e0 = u := by
      have hve0 : 2 * (v ⬝ᵥ e0) = -(v ⬝ᵥ v) := by
        have hv1 : v ⬝ᵥ v = 2 - 2 * (u ⬝ᵥ e0) := by
          simp only [v, sub_dotProduct, dotProduct_sub, hu, he0, dotProduct_comm e0 u]; ring
        have hv2 : v ⬝ᵥ e0 = u ⬝ᵥ e0 - 1 := by
          simp only [v, sub_dotProduct, he0]
        linarith
      ext i
      have hvm : (Matrix.vecMulVec v v *ᵥ e0) i = (v ⬝ᵥ e0) * v i := by
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
        calc ∑ j, (v i * v j) * e0 j = (∑ j, v j * e0 j) * v i := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = (∑ j, v j * e0 j) * v i := rfl
      simp only [H, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, hvm]
      have hcv : c * (v ⬝ᵥ e0) = -1 := by
        dsimp only [c]; field_simp [hvv_pos.ne']; linarith
      rw [← mul_assoc, hcv]
      simp only [v, Pi.sub_apply]
      ring
    exact ⟨H, by rw [hH_symm, hH_mul], by rw [hH_symm, hH_mul], hHe0⟩

lemma real_spectral_theorem : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.IsSymm →
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
      Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ A = Q * Matrix.diagonal d * Qᵀ := by
  intro n
  induction n with
  | zero =>
    intro A _
    refine ⟨1, fun i => i.elim0, by simp, by simp, ?_⟩
    ext i; exact i.elim0
  | succ m ih =>
    intro A hA
    obtain ⟨u, lam, hu, hAu⟩ := exists_unit_eigenvector_of_isSymm hA
    obtain ⟨H, hHtH, hHHt, hHe0⟩ := exists_orth_mulVec_e0 u hu
    let M := Hᵀ * A * H
    have hM_symm : M.IsSymm := by
      simp only [Matrix.IsSymm, M, Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq,
        Matrix.mul_assoc]
    let e0 : Fin (m + 1) → ℝ := Pi.single 0 1
    have hMe0 : M *ᵥ e0 = lam • e0 := by
      calc M *ᵥ e0 = Hᵀ *ᵥ (A *ᵥ (H *ᵥ e0)) := by
            simp only [M, ← Matrix.mulVec_mulVec]
        _ = Hᵀ *ᵥ (lam • u) := by rw [hHe0, hAu]
        _ = lam • (Hᵀ *ᵥ (H *ᵥ e0)) := by rw [Matrix.mulVec_smul, hHe0]
        _ = lam • e0 := by rw [Matrix.mulVec_mulVec, hHtH, Matrix.one_mulVec]
    have hMcol0 : ∀ i : Fin (m + 1), M i 0 = if i = 0 then lam else 0 := by
      intro i
      have h1 := congrFun hMe0 i
      have h2 : (M *ᵥ e0) i = M i 0 := by
        simp [e0, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [h2] at h1
      simpa [e0, Pi.smul_apply, Pi.single_apply] using h1
    have hMrow0 : ∀ j : Fin (m + 1), M 0 j = if j = 0 then lam else 0 := by
      intro j
      have h1 : Mᵀ j 0 = M j 0 := congrFun (congrFun hM_symm.eq j) 0
      simpa [Matrix.transpose_apply] using h1.trans (hMcol0 j)
    let B : Matrix (Fin m) (Fin m) ℝ := M.submatrix Fin.succ Fin.succ
    have hB_symm : B.IsSymm := by
      ext i j; exact congrFun (congrFun hM_symm.eq i.succ) j.succ
    obtain ⟨Q₀, d₀, hQ₀t, hQ₀, hB_eq⟩ := ih B hB_symm
    let P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.of fun i j =>
        Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => Q₀ i' j') j) i
    have hPtP : Pᵀ * P = 1 := by
      ext i j
      rw [Matrix.mul_apply]; simp_rw [Matrix.transpose_apply]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [P, Fin.sum_univ_succ]
      · simp [P, Fin.sum_univ_succ, Ne.symm (Fin.succ_ne_zero j')]
      · simp [P, Fin.sum_univ_succ]
      · have h := congrFun (congrFun hQ₀t i') j'
        simpa [P, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] using h
    have hPPt : P * Pᵀ = 1 := by
      ext i j
      rw [Matrix.mul_apply]; simp_rw [Matrix.transpose_apply]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [P, Fin.sum_univ_succ]
      · simp [P, Fin.sum_univ_succ, Ne.symm (Fin.succ_ne_zero j')]
      · simp [P, Fin.sum_univ_succ]
      · have h := congrFun (congrFun hQ₀ i') j'
        simpa [P, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] using h
    let d : Fin (m + 1) → ℝ := Fin.cons lam d₀
    have hM_diag : M = P * Matrix.diagonal d * Pᵀ := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [hMcol0 0, P, d, Matrix.diagonal_apply, Fin.sum_univ_succ]
      · simp [hMrow0 j'.succ, P, d, Matrix.diagonal_apply, Fin.sum_univ_succ]
      · simp [hMcol0 i'.succ, P, d, Matrix.diagonal_apply, Fin.sum_univ_succ]
      · have h := congrFun (congrFun hB_eq i') j'
        simpa [B, P, d, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_succ] using h
    let Q := H * P
    refine ⟨Q, d, ?_, ?_, ?_⟩
    · calc Qᵀ * Q = Pᵀ * (Hᵀ * H) * P := by simp only [Q, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hHtH, Matrix.mul_one, hPtP]
    · calc Q * Qᵀ = H * (P * Pᵀ) * Hᵀ := by simp only [Q, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hPPt, Matrix.mul_one, hHHt]
    · calc A = H * (Hᵀ * A * H) * Hᵀ := by
            simp only [Matrix.mul_assoc, hHHt, Matrix.mul_one]
            rw [← Matrix.mul_assoc H Hᵀ, hHHt, Matrix.one_mul]
        _ = H * (P * Matrix.diagonal d * Pᵀ) * Hᵀ := by rw [← hM_diag]
        _ = Q * Matrix.diagonal d * Qᵀ := by simp only [Q, Matrix.transpose_mul, Matrix.mul_assoc]

theorem existsUnique_psdSqrt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsPsd A) :
    ∃! R : Matrix (Fin n) (Fin n) ℝ, IsPsd R ∧ R * R = A := by
  obtain ⟨Q, d, hQtQ, hQQt, hA_eq⟩ := real_spectral_theorem n A hA.1
  have hd_nn : ∀ i, 0 ≤ d i := by
    intro i
    have hpos := hA.2 (Q *ᵥ Pi.single i 1)
    have hval : (Q *ᵥ Pi.single i 1) ⬝ᵥ (A *ᵥ (Q *ᵥ Pi.single i 1)) = d i := by
      have h1 : A *ᵥ (Q *ᵥ Pi.single i 1) = Q *ᵥ (Matrix.diagonal d *ᵥ Pi.single i 1) := by
        rw [hA_eq]
        calc (Q * Matrix.diagonal d * Qᵀ) *ᵥ (Q *ᵥ Pi.single i 1)
            = (Q * Matrix.diagonal d * (Qᵀ * Q)) *ᵥ Pi.single i 1 := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = Q *ᵥ (Matrix.diagonal d *ᵥ Pi.single i 1) := by
              rw [hQtQ, Matrix.mul_one, Matrix.mulVec_mulVec]
      rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, hQtQ, Matrix.one_mulVec]
      simp [Matrix.mulVec_diagonal, dotProduct, Pi.single_apply]
    linarith
  let R := Q * Matrix.diagonal (fun i => Real.sqrt (d i)) * Qᵀ
  have hR_psd : IsPsd R := by
    refine ⟨?_, fun v => ?_⟩
    · simp only [Matrix.IsSymm, R, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
    · set w := Qᵀ *ᵥ v
      have hval : v ⬝ᵥ (R *ᵥ v) = ∑ i, Real.sqrt (d i) * (w i) ^ 2 := by
        have h1 : R *ᵥ v = Q *ᵥ (Matrix.diagonal (fun i => Real.sqrt (d i)) *ᵥ w) := by
          simp only [R, w, ← Matrix.mulVec_mulVec]
        rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        change w ⬝ᵥ (Matrix.diagonal (fun i => Real.sqrt (d i)) *ᵥ w) = _
        simp only [dotProduct, Matrix.mulVec_diagonal]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hval]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  have hR_sq : R * R = A := by
    have hdiag_sq : Matrix.diagonal (fun i => Real.sqrt (d i)) *
        Matrix.diagonal (fun i => Real.sqrt (d i)) = Matrix.diagonal d := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i; exact Real.mul_self_sqrt (hd_nn i)
    calc R * R = Q * Matrix.diagonal (fun i => Real.sqrt (d i)) * (Qᵀ * Q) *
          Matrix.diagonal (fun i => Real.sqrt (d i)) * Qᵀ := by simp only [R, Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal (fun i => Real.sqrt (d i)) *
          Matrix.diagonal (fun i => Real.sqrt (d i))) * Qᵀ := by
          rw [hQtQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal d * Qᵀ := by rw [hdiag_sq]
      _ = A := hA_eq.symm
  refine ⟨R, ⟨hR_psd, hR_sq⟩, ?_⟩
  intro R' ⟨hR'_psd, hR'_sq⟩
  obtain ⟨P, s, hPtP, hPPt, hR'_eq⟩ := real_spectral_theorem n R' hR'_psd.1
  have hs_nn : ∀ j, 0 ≤ s j := by
    intro j
    have hpos := hR'_psd.2 (P *ᵥ Pi.single j 1)
    have hval : (P *ᵥ Pi.single j 1) ⬝ᵥ (R' *ᵥ (P *ᵥ Pi.single j 1)) = s j := by
      have h1 : R' *ᵥ (P *ᵥ Pi.single j 1) = P *ᵥ (Matrix.diagonal s *ᵥ Pi.single j 1) := by
        rw [hR'_eq]
        calc (P * Matrix.diagonal s * Pᵀ) *ᵥ (P *ᵥ Pi.single j 1)
            = (P * Matrix.diagonal s * (Pᵀ * P)) *ᵥ Pi.single j 1 := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = P *ᵥ (Matrix.diagonal s *ᵥ Pi.single j 1) := by
              rw [hPtP, Matrix.mul_one, Matrix.mulVec_mulVec]
      rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, hPtP, Matrix.one_mulVec]
      simp [Matrix.mulVec_diagonal, dotProduct, Pi.single_apply]
    linarith
  have hR'_sq_diag : R' * R' = P * Matrix.diagonal (fun j => s j ^ 2) * Pᵀ := by
    have hdiag_sq : Matrix.diagonal s * Matrix.diagonal s = Matrix.diagonal (fun j => s j ^ 2) := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext j; ring
    calc R' * R' = P * Matrix.diagonal s * (Pᵀ * P) * Matrix.diagonal s * Pᵀ := by
          simp only [hR'_eq, Matrix.mul_assoc]
      _ = P * (Matrix.diagonal s * Matrix.diagonal s) * Pᵀ := by
          rw [hPtP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = P * Matrix.diagonal (fun j => s j ^ 2) * Pᵀ := by rw [hdiag_sq]
  have hcomm_sq : Pᵀ * A * Q = Matrix.diagonal (fun j => s j ^ 2) * (Pᵀ * Q) ∧
      Pᵀ * A * Q = (Pᵀ * Q) * Matrix.diagonal d := by
    constructor
    · calc Pᵀ * A * Q = Pᵀ * (P * Matrix.diagonal (fun j => s j ^ 2) * Pᵀ) * Q := by
            rw [← hR'_sq, hR'_sq_diag]
        _ = (Pᵀ * P) * Matrix.diagonal (fun j => s j ^ 2) * (Pᵀ * Q) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun j => s j ^ 2) * (Pᵀ * Q) := by rw [hPtP, Matrix.one_mul]
    · calc Pᵀ * A * Q = Pᵀ * (Q * Matrix.diagonal d * Qᵀ) * Q := by rw [hA_eq]
        _ = (Pᵀ * Q) * Matrix.diagonal d * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
        _ = (Pᵀ * Q) * Matrix.diagonal d := by rw [hQtQ, Matrix.mul_one]
  have hcomm : Matrix.diagonal s * (Pᵀ * Q) =
    (Pᵀ * Q) * Matrix.diagonal (fun i => Real.sqrt (d i)) := by
    ext j i
    have hsq := congrFun (congrFun (hcomm_sq.1.symm.trans hcomm_sq.2) j) i
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hsq ⊢
    by_cases h0 : (Pᵀ * Q) j i = 0
    · simp [h0]
    · have hsq_eq : s j ^ 2 = (Real.sqrt (d i)) ^ 2 := by
        rw [Real.sq_sqrt (hd_nn i)]
        exact mul_right_cancel₀ h0 (by linarith)
      have heq : s j = Real.sqrt (d i) := by
        nlinarith [hs_nn j, Real.sqrt_nonneg (d i)]
      rw [heq]; ring
  calc R' = P * Matrix.diagonal s * Pᵀ := hR'_eq
    _ = P * (Matrix.diagonal s * (Pᵀ * Q)) * Qᵀ := by
        simp only [Matrix.mul_assoc, hQQt, Matrix.mul_one]
    _ = P * ((Pᵀ * Q) * Matrix.diagonal (fun i => Real.sqrt (d i))) * Qᵀ := by rw [hcomm]
    _ = (P * Pᵀ) * Q * Matrix.diagonal (fun i => Real.sqrt (d i)) * Qᵀ := by
        simp only [Matrix.mul_assoc]
    _ = R := by rw [hPPt, Matrix.one_mul]

/-- Auxiliary definition `psdSqrt`. -/
noncomputable def psdSqrt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  open Classical in
  if h : IsPsd A then Classical.choose (existsUnique_psdSqrt h) else 0

lemma psdSqrt_isPsd {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsPsd A) :
    IsPsd (psdSqrt A) := by
  classical
  simp only [psdSqrt, dite_eq_left hA]
  exact (Classical.choose_spec (existsUnique_psdSqrt hA)).1.1

lemma psdSqrt_mul_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsPsd A) :
    psdSqrt A * psdSqrt A = A := by
  classical
  simp only [psdSqrt, dite_eq_left hA]
  exact (Classical.choose_spec (existsUnique_psdSqrt hA)).1.2

lemma psdSqrt_eq_iff {n : ℕ} {A R : Matrix (Fin n) (Fin n) ℝ} (hA : IsPsd A) (hR : IsPsd R) :
    psdSqrt A = R ↔ R * R = A := by
  classical
  constructor
  · rintro rfl; exact psdSqrt_mul_self hA
  · intro hsq
    simp only [psdSqrt, dite_eq_left hA]
    exact ((Classical.choose_spec (existsUnique_psdSqrt hA)).2 R ⟨hR, hsq⟩).symm

end PsdSqrt

/-! ## Section 4: 1D Riemann Integration, FTC, 2D Fubini, Improper Integrals, and Cauchy Rectangle
-/

section OneDimIntegration

/-- Uniform midpoint Riemann sum with `n + 1` subintervals on `[a, b]`. -/
noncomputable def riemannSum (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  ((b - a) / ((n : ℝ) + 1)) *
    ∑ k : Fin (n + 1), f (a + (((k : ℕ) : ℝ) + 1 / 2) * (b - a) / ((n : ℝ) + 1))

/-- Predicate `HasRInt f a b I`: uniform midpoint Riemann sums converge to `I`. -/
def HasRInt (f : ℝ → ℝ) (a b I : ℝ) : Prop :=
  Tendsto (riemannSum f a b) atTop (𝓝 I)

/-- Auxiliary definition `RIntegrable`. -/
def RIntegrable (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ I : ℝ, HasRInt f a b I

/-- Auxiliary definition `rInt`. -/
noncomputable def rInt (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  open Classical in
  if h : RIntegrable f a b then Classical.choose h else 0

lemma hasRInt_unique {f : ℝ → ℝ} {a b I J : ℝ} (hI : HasRInt f a b I) (hJ : HasRInt f a b J) :
    I = J :=
  tendsto_nhds_unique hI hJ

lemma hasRInt_rInt {f : ℝ → ℝ} {a b : ℝ} (h : RIntegrable f a b) : HasRInt f a b (rInt a b f) := by
  classical
  simp only [rInt, dite_eq_left h]
  exact Classical.choose_spec h

lemma rInt_eq_of_hasRInt {f : ℝ → ℝ} {a b I : ℝ} (h : HasRInt f a b I) : rInt a b f = I :=
  hasRInt_unique (hasRInt_rInt ⟨I, h⟩) h

lemma riemannSum_self (f : ℝ → ℝ) (a : ℝ) (n : ℕ) : riemannSum f a a n = 0 := by
  simp [riemannSum]

lemma hasRInt_self (f : ℝ → ℝ) (a : ℝ) : HasRInt f a a 0 := by
  rw [HasRInt, show riemannSum f a a = fun _ => 0 from funext (riemannSum_self f a)]
  exact tendsto_const_nhds

lemma rInt_self (f : ℝ → ℝ) (a : ℝ) : rInt a a f = 0 :=
  rInt_eq_of_hasRInt (hasRInt_self f a)

lemma riemannSum_const (c a b : ℝ) (n : ℕ) : riemannSum (fun _ => c) a b n = c * (b - a) := by
  unfold riemannSum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hpos]

lemma hasRInt_const (c a b : ℝ) : HasRInt (fun _ => c) a b (c * (b - a)) := by
  rw [HasRInt, show riemannSum (fun _ => c) a b = fun _ => c * (b - a) from
    funext (riemannSum_const c a b)]
  exact tendsto_const_nhds

lemma hasRInt_add {f g : ℝ → ℝ} {a b I J : ℝ} (hf : HasRInt f a b I) (hg : HasRInt g a b J) :
    HasRInt (fun x => f x + g x) a b (I + J) := by
  have heq : riemannSum (fun x => f x + g x) a b = fun n =>
    riemannSum f a b n + riemannSum g a b n := by
    ext n; unfold riemannSum; rw [Finset.sum_add_distrib, mul_add]
  rw [HasRInt, heq]
  exact hf.add hg

lemma hasRInt_sub {f g : ℝ → ℝ} {a b I J : ℝ} (hf : HasRInt f a b I) (hg : HasRInt g a b J) :
    HasRInt (fun x => f x - g x) a b (I - J) := by
  have heq : riemannSum (fun x => f x - g x) a b = fun n =>
    riemannSum f a b n - riemannSum g a b n := by
    ext n; unfold riemannSum; rw [Finset.sum_sub_distrib, mul_sub]
  rw [HasRInt, heq]
  exact hf.sub hg

lemma hasRInt_const_mul {f : ℝ → ℝ} {a b I : ℝ} (c : ℝ) (hf : HasRInt f a b I) :
    HasRInt (fun x => c * f x) a b (c * I) := by
  have heq : riemannSum (fun x => c * f x) a b = fun n => c * riemannSum f a b n := by
    ext n; unfold riemannSum; rw [← Finset.mul_sum]; ring
  rw [HasRInt, heq]
  exact hf.const_mul c

lemma hasRInt_neg {f : ℝ → ℝ} {a b I : ℝ} (hf : HasRInt f a b I) :
    HasRInt (fun x => -f x) a b (-I) := by
  simpa using hasRInt_const_mul (-1) hf

lemma hasRInt_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ} {I : ι → ℝ}
    (h : ∀ i ∈ s, HasRInt (f i) a b (I i)) :
    HasRInt (fun x => ∑ i ∈ s, f i x) a b (∑ i ∈ s, I i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasRInt_const 0 a b
  | insert i s hi ih =>
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa [Finset.sum_insert hi] using hasRInt_add h1 h2

lemma midpoint_mem_Ioo {a b : ℝ} (hab : a < b) (n : ℕ) (k : Fin (n + 1)) :
    a + (((k : ℕ) : ℝ) + 1 / 2) * (b - a) / ((n : ℝ) + 1) ∈ Set.Ioo a b := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hk_lt : ((k : ℕ) : ℝ) + 1 / 2 < (n : ℝ) + 1 := by
    have hk' : (k : ℕ) ≤ n := Nat.lt_succ_iff.mp k.isLt
    have : ((k : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk'
    linarith
  have hk_pos : (0 : ℝ) < ((k : ℕ) : ℝ) + 1 / 2 := by positivity
  have hba : 0 < b - a := sub_pos.mpr hab
  constructor
  · have : 0 < (((k : ℕ) : ℝ) + 1 / 2) * (b - a) / ((n : ℝ) + 1) := by positivity
    linarith
  · have : (((k : ℕ) : ℝ) + 1 / 2) * (b - a) / ((n : ℝ) + 1) < b - a := by
      rw [div_lt_iff₀ hn]; nlinarith
    linarith

lemma midpoint_mem_Icc {a b : ℝ} (hab : a ≤ b) (n : ℕ) (k : Fin (n + 1)) :
    a + (((k : ℕ) : ℝ) + 1 / 2) * (b - a) / ((n : ℝ) + 1) ∈ Set.Icc a b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · exact Set.Ioo_subset_Icc_self (midpoint_mem_Ioo hlt n k)

lemma hasRInt_congr {f g : ℝ → ℝ} {a b I : ℝ} (hab : a ≤ b)
    (hfg : ∀ x ∈ Set.Ioo a b, f x = g x) (hf : HasRInt f a b I) : HasRInt g a b I := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hI : I = 0 := hasRInt_unique hf (hasRInt_self f a)
    subst hI; exact hasRInt_self g a
  · have heq : riemannSum f a b = riemannSum g a b := by
      ext n; unfold riemannSum; congr 1
      exact Finset.sum_congr rfl fun k _ => hfg _ (midpoint_mem_Ioo hlt n k)
    rwa [HasRInt, ← heq]

lemma hasRInt_mono {f g : ℝ → ℝ} {a b I J : ℝ} (hab : a ≤ b)
    (hf : HasRInt f a b I) (hg : HasRInt g a b J)
    (hle : ∀ x ∈ Set.Icc a b, f x ≤ g x) : I ≤ J := by
  refine le_of_tendsto_of_tendsto hf hg (Eventually.of_forall fun n => ?_)
  unfold riemannSum
  refine mul_le_mul_of_nonneg_left ?_ (by positivity [sub_nonneg.mpr hab])
  exact Finset.sum_le_sum fun k _ => hle _ (midpoint_mem_Icc hab n k)

lemma abs_hasRInt_le_const {f : ℝ → ℝ} {a b I M : ℝ} (hab : a ≤ b)
    (hf : HasRInt f a b I) (hM : ∀ x ∈ Set.Icc a b, |f x| ≤ M) : |I| ≤ M * (b - a) := by
  have h1 : ∀ n, |riemannSum f a b n| ≤ M * (b - a) := by
    intro n
    unfold riemannSum
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) hn.le)]
    calc (b - a) / ((n : ℝ) + 1) * |∑ k : Fin (n + 1), f _|
        ≤ (b - a) / ((n : ℝ) + 1) * ∑ k : Fin (n + 1), |f _| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by
            positivity [sub_nonneg.mpr hab])
      _ ≤ (b - a) / ((n : ℝ) + 1) * ∑ _k : Fin (n + 1), M :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hM _ (midpoint_mem_Icc hab n k))
            (by positivity [sub_nonneg.mpr hab])
      _ = M * (b - a) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one]
          field_simp [hn.ne']
  exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hf) (Eventually.of_forall h1)

lemma abs_hasRInt_le {f : ℝ → ℝ} {a b I J : ℝ} (hab : a ≤ b)
    (hf : HasRInt f a b I) (habs : HasRInt (fun x => |f x|) a b J) : |I| ≤ J := by
  have h1 : I ≤ J := hasRInt_mono hab hf habs fun x _ => le_abs_self (f x)
  have h2 : -I ≤ J := hasRInt_mono hab (hasRInt_neg hf) habs fun x _ => neg_le_abs (f x)
  exact abs_le.mpr ⟨by linarith, h1⟩

lemma riemannSum_affine (f : ℝ → ℝ) (a b c d : ℝ) (hc : c ≠ 0) (n : ℕ) :
    riemannSum (fun x => f (c * x + d)) a b n = c⁻¹ * riemannSum f (c * a + d) (c * b + d) n := by
  unfold riemannSum
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hpt : ∀ k : Fin (n + 1),
      c * (a + (((k : ℕ) : ℝ) + 1 / 2) * (b - a) / ((n : ℝ) + 1)) + d =
      (c * a + d) + (((k : ℕ) : ℝ) + 1 / 2) * ((c * b + d) - (c * a + d)) / ((n : ℝ) + 1) := by
    intro k; field_simp [hn]; ring
  simp_rw [hpt]
  rw [← mul_assoc]
  congr 1
  field_simp [hc, hn]; ring

lemma hasRInt_affine {f : ℝ → ℝ} {a b c d I : ℝ} (hc : c ≠ 0)
    (hf : HasRInt f (c * a + d) (c * b + d) I) :
    HasRInt (fun x => f (c * x + d)) a b (c⁻¹ * I) := by
  have heq : riemannSum (fun x => f (c * x + d)) a b =
      fun n => c⁻¹ * riemannSum f (c * a + d) (c * b + d) n := by
    ext n; exact riemannSum_affine f a b c d hc n
  rw [HasRInt, heq]
  exact hf.const_mul c⁻¹

lemma riemannSum_neg_arg (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    riemannSum (fun x => f (-x)) a b n = riemannSum f (-b) (-a) n := by
  unfold riemannSum
  rw [show -a - -b = b - a by ring]
  congr 1
  refine Finset.sum_equiv (Fin.revPerm) (by simp) fun k _ => ?_
  have hrev : ((Fin.revPerm k : ℕ) : ℝ) = (n : ℝ) - ((k : ℕ) : ℝ) := by
    have hk : (k : ℕ) ≤ n := Nat.lt_succ_iff.mp k.isLt
    have hval : (Fin.revPerm k : ℕ) = n - (k : ℕ) := by
      simp only [Fin.revPerm_apply, Fin.val_rev]; omega
    rw [hval, Nat.cast_sub hk]
  rw [hrev]
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hn]; ring


end OneDimIntegration
end SolveAll.SmallSNRMonotonicity

end

end Papers.small_snr_monotonicity
