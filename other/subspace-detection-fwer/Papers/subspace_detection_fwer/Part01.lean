module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Finite-Sample Error-Rate Control, Exact Support Recovery, and Sharpness
Obstructions under the Linear Subspace Model",
Hexagon 2612.01056v1 (30 November 2026), https://hexagonmath.org/2612.01056v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/subspace-detection-fwer-lean/tree/bdd162c927c4953f0bd04006cdcbb2a1427ad6a1
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.MeasurableSpace.Pi
public import Mathlib.MeasureTheory.MeasurableSpace.Prod
public import Mathlib.MeasureTheory.OuterMeasure.Basic
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Real

/-!
# Finite-Sample Error-Rate Control, Exact Support Recovery, and Sharpness Obstructions under the
Linear Subspace Model (Part 1)

Part 1 of 14 of the Lean 4 formalization of Hexagon `2612.01056v1`.
-/

namespace Papers.subspace_detection_fwer

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology Matrix
open Filter Set Function

namespace SolveAll.LinearSubspaceFiniteSampleFWERPower

/-!
# Finite-Sample Error-Rate Control and Power Guarantees under the Linear Subspace Model

Self-contained Lean 4 formalization of the discrete 1D Eldar–Mor Waknin–Davenport–Bendory–
Schwartzman–Shkolnisky peak-detection procedure under the linear subspace model:
- Explicit finite-sample Bonferroni FWER control (with exact δ_n = 0 when K = 0 or γ₁(U) = 0)
  and simultaneous exact support-recovery power for both Mode A (exact score block-max) and
  Mode B (coordinate-max surrogate);
- Explicit finite-sample Benjamini–Hochberg (BH) simultaneous exact support-recovery power,
  FDR, and mFDR control for both calibration modes;
- Exact sharpness obstructions establishing when δ_n = 0 is impossible and why γ(U, sMin) < 1
  is strictly necessary.
-/

/-! ## Section 0A: Self-Contained Exponential and Natural Logarithm -/


/-- Power series term `x^n / n!` for the real exponential function. -/
noncomputable def expTerm (x : ℝ) (n : ℕ) : ℝ := x ^ n / (n.factorial : ℝ)

lemma factorial_pos_real (n : ℕ) : (0 : ℝ) < (n.factorial : ℝ) := by
  exact_mod_cast Nat.factorial_pos n

lemma expTerm_tail_le (x : ℝ) (K : ℕ) (hK : 2 * |x| ≤ (K : ℝ) + 1) :
    ∀ m : ℕ, |expTerm x (K + m)| ≤ |expTerm x K| * ((1 / 2 : ℝ) ^ m) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : |expTerm x (K + (m + 1))| =
        |expTerm x (K + m)| * (|x| / ((K + m + 1 : ℕ) : ℝ)) := by
      unfold expTerm
      have hfac : ((K + (m + 1)).factorial : ℝ) =
          ((K + m + 1 : ℕ) : ℝ) * ((K + m).factorial : ℝ) := by
        have : K + (m + 1) = (K + m) + 1 := by omega
        rw [this, Nat.factorial_succ]
        push_cast
        ring
      have hpow : x ^ (K + (m + 1)) = x ^ (K + m) * x := by
        have : K + (m + 1) = (K + m) + 1 := by omega
        rw [this, pow_succ]
      rw [hpow, hfac, abs_div, abs_div, abs_mul, abs_mul]
      have hp1 : (0 : ℝ) < ((K + m + 1 : ℕ) : ℝ) := by positivity
      have hp2 : (0 : ℝ) < ((K + m).factorial : ℝ) := factorial_pos_real (K + m)
      rw [abs_of_pos hp1, abs_of_pos hp2]
      ring
    rw [hstep, pow_succ]
    have hratio : |x| / ((K + m + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
      have hden : (0 : ℝ) < ((K + m + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
      have hKm : (K : ℝ) + 1 ≤ ((K + m + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      linarith
    have hnonneg : 0 ≤ |expTerm x (K + m)| := abs_nonneg _
    calc |expTerm x (K + m)| * (|x| / ((K + m + 1 : ℕ) : ℝ))
        ≤ |expTerm x (K + m)| * (1 / 2) := by
          exact mul_le_mul_of_nonneg_left hratio hnonneg
      _ ≤ (|expTerm x K| * (1 / 2) ^ m) * (1 / 2) := by
          exact mul_le_mul_of_nonneg_right ih (by norm_num)
      _ = |expTerm x K| * ((1 / 2) ^ m * (1 / 2)) := by ring

lemma summable_norm_expTerm (x : ℝ) : Summable (fun n : ℕ => ‖expTerm x n‖) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * |x|)
  rw [← summable_nat_add_iff K]
  have hgeom : Summable (fun m : ℕ => |expTerm x K| * ((1 / 2 : ℝ) ^ m)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_) hgeom
  rw [Real.norm_eq_abs, add_comm m K]
  exact expTerm_tail_le x K (by linarith) m

lemma summable_expTerm (x : ℝ) : Summable (expTerm x) :=
  (summable_norm_expTerm x).of_norm

/-- Real exponential function defined directly via its globally convergent Taylor series. -/
noncomputable def expReal (x : ℝ) : ℝ := ∑' n : ℕ, expTerm x n

lemma expReal_zero : expReal 0 = 1 := by
  unfold expReal
  rw [(summable_expTerm 0).tsum_eq_zero_add]
  have htail : (∑' n : ℕ, expTerm 0 (n + 1)) = 0 := by
    have hzero : (fun n : ℕ => expTerm 0 (n + 1)) = fun _ => (0 : ℝ) := by
      ext n
      simp [expTerm, zero_pow (Nat.succ_ne_zero n)]
    rw [hzero, tsum_zero]
  simp [expTerm]

/-- Bijection between `Σ k, Fin (k + 1)` and `ℕ × ℕ` grouping pairs by sum `a + b = k`. -/
def antidiagSigmaEquiv : (Σ k : ℕ, Fin (k + 1)) ≃ ℕ × ℕ where
  toFun p := (p.2.val, p.1 - p.2.val)
  invFun q := ⟨q.1 + q.2, ⟨q.1, by omega⟩⟩
  left_inv := by
    rintro ⟨k, ⟨a, ha⟩⟩
    refine Sigma.ext (by dsimp; omega) ?_
    exact (Fin.heq_ext_iff (by dsimp; omega)).mpr rfl
  right_inv := by
    rintro ⟨a, b⟩
    ext <;> simp

lemma sum_expTerm_antidiag (x y : ℝ) (k : ℕ) :
    ∑ a : Fin (k + 1), expTerm x a.val * expTerm y (k - a.val) = expTerm (x + y) k := by
  unfold expTerm
  have hfac_pos : (k.factorial : ℝ) ≠ 0 := ne_of_gt (factorial_pos_real k)
  rw [eq_div_iff hfac_pos, Finset.sum_mul, add_pow]
  rw [Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hak : a < k + 1 := Finset.mem_range.mp ha
  simp only [dite_eq_left hak]
  have hch : (k.choose a : ℝ) * (a.factorial : ℝ) * ((k - a).factorial : ℝ) = (k.factorial : ℝ) :=
    by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : a ≤ k)
  have ha_ne : (a.factorial : ℝ) ≠ 0 := ne_of_gt (factorial_pos_real a)
  have hka_ne : ((k - a).factorial : ℝ) ≠ 0 := ne_of_gt (factorial_pos_real (k - a))
  field_simp [ha_ne, hka_ne]
  rw [← hch]
  ring

lemma expReal_add (x y : ℝ) : expReal (x + y) = expReal x * expReal y := by
  unfold expReal
  rw [tsum_mul_tsum_of_summable_norm (summable_norm_expTerm x) (summable_norm_expTerm y)]
  have hprod_sum : Summable (fun p : ℕ × ℕ => expTerm x p.1 * expTerm y p.2) := by
    have hnorm : Summable (fun p : ℕ × ℕ => ‖expTerm x p.1 * expTerm y p.2‖) := by
      have hmul : Summable (fun p : ℕ × ℕ => ‖expTerm x p.1‖ * ‖expTerm y p.2‖) :=
        (summable_norm_expTerm x).mul_of_nonneg (summable_norm_expTerm y)
          (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      simpa [norm_mul] using hmul
    exact hnorm.of_norm
  let g : (Σ k : ℕ, Fin (k + 1)) → ℝ :=
    fun p => expTerm x p.2.val * expTerm y (p.1 - p.2.val)
  have hreidx : (∑' p : ℕ × ℕ, expTerm x p.1 * expTerm y p.2) = ∑' p : (Σ k : ℕ, Fin (k + 1)),
    g p :=
    (Equiv.tsum_eq antidiagSigmaEquiv (fun p : ℕ × ℕ => expTerm x p.1 * expTerm y p.2)).symm
  have hsig : Summable g :=
    (antidiagSigmaEquiv.summable_iff (f :=
      fun p : ℕ × ℕ => expTerm x p.1 * expTerm y p.2)).mpr hprod_sum
  have hsplit : (∑' p : (Σ k : ℕ, Fin (k + 1)), g p) = ∑' k : ℕ, ∑' a : Fin (k + 1), g ⟨k, a⟩ :=
    Summable.tsum_sigma' (fun k => (hasSum_fintype (fun a : Fin (k + 1) => g ⟨k, a⟩)).summable) hsig
  rw [hreidx, hsplit]
  congr 1
  ext k
  rw [tsum_fintype]
  exact (sum_expTerm_antidiag x y k).symm

lemma expReal_ge_one_add_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 1 + x ≤ expReal x := by
  unfold expReal
  rw [(summable_expTerm x).tsum_eq_zero_add]
  have hs1 : Summable (fun n : ℕ => expTerm x (n + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_expTerm x)
  rw [hs1.tsum_eq_zero_add]
  have htail_nonneg : 0 ≤ ∑' n : ℕ, x ^ (n + 1 + 1) / ((n + 1 + 1).factorial : ℝ) := by
    refine tsum_nonneg fun n => ?_
    exact div_nonneg (pow_nonneg hx _) (le_of_lt (factorial_pos_real _))
  simp only [zero_add, expTerm, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
    Nat.factorial_one]
  linarith

lemma expReal_ge_one_add_sq {x : ℝ} (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 ≤ expReal x := by
  unfold expReal
  have hs0 : Summable (expTerm x) := summable_expTerm x
  have hle : ∑ n ∈ Finset.range 3, expTerm x n ≤ ∑' n : ℕ, expTerm x n :=
    hs0.sum_le_tsum (Finset.range 3) (fun n _ =>
      div_nonneg (pow_nonneg hx n) (le_of_lt (factorial_pos_real n)))
  have hsum : ∑ n ∈ Finset.range 3, expTerm x n = 1 + x + x ^ 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, expTerm,
      Nat.factorial]
    ring
  linarith

lemma expReal_one_gt_163_div_60 : (163 : ℝ) / 60 < expReal 1 := by
  unfold expReal
  have hs0 : Summable (expTerm 1) := summable_expTerm 1
  have hle : ∑ n ∈ Finset.range 7, expTerm 1 n ≤ ∑' n : ℕ, expTerm 1 n :=
    hs0.sum_le_tsum (Finset.range 7) (fun n _ =>
      div_nonneg (pow_nonneg zero_le_one n) (le_of_lt (factorial_pos_real n)))
  have hsum : ∑ n ∈ Finset.range 7, expTerm 1 n = (1957 : ℝ) / 720 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, expTerm,
      Nat.factorial]
    norm_num
  linarith

lemma expReal_pos (x : ℝ) : 0 < expReal x := by
  by_cases hx : 0 ≤ x
  · linarith [expReal_ge_one_add_of_nonneg hx]
  · push Not at hx
    have hmul : expReal x * expReal (-x) = 1 := by
      rw [← expReal_add, add_neg_cancel, expReal_zero]
    have hpos : 0 < expReal (-x) := by
      linarith [expReal_ge_one_add_of_nonneg (by linarith : 0 ≤ -x)]
    nlinarith

lemma expReal_neg (x : ℝ) : expReal (-x) = (expReal x)⁻¹ := by
  have hmul : expReal x * expReal (-x) = 1 := by
    rw [← expReal_add, add_neg_cancel, expReal_zero]
  exact eq_inv_of_mul_eq_one_right hmul

lemma expReal_sub (x y : ℝ) : expReal (x - y) = expReal x / expReal y := by
  rw [sub_eq_add_neg, expReal_add, expReal_neg, div_eq_mul_inv]

lemma expReal_strictMono : StrictMono expReal := by
  intro x y hxy
  have hdiff : 1 < expReal (y - x) := by
    have hge := expReal_ge_one_add_of_nonneg (by linarith : 0 ≤ y - x)
    linarith
  have hpos := expReal_pos x
  have hmul : expReal y = expReal x * expReal (y - x) := by
    rw [← expReal_add]; congr 1; ring
  rw [hmul]
  nlinarith

lemma expReal_mono : Monotone expReal := expReal_strictMono.monotone

lemma one_add_le_expReal (x : ℝ) : 1 + x ≤ expReal x := by
  by_cases hx0 : 0 ≤ x
  · exact expReal_ge_one_add_of_nonneg hx0
  · by_cases hx1 : x ≤ -1
    · linarith [expReal_pos x]
    · push Not at hx0 hx1
      set u := -x
      have hu0 : 0 ≤ u := by linarith
      have hu1 : u < 1 := by linarith
      have hle_geom : expReal u ≤ (1 - u)⁻¹ := by
        rw [← tsum_geometric_of_lt_one hu0 hu1]
        unfold expReal
        refine (summable_expTerm u).tsum_le_tsum (fun n => ?_)
          (summable_geometric_of_lt_one hu0 hu1)
        unfold expTerm
        have hfac : (1 : ℝ) ≤ (n.factorial : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos n)
        exact div_le_self (pow_nonneg hu0 n) hfac
      have h1u : 0 < 1 - u := by linarith
      have hexpu : 0 < expReal u := expReal_pos u
      have hinv : 1 - u ≤ (expReal u)⁻¹ := by
        rw [le_inv_comm₀ h1u hexpu]
        exact hle_geom
      have hneg : (expReal u)⁻¹ = expReal x := by
        rw [← expReal_neg]
        simp [u]
      rw [hneg] at hinv
      linarith

lemma expReal_convex {a b p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    expReal (p * a + (1 - p) * b) ≤ p * expReal a + (1 - p) * expReal b := by
  set m := p * a + (1 - p) * b
  have ha : expReal m * (1 + (a - m)) ≤ expReal a := by
    have h1 := one_add_le_expReal (a - m)
    have h2 : expReal a = expReal m * expReal (a - m) := by
      rw [← expReal_add]; congr 1; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (le_of_lt (expReal_pos m))
  have hb : expReal m * (1 + (b - m)) ≤ expReal b := by
    have h1 := one_add_le_expReal (b - m)
    have h2 : expReal b = expReal m * expReal (b - m) := by
      rw [← expReal_add]; congr 1; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (le_of_lt (expReal_pos m))
  have hcomb :
      p * (expReal m * (1 + (a - m))) + (1 - p) * (expReal m * (1 + (b - m))) ≤
      p * expReal a + (1 - p) * expReal b := by
    exact add_le_add (mul_le_mul_of_nonneg_left ha hp0)
      (mul_le_mul_of_nonneg_left hb (by linarith))
  have hlhs :
      p * (expReal m * (1 + (a - m))) + (1 - p) * (expReal m * (1 + (b - m))) = expReal m := by
    simp only [m]
    ring
  linarith

lemma two_pow_mul_factorial_le_double_factorial (k : ℕ) :
    2 ^ k * k.factorial ≤ (2 * k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1, Nat.factorial_succ, Nat.factorial_succ, pow_succ, Nat.factorial_succ]
    have hstep : 2 * (k + 1) ≤ (2 * k + 1 + 1) * (2 * k + 1) := by nlinarith
    calc 2 ^ k * 2 * ((k + 1) * k.factorial)
        = (2 * (k + 1)) * (2 ^ k * k.factorial) := by ring
      _ ≤ ((2 * k + 1 + 1) * (2 * k + 1)) * (2 * k).factorial :=
          Nat.mul_le_mul hstep ih
      _ = (2 * k + 1 + 1) * ((2 * k + 1) * (2 * k).factorial) := by ring

lemma cosh_le_expReal_sq_div_two (u : ℝ) :
    (expReal u + expReal (-u)) / 2 ≤ expReal (u ^ 2 / 2) := by
  let f : ℕ → ℝ := fun n => expTerm u n + expTerm (-u) n
  have hsum : expReal u + expReal (-u) = ∑' n : ℕ, f n := by
    unfold expReal
    exact ((summable_expTerm u).tsum_add (summable_expTerm (-u))).symm
  have hf_sum : Summable f := (summable_expTerm u).add (summable_expTerm (-u))
  have hs_even : Summable (fun k : ℕ => f (2 * k)) :=
    hf_sum.comp_injective (fun _ _ h => by omega)
  have hs_odd : Summable (fun k : ℕ => f (2 * k + 1)) :=
    hf_sum.comp_injective (fun _ _ h => by omega)
  have hsplit : (∑' k : ℕ, f (2 * k)) + (∑' k : ℕ, f (2 * k + 1)) = ∑' n : ℕ, f n :=
    tsum_even_add_odd hs_even hs_odd
  have hodd_zero : (∑' k : ℕ, f (2 * k + 1)) = 0 := by
    have hz : (fun k : ℕ => f (2 * k + 1)) = fun _ => (0 : ℝ) := by
      ext k
      dsimp only [f, expTerm]
      rw [neg_pow, Odd.neg_one_pow ⟨k, rfl⟩]
      ring
    rw [hz, tsum_zero]
  have heven_eq : (fun k : ℕ => f (2 * k) / 2) =
      fun k : ℕ => u ^ (2 * k) / ((2 * k).factorial : ℝ) := by
    ext k
    dsimp only [f, expTerm]
    rw [neg_pow, Even.neg_one_pow ⟨k, by omega⟩]
    ring
  have hcosh_eq : (expReal u + expReal (-u)) / 2 =
      ∑' k : ℕ, u ^ (2 * k) / ((2 * k).factorial : ℝ) := by
    rw [hsum, ← hsplit, hodd_zero, add_zero, ← tsum_div_const, heven_eq]
  rw [hcosh_eq]
  unfold expReal
  have hse2 : Summable (fun k : ℕ => u ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
    rw [← heven_eq]
    exact hs_even.div_const 2
  refine hse2.tsum_le_tsum (fun k => ?_) (summable_expTerm (u ^ 2 / 2))
  unfold expTerm
  have hpow : (u ^ 2 / 2) ^ k / (k.factorial : ℝ) =
    u ^ (2 * k) / ((2 ^ k * k.factorial : ℕ) : ℝ) := by
    rw [div_pow, ← pow_mul]
    push_cast
    ring
  rw [hpow]
  have hnum : 0 ≤ u ^ (2 * k) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg u) k
  have hden1 : (0 : ℝ) < ((2 ^ k * k.factorial : ℕ) : ℝ) := by positivity
  have hden2 : ((2 ^ k * k.factorial : ℕ) : ℝ) ≤ ((2 * k).factorial : ℝ) := by
    exact_mod_cast two_pow_mul_factorial_le_double_factorial k
  exact div_le_div_of_nonneg_left hnum hden1 hden2

lemma abs_expReal_sub_one_le {h : ℝ} (hh : |h| ≤ 1 / 2) : |expReal h - 1| ≤ 2 * |h| := by
  by_cases h0 : 0 ≤ h
  · have hge : 1 ≤ expReal h := by linarith [one_add_le_expReal h]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg h0]
    have hneg_ge : 1 - h ≤ expReal (-h) := by linarith [one_add_le_expReal (-h)]
    have hmul : expReal h * expReal (-h) = 1 := by
      rw [← expReal_add, add_neg_cancel, expReal_zero]
    have hhalf : 1 / 2 ≤ 1 - h := by rw [abs_of_nonneg h0] at hh; linarith
    have hexph : expReal h * (1 - h) ≤ 1 := by
      calc expReal h * (1 - h) ≤ expReal h * expReal (-h) :=
            mul_le_mul_of_nonneg_left hneg_ge (le_of_lt (expReal_pos h))
        _ = 1 := hmul
    nlinarith
  · push Not at h0
    have hle : expReal h ≤ 1 := by
      rw [← expReal_zero]
      exact expReal_mono (le_of_lt h0)
    rw [abs_of_nonpos (by linarith), abs_of_neg h0]
    linarith [one_add_le_expReal h]

lemma expReal_continuous : Continuous expReal := by
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  refine ⟨min (1 / 2) (ε / (4 * expReal x₀)), by positivity [expReal_pos x₀], ?_⟩
  intro x hx
  rw [Real.dist_eq] at hx ⊢
  have hh1 : |x - x₀| ≤ 1 / 2 := le_of_lt (lt_of_lt_of_le hx (min_le_left _ _))
  have hh2 : |x - x₀| < ε / (4 * expReal x₀) := lt_of_lt_of_le hx (min_le_right _ _)
  have hfac : expReal x - expReal x₀ = expReal x₀ * (expReal (x - x₀) - 1) := by
    have : expReal x = expReal x₀ * expReal (x - x₀) := by
      rw [← expReal_add]; congr 1; ring
    linarith
  rw [hfac, abs_mul, abs_of_pos (expReal_pos x₀)]
  have hbound := abs_expReal_sub_one_le hh1
  have hpos := expReal_pos x₀
  have h1 : expReal x₀ * |expReal (x - x₀) - 1| ≤ expReal x₀ * (2 * |x - x₀|) :=
    mul_le_mul_of_nonneg_left hbound (le_of_lt hpos)
  have h2 : expReal x₀ * (2 * |x - x₀|) < ε / 2 := by
    have := (lt_div_iff₀ (by positivity : 0 < 4 * expReal x₀)).mp hh2
    linarith
  linarith

lemma expReal_surj {y : ℝ} (hy : 0 < y) : ∃ x : ℝ, expReal x = y := by
  set b := max 0 y
  set a := -(max 0 y⁻¹)
  have hab : a ≤ b := by
    have h1 : 0 ≤ max 0 y := le_max_left _ _
    have h2 : 0 ≤ max 0 y⁻¹ := le_max_left _ _
    linarith
  have hfa : expReal a ≤ y := by
    rw [show a = -(max 0 y⁻¹) from rfl, expReal_neg]
    have hge : y⁻¹ ≤ expReal (max 0 y⁻¹) := by
      have := one_add_le_expReal (max 0 y⁻¹)
      have := le_max_right (0 : ℝ) y⁻¹
      linarith
    have hyinv : 0 < y⁻¹ := inv_pos.mpr hy
    have := (inv_le_inv₀ (expReal_pos _) hyinv).mpr hge
    simpa using this
  have hfb : y ≤ expReal b := by
    have := one_add_le_expReal b
    have := le_max_right (0 : ℝ) y
    linarith
  have hmem : y ∈ Set.Icc (expReal a) (expReal b) := ⟨hfa, hfb⟩
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab expReal_continuous.continuousOn hmem
  exact ⟨x, hx⟩

/-- Natural logarithm defined as the unique inverse of `expReal` on `(0, ∞)` (and `0` elsewhere). -/
noncomputable def logReal (y : ℝ) : ℝ :=
  if h : 0 < y then Classical.choose (expReal_surj h) else 0

lemma expReal_logReal {y : ℝ} (hy : 0 < y) : expReal (logReal y) = y := by
  unfold logReal
  rw [dite_eq_left hy]
  exact Classical.choose_spec (expReal_surj hy)

lemma logReal_expReal (x : ℝ) : logReal (expReal x) = x :=
  expReal_strictMono.injective (expReal_logReal (expReal_pos x))

lemma logReal_one : logReal 1 = 0 := by
  rw [← expReal_zero, logReal_expReal]

lemma logReal_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    logReal (a * b) = logReal a + logReal b := by
  apply expReal_strictMono.injective
  rw [expReal_logReal (mul_pos ha hb), expReal_add, expReal_logReal ha, expReal_logReal hb]

lemma logReal_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    logReal (a / b) = logReal a - logReal b := by
  apply expReal_strictMono.injective
  rw [expReal_logReal (div_pos ha hb), expReal_sub, expReal_logReal ha, expReal_logReal hb]

lemma logReal_nonneg {y : ℝ} (hy : 1 ≤ y) : 0 ≤ logReal y := by
  by_contra hlt
  push Not at hlt
  have : expReal (logReal y) < expReal 0 := expReal_strictMono hlt
  rw [expReal_logReal (by linarith), expReal_zero] at this
  linarith

lemma logReal_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : logReal a ≤ logReal b := by
  by_contra hlt
  push Not at hlt
  have : expReal (logReal b) < expReal (logReal a) := expReal_strictMono hlt
  rw [expReal_logReal ha, expReal_logReal (lt_of_lt_of_le ha hab)] at this
  linarith


/-! ## Section 0B: Self-Contained Borel σ-Algebras, Probability Measures, Products, and Lebesgue
Integration -/

/-! ### Section 1: Borel σ-Algebras, Probability Measures, Dyadic Expectation, and Products -/

/-- The Borel σ-algebra generated by open sets of a topological space. -/
@[instance_reducible]
def borelMS (α : Type*) [TopologicalSpace α] : MeasurableSpace α :=
  MeasurableSpace.generateFrom {s : Set α | IsOpen s}

/-- Borel measurable space instance on `ℝ`. -/
scoped instance instMeasurableSpaceReal : MeasurableSpace ℝ := borelMS ℝ

lemma measurableSet_of_isOpen {α : Type*} [TopologicalSpace α] {s : Set α} (hs : IsOpen s) :
    @MeasurableSet α (borelMS α) s :=
  MeasurableSpace.measurableSet_generateFrom hs

lemma measurableSet_of_isClosed {α : Type*} [TopologicalSpace α] {s : Set α} (hs : IsClosed s) :
    @MeasurableSet α (borelMS α) s := by
  simpa using (@measurableSet_of_isOpen α _ sᶜ hs.isOpen_compl).compl

lemma measurable_of_continuous_borel {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} (hf : Continuous f) :
    @Measurable α β (borelMS α) (borelMS β) f := by
  intro s hs
  induction hs with
  | basic t ht => exact measurableSet_of_isOpen (hf.isOpen_preimage t ht)
  | empty => exact @MeasurableSet.empty α (borelMS α)
  | compl t _ ih => exact ih.compl
  | iUnion g _ ih =>
    simpa [Set.preimage_iUnion] using MeasurableSet.iUnion ih

lemma measurableSet_Ioo_real (a b : ℝ) : MeasurableSet (Set.Ioo a b) :=
  measurableSet_of_isOpen isOpen_Ioo

lemma measurableSet_Icc_real (a b : ℝ) : MeasurableSet (Set.Icc a b) :=
  measurableSet_of_isClosed isClosed_Icc

lemma measurableSet_Ici_real (a : ℝ) : MeasurableSet (Set.Ici a) :=
  measurableSet_of_isClosed isClosed_Ici

lemma measurableSet_Ioi_real (a : ℝ) : MeasurableSet (Set.Ioi a) :=
  measurableSet_of_isOpen isOpen_Ioi

lemma measurableSet_Iic_real (a : ℝ) : MeasurableSet (Set.Iic a) :=
  measurableSet_of_isClosed isClosed_Iic

lemma measurableSet_Iio_real (a : ℝ) : MeasurableSet (Set.Iio a) :=
  measurableSet_of_isOpen isOpen_Iio

lemma measurableSet_Ico_real (a b : ℝ) : MeasurableSet (Set.Ico a b) :=
  (measurableSet_Ici_real a).inter (measurableSet_Iio_real b)

lemma measurableSet_singleton_real (a : ℝ) : MeasurableSet ({a} : Set ℝ) :=
  measurableSet_of_isClosed isClosed_singleton

/-- Borel σ-algebra on `Fin n → ℝ` coincides with the product σ-algebra `MeasurableSpace.pi`. -/
lemma borelMS_pi_fin_eq (n : ℕ) :
    borelMS (Fin n → ℝ) = MeasurableSpace.pi := by
  apply le_antisymm
  · refine MeasurableSpace.generateFrom_le fun s hs => ?_
    -- Every open set in `Fin n → ℝ` is a countable union of rational open boxes
    let Q := {q : (Fin n → ℚ) × (Fin n → ℚ) |
      (Set.univ.pi fun i => Set.Ioo (q.1 i : ℝ) (q.2 i : ℝ)) ⊆ s}
    have hs_eq : s = ⋃ q ∈ Q, Set.univ.pi (fun i => Set.Ioo ((q.1 i : ℚ) : ℝ) ((q.2 i : ℚ) : ℝ)) :=
      by
      ext x
      constructor
      · intro hx
        have hs' : IsOpen s := hs
        rw [Metric.isOpen_iff] at hs'
        obtain ⟨ε, hε, hball⟩ := hs' x hx
        have hq : ∀ i : Fin n, ∃ a b : ℚ, (a : ℝ) < x i ∧ x i < (b : ℝ) ∧
            x i - (a : ℝ) < ε ∧ (b : ℝ) - x i < ε := by
          intro i
          obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (sub_lt_self (x i) hε)
          obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (lt_add_of_pos_right (x i) hε)
          exact ⟨a, b, ha2, hb1, by linarith, by linarith⟩
        choose a b ha1 hb1 ha2 hb2 using hq
        refine Set.mem_biUnion (x := (a, b)) ?_ ?_
        · intro y hy
          apply hball
          rw [Metric.mem_ball, dist_pi_lt_iff hε]
          intro i
          have hyi := hy i (Set.mem_univ i)
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hyi.1, hyi.2, ha2 i, hb2 i]
        · intro i _
          exact ⟨ha1 i, hb1 i⟩
      · rintro ⟨_, ⟨q, rfl⟩, _, ⟨hq, rfl⟩, hx⟩
        exact hq hx
    rw [hs_eq]
    refine MeasurableSet.biUnion (Set.to_countable Q) fun q _ => ?_
    exact MeasurableSet.univ_pi fun i => measurableSet_Ioo_real _ _
  · refine iSup_le fun i => MeasurableSpace.comap_le_iff_le_map.mpr ?_
    exact measurable_of_continuous_borel (continuous_apply i)

lemma measurable_of_continuous_fin_real {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : Continuous f) :
    Measurable f := by
  rw [← borelMS_pi_fin_eq n]
  exact measurable_of_continuous_borel hf

/-- Kolmogorov probability measure on a measurable space `(α, m)`. -/
structure ProbMeas (α : Type*) [MeasurableSpace α] where
  /-- Measure assigned to each subset of `α`. -/
  toFun : Set α → ℝ≥0∞
  empty : toFun ∅ = 0
  univ : toFun Set.univ = 1
  m_iUnion : ∀ f : ℕ → Set α, (∀ n, MeasurableSet (f n)) →
    Pairwise (Disjoint on f) → toFun (⋃ n, f n) = ∑' n, toFun (f n)

instance instCoeFunProbMeas {α : Type*} [MeasurableSpace α] :
    CoeFun (ProbMeas α) (fun _ => Set α → ℝ≥0∞) :=
  ⟨ProbMeas.toFun⟩

namespace ProbMeas

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : ProbMeas α)

lemma union_disjoint {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hd : Disjoint s t) : μ (s ∪ t) = μ s + μ t := by
  let f : ℕ → Set α := fun n => match n with | 0 => s | 1 => t | _ + 2 => ∅
  have hf_m : ∀ n, MeasurableSet (f n) := by
    rintro (_ | _ | _)
    · exact hs
    · exact ht
    · exact MeasurableSet.empty
  have hf_d : Pairwise (Disjoint on f) := by
    intro i j hij
    rcases i with _ | _ | i <;> rcases j with _ | _ | j
    · exact (hij rfl).elim
    · exact hd
    · exact disjoint_empty _
    · exact hd.symm
    · exact (hij rfl).elim
    · exact disjoint_empty _
    · exact empty_disjoint _
    · exact empty_disjoint _
    · exact empty_disjoint _
  have hunion : (⋃ n, f n) = s ∪ t := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨_ | _ | n, hx⟩
      · exact Or.inl hx
      · exact Or.inr hx
      · exact hx.elim
    · rintro (hx | hx)
      · exact ⟨0, hx⟩
      · exact ⟨1, hx⟩
  rw [← hunion, μ.m_iUnion f hf_m hf_d]
  rw [tsum_eq_sum (s := {0, 1})]
  · simp [f]
  · intro b hb
    rcases b with _ | _ | b
    · simp at hb
    · simp at hb
    · exact μ.empty

lemma mono {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) (h : s ⊆ t) :
    μ s ≤ μ t := by
  have heq : t = s ∪ (t \ s) := (Set.union_sdiff_cancel h).symm
  rw [heq, μ.union_disjoint hs (ht.diff hs) disjoint_sdiff_self_right]
  exact le_self_add

lemma le_one {s : Set α} (hs : MeasurableSet s) : μ s ≤ 1 := by
  calc μ s ≤ μ Set.univ := μ.mono hs MeasurableSet.univ (Set.subset_univ s)
    _ = 1 := μ.univ

lemma ne_top {s : Set α} (hs : MeasurableSet s) : μ s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (μ.le_one hs)

lemma add_compl {s : Set α} (hs : MeasurableSet s) : μ s + μ sᶜ = 1 := by
  rw [← μ.union_disjoint hs hs.compl disjoint_compl_right, Set.union_compl_self, μ.univ]

lemma compl_eq {s : Set α} (hs : MeasurableSet s) : μ sᶜ = 1 - μ s := by
  have h : μ sᶜ + μ s = 1 := by rw [add_comm, μ.add_compl hs]
  exact ENNReal.eq_sub_of_add_eq (μ.ne_top hs) h

lemma diff_eq {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) (h : t ⊆ s) :
    μ (s \ t) = μ s - μ t := by
  have heq : s = t ∪ (s \ t) := (Set.union_sdiff_cancel h).symm
  have hadd : μ (s \ t) + μ t = μ s := by
    rw [add_comm, ← μ.union_disjoint ht (hs.diff ht) disjoint_sdiff_self_right, ← heq]
  exact ENNReal.eq_sub_of_add_eq (μ.ne_top ht) hadd

lemma biUnion_finset_disjoint {ι : Type*} (I : Finset ι) (f : ι → Set α)
    (hm : ∀ i ∈ I, MeasurableSet (f i)) (hd : (I : Set ι).PairwiseDisjoint f) :
    μ (⋃ i ∈ I, f i) = ∑ i ∈ I, μ (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [μ.empty]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hma : MeasurableSet (f a) := hm a (Finset.mem_insert_self a s)
    have hms : MeasurableSet (⋃ i ∈ s, f i) :=
      MeasurableSet.biUnion s.countable_toSet fun i hi => hm i (Finset.mem_insert_of_mem hi)
    have hdisj : Disjoint (f a) (⋃ i ∈ s, f i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hd (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    rw [μ.union_disjoint hma hms hdisj, ih]
    · intro i hi; exact hm i (Finset.mem_insert_of_mem hi)
    · exact hd.subset (Finset.subset_insert a s)

lemma iUnion_le (f : ℕ → Set α) (hf : ∀ n, MeasurableSet (f n)) :
    μ (⋃ n, f n) ≤ ∑' n, μ (f n) := by
  let g : ℕ → Set α := fun n => f n \ ⋃ k < n, f k
  have hgm : ∀ n, MeasurableSet (g n) := fun n =>
    (hf n).diff (MeasurableSet.biUnion (Set.to_countable _) fun k _ => hf k)
  have hgd : Pairwise (Disjoint on g) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    change Disjoint (g i) (g j)
    rw [Set.disjoint_left]
    intro x hxi hxj
    exact hxj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hxi.1⟩)
  have hunion : (⋃ n, g n) = ⋃ n, f n := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hxn⟩; exact ⟨n, hxn.1⟩
    · intro hx
      classical
      let n := Nat.find hx
      refine ⟨n, Nat.find_spec hx, ?_⟩
      simp only [Set.mem_iUnion, not_exists]
      intro k hk hxk
      exact Nat.find_min hx hk hxk
  rw [← hunion, μ.m_iUnion g hgm hgd]
  exact tsum_le_tsum fun n => μ.mono (hgm n) (hf n) Set.sdiff_subset

lemma biUnion_finset_le {ι : Type*} (I : Finset ι) (f : ι → Set α)
    (hm : ∀ i ∈ I, MeasurableSet (f i)) :
    μ (⋃ i ∈ I, f i) ≤ ∑ i ∈ I, μ (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [μ.empty]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hma : MeasurableSet (f a) := hm a (Finset.mem_insert_self a s)
    have hms : MeasurableSet (⋃ i ∈ s, f i) :=
      MeasurableSet.biUnion s.countable_toSet fun i hi => hm i (Finset.mem_insert_of_mem hi)
    have hsub : f a ∪ (⋃ i ∈ s, f i) = f a ∪ ((⋃ i ∈ s, f i) \ f a) := by
      ext x; by_cases hx : x ∈ f a <;> simp [hx]
    rw [hsub, μ.union_disjoint hma (hms.diff hma) disjoint_sdiff_self_right]
    calc μ (f a) + μ ((⋃ i ∈ s, f i) \ f a)
        ≤ μ (f a) + μ (⋃ i ∈ s, f i) := by
          gcongr
          exact μ.mono (hms.diff hma) hms Set.sdiff_subset
      _ ≤ μ (f a) + ∑ i ∈ s, μ (f i) := by
          gcongr
          exact ih (fun i hi => hm i (Finset.mem_insert_of_mem hi))

lemma iUnion_eq_iSup_of_monotone (f : ℕ → Set α) (hf : ∀ n, MeasurableSet (f n))
    (hmono : Monotone f) : μ (⋃ n, f n) = ⨆ n, μ (f n) := by
  apply le_antisymm
  · let g : ℕ → Set α := fun n => match n with | 0 => f 0 | k + 1 => f (k + 1) \ f k
    have hgm : ∀ n, MeasurableSet (g n) := by
      rintro (_ | k)
      · exact hf 0
      · exact (hf (k + 1)).diff (hf k)
    have hgd : Pairwise (Disjoint on g) := by
      intro i j hij
      wlog hlt : i < j generalizing i j
      · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
      rcases j with _ | j
      · omega
      change Disjoint (g i) (g (j + 1))
      rw [Set.disjoint_left]
      intro x hxi hxj
      have hsub : g i ⊆ f j := by
        rcases i with _ | i
        · exact hmono (Nat.zero_le j)
        · exact Set.sdiff_subset.trans (hmono (Nat.lt_succ_iff.mp hlt))
      exact hxj.2 (hsub hxi)
    have hunion : (⋃ n, g n) = ⋃ n, f n := by
      ext x
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨_ | k, hx⟩
        · exact ⟨0, hx⟩
        · exact ⟨k + 1, hx.1⟩
      · intro hx
        classical
        generalize hfind : Nat.find hx = n
        have hspec : x ∈ f n := hfind ▸ Nat.find_spec hx
        rcases n with _ | k
        · exact ⟨0, hspec⟩
        · refine ⟨k + 1, hspec, ?_⟩
          exact Nat.find_min hx (by omega)
    have hsum_range : ∀ N, ∑ k ∈ Finset.range (N + 1), μ (g k) = μ (f N) := by
      intro N
      induction N with
      | zero => simp [g]
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have heq : f (N + 1) = f N ∪ g (N + 1) := by
          ext x
          by_cases hx : x ∈ f N
          · simp [hx, hmono (Nat.le_succ N) hx]
          · simp [g, hx]
        rw [heq, μ.union_disjoint (hf N) (hgm (N + 1)) disjoint_sdiff_self_right]
    rw [← hunion, μ.m_iUnion g hgm hgd, ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N => ?_
    rcases N with _ | N
    · simp
    · rw [hsum_range N]
      exact le_iSup (fun n => μ (f n)) N
  · exact iSup_le fun n => μ.mono (hf n) (MeasurableSet.iUnion hf) (Set.subset_iUnion f n)

lemma iInter_eq_iInf_of_antitone (f : ℕ → Set α) (hf : ∀ n, MeasurableSet (f n))
    (hanti : Antitone f) : μ (⋂ n, f n) = ⨅ n, μ (f n) := by
  have hc : ∀ n, MeasurableSet (f n)ᶜ := fun n => (hf n).compl
  have hmc : Monotone (fun n => (f n)ᶜ) := fun i j hij => Set.compl_subset_compl.mpr (hanti hij)
  have hu := μ.iUnion_eq_iSup_of_monotone (fun n => (f n)ᶜ) hc hmc
  rw [← Set.compl_iInter, μ.compl_eq (MeasurableSet.iInter hf)] at hu
  have hstep : 1 - μ (⋂ n, f n) = 1 - ⨅ n, μ (f n) := by
    rw [hu]
    have h1 : ∀ n, μ (f n)ᶜ = 1 - μ (f n) := fun n => μ.compl_eq (hf n)
    simp_rw [h1]
    apply le_antisymm
    · exact iSup_le fun n => tsub_le_tsub_left (iInf_le (fun m => μ (f m)) n) (1 : ℝ≥0∞)
    · rw [tsub_le_iff_right]
      by_contra hlt
      push Not at hlt
      have hle : ∀ n, 1 - μ (f n) ≤ ⨆ k, (1 - μ (f k)) :=
        fun n => le_iSup (fun k => (1 : ℝ≥0∞) - μ (f k)) n
      have hge : ∀ n, 1 - (⨆ k, (1 - μ (f k))) ≤ μ (f n) := by
        intro n
        rw [tsub_le_iff_right]
        calc (1 : ℝ≥0∞) = (1 - μ (f n)) + μ (f n) := (tsub_add_cancel_of_le (μ.le_one (hf n))).symm
          _ ≤ (⨆ k, (1 - μ (f k))) + μ (f n) := add_le_add_left (hle n) _
          _ = μ (f n) + ⨆ k, (1 - μ (f k)) := add_comm _ _
      have hinf : 1 - (⨆ k, (1 - μ (f k))) ≤ ⨅ n, μ (f n) := le_iInf hge
      have hsum : (1 : ℝ≥0∞) ≤ (⨆ k, (1 - μ (f k))) + ⨅ n, μ (f n) := by
        calc (1 : ℝ≥0∞) = (⨆ k, (1 - μ (f k))) + (1 - ⨆ k, (1 - μ (f k))) := by
              rw [add_comm, tsub_add_cancel_of_le (iSup_le fun _ => tsub_le_self)]
          _ ≤ (⨆ k, (1 - μ (f k))) + ⨅ n, μ (f n) := add_le_add_right hinf _
      exact not_lt_of_ge hsum hlt
  have hfin1 : μ (⋂ n, f n) ≤ 1 := μ.le_one (MeasurableSet.iInter hf)
  have hfin2 : (⨅ n, μ (f n)) ≤ 1 := (iInf_le _ 0).trans (μ.le_one (hf 0))
  have hadd : (1 - μ (⋂ n, f n)) + μ (⋂ n, f n) = (1 - ⨅ n, μ (f n)) + ⨅ n, μ (f n) := by
    rw [tsub_add_cancel_of_le hfin1, tsub_add_cancel_of_le hfin2]
  rw [hstep] at hadd
  exact (ENNReal.add_right_inj (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)).mp hadd

/-- Pushforward of a probability measure along a measurable map. -/
def map (e : α → β) (he : Measurable e) : ProbMeas β where
  toFun s := μ (e ⁻¹' s)
  empty := by simp [μ.empty]
  univ := by simp [μ.univ]
  m_iUnion f hf hd := by
    rw [Set.preimage_iUnion]
    exact μ.m_iUnion (fun n => e ⁻¹' f n) (fun n => he (hf n))
      (fun i j hij => (hd hij).preimage e)

/-- Dirac probability measure concentrated at a point. -/
noncomputable def dirac (x : α) : ProbMeas α where
  toFun s := by classical exact if x ∈ s then 1 else 0
  empty := by simp
  univ := by simp
  m_iUnion f _ hd := by
    classical
    by_cases hx : ∃ n, x ∈ f n
    · obtain ⟨n, hxn⟩ := hx
      rw [ite_eq_left (Set.mem_iUnion.mpr ⟨n, hxn⟩)]
      rw [tsum_eq_single n]
      · simp [hxn]
      · intro k hkn
        have hdisj := hd hkn
        have hxnk : x ∉ f k := fun hxk => Set.disjoint_left.mp hdisj hxk hxn
        simp [hxnk]
    · rw [ite_eq_right (by simpa using hx)]
      have hall : ∀ n, (if x ∈ f n then (1 : ℝ≥0∞) else 0) = 0 := by
        intro n
        exact ite_eq_right fun hxn => hx ⟨n, hxn⟩
      simp [hall]

/-- Uniform probability measure on a nonempty finite discrete measurable space. -/
noncomputable def uniformFintype (γ : Type*) [Fintype γ] [Nonempty γ]
    [MeasurableSpace γ] : ProbMeas γ where
  toFun s := by
    classical
    exact ((Fintype.card γ : ℝ≥0∞)⁻¹) * ∑ x : γ, (dirac x) s
  empty := by simp [dirac]
  univ := by
    classical
    simp only [dirac, Set.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)
  m_iUnion f hf hd := by
    classical
    simp_rw [fun x : γ => (dirac x).m_iUnion f hf hd]
    rw [ENNReal.tsum_mul_left]
    congr 1
    exact (Summable.tsum_finsetSum (s := Finset.univ) fun _ _ => CompleteLattice.summable).symm

/-- Uniqueness of probability measures agreeing on a π-system generating the σ-algebra. -/
lemma ext_of_piSystem {μ₁ μ₂ : ProbMeas α} {C : Set (Set α)}
    (hgen : ‹MeasurableSpace α› = MeasurableSpace.generateFrom C)
    (hpi : IsPiSystem C)
    (heq : ∀ s ∈ C, μ₁ s = μ₂ s) :
    ∀ s, MeasurableSet s → μ₁ s = μ₂ s := by
  refine MeasurableSpace.induction_on_inter hgen hpi (by rw [μ₁.empty, μ₂.empty])
    (fun t ht => heq t ht) (fun t htm ih => ?_) (fun f hfd hfm ih => ?_)
  · rw [μ₁.compl_eq htm, μ₂.compl_eq htm, ih]
  · rw [μ₁.m_iUnion f hfm hfd, μ₂.m_iUnion f hfm hfd]
    exact tsum_congr ih

end ProbMeas

/-! #### Bounded `[0, 1]`-Valued Measurable Functions and Dyadic Expectation -/

/-- A `[0, 1]`-valued function whose upper level sets `{c ≤ f x}` and `{c < f x}` are measurable. -/
def IsUnitMeasurable {α : Type*} [MeasurableSpace α] (f : α → ℝ≥0∞) : Prop :=
  (∀ x, f x ≤ 1) ∧
  (∀ c : ℝ≥0∞, MeasurableSet {x | c ≤ f x}) ∧
  (∀ c : ℝ≥0∞, MeasurableSet {x | c < f x})

namespace IsUnitMeasurable

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

lemma of_const (c : ℝ≥0∞) (hc : c ≤ 1) : IsUnitMeasurable (fun _ : α => c) := by
  refine ⟨fun _ => hc, fun a => ?_, fun a => ?_⟩
  · by_cases h : a ≤ c <;> simp [h]
  · by_cases h : a < c <;> simp [h]

open Classical in
lemma of_indicator {s : Set α} (hs : MeasurableSet s) (c : ℝ≥0∞) (hc : c ≤ 1) :
    IsUnitMeasurable (fun x => if x ∈ s then c else 0) := by
  refine ⟨fun x => by dsimp only; split_ifs <;> simp [hc], fun a => ?_, fun a => ?_⟩
  · by_cases h0 : a = 0
    · subst h0; simp
    · by_cases hac : a ≤ c
      · have : {x | a ≤ if x ∈ s then c else 0} = s := by
          ext x; by_cases hx : x ∈ s <;> simp [hx, hac, h0]
        rw [this]; exact hs
      · have : {x | a ≤ if x ∈ s then c else 0} = ∅ := by
          ext x; by_cases hx : x ∈ s <;> simp [hx, hac, h0]
        rw [this]; exact MeasurableSet.empty
  · by_cases hac : a < c
    · have : {x | a < if x ∈ s then c else 0} = s := by
        ext x; by_cases hx : x ∈ s <;> simp [hx, hac]
      rw [this]; exact hs
    · have : {x | a < if x ∈ s then c else 0} = ∅ := by
        ext x; by_cases hx : x ∈ s <;> simp [hx, hac]
      rw [this]; exact MeasurableSet.empty

lemma comp {f : β → ℝ≥0∞} {e : α → β} (hf : IsUnitMeasurable f) (he : Measurable e) :
    IsUnitMeasurable (fun x => f (e x)) :=
  ⟨fun x => hf.1 (e x), fun c => he (hf.2.1 c), fun c => he (hf.2.2 c)⟩

lemma one_sub {f : α → ℝ≥0∞} (hf : IsUnitMeasurable f) :
    IsUnitMeasurable (fun x => 1 - f x) := by
  refine ⟨fun _ => tsub_le_self, fun c => ?_, fun c => ?_⟩
  · by_cases hc : c ≤ 1
    · have : {x | c ≤ 1 - f x} = {x | 1 - c < f x}ᶜ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
        have hf1 : f x ≤ 1 := hf.1 x
        have h1ne : (1 : ℝ≥0∞) ≠ ⊤ := ENNReal.one_ne_top
        have hfxne : f x ≠ ⊤ := ne_top_of_le_ne_top h1ne hf1
        have hcne : c ≠ ⊤ := ne_top_of_le_ne_top h1ne hc
        constructor
        · intro h
          rw [ENNReal.le_sub_iff_add_le_right hfxne hf1] at h
          rw [ENNReal.le_sub_iff_add_le_right hcne hc]
          rwa [add_comm]
        · intro h
          rw [ENNReal.le_sub_iff_add_le_right hcne hc] at h
          rw [ENNReal.le_sub_iff_add_le_right hfxne hf1]
          rwa [add_comm]
      rw [this]; exact (hf.2.2 (1 - c)).compl
    · have : {x | c ≤ 1 - f x} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact lt_of_le_of_lt tsub_le_self (not_le.mp hc)
      rw [this]; exact MeasurableSet.empty
  · by_cases hc : c < 1
    · have : {x | c < 1 - f x} = {x | 1 - c ≤ f x}ᶜ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
        have hf1 : f x ≤ 1 := hf.1 x
        have hfxne : f x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hf1
        have hcne : c ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hc le_top)
        have h1c_ne : 1 - c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
        have h1f_ne : 1 - f x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
        rw [← ENNReal.toReal_lt_toReal hcne h1f_ne, ← ENNReal.toReal_lt_toReal hfxne h1c_ne,
          ENNReal.toReal_sub_of_le hf1 ENNReal.one_ne_top,
          ENNReal.toReal_sub_of_le hc.le ENNReal.one_ne_top]
        constructor <;> intro h <;> linarith
      rw [this]; exact (hf.2.1 (1 - c)).compl
    · have : {x | c < 1 - f x} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact le_trans tsub_le_self (not_lt.mp hc)
      rw [this]; exact MeasurableSet.empty

lemma iSup {f : ℕ → α → ℝ≥0∞} (hf : ∀ n, IsUnitMeasurable (f n)) :
    IsUnitMeasurable (fun x => ⨆ n, f n x) := by
  have hle : ∀ x, (⨆ n, f n x) ≤ 1 := fun x => iSup_le fun n => (hf n).1 x
  have hlt : ∀ c : ℝ≥0∞, MeasurableSet {x | c < ⨆ n, f n x} := by
    intro c
    have : {x | c < ⨆ n, f n x} = ⋃ n, {x | c < f n x} := by
      ext x; simp [lt_iSup_iff]
    rw [this]; exact MeasurableSet.iUnion fun n => (hf n).2.2 c
  refine ⟨hle, fun c => ?_, hlt⟩
  by_cases hc0 : c = 0
  · subst hc0; simp
  · by_cases hctop : c = ⊤
    · subst hctop
      have : {x | (⊤ : ℝ≥0∞) ≤ ⨆ n, f n x} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact lt_of_le_of_lt (hle x) ENNReal.one_lt_top
      rw [this]; exact MeasurableSet.empty
    · have : {x | c ≤ ⨆ n, f n x} = ⋂ k : ℕ, {x | c - ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ < ⨆ n, f n x} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        constructor
        · intro h k
          refine lt_of_lt_of_le ?_ h
          exact ENNReal.sub_lt_self hctop hc0 (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
        · intro h
          by_contra hlt'
          push Not at hlt'
          obtain ⟨k, hk⟩ : ∃ k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ < c - ⨆ n, f n x := by
            have hpos : 0 < c - ⨆ n, f n x := tsub_pos_of_lt hlt'
            have hne : c - ⨆ n, f n x ≠ ⊤ := ne_top_of_le_ne_top hctop tsub_le_self
            obtain ⟨k, hk⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hpos.ne' hne)
            refine ⟨k, ?_⟩
            have hcast : ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
              rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
              congr 1; norm_cast
            rw [hcast, ← ENNReal.ofReal_toReal hne]
            exact ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hpos.ne' hne) |>.mpr hk
          have hcontra := h k
          have hsub : (⨆ n, f n x) ≤ c - ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
            have h1 : (⨆ n, f n x) + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ c := by
              have hle1 : ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ c - ⨆ n, f n x := hk.le
              have hne_s : (⨆ n, f n x) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hle x)
              calc (⨆ n, f n x) + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹
                  ≤ (⨆ n, f n x) + (c - ⨆ n, f n x) := add_le_add_right hle1 _
                _ = c := add_tsub_cancel_of_le hlt'.le
            exact ENNReal.le_sub_of_add_le_right (ENNReal.inv_ne_top.mpr (by simp)) h1
          exact not_lt_of_ge hsub hcontra
      rw [this]; exact MeasurableSet.iInter fun k => hlt _

lemma iInf {f : ℕ → α → ℝ≥0∞} (hf : ∀ n, IsUnitMeasurable (f n)) :
    IsUnitMeasurable (fun x => ⨅ n, f n x) := by
  have h1 : (fun x => ⨅ n, f n x) = fun x => 1 - (⨆ n, (1 - f n x)) := by
    ext x
    have hfin : (⨅ n, f n x) ≤ 1 := (iInf_le (fun n => f n x) 0).trans ((hf 0).1 x)
    have hsup : (⨆ n, (1 - f n x)) = 1 - ⨅ n, f n x := by
      apply le_antisymm
      · exact iSup_le fun n => tsub_le_tsub_left (iInf_le (fun m => f m x) n) (1 : ℝ≥0∞)
      · rw [tsub_le_iff_right]
        by_contra hlt
        push Not at hlt
        have hge : ∀ n, 1 - (⨆ k, (1 - f k x)) ≤ f n x := by
          intro n
          rw [tsub_le_iff_right]
          calc (1 : ℝ≥0∞) = (1 - f n x) + f n x := (tsub_add_cancel_of_le ((hf n).1 x)).symm
            _ ≤ (⨆ k, (1 - f k x)) + f n x := add_le_add_left (le_iSup (fun k => 1 - f k x) n) _
            _ = f n x + ⨆ k, (1 - f k x) := add_comm _ _
        have hsum : (1 : ℝ≥0∞) ≤ (⨆ k, (1 - f k x)) + ⨅ n, f n x := by
          calc (1 : ℝ≥0∞) = (⨆ k, (1 - f k x)) + (1 - ⨆ k, (1 - f k x)) := by
                rw [add_comm, tsub_add_cancel_of_le (iSup_le fun _ => tsub_le_self)]
            _ ≤ (⨆ k, (1 - f k x)) + ⨅ n, f n x := add_le_add_right (le_iInf hge) _
        exact not_lt_of_ge hsum hlt
    rw [hsup]
    have hadd : (1 - (1 - ⨅ n, f n x)) + (1 - ⨅ n, f n x) = (⨅ n, f n x) + (1 - ⨅ n, f n x) := by
      rw [tsub_add_cancel_of_le tsub_le_self, add_comm, tsub_add_cancel_of_le hfin]
    exact ((ENNReal.add_left_inj (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)).mp
      hadd).symm
  rw [h1]
  exact (iSup fun n => (hf n).one_sub).one_sub


end IsUnitMeasurable
end SolveAll.LinearSubspaceFiniteSampleFWERPower

end

end Papers.subspace_detection_fwer
