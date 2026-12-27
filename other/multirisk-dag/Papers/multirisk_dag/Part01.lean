module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Graph-Structured Multiple Risk Control via Iterative Score Thresholding",
Hexagon 2612.01051v1 (30 November 2026), https://hexagonmath.org/2612.01051v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/multirisk-dag-lean/tree/057c9e5bc11d43a2172bc567cdeacb096b2f16a1
-/

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases

/-!
# Graph-Structured Multiple Risk Control via Iterative Score Thresholding (Part 1)

Part 1 of 10 of the Lean 4 formalization of Hexagon `2612.01051v1`.
-/

namespace Papers.multirisk_dag

@[expose] public section

open scoped BigOperators
open Filter Topology

namespace SolveAll.GraphStructuredMultipleRiskControl

/-!
## Section 1: Elementary Real Exponential, Logarithm, Fractional Powers, Borel Measurability,
## Daniell-Stone Probability Space, and Hoeffding Concentration
-/

section ElementaryAnalysis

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

/-- Real power `x ^ p` defined via `expReal (p * logReal x)` for `x > 0`. -/
noncomputable def rpowReal (x p : ℝ) : ℝ :=
  if 0 < x then expReal (p * logReal x) else if p = 0 then 1 else 0

lemma rpowReal_of_pos {x : ℝ} (hx : 0 < x) (p : ℝ) :
    rpowReal x p = expReal (p * logReal x) := by
  simp [rpowReal, hx]

lemma rpowReal_nonneg {x : ℝ} (p : ℝ) : 0 ≤ rpowReal x p := by
  unfold rpowReal
  split_ifs
  · exact le_of_lt (expReal_pos _)
  · norm_num
  · norm_num

lemma rpowReal_zero_of_pos {p : ℝ} (hp : 0 < p) : rpowReal 0 p = 0 := by
  simp [rpowReal, ne_of_gt hp]

lemma rpowReal_one (p : ℝ) : rpowReal 1 p = 1 := by
  simp [rpowReal, logReal_one, expReal_zero]

lemma rpowReal_rpowReal {x : ℝ} (hx : 0 ≤ x) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    rpowReal (rpowReal x p) q = rpowReal x (p * q) := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp [rpowReal_zero_of_pos hp, rpowReal_zero_of_pos hq,
      rpowReal_zero_of_pos (mul_pos hp hq)]
  · rw [rpowReal_of_pos hpos, rpowReal_of_pos (expReal_pos _), logReal_expReal,
      rpowReal_of_pos hpos]
    congr 1; ring

lemma rpowReal_inv_cancel {x : ℝ} (hx : 0 ≤ x) {p : ℝ} (hp : 0 < p) :
    rpowReal (rpowReal x (1 / p)) p = x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · rw [rpowReal_zero_of_pos (one_div_pos.mpr hp), rpowReal_zero_of_pos hp]
  · rw [rpowReal_rpowReal hx (one_div_pos.mpr hp) hp, one_div_mul_cancel (ne_of_gt hp),
      rpowReal_of_pos hpos, one_mul, expReal_logReal hpos]

lemma rpowReal_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {p : ℝ} (hp : 0 < p) :
    rpowReal (x * y) p = rpowReal x p * rpowReal y p := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp [rpowReal_zero_of_pos hp]
  · rcases eq_or_lt_of_le hy with rfl | hypos
    · simp [rpowReal_zero_of_pos hp]
    · rw [rpowReal_of_pos (mul_pos hxpos hypos), rpowReal_of_pos hxpos, rpowReal_of_pos hypos,
        logReal_mul hxpos hypos, mul_add, expReal_add]

lemma rpowReal_le_rpowReal {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) {p : ℝ} (hp : 0 < p) :
    rpowReal x p ≤ rpowReal y p := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · rw [rpowReal_zero_of_pos hp]
    exact rpowReal_nonneg p
  · have hypos : 0 < y := lt_of_lt_of_le hxpos hxy
    rw [rpowReal_of_pos hxpos, rpowReal_of_pos hypos]
    exact expReal_mono (mul_le_mul_of_nonneg_left (logReal_mono hxpos hxy) (le_of_lt hp))

lemma rpowReal_le_rpowReal_of_exponent_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) : rpowReal x q ≤ rpowReal x p := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · rw [rpowReal_zero_of_pos hp, rpowReal_zero_of_pos (lt_of_lt_of_le hp hpq)]
  · rw [rpowReal_of_pos hxpos, rpowReal_of_pos hxpos]
    have hlog : logReal x ≤ 0 := by
      rw [← logReal_one]
      exact logReal_mono hxpos hx1
    exact expReal_mono (by nlinarith)

lemma rpowReal_le_rpowReal_of_exponent_le {x : ℝ} (hx1 : 1 ≤ x)
    {p q : ℝ} (hpq : p ≤ q) : rpowReal x p ≤ rpowReal x q := by
  have hxpos : 0 < x := by linarith
  rw [rpowReal_of_pos hxpos, rpowReal_of_pos hxpos]
  exact expReal_mono (mul_le_mul_of_nonneg_right hpq (logReal_nonneg hx1))

lemma rpowReal_one_self {x : ℝ} (hx : 0 ≤ x) : rpowReal x 1 = x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · exact rpowReal_zero_of_pos one_pos
  · rw [rpowReal_of_pos hpos, one_mul, expReal_logReal hpos]

end ElementaryAnalysis

/-!
### Borel σ-Algebra on ℝ and Daniell-Stone Probability Space
-/

section ProbabilityInfrastructure

/-- Standard Borel σ-algebra on `ℝ`, generated by open subsets. -/
@[instance_reducible]
def borelReal : MeasurableSpace ℝ := MeasurableSpace.generateFrom {s : Set ℝ | IsOpen s}

/-- Auxiliary definition `instBorelReal`. -/
scoped instance instBorelReal : MeasurableSpace ℝ := borelReal

lemma measurableSet_of_isOpen {s : Set ℝ} (hs : IsOpen s) : MeasurableSet s :=
  MeasurableSpace.measurableSet_generateFrom hs

lemma measurableSet_Iio_real (c : ℝ) : MeasurableSet (Set.Iio c) :=
  measurableSet_of_isOpen isOpen_Iio

lemma measurableSet_Ioi_real (c : ℝ) : MeasurableSet (Set.Ioi c) :=
  measurableSet_of_isOpen isOpen_Ioi

lemma measurableSet_Iic_real (c : ℝ) : MeasurableSet (Set.Iic c) := by
  have : Set.Iic c = (Set.Ioi c)ᶜ := by ext x; simp
  rw [this]
  exact (measurableSet_Ioi_real c).compl

lemma measurableSet_Ici_real (c : ℝ) : MeasurableSet (Set.Ici c) := by
  have : Set.Ici c = (Set.Iio c)ᶜ := by ext x; simp
  rw [this]
  exact (measurableSet_Iio_real c).compl

lemma measurable_of_isOpen_preimage {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ}
    (h : ∀ c : ℝ, MeasurableSet {ω | f ω < c}) : Measurable f := by
  -- Every open subset of ℝ is a countable union of open rational intervals (q, r)
  refine measurable_generateFrom fun U hU => ?_
  have hgt : ∀ c : ℝ, MeasurableSet {ω | c < f ω} := by
    intro c
    have heq : {ω | c < f ω} = (⋂ n : ℕ, {ω | f ω < c + 1 / ((n : ℝ) + 1)})ᶜ := by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_iInter, Set.mem_ofPred_eq, not_forall, not_lt]
      constructor
      · intro hlt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [heq]
    exact (MeasurableSet.iInter fun (n : ℕ) => h (c + 1 / ((n : ℝ) + 1))).compl
  -- Express U as a countable union of rational open intervals contained in U
  have hUopen : IsOpen U := hU
  let Q := {p : ℚ × ℚ // Set.Ioo (p.1 : ℝ) (p.2 : ℝ) ⊆ U}
  have hUeq : f ⁻¹' U = ⋃ p : Q, ({ω | (p.val.1 : ℝ) < f ω} ∩ {ω | f ω < (p.val.2 : ℝ)}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hω
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUopen (f ω) hω
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show f ω - ε < f ω by linarith)
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show f ω < f ω + ε by linarith)
      refine ⟨⟨(q, r), fun y hy => hball ?_⟩, hq2, hr1⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · rintro ⟨⟨⟨q, r⟩, hsub⟩, h1, h2⟩
      exact hsub ⟨h1, h2⟩
  rw [hUeq]
  exact MeasurableSet.iUnion fun p => (hgt _).inter (h _)

lemma measurable_continuous_comp {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ} {φ : ℝ → ℝ}
    (hf : Measurable f) (hφ : Continuous φ) : Measurable (fun ω => φ (f ω)) := by
  refine measurable_generateFrom fun U hU => ?_
  have hpre : (fun ω => φ (f ω)) ⁻¹' U = f ⁻¹' (φ ⁻¹' U) := rfl
  rw [hpre]
  exact hf (measurableSet_of_isOpen (hφ.isOpen_preimage U hU))

lemma measurableSet_lt_real {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) : MeasurableSet {ω | f ω < g ω} := by
  have heq : {ω | f ω < g ω} = ⋃ q : ℚ, ({ω | f ω < (q : ℝ)} ∩ {ω | (q : ℝ) < g ω}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h; exact exists_rat_btwn h
    · rintro ⟨q, h1, h2⟩; linarith
  rw [heq]
  exact MeasurableSet.iUnion fun q =>
    (hf (measurableSet_Iio_real (q : ℝ))).inter (hg (measurableSet_Ioi_real (q : ℝ)))

lemma measurableSet_le_real {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) : MeasurableSet {ω | f ω ≤ g ω} := by
  have : {ω | f ω ≤ g ω} = {ω | g ω < f ω}ᶜ := by ext ω; simp
  rw [this]
  exact (measurableSet_lt_real hg hf).compl

lemma measurable_add_real {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun ω => f ω + g ω) := by
  refine measurable_of_isOpen_preimage fun c => ?_
  have heq : {ω | f ω + g ω < c} = ⋃ q : ℚ, ({ω | f ω < (q : ℝ)} ∩ {ω | g ω < c - (q : ℝ)}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show f ω < c - g ω by linarith)
      exact ⟨q, hq1, by linarith⟩
    · rintro ⟨q, h1, h2⟩; linarith
  rw [heq]
  exact MeasurableSet.iUnion fun q =>
    (hf (measurableSet_Iio_real _)).inter (hg (measurableSet_Iio_real _))

lemma measurable_neg_real {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ}
    (hf : Measurable f) : Measurable (fun ω => -f ω) :=
  measurable_continuous_comp hf continuous_neg

lemma measurable_sub_real {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun ω => f ω - g ω) := by
  simpa [sub_eq_add_neg] using measurable_add_real hf (measurable_neg_real hg)

lemma measurable_const_mul_real {Ω : Type*} [MeasurableSpace Ω] (c : ℝ) {f : Ω → ℝ}
    (hf : Measurable f) : Measurable (fun ω => c * f ω) :=
  measurable_continuous_comp hf (continuous_const.mul continuous_id)

lemma measurable_mul_real {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun ω => f ω * g ω) := by
  have heq : (fun ω => f ω * g ω) = fun ω => (1 / 4 : ℝ) * ((f ω + g ω) ^ 2 - (f ω - g ω) ^ 2) := by
    ext ω; ring
  rw [heq]
  refine measurable_const_mul_real _ (measurable_sub_real ?_ ?_)
  · exact measurable_continuous_comp (measurable_add_real hf hg) (continuous_pow 2)
  · exact measurable_continuous_comp (measurable_sub_real hf hg) (continuous_pow 2)

lemma measurable_ite_real {Ω : Type*} [MeasurableSpace Ω] {P : Ω → Prop} [DecidablePred P]
    {f g : Ω → ℝ} (hP : MeasurableSet {ω | P ω}) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω => if P ω then f ω else g ω) := by
  refine measurable_of_isOpen_preimage fun c => ?_
  have heq : {ω | (if P ω then f ω else g ω) < c} =
      ({ω | P ω} ∩ {ω | f ω < c}) ∪ ({ω | P ω}ᶜ ∩ {ω | g ω < c}) := by
    ext ω; by_cases h : P ω <;> simp [h]
  rw [heq]
  exact (hP.inter (hf (measurableSet_Iio_real c))).union
    (hP.compl.inter (hg (measurableSet_Iio_real c)))

lemma measurable_min_real {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun ω => min (f ω) (g ω)) := by
  classical
  have heq : (fun ω => min (f ω) (g ω)) = fun ω => if f ω ≤ g ω then f ω else g ω := by
    ext ω; exact min_def (f ω) (g ω)
  rw [heq]
  exact measurable_ite_real (measurableSet_le_real hf hg) hf hg

lemma measurable_max_real {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun ω => max (f ω) (g ω)) := by
  classical
  have heq : (fun ω => max (f ω) (g ω)) = fun ω => if g ω ≤ f ω then f ω else g ω := by
    ext ω; by_cases h : g ω ≤ f ω <;> simp [h, le_of_not_ge]
  rw [heq]
  exact measurable_ite_real (measurableSet_le_real hg hf) hf hg

lemma measurable_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω => ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [measurable_const]
  | @insert a s ha ih =>
    have h1 : ∀ i ∈ s, Measurable (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [heq]
    exact measurable_add_real (hf a (Finset.mem_insert_self a s)) (ih h1)

lemma measurable_finset_prod_real {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω => ∏ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [measurable_const]
  | @insert a s ha ih =>
    have h1 : ∀ i ∈ s, Measurable (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω => ∏ i ∈ insert a s, f i ω) = fun ω => f a ω * ∏ i ∈ s, f i ω := by
      ext ω; exact Finset.prod_insert ha
    rw [heq]
    exact measurable_mul_real (hf a (Finset.mem_insert_self a s)) (ih h1)

lemma measurable_finset_inf'_real {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    (hs : s.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω => s.inf' hs (fun i => f i ω)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hcons : (Finset.cons a s ha).Nonempty := ⟨a, Finset.mem_cons_self a s⟩
    have heq : (fun ω => (Finset.cons a s ha).inf' hcons (fun i => f i ω)) =
        fun ω => min (f a ω) (s.inf' hs (fun i => f i ω)) := by
      ext ω
      exact Finset.inf'_cons hs (fun i => f i ω)
    rw [heq]
    exact measurable_min_real (hf a (Finset.mem_cons_self a s))
      (ih (fun i hi => hf i (Finset.mem_cons_of_mem hi)))

lemma measurable_continuous_pi_comp {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {g : Ω → Fin m → ℝ} {φ : (Fin m → ℝ) → ℝ}
    (hg : ∀ j : Fin m, Measurable (fun ω => g ω j))
    (hφ : ∀ x : Fin m → ℝ, ∀ ε > 0, ∃ δ > 0,
      ∀ y : Fin m → ℝ, (∀ j : Fin m, |y j - x j| < δ) → |φ y - φ x| < ε) :
    Measurable (fun ω => φ (g ω)) := by
  refine measurable_of_isOpen_preimage fun c => ?_
  let Boxes := {p : (Fin m → ℚ) × (Fin m → ℚ) //
    ∀ y : Fin m → ℝ, (∀ j : Fin m, (p.1 j : ℝ) < y j ∧ y j < (p.2 j : ℝ)) → φ y < c}
  have heq : {ω | φ (g ω) < c} =
      ⋃ p : Boxes, ⋂ j : Fin m,
        ({ω | (p.val.1 j : ℝ) < g ω j} ∩ {ω | g ω j < (p.val.2 j : ℝ)}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_inter_iff]
    constructor
    · intro hlt
      obtain ⟨δ, hδ, hcont⟩ := hφ (g ω) (c - φ (g ω)) (sub_pos.mpr hlt)
      have hq : ∀ j : Fin m, ∃ q : ℚ, g ω j - δ < (q : ℝ) ∧ (q : ℝ) < g ω j :=
        fun j => exists_rat_btwn (by linarith)
      have hr : ∀ j : Fin m, ∃ r : ℚ, g ω j < (r : ℝ) ∧ (r : ℝ) < g ω j + δ :=
        fun j => exists_rat_btwn (by linarith)
      choose q hq1 hq2 using hq
      choose r hr1 hr2 using hr
      refine ⟨⟨(q, r), fun y hy => ?_⟩, fun j => ⟨hq2 j, hr1 j⟩⟩
      have hclose : ∀ j : Fin m, |y j - g ω j| < δ := by
        intro j
        rw [abs_lt]
        exact ⟨by linarith [(hy j).1, hq1 j], by linarith [(hy j).2, hr2 j]⟩
      have := hcont y hclose
      rw [abs_lt] at this
      linarith
    · rintro ⟨⟨⟨q, r⟩, hbox⟩, hmem⟩
      exact hbox (g ω) hmem
  rw [heq]
  exact MeasurableSet.iUnion fun p => MeasurableSet.iInter fun j =>
    (hg j (measurableSet_Ioi_real _)).inter (hg j (measurableSet_Iio_real _))

/-- A bounded Borel-measurable real random variable. -/
def IsBoundedMeasurable {Ω : Type*} [MeasurableSpace Ω] (f : Ω → ℝ) : Prop :=
  Measurable f ∧ ∃ B : ℝ, ∀ ω, |f ω| ≤ B

lemma IsBoundedMeasurable.const {Ω : Type*} [MeasurableSpace Ω] (c : ℝ) :
    IsBoundedMeasurable (fun _ : Ω => c) :=
  ⟨measurable_const, |c|, fun _ => le_rfl⟩

lemma IsBoundedMeasurable.add {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) :
    IsBoundedMeasurable (fun ω => f ω + g ω) := by
  rcases hf with ⟨mf, Bf, hBf⟩
  rcases hg with ⟨mg, Bg, hBg⟩
  exact ⟨measurable_add_real mf mg, Bf + Bg, fun ω =>
    le_trans (abs_add_le _ _) (add_le_add (hBf ω) (hBg ω))⟩

lemma IsBoundedMeasurable.smul {Ω : Type*} [MeasurableSpace Ω] (c : ℝ) {f : Ω → ℝ}
    (hf : IsBoundedMeasurable f) : IsBoundedMeasurable (fun ω => c * f ω) := by
  rcases hf with ⟨mf, Bf, hBf⟩
  exact ⟨measurable_const_mul_real c mf, |c| * Bf, fun ω => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hBf ω) (abs_nonneg c)⟩

lemma IsBoundedMeasurable.neg {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ}
    (hf : IsBoundedMeasurable f) : IsBoundedMeasurable (fun ω => -f ω) := by
  simpa using hf.smul (-1)

lemma IsBoundedMeasurable.sub {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) :
    IsBoundedMeasurable (fun ω => f ω - g ω) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma IsBoundedMeasurable.mul {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) :
    IsBoundedMeasurable (fun ω => f ω * g ω) := by
  rcases hf with ⟨mf, Bf, hBf⟩
  rcases hg with ⟨mg, Bg, hBg⟩
  have hBf0 : 0 ≤ max 0 Bf := le_max_left _ _
  have hBg0 : 0 ≤ max 0 Bg := le_max_left _ _
  refine ⟨measurable_mul_real mf mg, max 0 Bf * max 0 Bg, fun ω => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (le_trans (hBf ω) (le_max_right _ _))
    (le_trans (hBg ω) (le_max_right _ _)) (abs_nonneg _) hBf0

lemma IsBoundedMeasurable.ite {Ω : Type*} [MeasurableSpace Ω] {P : Ω → Prop} [DecidablePred P]
    {f g : Ω → ℝ} (hP : MeasurableSet {ω | P ω})
    (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) :
    IsBoundedMeasurable (fun ω => if P ω then f ω else g ω) := by
  rcases hf with ⟨mf, Bf, hBf⟩
  rcases hg with ⟨mg, Bg, hBg⟩
  refine ⟨measurable_ite_real hP mf mg, max Bf Bg, fun ω => ?_⟩
  by_cases h : P ω
  · simp only [h, ↓reduceIte]; exact le_trans (hBf ω) (le_max_left _ _)
  · simp only [h, ↓reduceIte]; exact le_trans (hBg ω) (le_max_right _ _)

lemma IsBoundedMeasurable.indicator {Ω : Type*} [MeasurableSpace Ω] {A : Set Ω}
    [DecidablePred (· ∈ A)] (hA : MeasurableSet A) :
    IsBoundedMeasurable (fun ω => if ω ∈ A then (1 : ℝ) else 0) :=
  IsBoundedMeasurable.ite hA (IsBoundedMeasurable.const 1) (IsBoundedMeasurable.const 0)

lemma IsBoundedMeasurable.expReal_comp {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ}
    (hf : IsBoundedMeasurable f) : IsBoundedMeasurable (fun ω => expReal (f ω)) := by
  rcases hf with ⟨mf, Bf, hBf⟩
  refine ⟨measurable_continuous_comp mf expReal_continuous, expReal (max 0 Bf), fun ω => ?_⟩
  rw [abs_of_pos (expReal_pos _)]
  exact expReal_mono (le_trans (le_abs_self _) (le_trans (hBf ω) (le_max_right _ _)))

lemma IsBoundedMeasurable.finset_sum {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, IsBoundedMeasurable (f i)) :
    IsBoundedMeasurable (fun ω => ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsBoundedMeasurable.const 0
  | @insert a s ha ih =>
    have heq : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma IsBoundedMeasurable.finset_prod {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, IsBoundedMeasurable (f i)) :
    IsBoundedMeasurable (fun ω => ∏ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsBoundedMeasurable.const 1
  | @insert a s ha ih =>
    have heq : (fun ω => ∏ i ∈ insert a s, f i ω) = fun ω => f a ω * ∏ i ∈ s, f i ω := by
      ext ω; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Daniell-Stone probability space on a measurable space `(Ω, MeasurableSpace Ω)`:
    a positive, normalized, linear expectation functional on bounded Borel-measurable functions
    satisfying bounded monotone convergence (equivalent by Daniell-Stone to a countably additive
    Kolmogorov probability measure). -/
structure ProbSpace (Ω : Type*) [MeasurableSpace Ω] where
  /-- Field `E` of `ProbSpace`. -/
  E : (Ω → ℝ) → ℝ
  E_const : ∀ c : ℝ, E (fun _ => c) = c
  E_nonneg : ∀ {f : Ω → ℝ}, IsBoundedMeasurable f → (∀ ω, 0 ≤ f ω) → 0 ≤ E f
  E_add : ∀ {f g : Ω → ℝ}, IsBoundedMeasurable f → IsBoundedMeasurable g →
    E (fun ω => f ω + g ω) = E f + E g
  E_smul : ∀ (c : ℝ) {f : Ω → ℝ}, IsBoundedMeasurable f →
    E (fun ω => c * f ω) = c * E f
  E_mono_converge : ∀ {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {B : ℝ},
    (∀ k, Measurable (f k)) → Measurable g →
    (∀ k ω, |f k ω| ≤ B) → (∀ k ω, f k ω ≤ f (k + 1) ω) →
    (∀ ω, Tendsto (fun k => f k ω) atTop (nhds (g ω))) →
    Tendsto (fun k => E (f k)) atTop (nhds (E g))

/-- Canonical indicator `1_A : Ω → ℝ` using `Classical.propDecidable` uniformly. -/
noncomputable def indSet {Ω : Type*} (A : Set Ω) (ω : Ω) : ℝ :=
  @ite ℝ (ω ∈ A) (Classical.propDecidable _) 1 0

lemma IsBoundedMeasurable.indSet {Ω : Type*} [MeasurableSpace Ω] {A : Set Ω}
    (hA : MeasurableSet A) : IsBoundedMeasurable (indSet A) := by
  let : DecidablePred (· ∈ A) := fun ω => Classical.propDecidable (ω ∈ A)
  exact IsBoundedMeasurable.ite hA (IsBoundedMeasurable.const 1) (IsBoundedMeasurable.const 0)

namespace ProbSpace

variable {Ω : Type*} [MeasurableSpace Ω] (P : ProbSpace Ω)

/-- Event probability induced by `P.E`. -/
noncomputable def prob (A : Set Ω) : ℝ := P.E (indSet A)

lemma E_sub {f g : Ω → ℝ} (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) :
    P.E (fun ω => f ω - g ω) = P.E f - P.E g := by
  have h1 : (fun ω => f ω - g ω) = fun ω => f ω + (-1) * g ω := by ext ω; ring
  rw [h1, P.E_add hf (hg.smul (-1)), P.E_smul (-1) hg]
  ring

lemma E_mono {f g : Ω → ℝ} (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g)
    (hfg : ∀ ω, f ω ≤ g ω) : P.E f ≤ P.E g := by
  have h := P.E_nonneg (hg.sub hf) (fun ω => sub_nonneg.mpr (hfg ω))
  rw [P.E_sub hg hf] at h
  linarith

lemma E_finset_sum {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, IsBoundedMeasurable (f i)) :
    P.E (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, P.E (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using P.E_const 0
  | @insert a s ha ih =>
    have h1 : ∀ i ∈ s, IsBoundedMeasurable (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [heq, P.E_add (hf a (Finset.mem_insert_self a s)) (IsBoundedMeasurable.finset_sum s h1),
      Finset.sum_insert ha, ih h1]

lemma E_anti_converge {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {B : ℝ}
    (hf : ∀ k, Measurable (f k)) (hg : Measurable g)
    (hB : ∀ k ω, |f k ω| ≤ B) (hanti : ∀ k ω, f (k + 1) ω ≤ f k ω)
    (hlim : ∀ ω, Tendsto (fun k => f k ω) atTop (nhds (g ω))) :
    Tendsto (fun k => P.E (f k)) atTop (nhds (P.E g)) := by
  have hneg := P.E_mono_converge
    (f := fun k ω => -f k ω) (g := fun ω => -g ω) (B := B)
    (fun k => measurable_neg_real (hf k)) (measurable_neg_real hg)
    (fun k ω => by simpa [abs_neg] using hB k ω)
    (fun k ω => neg_le_neg (hanti k ω))
    (fun ω => (hlim ω).neg)
  have heq : (fun k => P.E (fun ω => -f k ω)) = fun k => -(P.E (f k)) := by
    ext k
    have hb : IsBoundedMeasurable (f k) := ⟨hf k, B, hB k⟩
    simpa [neg_one_mul] using P.E_smul (-1) hb
  have hgB : IsBoundedMeasurable g := by
    refine ⟨hg, B, fun ω => ?_⟩
    have hle : Tendsto (fun k => |f k ω|) atTop (nhds |g ω|) := (hlim ω).abs
    exact le_of_tendsto hle (Eventually.of_forall fun k => hB k ω)
  have hgeq : P.E (fun ω => -g ω) = -(P.E g) := by
    simpa [neg_one_mul] using P.E_smul (-1) hgB
  rw [heq, hgeq] at hneg
  simpa using hneg.neg

lemma prob_nonneg {A : Set Ω} (hA : MeasurableSet A) : 0 ≤ P.prob A := by
  unfold prob
  refine P.E_nonneg (IsBoundedMeasurable.indSet hA) fun ω => ?_
  unfold indSet; split_ifs <;> norm_num

lemma prob_le_one {A : Set Ω} (hA : MeasurableSet A) : P.prob A ≤ 1 := by
  unfold prob
  rw [← P.E_const 1]
  refine P.E_mono (IsBoundedMeasurable.indSet hA) (IsBoundedMeasurable.const 1) fun ω => ?_
  unfold indSet; split_ifs <;> norm_num

lemma prob_mono {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) :
    P.prob A ≤ P.prob B := by
  unfold prob
  refine P.E_mono (IsBoundedMeasurable.indSet hA) (IsBoundedMeasurable.indSet hB) fun ω => ?_
  unfold indSet
  by_cases h : ω ∈ A
  · simp [h, hAB h]
  · simp [h]; split_ifs <;> norm_num

lemma prob_compl {A : Set Ω} (hA : MeasurableSet A) : P.prob Aᶜ = 1 - P.prob A := by
  unfold prob
  have heq : indSet Aᶜ = fun ω => (1 : ℝ) - indSet A ω := by
    ext ω; unfold indSet; by_cases h : ω ∈ A <;> simp [h]
  rw [heq, P.E_sub (IsBoundedMeasurable.const 1) (IsBoundedMeasurable.indSet hA), P.E_const]

lemma prob_union_le {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    P.prob (A ∪ B) ≤ P.prob A + P.prob B := by
  unfold prob
  rw [← P.E_add (IsBoundedMeasurable.indSet hA) (IsBoundedMeasurable.indSet hB)]
  refine P.E_mono (IsBoundedMeasurable.indSet (hA.union hB))
    ((IsBoundedMeasurable.indSet hA).add (IsBoundedMeasurable.indSet hB)) fun ω => ?_
  unfold indSet
  by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ B <;> simp [ha, hb]

lemma prob_biUnion_finset_le {ι : Type*} (s : Finset ι) {A : ι → Set Ω}
    (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    P.prob (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, P.prob (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Finset.sum_empty]
    unfold prob
    have heq : indSet (∅ : Set Ω) = fun _ => (0 : ℝ) := by ext ω; simp [indSet]
    rw [heq, P.E_const]
  | @insert a s ha ih =>
    have h1 : ∀ i ∈ s, MeasurableSet (A i) := fun i hi => hA i (Finset.mem_insert_of_mem hi)
    have hU : (⋃ i ∈ insert a s, A i) = A a ∪ ⋃ i ∈ s, A i := by
      ext ω; simp
    have hmU : MeasurableSet (⋃ i ∈ s, A i) :=
      Finset.measurableSet_biUnion s h1
    rw [hU, Finset.sum_insert ha]
    have hstep := P.prob_union_le (hA a (Finset.mem_insert_self a s)) hmU
    linarith [ih h1]

lemma markov_ineq {f : Ω → ℝ} (hf : IsBoundedMeasurable f) (hf0 : ∀ ω, 0 ≤ f ω)
    {c : ℝ} (hc : 0 < c) :
    P.prob {ω | c ≤ f ω} ≤ P.E f / c := by
  have hmeas : MeasurableSet {ω | c ≤ f ω} := measurableSet_le_real measurable_const hf.1
  rw [le_div_iff₀ hc]
  unfold prob
  have hcomm : P.E (indSet {ω | c ≤ f ω}) * c = P.E (fun ω => c * indSet {ω | c ≤ f ω} ω) := by
    rw [P.E_smul c (IsBoundedMeasurable.indSet hmeas), mul_comm]
  rw [hcomm]
  refine P.E_mono ((IsBoundedMeasurable.indSet hmeas).smul c) hf fun ω => ?_
  unfold indSet
  by_cases h : c ≤ f ω
  · simp [h]
  · simp [h, hf0 ω]

lemma E_eq_zero_of_prob_ne_zero {f : Ω → ℝ} {B : ℝ} (hf : IsBoundedMeasurable f)
    (hf0 : ∀ ω, 0 ≤ f ω) (hfB : ∀ ω, f ω ≤ B)
    (hprob : P.prob {ω | f ω ≠ 0} = 0) : P.E f = 0 := by
  have hset : MeasurableSet {ω | f ω ≠ 0} := by
    have : {ω | f ω ≠ 0} = {ω | f ω < 0} ∪ {ω | 0 < f ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      exact ne_iff_lt_or_gt
    rw [this]
    exact (hf.1 (measurableSet_Iio_real 0)).union (hf.1 (measurableSet_Ioi_real 0))
  have hle : P.E f ≤ B * P.prob {ω | f ω ≠ 0} := by
    unfold prob
    rw [← P.E_smul B (IsBoundedMeasurable.indSet hset)]
    refine P.E_mono hf ((IsBoundedMeasurable.indSet hset).smul B) fun ω => ?_
    unfold indSet
    by_cases h : f ω = 0
    · simp [h]
    · simp [h, hfB ω]
  have hge : 0 ≤ P.E f := P.E_nonneg hf hf0
  rw [hprob, mul_zero] at hle
  linarith

end ProbSpace

/-- Concrete instantiation: every nonempty finite uniform space `Fin N` (`N ≥ 1`) is a
`ProbSpace`. -/
noncomputable def discreteUniformProbSpace (N : ℕ) (hN : 0 < N) :
    @ProbSpace (Fin N) ⊤ :=
  letI : MeasurableSpace (Fin N) := ⊤
  { E := fun f => (∑ i : Fin N, f i) / (N : ℝ)
    E_const := fun c => by
      have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hNpos]
    E_nonneg := fun _ hf0 =>
      div_nonneg (Finset.sum_nonneg fun i _ => hf0 i) (by positivity)
    E_add := fun _ _ => by rw [Finset.sum_add_distrib, add_div]
    E_smul := fun c _ _ => by rw [← Finset.mul_sum, mul_div_assoc]
    E_mono_converge := fun {f g B} _ _ _ _ hlim =>
      (tendsto_finsetSum Finset.univ fun i _ => hlim i).div_const (N : ℝ) }

/-- Exchangeability of a random `(n+1)`-tuple `Z : Ω → Fin (n+1) → α` under `P`. -/
def IsExchangeable {Ω α : Type*} [MeasurableSpace Ω] (P : ProbSpace Ω) {n : ℕ}
    (Z : Ω → Fin (n + 1) → α) : Prop :=
  ∀ (σ : Equiv.Perm (Fin (n + 1))) (φ : (Fin (n + 1) → α) → ℝ),
    IsBoundedMeasurable (fun ω => φ (Z ω)) →
    IsBoundedMeasurable (fun ω => φ (fun i => Z ω (σ i))) →
    P.E (fun ω => φ (fun i => Z ω (σ i))) = P.E (fun ω => φ (Z ω))

/-- Independent and identically distributed tuple `Z : Ω → Fin n → α` with common law `P₀`. -/
structure IsIID {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : ProbSpace Ω) (P₀ : ProbSpace α) {n : ℕ} (Z : Ω → Fin n → α) : Prop where
  meas : ∀ r : Fin n, Measurable (fun ω => Z ω r)
  marginal : ∀ (r : Fin n) (g : α → ℝ), IsBoundedMeasurable g →
    P.E (fun ω => g (Z ω r)) = P₀.E g
  prod_indep : ∀ (g : Fin n → α → ℝ), (∀ r : Fin n, IsBoundedMeasurable (g r)) →
    P.E (fun ω => ∏ r : Fin n, g r (Z ω r)) = ∏ r : Fin n, P₀.E (g r)

/-- Self-contained SubGaussian MGF bound for a centered bounded variable `X ∈ [0, V]`:
    `E[exp(t * (X - μ))] ≤ exp(t^2 * V^2 / 2)` for all `t ∈ ℝ`. -/
lemma mgf_bounded_le {α : Type*} [MeasurableSpace α] (P₀ : ProbSpace α)
    {X : α → ℝ} {V : ℝ} (hX : IsBoundedMeasurable X)
    (hX0 : ∀ z, 0 ≤ X z) (hXV : ∀ z, X z ≤ V) (hV : 0 < V) (t : ℝ) :
    P₀.E (fun z => expReal (t * (X z - P₀.E X))) ≤ expReal (t ^ 2 * V ^ 2 / 2) := by
  set μ := P₀.E X
  have hμ0 : 0 ≤ μ := P₀.E_nonneg hX hX0
  have hμV : μ ≤ V := by
    rw [← P₀.E_const V]
    exact P₀.E_mono hX (IsBoundedMeasurable.const V) hXV
  have hY : IsBoundedMeasurable (fun z => X z - μ) := hX.sub (IsBoundedMeasurable.const μ)
  have hEY : P₀.E (fun z => X z - μ) = 0 := by
    rw [P₀.E_sub hX (IsBoundedMeasurable.const μ), P₀.E_const]; ring
  have hpt : ∀ z, expReal (t * (X z - μ)) ≤
      ((V + (X z - μ)) / (2 * V)) * expReal (t * V) +
      ((V - (X z - μ)) / (2 * V)) * expReal (-(t * V)) := by
    intro z
    set p := (V + (X z - μ)) / (2 * V)
    have hYlo : -V ≤ X z - μ := by linarith [hX0 z]
    have hYhi : X z - μ ≤ V := by linarith [hXV z]
    have hp0 : 0 ≤ p := div_nonneg (by linarith) (by linarith)
    have hp1 : p ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have h1p : 1 - p = (V - (X z - μ)) / (2 * V) := by
      simp only [p]; field_simp [ne_of_gt hV]; ring
    have hlin : p * (t * V) + (1 - p) * (-(t * V)) = t * (X z - μ) := by
      simp only [p, h1p]; field_simp [ne_of_gt hV]; ring
    rw [← h1p, ← hlin]
    exact expReal_convex hp0 hp1
  have hbm_lhs : IsBoundedMeasurable (fun z => expReal (t * (X z - μ))) :=
    (hY.smul t).expReal_comp
  have hbm_rhs : IsBoundedMeasurable (fun z =>
      ((V + (X z - μ)) / (2 * V)) * expReal (t * V) +
      ((V - (X z - μ)) / (2 * V)) * expReal (-(t * V))) := by
    have h1 : IsBoundedMeasurable (fun z => (1 / (2 * V)) * (V + (X z - μ))) :=
      ((IsBoundedMeasurable.const V).add hY).smul _
    have h2 : IsBoundedMeasurable (fun z => (1 / (2 * V)) * (V - (X z - μ))) :=
      ((IsBoundedMeasurable.const V).sub hY).smul _
    have heq : (fun z =>
        ((V + (X z - μ)) / (2 * V)) * expReal (t * V) +
        ((V - (X z - μ)) / (2 * V)) * expReal (-(t * V))) =
      fun z => ((1 / (2 * V)) * (V + (X z - μ))) * expReal (t * V) +
        ((1 / (2 * V)) * (V - (X z - μ))) * expReal (-(t * V)) := by
      ext z; ring
    rw [heq]
    exact (h1.mul (IsBoundedMeasurable.const _)).add (h2.mul (IsBoundedMeasurable.const _))
  have hE_le := P₀.E_mono hbm_lhs hbm_rhs hpt
  have hE_rhs : P₀.E (fun z =>
      ((V + (X z - μ)) / (2 * V)) * expReal (t * V) +
      ((V - (X z - μ)) / (2 * V)) * expReal (-(t * V))) =
      (expReal (t * V) + expReal (-(t * V))) / 2 := by
    have heq : (fun z =>
        ((V + (X z - μ)) / (2 * V)) * expReal (t * V) +
        ((V - (X z - μ)) / (2 * V)) * expReal (-(t * V))) =
      fun z => (expReal (t * V) + expReal (-(t * V))) / 2 +
        ((expReal (t * V) - expReal (-(t * V))) / (2 * V)) * (X z - μ) := by
      ext z; field_simp [ne_of_gt hV]; ring
    rw [heq, P₀.E_add (IsBoundedMeasurable.const _) (hY.smul _),
      P₀.E_const, P₀.E_smul _ hY, hEY, mul_zero, add_zero]
  rw [hE_rhs] at hE_le
  have hcosh := cosh_le_expReal_sq_div_two (t * V)
  have hsq : (t * V) ^ 2 / 2 = t ^ 2 * V ^ 2 / 2 := by ring
  rw [hsq] at hcosh
  exact le_trans hE_le hcosh


end ProbabilityInfrastructure
end SolveAll.GraphStructuredMultipleRiskControl

end

end Papers.multirisk_dag
