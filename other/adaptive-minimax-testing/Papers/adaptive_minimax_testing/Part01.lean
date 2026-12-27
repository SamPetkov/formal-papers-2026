module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Two-Sided Non-Asymptotic Kraft Duality and Adaptive Minimax Testing over
Noncompact and Anisotropic Sobolev Classes",
Hexagon 2612.01046v1 (2 December 2026), https://hexagonmath.org/2612.01046v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/adaptive-minimax-testing-lean/tree/fb61616fd1f7e02d471cc3955397adea2d097ef3
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Basic.Denumerable
public import Mathlib.Order.WellFoundedSet
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneContinuity
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.UniformSpace.Compact
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.MeasureTheory.MeasurableSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Pi
public import Mathlib.MeasureTheory.MeasurableSpace.Prod
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.OuterMeasure.Basic
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum

/-!
# Two-Sided Non-Asymptotic Kraft Duality and Adaptive Minimax Testing over Noncompact and
Anisotropic Sobolev Classes (Part 1)

Part 1 of 19 of the Lean 4 formalization of Hexagon `2612.01046v1`.
-/

namespace Papers.adaptive_minimax_testing

@[expose] public section

open scoped BigOperators ENNReal Topology
open Filter Set Finset

namespace SolveAll.AdaptiveMinimaxNonparametricTesting

/-! ## Section 1: Self-Contained Real Exponential, Logarithm, Power, Cosh & Lemma L1 -/

section ExpLogPow

/-- Exponential series term `x^n / n!`. -/
noncomputable def expTerm (x : ℝ) (n : ℕ) : ℝ := x ^ n / (n.factorial : ℝ)

lemma expTerm_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ expTerm x n := by
  unfold expTerm
  positivity

lemma abs_expTerm (x : ℝ) (n : ℕ) : |expTerm x n| = expTerm |x| n := by
  unfold expTerm
  rw [abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < n.factorial)]

lemma expTerm_tail_le (x : ℝ) (N : ℕ) (hN : 2 * |x| ≤ (N : ℝ)) (k : ℕ) :
    expTerm |x| (N + k) ≤ expTerm |x| N * ((1 / 2 : ℝ) ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hfact : ((N + (k + 1)).factorial : ℝ) = ((N + k + 1 : ℕ) : ℝ) * ((N + k).factorial : ℝ) :=
      by
      rw [← Nat.add_assoc, Nat.factorial_succ]
      push_cast
      ring
    have hstep : expTerm |x| (N + (k + 1)) = expTerm |x| (N + k) * (|x| / ((N + k + 1 : ℕ) : ℝ)) :=
      by
      unfold expTerm
      rw [hfact, ← Nat.add_assoc, pow_succ]
      field_simp
    have hratio : |x| / ((N + k + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
      have hpos : (0 : ℝ) < ((N + k + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
      have hNk : (N : ℝ) ≤ ((N + k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : N ≤ N + k + 1)
      linarith
    calc expTerm |x| (N + (k + 1))
        = expTerm |x| (N + k) * (|x| / ((N + k + 1 : ℕ) : ℝ)) := hstep
      _ ≤ (expTerm |x| N * (1 / 2 : ℝ) ^ k) * (1 / 2) := by
          apply mul_le_mul ih hratio (by positivity)
            (mul_nonneg (expTerm_nonneg (abs_nonneg x) N) (by positivity))
      _ = expTerm |x| N * (1 / 2 : ℝ) ^ (k + 1) := by ring

lemma summable_expTerm_abs (x : ℝ) : Summable (fun n => expTerm |x| n) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * |x|)
  rw [← summable_nat_add_iff N]
  have hgeom : Summable (fun k : ℕ => expTerm |x| N * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  exact Summable.of_nonneg_of_le (fun k => expTerm_nonneg (abs_nonneg x) _)
    (fun k => by rw [Nat.add_comm]; exact expTerm_tail_le x N hN k) hgeom

lemma summable_expTerm (x : ℝ) : Summable (expTerm x) := by
  refine Summable.of_norm ?_
  simpa [Real.norm_eq_abs, abs_expTerm] using summable_expTerm_abs x

/-- Real exponential function defined directly by its power series. -/
noncomputable def rexp (x : ℝ) : ℝ := ∑' n : ℕ, expTerm x n

lemma hasSum_rexp (x : ℝ) : HasSum (expTerm x) (rexp x) :=
  (summable_expTerm x).hasSum

lemma tendsto_expPartialSum (x : ℝ) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, expTerm x n) atTop (𝓝 (rexp x)) :=
  (hasSum_rexp x).tendsto_sum_nat

lemma rexp_zero : rexp 0 = 1 := by
  have h : expTerm 0 = fun n => if n = 0 then (1 : ℝ) else 0 := by
    ext n; cases n <;> simp [expTerm]
  rw [rexp, h, tsum_ite_eq]

lemma expTerm_add_eq (x y : ℝ) (n : ℕ) :
    expTerm (x + y) n = ∑ p ∈ Finset.antidiagonal n, expTerm x p.1 * expTerm y p.2 := by
  rw [expTerm, add_pow,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => expTerm x i * expTerm y j)]
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hchoose : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
    (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  unfold expTerm
  have hf1 : (k.factorial : ℝ) ≠ 0 := by positivity
  have hf2 : ((n - k).factorial : ℝ) ≠ 0 := by positivity
  have hfn : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  rw [← hchoose]
  ring

lemma rexp_add (x y : ℝ) : rexp (x + y) = rexp x * rexp y := by
  let S : ℝ → ℕ → ℝ := fun z N => ∑ n ∈ Finset.range (N + 1), expTerm z n
  have hS : ∀ z, Tendsto (S z) atTop (𝓝 (rexp z)) := fun z =>
    (tendsto_expPartialSum z).comp (tendsto_add_atTop_nat 1)
  have hprod : Tendsto (fun N => S x N * S y N) atTop (𝓝 (rexp x * rexp y)) :=
    (hS x).mul (hS y)
  have hdiff_zero : Tendsto (fun N => S x N * S y N - S (x + y) N) atTop (𝓝 0) := by
    have h2 : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
    have htail : Tendsto (fun N => S (|x| + |y|) (2 * N) - S (|x| + |y|) N) atTop (𝓝 0) := by
      simpa using ((hS (|x| + |y|)).comp h2).sub (hS (|x| + |y|))
    refine squeeze_zero_norm (fun N => ?_) htail
    rw [Real.norm_eq_abs]
    let R := Finset.range (N + 1)
    let T := (R ×ˢ R).filter (fun p => p.1 + p.2 ≤ N)
    let U := (R ×ˢ R).filter (fun p => ¬ (p.1 + p.2 ≤ N))
    have hSxy : S (x + y) N = ∑ p ∈ T, expTerm x p.1 * expTerm y p.2 := by
      dsimp only [S]
      simp_rw [expTerm_add_eq]
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext ⟨i, j⟩
        simp only [T, R, Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal,
          Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨n, hn, hij⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨⟨hi, hj⟩, hij⟩; exact ⟨i + j, by omega, rfl⟩
      · intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p ha hb
        exact hab ((Finset.mem_antidiagonal.mp ha).symm.trans (Finset.mem_antidiagonal.mp hb))
    have hmul : S x N * S y N = ∑ p ∈ R ×ˢ R, expTerm x p.1 * expTerm y p.2 := by
      dsimp only [S, R]
      rw [Finset.sum_mul_sum, Finset.sum_product]
    have hsplit : S x N * S y N - S (x + y) N = ∑ p ∈ U, expTerm x p.1 * expTerm y p.2 := by
      rw [hmul, hSxy]
      have hpart := (Finset.sum_filter_add_sum_filter_not (R ×ˢ R) (fun p => p.1 + p.2 ≤ N)
        (fun p => expTerm x p.1 * expTerm y p.2)).symm
      dsimp only [T, U] at *
      linarith
    rw [hsplit]
    have hle1 : |∑ p ∈ U, expTerm x p.1 * expTerm y p.2| ≤
        ∑ p ∈ U, expTerm |x| p.1 * expTerm |y| p.2 := by
      calc |∑ p ∈ U, expTerm x p.1 * expTerm y p.2|
          ≤ ∑ p ∈ U, |expTerm x p.1 * expTerm y p.2| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ p ∈ U, expTerm |x| p.1 * expTerm |y| p.2 := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [abs_mul, abs_expTerm, abs_expTerm]
    have hle2 : ∑ p ∈ U, expTerm |x| p.1 * expTerm |y| p.2 ≤
        S (|x| + |y|) (2 * N) - S (|x| + |y|) N := by
      have hsub : S (|x| + |y|) (2 * N) - S (|x| + |y|) N =
          ∑ n ∈ Finset.Ico (N + 1) (2 * N + 1), expTerm (|x| + |y|) n := by
        dsimp only [S]
        have h := Finset.sum_range_add_sum_Ico (expTerm (|x| + |y|)) (by omega : N + 1 ≤ 2 * N + 1)
        linarith
      rw [hsub]
      simp_rw [expTerm_add_eq]
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ =>
          mul_nonneg (expTerm_nonneg (abs_nonneg x) _) (expTerm_nonneg (abs_nonneg y) _))
        intro ⟨i, j⟩ hp
        simp only [U, R, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_antidiagonal] at hp ⊢
        exact ⟨i + j, ⟨by omega, by omega⟩, rfl⟩
      · intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p ha hb
        exact hab ((Finset.mem_antidiagonal.mp ha).symm.trans (Finset.mem_antidiagonal.mp hb))
    exact hle1.trans hle2
  have hlim : Tendsto (fun N => S (x + y) N) atTop (𝓝 (rexp x * rexp y)) := by
    have := hprod.sub hdiff_zero
    simpa using this
  exact tendsto_nhds_unique (hS (x + y)) hlim

lemma rexp_neg (x : ℝ) : rexp (-x) = (rexp x)⁻¹ := by
  have h : rexp x * rexp (-x) = 1 := by rw [← rexp_add, add_neg_cancel, rexp_zero]
  exact eq_inv_of_mul_eq_one_right h

lemma rexp_sub (x y : ℝ) : rexp (x - y) = rexp x / rexp y := by
  rw [sub_eq_add_neg, rexp_add, rexp_neg, div_eq_mul_inv]

lemma rexp_pos (x : ℝ) : 0 < rexp x := by
  have hsq : rexp x = (rexp (x / 2)) ^ 2 := by
    rw [sq, ← rexp_add, add_halves]
  have hne : rexp (x / 2) ≠ 0 := by
    intro h0
    have := rexp_add (x / 2) (-(x / 2))
    rw [add_neg_cancel, rexp_zero, h0, zero_mul] at this
    norm_num at this
  rw [hsq]
  exact sq_pos_of_ne_zero hne

lemma rexp_nonneg (x : ℝ) : 0 ≤ rexp x := (rexp_pos x).le

lemma rexp_nat_mul (n : ℕ) (x : ℝ) : rexp ((n : ℝ) * x) = (rexp x) ^ n := by
  induction n with
  | zero => simp [rexp_zero]
  | succ n ih =>
    push_cast
    rw [add_mul, one_mul, rexp_add, ih, pow_succ]

lemma rexp_sum_range_le {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    ∑ n ∈ Finset.range N, expTerm x n ≤ rexp x :=
  (summable_expTerm x).sum_le_tsum (Finset.range N) (fun n _ => expTerm_nonneg hx n)

lemma add_one_le_rexp_nonneg {x : ℝ} (hx : 0 ≤ x) : 1 + x ≤ rexp x := by
  have h := rexp_sum_range_le hx 2
  simp [Finset.sum_range_succ, expTerm] at h
  linarith

lemma add_one_le_rexp (x : ℝ) : 1 + x ≤ rexp x := by
  by_cases hx : 0 ≤ x
  · exact add_one_le_rexp_nonneg hx
  · push Not at hx
    by_cases hx1 : x ≤ -1
    · linarith [rexp_pos x]
    · push Not at hx1
      have heven : ∀ M : ℕ, 1 + x ≤ ∑ n ∈ Finset.range (2 * (M + 1)), expTerm x n := by
        intro M
        induction M with
        | zero =>
          simp [Finset.sum_range_succ, expTerm]
        | succ M ih =>
          have hstep : ∑ n ∈ Finset.range (2 * (M + 2)), expTerm x n =
              (∑ n ∈ Finset.range (2 * (M + 1)), expTerm x n) +
                (expTerm x (2 * M + 2) + expTerm x (2 * M + 3)) := by
            rw [show 2 * (M + 2) = (2 * M + 2) + 1 + 1 by omega,
              Finset.sum_range_succ, Finset.sum_range_succ,
              show 2 * (M + 1) = 2 * M + 2 by omega]
            ring
          rw [hstep]
          have hpair : 0 ≤ expTerm x (2 * M + 2) + expTerm x (2 * M + 3) := by
            unfold expTerm
            have hfact : ((2 * M + 3).factorial : ℝ) =
              ((2 * M + 3 : ℕ) : ℝ) * ((2 * M + 2).factorial : ℝ) := by
              rw [show 2 * M + 3 = (2 * M + 2) + 1 by omega, Nat.factorial_succ]
              push_cast; ring
            have hpow3 : x ^ (2 * M + 3) = x ^ (2 * M + 2) * x := by
              rw [show 2 * M + 3 = (2 * M + 2) + 1 by omega, pow_succ]
            rw [hfact, hpow3]
            have hfac_pos : (0 : ℝ) < ((2 * M + 2).factorial : ℝ) := by positivity
            have hden_pos : (0 : ℝ) < ((2 * M + 3 : ℕ) : ℝ) := by positivity
            have hxpow : 0 ≤ x ^ (2 * M + 2) := by
              rw [show 2 * M + 2 = 2 * (M + 1) by omega, pow_mul]
              positivity
            have hbr : 0 ≤ 1 + x / ((2 * M + 3 : ℕ) : ℝ) := by
              have hdiv : -1 ≤ x / ((2 * M + 3 : ℕ) : ℝ) := by
                rw [le_div_iff₀ hden_pos]
                have : (1 : ℝ) ≤ ((2 * M + 3 : ℕ) : ℝ) := by exact_mod_cast (by
                  omega : 1 ≤ 2 * M + 3)
                linarith
              linarith
            have heq : x ^ (2 * M + 2) / ((2 * M + 2).factorial : ℝ) +
                x ^ (2 * M + 2) * x / (((2 * M + 3 : ℕ) : ℝ) * ((2 * M + 2).factorial : ℝ)) =
                (x ^ (2 * M + 2) / ((2 * M + 2).factorial : ℝ)) *
                  (1 + x / ((2 * M + 3 : ℕ) : ℝ)) := by
              field_simp
            rw [heq]
            exact mul_nonneg (div_nonneg hxpow hfac_pos.le) hbr
          linarith
      have hlim :
        Tendsto (fun M : ℕ => ∑ n ∈ Finset.range (2 * (M + 1)), expTerm x n) atTop (𝓝 (rexp x)) :=
        (tendsto_expPartialSum x).comp (Filter.tendsto_atTop_atTop.mpr fun b =>
          ⟨b, fun n hn => by omega⟩)
      exact ge_of_tendsto hlim (Eventually.of_forall heven)

lemma rexp_strictMono : StrictMono rexp := by
  intro a b hab
  have h1 : 1 < rexp (b - a) := by
    have := add_one_le_rexp (b - a)
    linarith
  have h2 : rexp b = rexp a * rexp (b - a) := by
    rw [← rexp_add, add_sub_cancel]
  rw [h2]
  nlinarith [rexp_pos a]

lemma rexp_mono : Monotone rexp := rexp_strictMono.monotone

lemma rexp_le_rexp {a b : ℝ} : rexp a ≤ rexp b ↔ a ≤ b := rexp_strictMono.le_iff_le
lemma rexp_lt_rexp {a b : ℝ} : rexp a < rexp b ↔ a < b := rexp_strictMono.lt_iff_lt
lemma rexp_injective : Function.Injective rexp := rexp_strictMono.injective

lemma rexp_sub_one_sub_le {h : ℝ} (hh : |h| ≤ 1) : |rexp h - 1 - h| ≤ h ^ 2 := by
  have hsum : HasSum (fun k : ℕ => expTerm h (k + 2)) (rexp h - 1 - h) := by
    have h1 := (hasSum_nat_add_iff' 2).mpr (hasSum_rexp h)
    convert h1 using 1
    simp [Finset.sum_range_succ, expTerm]
    ring
  have hle : ∀ k : ℕ, |expTerm h (k + 2)| ≤ (h ^ 2 / 2) * (1 / 2 : ℝ) ^ k := by
    intro k
    rw [abs_expTerm]
    have hN : 2 * |h| ≤ (2 : ℕ) := by push_cast; linarith
    have ht := expTerm_tail_le h 2 hN k
    rw [Nat.add_comm 2 k] at ht
    simpa [expTerm, sq_abs] using ht
  have hgeom : HasSum (fun k : ℕ => (h ^ 2 / 2) * (1 / 2 : ℝ) ^ k) (h ^ 2) := by
    have hg := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by
      norm_num : (1 / 2 : ℝ) < 1)
    have hmul := hg.mul_left (h ^ 2 / 2)
    convert hmul using 1
    ring
  have hbound : ‖rexp h - 1 - h‖ ≤ ∑' k : ℕ, (h ^ 2 / 2) * (1 / 2 : ℝ) ^ k := by
    have habs : Summable (fun k : ℕ => ‖expTerm h (k + 2)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun k => by simpa [Real.norm_eq_abs] using hle k) hgeom.summable
    calc ‖rexp h - 1 - h‖
        = ‖∑' k : ℕ, expTerm h (k + 2)‖ := by rw [hsum.tsum_eq]
      _ ≤ ∑' k : ℕ, ‖expTerm h (k + 2)‖ := norm_tsum_le_tsum_norm habs
      _ ≤ ∑' k : ℕ, (h ^ 2 / 2) * (1 / 2 : ℝ) ^ k :=
          Summable.tsum_le_tsum (fun k =>
            by simpa [Real.norm_eq_abs] using hle k) habs hgeom.summable
  rw [hgeom.tsum_eq, Real.norm_eq_abs] at hbound
  exact hbound

lemma hasDerivAt_rexp (x : ℝ) : HasDerivAt rexp (rexp x) x := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let δ := min (1 : ℝ) (c / rexp x)
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hc (rexp_pos x))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
  have hlt : |h| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hh
  have hh1 : |h| ≤ 1 := (lt_of_lt_of_le hlt (min_le_left _ _)).le
  have hhc : |h| ≤ c / rexp x := (lt_of_lt_of_le hlt (min_le_right _ _)).le
  have hrew : rexp (x + h) - rexp x - h • rexp x = rexp x * (rexp h - 1 - h) := by
    rw [rexp_add, smul_eq_mul]; ring
  rw [hrew, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (rexp_pos x)]
  calc rexp x * |rexp h - 1 - h|
      ≤ rexp x * h ^ 2 := mul_le_mul_of_nonneg_left (rexp_sub_one_sub_le hh1) (rexp_nonneg x)
    _ = (rexp x * |h|) * |h| := by rw [← sq_abs h]; ring
    _ ≤ c * |h| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg h)
        rwa [le_div_iff₀' (rexp_pos x)] at hhc

lemma continuous_rexp : Continuous rexp :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_rexp x).continuousAt

lemma tendsto_rexp_atTop : Tendsto rexp atTop atTop :=
  tendsto_atTop_mono add_one_le_rexp (tendsto_atTop_add_const_left atTop 1 tendsto_id)

lemma tendsto_rexp_atBot : Tendsto rexp atBot (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => (rexp (-x))⁻¹) atBot (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_rexp_atTop.comp tendsto_neg_atBot_atTop)
  simpa [rexp_neg] using h1

lemma exists_rexp_eq {y : ℝ} (hy : 0 < y) : ∃ x : ℝ, rexp x = y := by
  have ha : rexp (-y⁻¹) ≤ y := by
    have h1 : 1 + y⁻¹ ≤ rexp (y⁻¹) := add_one_le_rexp (y⁻¹)
    have h2 : y⁻¹ ≤ rexp (y⁻¹) := by linarith
    rw [rexp_neg]
    exact (inv_le_comm₀ (rexp_pos _) hy).mpr h2
  have hb : y ≤ rexp y := by linarith [add_one_le_rexp y]
  have hab : -y⁻¹ ≤ y := by linarith [inv_pos.mpr hy]
  have hivt := intermediate_value_Icc hab continuous_rexp.continuousOn
  obtain ⟨x, _, hx⟩ := hivt ⟨ha, hb⟩
  exact ⟨x, hx⟩

/-- Real natural logarithm `rlog` defined as the exact inverse of `rexp` on `(0, ∞)` (0 on `≤ 0`).
-/
noncomputable def rlog (y : ℝ) : ℝ :=
  if hy : 0 < y then Classical.choose (exists_rexp_eq hy) else 0

lemma rexp_rlog {y : ℝ} (hy : 0 < y) : rexp (rlog y) = y := by
  simp only [rlog, dite_eq_left hy]
  exact Classical.choose_spec (exists_rexp_eq hy)

lemma rlog_rexp (x : ℝ) : rlog (rexp x) = x :=
  rexp_injective (rexp_rlog (rexp_pos x))

lemma rlog_one : rlog 1 = 0 := by rw [← rexp_zero, rlog_rexp]

lemma rlog_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : rlog (a * b) = rlog a + rlog b :=
  rexp_injective (by rw [rexp_rlog (mul_pos ha hb), rexp_add, rexp_rlog ha, rexp_rlog hb])

lemma rlog_inv {a : ℝ} (ha : 0 < a) : rlog a⁻¹ = -rlog a :=
  rexp_injective (by rw [rexp_rlog (inv_pos.mpr ha), rexp_neg, rexp_rlog ha])

lemma rlog_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : rlog (a / b) = rlog a - rlog b := by
  rw [div_eq_mul_inv, rlog_mul ha (inv_pos.mpr hb), rlog_inv hb, sub_eq_add_neg]

lemma rlog_pow {a : ℝ} (ha : 0 < a) (n : ℕ) : rlog (a ^ n) = (n : ℝ) * rlog a :=
  rexp_injective (by rw [rexp_rlog (pow_pos ha n), rexp_nat_mul, rexp_rlog ha])

lemma rlog_le_rlog {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : rlog a ≤ rlog b := by
  rw [← rexp_le_rexp, rexp_rlog ha, rexp_rlog (lt_of_lt_of_le ha hab)]
  exact hab

lemma rlog_lt_rlog {a b : ℝ} (ha : 0 < a) (hab : a < b) : rlog a < rlog b := by
  rw [← rexp_lt_rexp, rexp_rlog ha, rexp_rlog (lt_trans ha hab)]
  exact hab

lemma rlog_nonneg {a : ℝ} (ha : 1 ≤ a) : 0 ≤ rlog a := by
  rw [← rlog_one]; exact rlog_le_rlog zero_lt_one ha

lemma rlog_pos {a : ℝ} (ha : 1 < a) : 0 < rlog a := by
  rw [← rlog_one]; exact rlog_lt_rlog zero_lt_one ha

lemma rlog_le_sub_one {a : ℝ} (ha : 0 < a) : rlog a ≤ a - 1 := by
  have := add_one_le_rexp (rlog a)
  rw [rexp_rlog ha] at this
  linarith

lemma rlog_two_pos : 0 < rlog 2 := rlog_pos (by norm_num)

lemma two_lt_rexp_one : (2 : ℝ) < rexp 1 := by
  have h := rexp_sum_range_le (by norm_num : (0 : ℝ) ≤ 1) 3
  simp [Finset.sum_range_succ, expTerm, Nat.factorial] at h
  linarith

lemma rlog_two_lt_one : rlog 2 < 1 := by
  rw [← rlog_rexp 1]; exact rlog_lt_rlog (by norm_num) two_lt_rexp_one

lemma five_lt_rexp_two : (5 : ℝ) < rexp 2 := by
  have h := rexp_sum_range_le (by norm_num : (0 : ℝ) ≤ 2) 4
  simp [Finset.sum_range_succ, expTerm, Nat.factorial] at h
  linarith

lemma rlog_five_lt_two : rlog 5 < 2 := by
  rw [← rlog_rexp 2]; exact rlog_lt_rlog (by norm_num) five_lt_rexp_two

lemma rlog_sqrt {a : ℝ} (ha : 0 < a) : rlog (Real.sqrt a) = rlog a / 2 := by
  have h1 := rlog_mul (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr ha)
  rw [Real.mul_self_sqrt ha.le] at h1
  linarith

/-- Real power `rpow a s = a^s` for positive base `a > 0` (`0` for `a ≤ 0`). -/
noncomputable def rpow (a s : ℝ) : ℝ :=
  if a ≤ 0 then 0 else rexp (s * rlog a)

lemma rpow_of_pos {a : ℝ} (ha : 0 < a) (s : ℝ) : rpow a s = rexp (s * rlog a) := by
  simp [rpow, not_le.mpr ha]

lemma rpow_pos {a : ℝ} (ha : 0 < a) (s : ℝ) : 0 < rpow a s := by
  rw [rpow_of_pos ha]; exact rexp_pos _

lemma rpow_nonneg {a : ℝ} (ha : 0 < a) (s : ℝ) : 0 ≤ rpow a s := (rpow_pos ha s).le

lemma rpow_zero {a : ℝ} (ha : 0 < a) : rpow a 0 = 1 := by
  rw [rpow_of_pos ha, zero_mul, rexp_zero]

lemma rpow_one {a : ℝ} (ha : 0 < a) : rpow a 1 = a := by
  rw [rpow_of_pos ha, one_mul, rexp_rlog ha]

lemma one_rpow (s : ℝ) : rpow 1 s = 1 := by
  rw [rpow_of_pos zero_lt_one, rlog_one, mul_zero, rexp_zero]

lemma rpow_add {a : ℝ} (ha : 0 < a) (s t : ℝ) : rpow a (s + t) = rpow a s * rpow a t := by
  rw [rpow_of_pos ha, rpow_of_pos ha, rpow_of_pos ha, add_mul, rexp_add]

lemma rpow_neg {a : ℝ} (ha : 0 < a) (s : ℝ) : rpow a (-s) = (rpow a s)⁻¹ := by
  rw [rpow_of_pos ha, rpow_of_pos ha, neg_mul, rexp_neg]

lemma rpow_sub {a : ℝ} (ha : 0 < a) (s t : ℝ) : rpow a (s - t) = rpow a s / rpow a t := by
  rw [sub_eq_add_neg, rpow_add ha, rpow_neg ha, div_eq_mul_inv]

lemma rpow_mul {a : ℝ} (ha : 0 < a) (s t : ℝ) : rpow (rpow a s) t = rpow a (s * t) := by
  rw [rpow_of_pos (rpow_pos ha s), rpow_of_pos ha, rpow_of_pos ha, rlog_rexp]
  ring_nf

lemma mul_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℝ) :
    rpow (a * b) s = rpow a s * rpow b s := by
  rw [rpow_of_pos (mul_pos ha hb), rpow_of_pos ha, rpow_of_pos hb, rlog_mul ha hb, mul_add,
    rexp_add]

lemma div_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℝ) :
    rpow (a / b) s = rpow a s / rpow b s := by
  rw [rpow_of_pos (div_pos ha hb), rpow_of_pos ha, rpow_of_pos hb, rlog_div ha hb, mul_sub,
    rexp_sub]

lemma rpow_natCast {a : ℝ} (ha : 0 < a) (n : ℕ) : rpow a (n : ℝ) = a ^ n := by
  rw [rpow_of_pos ha, rexp_nat_mul, rexp_rlog ha]

lemma rpow_two {a : ℝ} (ha : 0 < a) : rpow a 2 = a ^ 2 := by
  simpa using rpow_natCast ha 2

lemma rpow_half_eq_sqrt {a : ℝ} (ha : 0 < a) : rpow a (1 / 2) = Real.sqrt a := by
  rw [rpow_of_pos ha, ← rexp_rlog (Real.sqrt_pos.mpr ha), rlog_sqrt ha]
  ring_nf

lemma rlog_rpow {a : ℝ} (ha : 0 < a) (s : ℝ) : rlog (rpow a s) = s * rlog a := by
  rw [rpow_of_pos ha, rlog_rexp]

lemma rpow_le_rpow {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {s : ℝ} (hs : 0 ≤ s) :
    rpow a s ≤ rpow b s := by
  rw [rpow_of_pos ha, rpow_of_pos (lt_of_lt_of_le ha hab), rexp_le_rexp]
  exact mul_le_mul_of_nonneg_left (rlog_le_rlog ha hab) hs

lemma rpow_le_rpow_of_exponent_le {a : ℝ} (ha : 1 ≤ a) {s t : ℝ} (hst : s ≤ t) :
    rpow a s ≤ rpow a t := by
  rw [rpow_of_pos (lt_of_lt_of_le zero_lt_one ha), rpow_of_pos (lt_of_lt_of_le zero_lt_one ha),
    rexp_le_rexp]
  exact mul_le_mul_of_nonneg_right hst (rlog_nonneg ha)

lemma rpow_le_rpow_of_exponent_ge {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) {s t : ℝ} (hst : s ≤ t) :
    rpow a t ≤ rpow a s := by
  rw [rpow_of_pos ha0, rpow_of_pos ha0, rexp_le_rexp]
  have hlog : rlog a ≤ 0 := by rw [← rlog_one]; exact rlog_le_rlog ha0 ha1
  exact mul_le_mul_of_nonpos_right hst hlog

lemma rpow_lt_rpow {a b : ℝ} (ha : 0 < a) (hab : a < b) {s : ℝ} (hs : 0 < s) :
    rpow a s < rpow b s := by
  rw [rpow_of_pos ha, rpow_of_pos (lt_trans ha hab), rexp_lt_rexp]
  exact mul_lt_mul_of_pos_left (rlog_lt_rlog ha hab) hs

/-- Base-2 real logarithm. -/
noncomputable def rlog2 (x : ℝ) : ℝ := rlog x / rlog 2

/-- Hyperbolic cosine defined via `rexp`. -/
noncomputable def rcosh (x : ℝ) : ℝ := (rexp x + rexp (-x)) / 2

lemma one_le_rcosh (x : ℝ) : 1 ≤ rcosh x := by
  unfold rcosh
  have hpos := rexp_pos x
  rw [rexp_neg]
  have hsq : 0 ≤ (rexp x - 1) ^ 2 := sq_nonneg _
  have : 2 * rexp x ≤ rexp x * rexp x + 1 := by nlinarith
  have h1 : 2 ≤ rexp x + (rexp x)⁻¹ := by
    rw [← mul_le_mul_iff_left₀ hpos]
    field_simp
    linarith
  linarith

lemma one_lt_rcosh_of_ne_zero {x : ℝ} (hx : x ≠ 0) : 1 < rcosh x := by
  unfold rcosh
  have hpos := rexp_pos x
  have hne : rexp x ≠ 1 := by
    intro h; exact hx (rexp_injective (by rwa [rexp_zero]))
  have hsq : 0 < (rexp x - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  rw [rexp_neg]
  have : 2 * rexp x < rexp x * rexp x + 1 := by nlinarith
  have h1 : 2 < rexp x + (rexp x)⁻¹ := by
    rw [← mul_lt_mul_iff_left₀ hpos]
    field_simp
    linarith
  linarith

lemma rcosh_le_rexp_abs (x : ℝ) : rcosh x ≤ rexp |x| := by
  unfold rcosh
  have h1 : rexp x ≤ rexp |x| := rexp_mono (le_abs_self x)
  have h2 : rexp (-x) ≤ rexp |x| := rexp_mono (neg_le_abs x)
  linarith

lemma two_pow_mul_factorial_le_double_factorial (k : ℕ) :
    2 ^ k * k.factorial ≤ (2 * k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ,
        Nat.factorial_succ, mul_assoc]
    rw [h1, pow_succ, Nat.factorial_succ]
    have h2 : 2 * (k + 1) ≤ (2 * k + 2) * (2 * k + 1) := by nlinarith
    calc 2 ^ k * 2 * ((k + 1) * k.factorial)
        = (2 * (k + 1)) * (2 ^ k * k.factorial) := by ring
      _ ≤ ((2 * k + 2) * (2 * k + 1)) * (2 * k).factorial := Nat.mul_le_mul h2 ih
      _ = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by ring

/-- **Lemma L1a (sub-Gaussian bound for `cosh`):** `cosh(x) ≤ exp(x²/2)` for all `x ∈ ℝ`,
proved purely via term-by-term comparison `2^k k! ≤ (2k)!`. -/
lemma rcosh_le_rexp_half_sq (x : ℝ) : rcosh x ≤ rexp (x ^ 2 / 2) := by
  have hpart : ∀ M : ℕ,
      ((∑ n ∈ Finset.range (2 * M), expTerm x n) + (∑ n ∈ Finset.range (2 * M), expTerm (-x) n)) / 2
        ≤ ∑ k ∈ Finset.range M, expTerm (x ^ 2 / 2) k := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have h1 : 2 * (M + 1) = (2 * M + 1) + 1 := by omega
      rw [h1, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      have hodd : expTerm x (2 * M + 1) + expTerm (-x) (2 * M + 1) = 0 := by
        unfold expTerm
        rw [Odd.neg_pow ⟨M, rfl⟩]
        ring
      have heven : (expTerm x (2 * M) + expTerm (-x) (2 * M)) / 2 =
          (x ^ 2) ^ M / ((2 * M).factorial : ℝ) := by
        unfold expTerm
        rw [Even.neg_pow ⟨M, by omega⟩, pow_mul]
        ring
      have hterm : (x ^ 2) ^ M / ((2 * M).factorial : ℝ) ≤ expTerm (x ^ 2 / 2) M := by
        unfold expTerm
        rw [div_pow]
        have hfac : (2 : ℝ) ^ M * (M.factorial : ℝ) ≤ ((2 * M).factorial : ℝ) := by
          exact_mod_cast two_pow_mul_factorial_le_double_factorial M
        have hpos1 : (0 : ℝ) < (2 : ℝ) ^ M * (M.factorial : ℝ) := by positivity
        rw [div_div]
        exact div_le_div_of_nonneg_left (by positivity) hpos1 hfac
      linarith
  have hL : Tendsto (fun M : ℕ =>
      ((∑ n ∈ Finset.range (2 * M), expTerm x n) + (∑ n ∈ Finset.range (2 * M), expTerm (-x) n)) /
        2)
      atTop (𝓝 (rcosh x)) := by
    have h2 : Tendsto (fun M : ℕ => 2 * M) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
    exact (((tendsto_expPartialSum x).comp h2).add
      ((tendsto_expPartialSum (-x)).comp h2)).div_const 2
  have hR : Tendsto (fun M : ℕ => ∑ k ∈ Finset.range M, expTerm (x ^ 2 / 2) k)
      atTop (𝓝 (rexp (x ^ 2 / 2))) := tendsto_expPartialSum (x ^ 2 / 2)
  exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall hpart)

/-- **Lemma L1a (combined):** `cosh(x) ≤ min(exp(x²/2), exp(|x|))`. -/
lemma rcosh_le_rexp_min (x : ℝ) : rcosh x ≤ rexp (min (x ^ 2 / 2) |x|) := by
  rcases le_total (x ^ 2 / 2) |x| with h | h
  · rw [min_eq_left h]; exact rcosh_le_rexp_half_sq x
  · rw [min_eq_right h]; exact rcosh_le_rexp_abs x

/-- **Lemma L1b (Laurent–Massart log bound):** for `0 ≤ t < 1/2`,
`-1/2 * log(1 - 2t) - t ≤ t² / (1 - 2t)`. Elementary proof via `1 + y + y²/2 ≤ exp(y)`. -/
lemma laurent_massart_log_bound {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1 / 2) :
    -(1 / 2 : ℝ) * rlog (1 - 2 * t) - t ≤ t ^ 2 / (1 - 2 * t) := by
  have hpos : 0 < 1 - 2 * t := by linarith
  have hne : 1 - 2 * t ≠ 0 := hpos.ne'
  let y : ℝ := 2 * t + 2 * t ^ 2 / (1 - 2 * t)
  have hy0 : 0 ≤ y := add_nonneg (by linarith) (div_nonneg (by positivity) hpos.le)
  have hexp3 : 1 + y + y ^ 2 / 2 ≤ rexp y := by
    have h := rexp_sum_range_le hy0 3
    simp [Finset.sum_range_succ, expTerm, Nat.factorial] at h
    linarith
  have hprod : 1 ≤ (1 - 2 * t) * (1 + y + y ^ 2 / 2) := by
    have hident : (1 - 2 * t) * (1 + y + y ^ 2 / 2) = 1 + 2 * t ^ 4 / (1 - 2 * t) := by
      dsimp only [y]
      field_simp [hne]
      ring
    rw [hident]
    have hnn : 0 ≤ 2 * t ^ 4 / (1 - 2 * t) := div_nonneg (by positivity) hpos.le
    linarith
  have hge1 : 1 ≤ (1 - 2 * t) * rexp y :=
    hprod.trans (mul_le_mul_of_nonneg_left hexp3 hpos.le)
  have hlog : 0 ≤ rlog (1 - 2 * t) + y := by
    have := rlog_le_rlog zero_lt_one hge1
    rw [rlog_one, rlog_mul hpos (rexp_pos y), rlog_rexp] at this
    exact this
  dsimp only [y] at hlog
  have hdiv : 2 * t ^ 2 / (1 - 2 * t) = 2 * (t ^ 2 / (1 - 2 * t)) := by ring
  linarith

/-- **Lemma L1c (Laurent–Massart exact optimizer):** for `D > 0`, `x ≥ 0`,
`r = √(x / D)`, `t = r / (1 + 2r)`, we have `t * (2√(Dx) + 2x) - D t² / (1 - 2t) = x`. -/
lemma laurent_massart_opt_identity {D x : ℝ} (hD : 0 < D) (hx : 0 ≤ x) :
    let r := Real.sqrt (x / D)
    let t := r / (1 + 2 * r)
    0 ≤ t ∧ t < 1 / 2 ∧ t * (2 * Real.sqrt (D * x) + 2 * x) - D * t ^ 2 / (1 - 2 * t) = x := by
  intro r t
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hden : 0 < 1 + 2 * r := by linarith
  refine ⟨div_nonneg hr hden.le, ?_, ?_⟩
  · rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]; linarith
  · have hr2 : r ^ 2 = x / D := Real.sq_sqrt (div_nonneg hx hD.le)
    have hDr2 : D * r ^ 2 = x := by rw [hr2]; field_simp
    have hsq : Real.sqrt (D * x) = D * r := by
      have h1 : D * x = (D * r) ^ 2 := by rw [mul_pow, hr2]; field_simp
      rw [h1, Real.sqrt_sq (mul_nonneg hD.le hr)]
    have h12t : 1 - 2 * t = 1 / (1 + 2 * r) := by
      dsimp only [t]; field_simp; ring
    rw [hsq, h12t]
    dsimp only [t]
    have hden_ne : (1 + 2 * r) ≠ 0 := hden.ne'
    calc r / (1 + 2 * r) * (2 * (D * r) + 2 * x) - D * (r / (1 + 2 * r)) ^ 2 / (1 / (1 + 2 * r))
        = (2 * (D * r ^ 2) + 2 * r * x - D * r ^ 2) / (1 + 2 * r) := by field_simp
      _ = (2 * x + 2 * r * x - x) / (1 + 2 * r) := by rw [hDr2]
      _ = x * (1 + 2 * r) / (1 + 2 * r) := by ring
      _ = x := by rw [mul_div_cancel_right₀ _ hden_ne]

/-- **Lemma L1d (Telescoping sum):** `∑' m : ℕ, 1 / ((m + 1) * (m + 2)) = 1` in `ℝ` and `ℝ≥0∞`. -/
lemma telescoping_hasSum_real :
  HasSum (fun m : ℕ => (1 : ℝ) / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun m => by positivity)]
  have hsum : ∀ N : ℕ, ∑ m ∈ Finset.range N, (1 : ℝ) / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) =
      1 - 1 / ((N + 1 : ℕ) : ℝ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (N : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring
  simp_rw [hsum]
  have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hcomp := tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
    simpa [Function.comp_def, one_div] using hcomp
  simpa using tendsto_const_nhds.sub h0

lemma telescoping_tsum_ennreal :
    (∑' m : ℕ, ENNReal.ofReal ((1 : ℝ) / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)))) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) telescoping_hasSum_real.summable,
    telescoping_hasSum_real.tsum_eq, ENNReal.ofReal_one]

lemma choose_mul_factorial_eq_descFactorial (M d : ℕ) :
    M.choose d * d.factorial = M.descFactorial d := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]

/-- **Lemma L1e (Binomial sandwich):** `(M / d)^d ≤ C(M, d) ≤ (e M / d)^d` for `1 ≤ d ≤ M`. -/
lemma nat_choose_lower_bound {M d : ℕ} (hd : 1 ≤ d) (hdM : d ≤ M) :
    ((M : ℝ) / (d : ℝ)) ^ d ≤ (M.choose d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hfac : (M.choose d : ℝ) * (d.factorial : ℝ) = ((M.descFactorial d : ℕ) : ℝ) := by
    exact_mod_cast choose_mul_factorial_eq_descFactorial M d
  have hdesc : (M.descFactorial d : ℝ) = ∏ j ∈ Finset.range d, ((M - j : ℕ) : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_prod_range M d
  have hfact_prod : (d.factorial : ℝ) = ∏ j ∈ Finset.range d, ((d - j : ℕ) : ℝ) := by
    have : d.descFactorial d = d.factorial := Nat.descFactorial_self d
    rw [← this]
    exact_mod_cast Nat.descFactorial_eq_prod_range d d
  have hprod_le : ∏ j ∈ Finset.range d, ((M : ℝ) / (d : ℝ)) ≤
      ∏ j ∈ Finset.range d, (((M - j : ℕ) : ℝ) / ((d - j : ℕ) : ℝ)) := by
    refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j hj => ?_
    have hjd : j < d := Finset.mem_range.mp hj
    have hdj_pos : (0 : ℝ) < ((d - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - j)
    rw [div_le_div_iff₀ hd_pos hdj_pos]
    have hnat : M * (d - j) ≤ (M - j) * d := by
      zify [show j ≤ d by omega, show j ≤ M by omega]
      nlinarith
    exact_mod_cast hnat
  have hrhs : ∏ j ∈ Finset.range d, (((M - j : ℕ) : ℝ) / ((d - j : ℕ) : ℝ)) = (M.choose d : ℝ) := by
    rw [Finset.prod_div_distrib, ← hdesc, ← hfact_prod]
    have hfp : (d.factorial : ℝ) ≠ 0 := by positivity
    rw [← hfac]; field_simp
  rw [Finset.prod_const, Finset.card_range, hrhs] at hprod_le
  exact hprod_le

lemma nat_choose_upper_bound {M d : ℕ} (hd : 1 ≤ d) :
    (M.choose d : ℝ) ≤ (rexp 1 * (M : ℝ) / (d : ℝ)) ^ d := by
  have hfac : (M.choose d : ℝ) * (d.factorial : ℝ) = ((M.descFactorial d : ℕ) : ℝ) := by
    exact_mod_cast choose_mul_factorial_eq_descFactorial M d
  have hdesc_le : (M.descFactorial d : ℝ) ≤ (M : ℝ) ^ d := by
    exact_mod_cast Nat.descFactorial_le_pow M d
  have h1 : (M.choose d : ℝ) ≤ (M : ℝ) ^ d / (d.factorial : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < d.factorial), hfac]
    exact hdesc_le
  have hexp : ((d : ℝ) ^ d) / (d.factorial : ℝ) ≤ rexp (d : ℝ) := by
    have h := rexp_sum_range_le (Nat.cast_nonneg d) (d + 1)
    have hterm : expTerm (d : ℝ) d ≤ ∑ n ∈ Finset.range (d + 1), expTerm (d : ℝ) n :=
      Finset.single_le_sum (fun n _ => expTerm_nonneg (Nat.cast_nonneg d) n)
        (Finset.mem_range.mpr (Nat.lt_succ_self d))
    simpa [expTerm] using hterm.trans h
  have hexpd : rexp (d : ℝ) = (rexp 1) ^ d := by
    simpa [mul_one] using rexp_nat_mul d 1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hinv : (1 : ℝ) / (d.factorial : ℝ) ≤ (rexp 1 / (d : ℝ)) ^ d := by
    rw [div_pow, le_div_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) ^ d)]
    rw [← hexpd]
    simpa [div_eq_mul_inv, mul_comm] using hexp
  calc (M.choose d : ℝ)
      ≤ (M : ℝ) ^ d / (d.factorial : ℝ) := h1
    _ = (M : ℝ) ^ d * (1 / (d.factorial : ℝ)) := by ring
    _ ≤ (M : ℝ) ^ d * (rexp 1 / (d : ℝ)) ^ d := mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = (rexp 1 * (M : ℝ) / (d : ℝ)) ^ d := by rw [← mul_pow]; ring

/-- Exact stars-and-bars cardinality: `|{m : Fin d → ℕ | ∑ r, m r = S}| = C(S + d - 1, d - 1)`. -/
def simplexShell (d S : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.range (S + 1))).filter (fun m => ∑ r, m r = S)

lemma card_simplexShell (d : ℕ) (hd : 1 ≤ d) (S : ℕ) :
    (simplexShell d S).card = (S + d - 1).choose (d - 1) := by
  induction d generalizing S with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero =>
      simp only [Nat.add_sub_cancel, Nat.choose_zero_right]
      have hcard : simplexShell 1 S = {fun _ => S} := by
        ext m
        simp only [simplexShell, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
          Finset.mem_singleton, Fin.sum_univ_one]
        constructor
        · rintro ⟨_, h⟩; ext i; fin_cases i; exact h
        · rintro rfl; exact ⟨fun _ => Nat.lt_succ_self S, rfl⟩
      rw [hcard, Finset.card_singleton]
    | succ d' =>
      let d1 := d' + 1
      have hd1 : 1 ≤ d1 := Nat.succ_le_succ (Nat.zero_le d')
      have hpart : (simplexShell (d1 + 1) S).card =
          ∑ k ∈ Finset.range (S + 1), (simplexShell d1 (S - k)).card := by
        have hbi : simplexShell (d1 + 1) S =
            (Finset.range (S + 1)).biUnion (fun k =>
              (simplexShell d1 (S - k)).image (fun m' => Fin.snoc m' k)) := by
          ext m
          simp only [simplexShell, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
            Finset.mem_biUnion, Finset.mem_image]
          constructor
          · rintro ⟨_, hsum⟩
            have hsum' : (∑ i : Fin d1, m i.castSucc) + m (Fin.last d1) = S := by
              simpa [Fin.sum_univ_castSucc] using hsum
            refine ⟨m (Fin.last d1), by omega, fun i => m i.castSucc, ⟨fun i => ?_, ?_⟩, ?_⟩
            · have hle : m i.castSucc ≤ ∑ j : Fin d1, m j.castSucc :=
                Finset.single_le_sum (f := fun j : Fin d1 => m j.castSucc)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              dsimp only
              omega
            · dsimp only; omega
            · ext i; refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc]
          · rintro ⟨k, hk, m', ⟨hm'b, hm's⟩, rfl⟩
            refine ⟨fun i => ?_, ?_⟩
            · refine Fin.lastCases ?_ (fun j => ?_) i
              · simp [Fin.snoc]; omega
              · simp [Fin.snoc]; have := hm'b j; omega
            · rw [Fin.sum_univ_castSucc]
              simp only [Fin.snoc_castSucc, Fin.snoc_last]
              omega
        rw [hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun k _ => Finset.card_image_of_injective _ ?_
          intro a b hab
          ext i
          have := congr_fun hab i.castSucc
          simpa [Fin.snoc_castSucc] using this
        · intro k₁ _ k₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro m hm₁ hm₂
          rcases Finset.mem_image.mp hm₁ with ⟨a, _, rfl⟩
          rcases Finset.mem_image.mp hm₂ with ⟨b, _, hba⟩
          have := congr_fun hba (Fin.last d1)
          simp [Fin.snoc_last] at this
          exact hne this.symm
      rw [hpart]
      have hih : ∑ k ∈ Finset.range (S + 1), (simplexShell d1 (S - k)).card =
          ∑ j ∈ Finset.range (S + 1), (j + d').choose d' := by
        rw [← Finset.sum_range_reflect (fun j => (j + d').choose d') (S + 1)]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkS : k ≤ S := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [ih hd1 (S - k)]
        have h1 : S + 1 - 1 - k = S - k := by omega
        have h2 : d1 - 1 = d' := by omega
        have h3 : S - k + d1 - 1 = S - k + d' := by omega
        rw [h1, h2, h3]
      rw [hih]
      have hgoal : (S + (d1 + 1) - 1).choose (d1 + 1 - 1) = (S + d' + 1).choose (d' + 1) := by
        rfl
      rw [hgoal]
      clear hpart hih hgoal ih
      induction S with
      | zero => simp
      | succ S ihS =>
        rw [Finset.sum_range_succ, ihS,
          show S + 1 + d' + 1 = (S + d' + 1) + 1 by omega,
          show S + 1 + d' = S + d' + 1 by omega]
        conv_rhs => rw [Nat.choose_succ_succ]
        rw [add_comm]

/-- Positive-coordinate simplex `{m : Fin d → ℕ | (∀ r, 1 ≤ m r) ∧ ∑ m r ≤ M}` has cardinality
`C(M, d)`. -/
def posSimplex (d M : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 M)).filter (fun m => ∑ r, m r ≤ M)

lemma card_posSimplex (d : ℕ) (hd : 1 ≤ d) (M : ℕ) :
    (posSimplex d M).card = M.choose d := by
  by_cases hMd : M < d
  · rw [Nat.choose_eq_zero_of_lt hMd, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro m hm
    simp only [posSimplex, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hm
    have hsum : d ≤ ∑ r : Fin d, m r := by
      calc d = ∑ _r : Fin d, 1 := by simp
        _ ≤ ∑ r : Fin d, m r := Finset.sum_le_sum fun r _ => (hm.1 r).1
    omega
  · push Not at hMd
    let R := M - d
    have hbi : posSimplex d M =
        (Finset.range (R + 1)).biUnion (fun S =>
          (simplexShell d S).image (fun m' r => m' r + 1)) := by
      ext m
      simp only [posSimplex, simplexShell, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hb, hsum⟩
        have hge : d ≤ ∑ r : Fin d, m r := by
          calc d = ∑ _r : Fin d, 1 := by simp
            _ ≤ ∑ r : Fin d, m r := Finset.sum_le_sum fun r _ => (hb r).1
        have hsub : (∑ j : Fin d, (m j - 1)) + d = ∑ j : Fin d, m j := by
          have : ∑ j : Fin d, ((m j - 1) + 1) = ∑ j : Fin d, m j :=
            Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hb j).1
          rw [Finset.sum_add_distrib] at this
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
            mul_one] at this
          exact this
        refine ⟨(∑ r, m r) - d, by omega, fun r => m r - 1, ⟨fun r => ?_, ?_⟩, ?_⟩
        · have hle : m r - 1 ≤ ∑ j : Fin d, (m j - 1) :=
            Finset.single_le_sum (f := fun j : Fin d => m j - 1)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
          dsimp only; omega
        · dsimp only; omega
        · ext r; exact Nat.sub_add_cancel (hb r).1
      · rintro ⟨S, hS, m', ⟨hm'b, hm's⟩, rfl⟩
        refine ⟨fun r => ⟨Nat.succ_le_succ (Nat.zero_le _), ?_⟩, ?_⟩
        · have := hm'b r; dsimp only [R] at hS; dsimp only; omega
        · have hsum_add : ∑ r : Fin d, (m' r + 1) = (∑ r : Fin d, m' r) + d := by
            rw [Finset.sum_add_distrib]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          change ∑ r : Fin d, (m' r + 1) ≤ M
          rw [hsum_add]
          dsimp only [R] at hS
          omega
    rw [hbi, Finset.card_biUnion]
    · have hcard : ∑ S ∈ Finset.range (R + 1),
          ((simplexShell d S).image (fun m' r => m' r + 1)).card =
          ∑ S ∈ Finset.range (R + 1), (S + (d - 1)).choose (d - 1) := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.card_image_of_injective _ (fun a b hab =>
          by ext r; exact Nat.succ.inj (congr_fun hab r)),
          card_simplexShell d hd S]
        congr 1; omega
      rw [hcard]
      have hhockey : ∀ n : ℕ, ∑ S ∈ Finset.range (n + 1), (S + (d - 1)).choose (d - 1) =
          (n + d).choose d := by
        intro n
        induction n with
        | zero => simp [Nat.choose_self]
        | succ n ihn =>
          rw [Finset.sum_range_succ, ihn,
            show n + 1 + d = (n + d) + 1 by omega,
            show n + 1 + (d - 1) = n + d by omega]
          have hd' : d = (d - 1) + 1 := by omega
          conv_rhs => rw [hd', Nat.choose_succ_succ, Nat.succ_eq_add_one, ← hd']
          rw [add_comm]
      rw [hhockey R]
      congr 1; omega
    · intro S₁ _ S₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro m hm₁ hm₂
      rcases Finset.mem_image.mp hm₁ with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hm₂ with ⟨b, hb, hba⟩
      have hab : a = b := by ext r; exact Nat.succ.inj (congr_fun hba.symm r)
      subst hab
      simp only [simplexShell, Finset.mem_filter] at ha hb
      exact hne (ha.2.symm.trans hb.2)

/-- Nonzero nonnegative simplex `{m : Fin d → ℕ | 1 ≤ ∑ m r ∧ ∑ m r ≤ M}` has cardinality `C(M +
d, d) - 1`. -/
def fullActiveSimplex (d M : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.range (M + 1))).filter
    (fun m => 1 ≤ ∑ r, m r ∧ ∑ r, m r ≤ M)

lemma card_fullActiveSimplex (d : ℕ) (hd : 1 ≤ d) (M : ℕ) :
    (fullActiveSimplex d M).card = (M + d).choose d - 1 := by
  let allSimp := (Fintype.piFinset (fun _ : Fin d => Finset.range (M + 1))).filter
    (fun m => ∑ r, m r ≤ M)
  have hcard_all : allSimp.card = (M + d).choose d := by
    have heq : allSimp.card = (posSimplex d (M + d)).card := by
      have hbi : posSimplex d (M + d) = allSimp.image (fun m r => m r + 1) := by
        ext m
        simp only [posSimplex, allSimp, Finset.mem_filter, Fintype.mem_piFinset,
          Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨hb, hsum⟩
          have hsub : (∑ r : Fin d, (m r - 1)) + d = ∑ r : Fin d, m r := by
            have : ∑ r : Fin d, ((m r - 1) + 1) = ∑ r : Fin d, m r :=
              Finset.sum_congr rfl fun r _ => Nat.sub_add_cancel (hb r).1
            rw [Finset.sum_add_distrib] at this
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
              mul_one] at this
            exact this
          refine ⟨fun r => m r - 1, ⟨fun r => ?_, ?_⟩, ?_⟩
          · have hle : m r - 1 ≤ ∑ j : Fin d, (m j - 1) :=
              Finset.single_le_sum (f := fun j : Fin d => m j - 1)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
            dsimp only; omega
          · dsimp only; omega
          · ext r; exact Nat.sub_add_cancel (hb r).1
        · rintro ⟨m', ⟨hm'b, hm's⟩, rfl⟩
          refine ⟨fun r => ⟨Nat.succ_le_succ (Nat.zero_le _), ?_⟩, ?_⟩
          · have := hm'b r; dsimp only; omega
          · have hsum_add : ∑ r : Fin d, (m' r + 1) = (∑ r : Fin d, m' r) + d := by
              rw [Finset.sum_add_distrib]
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
            change ∑ r : Fin d, (m' r + 1) ≤ M + d
            rw [hsum_add]
            omega
      rw [hbi,
        Finset.card_image_of_injective _ (fun a b hab =>
        by ext r; exact Nat.succ.inj (congr_fun hab r))]
    rw [heq, card_posSimplex d hd (M + d)]
  have hzero : (fun _ : Fin d => (0 : ℕ)) ∈ allSimp := by
    simp [allSimp]
  have herase : fullActiveSimplex d M = allSimp.erase (fun _ => 0) := by
    ext m
    simp only [fullActiveSimplex, allSimp, Finset.mem_erase, Finset.mem_filter,
      Fintype.mem_piFinset,
      Finset.mem_range]
    constructor
    · rintro ⟨hb, h1, hM⟩
      refine ⟨?_, hb, hM⟩
      intro h0; subst h0; simp at h1
    · rintro ⟨hne, hb, hM⟩
      refine ⟨hb, ?_, hM⟩
      by_contra hlt
      have h0 : ∑ r : Fin d, m r = 0 := by omega
      apply hne; ext r
      exact (Finset.sum_eq_zero_iff.mp h0 r (Finset.mem_univ r))
  rw [herase, Finset.card_erase_of_mem hzero, hcard_all]

end ExpLogPow

/-! ## Section 2A: Rolle/MVT, 1D Riemann Integral, and 1D Gaussian CDF/Moments/MGF -/

section RiemannGaussian

lemma hasDerivAt_neg' {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => -f t) (-f') x := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have h : HasFDerivAt (fun t => -f t) (-ContinuousLinearMap.toSpanSingleton ℝ f') x :=
    HasFDerivAt.neg hf
  convert h using 1
  ext; simp [ContinuousLinearMap.toSpanSingleton_apply]

lemma hasDerivAt_sub' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t - g t) (f' - g') x := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have h : HasFDerivAt (fun t => f t - g t)
      (ContinuousLinearMap.toSpanSingleton ℝ f' - ContinuousLinearMap.toSpanSingleton ℝ g') x :=
    HasFDerivAt.sub hf hg
  convert h using 1
  ext; simp [ContinuousLinearMap.toSpanSingleton_apply]

lemma hasDerivAt_const_mul' (c : ℝ) {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => c * f t) (c * f') x := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have h : HasFDerivAt (fun t => c * f t) (c • ContinuousLinearMap.toSpanSingleton ℝ f') x :=
    HasFDerivAt.const_smul hf c
  convert h using 1
  ext; simp [ContinuousLinearMap.toSpanSingleton_apply]

lemma hasDerivAt_div_const' (c : ℝ) {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => f t / c) (f' / c) x := by
  simpa [div_eq_inv_mul] using hasDerivAt_const_mul' c⁻¹ hf

lemma hasDerivAt_sub_const' (c : ℝ) {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => f t - c) f' x := by
  simpa using hasDerivAt_sub' hf (hasDerivAt_const x c)

lemma hasDerivAt_mul' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t * g t) (f' * g x + f x * g') x := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have h := HasFDerivAt.mul hf hg
  convert h using 1
  ext
  change (1 : ℝ) • (f' * g x + f x * g') = f x • ((1 : ℝ) • g') + g x • ((1 : ℝ) • f')
  simp only [smul_eq_mul]
  ring

lemma hasDerivAt_eq_zero_of_isLocalMax {f : ℝ → ℝ} {c d : ℝ}
    (hmax : ∀ᶠ x in 𝓝 c, f x ≤ f c) (hd : HasDerivAt f d c) : d = 0 := by
  have hlo := (hasDerivAt_iff_isLittleO_nhds_zero.mp hd)
  rw [Asymptotics.isLittleO_iff] at hlo
  have hcont : Tendsto (fun h : ℝ => c + h) (𝓝 0) (𝓝 c) := by
    have h0 : ContinuousAt (fun h : ℝ => c + h) 0 :=
      (continuous_const.add continuous_id).continuousAt
    simpa [add_zero] using h0.tendsto
  have hev1 : ∀ᶠ h in 𝓝 (0 : ℝ), f (c + h) ≤ f c := hcont.eventually hmax
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpos : 0 < -d / 2 := by linarith
    have hev := (hlo hpos).and hev1
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hprop⟩ := hev
    let h := -(δ / 2)
    have hdist : dist h 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith : 0 < δ / 2)]
      linarith
    obtain ⟨h1, h2⟩ := hprop hdist
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_neg,
      abs_of_pos (by linarith : 0 < δ / 2)] at h1
    have h3 := (abs_le.mp h1).1
    dsimp only [h] at h2 h3
    nlinarith
  · have hpos : 0 < d / 2 := by linarith
    have hev := (hlo hpos).and hev1
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hprop⟩ := hev
    let h := δ / 2
    have hdist : dist h 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith : 0 < δ / 2)]
      linarith
    obtain ⟨h1, h2⟩ := hprop hdist
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul,
      abs_of_pos (by linarith : 0 < δ / 2)] at h1
    have h3 := (abs_le.mp h1).1
    dsimp only [h] at h2 h3
    nlinarith

lemma hasDerivAt_eq_zero_of_isLocalMin {f : ℝ → ℝ} {c d : ℝ}
    (hmin : ∀ᶠ x in 𝓝 c, f c ≤ f x) (hd : HasDerivAt f d c) : d = 0 := by
  have hmax : ∀ᶠ x in 𝓝 c, (fun t => -f t) x ≤ (fun t => -f t) c :=
    hmin.mono fun x hx => neg_le_neg hx
  have h0 := hasDerivAt_eq_zero_of_isLocalMax hmax (hasDerivAt_neg' hd)
  linarith

/-- Rolle's theorem on `[a, b]`. -/
lemma exists_hasDerivAt_eq_zero_of_eq {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (heq : f a = f b) : ∃ c ∈ Ioo a b, f' c = 0 := by
  have hne : (Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab.le⟩
  obtain ⟨c₁, hc₁_mem, hc₁_max⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  obtain ⟨c₂, hc₂_mem, hc₂_min⟩ := isCompact_Icc.exists_isMinOn hne hcont
  by_cases h1 : c₁ ∈ Ioo a b
  · refine ⟨c₁, h1, hasDerivAt_eq_zero_of_isLocalMax ?_ (hderiv c₁ h1)⟩
    have hnhds : Icc a b ∈ 𝓝 c₁ := Icc_mem_nhds h1.1 h1.2
    exact Filter.mem_of_superset hnhds fun x hx => hc₁_max hx
  · by_cases h2 : c₂ ∈ Ioo a b
    · refine ⟨c₂, h2, hasDerivAt_eq_zero_of_isLocalMin ?_ (hderiv c₂ h2)⟩
      have hnhds : Icc a b ∈ 𝓝 c₂ := Icc_mem_nhds h2.1 h2.2
      exact Filter.mem_of_superset hnhds fun x hx => hc₂_min hx
    · have hfc1 : f c₁ = f a := by
        rcases eq_or_lt_of_le hc₁_mem.1 with rfl | hlt
        · rfl
        · rcases eq_or_lt_of_le hc₁_mem.2 with rfl | hgt
          · exact heq.symm
          · exact absurd ⟨hlt, hgt⟩ h1
      have hfc2 : f c₂ = f a := by
        rcases eq_or_lt_of_le hc₂_mem.1 with rfl | hlt
        · rfl
        · rcases eq_or_lt_of_le hc₂_mem.2 with rfl | hgt
          · exact heq.symm
          · exact absurd ⟨hlt, hgt⟩ h2
      let m := (a + b) / 2
      have hm : m ∈ Ioo a b := ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
      refine ⟨m, hm, hasDerivAt_eq_zero_of_isLocalMax ?_ (hderiv m hm)⟩
      have hnhds : Icc a b ∈ 𝓝 m := Icc_mem_nhds hm.1 hm.2
      refine Filter.mem_of_superset hnhds fun x hx => ?_
      have hx_le : f x ≤ f a := hfc1 ▸ hc₁_max hx
      have ha_le : f a ≤ f m := hfc2 ▸ hc₂_min ⟨hm.1.le, hm.2.le⟩
      exact le_trans hx_le ha_le


end RiemannGaussian
end SolveAll.AdaptiveMinimaxNonparametricTesting

end

end Papers.adaptive_minimax_testing
