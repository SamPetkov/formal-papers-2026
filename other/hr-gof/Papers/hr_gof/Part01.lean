module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Unconditional Impossibility of Consistent and Everywhere-Nontrivial
Goodness-of-Fit Testing for the Hüsler–Reiss Domain of Attraction",
Hexagon 2612.00918v1 (1 December 2026), https://hexagonmath.org/2612.00918v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/hr-gof-lean/tree/db7115ccf2bdbad16c307770f93df95fb476e4e5
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.MeasurableSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.MeasurableSpace.Pi
public import Mathlib.MeasureTheory.MeasurableSpace.Prod
public import Mathlib.MeasureTheory.OuterMeasure.Basic
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Unconditional Impossibility of Consistent and Everywhere-Nontrivial Goodness-of-Fit Testing for
the Hüsler–Reiss Domain of Attraction (Part 1)

Part 1 of 13 of the Lean 4 formalization of Hexagon `2612.00918v1`.
-/

namespace Papers.hr_gof

@[expose] public section

open Filter Topology Matrix Set
open scoped ENNReal NNReal BigOperators Function

namespace SolveAll.HuslerReissDomainGoodnessOfFit

/-! ### Section 1: Exact Real Exponential `rexp` and Natural Logarithm `rlog` -/

section ExpLog

/-- Exact real exponential function defined via its everywhere-convergent Maclaurin series. -/
noncomputable def rexp (x : ℝ) : ℝ :=
  ∑' k : ℕ, x ^ k / (Nat.factorial k : ℝ)

lemma summable_abs_exp_series (x : ℝ) :
    Summable (fun k : ℕ => |x| ^ k / (Nat.factorial k : ℝ)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * |x|)
  have hbound : ∀ k : ℕ, |x| ^ (N + k) / (Nat.factorial (N + k) : ℝ) ≤
      (|x| ^ N / (Nat.factorial N : ℝ)) * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hfac : (Nat.factorial (N + (k + 1)) : ℝ) =
          ((N + k + 1 : ℕ) : ℝ) * (Nat.factorial (N + k) : ℝ) := by
        rw [← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul]
      have hpos_fac : (0 : ℝ) < (Nat.factorial (N + k) : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hstep : |x| / ((N + k + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
        have hgt : 2 * |x| < ((N + k + 1 : ℕ) : ℝ) := by
          have : (N : ℝ) ≤ ((N + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ N + k + 1)
          linarith
        have hpos : (0 : ℝ) < ((N + k + 1 : ℕ) : ℝ) := by positivity
        rw [div_le_div_iff₀ hpos two_pos]
        linarith
      calc |x| ^ (N + (k + 1)) / (Nat.factorial (N + (k + 1)) : ℝ)
          = (|x| / ((N + k + 1 : ℕ) : ℝ)) * (|x| ^ (N + k) / (Nat.factorial (N + k) : ℝ)) := by
              rw [hfac, ← Nat.add_assoc, pow_succ']
              ring
        _ ≤ (1 / 2 : ℝ) * ((|x| ^ N / (Nat.factorial N : ℝ)) * (1 / 2 : ℝ) ^ k) := by
              refine mul_le_mul hstep ih ?_ (by positivity)
              positivity
        _ = (|x| ^ N / (Nat.factorial N : ℝ)) * (1 / 2 : ℝ) ^ (k + 1) := by
              rw [pow_succ']; ring
  have hgeom : Summable (fun k : ℕ => (|x| ^ N / (Nat.factorial N : ℝ)) * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  have hshift : Summable (fun k : ℕ => |x| ^ (N + k) / (Nat.factorial (N + k) : ℝ)) :=
    Summable.of_nonneg_of_le (fun k => by positivity) hbound hgeom
  rw [← summable_nat_add_iff N]
  simpa [Nat.add_comm] using hshift

lemma summable_exp_series (x : ℝ) :
    Summable (fun k : ℕ => x ^ k / (Nat.factorial k : ℝ)) := by
  refine Summable.of_norm ?_
  simpa [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast] using summable_abs_exp_series x

lemma rexp_zero : rexp 0 = 1 := by
  unfold rexp
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    simp [zero_pow hk]

lemma rexp_add (x y : ℝ) : rexp (x + y) = rexp x * rexp y := by
  unfold rexp
  have hx := summable_exp_series x
  have hy := summable_exp_series y
  have hx_norm : Summable (fun k => ‖x ^ k / (Nat.factorial k : ℝ)‖) := by
    simpa [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast] using summable_abs_exp_series x
  have hy_norm : Summable (fun k => ‖y ^ k / (Nat.factorial k : ℝ)‖) := by
    simpa [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast] using summable_abs_exp_series y
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hx_norm hy_norm]
  refine tsum_congr fun n => ?_
  rw [add_pow, div_eq_mul_inv, Finset.sum_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (x ^ i / (Nat.factorial i : ℝ)) * (y ^ j / (Nat.factorial j : ℝ)))]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hchoose : (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ) =
      (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hfn : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfnk : (Nat.factorial (n - k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← div_eq_mul_inv]
  field_simp [hfn, hfk, hfnk]
  calc x ^ k * y ^ (n - k) * (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) *
        (Nat.factorial (n - k) : ℝ)
      = x ^ k * y ^ (n - k) *
          ((Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ)) := by ring
    _ = x ^ k * y ^ (n - k) * (Nat.factorial n : ℝ) := by rw [hchoose]

lemma rexp_mul_rexp_neg (x : ℝ) : rexp x * rexp (-x) = 1 := by
  rw [← rexp_add, add_neg_cancel, rexp_zero]

lemma rexp_pos (x : ℝ) : 0 < rexp x := by
  have hne : rexp (x / 2) ≠ 0 := by
    intro h0
    have := rexp_mul_rexp_neg (x / 2)
    rw [h0, zero_mul] at this
    norm_num at this
  have hsq : rexp x = rexp (x / 2) * rexp (x / 2) := by
    rw [← rexp_add]; congr 1; ring
  rw [hsq]
  exact mul_self_pos.mpr hne

lemma rexp_neg (x : ℝ) : rexp (-x) = (rexp x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  exact rexp_mul_rexp_neg x

lemma rexp_sub (x y : ℝ) : rexp (x - y) = rexp x / rexp y := by
  rw [sub_eq_add_neg, rexp_add, rexp_neg, div_eq_mul_inv]

lemma one_add_le_rexp_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 1 + x ≤ rexp x := by
  unfold rexp
  have hsub : ∑ k ∈ Finset.range 2, x ^ k / (Nat.factorial k : ℝ) ≤
      ∑' k : ℕ, x ^ k / (Nat.factorial k : ℝ) :=
    Summable.sum_le_tsum (Finset.range 2) (fun k _ => by positivity) (summable_exp_series x)
  simpa [Finset.sum_range_succ] using hsub

lemma one_add_le_rexp (x : ℝ) : 1 + x ≤ rexp x := by
  by_cases hx : 0 ≤ x
  · exact one_add_le_rexp_of_nonneg hx
  · push Not at hx
    by_cases hx1 : x ≤ -1
    · linarith [rexp_pos x]
    · push Not at hx1
      -- Pair terms: rexp x = (1 + x) + ∑' m, (x^(2m+2)/(2m+2)! + x^(2m+3)/(2m+3)!), each pair ≥ 0.
      have hts : HasSum (fun k : ℕ => x ^ k / (Nat.factorial k : ℝ)) (rexp x) :=
        (summable_exp_series x).hasSum
      have hpair : ∀ m : ℕ, 0 ≤ x ^ (2 * m + 2) / (Nat.factorial (2 * m + 2) : ℝ) +
          x ^ (2 * m + 3) / (Nat.factorial (2 * m + 3) : ℝ) := by
        intro m
        have hfac : (Nat.factorial (2 * m + 3) : ℝ) =
            ((2 * m + 3 : ℕ) : ℝ) * (Nat.factorial (2 * m + 2) : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        have hpos : (0 : ℝ) < (Nat.factorial (2 * m + 3) : ℝ) :=
          Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hnum : 0 ≤ x ^ (2 * m + 2) * (((2 * m + 3 : ℕ) : ℝ) + x) := by
          have heven : 0 ≤ x ^ (2 * m + 2) := by
            have : x ^ (2 * m + 2) = (x ^ (m + 1)) ^ 2 := by rw [← pow_mul]; congr 1; omega
            rw [this]; exact sq_nonneg _
          have hlin : 0 ≤ ((2 * m + 3 : ℕ) : ℝ) + x := by
            have : (3 : ℝ) ≤ ((2 * m + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ 2 * m + 3)
            linarith
          exact mul_nonneg heven hlin
        have heq : x ^ (2 * m + 2) / (Nat.factorial (2 * m + 2) : ℝ) +
            x ^ (2 * m + 3) / (Nat.factorial (2 * m + 3) : ℝ) =
            x ^ (2 * m + 2) * (((2 * m + 3 : ℕ) : ℝ) + x) / (Nat.factorial (2 * m + 3) : ℝ) := by
          have hf2 : (Nat.factorial (2 * m + 2) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hf3 : (Nat.factorial (2 * m + 3) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          rw [pow_succ, hfac] at *
          field_simp [hf2]
          ring
        rw [heq]
        exact div_nonneg hnum hpos.le
      have hge : ∀ N : ℕ, 1 + x ≤ ∑ k ∈ Finset.range (2 * N + 2),
          x ^ k / (Nat.factorial k : ℝ) := by
        intro N
        induction N with
        | zero => simp [Finset.sum_range_succ]
        | succ N ih =>
          have hstep : 2 * (N + 1) + 2 = (2 * N + 2) + 1 + 1 := by omega
          rw [hstep, Finset.sum_range_succ, Finset.sum_range_succ]
          linarith [hpair N]
      have htend : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (2 * N + 2),
          x ^ k / (Nat.factorial k : ℝ)) atTop (𝓝 (rexp x)) := by
        have hsub : Tendsto (fun N : ℕ => 2 * N + 2) atTop atTop :=
          tendsto_atTop_mono (fun N => by omega : ∀ N, N ≤ 2 * N + 2) tendsto_id
        exact hts.tendsto_sum_nat.comp hsub
      exact ge_of_tendsto htend (Eventually.of_forall hge)

lemma rexp_strictMono : StrictMono rexp := by
  intro x y hxy
  have h1 : 1 < rexp (y - x) := by linarith [one_add_le_rexp (y - x)]
  have h2 : rexp y = rexp x * rexp (y - x) := by rw [← rexp_add]; congr 1; ring
  rw [h2]
  exact lt_mul_of_one_lt_right (rexp_pos x) h1

lemma rexp_abs_sub_one_le {h : ℝ} (hh : |h| ≤ 1 / 2) : |rexp h - 1| ≤ 2 * |h| := by
  have h1 : rexp h - 1 = ∑' k : ℕ, h ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
    unfold rexp
    rw [Summable.tsum_eq_zero_add (summable_exp_series h)]
    simp
  rw [h1]
  have hterm : ∀ k : ℕ, ‖h ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)‖ ≤ |h| * (1 / 2 : ℝ) ^ k := by
    intro k
    rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    have hfac : (1 : ℝ) ≤ (Nat.factorial (k + 1) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (k + 1))
    calc |h| ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)
        ≤ |h| ^ (k + 1) / 1 := div_le_div_of_nonneg_left (by positivity) one_pos hfac
      _ = |h| * |h| ^ k := by rw [div_one, pow_succ']
      _ ≤ |h| * (1 / 2 : ℝ) ^ k := by gcongr
  have hgeom : Summable (fun k : ℕ => |h| * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  have hsum_norm : Summable (fun k : ℕ => ‖h ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hgeom
  calc |∑' k : ℕ, h ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)|
      = ‖∑' k : ℕ, h ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k : ℕ, ‖h ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k : ℕ, |h| * (1 / 2 : ℝ) ^ k := hsum_norm.tsum_le_tsum hterm hgeom
    _ = |h| * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := tsum_mul_left
    _ = |h| * (1 - 1 / 2 : ℝ)⁻¹ := by rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    _ = 2 * |h| := by norm_num; ring

lemma rexp_continuous : Continuous rexp := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨min (1 / 2) (ε / (4 * rexp x)), by positivity [rexp_pos x], fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hdiff : rexp y - rexp x = rexp x * (rexp (y - x) - 1) := by
    rw [mul_sub, mul_one, ← rexp_add]; congr 1; ring
  have hsmall : |y - x| ≤ 1 / 2 := le_of_lt (lt_of_lt_of_le hy (min_le_left _ _))
  have hsmall2 : |y - x| < ε / (4 * rexp x) := lt_of_lt_of_le hy (min_le_right _ _)
  rw [hdiff, abs_mul, abs_of_pos (rexp_pos x)]
  calc rexp x * |rexp (y - x) - 1|
      ≤ rexp x * (2 * |y - x|) :=
        mul_le_mul_of_nonneg_left (rexp_abs_sub_one_le hsmall) (rexp_pos x).le
    _ < rexp x * (2 * (ε / (4 * rexp x))) := by gcongr; exact rexp_pos x
    _ = ε / 2 := by field_simp [(rexp_pos x).ne']; ring
    _ < ε := by linarith

lemma rexp_tendsto_atTop : Tendsto rexp atTop atTop :=
  tendsto_atTop_mono one_add_le_rexp (tendsto_atTop_add_const_left atTop 1 tendsto_id)

lemma rexp_tendsto_atBot : Tendsto rexp atBot (𝓝 0) := by
  have h : rexp = fun x => (rexp (-x))⁻¹ := by ext x; rw [rexp_neg, inv_inv]
  rw [h]
  exact tendsto_inv_atTop_zero.comp (rexp_tendsto_atTop.comp tendsto_neg_atBot_atTop)

lemma rexp_existsUnique {y : ℝ} (hy : 0 < y) : ∃! x : ℝ, rexp x = y := by
  have ha : ∃ a : ℝ, rexp a ≤ y := by
    have h := (tendsto_order.mp rexp_tendsto_atBot).2 y hy
    obtain ⟨a, ha⟩ := eventually_atBot.mp h
    exact ⟨a, (ha a le_rfl).le⟩
  have hb : ∃ b : ℝ, y ≤ rexp b := by
    have h := (tendsto_atTop.mp rexp_tendsto_atTop) y
    obtain ⟨b, hb⟩ := eventually_atTop.mp h
    exact ⟨b, hb b le_rfl⟩
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  have hab : a ≤ b := by
    by_contra hlt
    push Not at hlt
    have := rexp_strictMono hlt
    linarith
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab rexp_continuous.continuousOn ⟨ha, hb⟩
  exact ⟨x, hx, fun x' hx' => rexp_strictMono.injective (hx'.trans hx.symm)⟩

/-- Exact natural logarithm on `(0, ∞)` (returning `0` on `(-∞, 0]`). -/
noncomputable def rlog (y : ℝ) : ℝ :=
  if h : 0 < y then Classical.choose (rexp_existsUnique h) else 0

lemma rexp_rlog {y : ℝ} (hy : 0 < y) : rexp (rlog y) = y := by
  unfold rlog
  rw [dite_eq_left hy]
  exact (Classical.choose_spec (rexp_existsUnique hy)).1

lemma rlog_rexp (x : ℝ) : rlog (rexp x) = x :=
  rexp_strictMono.injective (rexp_rlog (rexp_pos x))

lemma rlog_one : rlog 1 = 0 := by
  rw [← rexp_zero, rlog_rexp]

lemma rlog_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : rlog (x * y) = rlog x + rlog y := by
  apply rexp_strictMono.injective
  rw [rexp_rlog (mul_pos hx hy), rexp_add, rexp_rlog hx, rexp_rlog hy]

lemma rlog_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : rlog (x / y) = rlog x - rlog y := by
  apply rexp_strictMono.injective
  rw [rexp_rlog (div_pos hx hy), rexp_sub, rexp_rlog hx, rexp_rlog hy]

lemma rlog_strictMonoOn : StrictMonoOn rlog (Set.Ioi 0) := by
  intro x hx y hy hxy
  by_contra hle
  push Not at hle
  have := rexp_strictMono.monotone hle
  rw [rexp_rlog hx, rexp_rlog hy] at this
  linarith

lemma rlog_le_sub_one {y : ℝ} (hy : 0 < y) : rlog y ≤ y - 1 := by
  have := one_add_le_rexp (rlog y)
  rw [rexp_rlog hy] at this
  linarith

lemma rlog_continuousAt {y : ℝ} (hy : 0 < y) : ContinuousAt rlog y := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  let a := rexp (rlog y - ε)
  let b := rexp (rlog y + ε)
  have ha : a < y := by
    have := rexp_strictMono (by linarith : rlog y - ε < rlog y)
    rwa [rexp_rlog hy] at this
  have hb : y < b := by
    have := rexp_strictMono (by linarith : rlog y < rlog y + ε)
    rwa [rexp_rlog hy] at this
  refine ⟨min (y - a) (b - y), by positivity [sub_pos.mpr ha, sub_pos.mpr hb], fun z hz => ?_⟩
  rw [Real.dist_eq] at hz ⊢
  have hz1 : a < z := by
    have := abs_lt.mp (lt_of_lt_of_le hz (min_le_left _ _))
    linarith
  have hz2 : z < b := by
    have := abs_lt.mp (lt_of_lt_of_le hz (min_le_right _ _))
    linarith
  have hz_pos : 0 < z := lt_trans (rexp_pos _) hz1
  have hlt1 : rlog y - ε < rlog z := by
    rw [← rlog_rexp (rlog y - ε)]
    exact rlog_strictMonoOn (rexp_pos _) hz_pos hz1
  have hlt2 : rlog z < rlog y + ε := by
    rw [← rlog_rexp (rlog y + ε)]
    exact rlog_strictMonoOn hz_pos (rexp_pos _) hz2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

lemma rlog_tendsto_atTop : Tendsto rlog atTop atTop := by
  rw [tendsto_atTop]
  intro M
  filter_upwards [eventually_ge_atTop (rexp M)] with x hx
  have hxpos : 0 < x := lt_of_lt_of_le (rexp_pos M) hx
  rw [← rlog_rexp M]
  exact rlog_strictMonoOn.monotoneOn (rexp_pos M) hxpos hx

lemma rlog_one_sub_bounds {u : ℝ} (hu1 : u < 1) :
    -u / (1 - u) ≤ rlog (1 - u) ∧ rlog (1 - u) ≤ -u := by
  have hpos : 0 < 1 - u := by linarith
  refine ⟨?_, by linarith [rlog_le_sub_one hpos]⟩
  have hinv : rlog ((1 - u)⁻¹) ≤ (1 - u)⁻¹ - 1 := rlog_le_sub_one (inv_pos.mpr hpos)
  have hneg : rlog ((1 - u)⁻¹) = -rlog (1 - u) := by
    have := rlog_div one_pos hpos
    simpa [rlog_one, one_div] using this
  rw [hneg] at hinv
  have heq : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [hpos.ne']; ring
  rw [neg_div]
  linarith

lemma rexp_pow_nat (x : ℝ) (n : ℕ) : (rexp x) ^ n = rexp ((n : ℝ) * x) := by
  induction n with
  | zero => simp [rexp_zero]
  | succ n ih =>
    rw [pow_succ, ih, ← rexp_add]
    congr 1
    push_cast
    ring

/-- Standard EVT limit: if `n * u n → c`, then `(1 - u n)^n → exp(-c)`. -/
lemma tendsto_one_sub_pow {u : ℕ → ℝ} {c : ℝ}
    (hnu : Tendsto (fun n : ℕ => (n : ℝ) * u n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (1 - u n) ^ n) atTop (𝓝 (rexp (-c))) := by
  have hu_zero : Tendsto u atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hmul := hinv.mul hnu
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  have hlog : Tendsto (fun n : ℕ => (n : ℝ) * rlog (1 - u n)) atTop (𝓝 (-c)) := by
    have hlow : Tendsto (fun n : ℕ => -((n : ℝ) * u n) / (1 - u n)) atTop (𝓝 (-c)) := by
      have hnum : Tendsto (fun n : ℕ => -((n : ℝ) * u n)) atTop (𝓝 (-c)) := hnu.neg
      have hden : Tendsto (fun n : ℕ => 1 - u n) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hu_zero
      have hdiv := hnum.div hden one_ne_zero
      rw [div_one] at hdiv
      exact hdiv.congr fun _ => rfl
    have hhigh : Tendsto (fun n : ℕ => -((n : ℝ) * u n)) atTop (𝓝 (-c)) := hnu.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
    · filter_upwards [(tendsto_order.mp hu_zero).2 (1 / 2) (by norm_num)] with n hn
      have h1 := (rlog_one_sub_bounds (by linarith : u n < 1)).1
      have hmul := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
      calc -((n : ℝ) * u n) / (1 - u n)
          = (n : ℝ) * (-u n / (1 - u n)) := by ring
        _ ≤ (n : ℝ) * rlog (1 - u n) := hmul
    · filter_upwards [(tendsto_order.mp hu_zero).2 (1 / 2) (by norm_num)] with n hn
      have h2 := (rlog_one_sub_bounds (by linarith : u n < 1)).2
      have hmul := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)
      linarith
  have hexp := (rexp_continuous.tendsto (-c)).comp hlog
  refine hexp.congr' ?_
  filter_upwards [(tendsto_order.mp hu_zero).2 (1 / 2) (by norm_num)] with n hn
  simp only [Function.comp_apply, ← rexp_pow_nat, rexp_rlog (by linarith : 0 < 1 - u n)]

/-- Subsequence EVT limit: if `m k → ∞` and `m k * u k → c`, then `(1 - u k)^(m k) → exp(-c)`. -/
lemma tendsto_one_sub_pow_subseq {m : ℕ → ℕ} {u : ℕ → ℝ} {c : ℝ}
    (hm : Tendsto m atTop atTop)
    (hnu : Tendsto (fun k : ℕ => (m k : ℝ) * u k) atTop (𝓝 c)) :
    Tendsto (fun k : ℕ => (1 - u k) ^ (m k)) atTop (𝓝 (rexp (-c))) := by
  have hm_real : Tendsto (fun k : ℕ => (m k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have hu_zero : Tendsto u atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ => ((m k : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hm_real
    have hmul := hinv.mul hnu
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [(tendsto_atTop.mp hm) 1] with k hk
    have hm0 : (m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hm0]
  have hlog : Tendsto (fun k : ℕ => (m k : ℝ) * rlog (1 - u k)) atTop (𝓝 (-c)) := by
    have hlow : Tendsto (fun k : ℕ => -((m k : ℝ) * u k) / (1 - u k)) atTop (𝓝 (-c)) := by
      have hnum : Tendsto (fun k : ℕ => -((m k : ℝ) * u k)) atTop (𝓝 (-c)) := hnu.neg
      have hden : Tendsto (fun k : ℕ => 1 - u k) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hu_zero
      have hdiv := hnum.div hden one_ne_zero
      rw [div_one] at hdiv
      exact hdiv.congr fun _ => rfl
    have hhigh : Tendsto (fun k : ℕ => -((m k : ℝ) * u k)) atTop (𝓝 (-c)) := hnu.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
    · filter_upwards [(tendsto_order.mp hu_zero).2 (1 / 2) (by norm_num)] with k hk
      have h1 := (rlog_one_sub_bounds (by linarith : u k < 1)).1
      have hmul := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (m k))
      calc -((m k : ℝ) * u k) / (1 - u k)
          = (m k : ℝ) * (-u k / (1 - u k)) := by ring
        _ ≤ (m k : ℝ) * rlog (1 - u k) := hmul
    · filter_upwards [(tendsto_order.mp hu_zero).2 (1 / 2) (by norm_num)] with k hk
      have h2 := (rlog_one_sub_bounds (by linarith : u k < 1)).2
      have hmul := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (m k))
      linarith
  have hexp := (rexp_continuous.tendsto (-c)).comp hlog
  refine hexp.congr' ?_
  filter_upwards [(tendsto_order.mp hu_zero).2 (1 / 2) (by norm_num)] with k hk
  simp only [Function.comp_apply, ← rexp_pow_nat, rexp_rlog (by linarith : 0 < 1 - u k)]

/-- Converse EVT limit: if `u n ∈ [0, 1]` and `(1 - u n)^n → exp(-c)`, then `n * u n → c`. -/
lemma tendsto_mul_of_one_sub_pow {u : ℕ → ℝ} {c : ℝ}
    (hu : ∀ n, 0 ≤ u n ∧ u n ≤ 1)
    (hpow : Tendsto (fun n : ℕ => (1 - u n) ^ n) atTop (𝓝 (rexp (-c)))) :
    Tendsto (fun n : ℕ => (n : ℝ) * u n) atTop (𝓝 c) := by
  have hev_pos : ∀ᶠ n : ℕ in atTop, 0 < (1 - u n) ^ n :=
    (tendsto_order.mp hpow).1 0 (rexp_pos (-c))
  have hev_lt1 : ∀ᶠ n : ℕ in atTop, u n < 1 := by
    filter_upwards [hev_pos, eventually_ge_atTop 1] with n hpos hn
    by_contra hge
    push Not at hge
    have heq : u n = 1 := le_antisymm (hu n).2 hge
    rw [heq, sub_self, zero_pow (by omega : n ≠ 0)] at hpos
    exact lt_irrefl 0 hpos
  have hlog_tendsto : Tendsto (fun n : ℕ => (n : ℝ) * rlog (1 - u n)) atTop (𝓝 (-c)) := by
    have hcomp := (rlog_continuousAt (rexp_pos (-c))).tendsto.comp hpow
    rw [rlog_rexp] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [hev_lt1] with n hn
    have h1 : (1 - u n) ^ n = rexp ((n : ℝ) * rlog (1 - u n)) := by
      rw [← rexp_pow_nat, rexp_rlog (by linarith)]
    simp only [Function.comp_apply, h1, rlog_rexp]
  have hu_zero : Tendsto u atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹ * ((n : ℝ) * rlog (1 - u n))) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul hlog_tendsto
    have hrlog0 : Tendsto (fun n : ℕ => rlog (1 - u n)) atTop (𝓝 0) := by
      refine hinv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
    have h1u : Tendsto (fun n : ℕ => 1 - u n) atTop (𝓝 1) := by
      have := (rexp_continuous.tendsto 0).comp hrlog0
      rw [rexp_zero] at this
      refine this.congr' ?_
      filter_upwards [hev_lt1] with n hn
      exact rexp_rlog (by linarith)
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub h1u
    simpa using this
  have hlow : Tendsto (fun n : ℕ => -(1 - u n) * ((n : ℝ) * rlog (1 - u n))) atTop (𝓝 c) := by
    have h1 : Tendsto (fun n : ℕ => -(1 - u n)) atTop (𝓝 (-1)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hu_zero).neg
    simpa using h1.mul hlog_tendsto
  have hhigh : Tendsto (fun n : ℕ => -((n : ℝ) * rlog (1 - u n))) atTop (𝓝 c) := by
    simpa using hlog_tendsto.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [hev_lt1] with n hn
    have h1 := (rlog_one_sub_bounds hn).1
    have hpos : 0 < 1 - u n := by linarith
    have hmul : -u n ≤ (1 - u n) * rlog (1 - u n) := by
      have := mul_le_mul_of_nonneg_left h1 hpos.le
      have heq : (1 - u n) * (-u n / (1 - u n)) = -u n := by field_simp [hpos.ne']
      linarith
    have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg n)
    linarith
  · filter_upwards [hev_lt1] with n hn
    have h2 := (rlog_one_sub_bounds hn).2
    have hmul := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)
    linarith

end ExpLog

/-! ### Section 2: Exact 1D Riemann Integral & Standard Normal Distribution CDF -/

section RiemannAndNormal

/-- Uniform left-endpoint Riemann sum of `f` on `[a, b]` with `N` subintervals. -/
noncomputable def unifSum (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) : ℝ :=
  ((b - a) / (N : ℝ)) * ∑ k ∈ Finset.range N, f (a + (k : ℝ) * (b - a) / (N : ℝ))

/-- Exact Riemann integral of `f` on `[a, b]` (for continuous `f` on `[a, b]`, `a ≤ b`). -/
noncomputable def riemannInt (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  limUnder atTop (unifSum f a b)

lemma unifSum_grid_mem {a b : ℝ} (hab : a ≤ b) {N k : ℕ} (hk : k < N) :
    a + (k : ℝ) * (b - a) / (N : ℝ) ∈ Set.Icc a b := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk.le
  constructor
  · have : 0 ≤ (k : ℝ) * (b - a) / (N : ℝ) := by positivity [sub_nonneg.mpr hab]
    linarith
  · have : (k : ℝ) * (b - a) / (N : ℝ) ≤ b - a := by
      rw [div_le_iff₀ hN]
      nlinarith [sub_nonneg.mpr hab]
    linarith

lemma unifSum_refinement_bound {f : ℝ → ℝ} {a b ε δ : ℝ} (hab : a ≤ b)
    (hunif : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |x - y| < δ → |f x - f y| ≤ ε)
    {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hmesh : (b - a) / (N : ℝ) < δ) :
    |unifSum f a b N - unifSum f a b (N * M)| ≤ (b - a) * ε := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hNMr : (0 : ℝ) < ((N * M : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hN hM
  have hsplit : ∑ j ∈ Finset.range (N * M),
      f (a + (j : ℝ) * (b - a) / ((N * M : ℕ) : ℝ)) =
      ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range M,
        f (a + ((k * M + m : ℕ) : ℝ) * (b - a) / ((N * M : ℕ) : ℝ)) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun j hj => (j / M, j % M)) ?_ ?_ ?_ ?_
    · intro j hj
      have hj' : j < N * M := Finset.mem_range.mp hj
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by
        rwa [Nat.mul_comm])),
        Finset.mem_range.mpr (Nat.mod_lt j hM)⟩
    · intro j₁ _ j₂ _ h
      have h1 : j₁ / M = j₂ / M := congrArg Prod.fst h
      have h2 : j₁ % M = j₂ % M := congrArg Prod.snd h
      calc j₁ = M * (j₁ / M) + j₁ % M := (Nat.div_add_mod j₁ M).symm
        _ = M * (j₂ / M) + j₂ % M := by rw [h1, h2]
        _ = j₂ := Nat.div_add_mod j₂ M
    · intro p hp
      obtain ⟨hk, hm⟩ := Finset.mem_product.mp hp
      have hk' := Finset.mem_range.mp hk
      have hm' := Finset.mem_range.mp hm
      refine ⟨p.1 * M + p.2, Finset.mem_range.mpr ?_, ?_⟩
      · calc p.1 * M + p.2 < p.1 * M + M := by omega
          _ = (p.1 + 1) * M := by ring
          _ ≤ N * M := Nat.mul_le_mul_right M hk'
      · ext
        · dsimp only
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hm', zero_add]
        · dsimp only
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm']
    · intro j _
      dsimp only
      have hdiv : j / M * M + j % M = j := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod j M
      rw [hdiv]
  have h1 : unifSum f a b N = ((b - a) / ((N * M : ℕ) : ℝ)) *
      ∑ k ∈ Finset.range N, ∑ _m ∈ Finset.range M, f (a + (k : ℝ) * (b - a) / (N : ℝ)) := by
    unfold unifSum
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_mul]
    field_simp [hNr.ne', hMr.ne']
  have hdiff : unifSum f a b N - unifSum f a b (N * M) =
      ((b - a) / ((N * M : ℕ) : ℝ)) *
        ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range M,
          (f (a + (k : ℝ) * (b - a) / (N : ℝ)) -
            f (a + ((k * M + m : ℕ) : ℝ) * (b - a) / ((N * M : ℕ) : ℝ))) := by
    rw [h1, unifSum, hsplit, ← mul_sub]
    congr 1
    simp_rw [← Finset.sum_sub_distrib]
  rw [hdiff, abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) hNMr.le)]
  have hsum_le : |∑ k ∈ Finset.range N, ∑ m ∈ Finset.range M,
      (f (a + (k : ℝ) * (b - a) / (N : ℝ)) -
        f (a + ((k * M + m : ℕ) : ℝ) * (b - a) / ((N * M : ℕ) : ℝ)))| ≤
      ((N * M : ℕ) : ℝ) * ε := by
    calc |∑ k ∈ Finset.range N, ∑ m ∈ Finset.range M, _|
        ≤ ∑ k ∈ Finset.range N, |∑ m ∈ Finset.range M, _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range M,
            |f (a + (k : ℝ) * (b - a) / (N : ℝ)) -
              f (a + ((k * M + m : ℕ) : ℝ) * (b - a) / ((N * M : ℕ) : ℝ))| := by
            refine Finset.sum_le_sum fun k _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range N, ∑ _m ∈ Finset.range M, ε := by
            refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun m hm => ?_
            have hk' := Finset.mem_range.mp hk
            have hm' := Finset.mem_range.mp hm
            have hkm : k * M + m < N * M := by
              calc k * M + m < k * M + M := by omega
                _ = (k + 1) * M := by ring
                _ ≤ N * M := Nat.mul_le_mul_right M hk'
            refine hunif _ (unifSum_grid_mem hab hk') _ (unifSum_grid_mem hab hkm) ?_
            have hgap : (a + (k : ℝ) * (b - a) / (N : ℝ)) -
                (a + ((k * M + m : ℕ) : ℝ) * (b - a) / ((N * M : ℕ) : ℝ)) =
                -((m : ℝ) / (M : ℝ)) * ((b - a) / (N : ℝ)) := by
              push_cast
              field_simp [hNr.ne', hMr.ne']
              ring
            rw [hgap, neg_mul, abs_neg, abs_mul,
              abs_of_nonneg (div_nonneg (Nat.cast_nonneg m) hMr.le),
              abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) hNr.le)]
            have hm_lt : (m : ℝ) / (M : ℝ) ≤ 1 := by
              rw [div_le_one hMr]; exact_mod_cast hm'.le
            calc (m : ℝ) / (M : ℝ) * ((b - a) / (N : ℝ))
                ≤ 1 * ((b - a) / (N : ℝ)) :=
                  mul_le_mul_of_nonneg_right hm_lt (div_nonneg (sub_nonneg.mpr hab) hNr.le)
              _ = (b - a) / (N : ℝ) := one_mul _
              _ < δ := hmesh
      _ = ((N * M : ℕ) : ℝ) * ε := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]; ring
  calc (b - a) / ((N * M : ℕ) : ℝ) * |∑ k ∈ Finset.range N, ∑ m ∈ Finset.range M, _|
      ≤ (b - a) / ((N * M : ℕ) : ℝ) * (((N * M : ℕ) : ℝ) * ε) :=
        mul_le_mul_of_nonneg_left hsum_le (div_nonneg (sub_nonneg.mpr hab) hNMr.le)
    _ = (b - a) * ε := by field_simp [hNMr.ne']

lemma unifSum_tendsto {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    Tendsto (unifSum f a b) atTop (𝓝 (riemannInt f a b)) := by
  have huc : UniformContinuousOn f (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf
  have hcauchy : CauchySeq (unifSum f a b) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    by_cases hba : b = a
    · refine ⟨1, fun m _ n _ => ?_⟩
      simp [unifSum, hba, hε]
    · have hba_pos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab (Ne.symm hba))
      have hε' : 0 < ε / (4 * (b - a)) := by positivity
      obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (4 * (b - a))) hε'
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / δ)
      refine ⟨max N₀ 1, fun m hm n hn => ?_⟩
      have hm0 : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hm)
      have hn0 : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hn)
      have hm_mesh : (b - a) / (m : ℝ) < δ := by
        rw [div_lt_iff₀ (Nat.cast_pos.mpr hm0)]
        have h1 : (b - a) / δ < (m : ℝ) := lt_of_lt_of_le hN₀ (by
          exact_mod_cast le_trans (le_max_left _ _) hm)
        linarith [(div_lt_iff₀ hδ).mp h1]
      have hn_mesh : (b - a) / (n : ℝ) < δ := by
        rw [div_lt_iff₀ (Nat.cast_pos.mpr hn0)]
        have h1 : (b - a) / δ < (n : ℝ) := lt_of_lt_of_le hN₀ (by
          exact_mod_cast le_trans (le_max_left _ _) hn)
        linarith [(div_lt_iff₀ hδ).mp h1]
      have hunif : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
          |x - y| < δ → |f x - f y| ≤ ε / (4 * (b - a)) := fun x hx y hy hxy =>
        le_of_lt (by simpa [Real.dist_eq] using hδ_uc x hx y hy (by simpa [Real.dist_eq] using hxy))
      have hb1 := unifSum_refinement_bound hab hunif hm0 hn0 hm_mesh
      have hb2 := unifSum_refinement_bound hab hunif hn0 hm0 hn_mesh
      rw [Nat.mul_comm n m] at hb2
      rw [Real.dist_eq]
      calc |unifSum f a b m - unifSum f a b n|
          = |(unifSum f a b m - unifSum f a b (m * n)) -
              (unifSum f a b n - unifSum f a b (m * n))| := by ring_nf
        _ ≤ |unifSum f a b m - unifSum f a b (m * n)| +
              |unifSum f a b n - unifSum f a b (m * n)| := abs_sub _ _
        _ ≤ (b - a) * (ε / (4 * (b - a))) + (b - a) * (ε / (4 * (b - a))) := add_le_add hb1 hb2
        _ = ε / 2 := by field_simp [hba_pos.ne']; ring
        _ < ε := by linarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have heq : riemannInt f a b = L := hL.limUnder_eq
  rwa [heq]

lemma riemannInt_self (f : ℝ → ℝ) (a : ℝ) : riemannInt f a a = 0 := by
  have h : unifSum f a a = fun _ => 0 := by ext N; simp [unifSum]
  unfold riemannInt
  rw [h]
  exact tendsto_const_nhds.limUnder_eq

lemma riemannInt_const (c a b : ℝ) : riemannInt (fun _ => c) a b = c * (b - a) := by
  have ht : Tendsto (unifSum (fun _ => c) a b) atTop (𝓝 (c * (b - a))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [unifSum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hN0]
  exact ht.limUnder_eq

lemma riemannInt_congr {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfg : ∀ x ∈ Set.Icc a b, f x = g x) :
    riemannInt f a b = riemannInt g a b := by
  unfold riemannInt
  congr 1
  ext N
  unfold unifSum
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  exact hfg _ (unifSum_grid_mem hab (Finset.mem_range.mp hk))

lemma riemannInt_mono {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hle : ∀ x ∈ Set.Icc a b, f x ≤ g x) :
    riemannInt f a b ≤ riemannInt g a b := by
  refine le_of_tendsto_of_tendsto (unifSum_tendsto hab hf) (unifSum_tendsto hab hg) ?_
  refine Eventually.of_forall fun N => ?_
  unfold unifSum
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N))
  refine Finset.sum_le_sum fun k hk => ?_
  exact hle _ (unifSum_grid_mem hab (Finset.mem_range.mp hk))

lemma riemannInt_nonneg {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (h0 : ∀ x ∈ Set.Icc a b, 0 ≤ f x) :
    0 ≤ riemannInt f a b := by
  have := riemannInt_mono hab continuousOn_const hf h0
  simpa [riemannInt_const] using this

lemma riemannInt_add {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    riemannInt (fun x => f x + g x) a b = riemannInt f a b + riemannInt g a b := by
  have ht : Tendsto (unifSum (fun x => f x + g x) a b) atTop
      (𝓝 (riemannInt f a b + riemannInt g a b)) := by
    have hsum := (unifSum_tendsto hab hf).add (unifSum_tendsto hab hg)
    refine hsum.congr fun N => ?_
    simp [unifSum, Finset.sum_add_distrib, mul_add]
  exact ht.limUnder_eq

lemma riemannInt_const_mul {f : ℝ → ℝ} (c : ℝ) {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    riemannInt (fun x => c * f x) a b = c * riemannInt f a b := by
  have ht : Tendsto (unifSum (fun x => c * f x) a b) atTop (𝓝 (c * riemannInt f a b)) := by
    have hmul := (unifSum_tendsto hab hf).const_mul c
    refine hmul.congr fun N => ?_
    simp [unifSum, Finset.mul_sum]; ring
  exact ht.limUnder_eq

lemma riemannInt_sub {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    riemannInt (fun x => f x - g x) a b = riemannInt f a b - riemannInt g a b := by
  have h1 : (fun x => f x - g x) = (fun x => f x + (-1) * g x) := by ext x; ring
  rw [h1, riemannInt_add (g := fun x => (-1 : ℝ) * g x) hab hf (continuousOn_const.mul hg),
    riemannInt_const_mul (-1) hab hg]
  ring

lemma riemannInt_abs_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    |riemannInt f a b| ≤ riemannInt (fun x => |f x|) a b := by
  have habs : ContinuousOn (fun x => |f x|) (Set.Icc a b) := continuous_abs.comp_continuousOn hf
  rw [abs_le]
  constructor
  · have := riemannInt_mono (f := fun x => (-1 : ℝ) * |f x|) hab (continuousOn_const.mul habs) hf
      (fun x _ => by have := neg_abs_le (f x); linarith)
    rw [riemannInt_const_mul (-1) hab habs] at this
    linarith
  · exact riemannInt_mono hab hf habs (fun x _ => le_abs_self (f x))

lemma riemannInt_translate (f : ℝ → ℝ) (a b t : ℝ) :
    riemannInt (fun x => f (x - t)) (a + t) (b + t) = riemannInt f a b := by
  unfold riemannInt
  congr 1
  ext N
  unfold unifSum
  have hba : (b + t) - (a + t) = b - a := by ring
  rw [hba]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring_nf

lemma riemannInt_scale (f : ℝ → ℝ) {c : ℝ} (hc : 0 < c) {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    riemannInt (fun x => f (x / c)) (c * a) (c * b) = c * riemannInt f a b := by
  have ht : Tendsto (unifSum (fun x => f (x / c)) (c * a) (c * b)) atTop
      (𝓝 (c * riemannInt f a b)) := by
    have hmul := (unifSum_tendsto hab hf).const_mul c
    refine hmul.congr fun N => ?_
    unfold unifSum
    have h1 : (c * b - c * a) / (N : ℝ) = c * ((b - a) / (N : ℝ)) := by ring
    rw [h1, mul_assoc]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    field_simp [hc.ne']
  exact ht.limUnder_eq

lemma riemannInt_neg {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    riemannInt (fun x => f (-x)) (-b) (-a) = riemannInt f a b := by
  have ht : Tendsto (unifSum (fun x => f (-x)) (-b) (-a)) atTop (𝓝 (riemannInt f a b)) := by
    have hba : -a - -b = b - a := by ring
    -- Compare unifSum of f(-·) on [-b,-a] with unifSum of f on [a,b] via index reversal.
    have hdiff_tendsto : Tendsto (fun N : ℕ =>
        unifSum (fun x => f (-x)) (-b) (-a) N - unifSum f a b N) atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ => ((b - a) / (N : ℝ)) * (f b - f a)) atTop (𝓝 0) := by
        have hinv : Tendsto (fun N : ℕ => ((N : ℝ))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        simpa [div_eq_mul_inv] using (hinv.const_mul (b - a)).mul_const (f b - f a)
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      unfold unifSum
      rw [hba, ← mul_sub]
      congr 1
      -- Reindex left sum by j = N - 1 - k: points are b - k*(b-a)/N = a + (N-k)*(b-a)/N
      have hrev : ∑ k ∈ Finset.range N, f (-(-b + (k : ℝ) * (b - a) / (N : ℝ))) =
          ∑ k ∈ Finset.range N, f (a + ((k + 1 : ℕ) : ℝ) * (b - a) / (N : ℝ)) := by
        refine Finset.sum_bij (fun k _ => N - 1 - k) ?_ ?_ ?_ ?_
        · intro k hk
          have := Finset.mem_range.mp hk
          exact Finset.mem_range.mpr (by omega)
        · intro k₁ hk₁ k₂ hk₂ h
          have := Finset.mem_range.mp hk₁
          have := Finset.mem_range.mp hk₂
          omega
        · intro j hj
          have hj' := Finset.mem_range.mp hj
          refine ⟨N - 1 - j, Finset.mem_range.mpr (by omega), ?_⟩
          omega
        · intro k hk
          have hk' := Finset.mem_range.mp hk
          have hcast : ((N - 1 - k + 1 : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := by
            have : N - 1 - k + 1 = N - k := by omega
            rw [this, Nat.cast_sub hk'.le]
          congr 1
          rw [hcast]
          field_simp [hNr.ne']
          ring
      rw [hrev]
      -- Telescope ∑_{k=0}^{N-1} (g(k+1) - g(k)) = g(N) - g(0)
      rw [← Finset.sum_sub_distrib,
        Finset.sum_range_sub (fun k => f (a + (k : ℝ) * (b - a) / (N : ℝ)))]
      have htop : a + (N : ℝ) * (b - a) / (N : ℝ) = b := by field_simp [hNr.ne']; ring
      have hbot : a + ((0 : ℕ) : ℝ) * (b - a) / (N : ℝ) = a := by simp
      rw [htop, hbot]
    have := (unifSum_tendsto hab hf).add hdiff_tendsto
    simpa using this
  exact ht.limUnder_eq

lemma riemannInt_split {f : ℝ → ℝ} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    riemannInt f a c + riemannInt f c b = riemannInt f a b := by
  by_cases h1 : a = c
  · subst h1; simp [riemannInt_self]
  by_cases h2 : c = b
  · subst h2; simp [riemannInt_self]
  have hac_lt : a < c := lt_of_le_of_ne hac h1
  have hcb_lt : c < b := lt_of_le_of_ne hcb h2
  have hab : a ≤ b := le_trans hac hcb
  have hba_pos : 0 < b - a := by linarith
  have hca_pos : 0 < c - a := by linarith
  have hbc_pos : 0 < b - c := by linarith
  have hf1 : ContinuousOn f (Set.Icc a c) := hf.mono (Set.Icc_subset_Icc_right hcb)
  have hf2 : ContinuousOn f (Set.Icc c b) := hf.mono (Set.Icc_subset_Icc_left hac)
  have huc : UniformContinuousOn f (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf
  obtain ⟨M, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Icc a b, |f x| ≤ M := by
    have hcomp : IsCompact ((fun x => |f x|) '' Set.Icc a b) :=
      isCompact_Icc.image_of_continuousOn (continuous_abs.comp_continuousOn hf)
    obtain ⟨y, hy⟩ := hcomp.bddAbove
    refine ⟨max y 0, le_max_right _ _, fun x hx => le_trans (hy ⟨x, hx, rfl⟩) (le_max_left _ _)⟩
  -- For each N ≥ 1, let K(N) = ⌊N * (c - a) / (b - a)⌋.
  let K : ℕ → ℕ := fun N => Nat.floor ((N : ℝ) * (c - a) / (b - a))
  have hK_tendsto : Tendsto K atTop atTop := by
    rw [tendsto_atTop]
    intro m
    rw [eventually_atTop]
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((m : ℝ) * (b - a) / (c - a))
    refine ⟨N₀, fun N hN => ?_⟩
    apply Nat.le_floor
    have hN' : (m : ℝ) * (b - a) / (c - a) < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hN)
    rw [le_div_iff₀ hba_pos]
    have := (div_lt_iff₀ hca_pos).mp hN'
    linarith
  have hNK_tendsto : Tendsto (fun N => N - K N) atTop atTop := by
    rw [tendsto_atTop]
    intro m
    rw [eventually_atTop]
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (((m : ℝ) + 1) * (b - a) / (b - c))
    refine ⟨N₀, fun N hN => ?_⟩
    have hK_le : (K N : ℝ) ≤ (N : ℝ) * (c - a) / (b - a) :=
      Nat.floor_le (by positivity)
    have hN' : ((m : ℝ) + 1) * (b - a) / (b - c) < (N : ℝ) :=
      lt_of_lt_of_le hN₀ (by exact_mod_cast hN)
    have h1 : ((m : ℝ) + 1) * (b - a) < (N : ℝ) * (b - c) := (div_lt_iff₀ hbc_pos).mp hN'
    have h2 : (m : ℝ) < (N : ℝ) - (K N : ℝ) := by
      have : (N : ℝ) * (b - c) / (b - a) = (N : ℝ) - (N : ℝ) * (c - a) / (b - a) := by
        field_simp [hba_pos.ne']; ring
      have h3 : (m : ℝ) + 1 < (N : ℝ) * (b - c) / (b - a) := (lt_div_iff₀ hba_pos).mpr h1
      linarith
    have hKN_le : K N ≤ N := by
      have : (K N : ℝ) ≤ (N : ℝ) := by
        calc (K N : ℝ) ≤ (N : ℝ) * (c - a) / (b - a) := hK_le
          _ ≤ (N : ℝ) * (b - a) / (b - a) := by gcongr
          _ = (N : ℝ) := by field_simp [hba_pos.ne']
      exact_mod_cast this
    have hcast : ((N - K N : ℕ) : ℝ) = (N : ℝ) - (K N : ℝ) := Nat.cast_sub hKN_le
    exact_mod_cast (show (m : ℝ) ≤ ((N - K N : ℕ) : ℝ) by linarith)
  -- Show unifSum f a b N - (unifSum f a c (K N) + unifSum f c b (N - K N)) → 0.
  have hdiff_zero : Tendsto (fun N : ℕ =>
      unifSum f a b N - (unifSum f a c (K N) + unifSum f c b (N - K N))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let ε' : ℝ := ε / (4 * (b - a) + 4 * M + 4)
    have hε' : 0 < ε' := by positivity [hM.1]
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc ε' hε'
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_atTop.mp hK_tendsto) 1)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((tendsto_atTop.mp hNK_tendsto) 1)
    obtain ⟨N₃, hN₃⟩ := exists_nat_gt ((b - a) / min δ ε')
    refine ⟨max (max N₁ N₂) (max N₃ 1), fun N hN => ?_⟩
    have hKpos : 1 ≤ K N := hN₁ N (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN)
    have hNKpos : 1 ≤ N - K N := hN₂ N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
    have hN_gt : (b - a) / min δ ε' < (N : ℝ) :=
      lt_of_lt_of_le hN₃ (by
        exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hK_lt_N : K N < N := by omega
    have hmesh_min : (b - a) / (N : ℝ) < min δ ε' := by
      rw [div_lt_iff₀ hNpos]
      linarith [(div_lt_iff₀ (lt_min hδ hε')).mp hN_gt]
    have hmesh_δ : (b - a) / (N : ℝ) < δ := lt_of_lt_of_le hmesh_min (min_le_left _ _)
    have hmesh_ε : (b - a) / (N : ℝ) < ε' := lt_of_lt_of_le hmesh_min (min_le_right _ _)
    let cN : ℝ := a + (K N : ℝ) * (b - a) / (N : ℝ)
    have hcN_le : cN ≤ c := by
      have hfl : (K N : ℝ) ≤ (N : ℝ) * (c - a) / (b - a) := Nat.floor_le (by positivity)
      have : (K N : ℝ) * (b - a) / (N : ℝ) ≤ c - a := by
        rw [div_le_iff₀ hNpos]
        have := (le_div_iff₀ hba_pos).mp hfl
        linarith
      linarith
    have hc_sub_cN : c - cN ≤ (b - a) / (N : ℝ) := by
      have hfl : (N : ℝ) * (c - a) / (b - a) < (K N : ℝ) + 1 := Nat.lt_floor_add_one _
      have : (N : ℝ) * (c - a) < ((K N : ℝ) + 1) * (b - a) := (div_lt_iff₀ hba_pos).mp hfl
      have : c - a - (K N : ℝ) * (b - a) / (N : ℝ) < (b - a) / (N : ℝ) := by
        have hmul : (N : ℝ) * (c - a - (K N : ℝ) * (b - a) / (N : ℝ)) < b - a := by
          have heq : (N : ℝ) * ((K N : ℝ) * (b - a) / (N : ℝ)) = (K N : ℝ) * (b - a) := by
            field_simp [hNpos.ne']
          linarith
        exact (lt_div_iff₀ hNpos).mpr (by linarith)
      linarith
    have hcN_gap : |cN - c| < δ := by
      rw [abs_of_nonpos (by linarith : cN - c ≤ 0)]
      linarith
    have hcN_gap_ε : |cN - c| < ε / (4 * (b - a) + 4 * M + 4) := by
      rw [abs_of_nonpos (by linarith : cN - c ≤ 0)]
      linarith
    -- Split unifSum f a b N into first K N terms (= unifSum f a cN (K N)) and remaining N - K N
    -- terms (= unifSum f cN b (N - K N)).
    have hsplit_N : unifSum f a b N =
        unifSum f a cN (K N) + unifSum f cN b (N - K N) := by
      have hKr : (0 : ℝ) < (K N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hNKr : (0 : ℝ) < ((N - K N : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcast : ((N - K N : ℕ) : ℝ) = (N : ℝ) - (K N : ℝ) := Nat.cast_sub hK_lt_N.le
      have hsub_ne : (N : ℝ) - (K N : ℝ) ≠ 0 := by linarith [hNKr, hcast]
      have hcN_a : (cN - a) / (K N : ℝ) = (b - a) / (N : ℝ) := by
        simp only [cN]; field_simp [hKr.ne', hNpos.ne']; ring
      have hb_cN : (b - cN) / ((N - K N : ℕ) : ℝ) = (b - a) / (N : ℝ) := by
        simp only [cN, hcast]; field_simp [hsub_ne, hNpos.ne']; ring
      unfold unifSum
      rw [hcN_a, hb_cN, ← mul_add]
      congr 1
      have hrange : Finset.range N = Finset.range (K N + (N - K N)) := by
        congr 1; omega
      rw [hrange, Finset.sum_range_add]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        congr 1; simp only [cN]; field_simp [hKr.ne', hNpos.ne']; ring
      · refine Finset.sum_congr rfl fun j _ => ?_
        congr 1; push_cast; simp only [cN, hcast]; field_simp [hsub_ne, hNpos.ne']; ring
    -- Bound |unifSum f a cN (K N) - unifSum f a c (K N)|
    have hpart1 : |unifSum f a cN (K N) - unifSum f a c (K N)| ≤
        M * |cN - c| + (c - a) * (ε / (4 * (b - a) + 4 * M + 4)) := by
      have hKr : (0 : ℝ) < (K N : ℝ) := Nat.cast_pos.mpr (by omega)
      have ha_cN : a ≤ cN := by
        simp only [cN];
        linarith [div_nonneg (mul_nonneg (Nat.cast_nonneg (K N)) hba_pos.le) hNpos.le]
      have hdecomp : unifSum f a cN (K N) - unifSum f a c (K N) =
          ((cN - c) / (K N : ℝ)) * ∑ k ∈ Finset.range (K N),
            f (a + (k : ℝ) * (cN - a) / (K N : ℝ)) +
          ((c - a) / (K N : ℝ)) * ∑ k ∈ Finset.range (K N),
            (f (a + (k : ℝ) * (cN - a) / (K N : ℝ)) - f (a + (k : ℝ) * (c - a) / (K N : ℝ))) := by
        unfold unifSum
        rw [Finset.sum_sub_distrib]
        ring
      rw [hdecomp]
      refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
      · rw [abs_mul, abs_div, abs_of_pos hKr]
        have hs : |∑ k ∈ Finset.range (K N),
          f (a + (k : ℝ) * (cN - a) / (K N : ℝ))| ≤ (K N : ℝ) * M := by
          calc |∑ k ∈ Finset.range (K N), _|
              ≤ ∑ k ∈ Finset.range (K N), |f (a + (k : ℝ) * (cN - a) / (K N : ℝ))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k ∈ Finset.range (K N), M := by
                refine Finset.sum_le_sum fun k hk => hM.2 _ ?_
                exact Set.Icc_subset_Icc_right (le_trans hcN_le hcb)
                  (unifSum_grid_mem ha_cN (Finset.mem_range.mp hk))
            _ = (K N : ℝ) * M := by simp
        calc |cN - c| / (K N : ℝ) * |∑ k ∈ Finset.range (K N), _|
            ≤ |cN - c| / (K N : ℝ) * ((K N : ℝ) * M) :=
              mul_le_mul_of_nonneg_left hs (div_nonneg (abs_nonneg _) hKr.le)
          _ = M * |cN - c| := by field_simp [hKr.ne']
      · rw [abs_mul, abs_of_pos (div_pos hca_pos hKr)]
        have hs : |∑ k ∈ Finset.range (K N),
            (f (a + (k : ℝ) * (cN - a) / (K N : ℝ)) - f (a + (k : ℝ) * (c - a) / (K N : ℝ)))| ≤
            (K N : ℝ) * (ε / (4 * (b - a) + 4 * M + 4)) := by
          calc |∑ k ∈ Finset.range (K N), _|
              ≤ ∑ k ∈ Finset.range (K N), |f (a + (k : ℝ) * (cN - a) / (K N : ℝ)) -
                  f (a + (k : ℝ) * (c - a) / (K N : ℝ))| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k ∈ Finset.range (K N), (ε / (4 * (b - a) + 4 * M + 4)) := by
                refine Finset.sum_le_sum fun k hk => le_of_lt ?_
                have hk' := Finset.mem_range.mp hk
                have hm1 :=
                  Set.Icc_subset_Icc_right (le_trans hcN_le hcb) (unifSum_grid_mem ha_cN hk')
                have hm2 := Set.Icc_subset_Icc_right hcb (unifSum_grid_mem hac hk')
                have hd : |(a + (k : ℝ) * (cN - a) / (K N : ℝ)) -
                  (a + (k : ℝ) * (c - a) / (K N : ℝ))| < δ := by
                  have hsub : (a + (k : ℝ) * (cN - a) / (K N : ℝ)) -
                    (a + (k : ℝ) * (c - a) / (K N : ℝ)) =
                      ((k : ℝ) / (K N : ℝ)) * (cN - c) := by ring
                  rw [hsub, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg k) hKr.le)]
                  have hk_le : (k : ℝ) / (K N : ℝ) ≤ 1 := by
                    rw [div_le_one hKr]; exact_mod_cast hk'.le
                  calc (k : ℝ) / (K N : ℝ) * |cN - c| ≤ 1 * |cN - c| :=
                    mul_le_mul_of_nonneg_right hk_le (abs_nonneg _)
                    _ = |cN - c| := one_mul _
                    _ < δ := hcN_gap
                simpa [Real.dist_eq] using hδ_uc _ hm1 _ hm2 (by simpa [Real.dist_eq] using hd)
            _ = (K N : ℝ) * (ε / (4 * (b - a) + 4 * M + 4)) := by simp
        calc (c - a) / (K N : ℝ) * |∑ k ∈ Finset.range (K N), _|
            ≤ (c - a) / (K N : ℝ) * ((K N : ℝ) * (ε / (4 * (b - a) + 4 * M + 4))) :=
              mul_le_mul_of_nonneg_left hs (div_nonneg hca_pos.le hKr.le)
          _ = (c - a) * (ε / (4 * (b - a) + 4 * M + 4)) := by field_simp [hKr.ne']
    -- Bound |unifSum f cN b (N - K N) - unifSum f c b (N - K N)|
    have hpart2 : |unifSum f cN b (N - K N) - unifSum f c b (N - K N)| ≤
        M * |cN - c| + (b - c) * (ε / (4 * (b - a) + 4 * M + 4)) := by
      have hNKr : (0 : ℝ) < ((N - K N : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcN_b : cN ≤ b := le_trans hcN_le hcb
      have ha_cN : a ≤ cN := by
        simp only [cN];
        linarith [div_nonneg (mul_nonneg (Nat.cast_nonneg (K N)) hba_pos.le) hNpos.le]
      have hdecomp : unifSum f cN b (N - K N) - unifSum f c b (N - K N) =
          ((c - cN) / ((N - K N : ℕ) : ℝ)) * ∑ k ∈ Finset.range (N - K N),
            f (cN + (k : ℝ) * (b - cN) / ((N - K N : ℕ) : ℝ)) +
          ((b - c) / ((N - K N : ℕ) : ℝ)) * ∑ k ∈ Finset.range (N - K N),
            (f (cN + (k : ℝ) * (b - cN) / ((N - K N : ℕ) : ℝ)) -
              f (c + (k : ℝ) * (b - c) / ((N - K N : ℕ) : ℝ))) := by
        unfold unifSum
        rw [Finset.sum_sub_distrib]
        ring
      rw [hdecomp]
      refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
      · rw [abs_mul, abs_div, abs_of_pos hNKr, abs_sub_comm]
        have hs : |∑ k ∈ Finset.range (N - K N),
          f (cN + (k : ℝ) * (b - cN) / ((N - K N : ℕ) : ℝ))| ≤
            ((N - K N : ℕ) : ℝ) * M := by
          calc |∑ k ∈ Finset.range (N - K N), _|
              ≤ ∑ k ∈ Finset.range (N - K N), |f (cN + (k : ℝ) * (b - cN) / ((N - K N : ℕ) : ℝ))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k ∈ Finset.range (N - K N), M := by
                refine Finset.sum_le_sum fun k hk => hM.2 _ ?_
                exact Set.Icc_subset_Icc_left ha_cN
                  (unifSum_grid_mem hcN_b (Finset.mem_range.mp hk))
            _ = ((N - K N : ℕ) : ℝ) * M := by simp
        calc |cN - c| / ((N - K N : ℕ) : ℝ) * |∑ k ∈ Finset.range (N - K N), _|
            ≤ |cN - c| / ((N - K N : ℕ) : ℝ) * (((N - K N : ℕ) : ℝ) * M) :=
              mul_le_mul_of_nonneg_left hs (div_nonneg (abs_nonneg _) hNKr.le)
          _ = M * |cN - c| := by field_simp [hNKr.ne']
      · rw [abs_mul, abs_of_pos (div_pos hbc_pos hNKr)]
        have hs : |∑ k ∈ Finset.range (N - K N),
            (f (cN + (k : ℝ) * (b - cN) / ((N - K N : ℕ) : ℝ)) -
              f (c + (k : ℝ) * (b - c) / ((N - K N : ℕ) : ℝ)))| ≤
            ((N - K N : ℕ) : ℝ) * (ε / (4 * (b - a) + 4 * M + 4)) := by
          calc |∑ k ∈ Finset.range (N - K N), _|
              ≤ ∑ k ∈ Finset.range (N - K N), |f (cN + (k : ℝ) * (b - cN) / ((N - K N : ℕ) : ℝ)) -
                  f (c + (k : ℝ) * (b - c) / ((N - K N : ℕ) : ℝ))| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k ∈ Finset.range (N - K N), (ε / (4 * (b - a) + 4 * M + 4)) := by
                refine Finset.sum_le_sum fun k hk => le_of_lt ?_
                have hk' := Finset.mem_range.mp hk
                have hm1 := Set.Icc_subset_Icc_left ha_cN (unifSum_grid_mem hcN_b hk')
                have hm2 := Set.Icc_subset_Icc_left hac (unifSum_grid_mem hcb hk')
                have hd : |(cN + (k : ℝ) * (b - cN) / ((N - K N : ℕ) : ℝ)) -
                    (c + (k : ℝ) * (b - c) / ((N - K N : ℕ) : ℝ))| < δ := by
                  have hsub : (cN + (k : ℝ) * (b - cN) / ((N - K N : ℕ) : ℝ)) -
                      (c + (k : ℝ) * (b - c) / ((N - K N : ℕ) : ℝ)) =
                      (1 - (k : ℝ) / ((N - K N : ℕ) : ℝ)) * (cN - c) := by ring
                  have hnonneg : 0 ≤ 1 - (k : ℝ) / ((N - K N : ℕ) : ℝ) := by
                    have : (k : ℝ) / ((N - K N : ℕ) : ℝ) ≤ 1 := by
                      rw [div_le_one hNKr]; exact_mod_cast hk'.le
                    linarith
                  have hle1 : 1 - (k : ℝ) / ((N - K N : ℕ) : ℝ) ≤ 1 := by
                    have : 0 ≤ (k : ℝ) / ((N - K N : ℕ) : ℝ) := by positivity
                    linarith
                  rw [hsub, abs_mul, abs_of_nonneg hnonneg]
                  calc (1 - (k : ℝ) / ((N - K N : ℕ) : ℝ)) * |cN - c|
                      ≤ 1 * |cN - c| := mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)
                    _ = |cN - c| := one_mul _
                    _ < δ := hcN_gap
                simpa [Real.dist_eq] using hδ_uc _ hm1 _ hm2 (by simpa [Real.dist_eq] using hd)
            _ = ((N - K N : ℕ) : ℝ) * (ε / (4 * (b - a) + 4 * M + 4)) := by simp
        calc (b - c) / ((N - K N : ℕ) : ℝ) * |∑ k ∈ Finset.range (N - K N), _|
            ≤ (b - c) / ((N - K N : ℕ) : ℝ) *
              (((N - K N : ℕ) : ℝ) * (ε / (4 * (b - a) + 4 * M + 4))) :=
              mul_le_mul_of_nonneg_left hs (div_nonneg hbc_pos.le hNKr.le)
          _ = (b - c) * (ε / (4 * (b - a) + 4 * M + 4)) := by field_simp [hNKr.ne']
    rw [Real.dist_eq, sub_zero, hsplit_N]
    have htri : |(unifSum f a cN (K N) + unifSum f cN b (N - K N)) -
        (unifSum f a c (K N) + unifSum f c b (N - K N))| ≤
        |unifSum f a cN (K N) - unifSum f a c (K N)| +
        |unifSum f cN b (N - K N) - unifSum f c b (N - K N)| := by
      have : (unifSum f a cN (K N) + unifSum f cN b (N - K N)) -
          (unifSum f a c (K N) + unifSum f c b (N - K N)) =
          (unifSum f a cN (K N) - unifSum f a c (K N)) +
          (unifSum f cN b (N - K N) - unifSum f c b (N - K N)) := by ring
      rw [this]; exact abs_add_le _ _
    have hdenom : 0 < 4 * (b - a) + 4 * M + 4 := by linarith [hM.1]
    calc |(unifSum f a cN (K N) + unifSum f cN b (N - K N)) -
          (unifSum f a c (K N) + unifSum f c b (N - K N))|
        ≤ (M * |cN - c| + (c - a) * (ε / (4 * (b - a) + 4 * M + 4))) +
          (M * |cN - c| + (b - c) * (ε / (4 * (b - a) + 4 * M + 4))) :=
          le_trans htri (add_le_add hpart1 hpart2)
      _ = 2 * M * |cN - c| + (b - a) * (ε / (4 * (b - a) + 4 * M + 4)) := by ring
      _ ≤ 2 * M * (ε / (4 * (b - a) + 4 * M + 4)) + (b - a) * (ε / (4 * (b - a) + 4 * M + 4)) := by
          have h2M : 0 ≤ 2 * M := by linarith [hM.1]
          gcongr
      _ = (2 * M + (b - a)) * (ε / (4 * (b - a) + 4 * M + 4)) := by ring
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ hdenom]
          nlinarith [hM.1]
  have ht1 : Tendsto (fun N => unifSum f a c (K N)) atTop (𝓝 (riemannInt f a c)) :=
    (unifSum_tendsto hac hf1).comp hK_tendsto
  have ht2 : Tendsto (fun N => unifSum f c b (N - K N)) atTop (𝓝 (riemannInt f c b)) :=
    (unifSum_tendsto hcb hf2).comp hNK_tendsto
  have ht_all := unifSum_tendsto hab hf
  have hsub := ht_all.sub (ht1.add ht2)
  have heq0 : riemannInt f a b - (riemannInt f a c + riemannInt f c b) = 0 :=
    tendsto_nhds_unique hsub hdiff_zero
  linarith


end RiemannAndNormal
end SolveAll.HuslerReissDomainGoodnessOfFit

end

end Papers.hr_gof
