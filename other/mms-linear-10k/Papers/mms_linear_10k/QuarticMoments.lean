module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "The Manickam-Miklos-Singhi Conjecture for All n >= 10k via Quartic SOS Moments, Johnson Down-Up Contraction, and Three-Layer Abel Double-Counting",
Hexagon 2612.01626v1 (2026), https://hexagonmath.org/2612.01626v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/mms-linear-10k-lean/tree/b7d408f300801f907cf73f121be5cdf0a8010497
-/

public import Papers.mms_linear_10k.PeriodicityAndSetup
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination

/-!
# Quartic SOS Moment Bounds and Sampling-Without-Replacement Moments

Sections 1-3 of Module 2: finite-sum Cantelli inequalities, quartic indicator bounds,
and exact moments of sampling without replacement.
-/

namespace Papers.mms_linear_10k

@[expose] public section

open scoped BigOperators

namespace MMS10k

/-! ## Section 1: Finite-Sum Cantelli Inequalities -/

/-- One-sided Cantelli upper bound on `{ω ∈ Ω | f ω < 0}` when the mean `μ > 0`.
Valid for all variances `v ≥ 0`, including `v = 0`. -/
theorem cantelli_neg_bound {β : Type*} [DecidableEq β]
    {Ω : Finset β} (hΩ : Ω.Nonempty) (f : β → ℝ)
    (hμ : 0 < (∑ ω ∈ Ω, f ω) / (Ω.card : ℝ)) :
    let N : ℝ := (Ω.card : ℝ)
    let μ : ℝ := (∑ ω ∈ Ω, f ω) / N
    let v : ℝ := (∑ ω ∈ Ω, (f ω - μ) ^ 2) / N
    ((Ω.filter (fun ω => f ω < 0)).card : ℝ) / N ≤ v / (v + μ ^ 2) := by
  intro N μ v
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr hΩ.card_pos
  have hNne : N ≠ 0 := ne_of_gt hN
  have hv : 0 ≤ v := div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (le_of_lt hN)
  have hμ_pos : 0 < μ := hμ
  have hμ_ne : μ ≠ 0 := ne_of_gt hμ_pos
  have hden_pos : 0 < v + μ ^ 2 := by positivity
  let a : ℝ := v / μ
  have ha : 0 ≤ a := div_nonneg hv (le_of_lt hμ_pos)
  let g : β → ℝ := fun ω => f ω - μ
  have hg_sum : ∑ ω ∈ Ω, g ω = 0 := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, μ]
    change ∑ ω ∈ Ω, f ω - N * ((∑ ω ∈ Ω, f ω) / N) = 0
    field_simp [hNne]
    ring
  have hg_sq : ∑ ω ∈ Ω, (g ω) ^ 2 = N * v := by
    simp only [g, v]
    field_simp [hNne]
  let Ω_neg := Ω.filter (fun ω => f ω < 0)
  have hle1 : (Ω_neg.card : ℝ) * (a + μ) ^ 2 ≤ ∑ ω ∈ Ω_neg, (a - g ω) ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro ω hω
    have hf : f ω < 0 := (Finset.mem_filter.mp hω).2
    have h1 : 0 < a + μ := by linarith
    have h2 : a + μ < a - g ω := by simp only [g]; linarith
    nlinarith
  have hle2 : ∑ ω ∈ Ω_neg, (a - g ω) ^ 2 ≤ ∑ ω ∈ Ω, (a - g ω) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hexp : ∑ ω ∈ Ω, (a - g ω) ^ 2 = N * (a ^ 2 + v) := by
    have hpt : ∀ ω ∈ Ω, (a - g ω) ^ 2 = a ^ 2 - 2 * a * g ω + (g ω) ^ 2 := fun _ _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hg_sum, hg_sq]
    change N * a ^ 2 - 2 * a * 0 + N * v = N * (a ^ 2 + v)
    ring
  have hmain : (Ω_neg.card : ℝ) * (a + μ) ^ 2 ≤ N * (a ^ 2 + v) :=
    le_trans hle1 (le_trans hle2 (le_of_eq hexp))
  have ha1 : a + μ = (v + μ ^ 2) / μ := by
    simp only [a]; field_simp [hμ_ne]
  have ha2 : a ^ 2 + v = v * (v + μ ^ 2) / μ ^ 2 := by
    simp only [a]; field_simp [hμ_ne]
  rw [ha1, ha2] at hmain
  have hmul : (Ω_neg.card : ℝ) * (v + μ ^ 2) ≤ N * v := by
    have hfac : 0 < (v + μ ^ 2) / μ ^ 2 := div_pos hden_pos (sq_pos_of_pos hμ_pos)
    have hrew : (Ω_neg.card : ℝ) * ((v + μ ^ 2) / μ) ^ 2 =
        ((Ω_neg.card : ℝ) * (v + μ ^ 2)) * ((v + μ ^ 2) / μ ^ 2) := by ring
    have hrew2 : N * (v * (v + μ ^ 2) / μ ^ 2) = (N * v) * ((v + μ ^ 2) / μ ^ 2) := by ring
    rw [hrew, hrew2] at hmain
    exact le_of_mul_le_mul_right hmain hfac
  rw [div_le_div_iff₀ hN hden_pos]
  linarith

/-- One-sided Cantelli lower bound on `{ω ∈ Ω | 0 ≤ f ω}` when the mean `μ > 0`. -/
theorem cantelli_nonneg {β : Type*} [DecidableEq β]
    {Ω : Finset β} (hΩ : Ω.Nonempty) (f : β → ℝ)
    (hμ : 0 < (∑ ω ∈ Ω, f ω) / (Ω.card : ℝ)) :
    let N : ℝ := (Ω.card : ℝ)
    let μ : ℝ := (∑ ω ∈ Ω, f ω) / N
    let v : ℝ := (∑ ω ∈ Ω, (f ω - μ) ^ 2) / N
    μ ^ 2 / (μ ^ 2 + v) ≤ ((Ω.filter (fun ω => 0 ≤ f ω)).card : ℝ) / N := by
  intro N μ v
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr hΩ.card_pos
  have hv : 0 ≤ v := div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (le_of_lt hN)
  have hden : 0 < v + μ ^ 2 := by positivity
  have hneg := cantelli_neg_bound hΩ f hμ
  dsimp only at hneg
  have hpart := Finset.card_filter_add_card_filter_not (s := Ω) (p := fun ω => 0 ≤ f ω)
  have hflt : Ω.filter (fun ω => ¬ 0 ≤ f ω) = Ω.filter (fun ω => f ω < 0) :=
    Finset.filter_congr (fun _ _ => not_le)
  rw [hflt] at hpart
  have hpartR : ((Ω.filter (fun ω => 0 ≤ f ω)).card : ℝ) +
      ((Ω.filter (fun ω => f ω < 0)).card : ℝ) = N := by
    change _ = (Ω.card : ℝ)
    exact_mod_cast hpart
  have h1 : ((Ω.filter (fun ω => 0 ≤ f ω)).card : ℝ) / N =
      1 - ((Ω.filter (fun ω => f ω < 0)).card : ℝ) / N := by
    have hNne : N ≠ 0 := ne_of_gt hN
    field_simp [hNne]
    linarith
  have h2 : μ ^ 2 / (μ ^ 2 + v) = 1 - v / (v + μ ^ 2) := by
    have hne1 : μ ^ 2 + v ≠ 0 := by linarith
    have hne2 : v + μ ^ 2 ≠ 0 := by linarith
    field_simp [hne1, hne2]
    ring
  rw [h1, h2]
  linarith

/-- Monotonicity of Cantelli's upper tail bound `v / (v + t^2)` in `v` (up) and `t` (down). -/
lemma cantelli_upper_mono {v vMax t0 t : ℝ}
    (hv : 0 ≤ v) (hvle : v ≤ vMax) (ht0 : 0 < t0) (ht : t0 ≤ t) :
    v / (v + t ^ 2) ≤ vMax / (vMax + t0 ^ 2) := by
  have ht_pos : 0 < t := lt_of_lt_of_le ht0 ht
  have hd1 : 0 < v + t ^ 2 := by positivity
  have hd2 : 0 < vMax + t0 ^ 2 := by linarith [sq_pos_of_pos ht0]
  rw [div_le_div_iff₀ hd1 hd2]
  have hsq : t0 ^ 2 ≤ t ^ 2 := by nlinarith
  nlinarith

/-- Monotonicity of Cantelli's lower tail bound `μ^2 / (μ^2 + v)` in `μ` (down) and `v` (up). -/
lemma cantelli_lower_mono {μ0 μ v vMax : ℝ}
    (hμ0 : 0 < μ0) (hμ : μ0 ≤ μ) (hv : 0 ≤ v) (hvle : v ≤ vMax) :
    μ0 ^ 2 / (μ0 ^ 2 + vMax) ≤ μ ^ 2 / (μ ^ 2 + v) := by
  have hd1 : 0 < μ0 ^ 2 + vMax := by linarith [sq_pos_of_pos hμ0]
  have hμ_pos : 0 < μ := lt_of_lt_of_le hμ0 hμ
  have hd2 : 0 < μ ^ 2 + v := by positivity
  rw [div_le_div_iff₀ hd1 hd2]
  have hsq : μ0 ^ 2 ≤ μ ^ 2 := by nlinarith
  nlinarith

/-- Shifted Cantelli upper bound on `{ω ∈ Ω | Y ω < c}` given `μ - c ≥ t0 > 0` and `v ≤ vMax`. -/
theorem cantelli_lt_bound {β : Type*} [DecidableEq β]
    {Ω : Finset β} (hΩ : Ω.Nonempty) (Y : β → ℝ) (c t0 vMax : ℝ)
    (ht0 : 0 < t0)
    (hμ : t0 ≤ (∑ ω ∈ Ω, Y ω) / (Ω.card : ℝ) - c)
    (hv : (∑ ω ∈ Ω, (Y ω - (∑ ω' ∈ Ω, Y ω') / (Ω.card : ℝ)) ^ 2) / (Ω.card : ℝ) ≤ vMax) :
    ((Ω.filter (fun ω => Y ω < c)).card : ℝ) / (Ω.card : ℝ) ≤ vMax / (vMax + t0 ^ 2) := by
  let N : ℝ := (Ω.card : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr hΩ.card_pos
  have hNne : N ≠ 0 := ne_of_gt hN
  let f : β → ℝ := fun ω => Y ω - c
  have hf_mean : (∑ ω ∈ Ω, f ω) / N = (∑ ω ∈ Ω, Y ω) / N - c := by
    simp only [f, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    change (∑ ω ∈ Ω, Y ω - N * c) / N = (∑ ω ∈ Ω, Y ω) / N - c
    field_simp [hNne]
  have hf_var : (∑ ω ∈ Ω, (f ω - (∑ ω' ∈ Ω, f ω') / N) ^ 2) / N =
      (∑ ω ∈ Ω, (Y ω - (∑ ω' ∈ Ω, Y ω') / N) ^ 2) / N := by
    congr 1
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    rw [hf_mean]
    simp only [f]
    ring
  have hμf : 0 < (∑ ω ∈ Ω, f ω) / (Ω.card : ℝ) := by
    change 0 < (∑ ω ∈ Ω, f ω) / N
    rw [hf_mean]; linarith
  have hneg := cantelli_neg_bound hΩ f hμf
  dsimp only at hneg
  have hflt : Ω.filter (fun ω => f ω < 0) = Ω.filter (fun ω => Y ω < c) :=
    Finset.filter_congr (fun _ _ => sub_lt_zero)
  rw [hflt] at hneg
  change ((Ω.filter (fun ω => Y ω < c)).card : ℝ) / N ≤
    ((∑ ω ∈ Ω, (f ω - (∑ ω' ∈ Ω, f ω') / N) ^ 2) / N) /
      ((∑ ω ∈ Ω, (f ω - (∑ ω' ∈ Ω, f ω') / N) ^ 2) / N + ((∑ ω ∈ Ω, f ω) / N) ^ 2) at hneg
  rw [hf_var, hf_mean] at hneg
  have hv_nonneg : 0 ≤ (∑ ω ∈ Ω, (Y ω - (∑ ω' ∈ Ω, Y ω') / N) ^ 2) / N :=
    div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (le_of_lt hN)
  exact le_trans hneg (cantelli_upper_mono hv_nonneg hv ht0 hμ)

/-! ## Section 2: Lemma 2 (Quartic Indicator Bounds via Exact Rational SOS) & Corollary 2.1 -/

/-- The quartic family `P_a(t) = t (a - t) (t + 1)^2`. -/
def P_quartic (a t : ℝ) : ℝ := t * (a - t) * (t + 1) ^ 2

lemma P_quartic_expand (a t : ℝ) :
    P_quartic a t = a * t + (2 * a - 1) * t ^ 2 + (a - 2) * t ^ 3 - t ^ 4 := by
  unfold P_quartic; ring

/-- For `a > 0` and strictly negative `t < 0`, `P_a(t) ≤ 0`. -/
lemma P_quartic_nonpos_of_neg {a t : ℝ} (ha : 0 < a) (ht : t < 0) :
    P_quartic a t ≤ 0 := by
  unfold P_quartic
  have h1 : t * (a - t) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt ht) (by linarith)
  exact mul_nonpos_of_nonpos_of_nonneg h1 (sq_nonneg _)

/-- **Lemma 2(1):** `P_2(t) ≤ (97 / 20) · 1_{t ≥ 0}` for all `t ∈ ℝ`. -/
theorem quartic_indicator_P2 (t : ℝ) :
    P_quartic 2 t ≤ if 0 ≤ t then (97 / 20 : ℝ) else 0 := by
  split_ifs with ht
  · have hsos : (97 / 20 : ℝ) - P_quartic 2 t =
        (t ^ 2 - 93 / 50) ^ 2 + (18 / 25) * (t - 25 / 18) ^ 2 + 17 / 11250 := by
      unfold P_quartic; ring
    nlinarith [sq_nonneg (t ^ 2 - 93 / 50), sq_nonneg (t - 25 / 18)]
  · exact P_quartic_nonpos_of_neg (by norm_num) (lt_of_not_ge ht)

/-- **Lemma 2(2):** `P_{173/100}(t) ≤ (1543 / 500) · 1_{t ≥ 0}` for all `t ∈ ℝ`. -/
theorem quartic_indicator_P173 (t : ℝ) :
    P_quartic (173 / 100) t ≤ if 0 ≤ t then (1543 / 500 : ℝ) else 0 := by
  split_ifs with ht
  · have hsos : (1543 / 500 : ℝ) - P_quartic (173 / 100) t =
        (t ^ 2 + (27 / 200) * t - 38 / 25) ^ 2 +
          (22471 / 40000) * (t - 26392 / 22471) ^ 2 + 7533 / 11235500 := by
      unfold P_quartic; ring
    nlinarith [sq_nonneg (t ^ 2 + (27 / 200) * t - 38 / 25), sq_nonneg (t - 26392 / 22471)]
  · exact P_quartic_nonpos_of_neg (by norm_num) (lt_of_not_ge ht)

/-- **Lemma 2(3):** `P_{8/5}(t) ≤ (2431 / 1000) · 1_{t ≥ 0}` for all `t ∈ ℝ`. -/
theorem quartic_indicator_P85 (t : ℝ) :
    P_quartic (8 / 5) t ≤ if 0 ≤ t then (2431 / 1000 : ℝ) else 0 := by
  split_ifs with ht
  · have hsos : (2431 / 1000 : ℝ) - P_quartic (8 / 5) t =
        (t ^ 2 + (1 / 5) * t - 34 / 25) ^ 2 +
          (12 / 25) * (t - 11 / 10) ^ 2 + 3 / 5000 := by
      unfold P_quartic; ring
    nlinarith [sq_nonneg (t ^ 2 + (1 / 5) * t - 34 / 25), sq_nonneg (t - 11 / 10)]
  · exact P_quartic_nonpos_of_neg (by norm_num) (lt_of_not_ge ht)

/-- General finite-sum expectation of a quartic indicator bound `P_a(λ Z) ≤ M · 1_{Z ≥ 0}`
when `∑ Z = 0`. -/
theorem skew_quartic_nonneg_bound {β : Type*} [DecidableEq β]
    (Ω : Finset β) (Z : β → ℝ) {a M lam : ℝ} (hlam : 0 < lam)
    (hP : ∀ t : ℝ, P_quartic a t ≤ if 0 ≤ t then M else 0)
    (hsum0 : ∑ ω ∈ Ω, Z ω = 0) :
    (2 * a - 1) * lam ^ 2 * (∑ ω ∈ Ω, (Z ω) ^ 2) +
      (a - 2) * lam ^ 3 * (∑ ω ∈ Ω, (Z ω) ^ 3) -
      lam ^ 4 * (∑ ω ∈ Ω, (Z ω) ^ 4) ≤
      M * ((Ω.filter (fun ω => 0 ≤ Z ω)).card : ℝ) := by
  have hsum_le : ∑ ω ∈ Ω, P_quartic a (lam * Z ω) ≤
      ∑ ω ∈ Ω, (if 0 ≤ Z ω then M else 0) := by
    apply Finset.sum_le_sum
    intro ω _
    have hiff : 0 ≤ lam * Z ω ↔ 0 ≤ Z ω := mul_nonneg_iff_of_pos_left hlam
    simpa [hiff] using hP (lam * Z ω)
  have hRHS : ∑ ω ∈ Ω, (if 0 ≤ Z ω then M else 0) =
      M * ((Ω.filter (fun ω => 0 ≤ Z ω)).card : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hLHS : ∑ ω ∈ Ω, P_quartic a (lam * Z ω) =
      (2 * a - 1) * lam ^ 2 * (∑ ω ∈ Ω, (Z ω) ^ 2) +
      (a - 2) * lam ^ 3 * (∑ ω ∈ Ω, (Z ω) ^ 3) -
      lam ^ 4 * (∑ ω ∈ Ω, (Z ω) ^ 4) := by
    have hpt : ∀ ω ∈ Ω, P_quartic a (lam * Z ω) =
        (a * lam) * Z ω + ((2 * a - 1) * lam ^ 2) * (Z ω) ^ 2 +
        ((a - 2) * lam ^ 3) * (Z ω) ^ 3 - lam ^ 4 * (Z ω) ^ 4 := fun ω _ => by
      rw [P_quartic_expand]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hsum0, mul_zero, zero_add]
  linarith

/-- **Corollary 2.1 (Zero-Mean Quartic Lower Bound on Finite Support):**
For any `Z : β → ℝ` on a finite set `Ω` with `∑ Z = 0` and `0 < ∑ Z^2`
(note `∑ Z^4 < ∞` holds automatically on finite `Ω`),
`(45 / 97) * (∑ Z^2)^2 / (∑ Z^4) ≤ |{ω ∈ Ω | 0 ≤ Z ω}|`. -/
theorem quartic_nonneg_bound {β : Type*} [DecidableEq β]
    (Ω : Finset β) (Z : β → ℝ)
    (hsum0 : ∑ ω ∈ Ω, Z ω = 0) (hsq_pos : 0 < ∑ ω ∈ Ω, (Z ω) ^ 2) :
    (45 / 97 : ℝ) * (∑ ω ∈ Ω, (Z ω) ^ 2) ^ 2 / (∑ ω ∈ Ω, (Z ω) ^ 4) ≤
      ((Ω.filter (fun ω => 0 ≤ Z ω)).card : ℝ) := by
  let S2 : ℝ := ∑ ω ∈ Ω, (Z ω) ^ 2
  let S4 : ℝ := ∑ ω ∈ Ω, (Z ω) ^ 4
  have hS4_pos : 0 < S4 := by
    have hex : ∃ ω ∈ Ω, Z ω ≠ 0 := by
      by_contra h
      push Not at h
      have h0 : S2 = 0 := Finset.sum_eq_zero (fun ω hω => by simp [h ω hω])
      linarith
    rcases hex with ⟨ω0, hω0, hne⟩
    have hpos0 : 0 < (Z ω0) ^ 4 := by
      have : 0 < (Z ω0) ^ 2 := sq_pos_of_ne_zero hne
      nlinarith
    have hle : (Z ω0) ^ 4 ≤ S4 :=
      Finset.single_le_sum (f := fun ω => (Z ω) ^ 4) (fun ω _ => by positivity) hω0
    linarith
  let u : ℝ := 3 * S2 / (2 * S4)
  have hu_pos : 0 < u := by positivity
  let lam : ℝ := Real.sqrt u
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr hu_pos
  have hlam_sq : lam ^ 2 = u := Real.sq_sqrt (le_of_lt hu_pos)
  have hlam_4 : lam ^ 4 = u ^ 2 := by
    calc lam ^ 4 = (lam ^ 2) ^ 2 := by ring
      _ = u ^ 2 := by rw [hlam_sq]
  have hbd := skew_quartic_nonneg_bound Ω Z hlam_pos quartic_indicator_P2 hsum0
  have hsimp : (2 * (2 : ℝ) - 1) * lam ^ 2 * S2 +
      ((2 : ℝ) - 2) * lam ^ 3 * (∑ ω ∈ Ω, (Z ω) ^ 3) - lam ^ 4 * S4 =
      9 * S2 ^ 2 / (4 * S4) := by
    rw [hlam_sq, hlam_4]
    have hS4_ne : S4 ≠ 0 := ne_of_gt hS4_pos
    simp only [u]
    field_simp [hS4_ne]
    ring
  change (2 * (2 : ℝ) - 1) * lam ^ 2 * S2 +
      ((2 : ℝ) - 2) * lam ^ 3 * (∑ ω ∈ Ω, (Z ω) ^ 3) - lam ^ 4 * S4 ≤ _ at hbd
  rw [hsimp] at hbd
  change (45 / 97 : ℝ) * S2 ^ 2 / S4 ≤ _
  have hS4_ne : S4 ≠ 0 := ne_of_gt hS4_pos
  have hrew : (45 / 97 : ℝ) * S2 ^ 2 / S4 = (20 / 97 : ℝ) * (9 * S2 ^ 2 / (4 * S4)) := by
    field_simp [hS4_ne]; ring
  rw [hrew]
  linarith

/-! ## Section 3: Lemma 3 (Exact Moments of Sampling Without Replacement) -/

/-- Exact count of `k`-subsets of `V` containing a fixed subset `T ⊆ V`. -/
lemma card_powersetCard_filter_subset {α : Type*} [DecidableEq α]
    {V T : Finset α} (hTV : T ⊆ V) (k : ℕ) :
    ((V.powersetCard k).filter (fun S => T ⊆ S)).card =
      if T.card ≤ k then Nat.choose (V.card - T.card) (k - T.card) else 0 := by
  split_ifs with hTk
  · have hcard_sdiff : (V \ T).card = V.card - T.card := Finset.card_sdiff_of_subset hTV
    rw [← hcard_sdiff, ← Finset.card_powersetCard (k - T.card) (V \ T)]
    refine Finset.card_bij (fun S _ => S \ T) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      rcases hS with ⟨⟨hSV, hScard⟩, hTS⟩
      refine ⟨Finset.sdiff_subset_sdiff hSV (Finset.Subset.refl T), ?_⟩
      rw [Finset.card_sdiff_of_subset hTS, hScard]
    · intro S₁ hS₁ S₂ hS₂ hEq
      have h1 : T ⊆ S₁ := (Finset.mem_filter.mp hS₁).2
      have h2 : T ⊆ S₂ := (Finset.mem_filter.mp hS₂).2
      rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, hEq]
    · intro U hU
      simp only [Finset.mem_powersetCard] at hU
      rcases hU with ⟨hUsub, hUcard⟩
      have hdisj : Disjoint T U := by
        rw [Finset.disjoint_right]
        intro a haU haT
        exact (Finset.mem_sdiff.mp (hUsub haU)).2 haT
      refine ⟨T ∪ U, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.union_subset hTV (hUsub.trans Finset.sdiff_subset), ?_⟩,
          Finset.subset_union_left⟩
        rw [Finset.card_union_of_disjoint hdisj, hUcard]
        omega
      · exact Finset.union_sdiff_cancel_left hdisj
  · apply Finset.card_eq_zero.mpr
    rw [Finset.filter_eq_empty_iff]
    intro S hS hTS
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have hle : T.card ≤ S.card := Finset.card_le_card hTS
    omega

/-- Binomial stepping identity in `ℝ`: `n * C(n - 1, k - 1) = k * C(n, k)` for `1 ≤ k, 1 ≤ n`. -/
lemma nat_choose_step_real {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (n : ℝ) * (Nat.choose (n - 1) (k - 1) : ℝ) = (k : ℝ) * (Nat.choose n k : ℝ) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hnat : (n' + 1) * Nat.choose n' k' = (k' + 1) * Nat.choose (n' + 1) (k' + 1) := by
    have := Nat.add_one_mul_choose_eq n' k'
    linarith
  have hcast : ((n' + 1 : ℕ) : ℝ) * (Nat.choose n' k' : ℝ) =
      ((k' + 1 : ℕ) : ℝ) * (Nat.choose (n' + 1) (k' + 1) : ℝ) := by
    exact_mod_cast hnat
  simpa using hcast

/-- Inclusion probability for `r = 1` (`1 ≤ n`). -/
lemma inclusion_count_1 {n k : ℕ} (hn : 1 ≤ n) :
    ((if 1 ≤ k then Nat.choose (n - 1) (k - 1) else 0 : ℕ) : ℝ) =
      ((k : ℝ) / (n : ℝ)) * (Nat.choose n k : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  by_cases hk : 1 ≤ k
  · simp only [hk, ↓reduceIte]
    have hstep := nat_choose_step_real hn hk
    field_simp [hn_ne]
    linarith
  · have hk0 : k = 0 := by omega
    subst hk0
    simp

/-- Inclusion probability for `r = 2` (`2 ≤ n`). -/
lemma inclusion_count_2 {n k : ℕ} (hn : 2 ≤ n) :
    ((if 2 ≤ k then Nat.choose (n - 2) (k - 2) else 0 : ℕ) : ℝ) =
      ((k : ℝ) * ((k : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))) * (Nat.choose n k : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    linarith
  by_cases hk : 2 ≤ k
  · simp only [hk, ↓reduceIte]
    have h1 := nat_choose_step_real (by omega : 1 ≤ n) (by omega : 1 ≤ k)
    have h2 := nat_choose_step_real (by omega : 1 ≤ n - 1) (by omega : 1 ≤ k - 1)
    have hcast_n : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hcast_k : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hsub_n : n - 1 - 1 = n - 2 := by omega
    have hsub_k : k - 1 - 1 = k - 2 := by omega
    rw [hsub_n, hsub_k, hcast_n, hcast_k] at h2
    field_simp [hn0, hn1]
    nlinarith
  · interval_cases k
    · simp
    · simp

/-- Inclusion probability for `r = 3` (`3 ≤ n`). -/
lemma inclusion_count_3 {n k : ℕ} (hn : 3 ≤ n) :
    ((if 3 ≤ k then Nat.choose (n - 3) (k - 3) else 0 : ℕ) : ℝ) =
      ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) /
        ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) * (Nat.choose n k : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by
    have : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
    linarith
  by_cases hk : 3 ≤ k
  · simp only [hk, ↓reduceIte]
    have h1 := inclusion_count_2 (n := n) (k := k) (by omega)
    simp only [show 2 ≤ k by omega, ↓reduceIte] at h1
    have h3 := nat_choose_step_real (by omega : 1 ≤ n - 2) (by omega : 1 ≤ k - 2)
    have hcast_n : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
    have hcast_k : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num
    have hsub_n : n - 2 - 1 = n - 3 := by omega
    have hsub_k : k - 2 - 1 = k - 3 := by omega
    rw [hsub_n, hsub_k, hcast_n, hcast_k] at h3
    field_simp [hn0, hn1, hn2] at h1 ⊢
    linear_combination ((n : ℝ) * ((n : ℝ) - 1)) * h3 + ((k : ℝ) - 2) * h1
  · interval_cases k
    · simp
    · simp
    · simp

/-- Inclusion probability for `r = 4` (`4 ≤ n`). -/
lemma inclusion_count_4 {n k : ℕ} (hn : 4 ≤ n) :
    ((if 4 ≤ k then Nat.choose (n - 4) (k - 4) else 0 : ℕ) : ℝ) =
      ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) /
        ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3))) * (Nat.choose n k : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by
    have : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
    linarith
  have hn3 : (n : ℝ) - 3 ≠ 0 := by
    have : (3 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 3 < n)
    linarith
  by_cases hk : 4 ≤ k
  · simp only [hk, ↓reduceIte]
    have h2 := inclusion_count_3 (n := n) (k := k) (by omega)
    simp only [show 3 ≤ k by omega, ↓reduceIte] at h2
    have h4 := nat_choose_step_real (by omega : 1 ≤ n - 3) (by omega : 1 ≤ k - 3)
    have hcast_n : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega : 3 ≤ n)]; norm_num
    have hcast_k : ((k - 3 : ℕ) : ℝ) = (k : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega : 3 ≤ k)]; norm_num
    have hsub_n : n - 3 - 1 = n - 4 := by omega
    have hsub_k : k - 3 - 1 = k - 4 := by omega
    rw [hsub_n, hsub_k, hcast_n, hcast_k] at h4
    field_simp [hn0, hn1, hn2, hn3] at h2 ⊢
    linear_combination ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) * h4 + ((k : ℝ) - 3) * h2
  · interval_cases k
    · simp
    · simp
    · simp
    · simp

/-- Exact rational coefficients for sampling-without-replacement moments (Lemma 3). -/
noncomputable def m2Coeff (n k : ℕ) : ℝ :=
  (k : ℝ) * ((n : ℝ) - k) / ((n : ℝ) * ((n : ℝ) - 1))

noncomputable def c3Coeff (n k : ℕ) : ℝ :=
  (k : ℝ) * ((n : ℝ) - k) * ((n : ℝ) - 2 * k) /
    ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))

noncomputable def c4Coeff (n k : ℕ) : ℝ :=
  (k : ℝ) * ((n : ℝ) - k) * ((n : ℝ) ^ 2 + n - 6 * k * n + 6 * k ^ 2) /
    ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3))

noncomputable def c22Coeff (n k : ℕ) : ℝ :=
  3 * (k : ℝ) * ((k : ℝ) - 1) * ((n : ℝ) - k) * ((n : ℝ) - k - 1) /
    ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3))

/-- **Lemma 3 (1st moment, domain `n ≥ 1`):**
`∑_{S ∈ C(V, k)} ∑_{i ∈ S} x_i = (k / |V|) · C(|V|, k) · ∑_{i ∈ V} x_i`. -/
theorem subsetSum_moment_1 {α : Type*} [DecidableEq α]
    (V : Finset α) (k : ℕ) (hn : 1 ≤ V.card) (x : α → ℝ) :
    ∑ S ∈ V.powersetCard k, ∑ i ∈ S, x i =
      ((k : ℝ) / (V.card : ℝ)) * (Nat.choose V.card k : ℝ) * ∑ i ∈ V, x i := by
  have hswap : ∑ S ∈ V.powersetCard k, ∑ i ∈ S, x i =
      ∑ i ∈ V, (((V.powersetCard k).filter (fun S => {i} ⊆ S)).card : ℝ) * x i := by
    have h1 : ∀ S ∈ V.powersetCard k, ∑ i ∈ S, x i = ∑ i ∈ V, if {i} ⊆ S then x i else 0 := by
      intro S hS
      have hSV : S ⊆ V := (Finset.mem_powersetCard.mp hS).1
      rw [← Finset.sum_filter]
      have hflt : V.filter (fun i => {i} ⊆ S) = S := by
        ext i
        simp only [Finset.mem_filter, Finset.singleton_subset_iff]
        exact ⟨fun h => h.2, fun h => ⟨hSV h, h⟩⟩
      rw [hflt]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [card_powersetCard_filter_subset (Finset.singleton_subset_iff.mpr hi) k,
    Finset.card_singleton, inclusion_count_1 hn]

/-- **Lemma 3 (2nd moment under zero sum, domain `n ≥ 2`):**
`∑_{S ∈ C(V, k)} (∑_{i ∈ S} x_i)^2 = C(|V|, k) · m2(|V|, k) · ∑_{i ∈ V} x_i^2`. -/
theorem subsetSum_moment_2_zero_sum {α : Type*} [DecidableEq α]
    (V : Finset α) (k : ℕ) (hn : 2 ≤ V.card) (x : α → ℝ)
    (hsum0 : ∑ i ∈ V, x i = 0) :
    ∑ S ∈ V.powersetCard k, (∑ i ∈ S, x i) ^ 2 =
      (Nat.choose V.card k : ℝ) * m2Coeff V.card k * ∑ i ∈ V, (x i) ^ 2 := by
  let n := V.card
  let C : ℝ := (Nat.choose n k : ℝ)
  let p1 : ℝ := (k : ℝ) / (n : ℝ)
  let p2 : ℝ := (k : ℝ) * ((k : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))
  have hswap : ∑ S ∈ V.powersetCard k, (∑ i ∈ S, x i) ^ 2 =
      ∑ i ∈ V, ∑ j ∈ V,
        (((V.powersetCard k).filter (fun S => ({i, j} : Finset α) ⊆ S)).card : ℝ) * (x i * x j) := by
    have h1 : ∀ S ∈ V.powersetCard k, (∑ i ∈ S, x i) ^ 2 =
        ∑ i ∈ V, ∑ j ∈ V, if ({i, j} : Finset α) ⊆ S then x i * x j else 0 := by
      intro S hS
      have hSV : S ⊆ V := (Finset.mem_powersetCard.mp hS).1
      rw [sq, Finset.sum_mul_sum]
      rw [← Finset.sum_subset hSV (fun i _ hiS => Finset.sum_eq_zero (fun j _ => by
        have : ¬ ({i, j} : Finset α) ⊆ S := fun h => hiS (h (Finset.mem_insert_self i {j}))
        simp [this]))]
      refine Finset.sum_congr rfl (fun i hiS => ?_)
      rw [← Finset.sum_subset hSV (fun j _ hjS => by
        have : ¬ ({i, j} : Finset α) ⊆ S := fun h => hjS (h (by simp))
        simp [this])]
      refine Finset.sum_congr rfl (fun j hjS => ?_)
      have hsub : ({i, j} : Finset α) ⊆ S := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> assumption
      simp [hsub]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [hswap]
  have hpt : ∀ i ∈ V, ∀ j ∈ V,
      (((V.powersetCard k).filter (fun S => ({i, j} : Finset α) ⊆ S)).card : ℝ) =
        C * (p2 + (p1 - p2) * (if i = j then (1 : ℝ) else 0)) := by
    intro i hi j hj
    have hsub : ({i, j} : Finset α) ⊆ V := by
      intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
    rw [card_powersetCard_filter_subset hsub k]
    by_cases hij : i = j
    · subst hij
      have hcard1 : ({i, i} : Finset α).card = 1 := by simp
      rw [hcard1, inclusion_count_1 (by omega : 1 ≤ n)]
      simp only [↓reduceIte, C, p1, p2]; ring
    · have hcard2 : ({i, j} : Finset α).card = 2 := Finset.card_pair hij
      rw [hcard2, inclusion_count_2 hn]
      simp only [hij, ↓reduceIte, C, p1, p2]; ring
  have heval : ∑ i ∈ V, ∑ j ∈ V,
      (((V.powersetCard k).filter (fun S => ({i, j} : Finset α) ⊆ S)).card : ℝ) * (x i * x j) =
      C * (p1 - p2) * ∑ i ∈ V, (x i) ^ 2 := by
    calc ∑ i ∈ V, ∑ j ∈ V,
          (((V.powersetCard k).filter (fun S => ({i, j} : Finset α) ⊆ S)).card : ℝ) * (x i * x j)
        = ∑ i ∈ V, ∑ j ∈ V,
            (C * p2 * (x i * x j) + C * (p1 - p2) * (if i = j then x i * x j else 0)) := by
          refine Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => ?_))
          rw [hpt i hi j hj]
          split_ifs <;> ring
      _ = C * p2 * (∑ i ∈ V, x i) * (∑ j ∈ V, x j) + C * (p1 - p2) * ∑ i ∈ V, (x i) ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, sq]
          have h2 : ∑ i ∈ V, (if i ∈ V then x i * x i else 0) = ∑ i ∈ V, x i * x i :=
            Finset.sum_congr rfl (fun i hi => ite_eq_left hi)
          rw [h2, ← Finset.sum_mul]
          ring
      _ = C * (p1 - p2) * ∑ i ∈ V, (x i) ^ 2 := by rw [hsum0]; ring
  rw [heval]
  have hcoeff : p1 - p2 = m2Coeff n k := by
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      linarith
    simp only [p1, p2, m2Coeff]
    field_simp [hn0, hn1]
    ring
  rw [hcoeff]

/-- **Lemma 3 (General variance formula without zero-sum hypothesis, domain `n ≥ 2`):**
`∑_{S ∈ C(V, k)} (∑_{i ∈ S} x_i - μ)^2 = C(|V|, k) · m2(|V|, k) · ∑_{i ∈ V} (x_i - xbar)^2`. -/
theorem subsetSum_variance {α : Type*} [DecidableEq α]
    (V : Finset α) (k : ℕ) (hn : 2 ≤ V.card) (x : α → ℝ) :
    let μ : ℝ := ((k : ℝ) / (V.card : ℝ)) * ∑ i ∈ V, x i
    let xbar : ℝ := (∑ i ∈ V, x i) / (V.card : ℝ)
    ∑ S ∈ V.powersetCard k, (∑ i ∈ S, x i - μ) ^ 2 =
      (Nat.choose V.card k : ℝ) * m2Coeff V.card k * ∑ i ∈ V, (x i - xbar) ^ 2 := by
  intro μ xbar
  have hN : (V.card : ℝ) ≠ 0 := by exact_mod_cast (by omega : V.card ≠ 0)
  let y : α → ℝ := fun i => x i - xbar
  have hy0 : ∑ i ∈ V, y i = 0 := by
    simp only [y, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, xbar]
    field_simp [hN]; ring
  have hrew : ∑ S ∈ V.powersetCard k, (∑ i ∈ S, x i - μ) ^ 2 =
      ∑ S ∈ V.powersetCard k, (∑ i ∈ S, y i) ^ 2 := by
    refine Finset.sum_congr rfl (fun S hS => ?_)
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have hsum : ∑ i ∈ S, y i = ∑ i ∈ S, x i - μ := by
      simp only [y, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hScard, μ, xbar]
      ring
    rw [hsum]
  rw [hrew]
  exact subsetSum_moment_2_zero_sum V k hn y hy0

/-- Centered sum-of-squares upper bound `∑ (x_i - xbar)^2 ≤ ∑ x_i^2`. -/
lemma sum_sq_sub_mean_le {α : Type*} (V : Finset α) (hn : 1 ≤ V.card) (x : α → ℝ) :
    ∑ i ∈ V, (x i - (∑ j ∈ V, x j) / (V.card : ℝ)) ^ 2 ≤ ∑ i ∈ V, (x i) ^ 2 := by
  let N : ℝ := (V.card : ℝ)
  let S : ℝ := ∑ j ∈ V, x j
  have hN : 0 < N := Nat.cast_pos.mpr (by omega : 0 < V.card)
  have hNne : N ≠ 0 := ne_of_gt hN
  have hexp : ∑ i ∈ V, (x i - S / N) ^ 2 = (∑ i ∈ V, (x i) ^ 2) - S ^ 2 / N := by
    have hpt : ∀ i ∈ V, (x i - S / N) ^ 2 = (x i) ^ 2 - (2 * S / N) * x i + (S / N) ^ 2 :=
      fun _ _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    change ∑ i ∈ V, (x i) ^ 2 - 2 * S / N * S + N * (S / N) ^ 2 = _
    field_simp [hNne]
    ring
  rw [hexp]
  have hnonneg : 0 ≤ S ^ 2 / N := div_nonneg (sq_nonneg S) (le_of_lt hN)
  linarith

/-- Variance upper bound on `V.powersetCard k` (`n ≥ 2`, `k ≤ n`). -/
lemma subsetSum_variance_le {α : Type*} [DecidableEq α]
    (V : Finset α) (k : ℕ) (hn : 2 ≤ V.card) (hk : k ≤ V.card) (x : α → ℝ) :
    let μ : ℝ := ((k : ℝ) / (V.card : ℝ)) * ∑ i ∈ V, x i
    ∑ S ∈ V.powersetCard k, (∑ i ∈ S, x i - μ) ^ 2 ≤
      (Nat.choose V.card k : ℝ) * m2Coeff V.card k * ∑ i ∈ V, (x i) ^ 2 := by
  intro μ
  rw [subsetSum_variance V k hn x]
  have hm2 : 0 ≤ m2Coeff V.card k := by
    unfold m2Coeff
    have h1 : (0 : ℝ) ≤ (V.card : ℝ) - k := by
      have : (k : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hk
      linarith
    have h2 : (0 : ℝ) < (V.card : ℝ) - 1 := by
      have : (1 : ℝ) < (V.card : ℝ) := by exact_mod_cast (by omega : 1 < V.card)
      linarith
    positivity
  have hC : (0 : ℝ) ≤ (Nat.choose V.card k : ℝ) := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_left (sum_sq_sub_mean_le V (by omega) x) (mul_nonneg hC hm2)

/-- **Lemma 3 (3rd moment under zero sum, domain `n ≥ 3`):**
`∑_{S ∈ C(V, k)} (∑_{i ∈ S} x_i)^3 = C(|V|, k) · c3(|V|, k) · ∑_{i ∈ V} x_i^3`. -/
theorem subsetSum_moment_3_zero_sum {α : Type*} [DecidableEq α]
    (V : Finset α) (k : ℕ) (hn : 3 ≤ V.card) (x : α → ℝ)
    (hsum0 : ∑ i ∈ V, x i = 0) :
    ∑ S ∈ V.powersetCard k, (∑ i ∈ S, x i) ^ 3 =
      (Nat.choose V.card k : ℝ) * c3Coeff V.card k * ∑ i ∈ V, (x i) ^ 3 := by
  let n := V.card
  let C : ℝ := (Nat.choose n k : ℝ)
  let p1 : ℝ := (k : ℝ) / (n : ℝ)
  let p2 : ℝ := (k : ℝ) * ((k : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))
  let p3 : ℝ := (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) /
      ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))
  have hswap : ∑ S ∈ V.powersetCard k, (∑ i ∈ S, x i) ^ 3 =
      ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V,
        (((V.powersetCard k).filter (fun S => ({i, j, l} : Finset α) ⊆ S)).card : ℝ) *
          (x i * x j * x l) := by
    have h1 : ∀ S ∈ V.powersetCard k, (∑ i ∈ S, x i) ^ 3 =
        ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V,
          if ({i, j, l} : Finset α) ⊆ S then x i * x j * x l else 0 := by
      intro S hS
      have hSV : S ⊆ V := (Finset.mem_powersetCard.mp hS).1
      have hpow : (∑ i ∈ S, x i) ^ 3 = ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, x i * x j * x l := by
        calc (∑ i ∈ S, x i) ^ 3 = ((∑ i ∈ S, x i) * (∑ j ∈ S, x j)) * (∑ l ∈ S, x l) := by ring
          _ = (∑ i ∈ S, ∑ j ∈ S, x i * x j) * (∑ l ∈ S, x l) := by rw [Finset.sum_mul_sum]
          _ = ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, x i * x j * x l := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl (fun i _ => ?_)
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl (fun j _ => ?_)
                rw [Finset.mul_sum]
      rw [hpow]
      rw [← Finset.sum_subset hSV (fun i _ hiS => Finset.sum_eq_zero (fun j _ =>
        Finset.sum_eq_zero (fun l _ => by
          have : ¬ ({i, j, l} : Finset α) ⊆ S := fun h => hiS (h (by simp))
          simp [this])))]
      refine Finset.sum_congr rfl (fun i hiS => ?_)
      rw [← Finset.sum_subset hSV (fun j _ hjS =>
        Finset.sum_eq_zero (fun l _ => by
          have : ¬ ({i, j, l} : Finset α) ⊆ S := fun h => hjS (h (by simp))
          simp [this]))]
      refine Finset.sum_congr rfl (fun j hjS => ?_)
      rw [← Finset.sum_subset hSV (fun l _ hlS => by
        have : ¬ ({i, j, l} : Finset α) ⊆ S := fun h => hlS (h (by simp))
        simp [this])]
      refine Finset.sum_congr rfl (fun l hlS => ?_)
      have hsub : ({i, j, l} : Finset α) ⊆ S := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl <;> assumption
      simp [hsub]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [hswap]
  -- Pointwise Möbius-inversion identity on the partition lattice of {1, 2, 3}
  have hpt : ∀ i ∈ V, ∀ j ∈ V, ∀ l ∈ V,
      (((V.powersetCard k).filter (fun S => ({i, j, l} : Finset α) ⊆ S)).card : ℝ) =
        C * (p3 + (p2 - p3) * ((if i = j then (1 : ℝ) else 0) +
                               (if i = l then (1 : ℝ) else 0) +
                               (if j = l then (1 : ℝ) else 0)) +
             (p1 - 3 * p2 + 2 * p3) * (if i = j ∧ j = l then (1 : ℝ) else 0)) := by
    intro i hi j hj l hl
    have hsub : ({i, j, l} : Finset α) ⊆ V := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> assumption
    rw [card_powersetCard_filter_subset hsub k]
    by_cases hij : i = j
    · subst hij
      by_cases hil : i = l
      · subst hil
        have hc : ({i, i, i} : Finset α).card = 1 := by simp
        rw [hc, inclusion_count_1 (by omega : 1 ≤ n)]
        simp only [↓reduceIte, and_self, C, p1, p2, p3]; ring
      · have hc : ({i, i, l} : Finset α).card = 2 := by
          rw [Finset.insert_idem]; exact Finset.card_pair hil
        rw [hc, inclusion_count_2 (by omega : 2 ≤ n)]
        simp only [hil, ↓reduceIte, true_and, C, p1, p2, p3]; ring
    · by_cases hil : i = l
      · subst hil
        have hc : ({i, j, i} : Finset α).card = 2 := by
          have : ({i, j, i} : Finset α) = {i, j} := by ext z; simp [or_comm]
          rw [this, Finset.card_pair hij]
        rw [hc, inclusion_count_2 (by omega : 2 ≤ n)]
        have hji : j ≠ i := Ne.symm hij
        simp only [hij, hji, ↓reduceIte, false_and, C, p1, p2, p3]; ring
      · by_cases hjl : j = l
        · subst hjl
          have hc : ({i, j, j} : Finset α).card = 2 := by
            simp [Finset.card_pair hij]
          rw [hc, inclusion_count_2 (by omega : 2 ≤ n)]
          simp only [hij, ↓reduceIte, false_and, C, p1, p2, p3]; ring
        · have hc : ({i, j, l} : Finset α).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hij, hil]), Finset.card_pair hjl]
          rw [hc, inclusion_count_3 hn]
          simp only [hij, hil, hjl, ↓reduceIte, false_and, C, p1, p2, p3]; ring
  -- Evaluate each partition-indicator triple sum using hsum0
  have hsum_all : ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, x i * x j * x l = 0 := by
    have : ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, x i * x j * x l =
        ∑ i ∈ V, ∑ j ∈ V, (x i * x j) * (∑ l ∈ V, x l) := by
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [← Finset.mul_sum]
    rw [this, hsum0]; simp
  have hsum_ij : ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, (if i = j then (1 : ℝ) else 0) * (x i * x j * x l) = 0 := by
    have : ∀ i ∈ V, ∀ j ∈ V,
        ∑ l ∈ V, (if i = j then (1 : ℝ) else 0) * (x i * x j * x l) =
          (if i = j then (1 : ℝ) else 0) * (x i * x j) * (∑ l ∈ V, x l) := by
      intro i _ j _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => by ring)
    rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => this i hi j hj)), hsum0]
    simp
  have hsum_il : ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, (if i = l then (1 : ℝ) else 0) * (x i * x j * x l) = 0 := by
    calc ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, (if i = l then (1 : ℝ) else 0) * (x i * x j * x l)
        = ∑ i ∈ V, (∑ j ∈ V, x j) * (∑ l ∈ V, (if i = l then (1 : ℝ) else 0) * (x i * x l)) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun l _ => by ring)
      _ = 0 := by rw [hsum0]; simp
  have hsum_jl : ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, (if j = l then (1 : ℝ) else 0) * (x i * x j * x l) = 0 := by
    calc ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, (if j = l then (1 : ℝ) else 0) * (x i * x j * x l)
        = (∑ i ∈ V, x i) * (∑ j ∈ V, ∑ l ∈ V, (if j = l then (1 : ℝ) else 0) * (x j * x l)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun l _ => by ring)
      _ = 0 := by rw [hsum0]; simp
  have hsum_ijl : ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V,
      (if i = j ∧ j = l then (1 : ℝ) else 0) * (x i * x j * x l) = ∑ i ∈ V, (x i) ^ 3 := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have h1 : ∀ j ∈ V, ∑ l ∈ V, (if i = j ∧ j = l then (1 : ℝ) else 0) * (x i * x j * x l) =
        if i = j then (x i) ^ 3 else 0 := by
      intro j hj
      by_cases hij : i = j
      · subst hij
        simp only [true_and, ↓reduceIte]
        have hrew : ∑ l ∈ V, (if i = l then (1 : ℝ) else 0) * (x i * x i * x l) =
            ∑ l ∈ V, if i = l then (x i) ^ 3 else 0 := by
          refine Finset.sum_congr rfl (fun l _ => ?_)
          split_ifs with h
          · subst h; ring
          · ring
        rw [hrew, Finset.sum_ite_eq, ite_eq_left hi]
      · simp [hij]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq, ite_eq_left hi]
  have heval : ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V,
      (((V.powersetCard k).filter (fun S => ({i, j, l} : Finset α) ⊆ S)).card : ℝ) *
        (x i * x j * x l) = C * (p1 - 3 * p2 + 2 * p3) * ∑ i ∈ V, (x i) ^ 3 := by
    have hrew : ∀ i ∈ V, ∀ j ∈ V, ∀ l ∈ V,
        (((V.powersetCard k).filter (fun S => ({i, j, l} : Finset α) ⊆ S)).card : ℝ) *
          (x i * x j * x l) =
        (C * p3) * (x i * x j * x l) +
        (C * (p2 - p3)) * ((if i = j then (1 : ℝ) else 0) * (x i * x j * x l)) +
        (C * (p2 - p3)) * ((if i = l then (1 : ℝ) else 0) * (x i * x j * x l)) +
        (C * (p2 - p3)) * ((if j = l then (1 : ℝ) else 0) * (x i * x j * x l)) +
        (C * (p1 - 3 * p2 + 2 * p3)) *
          ((if i = j ∧ j = l then (1 : ℝ) else 0) * (x i * x j * x l)) := by
      intro i hi j hj l hl
      rw [hpt i hi j hj l hl]
      ring
    have hpull3 : ∀ (c : ℝ) (g : α → α → α → ℝ),
        ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, c * g i j l = c * ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, g i j l := by
      intro c g
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj =>
      Finset.sum_congr rfl (fun l hl => hrew i hi j hj l hl)))]
    simp only [Finset.sum_add_distrib]
    rw [hpull3, hpull3, hpull3, hpull3, hpull3, hsum_all, hsum_ij, hsum_il, hsum_jl, hsum_ijl]
    ring
  rw [heval]
  have hcoeff : p1 - 3 * p2 + 2 * p3 = c3Coeff n k := by
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      linarith
    have hn2 : (n : ℝ) - 2 ≠ 0 := by
      have : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
      linarith
    simp only [p1, p2, p3, c3Coeff]
    field_simp [hn0, hn1, hn2]
    ring
  rw [hcoeff]

/-- Helper for 4-element set cardinality via Möbius inversion on the partition lattice of `{1,2,3,4}`. -/
private lemma quad_card_mobius {α : Type*} [DecidableEq α] (i j l u : α)
    (p1 p2 p3 p4 : ℝ) :
    (match ({i, j, l, u} : Finset α).card with
     | 1 => p1
     | 2 => p2
     | 3 => p3
     | _ => p4) =
    p4 +
    (p3 - p4) * ((if i = j then (1 : ℝ) else 0) + (if i = l then 1 else 0) +
                 (if i = u then 1 else 0) + (if j = l then 1 else 0) +
                 (if j = u then 1 else 0) + (if l = u then 1 else 0)) +
    (p2 - 2 * p3 + p4) * ((if i = j ∧ l = u then (1 : ℝ) else 0) +
                          (if i = l ∧ j = u then 1 else 0) +
                          (if i = u ∧ j = l then 1 else 0)) +
    (p2 - 3 * p3 + 2 * p4) * ((if i = j ∧ j = l then (1 : ℝ) else 0) +
                              (if i = j ∧ j = u then 1 else 0) +
                              (if i = l ∧ l = u then 1 else 0) +
                              (if j = l ∧ l = u then 1 else 0)) +
    (p1 - 7 * p2 + 12 * p3 - 6 * p4) *
      (if i = j ∧ j = l ∧ l = u then (1 : ℝ) else 0) := by
  have h1 : ∀ a : α, ({a, a, a, a} : Finset α).card = 1 := fun a => by simp
  have h2_aabb : ∀ a b : α, a ≠ b → ({a, a, b, b} : Finset α).card = 2 := fun a b h => by
    have : ({a, a, b, b} : Finset α) = {a, b} := by ext z; simp
    rw [this, Finset.card_pair h]
  have h2_aaab : ∀ a b : α, a ≠ b → ({a, a, a, b} : Finset α).card = 2 := fun a b h => by
    have : ({a, a, a, b} : Finset α) = {a, b} := by ext z; simp
    rw [this, Finset.card_pair h]
  have h2_abaa : ∀ a b : α, a ≠ b → ({a, b, a, a} : Finset α).card = 2 := fun a b h => by
    have : ({a, b, a, a} : Finset α) = {a, b} := by ext z; simp [or_comm]
    rw [this, Finset.card_pair h]
  have h2_aaba : ∀ a b : α, a ≠ b → ({a, a, b, a} : Finset α).card = 2 := fun a b h => by
    have : ({a, a, b, a} : Finset α) = {a, b} := by ext z; simp [or_comm]
    rw [this, Finset.card_pair h]
  have h2_abbb : ∀ a b : α, a ≠ b → ({a, b, b, b} : Finset α).card = 2 := fun a b h => by
    have : ({a, b, b, b} : Finset α) = {a, b} := by ext z; simp
    rw [this, Finset.card_pair h]
  have h2_abab : ∀ a b : α, a ≠ b → ({a, b, a, b} : Finset α).card = 2 := fun a b h => by
    have : ({a, b, a, b} : Finset α) = {a, b} := by ext z; simp [or_comm]
    rw [this, Finset.card_pair h]
  have h2_abba : ∀ a b : α, a ≠ b → ({a, b, b, a} : Finset α).card = 2 := fun a b h => by
    have : ({a, b, b, a} : Finset α) = {a, b} := by ext z; simp [or_comm]
    rw [this, Finset.card_pair h]
  have h3_abc : ∀ a b c : α, a ≠ b → a ≠ c → b ≠ c → ({a, b, c} : Finset α).card = 3 :=
    fun a b c hab hac hbc => by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  by_cases hij : i = j
  · subst hij
    by_cases hil : i = l
    · subst hil
      by_cases hiu : i = u
      · subst hiu
        rw [h1 i]; simp; ring
      · rw [h2_aaab i u hiu]; simp [hiu]; ring
    · by_cases hiu : i = u
      · subst hiu
        rw [h2_aaba i l hil]; simp [hil, Ne.symm hil]; ring
      · by_cases hlu : l = u
        · subst hlu
          rw [h2_aabb i l hil]; simp [hil]; ring
        · have hc : ({i, i, l, u} : Finset α).card = 3 := by
            have : ({i, i, l, u} : Finset α) = {i, l, u} := by ext z; simp
            rw [this]; exact h3_abc i l u hil hiu hlu
          rw [hc]; simp [hil, hiu, hlu]
  · by_cases hil : i = l
    · subst hil
      by_cases hiu : i = u
      · subst hiu
        rw [h2_abaa i j hij]; simp [hij, Ne.symm hij]; ring
      · by_cases hju : j = u
        · subst hju
          rw [h2_abab i j hij]; simp [hij, Ne.symm hij]; ring
        · have hc : ({i, j, i, u} : Finset α).card = 3 := by
            have : ({i, j, i, u} : Finset α) = {i, j, u} := by
              ext z; simp [or_comm, or_left_comm]
            rw [this]; exact h3_abc i j u hij hiu hju
          rw [hc]; simp [hij, Ne.symm hij, hiu, hju]
    · by_cases hjl : j = l
      · subst hjl
        by_cases hiu : i = u
        · subst hiu
          rw [h2_abba i j hij]; simp [hij, Ne.symm hij]; ring
        · by_cases hju : j = u
          · subst hju
            rw [h2_abbb i j hij]; simp [hij]; ring
          · have hc : ({i, j, j, u} : Finset α).card = 3 := by
              have : ({i, j, j, u} : Finset α) = {i, j, u} := by ext z; simp
              rw [this]; exact h3_abc i j u hij hiu hju
            rw [hc]; simp [hij, hiu, hju]
      · by_cases hiu : i = u
        · subst hiu
          have hc : ({i, j, l, i} : Finset α).card = 3 := by
            have : ({i, j, l, i} : Finset α) = {i, j, l} := by
              ext z; simp [or_comm, or_left_comm]
            rw [this]; exact h3_abc i j l hij hil hjl
          rw [hc]; simp [hij, hil, hjl, Ne.symm hij, Ne.symm hil]
        · by_cases hju : j = u
          · subst hju
            have hc : ({i, j, l, j} : Finset α).card = 3 := by
              have : ({i, j, l, j} : Finset α) = {i, j, l} := by
                ext z; simp [or_comm]
              rw [this]; exact h3_abc i j l hij hil hjl
            rw [hc]; simp [hij, hil, hjl, Ne.symm hjl]
          · by_cases hlu : l = u
            · subst hlu
              have hc : ({i, j, l, l} : Finset α).card = 3 := by
                have : ({i, j, l, l} : Finset α) = {i, j, l} := by ext z; simp
                rw [this]; exact h3_abc i j l hij hil hjl
              rw [hc]; simp [hij, hil, hjl]
            · have hc : ({i, j, l, u} : Finset α).card = 4 := by
                rw [Finset.card_insert_of_notMem (by simp [hij, hil, hiu]), h3_abc j l u hjl hju hlu]
              rw [hc]; simp [hij, hil, hiu, hjl, hju, hlu]

/-- **Lemma 3 (4th moment under zero sum, domain `n ≥ 4`):**
`∑_{S ∈ C(V, k)} (∑_{i ∈ S} x_i)^4 = C(|V|, k) · (c4(|V|, k) · S_4 + c22(|V|, k) · S_2^2)`. -/
theorem subsetSum_moment_4_zero_sum {α : Type*} [DecidableEq α]
    (V : Finset α) (k : ℕ) (hn : 4 ≤ V.card) (x : α → ℝ)
    (hsum0 : ∑ i ∈ V, x i = 0) :
    ∑ S ∈ V.powersetCard k, (∑ i ∈ S, x i) ^ 4 =
      (Nat.choose V.card k : ℝ) *
        (c4Coeff V.card k * (∑ i ∈ V, (x i) ^ 4) +
         c22Coeff V.card k * (∑ i ∈ V, (x i) ^ 2) ^ 2) := by
  let n := V.card
  let C : ℝ := (Nat.choose n k : ℝ)
  let p1 : ℝ := (k : ℝ) / (n : ℝ)
  let p2 : ℝ := (k : ℝ) * ((k : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))
  let p3 : ℝ := (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) /
      ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))
  let p4 : ℝ := (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) /
      ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3))
  have hswap : ∑ S ∈ V.powersetCard k, (∑ i ∈ S, x i) ^ 4 =
      ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
        (((V.powersetCard k).filter (fun S => ({i, j, l, u} : Finset α) ⊆ S)).card : ℝ) *
          (x i * x j * x l * x u) := by
    have h1 : ∀ S ∈ V.powersetCard k, (∑ i ∈ S, x i) ^ 4 =
        ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
          if ({i, j, l, u} : Finset α) ⊆ S then x i * x j * x l * x u else 0 := by
      intro S hS
      have hSV : S ⊆ V := (Finset.mem_powersetCard.mp hS).1
      have hpow : (∑ i ∈ S, x i) ^ 4 =
          ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, ∑ u ∈ S, x i * x j * x l * x u := by
        calc (∑ i ∈ S, x i) ^ 4
            = ((∑ i ∈ S, x i) * (∑ j ∈ S, x j)) * ((∑ l ∈ S, x l) * (∑ u ∈ S, x u)) := by ring
          _ = (∑ i ∈ S, ∑ j ∈ S, x i * x j) * (∑ l ∈ S, ∑ u ∈ S, x l * x u) := by
                rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
          _ = ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, ∑ u ∈ S, x i * x j * x l * x u := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl (fun i _ => ?_)
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl (fun j _ => ?_)
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun l _ => ?_)
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun u _ => by ring)
      rw [hpow]
      rw [← Finset.sum_subset hSV (fun i _ hiS => Finset.sum_eq_zero (fun j _ =>
        Finset.sum_eq_zero (fun l _ => Finset.sum_eq_zero (fun u _ => by
          have : ¬ ({i, j, l, u} : Finset α) ⊆ S := fun h => hiS (h (by simp))
          simp [this]))))]
      refine Finset.sum_congr rfl (fun i hiS => ?_)
      rw [← Finset.sum_subset hSV (fun j _ hjS =>
        Finset.sum_eq_zero (fun l _ => Finset.sum_eq_zero (fun u _ => by
          have : ¬ ({i, j, l, u} : Finset α) ⊆ S := fun h => hjS (h (by simp))
          simp [this])))]
      refine Finset.sum_congr rfl (fun j hjS => ?_)
      rw [← Finset.sum_subset hSV (fun l _ hlS =>
        Finset.sum_eq_zero (fun u _ => by
          have : ¬ ({i, j, l, u} : Finset α) ⊆ S := fun h => hlS (h (by simp))
          simp [this]))]
      refine Finset.sum_congr rfl (fun l hlS => ?_)
      rw [← Finset.sum_subset hSV (fun u _ huS => by
        have : ¬ ({i, j, l, u} : Finset α) ⊆ S := fun h => huS (h (by simp))
        simp [this])]
      refine Finset.sum_congr rfl (fun u huS => ?_)
      have hsub : ({i, j, l, u} : Finset α) ⊆ S := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> assumption
      simp [hsub]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [hswap]
  have hcount : ∀ i ∈ V, ∀ j ∈ V, ∀ l ∈ V, ∀ u ∈ V,
      (((V.powersetCard k).filter (fun S => ({i, j, l, u} : Finset α) ⊆ S)).card : ℝ) =
        C * (match ({i, j, l, u} : Finset α).card with
             | 1 => p1
             | 2 => p2
             | 3 => p3
             | _ => p4) := by
    intro i hi j hj l hl u hu
    have hsub : ({i, j, l, u} : Finset α) ⊆ V := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> assumption
    rw [card_powersetCard_filter_subset hsub k]
    have hpos : 1 ≤ ({i, j, l, u} : Finset α).card :=
      Finset.one_le_card.mpr ⟨i, by simp⟩
    have hle4 : ({i, j, l, u} : Finset α).card ≤ 4 := by
      calc ({i, j, l, u} : Finset α).card
          ≤ ({j, l, u} : Finset α).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({l, u} : Finset α).card + 2 := by linarith [Finset.card_insert_le j ({l, u} : Finset α)]
        _ ≤ ({u} : Finset α).card + 3 := by linarith [Finset.card_insert_le l ({u} : Finset α)]
        _ = 4 := by simp
    generalize hc : ({i, j, l, u} : Finset α).card = c at hpos hle4 ⊢
    interval_cases c
    · rw [inclusion_count_1 (by omega : 1 ≤ n)]; simp only [C, p1]; ring
    · rw [inclusion_count_2 (by omega : 2 ≤ n)]; simp only [C, p2]; ring
    · rw [inclusion_count_3 (by omega : 3 ≤ n)]; simp only [C, p3]; ring
    · rw [inclusion_count_4 hn]; simp only [C, p4]; ring
  -- Helper lemmas for evaluating 4-fold sums with indicator constraints
  have hzero_u : ∀ (g : α → α → α → ℝ),
      ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V, g i j l * x u = 0 := fun g => by
    have : ∀ i ∈ V, ∀ j ∈ V, ∀ l ∈ V, ∑ u ∈ V, g i j l * x u = g i j l * ∑ u ∈ V, x u :=
      fun _ _ _ _ _ _ => (Finset.mul_sum _ _ _).symm
    simp only [← Finset.mul_sum, hsum0, mul_zero, Finset.sum_const_zero]
  have hzero_l : ∀ (g : α → α → α → ℝ),
      ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V, g i j u * x l = 0 := fun g => by
    refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_))
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun u _ => ?_)
    rw [← Finset.mul_sum, hsum0, mul_zero]
  have hzero_j : ∀ (g : α → α → α → ℝ),
      ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V, g i l u * x j = 0 := fun g => by
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun l _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun u _ => ?_)
    rw [← Finset.mul_sum, hsum0, mul_zero]
  have hzero_i : ∀ (g : α → α → α → ℝ),
      ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V, g j l u * x i = 0 := fun g => by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun l _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun u _ => ?_)
    rw [← Finset.mul_sum, hsum0, mul_zero]
  -- Evaluate the 15 partition sums
  have h_1111 : ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V, x i * x j * x l * x u = 0 :=
    hzero_u (fun i j l => x i * x j * x l)
  have h_ij : ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
      (if i = j then (1 : ℝ) else 0) * (x i * x j * x l * x u) = 0 := by
    calc _ = ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
          ((if i = j then (1 : ℝ) else 0) * (x i * x j * x l)) * x u :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
            Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))))
      _ = 0 := hzero_u _
  have h_il : ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
      (if i = l then (1 : ℝ) else 0) * (x i * x j * x l * x u) = 0 := by
    calc _ = ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
          ((if i = l then (1 : ℝ) else 0) * (x i * x j * x l)) * x u :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
            Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))))
      _ = 0 := hzero_u _
  have h_jl : ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
      (if j = l then (1 : ℝ) else 0) * (x i * x j * x l * x u) = 0 := by
    calc _ = ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
          ((if j = l then (1 : ℝ) else 0) * (x i * x j * x l)) * x u :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
            Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))))
      _ = 0 := hzero_u _
  have h_iu : ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
      (if i = u then (1 : ℝ) else 0) * (x i * x j * x l * x u) = 0 := by
    calc _ = ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
          ((if i = u then (1 : ℝ) else 0) * (x i * x j * x u)) * x l :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
            Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))))
      _ = 0 := hzero_l _
  have h_ju : ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
      (if j = u then (1 : ℝ) else 0) * (x i * x j * x l * x u) = 0 := by
    calc _ = ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
          ((if j = u then (1 : ℝ) else 0) * (x i * x j * x u)) * x l :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
            Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))))
      _ = 0 := hzero_l _
  have h_lu : ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
      (if l = u then (1 : ℝ) else 0) * (x i * x j * x l * x u) = 0 := by
    calc _ = ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
          ((if l = u then (1 : ℝ) else 0) * (x j * x l * x u)) * x i :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
            Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))))
      _ = 0 := hzero_i _
  have h_ijl : ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
      (if i = j ∧ j = l then (1 : ℝ) else 0) * (x i * x j * x l * x u) = 0 := by
    calc _ = ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
          ((if i = j ∧ j = l then (1 : ℝ) else 0) * (x i * x j * x l)) * x u :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
            Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))))
      _ = 0 := hzero_u _
  have h_iju : ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
      (if i = j ∧ j = u then (1 : ℝ) else 0) * (x i * x j * x l * x u) = 0 := by
    calc _ = ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
          ((if i = j ∧ j = u then (1 : ℝ) else 0) * (x i * x j * x u)) * x l :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
            Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))))
      _ = 0 := hzero_l _
  have h_ilu : ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
      (if i = l ∧ l = u then (1 : ℝ) else 0) * (x i * x j * x l * x u) = 0 := by
    calc _ = ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
          ((if i = l ∧ l = u then (1 : ℝ) else 0) * (x i * x l * x u)) * x j :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
            Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))))
      _ = 0 := hzero_j _
  have h_jlu : ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
      (if j = l ∧ l = u then (1 : ℝ) else 0) * (x i * x j * x l * x u) = 0 := by
    calc _ = ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
          ((if j = l ∧ l = u then (1 : ℝ) else 0) * (x j * x l * x u)) * x i :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
            Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))))
      _ = 0 := hzero_i _
  have h_pair_sum : ∑ i ∈ V, ∑ j ∈ V, (if i = j then (1 : ℝ) else 0) * (x i * x j) =
      ∑ i ∈ V, (x i) ^ 2 := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have : ∑ j ∈ V, (if i = j then (1 : ℝ) else 0) * (x i * x j) =
        ∑ j ∈ V, if i = j then (x i) ^ 2 else 0 :=
      Finset.sum_congr rfl (fun j _ => by split_ifs with h <;> [subst h; skip] <;> ring)
    rw [this, Finset.sum_ite_eq, ite_eq_left hi]
  have h_ij_lu : ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
      (if i = j ∧ l = u then (1 : ℝ) else 0) * (x i * x j * x l * x u) =
      (∑ i ∈ V, (x i) ^ 2) ^ 2 := by
    calc ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
          (if i = j ∧ l = u then (1 : ℝ) else 0) * (x i * x j * x l * x u)
        = (∑ i ∈ V, ∑ j ∈ V, (if i = j then (1 : ℝ) else 0) * (x i * x j)) *
          (∑ l ∈ V, ∑ u ∈ V, (if l = u then (1 : ℝ) else 0) * (x l * x u)) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
            Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun u _ => ?_))))
          (by_cases h1 : i = j <;> by_cases h2 : l = u <;> simp [h1, h2]); ring
      _ = (∑ i ∈ V, (x i) ^ 2) ^ 2 := by rw [h_pair_sum, sq]
  have h_il_ju : ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
      (if i = l ∧ j = u then (1 : ℝ) else 0) * (x i * x j * x l * x u) =
      (∑ i ∈ V, (x i) ^ 2) ^ 2 := by
    calc ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
          (if i = l ∧ j = u then (1 : ℝ) else 0) * (x i * x j * x l * x u)
        = ∑ i ∈ V, ∑ l ∈ V, ∑ j ∈ V, ∑ u ∈ V,
          (if i = l ∧ j = u then (1 : ℝ) else 0) * (x i * x l * x j * x u) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun j _ =>
            Finset.sum_congr rfl (fun u _ => by ring)))
      _ = (∑ i ∈ V, (x i) ^ 2) ^ 2 := h_ij_lu
  have h_iu_jl : ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
      (if i = u ∧ j = l then (1 : ℝ) else 0) * (x i * x j * x l * x u) =
      (∑ i ∈ V, (x i) ^ 2) ^ 2 := by
    calc ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
          (if i = u ∧ j = l then (1 : ℝ) else 0) * (x i * x j * x l * x u)
        = ∑ i ∈ V, ∑ j ∈ V, ∑ u ∈ V, ∑ l ∈ V,
          (if i = u ∧ j = l then (1 : ℝ) else 0) * (x i * x j * x l * x u) :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
      _ = ∑ i ∈ V, ∑ u ∈ V, ∑ j ∈ V, ∑ l ∈ V,
          (if i = u ∧ j = l then (1 : ℝ) else 0) * (x i * x j * x l * x u) :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = (∑ i ∈ V, ∑ u ∈ V, (if i = u then (1 : ℝ) else 0) * (x i * x u)) *
          (∑ j ∈ V, ∑ l ∈ V, (if j = l then (1 : ℝ) else 0) * (x j * x l)) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun u _ =>
            Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun l _ => ?_))))
          (by_cases h1 : i = u <;> by_cases h2 : j = l <;> simp [h1, h2]); ring
      _ = (∑ i ∈ V, (x i) ^ 2) ^ 2 := by rw [h_pair_sum, sq]
  have h_all4 : ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
      (if i = j ∧ j = l ∧ l = u then (1 : ℝ) else 0) * (x i * x j * x l * x u) =
      ∑ i ∈ V, (x i) ^ 4 := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have h1 : ∀ j ∈ V, ∑ l ∈ V, ∑ u ∈ V,
        (if i = j ∧ j = l ∧ l = u then (1 : ℝ) else 0) * (x i * x j * x l * x u) =
        if i = j then (x i) ^ 4 else 0 := by
      intro j _
      by_cases hij : i = j
      · subst hij
        simp only [true_and, ↓reduceIte]
        have h2 : ∀ l ∈ V, ∑ u ∈ V,
            (if i = l ∧ l = u then (1 : ℝ) else 0) * (x i * x i * x l * x u) =
            if i = l then (x i) ^ 4 else 0 := by
          intro l _
          by_cases hil : i = l
          · subst hil
            simp only [true_and, ↓reduceIte]
            have h3 : ∑ u ∈ V, (if i = u then (1 : ℝ) else 0) * (x i * x i * x i * x u) =
                ∑ u ∈ V, if i = u then (x i) ^ 4 else 0 :=
              Finset.sum_congr rfl (fun u _ => by split_ifs with h <;> [subst h; skip] <;> ring)
            rw [h3, Finset.sum_ite_eq, ite_eq_left hi]
          · simp [hil]
        rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq, ite_eq_left hi]
      · simp [hij]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq, ite_eq_left hi]
  -- Combine all 15 terms
  have hrew : ∀ i ∈ V, ∀ j ∈ V, ∀ l ∈ V, ∀ u ∈ V,
      (((V.powersetCard k).filter (fun S => ({i, j, l, u} : Finset α) ⊆ S)).card : ℝ) *
        (x i * x j * x l * x u) =
      (C * p4) * (x i * x j * x l * x u) +
      (C * (p3 - p4)) * ((if i = j then (1 : ℝ) else 0) * (x i * x j * x l * x u)) +
      (C * (p3 - p4)) * ((if i = l then (1 : ℝ) else 0) * (x i * x j * x l * x u)) +
      (C * (p3 - p4)) * ((if i = u then (1 : ℝ) else 0) * (x i * x j * x l * x u)) +
      (C * (p3 - p4)) * ((if j = l then (1 : ℝ) else 0) * (x i * x j * x l * x u)) +
      (C * (p3 - p4)) * ((if j = u then (1 : ℝ) else 0) * (x i * x j * x l * x u)) +
      (C * (p3 - p4)) * ((if l = u then (1 : ℝ) else 0) * (x i * x j * x l * x u)) +
      (C * (p2 - 2 * p3 + p4)) * ((if i = j ∧ l = u then (1 : ℝ) else 0) * (x i * x j * x l * x u)) +
      (C * (p2 - 2 * p3 + p4)) * ((if i = l ∧ j = u then (1 : ℝ) else 0) * (x i * x j * x l * x u)) +
      (C * (p2 - 2 * p3 + p4)) * ((if i = u ∧ j = l then (1 : ℝ) else 0) * (x i * x j * x l * x u)) +
      (C * (p2 - 3 * p3 + 2 * p4)) * ((if i = j ∧ j = l then (1 : ℝ) else 0) * (x i * x j * x l * x u)) +
      (C * (p2 - 3 * p3 + 2 * p4)) * ((if i = j ∧ j = u then (1 : ℝ) else 0) * (x i * x j * x l * x u)) +
      (C * (p2 - 3 * p3 + 2 * p4)) * ((if i = l ∧ l = u then (1 : ℝ) else 0) * (x i * x j * x l * x u)) +
      (C * (p2 - 3 * p3 + 2 * p4)) * ((if j = l ∧ l = u then (1 : ℝ) else 0) * (x i * x j * x l * x u)) +
      (C * (p1 - 7 * p2 + 12 * p3 - 6 * p4)) *
        ((if i = j ∧ j = l ∧ l = u then (1 : ℝ) else 0) * (x i * x j * x l * x u)) := by
    intro i hi j hj l hl u hu
    rw [hcount i hi j hj l hl u hu, quad_card_mobius i j l u p1 p2 p3 p4]
    ring
  have hpull4 : ∀ (c : ℝ) (g : α → α → α → α → ℝ),
      ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V, c * g i j l u =
      c * ∑ i ∈ V, ∑ j ∈ V, ∑ l ∈ V, ∑ u ∈ V, g i j l u := by
    intro c g
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj =>
    Finset.sum_congr rfl (fun l hl => Finset.sum_congr rfl (fun u hu => hrew i hi j hj l hl u hu))))]
  simp only [Finset.sum_add_distrib]
  rw [hpull4, hpull4, hpull4, hpull4, hpull4, hpull4, hpull4, hpull4, hpull4, hpull4,
      hpull4, hpull4, hpull4, hpull4, hpull4,
      h_1111, h_ij, h_il, h_iu, h_jl, h_ju, h_lu,
      h_ij_lu, h_il_ju, h_iu_jl, h_ijl, h_iju, h_ilu, h_jlu, h_all4]
  have hc4 : p1 - 7 * p2 + 12 * p3 - 6 * p4 = c4Coeff n k := by
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      linarith
    have hn2 : (n : ℝ) - 2 ≠ 0 := by
      have : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
      linarith
    have hn3 : (n : ℝ) - 3 ≠ 0 := by
      have : (3 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 3 < n)
      linarith
    simp only [p1, p2, p3, p4, c4Coeff]
    field_simp [hn0, hn1, hn2, hn3]
    ring
  have hc22 : 3 * (p2 - 2 * p3 + p4) = c22Coeff n k := by
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      linarith
    have hn2 : (n : ℝ) - 2 ≠ 0 := by
      have : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
      linarith
    have hn3 : (n : ℝ) - 3 ≠ 0 := by
      have : (3 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 3 < n)
      linarith
    simp only [p2, p3, p4, c22Coeff]
    field_simp [hn0, hn1, hn2, hn3]
    ring
  calc C * p4 * 0 + C * (p3 - p4) * 0 + C * (p3 - p4) * 0 + C * (p3 - p4) * 0 +
        C * (p3 - p4) * 0 + C * (p3 - p4) * 0 + C * (p3 - p4) * 0 +
        C * (p2 - 2 * p3 + p4) * (∑ i ∈ V, (x i) ^ 2) ^ 2 +
        C * (p2 - 2 * p3 + p4) * (∑ i ∈ V, (x i) ^ 2) ^ 2 +
        C * (p2 - 2 * p3 + p4) * (∑ i ∈ V, (x i) ^ 2) ^ 2 +
        C * (p2 - 3 * p3 + 2 * p4) * 0 + C * (p2 - 3 * p3 + 2 * p4) * 0 +
        C * (p2 - 3 * p3 + 2 * p4) * 0 + C * (p2 - 3 * p3 + 2 * p4) * 0 +
        C * (p1 - 7 * p2 + 12 * p3 - 6 * p4) * (∑ i ∈ V, (x i) ^ 4)
      = C * ((p1 - 7 * p2 + 12 * p3 - 6 * p4) * (∑ i ∈ V, (x i) ^ 4) +
             (3 * (p2 - 2 * p3 + p4)) * (∑ i ∈ V, (x i) ^ 2) ^ 2) := by ring
    _ = C * (c4Coeff n k * (∑ i ∈ V, (x i) ^ 4) +
             c22Coeff n k * (∑ i ∈ V, (x i) ^ 2) ^ 2) := by rw [hc4, hc22]

end MMS10k

end Papers.mms_linear_10k
