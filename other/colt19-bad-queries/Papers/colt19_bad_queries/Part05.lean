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

public import Papers.colt19_bad_queries.Part04

/-!
# Anytime Query Sub-Optimality of Non-Adaptive First-Order Algorithms in Stochastic Least Squares
(Part 5)

Part 5 of 9 of the Lean 4 formalization of Hexagon `2612.01041v1`.
-/

namespace Papers.colt19_bad_queries

@[expose] public section

open scoped BigOperators Matrix
open Filter
namespace SolveAll.NonAdaptiveAlgorithmsQueryBadPoints

/-- Cauchy product identity `cexp (z + w) = cexp z * cexp w` via partial sums. -/
theorem cexp_add (z w : C2) : cexp (z + w) = cexp z * cexp w := by
  have hdiff_norm : ∀ N : ℕ,
      (cexpPartial z N * cexpPartial w N - cexpPartial (z + w) N).norm ≤
        ∑ n ∈ Finset.Ico N (2 * N), (z.norm + w.norm) ^ n / (n.factorial : ℝ) := by
    intro N
    -- Rewrite `cexpPartial (z + w) N` as sum over `{(a, b) | a + b < N}`
    let S := (Finset.range N ×ˢ Finset.range N)
    let Slt := S.filter (fun p : ℕ × ℕ => p.1 + p.2 < N)
    let Sge := S.filter (fun p : ℕ × ℕ => N ≤ p.1 + p.2)
    let term : ℕ × ℕ → C2 := fun p =>
      ((1 / (p.1.factorial : ℝ)) • z ^ p.1) * ((1 / (p.2.factorial : ℝ)) • w ^ p.2)
    have hprod_eq : cexpPartial z N * cexpPartial w N = ∑ p ∈ S, term p := by
      unfold cexpPartial S term
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
    have hsum_eq : cexpPartial (z + w) N = ∑ p ∈ Slt, term p := by
      unfold cexpPartial
      simp_rw [cexp_binom]
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun (p : Σ _ : ℕ, ℕ) _ => (p.2, p.1 - p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨h1, h2⟩
        have hp1 : p.1 < N := Finset.mem_range.mp h1
        have hp2 : p.2 ≤ p.1 := Nat.le_of_lt_succ (Finset.mem_range.mp h2)
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr (by omega)⟩, by omega⟩
      · intro p₁ hp₁ p₂ hp₂ h
        have h1 : p₁.2 ≤ p₁.1 := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_sigma.mp hp₁).2)
        have h2 : p₂.2 ≤ p₂.1 := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_sigma.mp hp₂).2)
        have hfst : p₁.2 = p₂.2 := congrArg Prod.fst h
        have hsnd : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congrArg Prod.snd h
        have heq1 : p₁.1 = p₂.1 := by omega
        cases p₁; cases p₂; simp only at heq1 hfst; subst heq1; subst hfst; rfl
      · intro q hq
        rcases Finset.mem_filter.mp hq with ⟨_, hlt⟩
        refine ⟨⟨q.1 + q.2, q.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hlt,
          Finset.mem_range.mpr (by dsimp only; omega)⟩, by simp⟩
      · intro p _; rfl
    have hsplit : ∑ p ∈ S, term p = (∑ p ∈ Slt, term p) + ∑ p ∈ Sge, term p := by
      have hdisj : Disjoint Slt Sge := Finset.disjoint_filter.mpr fun p _ h1 h2 => by omega
      have hunion : Slt ∪ Sge = S := by
        ext p; simp only [Slt, Sge, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases hlt : p.1 + p.2 < N
          · exact Or.inl ⟨h, hlt⟩
          · exact Or.inr ⟨h, not_lt.mp hlt⟩
      rw [← hunion, Finset.sum_union hdisj]
    have hdiff_eq : cexpPartial z N * cexpPartial w N - cexpPartial (z + w) N = ∑ p ∈ Sge,
      term p := by
      rw [hprod_eq, hsum_eq, hsplit]; abel
    rw [hdiff_eq]
    have hnorm_sum : (∑ p ∈ Sge, term p).norm ≤
        ∑ p ∈ Sge, (z.norm ^ p.1 / (p.1.factorial : ℝ)) * (w.norm ^ p.2 / (p.2.factorial : ℝ)) := by
      refine le_trans (C2.norm_sum_le _ _) (Finset.sum_le_sum fun p _ => ?_)
      simp only [term, C2.norm_mul, C2.norm_smul, C2.norm_pow,
        abs_of_pos (show (0 : ℝ) < 1 / (p.1.factorial : ℝ) by positivity),
        abs_of_pos (show (0 : ℝ) < 1 / (p.2.factorial : ℝ) by positivity)]
      ring_nf; rfl
    -- Bound by `∑ n ∈ Ico N (2 * N), (‖z‖ + ‖w‖)^n / n!`
    have hreal_binom : ∀ n : ℕ,
        (z.norm + w.norm) ^ n / (n.factorial : ℝ) =
          ∑ k ∈ Finset.range (n + 1),
            (z.norm ^ k / (k.factorial : ℝ)) * (w.norm ^ (n - k) / ((n - k).factorial : ℝ)) := by
      intro n
      have hcb := congrArg C2.re (cexp_binom (C2.ofReal z.norm) (C2.ofReal w.norm) n)
      have hpow : ∀ (x : ℝ) (m : ℕ), (C2.ofReal x) ^ m = C2.ofReal (x ^ m) := by
        intro x m; induction m with
        | zero => ext <;> simp [C2.ofReal]
        | succ m ih => rw [pow_succ, pow_succ, ih, C2.ofReal_mul]
      rw [← C2.ofReal_add, hpow, C2.smul_re, C2.ofReal_re, C2.sum_re] at hcb
      rw [show (z.norm + w.norm) ^ n / (n.factorial : ℝ) =
        1 / (n.factorial : ℝ) * (z.norm + w.norm) ^ n by ring,
        hcb]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [hpow]; ring
    simp_rw [hreal_binom]
    rw [Finset.sum_sigma']
    refine le_trans hnorm_sum ?_
    have hsub_inj : ∑ p ∈ Sge,
          (z.norm ^ p.1 / (p.1.factorial : ℝ)) * (w.norm ^ p.2 / (p.2.factorial : ℝ)) ≤
        ∑ q ∈ (Finset.Ico N (2 * N)).sigma (fun n => Finset.range (n + 1)),
          (z.norm ^ q.2 / (q.2.factorial : ℝ)) *
            (w.norm ^ (q.1 - q.2) / ((q.1 - q.2).factorial : ℝ)) := by
      let f : ℕ × ℕ → Σ _ : ℕ, ℕ := fun p => ⟨p.1 + p.2, p.1⟩
      have hmaps : ∀ p ∈ Sge, f p ∈ (Finset.Ico N (2 * N)).sigma (fun n => Finset.range (n + 1)) :=
        by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hprod, hge⟩
        rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
        have hp1 : p.1 < N := Finset.mem_range.mp h1
        have hp2 : p.2 < N := Finset.mem_range.mp h2
        exact Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr ⟨hge, by dsimp only [f]; omega⟩,
          Finset.mem_range.mpr (by dsimp only [f]; omega)⟩
      have hinj : ∀ p₁ ∈ Sge, ∀ p₂ ∈ Sge, f p₁ = f p₂ → p₁ = p₂ := by
        intro p₁ _ p₂ _ h
        have hpair : p₁.1 + p₁.2 = p₂.1 + p₂.2 ∧ p₁.1 = p₂.1 := by simpa [f] using h
        ext <;> omega
      have himg : ∑ p ∈ Sge,
            (z.norm ^ p.1 / (p.1.factorial : ℝ)) * (w.norm ^ p.2 / (p.2.factorial : ℝ)) =
          ∑ q ∈ Sge.image f,
            (z.norm ^ q.2 / (q.2.factorial : ℝ)) *
              (w.norm ^ (q.1 - q.2) / ((q.1 - q.2).factorial : ℝ)) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun p _ => by simp [f]
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) ?_
      intro q _ _
      exact mul_nonneg (div_nonneg (pow_nonneg (C2.norm_nonneg z) _) (Nat.cast_nonneg _))
        (div_nonneg (pow_nonneg (C2.norm_nonneg w) _) (Nat.cast_nonneg _))
    exact hsub_inj
  -- Send `N → ∞`: tail `∑ n ∈ Ico N (2*N) → 0`
  have htail_zero : Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.Ico N (2 * N), (z.norm + w.norm) ^ n / (n.factorial : ℝ)) atTop (nhds 0) := by
    have hs :=
      (summable_pow_div_fact
      (add_nonneg (C2.norm_nonneg z) (C2.norm_nonneg w))).hasSum.tendsto_sum_nat
    have hs2 : Tendsto (fun N : ℕ =>
        ∑ n ∈ Finset.range (2 * N), (z.norm + w.norm) ^ n / (n.factorial : ℝ)) atTop
        (nhds (∑' n : ℕ, (z.norm + w.norm) ^ n / (n.factorial : ℝ))) :=
      hs.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)
    have hdiff := hs2.sub hs
    simp only [sub_self] at hdiff
    refine hdiff.congr fun N => ?_
    have hsplit := Finset.sum_range_add_sum_Ico
      (fun n => (z.norm + w.norm) ^ n / (n.factorial : ℝ)) (show N ≤ 2 * N by omega)
    linarith
  have hre_diff : Tendsto (fun N => (cexpPartial z N * cexpPartial w N - cexpPartial (z + w) N).re)
      atTop (nhds 0) := by
    refine squeeze_zero_norm (fun N => ?_) htail_zero
    rw [Real.norm_eq_abs]
    exact le_trans (C2.abs_re_le_norm _) (hdiff_norm N)
  have him_diff : Tendsto (fun N => (cexpPartial z N * cexpPartial w N - cexpPartial (z + w) N).im)
      atTop (nhds 0) := by
    refine squeeze_zero_norm (fun N => ?_) htail_zero
    rw [Real.norm_eq_abs]
    exact le_trans (C2.abs_im_le_norm _) (hdiff_norm N)
  have hre_lim : Tendsto (fun N => (cexpPartial z N * cexpPartial w N - cexpPartial (z + w) N).re)
      atTop (nhds ((cexp z * cexp w).re - (cexp (z + w)).re)) := by
    simp only [C2.sub_re, C2.mul_re]
    exact (((tendsto_cexpPartial_re z).mul (tendsto_cexpPartial_re w)).sub
      ((tendsto_cexpPartial_im z).mul (tendsto_cexpPartial_im w))).sub (tendsto_cexpPartial_re (z +
        w))
  have him_lim : Tendsto (fun N => (cexpPartial z N * cexpPartial w N - cexpPartial (z + w) N).im)
      atTop (nhds ((cexp z * cexp w).im - (cexp (z + w)).im)) := by
    simp only [C2.sub_im, C2.mul_im]
    exact (((tendsto_cexpPartial_re z).mul (tendsto_cexpPartial_im w)).add
      ((tendsto_cexpPartial_im z).mul (tendsto_cexpPartial_re w))).sub (tendsto_cexpPartial_im (z +
        w))
  have hre_eq := tendsto_nhds_unique hre_lim hre_diff
  have him_eq := tendsto_nhds_unique him_lim him_diff
  ext <;> linarith

lemma rexp_add (x y : ℝ) : rexp (x + y) = rexp x * rexp y := by
  have h := congrArg C2.re (cexp_add (C2.ofReal x) (C2.ofReal y))
  rw [← C2.ofReal_add, cexp_ofReal, cexp_ofReal, cexp_ofReal, ← C2.ofReal_mul] at h
  simpa using h

lemma rexp_ge_one_add_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 1 + x ≤ rexp x := by
  have hle := (summable_pow_div_fact hx).sum_le_tsum (Finset.range 2) (fun n _ => by positivity)
  simpa [rexp, Finset.sum_range_succ] using hle

lemma rexp_pos (x : ℝ) : 0 < rexp x := by
  by_cases hx : 0 ≤ x
  · linarith [rexp_ge_one_add_of_nonneg hx]
  · have hpos : 0 < rexp (-x) := by linarith [rexp_ge_one_add_of_nonneg (show 0 ≤ -x by linarith)]
    have hmul : rexp x * rexp (-x) = 1 := by rw [← rexp_add, add_neg_cancel, rexp_zero]
    nlinarith

lemma rexp_neg (x : ℝ) : rexp (-x) = (rexp x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← rexp_add, neg_add_cancel, rexp_zero])

lemma rexp_strictMono : StrictMono rexp := by
  intro x y hxy
  have h1 : 1 + (y - x) ≤ rexp (y - x) := rexp_ge_one_add_of_nonneg (by linarith)
  have h2 : rexp y = rexp x * rexp (y - x) := by rw [← rexp_add, add_sub_cancel]
  have hx : 0 < rexp x := rexp_pos x
  nlinarith

lemma rexp_ge_one_add (x : ℝ) : 1 + x ≤ rexp x := by
  by_cases hx0 : 0 ≤ x
  · exact rexp_ge_one_add_of_nonneg hx0
  · by_cases hx1 : x ≤ -1
    · linarith [rexp_pos x]
    · -- `-1 < x < 0`: let `t = -x ∈ (0, 1)`, show `(1 - t) * rexp t ≤ 1` via telescoping
      let t : ℝ := -x
      have ht0 : 0 < t := by linarith
      have ht1 : t < 1 := by linarith
      have hpart : ∀ N : ℕ, 2 ≤ N →
        (1 - t) * ∑ n ∈ Finset.range N, t ^ n / (n.factorial : ℝ) ≤ 1 := by
        intro N hN
        have hstep : (1 - t) * ∑ n ∈ Finset.range N, t ^ n / (n.factorial : ℝ) =
            1 - t ^ N / ((N - 1).factorial : ℝ) -
              ∑ n ∈ Finset.Ico 2 N, (((n : ℝ) - 1) / (n.factorial : ℝ)) * t ^ n := by
          induction N, hN using Nat.le_induction with
          | base => simp [Finset.sum_range_succ]; ring
          | succ m hm ih =>
              rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_Ico_succ_top hm]
              have hm1 : 1 ≤ m := by omega
              have hfac : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
                have hmeq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm1).symm
                conv_lhs => rw [hmeq, Nat.factorial_succ]
                rw [Nat.cast_mul, ← hmeq]
              have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
              have hfm1 : ((m - 1).factorial : ℝ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - 1))
              rw [Nat.add_sub_cancel, pow_succ, hfac]
              field_simp [hfm1, show (m : ℝ) ≠ 0 by positivity]
              ring
        rw [hstep]
        have h1 : 0 ≤ t ^ N / ((N - 1).factorial : ℝ) := by positivity
        have h2 : 0 ≤ ∑ n ∈ Finset.Ico 2 N, (((n : ℝ) - 1) / (n.factorial : ℝ)) * t ^ n := by
          refine Finset.sum_nonneg fun n hn => ?_
          have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
          exact mul_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _)) (pow_nonneg ht0.le n)
        linarith
      have hlim : Tendsto (fun N => (1 - t) * ∑ n ∈ Finset.range N, t ^ n / (n.factorial : ℝ))
          atTop (nhds ((1 - t) * rexp t)) :=
        ((summable_pow_div_fact ht0.le).hasSum.tendsto_sum_nat).const_mul (1 - t)
      have hle1 : (1 - t) * rexp t ≤ 1 :=
        le_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨2, hpart⟩)
      have hmul : rexp x * rexp t = 1 := by rw [← rexp_add]; simp [t, rexp_zero]
      have hpt : 0 < rexp t := rexp_pos t
      nlinarith [show 1 - t = 1 + x by dsimp only [t]; ring]

lemma cNorm_cexp (z : C2) : (cexp z).norm = rexp z.re := by
  have hz : z = C2.ofReal z.re + ⟨0, z.im⟩ := by ext <;> simp [C2.ofReal]
  have him_norm : (cexp ⟨0, z.im⟩).norm = 1 := by
    have hconj : (⟨0, z.im⟩ : C2).conj = ⟨0, -z.im⟩ := by ext <;> simp
    have hsq : (cexp ⟨0, z.im⟩).normSq = 1 := by
      rw [← C2.mul_conj_re, cexp_conj, hconj, ← cexp_add]
      have h0 : (⟨0, z.im⟩ : C2) + ⟨0, -z.im⟩ = 0 := by ext <;> simp
      rw [h0, cexp_zero]; rfl
    simp [C2.norm, hsq]
  conv_lhs => rw [hz, cexp_add, cexp_ofReal, C2.norm_mul, C2.norm_ofReal, him_norm, mul_one,
    abs_of_pos (rexp_pos z.re)]

/-- Tail bound `‖cexp w - 1‖ ≤ ‖w‖ * rexp 1` for `‖w‖ ≤ 1`. -/
lemma cNorm_cexp_sub_one_le {w : C2} (hw : w.norm ≤ 1) :
    (cexp w - 1).norm ≤ w.norm * rexp 1 := by
  have hpart : ∀ N : ℕ, 1 ≤ N → (cexpPartial w N - 1).norm ≤ w.norm * rexp 1 := by
    intro N hN
    have h1 : cexpPartial w N - 1 = ∑ n ∈ Finset.Ico 1 N, (1 / (n.factorial : ℝ)) • (w ^ n) := by
      unfold cexpPartial
      have hsplit := Finset.sum_range_add_sum_Ico (fun n => (1 / (n.factorial : ℝ)) • (w ^ n)) hN
      simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero,
        one_smul] at hsplit
      rw [← hsplit]; abel
    rw [h1]
    have h2 : (∑ n ∈ Finset.Ico 1 N, (1 / (n.factorial : ℝ)) • (w ^ n)).norm ≤
        ∑ n ∈ Finset.Ico 1 N, w.norm ^ n / (n.factorial : ℝ) := by
      refine le_trans (C2.norm_sum_le _ _) (Finset.sum_le_sum fun n _ => ?_)
      rw [C2.norm_smul, C2.norm_pow, abs_of_pos (by positivity : (0 : ℝ) < 1 / (n.factorial : ℝ))]
      ring_nf; rfl
    have h3 : ∑ n ∈ Finset.Ico 1 N, w.norm ^ n / (n.factorial : ℝ) ≤
        w.norm * ∑ n ∈ Finset.Ico 1 N, (1 : ℝ) ^ n / (n.factorial : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
      have hpow : w.norm ^ n ≤ w.norm := by
        have hneq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn1).symm
        conv_lhs => rw [hneq, pow_succ']
        calc w.norm * w.norm ^ (n - 1) ≤ w.norm * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ (C2.norm_nonneg w) hw) (C2.norm_nonneg w)
          _ = w.norm := mul_one _
      have hdiv := div_le_div_of_nonneg_right hpow (Nat.cast_nonneg n.factorial)
      simpa [one_pow, one_div, div_eq_mul_inv] using hdiv
    have h4 : ∑ n ∈ Finset.Ico 1 N, (1 : ℝ) ^ n / (n.factorial : ℝ) ≤ rexp 1 :=
      (summable_pow_div_fact zero_le_one).sum_le_tsum (Finset.Ico 1 N) (fun n _ => by positivity)
    exact le_trans h2 (le_trans h3 (mul_le_mul_of_nonneg_left h4 (C2.norm_nonneg w)))
  -- Pass `N → ∞`
  have hlim : Tendsto (fun N => (cexpPartial w N - 1).norm) atTop (nhds (cexp w - 1).norm) := by
    unfold C2.norm C2.normSq
    refine Real.continuous_sqrt.continuousAt.tendsto.comp ?_
    simp only [C2.sub_re, C2.sub_im, C2.one_re, C2.one_im, sub_zero]
    exact (((tendsto_cexpPartial_re w).sub tendsto_const_nhds).pow 2).add
      ((tendsto_cexpPartial_im w).pow 2)
  exact le_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨1, hpart⟩)

/-- Cubic Taylor bound: `‖cexp w - (1 + w + (1/2) w²)‖ ≤ ‖w‖³` for `‖w‖ ≤ 1/2`. -/
lemma cNorm_cexp_sub_quad_le {w : C2} (hw : w.norm ≤ 1 / 2) :
    (cexp w - (1 + w + (1 / 2 : ℝ) • (w * w))).norm ≤ w.norm ^ 3 := by
  have hpart : ∀ N : ℕ, 3 ≤ N →
      (cexpPartial w N - (1 + w + (1 / 2 : ℝ) • (w * w))).norm ≤ w.norm ^ 3 := by
    intro N hN
    have h1 : cexpPartial w N - (1 + w + (1 / 2 : ℝ) • (w * w)) =
        ∑ n ∈ Finset.Ico 3 N, (1 / (n.factorial : ℝ)) • (w ^ n) := by
      unfold cexpPartial
      have hsplit := Finset.sum_range_add_sum_Ico (fun n => (1 / (n.factorial : ℝ)) • (w ^ n)) hN
      have hr3 : ∑ n ∈ Finset.range 3, (1 / (n.factorial : ℝ)) • (w ^ n) =
          1 + w + (1 / 2 : ℝ) • (w * w) := by
        simp [Finset.sum_range_succ, Nat.factorial, pow_two]
      rw [hr3] at hsplit
      rw [← hsplit]; abel
    rw [h1]
    have h2 : (∑ n ∈ Finset.Ico 3 N, (1 / (n.factorial : ℝ)) • (w ^ n)).norm ≤
        ∑ n ∈ Finset.Ico 3 N, w.norm ^ n / (n.factorial : ℝ) := by
      refine le_trans (C2.norm_sum_le _ _) (Finset.sum_le_sum fun n _ => ?_)
      rw [C2.norm_smul, C2.norm_pow, abs_of_pos (by positivity : (0 : ℝ) < 1 / (n.factorial : ℝ))]
      ring_nf; rfl
    have hgeom : ∑ k ∈ Finset.range (N - 3), (1 / 2 : ℝ) ^ k ≤ 2 := by
      have h := one_sub_mul_geom_sum (1 / 2 : ℝ) (N - 3)
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ (N - 3) := by positivity
      linarith
    have hfac6 : ∑ n ∈ Finset.Ico 3 N, w.norm ^ n / (n.factorial : ℝ) ≤
        (w.norm ^ 3 / 6) * ∑ k ∈ Finset.range (N - 3), (1 / 2 : ℝ) ^ k := by
      have hshift : ∑ n ∈ Finset.Ico 3 N, w.norm ^ n / (n.factorial : ℝ) =
          ∑ k ∈ Finset.range (N - 3), w.norm ^ (k + 3) / ((k + 3).factorial : ℝ) := by
        refine Finset.sum_bij (fun n _ => n - 3) ?_ ?_ ?_ ?_
        · intro n hn; exact Finset.mem_range.mpr (by
            have := Finset.mem_Ico.mp hn; omega)
        · intro n₁ hn₁ n₂ hn₂ h
          have h1 := Finset.mem_Ico.mp hn₁; have h2 := Finset.mem_Ico.mp hn₂; omega
        · intro k hk
          refine ⟨k + 3, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩,
            ?_⟩
          omega
        · intro n hn
          have h1 := Finset.mem_Ico.mp hn
          rw [Nat.sub_add_cancel h1.1]
      rw [hshift, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hfac6_le : (6 : ℝ) ≤ ((k + 3).factorial : ℝ) := by
        have hnat : 6 ≤ (k + 3).factorial := by
          have := Nat.factorial_le (show 3 ≤ k + 3 by omega)
          simpa [Nat.factorial] using this
        exact_mod_cast hnat
      have hpow : w.norm ^ (k + 3) ≤ w.norm ^ 3 * (1 / 2 : ℝ) ^ k := by
        rw [pow_add, mul_comm (w.norm ^ k)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (C2.norm_nonneg w) hw k)
          (pow_nonneg (C2.norm_nonneg w) 3)
      calc
        w.norm ^ (k + 3) / ((k + 3).factorial : ℝ)
          ≤ w.norm ^ (k + 3) / 6 := div_le_div_of_nonneg_left (pow_nonneg (C2.norm_nonneg w) _) (by
            norm_num) hfac6_le
        _ ≤ (w.norm ^ 3 * (1 / 2 : ℝ) ^ k) / 6 := div_le_div_of_nonneg_right hpow (by norm_num)
        _ = w.norm ^ 3 / 6 * (1 / 2 : ℝ) ^ k := by ring
    have hfinal : (w.norm ^ 3 / 6) * ∑ k ∈ Finset.range (N - 3), (1 / 2 : ℝ) ^ k ≤ w.norm ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left hgeom
        (div_nonneg (pow_nonneg (C2.norm_nonneg w) 3) (by norm_num : (0 : ℝ) ≤ 6))
      linarith [pow_nonneg (C2.norm_nonneg w) 3]
    exact le_trans h2 (le_trans hfac6 hfinal)
  have hlim : Tendsto (fun N => (cexpPartial w N - (1 + w + (1 / 2 : ℝ) • (w * w))).norm)
      atTop (nhds (cexp w - (1 + w + (1 / 2 : ℝ) • (w * w))).norm) := by
    unfold C2.norm C2.normSq
    refine Real.continuous_sqrt.continuousAt.tendsto.comp ?_
    simp only [C2.sub_re, C2.sub_im]
    exact (((tendsto_cexpPartial_re w).sub tendsto_const_nhds).pow 2).add
      (((tendsto_cexpPartial_im w).sub tendsto_const_nhds).pow 2)
  exact le_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨3, hpart⟩)

lemma continuous_rexp : Continuous rexp := by
  rw [Metric.continuous_iff]
  intro x ε hε
  let δ : ℝ := min 1 (ε / (2 * rexp x * rexp 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity [rexp_pos x, rexp_pos 1]))
  refine ⟨δ, hδ, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hdiff : rexp y - rexp x = rexp x * (rexp (y - x) - 1) := by
    rw [mul_sub, mul_one, ← rexp_add, add_sub_cancel]
  rw [hdiff, abs_mul, abs_of_pos (rexp_pos x)]
  have hnorm_le : (C2.ofReal (y - x)).norm ≤ 1 := by
    rw [C2.norm_ofReal]; exact le_trans hy.le (min_le_left _ _)
  have hbound := cNorm_cexp_sub_one_le hnorm_le
  rw [cexp_ofReal, C2.norm_ofReal] at hbound
  have hsub : (C2.ofReal (rexp (y - x)) - 1).norm = |rexp (y - x) - 1| := by
    have : C2.ofReal (rexp (y - x)) - 1 = C2.ofReal (rexp (y - x) - 1) := by
      ext <;> simp [C2.ofReal]
    rw [this, C2.norm_ofReal]
  rw [hsub] at hbound
  have hlt : |y - x| < ε / (2 * rexp x * rexp 1) := lt_of_lt_of_le hy (min_le_right _ _)
  have hmul : rexp x * |rexp (y - x) - 1| ≤ rexp x * (|y - x| * rexp 1) :=
    mul_le_mul_of_nonneg_left hbound (rexp_pos x).le
  have hlt2 : rexp x * (|y - x| * rexp 1) < ε / 2 := by
    have hpos : 0 < rexp x * rexp 1 := mul_pos (rexp_pos x) (rexp_pos 1)
    have h1 : |y - x| * (2 * rexp x * rexp 1) < ε := (lt_div_iff₀ (by linarith)).mp hlt
    linarith
  linarith

lemma continuous_cexp_re : Continuous (fun p : ℝ × ℝ => (cexp ⟨p.1, p.2⟩).re) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  let M : ℝ := rexp p.1 * rexp 1
  have hM : 0 < M := mul_pos (rexp_pos p.1) (rexp_pos 1)
  let δ : ℝ := min (1 / 2) (ε / (4 * M))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨δ, hδ, fun q hq => ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hq
  let u : C2 := ⟨q.1 - p.1, q.2 - p.2⟩
  have hu_le : u.norm ≤ |q.1 - p.1| + |q.2 - p.2| := C2.norm_le_abs_re_add_abs_im u
  have hu_lt : u.norm < 2 * δ := by linarith [hq.1, hq.2]
  have hu1 : u.norm ≤ 1 := by linarith [min_le_left (1 / 2) (ε / (4 * M))]
  have hdiff : cexp ⟨q.1, q.2⟩ - cexp ⟨p.1, p.2⟩ = cexp ⟨p.1, p.2⟩ * (cexp u - 1) := by
    have hq_eq : (⟨q.1, q.2⟩ : C2) = ⟨p.1, p.2⟩ + u := by ext <;> simp [u]
    rw [hq_eq, cexp_add]; ring
  rw [Real.dist_eq, ← C2.sub_re]
  calc
    |(cexp ⟨q.1, q.2⟩ - cexp ⟨p.1, p.2⟩).re|
      ≤ (cexp ⟨q.1, q.2⟩ - cexp ⟨p.1, p.2⟩).norm := C2.abs_re_le_norm _
    _ = (cexp ⟨p.1, p.2⟩).norm * (cexp u - 1).norm := by rw [hdiff, C2.norm_mul]
    _ ≤ rexp p.1 * (u.norm * rexp 1) := by
        rw [cNorm_cexp];
          exact mul_le_mul_of_nonneg_left (cNorm_cexp_sub_one_le hu1) (rexp_pos p.1).le
    _ = M * u.norm := by simp [M]; ring
    _ < M * (2 * δ) := mul_lt_mul_of_pos_left hu_lt hM
    _ ≤ M * (2 * (ε / (4 * M))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two) hM.le
    _ = ε / 2 := by field_simp [hM.ne']; ring
    _ < ε := by linarith

lemma continuous_cexp_im : Continuous (fun p : ℝ × ℝ => (cexp ⟨p.1, p.2⟩).im) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  let M : ℝ := rexp p.1 * rexp 1
  have hM : 0 < M := mul_pos (rexp_pos p.1) (rexp_pos 1)
  let δ : ℝ := min (1 / 2) (ε / (4 * M))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨δ, hδ, fun q hq => ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hq
  let u : C2 := ⟨q.1 - p.1, q.2 - p.2⟩
  have hu_le : u.norm ≤ |q.1 - p.1| + |q.2 - p.2| := C2.norm_le_abs_re_add_abs_im u
  have hu_lt : u.norm < 2 * δ := by linarith [hq.1, hq.2]
  have hu1 : u.norm ≤ 1 := by linarith [min_le_left (1 / 2) (ε / (4 * M))]
  have hdiff : cexp ⟨q.1, q.2⟩ - cexp ⟨p.1, p.2⟩ = cexp ⟨p.1, p.2⟩ * (cexp u - 1) := by
    have hq_eq : (⟨q.1, q.2⟩ : C2) = ⟨p.1, p.2⟩ + u := by ext <;> simp [u]
    rw [hq_eq, cexp_add]; ring
  rw [Real.dist_eq, ← C2.sub_im]
  calc
    |(cexp ⟨q.1, q.2⟩ - cexp ⟨p.1, p.2⟩).im|
      ≤ (cexp ⟨q.1, q.2⟩ - cexp ⟨p.1, p.2⟩).norm := C2.abs_im_le_norm _
    _ = (cexp ⟨p.1, p.2⟩).norm * (cexp u - 1).norm := by rw [hdiff, C2.norm_mul]
    _ ≤ rexp p.1 * (u.norm * rexp 1) := by
        rw [cNorm_cexp];
          exact mul_le_mul_of_nonneg_left (cNorm_cexp_sub_one_le hu1) (rexp_pos p.1).le
    _ = M * u.norm := by simp [M]; ring
    _ < M * (2 * δ) := mul_lt_mul_of_pos_left hu_lt hM
    _ ≤ M * (2 * (ε / (4 * M))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two) hM.le
    _ = ε / 2 := by field_simp [hM.ne']; ring
    _ < ε := by linarith

/-- Existence of real logarithm via Intermediate Value Theorem for `rexp`. -/
lemma exists_rexp_eq {r : ℝ} (hr : 0 < r) : ∃ x : ℝ, rexp x = r := by
  let M : ℝ := max r r⁻¹
  have hM : 0 < M := lt_of_lt_of_le hr (le_max_left _ _)
  have hlo : rexp (-M) ≤ r := by
    rw [rexp_neg]
    have h1 : r⁻¹ ≤ rexp M := le_trans (le_max_right r r⁻¹)
      (by linarith [rexp_ge_one_add_of_nonneg hM.le])
    have hinv := inv_anti₀ (inv_pos.mpr hr) h1
    rwa [inv_inv] at hinv
  have hhi : r ≤ rexp M := le_trans (le_max_left r r⁻¹)
    (by linarith [rexp_ge_one_add_of_nonneg hM.le])
  have hivt := intermediate_value_Icc (show -M ≤ M by linarith) continuous_rexp.continuousOn
  rcases hivt ⟨hlo, hhi⟩ with ⟨x, _, hx⟩
  exact ⟨x, hx⟩

/-- Self-contained natural logarithm `rlog r` for `r > 0`. -/
noncomputable def rlog (r : ℝ) : ℝ :=
  if hr : 0 < r then Classical.choose (exists_rexp_eq hr) else 0

lemma rexp_rlog {r : ℝ} (hr : 0 < r) : rexp (rlog r) = r := by
  simp only [rlog, hr, ↓reduceDIte]
  exact Classical.choose_spec (exists_rexp_eq hr)

lemma rlog_rexp (x : ℝ) : rlog (rexp x) = x :=
  rexp_strictMono.injective (rexp_rlog (rexp_pos x))

lemma rlog_one : rlog 1 = 0 := by rw [← rexp_zero, rlog_rexp]

lemma rlog_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : rlog (x * y) = rlog x + rlog y := by
  apply rexp_strictMono.injective
  rw [rexp_rlog (mul_pos hx hy), rexp_add, rexp_rlog hx, rexp_rlog hy]

lemma rlog_inv {x : ℝ} (hx : 0 < x) : rlog x⁻¹ = -rlog x := by
  apply rexp_strictMono.injective
  rw [rexp_rlog (inv_pos.mpr hx), rexp_neg, rexp_rlog hx]

lemma rlog_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : rlog (x / y) = rlog x - rlog y := by
  rw [div_eq_mul_inv, rlog_mul hx (inv_pos.mpr hy), rlog_inv hy, sub_eq_add_neg]

lemma rlog_le_sub_one {r : ℝ} (hr : 0 < r) : rlog r ≤ r - 1 := by
  have h := rexp_ge_one_add (rlog r)
  rw [rexp_rlog hr] at h
  linarith

lemma one_sub_inv_le_rlog {r : ℝ} (hr : 0 < r) : 1 - r⁻¹ ≤ rlog r := by
  have h := rlog_le_sub_one (inv_pos.mpr hr)
  rw [rlog_inv hr] at h
  linarith

/-- Self-contained real power `rpowa r y = rexp (y * rlog r)` for positive bases `r > 0`. -/
noncomputable def rpowa (r y : ℝ) : ℝ := rexp (y * rlog r)

/-- Self-contained complex power `cpowa r s = cexp (rlog r • s)` for positive bases `r > 0`. -/
noncomputable def cpowa (r : ℝ) (s : C2) : C2 := cexp (rlog r • s)

lemma rpowa_pos (r y : ℝ) : 0 < rpowa r y := rexp_pos _
lemma rpowa_one_exp {r : ℝ} (hr : 0 < r) : rpowa r 1 = r := by simp [rpowa, rexp_rlog hr]
lemma rpowa_zero_exp (r : ℝ) : rpowa r 0 = 1 := by simp [rpowa, rexp_zero]

lemma rpowa_add (r x y : ℝ) : rpowa r (x + y) = rpowa r x * rpowa r y := by
  unfold rpowa; rw [add_mul, rexp_add]

lemma rpowa_mul_base {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (p : ℝ) :
    rpowa (x * y) p = rpowa x p * rpowa y p := by
  unfold rpowa; rw [rlog_mul hx hy, mul_add, rexp_add]

lemma rpowa_mul_exp (r x y : ℝ) : rpowa (rpowa r x) y = rpowa r (x * y) := by
  unfold rpowa; rw [rlog_rexp]; congr 1; ring

lemma rpowa_le_rpowa {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) {p : ℝ} (hp : 0 ≤ p) :
    rpowa x p ≤ rpowa y p := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hlog : rlog x ≤ rlog y := by
    by_contra hlt; push Not at hlt
    have := rexp_strictMono hlt
    rw [rexp_rlog hx, rexp_rlog hy] at this
    linarith
  unfold rpowa
  exact rexp_strictMono.monotone (mul_le_mul_of_nonneg_left hlog hp)

lemma rpowa_half {r : ℝ} (hr : 0 < r) : rpowa r (1 / 2) = Real.sqrt r := by
  have hsq : (rpowa r (1 / 2)) ^ 2 = r := by
    rw [sq, ← rpowa_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, rpowa_one_exp hr]
  conv_rhs => rw [← hsq]
  rw [Real.sqrt_sq (rpowa_pos r _).le]

lemma cNorm_cpowa (r : ℝ) (s : C2) : (cpowa r s).norm = rpowa r s.re := by
  unfold cpowa rpowa
  rw [cNorm_cexp, C2.smul_re, mul_comm]

lemma cpowa_mul_base {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : C2) :
    cpowa (x * y) s = cpowa x s * cpowa y s := by
  unfold cpowa
  rw [rlog_mul hx hy, add_smul, cexp_add]

lemma cpowa_half {r : ℝ} (hr : 0 < r) : cpowa r ⟨1 / 2, 0⟩ = C2.ofReal (Real.sqrt r) := by
  unfold cpowa
  have hsmul : rlog r • (⟨1 / 2, 0⟩ : C2) = C2.ofReal ((1 / 2) * rlog r) := by
    ext <;> simp [C2.ofReal, mul_comm]
  rw [hsmul, cexp_ofReal]
  exact congrArg C2.ofReal (rpowa_half hr)

/-- Elementary 5-line telescoping step (ZERO calculus!):
for `n ≥ 2` and `σ > 0`, `n^(-1 - 2σ) ≤ ((n-1)^(-2σ) - n^(-2σ)) / (2σ)`. -/
lemma rpowa_step_le_diff {n : ℕ} (hn : 2 ≤ n) {σ : ℝ} (hσ : 0 < σ) :
    rpowa (n : ℝ) (-1 - 2 * σ) ≤
      (rpowa ((n - 1 : ℕ) : ℝ) (-2 * σ) - rpowa (n : ℝ) (-2 * σ)) / (2 * σ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have h1 : rlog (1 + 2 * σ / (n : ℝ)) ≤ 2 * σ / (n : ℝ) := by
    have := rlog_le_sub_one (show 0 < 1 + 2 * σ / (n : ℝ) by positivity)
    linarith
  have h2 : 1 / (n : ℝ) ≤ rlog ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
    have h := one_sub_inv_le_rlog (div_pos hn_pos hnm1_pos)
    have hinv : 1 - ((n : ℝ) / ((n - 1 : ℕ) : ℝ))⁻¹ = 1 / (n : ℝ) := by
      rw [inv_div, hcast]; field_simp [hn_pos.ne']; ring
    linarith
  have h3 : rlog (1 + 2 * σ / (n : ℝ)) ≤ 2 * σ * rlog ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 2 * σ)
    have : 2 * σ * (1 / (n : ℝ)) = 2 * σ / (n : ℝ) := by ring
    linarith
  have hexp := rexp_strictMono.monotone h3
  rw [rexp_rlog (show 0 < 1 + 2 * σ / (n : ℝ) by positivity)] at hexp
  have hrhs_eq : rexp (2 * σ * rlog ((n : ℝ) / ((n - 1 : ℕ) : ℝ))) =
      rpowa ((n - 1 : ℕ) : ℝ) (-2 * σ) * rpowa (n : ℝ) (2 * σ) := by
    unfold rpowa
    rw [rlog_div hn_pos hnm1_pos, ← rexp_add]
    congr 1; ring
  rw [hrhs_eq] at hexp
  have hmul_neg := mul_le_mul_of_nonneg_right hexp (rpowa_pos (n : ℝ) (-2 * σ)).le
  have hcancel : rpowa (n : ℝ) (2 * σ) * rpowa (n : ℝ) (-2 * σ) = 1 := by
    rw [← rpowa_add, show 2 * σ + -2 * σ = 0 by ring, rpowa_zero_exp]
  have hprod : (1 + 2 * σ / (n : ℝ)) * rpowa (n : ℝ) (-2 * σ) ≤ rpowa ((n - 1 : ℕ) : ℝ) (-2 * σ) :=
    by
    calc
      (1 + 2 * σ / (n : ℝ)) * rpowa (n : ℝ) (-2 * σ)
        ≤ rpowa ((n - 1 : ℕ) : ℝ) (-2 * σ) * rpowa (n : ℝ) (2 * σ) * rpowa (n : ℝ) (-2 * σ) :=
          hmul_neg
      _ = rpowa ((n - 1 : ℕ) : ℝ) (-2 * σ) * (rpowa (n : ℝ) (2 * σ) * rpowa (n : ℝ) (-2 * σ)) := by
        ring
      _ = rpowa ((n - 1 : ℕ) : ℝ) (-2 * σ) := by rw [hcancel, mul_one]
  have hterm : rpowa (n : ℝ) (-1 - 2 * σ) = (1 / (n : ℝ)) * rpowa (n : ℝ) (-2 * σ) := by
    rw [show (-1 - 2 * σ : ℝ) = (-1 : ℝ) + (-2 * σ) by ring, rpowa_add]
    congr 1
    unfold rpowa
    rw [show (-1 : ℝ) * rlog (n : ℝ) = -rlog (n : ℝ) by ring, rexp_neg, rexp_rlog hn_pos, one_div]
  rw [hterm, le_div_iff₀ (by linarith : 0 < 2 * σ)]
  have hexpand : (1 + 2 * σ / (n : ℝ)) * rpowa (n : ℝ) (-2 * σ) =
      rpowa (n : ℝ) (-2 * σ) + 1 / (n : ℝ) * rpowa (n : ℝ) (-2 * σ) * (2 * σ) := by ring
  linarith

/-- Telescoping bound: `∑ n ∈ Ico (n₀ + 1) M, n^(-1 - 2σ) ≤ n₀^(-2σ) / (2σ)` for `n₀ ≥ 1`, `σ >
0`. -/
lemma sum_Ico_rpowa_le {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {σ : ℝ} (hσ : 0 < σ) (M : ℕ) :
    ∑ n ∈ Finset.Ico (n₀ + 1) M, rpowa (n : ℝ) (-1 - 2 * σ) ≤
      rpowa (n₀ : ℝ) (-2 * σ) / (2 * σ) := by
  by_cases hM : M ≤ n₀ + 1
  · rw [Finset.Ico_eq_empty_of_le hM, Finset.sum_empty]
    exact div_nonneg (rpowa_pos _ _).le (by linarith)
  · push Not at hM
    have htele : ∀ K : ℕ, n₀ + 1 ≤ K →
        ∑ n ∈ Finset.Ico (n₀ + 1) K, rpowa (n : ℝ) (-1 - 2 * σ) ≤
          (rpowa (n₀ : ℝ) (-2 * σ) - rpowa ((K - 1 : ℕ) : ℝ) (-2 * σ)) / (2 * σ) := by
      intro K hK
      induction K, hK using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
          rw [Finset.sum_Ico_succ_top hm]
          have hstep := rpowa_step_le_diff (show 2 ≤ m by omega) hσ
          rw [Nat.add_sub_cancel]
          have hcomb :
              (rpowa (n₀ : ℝ) (-2 * σ) - rpowa ((m - 1 : ℕ) : ℝ) (-2 * σ)) / (2 * σ) +
              (rpowa ((m - 1 : ℕ) : ℝ) (-2 * σ) - rpowa (m : ℝ) (-2 * σ)) / (2 * σ) =
              (rpowa (n₀ : ℝ) (-2 * σ) - rpowa (m : ℝ) (-2 * σ)) / (2 * σ) := by ring
          linarith
    have h1 := htele M hM.le
    rw [sub_div] at h1
    have hnn : 0 ≤ rpowa ((M - 1 : ℕ) : ℝ) (-2 * σ) / (2 * σ) :=
      div_nonneg (rpowa_pos _ _).le (by linarith)
    linarith

/-- Convergence bound `∑ n ∈ Ico 1 M, n^(-3/2) ≤ 3`. -/
lemma sum_Ico_rpow_neg_three_halves_le (M : ℕ) :
    ∑ n ∈ Finset.Ico 1 M, 1 / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤ 3 := by
  by_cases hM : M ≤ 1
  · rw [Finset.Ico_eq_empty_of_le hM, Finset.sum_empty]; norm_num
  · push Not at hM
    have hsplit : ∑ n ∈ Finset.Ico 1 M, 1 / ((n : ℝ) * Real.sqrt (n : ℝ)) =
        1 + ∑ n ∈ Finset.Ico 2 M, 1 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
      have h1 := Finset.sum_eq_sum_Ico_succ_bot hM (fun n => 1 / ((n : ℝ) * Real.sqrt (n : ℝ)))
      simpa using h1
    rw [hsplit]
    have hterm : ∀ n ∈ Finset.Ico 2 M,
        1 / ((n : ℝ) * Real.sqrt (n : ℝ)) = rpowa (n : ℝ) (-1 - 2 * (1 / 4)) := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by
        have := (Finset.mem_Ico.mp hn).1; omega)
      have hrw : (-1 - 2 * (1 / 4) : ℝ) = -((1 : ℝ) + 1 / 2) := by norm_num
      rw [hrw]
      unfold rpowa
      rw [neg_mul, rexp_neg, add_mul, one_mul, rexp_add, rexp_rlog hn_pos]
      have hhalf : rexp ((1 / 2) * rlog (n : ℝ)) = Real.sqrt (n : ℝ) := rpowa_half hn_pos
      rw [hhalf, one_div]
    rw [Finset.sum_congr rfl hterm]
    have hle := sum_Ico_rpowa_le (n₀ := 1) le_rfl (σ := 1 / 4) (by norm_num) M
    simp only [Nat.cast_one] at hle
    have hr1 : rpowa (1 : ℝ) (-2 * (1 / 4)) = 1 := by simp [rpowa, rlog_one, rexp_zero]
    rw [hr1] at hle
    norm_num at hle
    linarith

/-- Oresme's 10-line harmonic series divergence: `1 + k/2 ≤ ∑_{n < 2^k} 1 / (n + 1)`. -/
lemma harmonic_two_pow_ge :
    ∀ k : ℕ, 1 + (k : ℝ) / 2 ≤ ∑ n ∈ Finset.range (2 ^ k), 1 / ((n : ℝ) + 1)
  | 0 => by simp
  | k + 1 => by
      have ih := harmonic_two_pow_ge k
      have hpow_le : (2 ^ k : ℕ) ≤ 2 ^ (k + 1) :=
        Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_succ k)
      have hsplit : ∑ n ∈ Finset.range (2 ^ (k + 1)), 1 / ((n : ℝ) + 1) =
          (∑ n ∈ Finset.range (2 ^ k), 1 / ((n : ℝ) + 1)) +
          ∑ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)), 1 / ((n : ℝ) + 1) :=
        (Finset.sum_range_add_sum_Ico (fun n : ℕ => 1 / ((n : ℝ) + 1)) hpow_le).symm
      have hblock : (1 / 2 : ℝ) ≤ ∑ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)), 1 / ((n : ℝ) + 1) :=
        by
        have hterm : ∀ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)),
            1 / ((2 ^ (k + 1) : ℕ) : ℝ) ≤ 1 / ((n : ℝ) + 1) := by
          intro n hn
          have hlt : n < 2 ^ (k + 1) := (Finset.mem_Ico.mp hn).2
          have hle : (n : ℝ) + 1 ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
          exact one_div_le_one_div_of_le (by positivity) hle
        calc
          (1 / 2 : ℝ) = ((2 ^ (k + 1) - 2 ^ k : ℕ) : ℝ) * (1 / ((2 ^ (k + 1) : ℕ) : ℝ)) := by
            have hsub : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by rw [pow_succ]; omega
            rw [hsub]
            push_cast
            rw [pow_succ]
            field_simp [pow_ne_zero k (two_ne_zero (α := ℝ))]
          _ = ∑ _n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)), (1 / ((2 ^ (k + 1) : ℕ) : ℝ)) := by
            simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ ≤ ∑ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)), 1 / ((n : ℝ) + 1) :=
            Finset.sum_le_sum hterm
      rw [hsplit]
      push_cast
      linarith

/-! ## Section 6B: 5-Point Discrete Laplacian Hadamard Three-Lines Theorem -/

/-- Exact 4-point algebraic identity for any quadratic polynomial `P(w) = h₀ + h₁ w + h₂ w²`:
`‖P(t)‖² + ‖P(-t)‖² + ‖P(it)‖² + ‖P(-it)‖² - 4 ‖h₀‖² = 4 t² ‖h₁‖² + 4 t⁴ ‖h₂‖² ≥ 0`. -/
lemma quad_four_point_normSq (h₀ h₁ h₂ : C2) (t : ℝ) :
    let P : C2 → C2 := fun w => h₀ + h₁ * w + h₂ * (w * w)
    (P ⟨t, 0⟩).normSq + (P ⟨-t, 0⟩).normSq + (P ⟨0, t⟩).normSq + (P ⟨0, -t⟩).normSq =
      4 * h₀.normSq + 4 * t ^ 2 * h₁.normSq + 4 * t ^ 4 * h₂.normSq := by
  simp only [C2.normSq, C2.add_re, C2.add_im, C2.mul_re, C2.mul_im]
  ring

/-- Continuity of `p ↦ ‖cexp (ε s² + α s + β) * ∑ c_i cexp (ω_i s)‖²` on `ℝ × ℝ`. -/
lemma continuous_exp_quad_sum {ι : Type*} (I : Finset ι) (c : ι → C2) (ω : ι → ℝ)
    (ε α β : ℝ) :
    Continuous (fun p : ℝ × ℝ =>
      (cexp (ε • ((⟨p.1, p.2⟩ : C2) * ⟨p.1, p.2⟩) + α • ⟨p.1, p.2⟩ + C2.ofReal β) *
        ∑ i ∈ I, c i * cexp (ω i • (⟨p.1, p.2⟩ : C2))).normSq) := by
  have hq_eq : ∀ p : ℝ × ℝ,
      ε • ((⟨p.1, p.2⟩ : C2) * ⟨p.1, p.2⟩) + α • ⟨p.1, p.2⟩ + C2.ofReal β =
        ⟨ε * (p.1 ^ 2 - p.2 ^ 2) + α * p.1 + β, ε * (2 * p.1 * p.2) + α * p.2⟩ := by
    intro p
    ext <;> (simp only [C2.add_re, C2.add_im, C2.smul_re, C2.smul_im, C2.mul_re, C2.mul_im,
      C2.ofReal_re, C2.ofReal_im]; ring)
  have hqmap : Continuous (fun p : ℝ × ℝ =>
      (ε * (p.1 ^ 2 - p.2 ^ 2) + α * p.1 + β, ε * (2 * p.1 * p.2) + α * p.2)) :=
    (((continuous_const.mul ((continuous_fst.pow 2).sub (continuous_snd.pow 2))).add
      (continuous_const.mul continuous_fst)).add continuous_const).prodMk
      ((continuous_const.mul ((continuous_const.mul continuous_fst).mul continuous_snd)).add
        (continuous_const.mul continuous_snd))
  have hc_re : Continuous (fun p : ℝ × ℝ =>
      (cexp (ε • ((⟨p.1, p.2⟩ : C2) * ⟨p.1, p.2⟩) + α • ⟨p.1, p.2⟩ + C2.ofReal β)).re) := by
    simp_rw [hq_eq]
    exact continuous_cexp_re.comp hqmap
  have hc_im : Continuous (fun p : ℝ × ℝ =>
      (cexp (ε • ((⟨p.1, p.2⟩ : C2) * ⟨p.1, p.2⟩) + α • ⟨p.1, p.2⟩ + C2.ofReal β)).im) := by
    simp_rw [hq_eq]
    exact continuous_cexp_im.comp hqmap
  have hf_re : Continuous (fun p : ℝ × ℝ => (∑ i ∈ I, c i * cexp (ω i • (⟨p.1, p.2⟩ : C2))).re) :=
    by
    simp only [C2.sum_re, C2.mul_re]
    refine continuous_finsetSum I fun i _ => ?_
    have hmap : Continuous (fun p : ℝ × ℝ => (ω i * p.1, ω i * p.2)) :=
      (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)
    exact (continuous_const.mul (continuous_cexp_re.comp hmap)).sub
      (continuous_const.mul (continuous_cexp_im.comp hmap))
  have hf_im : Continuous (fun p : ℝ × ℝ => (∑ i ∈ I, c i * cexp (ω i • (⟨p.1, p.2⟩ : C2))).im) :=
    by
    simp only [C2.sum_im, C2.mul_im]
    refine continuous_finsetSum I fun i _ => ?_
    have hmap : Continuous (fun p : ℝ × ℝ => (ω i * p.1, ω i * p.2)) :=
      (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)
    exact (continuous_const.mul (continuous_cexp_im.comp hmap)).add
      (continuous_const.mul (continuous_cexp_re.comp hmap))
  unfold C2.normSq
  simp only [C2.mul_re, C2.mul_im]
  exact (((hc_re.mul hf_re).sub (hc_im.mul hf_im)).pow 2).add
    (((hc_re.mul hf_im).add (hc_im.mul hf_re)).pow 2)

/-- Local quadratic Taylor expansion with cubic remainder for
`h(s) = cexp (ε s² + α s + β) * ∑ c_i cexp (ω_i s)` around any point `zM : C2`. -/
lemma exp_quad_sum_local_quad {ι : Type*} (I : Finset ι) (c : ι → C2) (ω : ι → ℝ)
    {ε : ℝ} (hε : 0 < ε) (α β : ℝ) (zM : C2) :
    let h : C2 → C2 := fun s =>
      cexp (ε • (s * s) + α • s + C2.ofReal β) * ∑ i ∈ I, c i * cexp (ω i • s)
    ∃ h₁ h₂ : C2, ∃ K_err r₁ : ℝ, 0 ≤ K_err ∧ 0 < r₁ ∧
      ∀ w : C2, w.norm ≤ r₁ →
        (h (zM + w) - (h zM + h₁ * w + h₂ * (w * w))).norm ≤ K_err * w.norm ^ 3 := by
  intro h
  let a_i : ι → C2 := fun i =>
    c i * cexp (ε • (zM * zM) + (α + ω i) • zM + C2.ofReal β)
  let p_i : ι → C2 := fun i => (2 * ε) • zM + C2.ofReal (α + ω i)
  let h₁ : C2 := ∑ i ∈ I, a_i i * p_i i
  let h₂ : C2 := ∑ i ∈ I, a_i i * (C2.ofReal ε + (1 / 2 : ℝ) • (p_i i * p_i i))
  let Cq : ℝ := 1 + ε + ∑ i ∈ I, (p_i i).norm
  have hCq_pos : 0 < Cq := by
    have : 0 ≤ ∑ i ∈ I, (p_i i).norm := Finset.sum_nonneg fun i _ => C2.norm_nonneg _
    dsimp only [Cq]; linarith
  let K_err : ℝ := ∑ i ∈ I, (a_i i).norm * (Cq ^ 3 + ε * (p_i i).norm + ε ^ 2 / 2)
  have hKerr_nn : 0 ≤ K_err := Finset.sum_nonneg fun i _ =>
    mul_nonneg (C2.norm_nonneg _)
      (add_nonneg (add_nonneg (pow_nonneg hCq_pos.le 3) (mul_nonneg hε.le (C2.norm_nonneg _)))
        (div_nonneg (sq_nonneg ε) (by norm_num)))
  let r₁ : ℝ := min 1 (1 / (2 * Cq))
  have hr₁_pos : 0 < r₁ := lt_min zero_lt_one (div_pos zero_lt_one (by linarith))
  refine ⟨h₁, h₂, K_err, r₁, hKerr_nn, hr₁_pos, fun w hw => ?_⟩
  have hw1 : w.norm ≤ 1 := le_trans hw (min_le_left _ _)
  have hwCq : Cq * w.norm ≤ 1 / 2 := by
    have hle : w.norm ≤ 1 / (2 * Cq) := le_trans hw (min_le_right _ _)
    have h1 := mul_le_mul_of_nonneg_left hle hCq_pos.le
    have h2 : Cq * (1 / (2 * Cq)) = 1 / 2 := by field_simp [hCq_pos.ne']
    linarith
  have h0_eq : h zM = ∑ i ∈ I, a_i i := by
    simp only [h, a_i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcomm : cexp (ε • (zM * zM) + α • zM + C2.ofReal β) * (c i * cexp (ω i • zM)) =
        c i * (cexp (ε • (zM * zM) + α • zM + C2.ofReal β) * cexp (ω i • zM)) := by ring
    rw [hcomm, ← cexp_add]
    congr 2; ext <;> (simp [C2.ofReal]; ring)
  have hh_sum : h (zM + w) = ∑ i ∈ I, a_i i * cexp (p_i i * w + ε • (w * w)) := by
    simp only [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [a_i, p_i]
    have hcomm : cexp (ε • ((zM + w) * (zM + w)) + α • (zM + w) + C2.ofReal β) *
        (c i * cexp (ω i • (zM + w))) =
        c i * (cexp (ε • ((zM + w) * (zM + w)) + α • (zM + w) + C2.ofReal β) *
          cexp (ω i • (zM + w))) := by ring
    rw [hcomm, ← cexp_add, mul_assoc, ← cexp_add]
    congr 2; ext <;> (simp [C2.ofReal]; ring)
  have hP_sum : h zM + h₁ * w + h₂ * (w * w) = ∑ i ∈ I, a_i i *
      (1 + p_i i * w + (C2.ofReal ε + (1 / 2 : ℝ) • (p_i i * p_i i)) * (w * w)) := by
    rw [h0_eq]
    simp only [h₁, h₂, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hh_sum, hP_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine le_trans (C2.norm_sum_le _ _) (Finset.sum_le_sum fun i hi => ?_)
  let q : C2 := p_i i * w + ε • (w * w)
  have hpi_le_Cq : (p_i i).norm + ε ≤ Cq := by
    have hle : (p_i i).norm ≤ ∑ j ∈ I, (p_i j).norm :=
      Finset.single_le_sum (fun j _ => C2.norm_nonneg _) hi
    dsimp only [Cq]; linarith
  have hq_norm : q.norm ≤ Cq * w.norm := by
    have h1 : q.norm ≤ (p_i i).norm * w.norm + ε * w.norm ^ 2 := by
      calc q.norm ≤ (p_i i * w).norm + (ε • (w * w)).norm := C2.norm_add_le _ _
        _ = (p_i i).norm * w.norm + ε * w.norm ^ 2 := by
            rw [C2.norm_mul, C2.norm_smul, abs_of_pos hε, C2.norm_mul, sq]
    have hw2 : w.norm ^ 2 ≤ w.norm := by
      rw [sq]; exact mul_le_of_le_one_right (C2.norm_nonneg w) hw1
    calc q.norm ≤ (p_i i).norm * w.norm + ε * w.norm := by
          linarith [mul_le_mul_of_nonneg_left hw2 hε.le]
      _ = ((p_i i).norm + ε) * w.norm := by ring
      _ ≤ Cq * w.norm := mul_le_mul_of_nonneg_right hpi_le_Cq (C2.norm_nonneg w)
  have hcubic := cNorm_cexp_sub_quad_le (le_trans hq_norm hwCq)
  have hdiff_i : a_i i * cexp q - a_i i *
        (1 + p_i i * w + (C2.ofReal ε + (1 / 2 : ℝ) • (p_i i * p_i i)) * (w * w)) =
      a_i i * ((cexp q - (1 + q + (1 / 2 : ℝ) • (q * q))) +
        (C2.ofReal ε * (p_i i * (w * w * w)) +
          (1 / 2 : ℝ) • (C2.ofReal (ε ^ 2) * (w * w * w * w)))) := by
    dsimp only [q]; ext <;> (simp [C2.ofReal]; ring)
  rw [hdiff_i, C2.norm_mul]
  have hrem1 : (cexp q - (1 + q + (1 / 2 : ℝ) • (q * q))).norm ≤ Cq ^ 3 * w.norm ^ 3 := by
    calc (cexp q - (1 + q + (1 / 2 : ℝ) • (q * q))).norm ≤ q.norm ^ 3 := hcubic
      _ ≤ (Cq * w.norm) ^ 3 := pow_le_pow_left₀ (C2.norm_nonneg q) hq_norm 3
      _ = Cq ^ 3 * w.norm ^ 3 := mul_pow _ _ _
  have hrem2 : (C2.ofReal ε * (p_i i * (w * w * w))).norm = ε * (p_i i).norm * w.norm ^ 3 := by
    simp only [C2.norm_mul, C2.norm_ofReal, abs_of_pos hε]; ring
  have hrem3 : ((1 / 2 : ℝ) • (C2.ofReal (ε ^ 2) * (w * w * w * w))).norm ≤
      (ε ^ 2 / 2) * w.norm ^ 3 := by
    simp only [C2.norm_smul, C2.norm_mul, C2.norm_ofReal,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg (sq_nonneg ε)]
    have hw4 : w.norm * w.norm * w.norm * w.norm ≤ w.norm ^ 3 := by
      have h1 : w.norm * w.norm * w.norm * w.norm = w.norm ^ 3 * w.norm := by ring
      rw [h1]; exact mul_le_of_le_one_right (pow_nonneg (C2.norm_nonneg w) 3) hw1
    calc 1 / 2 * (ε ^ 2 * (w.norm * w.norm * w.norm * w.norm))
      ≤ 1 / 2 * (ε ^ 2 * w.norm ^ 3) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw4 (sq_nonneg ε)) (by norm_num)
      _ = ε ^ 2 / 2 * w.norm ^ 3 := by ring
  have hrem : ((cexp q - (1 + q + (1 / 2 : ℝ) • (q * q))) +
        (C2.ofReal ε * (p_i i * (w * w * w)) +
          (1 / 2 : ℝ) • (C2.ofReal (ε ^ 2) * (w * w * w * w)))).norm ≤
      (Cq ^ 3 + ε * (p_i i).norm + ε ^ 2 / 2) * w.norm ^ 3 := by
    have htri := le_trans (C2.norm_add_le _ _)
      (add_le_add hrem1 (le_trans (C2.norm_add_le _ _) (add_le_add hrem2.le hrem3)))
    linarith
  calc
    (a_i i).norm * ((cexp q - (1 + q + (1 / 2 : ℝ) • (q * q))) +
        (C2.ofReal ε * (p_i i * (w * w * w)) +
          (1 / 2 : ℝ) • (C2.ofReal (ε ^ 2) * (w * w * w * w)))).norm
      ≤ (a_i i).norm * ((Cq ^ 3 + ε * (p_i i).norm + ε ^ 2 / 2) * w.norm ^ 3) :=
        mul_le_mul_of_nonneg_left hrem (C2.norm_nonneg _)
    _ = (a_i i).norm * (Cq ^ 3 + ε * (p_i i).norm + ε ^ 2 / 2) * w.norm ^ 3 := by ring

/-- 5-point discrete Laplacian interior-maximum obstruction: any function `h : C2 → C2`
admitting a local quadratic Taylor approximation with cubic remainder at `(xM, yM)` cannot
maximize `(x, y) ↦ ‖h(x, y)‖² + δ x²` (`δ > 0`) at an interior point of `[l, u] × [-R, R]`. -/
lemma no_interior_max_of_local_quad (h : C2 → C2) {l u R δ xM yM : ℝ}
    (hδ : 0 < δ) (hxl : l < xM) (hxu : xM < u) (hy1 : -R < yM) (hy2 : yM < R)
    (hmax : IsMaxOn (fun p : ℝ × ℝ => (h ⟨p.1, p.2⟩).normSq + δ * p.1 ^ 2)
      (Set.Icc l u ×ˢ Set.Icc (-R) R) (xM, yM))
    {h₁ h₂ : C2} {K_err r₁ : ℝ} (hKerr : 0 ≤ K_err) (hr₁ : 0 < r₁)
    (htaylor : ∀ w : C2, w.norm ≤ r₁ →
      (h (⟨xM, yM⟩ + w) - (h ⟨xM, yM⟩ + h₁ * w + h₂ * (w * w))).norm ≤ K_err * w.norm ^ 3) :
    False := by
  let zM : C2 := ⟨xM, yM⟩
  let h₀ : C2 := h zM
  let P : C2 → C2 := fun w => h₀ + h₁ * w + h₂ * (w * w)
  let r_box : ℝ := min (min (xM - l) (u - xM)) (min (yM - (-R)) (R - yM))
  have hr_box : 0 < r_box :=
    lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
  let r₀ : ℝ := min r₁ r_box
  have hr₀ : 0 < r₀ := lt_min hr₁ hr_box
  let MP : ℝ := h₀.norm + h₁.norm * r₀ + h₂.norm * r₀ ^ 2
  have hMP_nn : 0 ≤ MP :=
    add_nonneg (add_nonneg (C2.norm_nonneg _) (mul_nonneg (C2.norm_nonneg _) hr₀.le))
    (mul_nonneg (C2.norm_nonneg _) (sq_nonneg r₀))
  have hP_le : ∀ w : C2, w.norm ≤ r₀ → (P w).norm ≤ MP := by
    intro w hw
    calc (P w).norm ≤ (h₀ + h₁ * w).norm + (h₂ * (w * w)).norm := C2.norm_add_le _ _
      _ ≤ h₀.norm + (h₁ * w).norm + (h₂ * (w * w)).norm := add_le_add (C2.norm_add_le _ _) le_rfl
      _ = h₀.norm + h₁.norm * w.norm + h₂.norm * w.norm ^ 2 := by simp only [C2.norm_mul, sq]
      _ ≤ MP := add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hw (C2.norm_nonneg _)))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (C2.norm_nonneg w) hw 2) (C2.norm_nonneg _))
  have hh_sq_ge : ∀ w : C2, w.norm ≤ r₀ →
      (P w).normSq - 2 * MP * K_err * w.norm ^ 3 ≤ (h (zM + w)).normSq := by
    intro w hw
    have hsub : (P w).norm - (h (zM + w) - P w).norm ≤ (h (zM + w)).norm := by
      have := C2.norm_sub_ge (P w) (P w - h (zM + w))
      have heq : P w - (P w - h (zM + w)) = h (zM + w) := by ring
      have hneg : (P w - h (zM + w)).norm = (h (zM + w) - P w).norm := by
        rw [← C2.norm_neg]; congr 1; ring
      rw [heq, hneg] at this; exact this
    have hE := htaylor w (le_trans hw (min_le_left _ _))
    have hP := hP_le w hw
    rw [← C2.norm_sq (h (zM + w)), ← C2.norm_sq (P w)]
    by_cases hpos : 0 ≤ (P w).norm - (h (zM + w) - P w).norm
    · have hsq := pow_le_pow_left₀ hpos hsub 2
      have hcross : (P w).norm * (h (zM + w) - P w).norm ≤ MP * (K_err * w.norm ^ 3) :=
        mul_le_mul hP hE (C2.norm_nonneg _) hMP_nn
      have hsqE : 0 ≤ (h (zM + w) - P w).norm ^ 2 := sq_nonneg _
      nlinarith
    · have hlt : (P w).norm ≤ (h (zM + w) - P w).norm := by linarith
      have hcross : (P w).norm * (P w).norm ≤ MP * (K_err * w.norm ^ 3) :=
        mul_le_mul hP (le_trans hlt hE) (C2.norm_nonneg _) hMP_nn
      nlinarith [sq_nonneg (h (zM + w)).norm]
  let t : ℝ := min (r₀ / 2) (δ / (8 * MP * K_err + 1))
  have hden_pos : 0 < 8 * MP * K_err + 1 := by
    have : 0 ≤ 8 * MP * K_err := mul_nonneg (mul_nonneg (by norm_num) hMP_nn) hKerr
    linarith
  have ht_pos : 0 < t := lt_min (by linarith) (div_pos hδ hden_pos)
  have ht_le : t ≤ r₀ := le_trans (min_le_left _ _) (by linarith)
  have ht_box : t ≤ r_box := le_trans ht_le (min_le_right _ _)
  have ht_l : t ≤ xM - l := le_trans ht_box (le_trans (min_le_left _ _) (min_le_left _ _))
  have ht_u : t ≤ u - xM := le_trans ht_box (le_trans (min_le_left _ _) (min_le_right _ _))
  have ht_y1 : t ≤ yM - (-R) := le_trans ht_box (le_trans (min_le_right _ _) (min_le_left _ _))
  have ht_y2 : t ≤ R - yM := le_trans ht_box (le_trans (min_le_right _ _) (min_le_right _ _))
  have hm1 := hmax (show (xM + t, yM) ∈ Set.Icc l u ×ˢ Set.Icc (-R) R from
    ⟨⟨by linarith, by linarith⟩, ⟨hy1.le, hy2.le⟩⟩)
  have hm2 := hmax (show (xM - t, yM) ∈ Set.Icc l u ×ˢ Set.Icc (-R) R from
    ⟨⟨by linarith, by linarith⟩, ⟨hy1.le, hy2.le⟩⟩)
  have hm3 := hmax (show (xM, yM + t) ∈ Set.Icc l u ×ˢ Set.Icc (-R) R from
    ⟨⟨hxl.le, hxu.le⟩, ⟨by linarith, by linarith⟩⟩)
  have hm4 := hmax (show (xM, yM - t) ∈ Set.Icc l u ×ˢ Set.Icc (-R) R from
    ⟨⟨hxl.le, hxu.le⟩, ⟨by linarith, by linarith⟩⟩)
  rw [Set.mem_ofPred_eq] at hm1 hm2 hm3 hm4
  dsimp only at hm1 hm2 hm3 hm4
  have hn1 : (⟨t, 0⟩ : C2).norm = t := by simp [C2.norm, C2.normSq, Real.sqrt_sq ht_pos.le]
  have hn2 : (⟨-t, 0⟩ : C2).norm = t := by simp [C2.norm, C2.normSq, Real.sqrt_sq ht_pos.le]
  have hn3 : (⟨0, t⟩ : C2).norm = t := by simp [C2.norm, C2.normSq, Real.sqrt_sq ht_pos.le]
  have hn4 : (⟨0, -t⟩ : C2).norm = t := by simp [C2.norm, C2.normSq, Real.sqrt_sq ht_pos.le]
  have hb1 := hh_sq_ge ⟨t, 0⟩ (by rw [hn1]; exact ht_le)
  have hb2 := hh_sq_ge ⟨-t, 0⟩ (by rw [hn2]; exact ht_le)
  have hb3 := hh_sq_ge ⟨0, t⟩ (by rw [hn3]; exact ht_le)
  have hb4 := hh_sq_ge ⟨0, -t⟩ (by rw [hn4]; exact ht_le)
  rw [hn1, show zM + ⟨t, 0⟩ = ⟨xM + t, yM⟩ by ext <;> simp [zM]] at hb1
  rw [hn2, show zM + ⟨-t, 0⟩ = ⟨xM - t, yM⟩ by ext <;> simp [zM, sub_eq_add_neg]] at hb2
  rw [hn3, show zM + ⟨0, t⟩ = ⟨xM, yM + t⟩ by ext <;> simp [zM]] at hb3
  rw [hn4, show zM + ⟨0, -t⟩ = ⟨xM, yM - t⟩ by ext <;> simp [zM, sub_eq_add_neg]] at hb4
  have h4pt := quad_four_point_normSq h₀ h₁ h₂ t
  dsimp only at h4pt
  have hδ_lap : δ * (xM + t) ^ 2 + δ * (xM - t) ^ 2 + δ * xM ^ 2 + δ * xM ^ 2 - 4 * (δ * xM ^ 2) =
      2 * δ * t ^ 2 := by ring
  have h12 : 0 ≤ 4 * t ^ 2 * h₁.normSq + 4 * t ^ 4 * h₂.normSq :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg t)) (C2.normSq_nonneg h₁))
      (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ht_pos.le 4)) (C2.normSq_nonneg h₂))
  have hle0 : 2 * δ * t ^ 2 - 8 * MP * K_err * t ^ 3 ≤ 0 := by
    change (P ⟨t, 0⟩).normSq + (P ⟨-t, 0⟩).normSq + (P ⟨0, t⟩).normSq + (P ⟨0, -t⟩).normSq =
      4 * h₀.normSq + 4 * t ^ 2 * h₁.normSq + 4 * t ^ 4 * h₂.normSq at h4pt
    linarith [hm1, hm2, hm3, hm4, hb1, hb2, hb3, hb4, h4pt, hδ_lap, h12]
  have ht_sm : t ≤ δ / (8 * MP * K_err + 1) := min_le_right _ _
  have h1 : t * (8 * MP * K_err + 1) ≤ δ := (le_div_iff₀ hden_pos).mp ht_sm
  have h2 : 8 * MP * K_err * t < 2 * δ := by linarith
  have hstrict : 0 < (2 * δ - 8 * MP * K_err * t) * t ^ 2 :=
    mul_pos (by linarith) (pow_pos ht_pos 2)
  linarith


end SolveAll.NonAdaptiveAlgorithmsQueryBadPoints

end

end Papers.colt19_bad_queries
