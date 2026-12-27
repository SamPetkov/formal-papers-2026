module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Robust Confounder Selection Under Imperfect Primary-Set Elicitation: Sharp
Thresholds and Adaptive Query Complexity",
Hexagon 2612.01047v1 (30 November 2026), https://hexagonmath.org/2612.01047v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/robust-confounder-elicitation-lean/tree/3bfe0a146ccdf52894b899235501ee806be6f5c8
-/

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Robust Confounder Selection Under Imperfect Primary-Set Elicitation: Sharp Thresholds and
Adaptive Query Complexity (Part 1)

Part 1 of 10 of the Lean 4 formalization of Hexagon `2612.01047v1`.
-/

namespace Papers.robust_confounder_elicitation

@[expose] public section

open scoped BigOperators


namespace SolveAll.RobustConfounderSelectionElicitation

/-!
## Section 0: Exact Natural Exponential `rexp` and Natural Logarithm `rlog`

Constructed directly from `exp(x) = ∑_{k=0}^∞ x^k / k!` over `ℝ` using only
order completeness of `ℝ` (`sSup`), avoiding `Mathlib.Analysis.Complex`.
-/

section RealExpLog

/-- Partial sum `∑_{k < n} x^k / k!`. -/
noncomputable def expPartialSum (x : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, x ^ k / (k.factorial : ℝ)

lemma expPartialSum_mono {x : ℝ} (hx : 0 ≤ x) {m n : ℕ} (h : m ≤ n) :
    expPartialSum x m ≤ expPartialSum x n := by
  unfold expPartialSum
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
  intro k _ _
  positivity

lemma term_le_geom {x : ℝ} (hx : 0 ≤ x) (N : ℕ) (hN : 2 * x ≤ (N : ℝ)) :
    ∀ j : ℕ, x ^ (N + j) / ((N + j).factorial : ℝ) ≤
      (x ^ N / (N.factorial : ℝ)) * (1 / 2 : ℝ) ^ j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have hfact_pos : (0 : ℝ) < ((N + j).factorial : ℝ) := by positivity
    have hstep_pos : (0 : ℝ) < (N + j + 1 : ℝ) := by positivity
    have hle : x / (N + j + 1 : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hstep_pos (by norm_num : (0 : ℝ) < 2)]
      have : (N : ℝ) ≤ (N + j + 1 : ℝ) := by exact_mod_cast (by omega : N ≤ N + j + 1)
      linarith
    have hrewrite : x ^ (N + (j + 1)) / ((N + (j + 1)).factorial : ℝ) =
        (x ^ (N + j) / ((N + j).factorial : ℝ)) * (x / (N + j + 1 : ℝ)) := by
      rw [show N + (j + 1) = (N + j) + 1 by omega, pow_succ, Nat.factorial_succ]
      push_cast
      have hne1 : ((N + j).factorial : ℝ) ≠ 0 := by positivity
      have hne2 : (N + j + 1 : ℝ) ≠ 0 := by positivity
      field_simp
    rw [hrewrite, pow_succ]
    calc (x ^ (N + j) / ((N + j).factorial : ℝ)) * (x / (N + j + 1 : ℝ))
        ≤ (x ^ N / (N.factorial : ℝ)) * (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) := by
          apply mul_le_mul ih hle (by positivity) (by positivity)
      _ = (x ^ N / (N.factorial : ℝ)) * ((1 / 2 : ℝ) ^ j * (1 / 2 : ℝ)) := by ring

lemma geom_half_sum_le (m : ℕ) :
    ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j ≤ 2 := by
  have h : ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h]
  have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
  linarith

lemma expPartialSum_bddAbove {x : ℝ} (hx : 0 ≤ x) :
    BddAbove (Set.range (expPartialSum x)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * x)
  refine ⟨expPartialSum x N + 2 * (x ^ N / (N.factorial : ℝ)), ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : n ≤ N
  · have h1 := expPartialSum_mono hx hn
    have h2 : (0 : ℝ) ≤ 2 * (x ^ N / (N.factorial : ℝ)) := by positivity
    linarith
  · push Not at hn
    set m := n - N
    have hnm : n = N + m := by omega
    rw [hnm]
    unfold expPartialSum
    rw [Finset.sum_range_add]
    have htail : ∑ j ∈ Finset.range m, x ^ (N + j) / ((N + j).factorial : ℝ) ≤
        2 * (x ^ N / (N.factorial : ℝ)) := by
      calc ∑ j ∈ Finset.range m, x ^ (N + j) / ((N + j).factorial : ℝ)
          ≤ ∑ j ∈ Finset.range m, (x ^ N / (N.factorial : ℝ)) * (1 / 2 : ℝ) ^ j := by
            apply Finset.sum_le_sum
            intro j _
            exact term_le_geom hx N hN j
        _ = (x ^ N / (N.factorial : ℝ)) * ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j := by
            rw [← Finset.mul_sum]
        _ ≤ (x ^ N / (N.factorial : ℝ)) * 2 := by
            apply mul_le_mul_of_nonneg_left (geom_half_sum_le m) (by positivity)
        _ = 2 * (x ^ N / (N.factorial : ℝ)) := by ring
    linarith

/-- Exponential for nonnegative reals: `sSup` of partial sums. -/
noncomputable def expPos (x : ℝ) : ℝ := sSup (Set.range (expPartialSum x))

lemma expPartialSum_le_expPos {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    expPartialSum x n ≤ expPos x :=
  le_csSup (expPartialSum_bddAbove hx) ⟨n, rfl⟩

lemma expPos_le_iff {x M : ℝ} (hx : 0 ≤ x) :
    expPos x ≤ M ↔ ∀ n : ℕ, expPartialSum x n ≤ M := by
  constructor
  · intro h n
    exact (expPartialSum_le_expPos hx n).trans h
  · intro h
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨n, rfl⟩
    exact h n

lemma one_add_le_expPos {x : ℝ} (hx : 0 ≤ x) : 1 + x ≤ expPos x := by
  have h := expPartialSum_le_expPos hx 2
  unfold expPartialSum at h
  simp [Finset.sum_range_succ] at h
  linarith

lemma expPos_pos {x : ℝ} (hx : 0 ≤ x) : 0 < expPos x := by
  linarith [one_add_le_expPos hx]

lemma expPos_zero : expPos 0 = 1 := by
  apply le_antisymm
  · rw [expPos_le_iff le_rfl]
    intro n
    unfold expPartialSum
    cases n with
    | zero => simp
    | succ n =>
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      have : ∑ k ∈ Finset.range n, (0 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        simp [zero_pow (Nat.succ_ne_zero k)]
      linarith
  · linarith [one_add_le_expPos le_rfl]

lemma choose_div_factorial (m k : ℕ) (hk : k ≤ m) :
    ((m.choose k : ℝ) / (m.factorial : ℝ)) =
      1 / ((k.factorial : ℝ) * ((m - k).factorial : ℝ)) := by
  have h := Nat.choose_mul_factorial_mul_factorial hk
  have hcast : (m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) =
    (m.factorial : ℝ) := by
    exact_mod_cast h
  have h1 : (m.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h3 : ((m - k).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  linarith

lemma expPartialSum_add_eq (x y : ℝ) (n : ℕ) :
    expPartialSum (x + y) n =
      ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 < n),
        (x ^ p.1 / (p.1.factorial : ℝ)) * (y ^ p.2 / (p.2.factorial : ℝ)) := by
  unfold expPartialSum
  have hterm : ∀ m : ℕ, (x + y) ^ m / (m.factorial : ℝ) =
      ∑ k ∈ Finset.range (m + 1),
        (x ^ k / (k.factorial : ℝ)) * (y ^ (m - k) / ((m - k).factorial : ℝ)) := by
    intro m
    rw [add_pow, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hc := choose_div_factorial m k hkm
    calc x ^ k * y ^ (m - k) * (m.choose k : ℝ) * (m.factorial : ℝ)⁻¹
        = x ^ k * y ^ (m - k) * ((m.choose k : ℝ) / (m.factorial : ℝ)) := by
          rw [div_eq_mul_inv]; ring
      _ = x ^ k * y ^ (m - k) * (1 / ((k.factorial : ℝ) * ((m - k).factorial : ℝ))) := by rw [hc]
      _ = (x ^ k / (k.factorial : ℝ)) * (y ^ (m - k) / ((m - k).factorial : ℝ)) := by
          have hk1 : (k.factorial : ℝ) ≠ 0 := by positivity
          have hk2 : ((m - k).factorial : ℝ) ≠ 0 := by positivity
          field_simp
  simp_rw [hterm]
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij (fun s => (s.2, s.1 - s.2)) ?_ ?_ ?_ ?_
  · intro s hs
    have hmem := Finset.mem_sigma.mp hs
    have hm : s.1 < n := Finset.mem_range.mp hmem.1
    have hk : s.2 < s.1 + 1 := Finset.mem_range.mp hmem.2
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  · intro s₁ hs₁ s₂ hs₂ h
    have hm₁ := Finset.mem_sigma.mp (Finset.mem_coe.mp hs₁)
    have hm₂ := Finset.mem_sigma.mp (Finset.mem_coe.mp hs₂)
    have hk₁ : s₁.2 < s₁.1 + 1 := Finset.mem_range.mp hm₁.2
    have hk₂ : s₂.2 < s₂.1 + 1 := Finset.mem_range.mp hm₂.2
    simp only [Prod.mk.injEq] at h
    rcases s₁ with ⟨a₁, b₁⟩
    rcases s₂ with ⟨a₂, b₂⟩
    dsimp at hk₁ hk₂ h ⊢
    have h1 : b₁ = b₂ := h.1
    have h2 : a₁ = a₂ := by omega
    subst h1; subst h2; rfl
  · intro p hp
    have hpf := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    have hsum : p.1 + p.2 < n := hpf.2
    refine ⟨⟨p.1 + p.2, p.1⟩, ?_, ?_⟩
    · refine Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hsum,
        Finset.mem_range.mpr (by dsimp; omega)⟩)
    · simp only [add_tsub_cancel_left]
  · intro s _
    rfl

lemma expPos_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    expPos (x + y) = expPos x * expPos y := by
  apply le_antisymm
  · rw [expPos_le_iff (add_nonneg hx hy)]
    intro n
    rw [expPartialSum_add_eq]
    calc ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 < n),
            (x ^ p.1 / (p.1.factorial : ℝ)) * (y ^ p.2 / (p.2.factorial : ℝ))
        ≤ ∑ p ∈ Finset.range n ×ˢ Finset.range n,
            (x ^ p.1 / (p.1.factorial : ℝ)) * (y ^ p.2 / (p.2.factorial : ℝ)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro p _ _
          positivity
      _ = expPartialSum x n * expPartialSum y n := by
          unfold expPartialSum
          rw [Finset.sum_product, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
      _ ≤ expPos x * expPos y := by
          apply mul_le_mul (expPartialSum_le_expPos hx n) (expPartialSum_le_expPos hy n)
            (by unfold expPartialSum; positivity) (le_of_lt (expPos_pos hx))
  · have hstep : ∀ n m : ℕ, expPartialSum x n * expPartialSum y m ≤ expPos (x + y) := by
      intro n m
      set N := max n m
      calc expPartialSum x n * expPartialSum y m
          ≤ expPartialSum x N * expPartialSum y N := by
            apply mul_le_mul (expPartialSum_mono hx (le_max_left n m))
              (expPartialSum_mono hy (le_max_right n m))
              (by unfold expPartialSum; positivity)
              (by unfold expPartialSum; positivity)
        _ = ∑ p ∈ Finset.range N ×ˢ Finset.range N,
              (x ^ p.1 / (p.1.factorial : ℝ)) * (y ^ p.2 / (p.2.factorial : ℝ)) := by
            unfold expPartialSum
            rw [Finset.sum_product, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
        _ ≤ ∑ p ∈ (Finset.range (2 * N) ×ˢ Finset.range (2 * N)).filter (fun p =>
          p.1 + p.2 < 2 * N),
              (x ^ p.1 / (p.1.factorial : ℝ)) * (y ^ p.2 / (p.2.factorial : ℝ)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro p hp
              simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hp ⊢
              omega
            · intro p _ _
              positivity
        _ = expPartialSum (x + y) (2 * N) := (expPartialSum_add_eq x y (2 * N)).symm
        _ ≤ expPos (x + y) := expPartialSum_le_expPos (add_nonneg hx hy) (2 * N)
    have hstep1 : ∀ n : ℕ, expPartialSum x n * expPos y ≤ expPos (x + y) := by
      intro n
      by_cases hn0 : n = 0
      · subst hn0; simp [expPartialSum, le_of_lt (expPos_pos (add_nonneg hx hy))]
      · have hpos' : 0 < expPartialSum x n := by
          have h1 : expPartialSum x 1 ≤ expPartialSum x n :=
            expPartialSum_mono hx (Nat.one_le_iff_ne_zero.mpr hn0)
          have h1eq : expPartialSum x 1 = 1 := by simp [expPartialSum]
          linarith
        rw [← le_div_iff₀' hpos', expPos_le_iff hy]
        intro m
        rw [le_div_iff₀' hpos']
        exact hstep n m
    have hypos := expPos_pos hy
    rw [← le_div_iff₀ hypos, expPos_le_iff hx]
    intro n
    rw [le_div_iff₀ hypos]
    exact hstep1 n

lemma one_sub_mul_expPartialSum_le_one {t : ℝ} (ht0 : 0 ≤ t) (n : ℕ) :
    (1 - t) * expPartialSum t n ≤ 1 := by
  cases n with
  | zero => simp [expPartialSum]
  | succ n =>
    unfold expPartialSum
    have hmul : (1 - t) * ∑ k ∈ Finset.range (n + 1), t ^ k / (k.factorial : ℝ) =
        ∑ k ∈ Finset.range (n + 1), t ^ k / (k.factorial : ℝ) -
        ∑ k ∈ Finset.range (n + 1), t ^ (k + 1) / (k.factorial : ℝ) := by
      rw [sub_mul, one_mul, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_succ']
      ring
    rw [hmul, Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    have hdiff : ∑ k ∈ Finset.range n, t ^ (k + 1) / ((k + 1).factorial : ℝ) ≤
        ∑ k ∈ Finset.range n, t ^ (k + 1) / (k.factorial : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact_mod_cast Nat.factorial_le (Nat.le_succ k)
    have hlast : (0 : ℝ) ≤ t ^ (n + 1) / (n.factorial : ℝ) := by positivity
    linarith

lemma one_sub_mul_expPos_le_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 - t) * expPos t ≤ 1 := by
  have h1t : 0 < 1 - t := by linarith
  rw [← le_div_iff₀' h1t, expPos_le_iff ht0]
  intro n
  rw [le_div_iff₀' h1t]
  exact one_sub_mul_expPartialSum_le_one ht0 n

/-- Exact real natural exponential `rexp(x) = ∑_{k=0}^∞ x^k / k!`. -/
noncomputable def rexp (x : ℝ) : ℝ :=
  if 0 ≤ x then expPos x else (expPos (-x))⁻¹

lemma rexp_zero : rexp 0 = 1 := by
  simp [rexp, expPos_zero]

lemma rexp_pos (x : ℝ) : 0 < rexp x := by
  unfold rexp
  split_ifs with h
  · exact expPos_pos h
  · exact inv_pos.mpr (expPos_pos (by linarith))

lemma rexp_neg (x : ℝ) : rexp (-x) = (rexp x)⁻¹ := by
  unfold rexp
  by_cases hx : 0 ≤ x
  · by_cases hx0 : x = 0
    · subst hx0; simp [expPos_zero]
    · have hlt : ¬ (0 ≤ -x) := by intro h; exact hx0 (by linarith)
      simp [hx, hlt]
  · have hpos : 0 ≤ -x := by linarith
    simp [hx, hpos]

lemma rexp_add (x y : ℝ) : rexp (x + y) = rexp x * rexp y := by
  have haux : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → rexp (a - b) = expPos a * (expPos b)⁻¹ := by
    intro a b ha hb
    by_cases h : b ≤ a
    · have hab : 0 ≤ a - b := by linarith
      rw [rexp, ite_eq_left hab]
      have heq := expPos_add hab hb
      rw [sub_add_cancel] at heq
      have hbpos : expPos b ≠ 0 := ne_of_gt (expPos_pos hb)
      rw [heq]; field_simp
    · have hba : 0 ≤ b - a := by linarith
      have hneg : ¬ (0 ≤ a - b) := by linarith
      rw [rexp, ite_eq_right hneg, show -(a - b) = b - a by ring]
      have heq := expPos_add hba ha
      rw [sub_add_cancel] at heq
      have hapos : expPos a ≠ 0 := ne_of_gt (expPos_pos ha)
      have hbpos : expPos b ≠ 0 := ne_of_gt (expPos_pos hb)
      have hne : expPos (b - a) ≠ 0 := ne_of_gt (expPos_pos hba)
      rw [heq]; field_simp
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · simp [rexp, hx, hy, add_nonneg hx hy, expPos_add hx hy]
  · have := haux x (-y) hx (by linarith)
    simpa [rexp, hx, hy, sub_neg_eq_add] using this
  · have := haux y (-x) hy (by linarith)
    rw [add_comm]
    simpa [rexp, hx, hy, sub_neg_eq_add, mul_comm] using this
  · have hxy : ¬ (0 ≤ x + y) := by linarith
    have hx' : 0 ≤ -x := by linarith
    have hy' : 0 ≤ -y := by linarith
    simp only [rexp, ite_eq_right hx, ite_eq_right hy, ite_eq_right hxy,
      show -(x + y) = -x + -y by ring,
      expPos_add hx' hy', mul_inv_rev, mul_comm]

lemma one_add_le_rexp (x : ℝ) : 1 + x ≤ rexp x := by
  by_cases hx : 0 ≤ x
  · rw [rexp, ite_eq_left hx]
    exact one_add_le_expPos hx
  · by_cases hx1 : x ≤ -1
    · linarith [rexp_pos x]
    · rw [rexp, ite_eq_right hx]
      have ht0 : 0 ≤ -x := by linarith
      have ht1 : -x < 1 := by linarith
      have hprod := one_sub_mul_expPos_le_one ht0 ht1
      have hpos := expPos_pos ht0
      rw [← one_div, le_div_iff₀ hpos]
      linarith

lemma rexp_strictMono : StrictMono rexp := by
  intro x y hxy
  have h1 : 1 < rexp (y - x) := by linarith [one_add_le_rexp (y - x)]
  calc rexp x = rexp x * 1 := by ring
    _ < rexp x * rexp (y - x) := mul_lt_mul_of_pos_left h1 (rexp_pos x)
    _ = rexp (x + (y - x)) := (rexp_add x (y - x)).symm
    _ = rexp y := by ring_nf

lemma rexp_le_rexp {x y : ℝ} : rexp x ≤ rexp y ↔ x ≤ y := rexp_strictMono.le_iff_le
lemma rexp_lt_rexp {x y : ℝ} : rexp x < rexp y ↔ x < y := rexp_strictMono.lt_iff_lt
lemma rexp_inj {x y : ℝ} : rexp x = rexp y ↔ x = y := rexp_strictMono.injective.eq_iff

/-- Exact real natural logarithm `rlog`, with `rlog t = 0` for `t ≤ 0`. -/
noncomputable def rlog (t : ℝ) : ℝ :=
  if 0 < t then sSup { x : ℝ | rexp x ≤ t } else 0

lemma rlog_of_nonpos {t : ℝ} (ht : t ≤ 0) : rlog t = 0 := by
  unfold rlog; rw [ite_eq_right (by linarith)]

lemma rlog_zero : rlog 0 = 0 := rlog_of_nonpos le_rfl

lemma exp_set_nonempty {t : ℝ} (ht : 0 < t) : { x : ℝ | rexp x ≤ t }.Nonempty := by
  refine ⟨-(1 / t), ?_⟩
  change rexp (-(1 / t)) ≤ t
  rw [rexp_neg]
  have h1 : 1 + 1 / t ≤ rexp (1 / t) := one_add_le_rexp (1 / t)
  have hpos : 0 < rexp (1 / t) := rexp_pos _
  rw [inv_le_iff_one_le_mul₀ hpos]
  have h2 : 1 ≤ t * (1 + 1 / t) := by
    have : t * (1 + 1 / t) = t + 1 := by field_simp
    linarith
  nlinarith

lemma exp_set_bddAbove {t : ℝ} : BddAbove { x : ℝ | rexp x ≤ t } := by
  refine ⟨t - 1, ?_⟩
  intro x hx
  change rexp x ≤ t at hx
  linarith [one_add_le_rexp x]

lemma rexp_rlog {t : ℝ} (ht : 0 < t) : rexp (rlog t) = t := by
  rw [rlog, ite_eq_left ht]
  set S := { x : ℝ | rexp x ≤ t }
  set y := sSup S
  have hne : S.Nonempty := exp_set_nonempty ht
  have hbd : BddAbove S := exp_set_bddAbove
  rcases lt_trichotomy (rexp y) t with hlt | heq | hgt
  · exfalso
    set h := (t - rexp y) / (2 * t)
    have hh0 : 0 < h := div_pos (by linarith) (by linarith)
    have hh1 : h < 1 := by
      rw [div_lt_one (by linarith)]
      linarith [rexp_pos y]
    have hbound : (1 - h) * rexp h ≤ 1 := by
      rw [rexp, ite_eq_left (le_of_lt hh0)]
      exact one_sub_mul_expPos_le_one (le_of_lt hh0) hh1
    have h1h : 0 < 1 - h := by linarith
    have hexp_h : rexp h ≤ (1 - h)⁻¹ := by
      rw [← one_div, le_div_iff₀ h1h]; linarith
    have hyh : rexp (y + h) ≤ t := by
      rw [rexp_add]
      calc rexp y * rexp h ≤ rexp y * (1 - h)⁻¹ :=
            mul_le_mul_of_nonneg_left hexp_h (le_of_lt (rexp_pos y))
        _ ≤ t := by
            rw [mul_inv_le_iff₀ h1h]
            have : t * (1 - h) = (t + rexp y) / 2 := by
              dsimp [h]; field_simp; ring
            linarith
    have hmem : y + h ∈ S := hyh
    have hle : y + h ≤ y := le_csSup hbd hmem
    linarith
  · exact heq
  · exfalso
    set h := (rexp y - t) / (2 * rexp y)
    have hypos : 0 < rexp y := rexp_pos y
    have hh0 : 0 < h := div_pos (by linarith) (by linarith)
    have hh1 : h < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    have hbound : (1 - h) * rexp h ≤ 1 := by
      rw [rexp, ite_eq_left (le_of_lt hh0)]
      exact one_sub_mul_expPos_le_one (le_of_lt hh0) hh1
    have h1h : 0 < 1 - h := by linarith
    have hexp_h : rexp h ≤ (1 - h)⁻¹ := by
      rw [← one_div, le_div_iff₀ h1h]; linarith
    have hyh : t < rexp (y - h) := by
      rw [sub_eq_add_neg, rexp_add, rexp_neg]
      have hcalc : t * rexp h < rexp y := by
        calc t * rexp h ≤ t * (1 - h)⁻¹ :=
              mul_le_mul_of_nonneg_left hexp_h (le_of_lt ht)
          _ < rexp y := by
              rw [mul_inv_lt_iff₀ h1h]
              have : rexp y * (1 - h) = (rexp y + t) / 2 := by
                dsimp [h]; field_simp; ring
              linarith
      rw [lt_mul_inv_iff₀ (rexp_pos h)]
      exact hcalc
    have hub : y ≤ y - h := by
      apply csSup_le hne
      intro x hx
      change rexp x ≤ t at hx
      exact le_of_lt (rexp_lt_rexp.mp (lt_of_le_of_lt hx hyh))
    linarith

lemma rlog_rexp (x : ℝ) : rlog (rexp x) = x :=
  rexp_inj.mp (rexp_rlog (rexp_pos x))

lemma rlog_one : rlog 1 = 0 := by
  rw [← rexp_zero, rlog_rexp]

lemma rlog_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rlog (a * b) = rlog a + rlog b := by
  apply rexp_inj.mp
  rw [rexp_rlog (mul_pos ha hb), rexp_add, rexp_rlog ha, rexp_rlog hb]

lemma rlog_inv {a : ℝ} (ha : 0 < a) : rlog a⁻¹ = -rlog a := by
  apply rexp_inj.mp
  rw [rexp_rlog (inv_pos.mpr ha), rexp_neg, rexp_rlog ha]

lemma rlog_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rlog (a / b) = rlog a - rlog b := by
  rw [div_eq_mul_inv, rlog_mul ha (inv_pos.mpr hb), rlog_inv hb, sub_eq_add_neg]

lemma rlog_pow {a : ℝ} (ha : 0 < a) (k : ℕ) : rlog (a ^ k) = (k : ℝ) * rlog a := by
  induction k with
  | zero => simp [rlog_one]
  | succ k ih =>
    rw [pow_succ, rlog_mul (pow_pos ha k) ha, ih]
    push_cast
    ring

lemma rlog_le_sub_one {t : ℝ} (ht : 0 < t) : rlog t ≤ t - 1 := by
  linarith [one_add_le_rexp (rlog t), rexp_rlog ht]

lemma rlog_lt_rlog {a b : ℝ} (ha : 0 < a) (hab : a < b) : rlog a < rlog b := by
  rw [← rexp_lt_rexp, rexp_rlog ha, rexp_rlog (lt_trans ha hab)]
  exact hab

lemma rlog_le_rlog {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : rlog a ≤ rlog b := by
  rw [← rexp_le_rexp, rexp_rlog ha, rexp_rlog (lt_of_lt_of_le ha hab)]
  exact hab

lemma rlog_pos {t : ℝ} (ht : 1 < t) : 0 < rlog t := by
  rw [← rlog_one]
  exact rlog_lt_rlog zero_lt_one ht

end RealExpLog

/-!
## Section 1: Finite Causal DAG Infrastructure & Generalized Adjustment Criterion
-/

section DAGCore

/-- A finite causal DAG on `n` observed vertices (`Fin n`) and `m` latent vertices (`Fin m`),
witnessed by a strict topological ranking `topo`. -/
structure CausalDAG (n m : ℕ) where
  /-- Out-neighbor edge set of each vertex in `CausalDAG`. -/
  edgeSet : Fin n ⊕ Fin m → Set (Fin n ⊕ Fin m)
  /-- Field `topo` of `CausalDAG`. -/
  topo : Fin n ⊕ Fin m → ℕ
  acyclic : ∀ u v, v ∈ edgeSet u → topo u < topo v

/-- Directed edge predicate `v ∈ G.edgeSet u` of a `CausalDAG`. -/
def CausalDAG.edge {n m : ℕ} (G : CausalDAG n m) (u v : Fin n ⊕ Fin m) : Prop :=
  v ∈ G.edgeSet u

variable {W : Type*}

/-- Directed reachability (reflexive-transitive closure). -/
abbrev Reaches (R : W → W → Prop) (u v : W) : Prop :=
  Relation.ReflTransGen R u v

/-- Undirected adjacency in `R`. -/
def Adj (R : W → W → Prop) (u v : W) : Prop :=
  R u v ∨ R v u

lemma Adj.symm {R : W → W → Prop} {u v : W} (h : Adj R u v) : Adj R v u :=
  Or.symm h

/-- Ancestors of a set `A` under relation `R` (reflexive). -/
def an (R : W → W → Prop) (A : Set W) : Set W :=
  { u | ∃ a ∈ A, Reaches R u a }

/-- Descendants of a set `A` under relation `R` (reflexive). -/
def de (R : W → W → Prop) (A : Set W) : Set W :=
  { v | ∃ a ∈ A, Reaches R a v }

lemma subset_an (R : W → W → Prop) (A : Set W) : A ⊆ an R A :=
  fun a ha => ⟨a, ha, Relation.ReflTransGen.refl⟩

lemma subset_de (R : W → W → Prop) (A : Set W) : A ⊆ de R A :=
  fun a ha => ⟨a, ha, Relation.ReflTransGen.refl⟩

lemma an_mono {R₁ R₂ : W → W → Prop} {A₁ A₂ : Set W}
    (hR : ∀ u v, R₁ u v → R₂ u v) (hA : A₁ ⊆ A₂) :
    an R₁ A₁ ⊆ an R₂ A₂ := by
  rintro u ⟨a, ha, hreach⟩
  exact ⟨a, hA ha, Relation.ReflTransGen.mono hR u a hreach⟩

lemma an_trans {R : W → W → Prop} {A : Set W} {u v : W}
    (huv : Reaches R u v) (hv : v ∈ an R A) : u ∈ an R A := by
  rcases hv with ⟨a, ha, hva⟩
  exact ⟨a, ha, huv.trans hva⟩

/-- Lemma L1.1: Basic consequences of strict topological acyclicity. -/
lemma acyclic_irrefl {R : W → W → Prop} {topo : W → ℕ}
    (hac : ∀ u v, R u v → topo u < topo v) (u : W) : ¬ R u u :=
  fun h => lt_irrefl _ (hac u u h)

lemma acyclic_asymm {R : W → W → Prop} {topo : W → ℕ}
    (hac : ∀ u v, R u v → topo u < topo v) {u v : W} (h : R u v) : ¬ R v u :=
  fun h' => lt_asymm (hac u v h) (hac v u h')

lemma reaches_topo_le {R : W → W → Prop} {topo : W → ℕ}
    (hac : ∀ u v, R u v → topo u < topo v) {u v : W} (h : Reaches R u v) :
    topo u ≤ topo v := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact le_trans ih (le_of_lt (hac _ _ hstep))

lemma reaches_topo_lt {R : W → W → Prop} {topo : W → ℕ}
    (hac : ∀ u v, R u v → topo u < topo v) {u v : W} (h : Reaches R u v) (hne : u ≠ v) :
    topo u < topo v := by
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd rfl hne
  | head hstep hrest =>
    exact lt_of_lt_of_le (hac _ _ hstep) (reaches_topo_le hac hrest)

lemma reaches_antisymm {R : W → W → Prop} {topo : W → ℕ}
    (hac : ∀ u v, R u v → topo u < topo v) {u v : W}
    (h1 : Reaches R u v) (h2 : Reaches R v u) : u = v := by
  by_contra hne
  have hlt := reaches_topo_lt hac h1 hne
  have hle := reaches_topo_le hac h2
  omega

/-- Inductive undirected walks in `R`. -/
inductive DAGWalk (R : W → W → Prop) : W → W → Type _ where
  | nil {u : W} : DAGWalk R u u
  | cons {u v w : W} (h : Adj R u v) (p : DAGWalk R v w) : DAGWalk R u w

namespace DAGWalk

/-- Auxiliary definition `length`. -/
def length {R : W → W → Prop} : {u v : W} → DAGWalk R u v → ℕ
  | _, _, .nil => 0
  | _, _, .cons _ p => p.length + 1

/-- Auxiliary definition `support`. -/
def support {R : W → W → Prop} : {u v : W} → DAGWalk R u v → List W
  | u, _, .nil => [u]
  | u, _, .cons _ p => u :: p.support

/-- Auxiliary definition `IsSimple`. -/
def IsSimple {R : W → W → Prop} {u v : W} (w : DAGWalk R u v) : Prop :=
  w.support.Nodup

/-- Auxiliary definition `append`. -/
def append {R : W → W → Prop} : {u v w : W} → DAGWalk R u v → DAGWalk R v w → DAGWalk R u w
  | _, _, _, .nil, q => q
  | _, _, _, .cons h p, q => .cons h (p.append q)

/-- Auxiliary definition `reverse`. -/
def reverse {R : W → W → Prop} : {u v : W} → DAGWalk R u v → DAGWalk R v u
  | _, _, .nil => .nil
  | _, _, .cons h p => p.reverse.append (.cons h.symm .nil)

/-- Auxiliary definition `map`. -/
def map {R₁ R₂ : W → W → Prop} (hsub : ∀ u v, R₁ u v → R₂ u v) :
    {u v : W} → DAGWalk R₁ u v → DAGWalk R₂ u v
  | _, _, .nil => .nil
  | _, _, .cons h p =>
    .cons (h.elim (fun h1 => Or.inl (hsub _ _ h1)) (fun h2 => Or.inr (hsub _ _ h2))) (p.map hsub)

@[simp] lemma length_nil {R : W → W → Prop} {u : W} : (DAGWalk.nil (R := R) (u := u)).length = 0 :=
  rfl
@[simp] lemma length_cons {R : W → W → Prop} {u v w : W} (h : Adj R u v) (p : DAGWalk R v w) :
    (DAGWalk.cons h p).length = p.length + 1 := rfl
@[simp] lemma length_append {R : W → W → Prop} {u v w : W} (p : DAGWalk R u v) (q : DAGWalk R v w) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil => simp [append]
  | cons _ _ ih => simp [append, ih]; omega

@[simp] lemma append_nil {R : W → W → Prop} {u v : W} (p : DAGWalk R u v) :
    p.append .nil = p := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [append, ih]

@[simp] lemma append_assoc {R : W → W → Prop} {a b c d : W}
    (p : DAGWalk R a b) (q : DAGWalk R b c) (r : DAGWalk R c d) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [append, ih]

@[simp] lemma length_reverse {R : W → W → Prop} {u v : W} (p : DAGWalk R u v) :
    p.reverse.length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [reverse, ih]

lemma reverse_append {R : W → W → Prop} {a b c : W} (p : DAGWalk R a b) (q : DAGWalk R b c) :
    (p.append q).reverse = q.reverse.append p.reverse := by
  induction p with
  | nil => simp [append, reverse]
  | cons h p ih => simp [append, reverse, ih]

lemma start_mem_support {R : W → W → Prop} {u v : W} (p : DAGWalk R u v) : u ∈ p.support := by
  cases p <;> simp [support]

lemma end_mem_support {R : W → W → Prop} {u v : W} (p : DAGWalk R u v) : v ∈ p.support := by
  induction p with
  | nil => simp [support]
  | cons _ _ ih => simp [support, ih]

lemma mem_support_append {R : W → W → Prop} {a b c : W} (p : DAGWalk R a b) (q : DAGWalk R b c)
    {x : W} : x ∈ (p.append q).support ↔ x ∈ p.support ∨ x ∈ q.support := by
  induction p with
  | nil =>
    simp only [append, support, List.mem_singleton]
    constructor
    · intro h; exact Or.inr h
    · rintro (rfl | h)
      · exact q.start_mem_support
      · exact h
  | cons _ p ih =>
    simp only [append, support, List.mem_cons, ih]
    tauto

/-- First-edge and last-edge arrow orientation predicates. -/
def StartsFwd {R : W → W → Prop} : {u v : W} → DAGWalk R u v → Prop
  | _, _, .nil => False
  | u, _, .cons (v := v) _ _ => R u v

/-- Auxiliary definition `StartsBwd`. -/
def StartsBwd {R : W → W → Prop} : {u v : W} → DAGWalk R u v → Prop
  | _, _, .nil => False
  | u, _, .cons (v := v) _ _ => R v u

/-- Auxiliary definition `EndsFwd`. -/
def EndsFwd {R : W → W → Prop} : {u v : W} → DAGWalk R u v → Prop
  | _, _, .nil => False
  | u, v, .cons _ .nil => R u v
  | _, _, .cons _ (.cons h r) => EndsFwd (.cons h r)

/-- Auxiliary definition `EndsBwd`. -/
def EndsBwd {R : W → W → Prop} : {u v : W} → DAGWalk R u v → Prop
  | _, _, .nil => False
  | u, v, .cons _ .nil => R v u
  | _, _, .cons _ (.cons h r) => EndsBwd (.cons h r)

lemma startsFwd_or_bwd {R : W → W → Prop} {u v : W} :
    (w : DAGWalk R u v) → 0 < w.length → w.StartsFwd ∨ w.StartsBwd
  | .nil, h => absurd h (Nat.lt_irrefl 0)
  | .cons h _, _ => h

lemma endsFwd_or_bwd {R : W → W → Prop} {u v : W} :
    (w : DAGWalk R u v) → 0 < w.length → w.EndsFwd ∨ w.EndsBwd
  | .nil, h => absurd h (Nat.lt_irrefl 0)
  | .cons h .nil, _ => h
  | .cons _ (.cons h r), _ => endsFwd_or_bwd (.cons h r) (Nat.succ_pos _)

lemma startsFwd_append {R : W → W → Prop} {a b c : W} {p : DAGWalk R a b} (hp : 0 < p.length)
    (q : DAGWalk R b c) : (p.append q).StartsFwd ↔ p.StartsFwd := by
  cases p with
  | nil => exact absurd hp (Nat.lt_irrefl 0)
  | cons _ _ => rfl

lemma startsBwd_append {R : W → W → Prop} {a b c : W} {p : DAGWalk R a b} (hp : 0 < p.length)
    (q : DAGWalk R b c) : (p.append q).StartsBwd ↔ p.StartsBwd := by
  cases p with
  | nil => exact absurd hp (Nat.lt_irrefl 0)
  | cons _ _ => rfl

lemma endsFwd_append {R : W → W → Prop} {a b c : W} (p : DAGWalk R a b) {q : DAGWalk R b c}
    (hq : 0 < q.length) : (p.append q).EndsFwd ↔ q.EndsFwd := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    cases p with
    | nil =>
      cases q with
      | nil => exact absurd hq (Nat.lt_irrefl 0)
      | cons _ _ => rfl
    | cons _ _ => exact ih hq

lemma endsBwd_append {R : W → W → Prop} {a b c : W} (p : DAGWalk R a b) {q : DAGWalk R b c}
    (hq : 0 < q.length) : (p.append q).EndsBwd ↔ q.EndsBwd := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    cases p with
    | nil =>
      cases q with
      | nil => exact absurd hq (Nat.lt_irrefl 0)
      | cons _ _ => rfl
    | cons _ _ => exact ih hq

lemma startsBwd_reverse {R : W → W → Prop} {u v : W} (p : DAGWalk R u v) :
    p.reverse.StartsBwd ↔ p.EndsFwd := by
  induction p with
  | nil => simp [reverse, StartsBwd, EndsFwd]
  | cons h p ih =>
    cases p with
    | nil => simp [reverse, append, StartsBwd, EndsFwd]
    | cons h2 r =>
      have hlen : 0 < (cons h2 r).reverse.length := by simp
      rw [reverse, startsBwd_append hlen]
      exact ih

lemma startsFwd_reverse {R : W → W → Prop} {u v : W} (p : DAGWalk R u v) :
    p.reverse.StartsFwd ↔ p.EndsBwd := by
  induction p with
  | nil => simp [reverse, StartsFwd, EndsBwd]
  | cons h p ih =>
    cases p with
    | nil => simp [reverse, append, StartsFwd, EndsBwd]
    | cons h2 r =>
      have hlen : 0 < (cons h2 r).reverse.length := by simp
      rw [reverse, startsFwd_append hlen]
      exact ih

lemma endsFwd_reverse {R : W → W → Prop} {u v : W} (p : DAGWalk R u v) :
    p.reverse.EndsFwd ↔ p.StartsBwd := by
  cases p with
  | nil => simp [reverse, EndsFwd, StartsBwd]
  | cons h p =>
    rw [reverse, endsFwd_append p.reverse (q := .cons h.symm .nil) (Nat.succ_pos 0)]
    rfl

lemma endsBwd_reverse {R : W → W → Prop} {u v : W} (p : DAGWalk R u v) :
    p.reverse.EndsBwd ↔ p.StartsFwd := by
  cases p with
  | nil => simp [reverse, EndsBwd, StartsFwd]
  | cons h p =>
    rw [reverse, endsBwd_append p.reverse (q := .cons h.symm .nil) (Nat.succ_pos 0)]
    rfl

open Classical in
/-- Unified internal-vertex openness predicate on walks. -/
def IsOpenWith (R : W → W → Prop) (Coll NonColl : W → Prop) : {u v : W} → DAGWalk R u v → Prop
  | _, _, .nil => True
  | _, _, .cons _ .nil => True
  | u, _, .cons (v := v) _ (.cons (v := x) h₂ rest) =>
      (if R u v ∧ R x v then Coll v else NonColl v) ∧
      IsOpenWith R Coll NonColl (.cons h₂ rest)

lemma isOpenWith_mono {R : W → W → Prop} {C₁ C₂ N₁ N₂ : W → Prop}
    (hC : ∀ v, C₁ v → C₂ v) (hN : ∀ v, N₁ v → N₂ v) :
    {u v : W} → (w : DAGWalk R u v) → IsOpenWith R C₁ N₁ w → IsOpenWith R C₂ N₂ w
  | _, _, .nil, _ => trivial
  | _, _, .cons _ .nil, _ => trivial
  | _, _, .cons (v := _) _ (.cons (v := _) h₂ rest), h =>
    ⟨by
      have hhead := h.1
      split_ifs at hhead ⊢
      · exact hC _ hhead
      · exact hN _ hhead,
     isOpenWith_mono hC hN (.cons h₂ rest) h.2⟩

open Classical in
lemma isOpenWith_append_iff {R : W → W → Prop} {Coll NonColl : W → Prop}
    {a b c : W} {p : DAGWalk R a b} {q : DAGWalk R b c}
    (hp : 0 < p.length) (hq : 0 < q.length) :
    IsOpenWith R Coll NonColl (p.append q) ↔
      IsOpenWith R Coll NonColl p ∧ IsOpenWith R Coll NonColl q ∧
      (if p.EndsFwd ∧ q.StartsBwd then Coll b else NonColl b) := by
  induction p with
  | nil => exact absurd hp (Nat.lt_irrefl 0)
  | cons h₁ p ih =>
    cases p with
    | nil =>
      cases q with
      | nil => exact absurd hq (Nat.lt_irrefl 0)
      | cons h₂ r =>
        simp only [append, IsOpenWith, EndsFwd, StartsBwd, true_and]
        tauto
    | cons h₂ r =>
      have hp' : 0 < (cons h₂ r).length := Nat.succ_pos _
      simp only [append, IsOpenWith, EndsFwd]
      have hih := ih (q := q) hp' hq
      rw [append] at hih
      rw [hih]
      tauto

lemma isOpenWith_reverse_iff {R : W → W → Prop} {Coll NonColl : W → Prop}
    {u v : W} (p : DAGWalk R u v) :
    IsOpenWith R Coll NonColl p.reverse ↔ IsOpenWith R Coll NonColl p := by
  induction p with
  | nil => simp [reverse, IsOpenWith]
  | cons h p ih =>
    rename_i u₁ v₁ w₁
    cases p with
    | nil => simp [reverse, append, IsOpenWith]
    | cons h₂ r =>
      rename_i x₁
      have hp' : 0 < (cons h₂ r).reverse.length := by simp
      have h1 : 0 < (cons h.symm nil).length := Nat.succ_pos _
      rw [reverse, isOpenWith_append_iff hp' h1, ih]
      simp only [IsOpenWith, StartsBwd]
      by_cases h1' : R u₁ v₁ <;> by_cases h2' : R x₁ v₁ <;>
        simp [h1', h2', endsFwd_reverse, StartsBwd] <;> tauto

/-- Every internal vertex of `w` satisfies `P`. -/
def InternalSatisfies {R : W → W → Prop} (P : W → Prop) : {u v : W} → DAGWalk R u v → Prop
  | _, _, .nil => True
  | _, _, .cons _ .nil => True
  | _, _, .cons (v := v) _ (.cons h₂ rest) => P v ∧ InternalSatisfies P (.cons h₂ rest)

lemma internalSatisfies_eq_isOpenWith {R : W → W → Prop} (P : W → Prop) {u v : W}
    (w : DAGWalk R u v) :
    InternalSatisfies P w ↔ IsOpenWith R P P w := by
  induction w with
  | nil => simp [InternalSatisfies, IsOpenWith]
  | cons h p ih =>
    cases p with
    | nil => simp [InternalSatisfies, IsOpenWith]
    | cons h₂ r => simp [InternalSatisfies, IsOpenWith, ih]

lemma internalSatisfies_append_iff {R : W → W → Prop} {P : W → Prop}
    {a b c : W} {p : DAGWalk R a b} {q : DAGWalk R b c}
    (hp : 0 < p.length) (hq : 0 < q.length) :
    InternalSatisfies P (p.append q) ↔ InternalSatisfies P p ∧ InternalSatisfies P q ∧ P b := by
  simp only [internalSatisfies_eq_isOpenWith, isOpenWith_append_iff hp hq, ite_self]

lemma internalSatisfies_reverse_iff {R : W → W → Prop} {P : W → Prop}
    {u v : W} (p : DAGWalk R u v) :
    InternalSatisfies P p.reverse ↔ InternalSatisfies P p := by
  simp only [internalSatisfies_eq_isOpenWith, isOpenWith_reverse_iff]

lemma split_at_mem_support {R : W → W → Prop} {a b x : W} (w : DAGWalk R a b)
    (hx : x ∈ w.support) :
    ∃ (p : DAGWalk R a x) (q : DAGWalk R x b), w = p.append q := by
  induction w with
  | nil =>
    simp only [support, List.mem_singleton] at hx
    subst hx
    exact ⟨.nil, .nil, rfl⟩
  | cons h rest ih =>
    simp only [support, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact ⟨.nil, .cons h rest, rfl⟩
    · rcases ih hx' with ⟨p, q, rfl⟩
      exact ⟨.cons h p, q, rfl⟩

lemma exists_cycle_of_not_nodup {R : W → W → Prop} {a b : W} (w : DAGWalk R a b)
    (hnd : ¬ w.support.Nodup) :
    ∃ (v : W) (p : DAGWalk R a v) (q : DAGWalk R v v) (r : DAGWalk R v b),
      0 < q.length ∧ w = p.append (q.append r) := by
  induction w with
  | nil => exact absurd (List.nodup_singleton _) hnd
  | cons h rest ih =>
    rename_i u₁ v₁ w₁
    rw [support, List.nodup_cons] at hnd
    push Not at hnd
    by_cases hmem : u₁ ∈ rest.support
    · rcases split_at_mem_support rest hmem with ⟨q₁, r, rfl⟩
      exact ⟨u₁, .nil, .cons h q₁, r, Nat.succ_pos _, rfl⟩
    · rcases ih (hnd hmem) with ⟨v, p, q, r, hq, rfl⟩
      exact ⟨v, .cons h p, q, r, hq, rfl⟩

/-- Split a walk at its FIRST internal vertex satisfying `P` (if any). -/
lemma split_first_internal {R : W → W → Prop} (P : W → Prop) {a b : W} (w : DAGWalk R a b) :
    InternalSatisfies (fun v => ¬ P v) w ∨
    ∃ (v : W) (p : DAGWalk R a v) (q : DAGWalk R v b),
      0 < p.length ∧ 0 < q.length ∧ P v ∧
      InternalSatisfies (fun x => ¬ P x) p ∧ w = p.append q := by
  induction w with
  | nil => exact Or.inl trivial
  | cons h₁ rest ih =>
    rename_i u₁ v₁ w₁
    cases rest with
    | nil => exact Or.inl trivial
    | cons h₂ r =>
      by_cases hv : P v₁
      · exact Or.inr ⟨v₁, .cons h₁ .nil, .cons h₂ r, Nat.succ_pos _, Nat.succ_pos _, hv, trivial,
          rfl⟩
      · rcases ih with hsat | ⟨v, p, q, hp, hq, hPv, hnp, heq⟩
        · exact Or.inl ⟨hv, hsat⟩
        · refine Or.inr ⟨v, .cons h₁ p, q, Nat.succ_pos _, hq, hPv, ?_, by rw [heq]; rfl⟩
          cases p with
          | nil => exact absurd hp (Nat.lt_irrefl 0)
          | cons _ _ => exact ⟨hv, hnp⟩

/-- Any walk with all edges forward witnesses `Reaches`. -/
def AllFwd {R : W → W → Prop} : {u v : W} → DAGWalk R u v → Prop
  | _, _, .nil => True
  | u, _, .cons (v := v) _ rest => R u v ∧ AllFwd rest

lemma allFwd_append {R : W → W → Prop} {x y z : W} {p : DAGWalk R x y} {q : DAGWalk R y z}
    (hp : AllFwd p) (hq : AllFwd q) : AllFwd (p.append q) := by
  induction p with
  | nil => exact hq
  | cons _ _ ih => exact ⟨hp.1, ih hp.2 hq⟩

lemma exists_allFwd_of_reaches {R : W → W → Prop} {a b : W} (h : Reaches R a b) :
    ∃ w : DAGWalk R a b, AllFwd w := by
  induction h with
  | refl => exact ⟨.nil, trivial⟩
  | tail _ hstep ih =>
    rcases ih with ⟨w, hw⟩
    exact ⟨w.append (.cons (Or.inl hstep) .nil), allFwd_append hw ⟨hstep, trivial⟩⟩

lemma allFwd_reaches {R : W → W → Prop} {u v : W} {w : DAGWalk R u v} (hf : AllFwd w) :
    Reaches R u v := by
  induction w with
  | nil => exact Relation.ReflTransGen.refl
  | cons _ _ ih => exact Relation.ReflTransGen.head hf.1 (ih hf.2)

lemma allFwd_of_colliderFree_startsFwd {R : W → W → Prop} {topo : W → ℕ}
    (_hac : ∀ u v, R u v → topo u < topo v) {u v : W} {w : DAGWalk R u v}
    (hcf : IsOpenWith R (fun _ => False) (fun _ => True) w) (hs : w.StartsFwd) :
    AllFwd w := by
  induction w with
  | nil => exact absurd hs id
  | cons h₁ rest ih =>
    rename_i u₁ v₁ w₁
    cases rest with
    | nil => exact ⟨hs, trivial⟩
    | cons h₂ r =>
      rename_i x₁
      dsimp [IsOpenWith] at hcf
      have hnotcoll : ¬ (R u₁ v₁ ∧ R x₁ v₁) := by
        intro hc
        rw [ite_eq_left hc] at hcf
        exact hcf.1
      have hnext : R v₁ x₁ := by
        rcases h₂ with hfwd | hbwd
        · exact hfwd
        · exact absurd ⟨hs, hbwd⟩ hnotcoll
      exact ⟨hs, ih hcf.2 hnext⟩

/-- Any walk starting with `→` and ending with `←` has an internal collider reachable from its
start. -/
lemma exists_collider_of_startsFwd_endsBwd {R : W → W → Prop} {topo : W → ℕ}
    (hac : ∀ u v, R u v → topo u < topo v) {Coll NonColl : W → Prop}
    {u v : W} (w : DAGWalk R u v)
    (hopen : IsOpenWith R Coll NonColl w) (hs : w.StartsFwd) (he : w.EndsBwd) :
    ∃ c, Reaches R u c ∧ Coll c := by
  induction w with
  | nil => exact absurd hs id
  | cons h₁ rest ih =>
    rename_i u₁ v₁ w₁
    cases rest with
    | nil => exact absurd he (acyclic_asymm hac hs)
    | cons h₂ r =>
      rename_i x₁
      dsimp [IsOpenWith] at hopen
      rcases h₂ with hfwd | hbwd
      · rcases ih hopen.2 hfwd he with ⟨c, hreach, hC⟩
        exact ⟨c, Relation.ReflTransGen.head hs hreach, hC⟩
      · have hc : R u₁ v₁ ∧ R x₁ v₁ := ⟨hs, hbwd⟩
        rw [ite_eq_left hc] at hopen
        exact ⟨v₁, Relation.ReflTransGen.single hs, hopen.1⟩

/-- Directed forward walk from `a` to `b` whose vertices (except possibly `b`) avoid `Avoid`,
constructed from `Reaches R a b` via minimum-length directed path. -/
lemma exists_dir_walk_avoid_of_reaches {R : W → W → Prop} {a b : W} {P : W → Prop}
    (hreach : Reaches R a b) (hb : P b) (ha : ¬ P a) :
    ∃ (c : W) (w : DAGWalk R a c),
      0 < w.length ∧ AllFwd w ∧ P c ∧
      (∀ x ∈ w.support, x ≠ c → ¬ P x) ∧ InternalSatisfies (fun x => ¬ P x) w := by
  suffices ∀ k (a' c' : W) (w : DAGWalk R a' c'),
      w.length ≤ k → AllFwd w → P c' → ¬ P a' →
      ∃ (c : W) (w' : DAGWalk R a' c),
        0 < w'.length ∧ AllFwd w' ∧ P c ∧
        (∀ x ∈ w'.support, x ≠ c → ¬ P x) ∧ InternalSatisfies (fun x => ¬ P x) w' by
    rcases exists_allFwd_of_reaches hreach with ⟨w0, hall⟩
    exact this w0.length a b w0 le_rfl hall hb ha
  intro k
  induction k with
  | zero =>
    intro a' c' w hlen _ hc' ha'
    cases w with
    | nil => exact absurd hc' ha'
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro a' c' w hlen hall hc' ha'
    cases w with
    | nil => exact absurd hc' ha'
    | cons h₁ rest =>
      rename_i v'
      by_cases hv : P v'
      · refine ⟨v', .cons h₁ .nil, Nat.succ_pos 0, ⟨hall.1, trivial⟩, hv, ?_, trivial⟩
        intro x hx hne
        simp only [support, List.mem_cons] at hx
        rcases hx with rfl | rfl | hx_nil
        · exact ha'
        · exact absurd rfl hne
        · cases hx_nil
      · have hlen' : rest.length ≤ k := by simp at hlen; omega
        rcases ih v' c' rest hlen' hall.2 hc' hv with ⟨c, w', hpos, hall', hPc, hsupp, hint⟩
        refine ⟨c, .cons h₁ w', Nat.succ_pos _, ⟨hall.1, hall'⟩, hPc, ?_, ?_⟩
        · intro x hx hne
          simp only [support, List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact ha'
          · exact hsupp x hx' hne
        · cases w' with
          | nil => exact absurd hpos (Nat.lt_irrefl 0)
          | cons _ _ => exact ⟨hv, hint⟩

lemma startsFwd_not_bwd {R : W → W → Prop} {topo : W → ℕ}
    (hac : ∀ u v, R u v → topo u < topo v) {u v : W} {w : DAGWalk R u v}
    (hsf : w.StartsFwd) : ¬ w.StartsBwd := by
  cases w with
  | nil => exact absurd hsf id
  | cons _ _ => exact acyclic_asymm hac hsf

lemma endsFwd_not_bwd {R : W → W → Prop} {topo : W → ℕ}
    (hac : ∀ u v, R u v → topo u < topo v) {u v : W} {w : DAGWalk R u v}
    (hef : w.EndsFwd) : ¬ w.EndsBwd := by
  induction w with
  | nil => exact absurd hef id
  | cons _ rest ih =>
    cases rest with
    | nil => exact acyclic_asymm hac hef
    | cons _ _ => exact ih hef

lemma allFwd_startsFwd {R : W → W → Prop} {u v : W} {w : DAGWalk R u v}
    (hl : 0 < w.length) (hf : w.AllFwd) : w.StartsFwd := by
  cases w with
  | nil => exact absurd hl (Nat.lt_irrefl 0)
  | cons _ _ => exact hf.1

lemma allFwd_endsFwd {R : W → W → Prop} {u v : W} {w : DAGWalk R u v}
    (hl : 0 < w.length) (hf : w.AllFwd) : w.EndsFwd := by
  induction w with
  | nil => exact absurd hl (Nat.lt_irrefl 0)
  | cons _ rest ih =>
    cases rest with
    | nil => exact hf.1
    | cons _ _ => exact ih (Nat.succ_pos _) hf.2

lemma allFwd_append_left {R : W → W → Prop} {a b c : W} {p : DAGWalk R a b} {q : DAGWalk R b c}
    (hf : (p.append q).AllFwd) : p.AllFwd := by
  induction p with
  | nil => trivial
  | cons _ _ ih => exact ⟨hf.1, ih hf.2⟩

lemma allFwd_isOpenWith {R : W → W → Prop} {topo : W → ℕ}
    (hac : ∀ u v, R u v → topo u < topo v) {C N : W → Prop} {u v : W} {w : DAGWalk R u v}
    (hf : w.AllFwd) (hi : InternalSatisfies N w) : IsOpenWith R C N w := by
  induction w with
  | nil => trivial
  | @cons u₁ v₁ _ _ rest ih =>
    cases rest with
    | nil => trivial
    | @cons _ x₁ _ _ _ =>
      dsimp [IsOpenWith]
      have hnc : ¬ (R u₁ v₁ ∧ R x₁ v₁) := fun hc => acyclic_asymm hac hf.2.1 hc.2
      rw [ite_eq_right hnc]
      exact ⟨hi.1, ih hf.2 hi.2⟩


end DAGWalk
end DAGCore
end SolveAll.RobustConfounderSelectionElicitation

end

end Papers.robust_confounder_elicitation
