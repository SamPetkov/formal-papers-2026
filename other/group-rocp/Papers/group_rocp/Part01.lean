module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Decision-Optimal Conformal Prediction Sets under Group-, Label-, and
Localized-Conditional Guarantees",
Hexagon 2612.01048v1 (30 November 2026), https://hexagonmath.org/2612.01048v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/group-rocp-lean/tree/79d1c9dd4ef29f8d925ca70cd71126a58a00d10d
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-!
# Decision-Optimal Conformal Prediction Sets under Group-, Label-, and Localized-Conditional
Guarantees (Part 1)

Part 1 of 6 of the Lean 4 formalization of Hexagon `2612.01048v1`.
-/

namespace Papers.group_rocp

@[expose] public section

open scoped BigOperators


namespace SolveAll.GroupLabelConditionalROCP

/-! ## Section 1: Basic Definitions, Exact Robust Minimax Loss (Lemma 1), and Sublevel Dominance
(Lemma 2) -/

/-- A discrete probability distribution on a finite type `ι`. -/
def IsProbDist {ι : Type*} [Fintype ι] (q : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ q i) ∧ (∑ i : ι, q i = 1)

/-- Point mass (Dirac delta) distribution at `i₀`. -/
def diracDist {ι : Type*} [DecidableEq ι] (i₀ : ι) : ι → ℝ :=
  fun i => if i = i₀ then 1 else 0

lemma isProbDist_dirac {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) :
    IsProbDist (diracDist i₀) := by
  refine ⟨fun i => ?_, ?_⟩
  · unfold diracDist; split_ifs <;> linarith
  · unfold diracDist; simp

lemma sum_dirac_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) (f : ι → ℝ) :
    ∑ i : ι, diracDist i₀ i * f i = f i₀ := by
  unfold diracDist
  simp

lemma sum_dirac_subset {ι : Type*} [DecidableEq ι] (S : Finset ι) (i₀ : ι) :
    ∑ i ∈ S, diracDist i₀ i = if i₀ ∈ S then 1 else 0 := by
  unfold diracDist
  simp

/-- The ambiguity set `{Q ∈ Δ(Y) : Q(S) ≥ 1 - α}` for robust in-set decision loss. -/
def feasibleDists {Y : Type*} [Fintype Y] (S : Finset Y) (α : ℝ) : Set (Y → ℝ) :=
  {q | IsProbDist q ∧ 1 - α ≤ ∑ y ∈ S, q y}

/-- Exact variational robust in-set decision loss
`L_S(a; α) := sup_{Q : Q(S) ≥ 1 - α} E_{Y ~ Q}[ℓ(a, Y)]`. -/
noncomputable def robustLoss {Y A : Type*} [Fintype Y] (ℓ : A → Y → ℝ)
    (S : Finset Y) (a : A) (α : ℝ) : ℝ :=
  sSup ((fun q => ∑ y : Y, q y * ℓ a y) '' feasibleDists S α)

/-- In-set supremum loss `ℓ_S^{in}(a) := max_{y ∈ S} ℓ(a, y)` for nonempty `S`. -/
noncomputable def lossIn {Y A : Type*} (ℓ : A → Y → ℝ)
    (S : Finset Y) (hS : S.Nonempty) (a : A) : ℝ :=
  S.sup' hS (fun y => ℓ a y)

/-- Out-of-set supremum loss `ℓ_S^{out}(a) := max_{y ∉ S} ℓ(a, y)`, with the
Wang & Dobriban convention `ℓ_Y^{out}(a) := ℓ_Y^{in}(a)` when `S = Y`. -/
noncomputable def lossOut {Y A : Type*} [Fintype Y] [DecidableEq Y] (ℓ : A → Y → ℝ)
    (S : Finset Y) (hS : S.Nonempty) (a : A) : ℝ :=
  if hSc : (Finset.univ \ S).Nonempty then
    (Finset.univ \ S).sup' hSc (fun y => ℓ a y)
  else
    lossIn ℓ S hS a

/-- Action-wise worst-case loss `M(a) := max_{y ∈ Y} ℓ(a, y)`. -/
noncomputable def maxLoss {Y A : Type*} [Fintype Y] [Nonempty Y] (ℓ : A → Y → ℝ) (a : A) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun y => ℓ a y)

/-- Global worst-case loss `M_max := max_{a ∈ A, y ∈ Y} ℓ(a, y)`. -/
noncomputable def Mmax {Y A : Type*} [Fintype Y] [Nonempty Y] [Fintype A] [Nonempty A]
    (ℓ : A → Y → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a => maxLoss ℓ a)

/-- Minimax full-set loss `M_min := min_{a ∈ A} max_{y ∈ Y} ℓ(a, y)`. -/
noncomputable def Mmin {Y A : Type*} [Fintype Y] [Nonempty Y] [Fintype A] [Nonempty A]
    (ℓ : A → Y → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun a => maxLoss ℓ a)

/-- Optimal robust decision risk `R(S; α) := min_{a ∈ A} L_S(a; α)`. -/
noncomputable def robustRisk {Y A : Type*} [Fintype Y] [Fintype A] [Nonempty A]
    (ℓ : A → Y → ℝ) (S : Finset Y) (α : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun a => robustLoss ℓ S a α)

lemma le_maxLoss {Y A : Type*} [Fintype Y] [Nonempty Y] (ℓ : A → Y → ℝ) (a : A) (y : Y) :
    ℓ a y ≤ maxLoss ℓ a :=
  Finset.le_sup' (fun y => ℓ a y) (Finset.mem_univ y)

lemma maxLoss_le_Mmax {Y A : Type*} [Fintype Y] [Nonempty Y] [Fintype A] [Nonempty A]
    (ℓ : A → Y → ℝ) (a : A) : maxLoss ℓ a ≤ Mmax ℓ :=
  Finset.le_sup' (fun a => maxLoss ℓ a) (Finset.mem_univ a)

lemma Mmin_le_maxLoss {Y A : Type*} [Fintype Y] [Nonempty Y] [Fintype A] [Nonempty A]
    (ℓ : A → Y → ℝ) (a : A) : Mmin ℓ ≤ maxLoss ℓ a :=
  Finset.inf'_le (fun a => maxLoss ℓ a) (Finset.mem_univ a)

lemma Mmin_nonneg {Y A : Type*} [Fintype Y] [Nonempty Y] [Fintype A] [Nonempty A]
    (ℓ : A → Y → ℝ) (hℓ : ∀ a y, 0 ≤ ℓ a y) : 0 ≤ Mmin ℓ := by
  unfold Mmin
  refine Finset.le_inf' Finset.univ_nonempty _ fun a _ => ?_
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  exact le_trans (hℓ a y₀) (le_maxLoss ℓ a y₀)

lemma Mmax_nonneg {Y A : Type*} [Fintype Y] [Nonempty Y] [Fintype A] [Nonempty A]
    (ℓ : A → Y → ℝ) (hℓ : ∀ a y, 0 ≤ ℓ a y) : 0 ≤ Mmax ℓ := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  exact le_trans (Mmin_nonneg ℓ hℓ) (le_trans (Mmin_le_maxLoss ℓ a₀) (maxLoss_le_Mmax ℓ a₀))

lemma lossIn_nonneg {Y A : Type*} (ℓ : A → Y → ℝ) (hℓ : ∀ a y, 0 ≤ ℓ a y)
    (S : Finset Y) (hS : S.Nonempty) (a : A) : 0 ≤ lossIn ℓ S hS a := by
  obtain ⟨y₀, hy₀⟩ := hS
  exact le_trans (hℓ a y₀) (Finset.le_sup' (fun y => ℓ a y) hy₀)

lemma lossIn_le_maxLoss {Y A : Type*} [Fintype Y] [Nonempty Y] (ℓ : A → Y → ℝ)
    (S : Finset Y) (hS : S.Nonempty) (a : A) : lossIn ℓ S hS a ≤ maxLoss ℓ a :=
  Finset.sup'_le hS _ fun y _ => le_maxLoss ℓ a y

lemma lossOut_le_maxLoss {Y A : Type*} [Fintype Y] [Nonempty Y] [DecidableEq Y] (ℓ : A → Y → ℝ)
    (S : Finset Y) (hS : S.Nonempty) (a : A) : lossOut ℓ S hS a ≤ maxLoss ℓ a := by
  unfold lossOut
  split_ifs with hSc
  · exact Finset.sup'_le hSc _ fun y _ => le_maxLoss ℓ a y
  · exact lossIn_le_maxLoss ℓ S hS a

/-- Witness W1 (part a): When `S = ∅` and `α < 1`, the feasible distribution set is empty. -/
theorem feasibleDists_empty_eq_empty {Y : Type*} [Fintype Y] {α : ℝ} (hα : α < 1) :
    feasibleDists (∅ : Finset Y) α = ∅ := by
  ext q
  simp only [feasibleDists, Set.mem_ofPred_eq, Finset.sum_empty, Set.mem_empty_iff_false, iff_false]
  intro h
  linarith [h.2]

open Classical in
/-- Witness W1 (part b): When `S = ∅` and `α = 1`, `L_∅(a; 1) = M(a)`. -/
theorem robustLoss_empty_one {Y A : Type*} [Fintype Y] [Nonempty Y]
    (ℓ : A → Y → ℝ) (a : A) :
    robustLoss ℓ (∅ : Finset Y) a 1 = maxLoss ℓ a := by
  unfold robustLoss
  apply le_antisymm
  · refine csSup_le ?_ ?_
    · obtain ⟨y₀⟩ := ‹Nonempty Y›
      refine ⟨∑ y, diracDist y₀ y * ℓ a y, diracDist y₀, ?_, rfl⟩
      exact ⟨isProbDist_dirac y₀, by simp⟩
    · rintro _ ⟨q, ⟨⟨hq0, hq1⟩, _⟩, rfl⟩
      calc
        ∑ y : Y, q y * ℓ a y ≤ ∑ y : Y, q y * maxLoss ℓ a := by
          refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (le_maxLoss ℓ a y) (hq0 y)
        _ = (∑ y : Y, q y) * maxLoss ℓ a := by rw [← Finset.sum_mul]
        _ = maxLoss ℓ a := by rw [hq1, one_mul]
  · obtain ⟨y₀, _, hy₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun y => ℓ a y)
    have hmem : ℓ a y₀ ∈ (fun q => ∑ y : Y, q y * ℓ a y) '' feasibleDists (∅ : Finset Y) 1 := by
      refine ⟨diracDist y₀, ⟨isProbDist_dirac y₀, by simp⟩, sum_dirac_mul y₀ (ℓ a)⟩
    have hbdd : BddAbove ((fun q => ∑ y : Y, q y * ℓ a y) '' feasibleDists (∅ : Finset Y) 1) := by
      refine ⟨maxLoss ℓ a, ?_⟩
      rintro _ ⟨q, ⟨⟨hq0, hq1⟩, _⟩, rfl⟩
      calc
        ∑ y : Y, q y * ℓ a y ≤ ∑ y : Y, q y * maxLoss ℓ a :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (le_maxLoss ℓ a y) (hq0 y)
        _ = maxLoss ℓ a := by rw [← Finset.sum_mul, hq1, one_mul]
    unfold maxLoss
    rw [hy₀]
    exact le_csSup hbdd hmem

/-- **Lemma 1(1): Exact Closed Form of Robust In-Set Decision Loss.**
For every nonempty `S ⊆ Y`, `a ∈ A`, and `α ∈ [0, 1]`,
`L_S(a; α) = ℓ_S^{in}(a) + α * max 0 (ℓ_S^{out}(a) - ℓ_S^{in}(a))`. -/
theorem robustLoss_eq_closed_form {Y A : Type*} [Fintype Y] [DecidableEq Y]
    (ℓ : A → Y → ℝ) (S : Finset Y) (hS : S.Nonempty) (a : A)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    robustLoss ℓ S a α =
      lossIn ℓ S hS a + α * max 0 (lossOut ℓ S hS a - lossIn ℓ S hS a) := by
  set lin := lossIn ℓ S hS a
  set lout := lossOut ℓ S hS a
  set rhs := lin + α * max 0 (lout - lin)
  have hupper : ∀ v ∈ (fun q => ∑ y : Y, q y * ℓ a y) '' feasibleDists S α, v ≤ rhs := by
    rintro _ ⟨q, ⟨⟨hq0, hq1⟩, hqS⟩, rfl⟩
    have hsplit : ∑ y : Y, q y * ℓ a y =
        (∑ y ∈ S, q y * ℓ a y) + ∑ y ∈ Finset.univ \ S, q y * ℓ a y := by
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      congr 1
      ext y
      simp
    have hSsum : ∑ y ∈ S, q y * ℓ a y ≤ (∑ y ∈ S, q y) * lin := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun y hy => ?_
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun y => ℓ a y) hy) (hq0 y)
    have hSc_prob : ∑ y ∈ Finset.univ \ S, q y = 1 - ∑ y ∈ S, q y := by
      have htot : (∑ y ∈ S, q y) + ∑ y ∈ Finset.univ \ S, q y = 1 := by
        rw [← Finset.sum_union Finset.disjoint_sdiff]
        have : S ∪ (Finset.univ \ S) = Finset.univ := by ext y; simp
        rw [this, hq1]
      linarith
    have hSc_nonneg : 0 ≤ ∑ y ∈ Finset.univ \ S, q y :=
      Finset.sum_nonneg fun y _ => hq0 y
    have hSc_le_α : ∑ y ∈ Finset.univ \ S, q y ≤ α := by linarith
    have hScsum : ∑ y ∈ Finset.univ \ S, q y * ℓ a y ≤ (∑ y ∈ Finset.univ \ S, q y) * lout := by
      by_cases hSc : (Finset.univ \ S).Nonempty
      · have hlout : lout = (Finset.univ \ S).sup' hSc (fun y => ℓ a y) := by
          simp only [lout, lossOut, dite_eq_left hSc]
        rw [hlout, Finset.sum_mul]
        refine Finset.sum_le_sum fun y hy => ?_
        exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun y => ℓ a y) hy) (hq0 y)
      · rw [Finset.not_nonempty_iff_eq_empty] at hSc
        simp [hSc]
    have hcomb : ∑ y : Y, q y * ℓ a y ≤
        lin + (∑ y ∈ Finset.univ \ S, q y) * (lout - lin) := by
      have h1 : ∑ y : Y, q y * ℓ a y ≤
          (∑ y ∈ S, q y) * lin + (∑ y ∈ Finset.univ \ S, q y) * lout := by
        linarith
      have h2 : (∑ y ∈ S, q y) * lin + (∑ y ∈ Finset.univ \ S, q y) * lout =
          lin + (∑ y ∈ Finset.univ \ S, q y) * (lout - lin) := by
        rw [show ∑ y ∈ S, q y = 1 - ∑ y ∈ Finset.univ \ S, q y by linarith]
        ring
      linarith
    have hstep : (∑ y ∈ Finset.univ \ S, q y) * (lout - lin) ≤ α * max 0 (lout - lin) := by
      by_cases hdiff : lout ≤ lin
      · have hmax : max 0 (lout - lin) = 0 := max_eq_left (by linarith)
        rw [hmax, mul_zero]
        exact mul_nonpos_of_nonneg_of_nonpos hSc_nonneg (by linarith)
      · push Not at hdiff
        have hmax : max 0 (lout - lin) = lout - lin := max_eq_right (by linarith)
        rw [hmax]
        exact mul_le_mul_of_nonneg_right hSc_le_α (by linarith)
    linarith
  have hattain : rhs ∈ (fun q => ∑ y : Y, q y * ℓ a y) '' feasibleDists S α := by
    obtain ⟨y_in, hy_in_mem, hy_in_eq⟩ := Finset.exists_mem_eq_sup' hS (fun y => ℓ a y)
    have hlin_eq : lin = ℓ a y_in := hy_in_eq
    by_cases hcase : lout ≤ lin
    · refine ⟨diracDist y_in, ?_, ?_⟩
      · refine ⟨isProbDist_dirac y_in, ?_⟩
        rw [sum_dirac_subset, ite_eq_left hy_in_mem]
        linarith
      · dsimp only
        rw [sum_dirac_mul]
        have hmax : max 0 (lout - lin) = 0 := max_eq_left (by linarith)
        dsimp only [rhs]
        rw [hmax, mul_zero, add_zero, hlin_eq]
    · push Not at hcase
      have hSc : (Finset.univ \ S).Nonempty := by
        by_contra hempty
        have : lout = lin := by simp only [lout, lossOut, dite_eq_right hempty, lin]
        linarith
      obtain ⟨y_out, hy_out_mem, hy_out_eq⟩ := Finset.exists_mem_eq_sup' hSc (fun y => ℓ a y)
      have hlout_eq : lout = ℓ a y_out := by
        simp only [lout, lossOut, dite_eq_left hSc, hy_out_eq]
      have hy_out_not_mem : y_out ∉ S := (Finset.mem_sdiff.mp hy_out_mem).2
      let q : Y → ℝ := fun y => (1 - α) * diracDist y_in y + α * diracDist y_out y
      refine ⟨q, ?_, ?_⟩
      · refine ⟨⟨fun y => ?_, ?_⟩, ?_⟩
        · have h1 := (isProbDist_dirac y_in).1 y
          have h2 := (isProbDist_dirac y_out).1 y
          dsimp only [q]
          nlinarith
        · dsimp only [q]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            (isProbDist_dirac y_in).2, (isProbDist_dirac y_out).2]
          ring
        · dsimp only [q]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            sum_dirac_subset, sum_dirac_subset, ite_eq_left hy_in_mem, ite_eq_right hy_out_not_mem]
          ring_nf
          exact le_rfl
      · dsimp only [q]
        have hsum : ∑ y : Y, ((1 - α) * diracDist y_in y + α * diracDist y_out y) * ℓ a y =
            (1 - α) * ℓ a y_in + α * ℓ a y_out := by
          simp_rw [add_mul, mul_assoc]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            sum_dirac_mul, sum_dirac_mul]
        rw [hsum]
        have hmax : max 0 (lout - lin) = lout - lin := max_eq_right (by linarith)
        dsimp only [rhs]
        rw [hmax, hlin_eq, hlout_eq]
        ring
  unfold robustLoss
  apply le_antisymm
  · exact csSup_le ⟨rhs, hattain⟩ hupper
  · exact le_csSup ⟨rhs, hupper⟩ hattain

open Classical in
lemma robustLoss_mono_alpha {Y A : Type*} [Fintype Y]
    (ℓ : A → Y → ℝ) (S : Finset Y) (hS : S.Nonempty) (a : A)
    {α₁ α₂ : ℝ} (h1 : 0 ≤ α₁) (h12 : α₁ ≤ α₂) (h2 : α₂ ≤ 1) :
    robustLoss ℓ S a α₁ ≤ robustLoss ℓ S a α₂ := by
  rw [robustLoss_eq_closed_form ℓ S hS a h1 (le_trans h12 h2),
    robustLoss_eq_closed_form ℓ S hS a (le_trans h1 h12) h2]
  have hnonneg : 0 ≤ max 0 (lossOut ℓ S hS a - lossIn ℓ S hS a) := le_max_left _ _
  nlinarith

open Classical in
lemma robustLoss_lipschitz_alpha {Y A : Type*} [Fintype Y] [Nonempty Y] [Fintype A] [Nonempty A]
    (ℓ : A → Y → ℝ) (hℓ : ∀ a y, 0 ≤ ℓ a y)
    (S : Finset Y) (hS : S.Nonempty) (a : A)
    {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁ ∧ α₁ ≤ 1) (hα₂ : 0 ≤ α₂ ∧ α₂ ≤ 1) :
    |robustLoss ℓ S a α₁ - robustLoss ℓ S a α₂| ≤ Mmax ℓ * |α₁ - α₂| := by
  rw [robustLoss_eq_closed_form ℓ S hS a hα₁.1 hα₁.2,
    robustLoss_eq_closed_form ℓ S hS a hα₂.1 hα₂.2]
  set d := max 0 (lossOut ℓ S hS a - lossIn ℓ S hS a)
  have hd0 : 0 ≤ d := le_max_left _ _
  have hdM : d ≤ Mmax ℓ := by
    apply max_le (Mmax_nonneg ℓ hℓ)
    have hlin0 : 0 ≤ lossIn ℓ S hS a := lossIn_nonneg ℓ hℓ S hS a
    have hloutM : lossOut ℓ S hS a ≤ Mmax ℓ :=
      le_trans (lossOut_le_maxLoss ℓ S hS a) (maxLoss_le_Mmax ℓ a)
    linarith
  have hdiff : (lossIn ℓ S hS a + α₁ * d) - (lossIn ℓ S hS a + α₂ * d) = (α₁ - α₂) * d := by ring
  rw [hdiff, abs_mul, abs_of_nonneg hd0, mul_comm]
  exact mul_le_mul_of_nonneg_right hdM (abs_nonneg _)

lemma robustRisk_mono_alpha {Y A : Type*} [Fintype Y] [Fintype A] [Nonempty A]
    (ℓ : A → Y → ℝ) (S : Finset Y) (hS : S.Nonempty)
    {α₁ α₂ : ℝ} (h1 : 0 ≤ α₁) (h12 : α₁ ≤ α₂) (h2 : α₂ ≤ 1) :
    robustRisk ℓ S α₁ ≤ robustRisk ℓ S α₂ := by
  unfold robustRisk
  refine Finset.le_inf' Finset.univ_nonempty _ fun a _ => ?_
  exact le_trans (Finset.inf'_le (fun a => robustLoss ℓ S a α₁) (Finset.mem_univ a))
    (robustLoss_mono_alpha ℓ S hS a h1 h12 h2)

lemma robustRisk_lipschitz_alpha {Y A : Type*} [Fintype Y] [Nonempty Y] [Fintype A] [Nonempty A]
    (ℓ : A → Y → ℝ) (hℓ : ∀ a y, 0 ≤ ℓ a y)
    (S : Finset Y) (hS : S.Nonempty)
    {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁ ∧ α₁ ≤ 1) (hα₂ : 0 ≤ α₂ ∧ α₂ ≤ 1) :
    |robustRisk ℓ S α₁ - robustRisk ℓ S α₂| ≤ Mmax ℓ * |α₁ - α₂| := by
  rw [abs_sub_le_iff]
  constructor
  · obtain ⟨a₂, _, ha₂⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun a => robustLoss ℓ S a α₂)
    have h1 : robustRisk ℓ S α₁ ≤ robustLoss ℓ S a₂ α₁ :=
      Finset.inf'_le (fun a => robustLoss ℓ S a α₁) (Finset.mem_univ a₂)
    have h2 : robustRisk ℓ S α₂ = robustLoss ℓ S a₂ α₂ := ha₂
    have hlip := (abs_sub_le_iff.mp (robustLoss_lipschitz_alpha ℓ hℓ S hS a₂ hα₁ hα₂)).1
    linarith
  · obtain ⟨a₁, _, ha₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun a => robustLoss ℓ S a α₁)
    have h2 : robustRisk ℓ S α₂ ≤ robustLoss ℓ S a₁ α₂ :=
      Finset.inf'_le (fun a => robustLoss ℓ S a α₂) (Finset.mem_univ a₁)
    have h1 : robustRisk ℓ S α₁ = robustLoss ℓ S a₁ α₁ := ha₁
    have hlip := (abs_sub_le_iff.mp (robustLoss_lipschitz_alpha ℓ hℓ S hS a₁ hα₁ hα₂)).2
    linarith

open Classical in
lemma robustLoss_le_maxLoss {Y A : Type*} [Fintype Y] [Nonempty Y]
    (ℓ : A → Y → ℝ) (S : Finset Y) (hS : S.Nonempty) (a : A)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    robustLoss ℓ S a α ≤ maxLoss ℓ a := by
  rw [robustLoss_eq_closed_form ℓ S hS a hα₀ hα₁]
  have h1 := lossIn_le_maxLoss ℓ S hS a
  have h2 := lossOut_le_maxLoss ℓ S hS a
  by_cases h : lossOut ℓ S hS a ≤ lossIn ℓ S hS a
  · rw [max_eq_left (by linarith)]; linarith
  · push Not at h
    rw [max_eq_right (by linarith)]
    nlinarith

open Classical in
lemma robustLoss_nonneg {Y A : Type*} [Fintype Y]
    (ℓ : A → Y → ℝ) (hℓ : ∀ a y, 0 ≤ ℓ a y)
    (S : Finset Y) (hS : S.Nonempty) (a : A)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    0 ≤ robustLoss ℓ S a α := by
  rw [robustLoss_eq_closed_form ℓ S hS a hα₀ hα₁]
  have h1 := lossIn_nonneg ℓ hℓ S hS a
  have h2 : 0 ≤ max 0 (lossOut ℓ S hS a - lossIn ℓ S hS a) := le_max_left _ _
  nlinarith

/-- **Lemma 1(2): Uniform Risk Cap `0 ≤ R(S; α) ≤ M_min = R(Y; α)`.** -/
theorem robustRisk_bounds {Y A : Type*} [Fintype Y] [Nonempty Y] [Fintype A] [Nonempty A]
    (ℓ : A → Y → ℝ) (hℓ : ∀ a y, 0 ≤ ℓ a y)
    (S : Finset Y) (hS : S.Nonempty) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    0 ≤ robustRisk ℓ S α ∧ robustRisk ℓ S α ≤ Mmin ℓ := by
  constructor
  · exact Finset.le_inf' Finset.univ_nonempty _ fun a _ =>
      robustLoss_nonneg ℓ hℓ S hS a hα₀ hα₁
  · obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun a => maxLoss ℓ a)
    calc
      robustRisk ℓ S α ≤ robustLoss ℓ S a₀ α :=
        Finset.inf'_le (fun a => robustLoss ℓ S a α) (Finset.mem_univ a₀)
      _ ≤ maxLoss ℓ a₀ := robustLoss_le_maxLoss ℓ S hS a₀ hα₀ hα₁
      _ = Mmin ℓ := ha₀.symm

open Classical in
theorem robustLoss_univ {Y A : Type*} [Fintype Y] [Nonempty Y]
    (ℓ : A → Y → ℝ) (a : A) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    robustLoss ℓ Finset.univ a α = maxLoss ℓ a := by
  rw [robustLoss_eq_closed_form ℓ Finset.univ Finset.univ_nonempty a hα₀ hα₁]
  simp [lossOut, lossIn, maxLoss]

theorem robustRisk_univ {Y A : Type*} [Fintype Y] [Nonempty Y] [Fintype A] [Nonempty A]
    (ℓ : A → Y → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    robustRisk ℓ Finset.univ α = Mmin ℓ := by
  unfold robustRisk Mmin
  congr 1
  ext a
  exact robustLoss_univ ℓ a hα₀ hα₁

open Classical in
/-- Pointwise effective group miscoverage level
`α_eff(x) := min({1} ∪ {α_g : g ∈ G, x ∈ g})`. -/
noncomputable def alphaEff {X : Type*} {M : ℕ} (G : Fin M → Set X) (α_g : Fin M → ℝ) (x : X) : ℝ :=
  if h : (Finset.univ.filter (fun m : Fin M => x ∈ G m)).Nonempty then
    (Finset.univ.filter (fun m : Fin M => x ∈ G m)).inf' h α_g
  else 1

lemma alphaEff_bounds {X : Type*} {M : ℕ} (G : Fin M → Set X) (α_g : Fin M → ℝ)
    (hα : ∀ m, 0 ≤ α_g m ∧ α_g m ≤ 1) (x : X) :
    0 ≤ alphaEff G α_g x ∧ alphaEff G α_g x ≤ 1 := by
  unfold alphaEff
  split_ifs with h
  · constructor
    · exact Finset.le_inf' h _ fun m _ => (hα m).1
    · obtain ⟨m₀, hm₀⟩ := h
      exact le_trans (Finset.inf'_le α_g hm₀) (hα m₀).2
  · exact ⟨by norm_num, le_rfl⟩

open Classical in
/-- **Lemma 1(3): Exact Pointwise Group-Conditional Minimax Level.**
For fixed `x ∈ X`, the pointwise group ambiguity set
`{Q ∈ Δ(Y) : ∀ g ∈ G, x ∈ g → Q(S) ≥ 1 - α_g}` coincides identically with
`feasibleDists S (alphaEff G α_g x)`, so its worst-case expected loss is `L_S(a; α_eff(x))`. -/
theorem pointwise_group_ambiguity_eq {X Y : Type*} [Fintype Y] {M : ℕ}
    (G : Fin M → Set X) (α_g : Fin M → ℝ)
    (x : X) (S : Finset Y) :
    {q : Y → ℝ | IsProbDist q ∧ ∀ m : Fin M, x ∈ G m → 1 - α_g m ≤ ∑ y ∈ S, q y} =
      feasibleDists S (alphaEff G α_g x) := by
  ext q
  simp only [Set.mem_ofPred_eq, feasibleDists]
  constructor
  · rintro ⟨hq, hcov⟩
    refine ⟨hq, ?_⟩
    unfold alphaEff
    split_ifs with h
    · obtain ⟨m₀, hm₀_mem, hm₀_eq⟩ := Finset.exists_mem_eq_inf' h α_g
      rw [hm₀_eq]
      exact hcov m₀ (Finset.mem_filter.mp hm₀_mem).2
    · have : 0 ≤ ∑ y ∈ S, q y := Finset.sum_nonneg fun y _ => hq.1 y
      linarith
  · rintro ⟨hq, hcov⟩
    refine ⟨hq, fun m hm => ?_⟩
    have hfilt : m ∈ Finset.univ.filter (fun m : Fin M => x ∈ G m) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩
    have hne : (Finset.univ.filter (fun m : Fin M => x ∈ G m)).Nonempty := ⟨m, hfilt⟩
    have hle : alphaEff G α_g x ≤ α_g m := by
      unfold alphaEff
      rw [dite_eq_left hne]
      exact Finset.inf'_le α_g hfilt
    linarith

theorem pointwise_group_minimax {X Y A : Type*} [Fintype Y] {M : ℕ}
    (ℓ : A → Y → ℝ) (G : Fin M → Set X) (α_g : Fin M → ℝ)
    (x : X) (S : Finset Y) (a : A) :
    sSup ((fun q => ∑ y : Y, q y * ℓ a y) ''
      {q : Y → ℝ | IsProbDist q ∧ ∀ m : Fin M, x ∈ G m → 1 - α_g m ≤ ∑ y ∈ S, q y}) =
      robustLoss ℓ S a (alphaEff G α_g x) := by
  rw [pointwise_group_ambiguity_eq G α_g x S]
  rfl

/-! ### Canonical Sublevel Anchors and Lemma 2 (Sublevel-Set Dominance) -/

/-- Canonical sublevel anchor `(a, y₀) ∈ A × Y`, indexing the nonempty loss sublevel set
`S_{(a, y₀)} = {y ∈ Y : ℓ(a, y) ≤ ℓ(a, y₀)}` with threshold `θ = ℓ(a, y₀)`. -/
abbrev Anchor (A Y : Type*) := A × Y

/-- Nonempty loss sublevel set of canonical anchor `k = (a, y₀)`. -/
noncomputable def sublevelSet {Y A : Type*} [Fintype Y] (ℓ : A → Y → ℝ)
    (k : Anchor A Y) : Finset Y :=
  Finset.univ.filter (fun y => ℓ k.1 y ≤ ℓ k.1 k.2)

lemma mem_sublevelSet_iff {Y A : Type*} [Fintype Y] (ℓ : A → Y → ℝ)
    (k : Anchor A Y) (y : Y) :
    y ∈ sublevelSet ℓ k ↔ ℓ k.1 y ≤ ℓ k.1 k.2 := by
  simp [sublevelSet]

lemma sublevelSet_nonempty {Y A : Type*} [Fintype Y] (ℓ : A → Y → ℝ)
    (k : Anchor A Y) : (sublevelSet ℓ k).Nonempty :=
  ⟨k.2, (mem_sublevelSet_iff ℓ k k.2).mpr le_rfl⟩

lemma lossIn_sublevelSet {Y A : Type*} [Fintype Y] (ℓ : A → Y → ℝ)
    (k : Anchor A Y) :
    lossIn ℓ (sublevelSet ℓ k) (sublevelSet_nonempty ℓ k) k.1 = ℓ k.1 k.2 := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun y hy => (mem_sublevelSet_iff ℓ k y).mp hy
  · exact Finset.le_sup' (fun y => ℓ k.1 y) ((mem_sublevelSet_iff ℓ k k.2).mpr le_rfl)

/-- Excess-loss conformity score `s_k(y) = (ℓ(a_k, y) - θ_k)_+` of canonical anchor `k`. -/
def excessLossScore {Y A : Type*} (ℓ : A → Y → ℝ) (k : Anchor A Y) (y : Y) : ℝ :=
  max 0 (ℓ k.1 y - ℓ k.1 k.2)

/-- Anchor consistency: `{y : s_k(y) = 0} = S_k` identically. -/
lemma excessLossScore_eq_zero_iff {Y A : Type*} [Fintype Y] (ℓ : A → Y → ℝ)
    (k : Anchor A Y) (y : Y) :
    excessLossScore ℓ k y = 0 ↔ y ∈ sublevelSet ℓ k := by
  rw [mem_sublevelSet_iff]
  unfold excessLossScore
  constructor
  · intro h
    have : ℓ k.1 y - ℓ k.1 k.2 ≤ 0 := by
      have := le_max_right 0 (ℓ k.1 y - ℓ k.1 k.2)
      linarith
    linarith
  · intro h
    exact max_eq_left (by linarith)

/-- Canonical full-set anchor `k_Y = (a_min, y_max(a_min))` satisfying `S_{k_Y} = Y`
and `L_{S_{k_Y}}(a_min; α) = M_min`. -/
noncomputable def anchorUniv {Y A : Type*} [Fintype Y] [Nonempty Y] [Fintype A] [Nonempty A]
    (ℓ : A → Y → ℝ) : Anchor A Y :=
  let a_min := (Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun a => maxLoss ℓ a)).choose
  let y_max := (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun y => ℓ a_min y)).choose
  (a_min, y_max)

lemma sublevelSet_anchorUniv {Y A : Type*} [Fintype Y] [Nonempty Y] [Fintype A] [Nonempty A]
    (ℓ : A → Y → ℝ) :
    sublevelSet ℓ (anchorUniv ℓ) = Finset.univ := by
  ext y
  simp only [mem_sublevelSet_iff, Finset.mem_univ, iff_true]
  unfold anchorUniv
  dsimp only
  set a_min := (Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun a => maxLoss ℓ a)).choose
  have hy_spec :=
    (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun y => ℓ a_min y)).choose_spec.2
  rw [← hy_spec]
  exact Finset.le_sup' (fun y => ℓ a_min y) (Finset.mem_univ y)

lemma maxLoss_anchorUniv {Y A : Type*} [Fintype Y] [Nonempty Y] [Fintype A] [Nonempty A]
    (ℓ : A → Y → ℝ) :
    maxLoss ℓ (anchorUniv ℓ).1 = Mmin ℓ := by
  unfold anchorUniv
  dsimp only
  exact (Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun a => maxLoss ℓ a)).choose_spec.2.symm

/-- Unified risk-mode selector covering both Wang & Dobriban risk criteria:
- `localCov`: local-coverage set-design risk `r_loc(x, S) = R(S; 1 - P(Y ∈ S | X = x))`,
- `fixedGroup α_eff`: fixed pointwise group-minimax risk `r_fix(x, S) = R(S; α_eff(x))`. -/
inductive RiskMode (X : Type*)
  | localCov
  | fixedGroup (α_eff : X → ℝ) (hα : ∀ x, 0 ≤ α_eff x ∧ α_eff x ≤ 1)

/-- Miscoverage parameter `α_risk(x, S)` induced by `mode` and conditional distribution `p_x`. -/
def riskAlpha {X Y : Type*} (mode : RiskMode X)
    (p_x : Y → ℝ) (x : X) (S : Finset Y) : ℝ :=
  match mode with
  | .localCov => 1 - ∑ y ∈ S, p_x y
  | .fixedGroup α_eff _ => α_eff x

lemma riskAlpha_bounds {X Y : Type*} [Fintype Y] (mode : RiskMode X)
    {p_x : Y → ℝ} (hp : IsProbDist p_x) (x : X) (S : Finset Y) :
    0 ≤ riskAlpha mode p_x x S ∧ riskAlpha mode p_x x S ≤ 1 := by
  cases mode with
  | localCov =>
    simp only [riskAlpha]
    have h0 : 0 ≤ ∑ y ∈ S, p_x y := Finset.sum_nonneg fun y _ => hp.1 y
    have h1 : ∑ y ∈ S, p_x y ≤ 1 := by
      rw [← hp.2]
      exact Finset.sum_le_univ_sum_of_nonneg hp.1
    exact ⟨by linarith, by linarith⟩
  | fixedGroup α_eff hα =>
    exact hα x

/-- Set-level decision risk `r(x, S) = R(S; α_risk(x, S))`. -/
noncomputable def setRisk {X Y A : Type*} [Fintype Y] [Fintype A] [Nonempty A]
    (ℓ : A → Y → ℝ) (mode : RiskMode X) (p_x : Y → ℝ) (x : X) (S : Finset Y) : ℝ :=
  robustRisk ℓ S (riskAlpha mode p_x x S)

/-- Paired-action canonical anchor risk `r(x, k) = L_{S_k}(a_k; α_risk(x, S_k))`. -/
noncomputable def anchorRisk {X Y A : Type*} [Fintype Y]
    (ℓ : A → Y → ℝ) (mode : RiskMode X) (p_x : Y → ℝ) (x : X) (k : Anchor A Y) : ℝ :=
  robustLoss ℓ (sublevelSet ℓ k) k.1 (riskAlpha mode p_x x (sublevelSet ℓ k))

/-- Risk TV-Lipschitz constant `L_r`: `M_max` for `localCov`, `0` for `fixedGroup`. -/
noncomputable def riskLip {X Y A : Type*} [Fintype Y] [Nonempty Y] [Fintype A] [Nonempty A]
    (ℓ : A → Y → ℝ) (mode : RiskMode X) : ℝ :=
  match mode with
  | .localCov => Mmax ℓ
  | .fixedGroup _ _ => 0

lemma riskLip_nonneg {X Y A : Type*} [Fintype Y] [Nonempty Y] [Fintype A] [Nonempty A]
    (ℓ : A → Y → ℝ) (hℓ : ∀ a y, 0 ≤ ℓ a y) (mode : RiskMode X) :
    0 ≤ riskLip ℓ mode := by
  cases mode with
  | localCov => exact Mmax_nonneg ℓ hℓ
  | fixedGroup _ _ => exact le_rfl

lemma setRisk_le_anchorRisk {X Y A : Type*} [Fintype Y] [Fintype A] [Nonempty A]
    (ℓ : A → Y → ℝ) (mode : RiskMode X) (p_x : Y → ℝ) (x : X) (k : Anchor A Y) :
    setRisk ℓ mode p_x x (sublevelSet ℓ k) ≤ anchorRisk ℓ mode p_x x k :=
  Finset.inf'_le (fun a => robustLoss ℓ (sublevelSet ℓ k) a _) (Finset.mem_univ k.1)

lemma anchorRisk_anchorUniv {X Y A : Type*} [Fintype Y] [Nonempty Y] [Fintype A] [Nonempty A]
    (ℓ : A → Y → ℝ) (mode : RiskMode X)
    {p_x : Y → ℝ} (hp : IsProbDist p_x) (x : X) :
    anchorRisk ℓ mode p_x x (anchorUniv ℓ) = Mmin ℓ := by
  unfold anchorRisk
  rw [sublevelSet_anchorUniv]
  have hα := riskAlpha_bounds mode hp x Finset.univ
  rw [robustLoss_univ ℓ _ hα.1 hα.2, maxLoss_anchorUniv]

open Classical in
/-- **Lemma 2: Exact Sublevel-Set Dominance over Arbitrary Nonnegative Weights `(G, H,
localized)`.**
For any `x ∈ X`, any nonempty `S ⊆ Y`, any conditional distribution `p_x ∈ Δ(Y)`, and any
finite family of nonnegative weights `w : Fin M → Y → ℝ`, there exists a canonical anchor
`k = (a*, y*) ∈ A × Y` such that:
1. `S ⊆ S_k`,
2. `∑_{y ∈ S} w_m(y) p_x(y) ≤ ∑_{y ∈ S_k} w_m(y) p_x(y)` for every `m ∈ Fin M`,
3. `r(x, S_k) ≤ r(x, k) ≤ r(x, S)` (for both `localCov` and `fixedGroup`). -/
theorem sublevelSet_dominance {X Y A : Type*} [Fintype Y] [Fintype A] [Nonempty A]
    {M : ℕ}
    (ℓ : A → Y → ℝ) (mode : RiskMode X)
    {p_x : Y → ℝ} (hp : IsProbDist p_x)
    (w : Fin M → Y → ℝ) (hw : ∀ m y, 0 ≤ w m y)
    (x : X) (S : Finset Y) (hS : S.Nonempty) :
    ∃ k : Anchor A Y,
      S ⊆ sublevelSet ℓ k ∧
      (∀ m : Fin M, ∑ y ∈ S, w m y * p_x y ≤ ∑ y ∈ sublevelSet ℓ k, w m y * p_x y) ∧
      setRisk ℓ mode p_x x (sublevelSet ℓ k) ≤ anchorRisk ℓ mode p_x x k ∧
      anchorRisk ℓ mode p_x x k ≤ setRisk ℓ mode p_x x S := by
  set α := riskAlpha mode p_x x S
  have hα := riskAlpha_bounds mode hp x S
  obtain ⟨aStar, _, haStar⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun a => robustLoss ℓ S a α)
  obtain ⟨yStar, hyStar_mem, hyStar_eq⟩ := Finset.exists_mem_eq_sup' hS (fun y => ℓ aStar y)
  refine ⟨(aStar, yStar), ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [mem_sublevelSet_iff]
    dsimp only
    rw [← hyStar_eq]
    exact Finset.le_sup' (fun y => ℓ aStar y) hy
  · intro m
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => mul_nonneg (hw m y) (hp.1 y))
    intro y hy
    rw [mem_sublevelSet_iff]
    dsimp only
    rw [← hyStar_eq]
    exact Finset.le_sup' (fun y => ℓ aStar y) hy
  · exact setRisk_le_anchorRisk ℓ mode p_x x (aStar, yStar)
  · have hsub : S ⊆ sublevelSet ℓ (aStar, yStar) := by
      intro y hy
      rw [mem_sublevelSet_iff]
      dsimp only
      rw [← hyStar_eq]
      exact Finset.le_sup' (fun y => ℓ aStar y) hy
    set Sk := sublevelSet ℓ (aStar, yStar)
    have hSk_ne : Sk.Nonempty := sublevelSet_nonempty ℓ (aStar, yStar)
    set α' := riskAlpha mode p_x x Sk
    have hα' := riskAlpha_bounds mode hp x Sk
    have hα_le : α' ≤ α := by
      cases mode with
      | localCov =>
        simp only [α', α, riskAlpha]
        have hsum : ∑ y ∈ S, p_x y ≤ ∑ y ∈ Sk, p_x y :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hp.1 y
        linarith
      | fixedGroup _ _ =>
        exact le_rfl
    have hlin_eq : lossIn ℓ Sk hSk_ne aStar = lossIn ℓ S hS aStar := by
      have h1 : lossIn ℓ Sk hSk_ne aStar = ℓ aStar yStar := lossIn_sublevelSet ℓ (aStar, yStar)
      have h2 : lossIn ℓ S hS aStar = ℓ aStar yStar := hyStar_eq
      linarith
    have hSRisk : setRisk ℓ mode p_x x S = robustLoss ℓ S aStar α := haStar
    rw [hSRisk]
    unfold anchorRisk
    dsimp only
    rw [robustLoss_eq_closed_form ℓ Sk hSk_ne aStar hα'.1 hα'.2,
      robustLoss_eq_closed_form ℓ S hS aStar hα.1 hα.2, hlin_eq]
    by_cases hSk_c : (Finset.univ \ Sk).Nonempty
    · have hsdiff : Finset.univ \ Sk ⊆ Finset.univ \ S :=
        Finset.sdiff_subset_sdiff Finset.Subset.rfl hsub
      have hSc : (Finset.univ \ S).Nonempty := hSk_c.mono hsdiff
      have hlout_le : lossOut ℓ Sk hSk_ne aStar ≤ lossOut ℓ S hS aStar := by
        simp only [lossOut, dite_eq_left hSk_c, dite_eq_left hSc]
        exact Finset.sup'_le hSk_c _ fun y hy => Finset.le_sup' (fun y => ℓ aStar y) (hsdiff hy)
      have hmax_le : max 0 (lossOut ℓ Sk hSk_ne aStar - lossIn ℓ S hS aStar) ≤
          max 0 (lossOut ℓ S hS aStar - lossIn ℓ S hS aStar) :=
        max_le_max_left 0 (by linarith)
      have hmax0 : 0 ≤ max 0 (lossOut ℓ Sk hSk_ne aStar - lossIn ℓ S hS aStar) := le_max_left _ _
      nlinarith
    · have hlout_eq : lossOut ℓ Sk hSk_ne aStar = lossIn ℓ S hS aStar := by
        simp only [lossOut, dite_eq_right hSk_c, hlin_eq]
      rw [hlout_eq, sub_self, max_self, mul_zero, add_zero]
      have hmax0 : 0 ≤ max 0 (lossOut ℓ S hS aStar - lossIn ℓ S hS aStar) := le_max_left _ _
      nlinarith

/-! ## Section 2: Finite-Dimensional Convex Separation & Population Strong LP Duality (Lemma 3) -/

/-- Euclidean inner product on `Fin d → ℝ`. -/
def vecDot {d : ℕ} (u v : Fin d → ℝ) : ℝ := ∑ i : Fin d, u i * v i

/-- Squared Euclidean norm on `Fin d → ℝ`. -/
def vecSqNorm {d : ℕ} (u : Fin d → ℝ) : ℝ := ∑ i : Fin d, (u i) ^ 2

lemma vecDot_comm {d : ℕ} (u v : Fin d → ℝ) : vecDot u v = vecDot v u := by
  unfold vecDot; refine Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma vecDot_add_right {d : ℕ} (u v w : Fin d → ℝ) :
    vecDot u (v + w) = vecDot u v + vecDot u w := by
  unfold vecDot
  simp_rw [Pi.add_apply, mul_add]
  exact Finset.sum_add_distrib

lemma vecDot_sub_right {d : ℕ} (u v w : Fin d → ℝ) :
    vecDot u (v - w) = vecDot u v - vecDot u w := by
  unfold vecDot
  simp_rw [Pi.sub_apply, mul_sub]
  simp [Finset.sum_sub_distrib]

lemma vecDot_smul_left {d : ℕ} (c : ℝ) (u v : Fin d → ℝ) :
    vecDot (c • u) v = c * vecDot u v := by
  unfold vecDot
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [← Finset.mul_sum]

lemma vecDot_smul_right {d : ℕ} (c : ℝ) (u v : Fin d → ℝ) :
    vecDot u (c • v) = c * vecDot u v := by
  rw [vecDot_comm, vecDot_smul_left, vecDot_comm]

lemma vecDot_self {d : ℕ} (u : Fin d → ℝ) : vecDot u u = vecSqNorm u := by
  unfold vecDot vecSqNorm
  refine Finset.sum_congr rfl fun i _ => (sq (u i)).symm

lemma vecSqNorm_nonneg {d : ℕ} (u : Fin d → ℝ) : 0 ≤ vecSqNorm u :=
  Finset.sum_nonneg fun i _ => sq_nonneg (u i)

lemma vecSqNorm_eq_zero_iff {d : ℕ} (u : Fin d → ℝ) : vecSqNorm u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext i
    have hi : (u i) ^ 2 = 0 := by
      have hle : (u i) ^ 2 ≤ vecSqNorm u :=
        Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)
      linarith [sq_nonneg (u i)]
    exact sq_eq_zero_iff.mp hi
  · rintro rfl
    simp [vecSqNorm]

lemma vecSqNorm_pos_of_ne_zero {d : ℕ} {u : Fin d → ℝ} (hu : u ≠ 0) : 0 < vecSqNorm u :=
  lt_of_le_of_ne (vecSqNorm_nonneg u) (Ne.symm (mt (vecSqNorm_eq_zero_iff u).mp hu))

lemma vecSqNorm_add {d : ℕ} (u v : Fin d → ℝ) :
    vecSqNorm (u + v) = vecSqNorm u + 2 * vecDot u v + vecSqNorm v := by
  unfold vecSqNorm vecDot
  have : ∀ i : Fin d, (u i + v i) ^ 2 = (u i) ^ 2 + 2 * (u i * v i) + (v i) ^ 2 := fun i => by ring
  simp_rw [Pi.add_apply, this, Finset.sum_add_distrib, ← Finset.mul_sum]

lemma vecSqNorm_smul {d : ℕ} (c : ℝ) (u : Fin d → ℝ) :
    vecSqNorm (c • u) = c ^ 2 * vecSqNorm u := by
  unfold vecSqNorm
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [← Finset.mul_sum]

lemma norm_le_sqrt_vecSqNorm {d : ℕ} (u : Fin d → ℝ) : ‖u‖ ≤ Real.sqrt (vecSqNorm u) := by
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  calc
    ‖u i‖ = |u i| := Real.norm_eq_abs _
    _ = Real.sqrt ((u i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (vecSqNorm u) :=
      Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i))

lemma continuous_vecSqNorm {d : ℕ} : Continuous (vecSqNorm (d := d)) := by
  unfold vecSqNorm
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2

lemma continuous_vecDot_left {d : ℕ} (v : Fin d → ℝ) :
  Continuous (fun u : Fin d → ℝ => vecDot u v) := by
  unfold vecDot
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const

/-- Convex combination of an interior point `z₀` and a closure point `q` of an open convex set
stays inside the open convex set. -/
lemma open_convex_combo_mem {d : ℕ} {D : Set (Fin d → ℝ)}
    (hD_conv : Convex ℝ D) (hD_open : IsOpen D)
    {z₀ q : Fin d → ℝ} (hz₀ : z₀ ∈ D) (hq : q ∈ closure D)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    t • z₀ + (1 - t) • q ∈ D := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hD_open z₀ hz₀
  have h1mt : 0 < 1 - t := by linarith
  have hrad : 0 < (t / (1 - t)) * ε := by positivity
  obtain ⟨y, hyD, hydist⟩ := Metric.mem_closure_iff.mp hq ((t / (1 - t)) * ε) hrad
  let z₁ : Fin d → ℝ := z₀ + ((1 - t) / t) • (q - y)
  have hz₁_mem : z₁ ∈ D := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : z₁ - z₀ = ((1 - t) / t) • (q - y) := by simp [z₁]
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
    have h1 : dist q y < (t / (1 - t)) * ε := hydist
    calc
      ((1 - t) / t) * dist q y < ((1 - t) / t) * ((t / (1 - t)) * ε) :=
        mul_lt_mul_of_pos_left h1 (by positivity)
      _ = ε := by field_simp
  have hcomb : t • z₁ + (1 - t) • y = t • z₀ + (1 - t) • q := by
    funext i
    simp only [z₁, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring
  rw [← hcomb]
  exact hD_conv hz₁_mem hyD (le_of_lt ht0) (by linarith) (by ring)

/-- Self-contained finite-dimensional Hahn–Banach separation of a nonempty convex set `C₁`
and a disjoint nonempty open convex set `C₂` in `Fin d → ℝ`. -/
theorem convex_separation_open {d : ℕ} {C₁ C₂ : Set (Fin d → ℝ)}
    (hC₁_ne : C₁.Nonempty) (hC₂_ne : C₂.Nonempty)
    (hC₁ : Convex ℝ C₁) (hC₂ : Convex ℝ C₂) (hC₂_open : IsOpen C₂)
    (hdisj : Disjoint C₁ C₂) :
    ∃ (w : Fin d → ℝ) (c : ℝ),
      w ≠ 0 ∧ (∀ x ∈ C₁, c ≤ vecDot w x) ∧ (∀ y ∈ C₂, vecDot w y < c) := by
  let D : Set (Fin d → ℝ) := {z | ∃ x ∈ C₁, ∃ y ∈ C₂, z = x - y}
  obtain ⟨x₀, hx₀⟩ := hC₁_ne
  obtain ⟨y₀, hy₀⟩ := hC₂_ne
  let z₀ : Fin d → ℝ := x₀ - y₀
  have hz₀D : z₀ ∈ D := ⟨x₀, hx₀, y₀, hy₀, rfl⟩
  have h0notD : (0 : Fin d → ℝ) ∉ D := by
    rintro ⟨x, hx, y, hy, hxy⟩
    have heq : x = y := (sub_eq_zero.mp hxy.symm)
    exact Set.disjoint_left.mp hdisj hx (heq ▸ hy)
  have hD_conv : Convex ℝ D := by
    rintro _ ⟨x₁, hx₁, y₁, hy₁, rfl⟩ _ ⟨x₂, hx₂, y₂, hy₂, rfl⟩ a b ha hb hab
    refine ⟨a • x₁ + b • x₂, hC₁ hx₁ hx₂ ha hb hab,
      a • y₁ + b • y₂, hC₂ hy₁ hy₂ ha hb hab, ?_⟩
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hD_open : IsOpen D := by
    rw [Metric.isOpen_iff]
    rintro z ⟨x, hx, y, hy, rfl⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hC₂_open y hy
    refine ⟨ε, hε, fun z' hz' => ?_⟩
    refine ⟨x, hx, x - z', ?_, by abel⟩
    apply hball
    rw [Metric.mem_ball] at hz' ⊢
    rw [dist_eq_norm] at hz' ⊢
    have : (x - z') - y = -(z' - (x - y)) := by abel
    rw [this, norm_neg]
    exact hz'
  -- Step 1: For each n, q_n = -(1/(n+1)) • z₀ ∉ closure D, so project q_n onto closure D
  have hstep : ∀ n : ℕ, ∃ w : Fin d → ℝ,
      vecSqNorm w = 1 ∧
      ∀ z ∈ D, -((1 : ℝ) / ((n : ℝ) + 1)) * (∑ i : Fin d, |z₀ i|) ≤ vecDot w z := by
    intro n
    let αn : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
    let qn : Fin d → ℝ := (-αn) • z₀
    have hqn_not_cl : qn ∉ closure D := by
      intro hmem
      have ht0 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have ht1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      have h0in := open_convex_combo_mem hD_conv hD_open hz₀D hmem ht0 ht1
      have hzero : (1 / ((n : ℝ) + 2)) • z₀ + (1 - 1 / ((n : ℝ) + 2)) • qn = 0 := by
        funext i
        simp only [qn, αn, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
        have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
        have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
        field_simp
        ring
      rw [hzero] at h0in
      exact h0notD h0in
    let R : ℝ := Real.sqrt (vecSqNorm (z₀ - qn))
    let K : Set (Fin d → ℝ) := closure D ∩ Metric.closedBall qn R
    have hK_compact : IsCompact K := (isCompact_closedBall qn R).inter_left isClosed_closure
    have hK_ne : K.Nonempty := by
      refine ⟨z₀, subset_closure hz₀D, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact norm_le_sqrt_vecSqNorm (z₀ - qn)
    have hcont : ContinuousOn (fun x : Fin d → ℝ => vecSqNorm (x - qn)) K :=
      (continuous_vecSqNorm.comp (continuous_id.sub continuous_const)).continuousOn
    obtain ⟨p, hpK, hpmin⟩ := hK_compact.exists_isMinOn hK_ne hcont
    have hp_cl : p ∈ closure D := hpK.1
    have hp_global : ∀ x ∈ closure D, vecSqNorm (p - qn) ≤ vecSqNorm (x - qn) := by
      intro x hx
      by_cases hxB : x ∈ Metric.closedBall qn R
      · exact hpmin ⟨hx, hxB⟩
      · rw [Metric.mem_closedBall, not_le, dist_eq_norm] at hxB
        have hRle : R ≤ Real.sqrt (vecSqNorm (x - qn)) :=
          le_trans (le_of_lt hxB) (norm_le_sqrt_vecSqNorm (x - qn))
        have hsq : vecSqNorm (z₀ - qn) ≤ vecSqNorm (x - qn) := by
          have h1 := mul_self_le_mul_self (Real.sqrt_nonneg _) hRle
          rwa [Real.mul_self_sqrt (vecSqNorm_nonneg _),
            Real.mul_self_sqrt (vecSqNorm_nonneg _)] at h1
        have hp_le_z0 : vecSqNorm (p - qn) ≤ vecSqNorm (z₀ - qn) :=
          hpmin ⟨subset_closure hz₀D,
            by rw [Metric.mem_closedBall, dist_eq_norm]; exact norm_le_sqrt_vecSqNorm _⟩
        exact le_trans hp_le_z0 hsq
    let v : Fin d → ℝ := p - qn
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hpeq : p = qn := sub_eq_zero.mp hv0
      exact hqn_not_cl (hpeq ▸ hp_cl)
    have hv_pos : 0 < vecSqNorm v := vecSqNorm_pos_of_ne_zero hv_ne
    have hvar : ∀ x ∈ closure D, 0 ≤ vecDot v (x - p) := by
      intro x hx
      by_contra hlt
      push Not at hlt
      let s : ℝ := min 1 ((-vecDot v (x - p)) / (vecSqNorm (x - p) + 1))
      have hs_pos : 0 < s :=
        lt_min zero_lt_one (div_pos (by linarith) (by linarith [vecSqNorm_nonneg (x - p)]))
      have hs_le1 : s ≤ 1 := min_le_left _ _
      have hs_le_frac : s ≤ (-vecDot v (x - p)) / (vecSqNorm (x - p) + 1) := min_le_right _ _
      have hcombo_cl : (1 - s) • p + s • x ∈ closure D :=
        hD_conv.closure hp_cl hx (by linarith) (le_of_lt hs_pos) (by ring)
      have hshift : ((1 - s) • p + s • x) - qn = v + s • (x - p) := by
        funext i
        simp only [v, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hge := hp_global _ hcombo_cl
      rw [hshift, vecSqNorm_add, vecDot_smul_right, vecSqNorm_smul] at hge
      have hquad : 0 ≤ 2 * s * vecDot v (x - p) + s ^ 2 * vecSqNorm (x - p) := by linarith
      have hdiv : 0 ≤ 2 * vecDot v (x - p) + s * vecSqNorm (x - p) := by
        nlinarith
      have hs_mul : s * (vecSqNorm (x - p) + 1) ≤ -vecDot v (x - p) := by
        have hpos : 0 < vecSqNorm (x - p) + 1 := by linarith [vecSqNorm_nonneg (x - p)]
        exact (le_div_iff₀ hpos).mp hs_le_frac
      have h1 : s * vecSqNorm (x - p) ≤ -vecDot v (x - p) := by
        nlinarith [vecSqNorm_nonneg (x - p)]
      linarith
    let r : ℝ := Real.sqrt (vecSqNorm v)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hv_pos
    let w : Fin d → ℝ := (1 / r) • v
    refine ⟨w, ?_, ?_⟩
    · rw [vecSqNorm_smul]
      have hsq : r ^ 2 = vecSqNorm v := Real.sq_sqrt (le_of_lt hv_pos)
      have hr0 : r ≠ 0 := ne_of_gt hr_pos
      field_simp
      rw [hsq]
    · intro z hzD
      have h1 : 0 ≤ vecDot v (z - p) := hvar z (subset_closure hzD)
      have h2 : vecDot v p = vecDot v qn + vecSqNorm v := by
        have hp_eq : p = qn + v := by simp [v]
        rw [hp_eq, vecDot_add_right, vecDot_self]
      have h3 : vecDot v qn ≤ vecDot v z := by
        rw [vecDot_sub_right] at h1
        linarith
      have h4 : vecDot w qn ≤ vecDot w z := by
        dsimp only [w]
        rw [vecDot_smul_left, vecDot_smul_left]
        exact mul_le_mul_of_nonneg_left h3 (by positivity)
      have hw_sq : vecSqNorm w = 1 := by
        rw [vecSqNorm_smul]
        have hsq : r ^ 2 = vecSqNorm v := Real.sq_sqrt (le_of_lt hv_pos)
        have hr0 : r ≠ 0 := ne_of_gt hr_pos
        field_simp
        rw [hsq]
      have hw_bound : ∀ i : Fin d, |w i| ≤ 1 := by
        intro i
        have hle : (w i) ^ 2 ≤ 1 := by
          rw [← hw_sq]
          exact Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)
        have := Real.sqrt_le_sqrt hle
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_one] at this
      have hdot_le : vecDot w z₀ ≤ ∑ i : Fin d, |z₀ i| := by
        unfold vecDot
        refine Finset.sum_le_sum fun i _ => ?_
        calc
          w i * z₀ i ≤ |w i * z₀ i| := le_abs_self _
          _ = |w i| * |z₀ i| := abs_mul _ _
          _ ≤ 1 * |z₀ i| := mul_le_mul_of_nonneg_right (hw_bound i) (abs_nonneg _)
          _ = |z₀ i| := one_mul _
      have hqn_val : vecDot w qn = -αn * vecDot w z₀ := by
        dsimp only [qn]
        rw [vecDot_smul_right]
      have hαn0 : 0 ≤ αn := by positivity
      linarith [mul_le_mul_of_nonneg_left hdot_le hαn0]
  -- Step 2: Extract convergent subsequence on compact unit sphere
  choose wSeq hwSeq_norm hwSeq_lb using hstep
  let Sphere : Set (Fin d → ℝ) := {w | vecSqNorm w = 1}
  have hSphere_compact : IsCompact Sphere := by
    have hclosed : IsClosed Sphere := isClosed_eq continuous_vecSqNorm continuous_const
    have hsub : Sphere ⊆ Metric.closedBall 0 1 := by
      intro w hw
      rw [Metric.mem_closedBall, dist_zero_right]
      calc
        ‖w‖ ≤ Real.sqrt (vecSqNorm w) := norm_le_sqrt_vecSqNorm w
        _ = Real.sqrt 1 := by rw [hw]
        _ = 1 := Real.sqrt_one
    exact (isCompact_closedBall (0 : Fin d → ℝ) 1).of_isClosed_subset hclosed hsub
  obtain ⟨w, hwS, φ, hφ_mono, hφ_lim⟩ := hSphere_compact.tendsto_subseq hwSeq_norm
  have hw_sq : vecSqNorm w = 1 := hwS
  have hw_ne : w ≠ 0 := by
    intro h0
    have : vecSqNorm w = 0 := (vecSqNorm_eq_zero_iff w).mpr h0
    linarith
  have hw_nonneg_D : ∀ z ∈ D, 0 ≤ vecDot w z := by
    intro z hzD
    have hlim_lhs :
      Filter.Tendsto (fun k => vecDot (wSeq (φ k)) z) Filter.atTop (nhds (vecDot w z)) :=
      ((continuous_vecDot_left z).tendsto w).comp hφ_lim
    let B0 : ℝ := ∑ i : Fin d, |z₀ i|
    have hB0 : 0 ≤ B0 := Finset.sum_nonneg fun i _ => abs_nonneg _
    by_contra hlt
    push Not at hlt
    -- Pick k large enough that vecDot (wSeq (φ k)) z < (vecDot w z)/2 AND -B0/(φ k + 1) > (vecDot
    -- w z)/2
    have heps : 0 < -(vecDot w z) / 2 := by linarith
    have hev1 : ∀ᶠ k in Filter.atTop, vecDot (wSeq (φ k)) z < (vecDot w z) / 2 := by
      have hball := (Metric.tendsto_atTop.mp hlim_lhs) (-(vecDot w z) / 2) heps
      filter_upwards [Filter.eventually_atTop.mpr hball] with k hk
      rw [Real.dist_eq] at hk
      linarith [(abs_lt.mp hk).2]
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * B0 / (-(vecDot w z)))
    have hev2 : ∀ᶠ k in Filter.atTop, K ≤ k := Filter.eventually_atTop.mpr ⟨K, fun k hk => hk⟩
    obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
    have hφk : (K : ℝ) ≤ (φ k : ℝ) := by
      exact_mod_cast le_trans hk2 (hφ_mono.id_le k)
    have hdenom : 0 < (φ k : ℝ) + 1 := by positivity
    have hlb := hwSeq_lb (φ k) z hzD
    have h2 : 2 * B0 < ((φ k : ℝ) + 1) * -(vecDot w z) := by
      have h1 : 2 * B0 / (-(vecDot w z)) < (φ k : ℝ) + 1 := by linarith
      exact (div_lt_iff₀ (by linarith : 0 < -(vecDot w z))).mp h1
    have h3 : (vecDot w z) / 2 < -(1 / ((φ k : ℝ) + 1)) * B0 := by
      have h4 : B0 / ((φ k : ℝ) + 1) < (-(vecDot w z)) / 2 := by
        rw [div_lt_iff₀ hdenom]
        linarith
      have : -(1 / ((φ k : ℝ) + 1)) * B0 = -(B0 / ((φ k : ℝ) + 1)) := by ring
      rw [this]
      linarith
    linarith
  -- Step 3: Form threshold c = sInf {vecDot w x | x ∈ C₁}
  let S₁ : Set ℝ := (fun x => vecDot w x) '' C₁
  have hS₁_ne : S₁.Nonempty := ⟨vecDot w x₀, x₀, hx₀, rfl⟩
  have hS₁_bdd : BddBelow S₁ := by
    refine ⟨vecDot w y₀, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have h := hw_nonneg_D (x - y₀) ⟨x, hx, y₀, hy₀, rfl⟩
    rw [vecDot_sub_right] at h
    linarith
  let c : ℝ := sInf S₁
  refine ⟨w, c, hw_ne, ?_, ?_⟩
  · intro x hx
    exact csInf_le hS₁_bdd ⟨x, hx, rfl⟩
  · intro y hy
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hC₂_open y hy
    let y' : Fin d → ℝ := y + (ε / 2) • w
    have hy' : y' ∈ C₂ := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : y' - y = (ε / 2) • w := by simp [y']
      rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hwnorm : ‖w‖ ≤ 1 := by
        calc ‖w‖ ≤ Real.sqrt (vecSqNorm w) := norm_le_sqrt_vecSqNorm w
          _ = 1 := by rw [hw_sq, Real.sqrt_one]
      nlinarith
    have hy'_le_c : vecDot w y' ≤ c := by
      refine le_csInf hS₁_ne ?_
      rintro _ ⟨x, hx, rfl⟩
      have h := hw_nonneg_D (x - y') ⟨x, hx, y', hy', rfl⟩
      rw [vecDot_sub_right] at h
      linarith
    have hval : vecDot w y' = vecDot w y + (ε / 2) * vecSqNorm w := by
      dsimp only [y']
      rw [vecDot_add_right, vecDot_smul_right, vecDot_self]
    rw [hval, hw_sq, mul_one] at hy'_le_c
    linarith

/-! ### Population LP over Randomized Sublevel Kernels & Lemma 3 -/

/-- Population weight mass `μ_m = E_P[w_m(X, Y)]`. -/
def weightMass {X Y : Type*} [Fintype X] [Fintype Y] {M : ℕ}
    (P_X : X → ℝ) (P_cond : X → Y → ℝ) (w : Fin M → X → Y → ℝ) (m : Fin M) : ℝ :=
  ∑ x : X, P_X x * ∑ y : Y, w m x y * P_cond x y

/-- Conditional weighted coverage `c_m(x, S) = ∑_{y ∈ S} w_m(x, y) P(y | x)`. -/
def covWeight {X Y : Type*} {M : ℕ}
    (P_cond : X → Y → ℝ) (w : Fin M → X → Y → ℝ) (m : Fin M) (x : X) (S : Finset Y) : ℝ :=
  ∑ y ∈ S, w m x y * P_cond x y

/-- Pointwise target RHS `b_m(x) = (1 - α_m) c_m(x, Y)`. -/
def targetRHS {X Y : Type*} [Fintype Y] {M : ℕ}
    (P_cond : X → Y → ℝ) (w : Fin M → X → Y → ℝ) (α : Fin M → ℝ) (m : Fin M) (x : X) : ℝ :=
  (1 - α m) * covWeight P_cond w m x Finset.univ

lemma weightMass_eq_sum_covWeight {X Y : Type*} [Fintype X] [Fintype Y] {M : ℕ}
    (P_X : X → ℝ) (P_cond : X → Y → ℝ) (w : Fin M → X → Y → ℝ) (m : Fin M) :
    weightMass P_X P_cond w m = ∑ x : X, P_X x * covWeight P_cond w m x Finset.univ := rfl

lemma sum_targetRHS {X Y : Type*} [Fintype X] [Fintype Y] {M : ℕ}
    (P_X : X → ℝ) (P_cond : X → Y → ℝ) (w : Fin M → X → Y → ℝ) (α : Fin M → ℝ) (m : Fin M) :
    ∑ x : X, P_X x * targetRHS P_cond w α m x = (1 - α m) * weightMass P_X P_cond w m := by
  unfold targetRHS weightMass covWeight
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- A randomized canonical-anchor kernel `π : X → Δ(A × Y)`. -/
def IsAnchorKernel {X Y A : Type*} [Fintype Y] [Fintype A] (π : X → Anchor A Y → ℝ) : Prop :=
  ∀ x : X, IsProbDist (π x)

/-- Constant full-set kernel `δ_{k_Y}` assigning probability 1 to `anchorUniv ℓ`. -/
noncomputable def fullSetKernel {X Y A : Type*} [Fintype Y] [Nonempty Y] [Fintype A] [Nonempty A]
    [DecidableEq Y] [DecidableEq A] (ℓ : A → Y → ℝ) : X → Anchor A Y → ℝ :=
  fun _ => diracDist (anchorUniv ℓ)

lemma isAnchorKernel_fullSet {X Y A : Type*} [Fintype Y] [Nonempty Y] [Fintype A] [Nonempty A]
    [DecidableEq Y] [DecidableEq A] (ℓ : A → Y → ℝ) :
    IsAnchorKernel (fullSetKernel (X := X) ℓ) :=
  fun _ => isProbDist_dirac _

/-- Paired-action population risk `R(π)` of a canonical-anchor kernel. -/
noncomputable def kernelRisk {X Y A : Type*} [Fintype X] [Fintype Y] [Fintype A]
    (ℓ : A → Y → ℝ) (mode : RiskMode X) (P_X : X → ℝ) (P_cond : X → Y → ℝ)
    (π : X → Anchor A Y → ℝ) : ℝ :=
  ∑ x : X, P_X x * ∑ k : Anchor A Y, π x k * anchorRisk ℓ mode (P_cond x) x k

/-- Set-level population risk `R_set(π) = E_X[∑_k π_X(k) r(X, S_k)]`. -/
noncomputable def kernelSetRisk {X Y A : Type*} [Fintype X] [Fintype Y] [Fintype A] [Nonempty A]
    (ℓ : A → Y → ℝ) (mode : RiskMode X) (P_X : X → ℝ) (P_cond : X → Y → ℝ)
    (π : X → Anchor A Y → ℝ) : ℝ :=
  ∑ x : X, P_X x * ∑ k : Anchor A Y, π x k * setRisk ℓ mode (P_cond x) x (sublevelSet ℓ k)

/-- Population weighted coverage `c_m(π) = E_X[∑_k π_X(k) c_m(X, S_k)]`. -/
noncomputable def kernelCov {X Y A : Type*} [Fintype X] [Fintype Y] [Fintype A] {M : ℕ}
    (ℓ : A → Y → ℝ) (P_X : X → ℝ) (P_cond : X → Y → ℝ) (w : Fin M → X → Y → ℝ)
    (π : X → Anchor A Y → ℝ) (m : Fin M) : ℝ :=
  ∑ x : X, P_X x * ∑ k : Anchor A Y, π x k * covWeight P_cond w m x (sublevelSet ℓ k)

/-- Population coverage shortfall `g_m(π) = (1 - α_m) μ_m - c_m(π)` (feasible iff `g_m(π) ≤ 0`). -/
noncomputable def kernelShortfall {X Y A : Type*} [Fintype X] [Fintype Y] [Fintype A] {M : ℕ}
    (ℓ : A → Y → ℝ) (P_X : X → ℝ) (P_cond : X → Y → ℝ)
    (w : Fin M → X → Y → ℝ) (α : Fin M → ℝ) (π : X → Anchor A Y → ℝ) (m : Fin M) : ℝ :=
  ∑ x : X, P_X x * (targetRHS P_cond w α m x -
    ∑ k : Anchor A Y, π x k * covWeight P_cond w m x (sublevelSet ℓ k))

lemma kernelShortfall_eq {X Y A : Type*} [Fintype X] [Fintype Y] [Fintype A] {M : ℕ}
    (ℓ : A → Y → ℝ) (P_X : X → ℝ) (P_cond : X → Y → ℝ)
    (w : Fin M → X → Y → ℝ) (α : Fin M → ℝ) (π : X → Anchor A Y → ℝ) (m : Fin M) :
    kernelShortfall ℓ P_X P_cond w α π m =
      (1 - α m) * weightMass P_X P_cond w m - kernelCov ℓ P_X P_cond w π m := by
  unfold kernelShortfall kernelCov
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, sum_targetRHS]


end SolveAll.GroupLabelConditionalROCP

end

end Papers.group_rocp
