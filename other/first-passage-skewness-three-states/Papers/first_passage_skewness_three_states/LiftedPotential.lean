module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "A sharp lower bound for entropy first-passage skewness in a three-state Markov
ring",
Hexagon 2611.00566v1 (2026), https://hexagonmath.org/2611.00566v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/first-passage-skewness-three-states/tree/010e6ca1e68bab62ab75ab7411cd29762554695e
-/

public import Papers.first_passage_skewness_three_states.Model
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Find

/-!
# Deterministic lifted entropy potential and exact threshold boundary

This module formalizes Section 2.1 of *A sharp lower bound for entropy first-passage
skewness in a three-state Markov ring* (Samuil Petkov), eqs. (9)–(12):

- The lifted entropy potential `F : ℤ → ℝ` satisfying `F(0) = 0`,
  `F(n + 1) - F(n) = ℓ_{n mod 3}`, and `F(n + 3) = F(n) + A`.
- The three-periodic decomposition `F(n) = (A / 3) n + β_{n mod 3}` and oscillation
  bound `Δ = max β - min β`.
- For every initial phase `i : Fin 3` and every threshold `q > Δ`, existence and
  uniqueness of the exact least threshold site
  `m_i(q) = min { n ∈ ℤ | F(n) - F(i) ≥ q }`, the strict bound `m_i(q) > i`, and the
  exact periodicity `m_i(q + A) = m_i(q) + 3` (even when individual `ℓ_j < 0`).
-/

namespace Papers.first_passage_skewness_three_states

@[expose] public section

noncomputable section

namespace FirstPassageSkewness

/-- Phase modulo 3 of an integer lifted site `n : ℤ`. -/
def phaseOfInt (n : ℤ) : Fin 3 :=
  ⟨(n % 3).toNat, by
    have h1 : 0 ≤ n % 3 := Int.emod_nonneg n (by decide)
    have h2 : n % 3 < 3 := Int.emod_lt_of_pos n (by decide)
    omega⟩

lemma phaseOfInt_zero : phaseOfInt 0 = 0 := by
  apply Fin.ext
  decide

lemma phaseOfInt_add_three (n : ℤ) : phaseOfInt (n + 3) = phaseOfInt n := by
  apply Fin.ext
  dsimp [phaseOfInt]
  have h : (n + 3) % 3 = n % 3 := by omega
  rw [h]

lemma phaseOfInt_fin (i : Fin 3) : phaseOfInt (i.val : ℤ) = i := by
  apply Fin.ext
  dsimp [phaseOfInt]
  have hi : i.val < 3 := i.isLt
  omega

namespace RingRates

/-- Three-periodic potential offset `β` in `F(n) = (A / 3) n + β_{n mod 3}` (paper eq. (10)). -/
def beta (Q : RingRates) (i : Fin 3) : ℝ :=
  match i.val with
  | 0 => 0
  | 1 => Q.edgeIncrement 0 - Q.affinity / 3
  | _ => Q.edgeIncrement 0 + Q.edgeIncrement 1 - 2 * Q.affinity / 3

/-- Maximum and minimum of the three-periodic offset `β`. -/
def betaMax (Q : RingRates) : ℝ :=
  max (max (Q.beta 0) (Q.beta 1)) (Q.beta 2)

/-- Minimum periodic potential offset `min (β₀, β₁, β₂)`. -/
def betaMin (Q : RingRates) : ℝ :=
  min (min (Q.beta 0) (Q.beta 1)) (Q.beta 2)

/-- Oscillation amplitude `Δ = max β - min β ≥ 0` (paper Section 2.1). -/
def betaSpread (Q : RingRates) : ℝ := Q.betaMax - Q.betaMin

lemma beta_le_betaMax (Q : RingRates) (i : Fin 3) : Q.beta i ≤ Q.betaMax := by
  unfold betaMax
  match i with
  | ⟨0, _⟩ => exact (le_max_left _ _).trans (le_max_left _ _)
  | ⟨1, _⟩ => exact (le_max_right _ _).trans (le_max_left _ _)
  | ⟨2, _⟩ => exact le_max_right _ _
  | ⟨_ + 3, hi⟩ => exact absurd hi (by omega)

lemma betaMin_le_beta (Q : RingRates) (i : Fin 3) : Q.betaMin ≤ Q.beta i := by
  unfold betaMin
  match i with
  | ⟨0, _⟩ => exact (min_le_left _ _).trans (min_le_left _ _)
  | ⟨1, _⟩ => exact (min_le_left _ _).trans (min_le_right _ _)
  | ⟨2, _⟩ => exact min_le_right _ _
  | ⟨_ + 3, hi⟩ => exact absurd hi (by omega)

lemma beta_sub_le_betaSpread (Q : RingRates) (i j : Fin 3) :
    Q.beta i - Q.beta j ≤ Q.betaSpread := by
  unfold betaSpread
  linarith [Q.beta_le_betaMax i, Q.betaMin_le_beta j]

lemma betaSpread_nonneg (Q : RingRates) : 0 ≤ Q.betaSpread := by
  have h := Q.beta_sub_le_betaSpread 0 0
  linarith

/-- Lifted entropy potential `F : ℤ → ℝ` (paper eq. (10), `eq:potential`). -/
def liftedPotential (Q : RingRates) (n : ℤ) : ℝ :=
  Q.affinity / 3 * (n : ℝ) + Q.beta (phaseOfInt n)

lemma liftedPotential_zero (Q : RingRates) : Q.liftedPotential 0 = 0 := by
  unfold liftedPotential
  rw [phaseOfInt_zero, Int.cast_zero]
  change Q.affinity / 3 * 0 + 0 = 0
  ring

/-- Exact one-step increment `F(n + 1) - F(n) = ℓ_{n mod 3}` (paper eq. (9)). -/
lemma liftedPotential_step (Q : RingRates) (n : ℤ) :
    Q.liftedPotential (n + 1) - Q.liftedPotential n = Q.edgeIncrement (phaseOfInt n) := by
  unfold liftedPotential
  rw [Int.cast_add, Int.cast_one]
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
    have h1 : 0 ≤ n % 3 := Int.emod_nonneg n (by decide)
    have h2 : n % 3 < 3 := Int.emod_lt_of_pos n (by decide)
    omega
  rcases hmod with h0 | h1 | h2
  · have hp0 : phaseOfInt n = 0 := by
      apply Fin.ext; dsimp [phaseOfInt]; omega
    have hp1 : phaseOfInt (n + 1) = 1 := by
      apply Fin.ext; dsimp [phaseOfInt]; omega
    rw [hp0, hp1]
    change Q.affinity / 3 * ((n : ℝ) + 1) + (Q.edgeIncrement 0 - Q.affinity / 3) -
        (Q.affinity / 3 * (n : ℝ) + 0) = Q.edgeIncrement 0
    ring
  · have hp1 : phaseOfInt n = 1 := by
      apply Fin.ext; dsimp [phaseOfInt]; omega
    have hp2 : phaseOfInt (n + 1) = 2 := by
      apply Fin.ext; dsimp [phaseOfInt]; omega
    rw [hp1, hp2]
    change Q.affinity / 3 * ((n : ℝ) + 1) +
        (Q.edgeIncrement 0 + Q.edgeIncrement 1 - 2 * Q.affinity / 3) -
        (Q.affinity / 3 * (n : ℝ) + (Q.edgeIncrement 0 - Q.affinity / 3)) = Q.edgeIncrement 1
    ring
  · have hp2 : phaseOfInt n = 2 := by
      apply Fin.ext; dsimp [phaseOfInt]; omega
    have hp0 : phaseOfInt (n + 1) = 0 := by
      apply Fin.ext; dsimp [phaseOfInt]; omega
    rw [hp2, hp0]
    have hsum := Q.sum_edgeIncrements
    change Q.affinity / 3 * ((n : ℝ) + 1) + 0 -
        (Q.affinity / 3 * (n : ℝ) +
          (Q.edgeIncrement 0 + Q.edgeIncrement 1 - 2 * Q.affinity / 3)) = Q.edgeIncrement 2
    linarith

/-- Exact three-step periodicity `F(n + 3) = F(n) + A` (paper eq. (10)). -/
lemma liftedPotential_add_three (Q : RingRates) (n : ℤ) :
    Q.liftedPotential (n + 3) = Q.liftedPotential n + Q.affinity := by
  unfold liftedPotential
  rw [phaseOfInt_add_three, Int.cast_add, Int.cast_ofNat]
  ring

/-- For `n ≤ i`, the lifted entropy gain never exceeds `Δ = betaSpread`. -/
lemma liftedPotential_sub_le_betaSpread_of_le (Q : RingRates) (i : Fin 3) {n : ℤ}
    (hn : n ≤ (i.val : ℤ)) :
    Q.liftedPotential n - Q.liftedPotential (i.val : ℤ) ≤ Q.betaSpread := by
  unfold liftedPotential
  rw [phaseOfInt_fin]
  have hcast : (n : ℝ) ≤ ((i.val : ℤ) : ℝ) := Int.cast_le.mpr hn
  have hlin : Q.affinity / 3 * (n : ℝ) - Q.affinity / 3 * ((i.val : ℤ) : ℝ) ≤ 0 := by
    have h := mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg Q.affinity_pos.le (by linarith : (0 : ℝ) ≤ 3))
      (by linarith : (n : ℝ) - ((i.val : ℤ) : ℝ) ≤ 0)
    linarith [show Q.affinity / 3 * ((n : ℝ) - ((i.val : ℤ) : ℝ)) =
      Q.affinity / 3 * (n : ℝ) - Q.affinity / 3 * ((i.val : ℤ) : ℝ) by ring]
  have hbeta := Q.beta_sub_le_betaSpread (phaseOfInt n) i
  linarith

/-- For every threshold `q`, some site strictly above `i` reaches `F(n) - F(i) ≥ q`. -/
lemma exists_threshold_nat (Q : RingRates) (i : Fin 3) (q : ℝ) :
    ∃ k : ℕ, q ≤ Q.liftedPotential ((i.val : ℤ) + 1 + (k : ℤ)) - Q.liftedPotential (i.val : ℤ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (3 * (q + Q.betaSpread) / Q.affinity)
  refine ⟨k, ?_⟩
  unfold liftedPotential
  rw [phaseOfInt_fin]
  simp only [Int.cast_add, Int.cast_one, Int.cast_natCast]
  have hA : 0 < Q.affinity := Q.affinity_pos
  have hk' : 3 * (q + Q.betaSpread) < Q.affinity * (k : ℝ) := by
    have h := (div_lt_iff₀ hA).mp hk
    linarith [mul_comm Q.affinity (k : ℝ)]
  have hlin : Q.affinity / 3 * ((i.val : ℝ) + 1 + (k : ℝ)) - Q.affinity / 3 * (i.val : ℝ) =
      Q.affinity / 3 + Q.affinity * (k : ℝ) / 3 := by ring
  have hbeta := Q.beta_sub_le_betaSpread i (phaseOfInt ((i.val : ℤ) + 1 + (k : ℤ)))
  linarith

open Classical in
/-- Exact deterministic threshold boundary `m_i(q) = min { n ∈ ℤ | F(n) - F(i) ≥ q }`
(paper eq. (11), `eq:boundary`), valid for `q > Δ`. -/
def thresholdBoundary (Q : RingRates) (i : Fin 3) (q : ℝ) : ℤ :=
  (i.val : ℤ) + 1 + (Nat.find (Q.exists_threshold_nat i q) : ℤ)

lemma thresholdBoundary_gt (Q : RingRates) (i : Fin 3) (q : ℝ) :
    (i.val : ℤ) < Q.thresholdBoundary i q := by
  unfold thresholdBoundary
  omega

open Classical in
lemma thresholdBoundary_ge (Q : RingRates) (i : Fin 3) (q : ℝ) :
    q ≤ Q.liftedPotential (Q.thresholdBoundary i q) - Q.liftedPotential (i.val : ℤ) := by
  unfold thresholdBoundary
  exact Nat.find_spec (Q.exists_threshold_nat i q)

open Classical in
lemma thresholdBoundary_lt_of_lt (Q : RingRates) (i : Fin 3) {q : ℝ}
    (hq : Q.betaSpread < q) {n : ℤ} (hn : n < Q.thresholdBoundary i q) :
    Q.liftedPotential n - Q.liftedPotential (i.val : ℤ) < q := by
  by_cases hle : n ≤ (i.val : ℤ)
  · exact (Q.liftedPotential_sub_le_betaSpread_of_le i hle).trans_lt hq
  · have hgt : (i.val : ℤ) < n := lt_of_not_ge hle
    set k : ℕ := (n - (i.val : ℤ) - 1).toNat
    have hn_eq : n = (i.val : ℤ) + 1 + (k : ℤ) := by omega
    have hk_lt : k < Nat.find (Q.exists_threshold_nat i q) := by
      unfold thresholdBoundary at hn
      omega
    have hnot := Nat.find_min (Q.exists_threshold_nat i q) hk_lt
    rw [hn_eq]
    exact lt_of_not_ge hnot

/-- Characterization and uniqueness of `m_i(q)` for `q > Δ`. -/
theorem thresholdBoundary_unique (Q : RingRates) (i : Fin 3) {q : ℝ}
    (hq : Q.betaSpread < q) {m : ℤ}
    (hge : q ≤ Q.liftedPotential m - Q.liftedPotential (i.val : ℤ))
    (hmin : ∀ n : ℤ, n < m → Q.liftedPotential n - Q.liftedPotential (i.val : ℤ) < q) :
    m = Q.thresholdBoundary i q := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := Q.thresholdBoundary_lt_of_lt i hq hlt
    linarith
  · have := hmin (Q.thresholdBoundary i q) hgt
    have := Q.thresholdBoundary_ge i q
    linarith

/-- Exact threshold-boundary periodicity `m_i(q + A) = m_i(q) + 3` for `q > Δ`
(paper eq. (12), `eq:exact-boundary`). -/
theorem thresholdBoundary_add_affinity (Q : RingRates) (i : Fin 3) {q : ℝ}
    (hq : Q.betaSpread < q) :
    Q.thresholdBoundary i (q + Q.affinity) = Q.thresholdBoundary i q + 3 := by
  have hq' : Q.betaSpread < q + Q.affinity := by linarith [Q.affinity_pos]
  symm
  apply Q.thresholdBoundary_unique i hq'
  · rw [Q.liftedPotential_add_three]
    linarith [Q.thresholdBoundary_ge i q]
  · intro n hn
    have hpred : n - 3 < Q.thresholdBoundary i q := by omega
    have hn_eq : n = (n - 3) + 3 := by omega
    rw [hn_eq, Q.liftedPotential_add_three]
    linarith [Q.thresholdBoundary_lt_of_lt i hq hpred]

end RingRates

end FirstPassageSkewness

end
end

end Papers.first_passage_skewness_three_states
