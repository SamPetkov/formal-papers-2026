module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "An Independent Universal 0-1 Dual Collapse Proof and Unconditional Lean 4 Formalization of the Wide Partition Conjecture and Wide Latin Tableau Colorability for Four Distinct Part Sizes",
Hexagon 2612.01997v1 (2026), https://hexagonmath.org/2612.01997v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/wide-partition-q4-lean/tree/e7c3c63b73c285a745910ef339e43a94694eda03
-/

public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

/-!
# Module 4: Theorem 3 — Exact Fourier–Motzkin Reduction $\mathcal{B}_4^{\mathrm{sym}} \neq \emptyset \iff H_{24}$

Proves completely over `ℚ` (zero external hypotheses):
1. `H24Holds L U r`: the 24 symmetric Hoffman inequalities for a `3 × 3` symmetric box-constrained
   transportation problem on `Fin 3 × Fin 3` (indices `0, 1, 2` corresponding to blocks `2, 3, 4`).
2. `fourier_motzkin_H24`: `H24Holds L U r` (with symmetric `L, U`) implies there exists a
   symmetric rational matrix `S : Fin 3 → Fin 3 → ℚ` with row/column sums `r` and `L u v ≤ S u v ≤ U u v`.
3. `H24_necessary`: Conversely, existence of any feasible `S : Fin 3 → Fin 3 → ℚ` implies `H24Holds L U r`.
-/

namespace Papers.wide_partition_q4

@[expose] public section

open Finset BigOperators

namespace WidePartitionQ4

/-- The 24 symmetric Hoffman inequalities `H₂₄` on `Fin 3 × Fin 3`
(where indices `0, 1, 2` represent blocks `2, 3, 4`). -/
structure H24Holds (L U : Fin 3 → Fin 3 → ℚ) (r : Fin 3 → ℚ) : Prop where
  box_00 : L 0 0 ≤ U 0 0
  box_01 : L 0 1 ≤ U 0 1
  box_02 : L 0 2 ≤ U 0 2
  box_11 : L 1 1 ≤ U 1 1
  box_12 : L 1 2 ≤ U 1 2
  box_22 : L 2 2 ≤ U 2 2
  rowU_0 : r 0 ≤ U 0 0 + U 0 1 + U 0 2
  rowL_0 : L 0 0 + L 0 1 + L 0 2 ≤ r 0
  rowU_1 : r 1 ≤ U 0 1 + U 1 1 + U 1 2
  rowL_1 : L 0 1 + L 1 1 + L 1 2 ≤ r 1
  rowU_2 : r 2 ≤ U 0 2 + U 1 2 + U 2 2
  rowL_2 : L 0 2 + L 1 2 + L 2 2 ≤ r 2
  sq1_0 : r 0 - r 1 - r 2 ≤ U 0 0 - (L 1 1 + 2 * L 1 2 + L 2 2)
  sq2_0 : r 1 + r 2 - r 0 ≤ (U 1 1 + 2 * U 1 2 + U 2 2) - L 0 0
  sq1_1 : r 1 - r 0 - r 2 ≤ U 1 1 - (L 0 0 + 2 * L 0 2 + L 2 2)
  sq2_1 : r 0 + r 2 - r 1 ≤ (U 0 0 + 2 * U 0 2 + U 2 2) - L 1 1
  sq1_2 : r 2 - r 0 - r 1 ≤ U 2 2 - (L 0 0 + 2 * L 0 1 + L 1 1)
  sq2_2 : r 0 + r 1 - r 2 ≤ (U 0 0 + 2 * U 0 1 + U 1 1) - L 2 2
  off_0_1 : r 0 - r 1 ≤ (U 0 0 + U 0 2) - (L 1 1 + L 1 2)
  off_1_0 : r 1 - r 0 ≤ (U 1 1 + U 1 2) - (L 0 0 + L 0 2)
  off_0_2 : r 0 - r 2 ≤ (U 0 0 + U 0 1) - (L 2 2 + L 1 2)
  off_2_0 : r 2 - r 0 ≤ (U 2 2 + U 1 2) - (L 0 0 + L 0 1)
  off_1_2 : r 1 - r 2 ≤ (U 1 1 + U 0 1) - (L 2 2 + L 0 2)
  off_2_1 : r 2 - r 1 ≤ (U 2 2 + U 0 2) - (L 1 1 + L 0 1)

/-- **Theorem 3 (Sufficiency via exact Fourier–Motzkin lifting of `b`, then `(a, c)`):**
If `L, U` are symmetric and `H24Holds L U r`, then there exists a symmetric rational matrix
`S : Fin 3 → Fin 3 → ℚ` satisfying row/col sums `r` and box bounds `L u v ≤ S u v ≤ U u v`. -/
theorem fourier_motzkin_H24 {L U : Fin 3 → Fin 3 → ℚ} {r : Fin 3 → ℚ}
    (hL_sym : ∀ u v, L u v = L v u)
    (hU_sym : ∀ u v, U u v = U v u)
    (h : H24Holds L U r) :
    ∃ S : Fin 3 → Fin 3 → ℚ,
      (∀ u, ∑ v, S u v = r u) ∧
      (∀ v, ∑ u, S u v = r v) ∧
      (∀ u v, L u v ≤ S u v ∧ S u v ≤ U u v) := by
  -- The 6 Fourier–Motzkin lower bounds and 6 upper bounds on `b = S 1 2`:
  let LB0 := L 1 2
  let LB1 := r 1 - U 0 1 - U 1 1
  let LB2 := r 2 - U 0 2 - U 2 2
  let LB3 := L 0 0 - r 0 + r 1 + L 0 2 - U 1 1
  let LB4 := L 0 0 - r 0 + r 2 + L 0 1 - U 2 2
  let LB5 := (L 0 0 - r 0 + r 1 + r 2 - U 1 1 - U 2 2) / 2
  let UB0 := U 1 2
  let UB1 := r 1 - L 0 1 - L 1 1
  let UB2 := r 2 - L 0 2 - L 2 2
  let UB3 := U 0 0 - r 0 + r 1 + U 0 2 - L 1 1
  let UB4 := U 0 0 - r 0 + r 2 + U 0 1 - L 2 2
  let UB5 := (U 0 0 - r 0 + r 1 + r 2 - L 1 1 - L 2 2) / 2
  -- All 36 pairwise inequalities `LBᵢ ≤ UBⱼ` follow by linear combinations of `H24Holds` (weights ∈ {0, 1/2, 1}):
  have h00 : LB0 ≤ UB0 := by dsimp [LB0, UB0]; linarith [h.box_12]
  have h01 : LB0 ≤ UB1 := by dsimp [LB0, UB1]; linarith [h.rowL_1]
  have h02 : LB0 ≤ UB2 := by dsimp [LB0, UB2]; linarith [h.rowL_2]
  have h03 : LB0 ≤ UB3 := by dsimp [LB0, UB3]; linarith [h.off_0_1]
  have h04 : LB0 ≤ UB4 := by dsimp [LB0, UB4]; linarith [h.off_0_2]
  have h05 : LB0 ≤ UB5 := by dsimp [LB0, UB5]; linarith [h.sq1_0]
  have h10 : LB1 ≤ UB0 := by dsimp [LB1, UB0]; linarith [h.rowU_1]
  have h11 : LB1 ≤ UB1 := by dsimp [LB1, UB1]; linarith [h.box_01, h.box_11]
  have h12 : LB1 ≤ UB2 := by dsimp [LB1, UB2]; linarith [h.off_1_2]
  have h13 : LB1 ≤ UB3 := by dsimp [LB1, UB3]; linarith [h.rowU_0, h.box_11]
  have h14 : LB1 ≤ UB4 := by dsimp [LB1, UB4]; linarith [h.sq2_2, h.box_01]
  have h15 : LB1 ≤ UB5 := by dsimp [LB1, UB5]; linarith [h.rowU_0, h.sq2_2, h.box_11]
  have h20 : LB2 ≤ UB0 := by dsimp [LB2, UB0]; linarith [h.rowU_2]
  have h21 : LB2 ≤ UB1 := by dsimp [LB2, UB1]; linarith [h.off_2_1]
  have h22 : LB2 ≤ UB2 := by dsimp [LB2, UB2]; linarith [h.box_02, h.box_22]
  have h23 : LB2 ≤ UB3 := by dsimp [LB2, UB3]; linarith [h.sq2_1, h.box_02]
  have h24 : LB2 ≤ UB4 := by dsimp [LB2, UB4]; linarith [h.rowU_0, h.box_22]
  have h25 : LB2 ≤ UB5 := by dsimp [LB2, UB5]; linarith [h.rowU_0, h.sq2_1, h.box_22]
  have h30 : LB3 ≤ UB0 := by dsimp [LB3, UB0]; linarith [h.off_1_0]
  have h31 : LB3 ≤ UB1 := by dsimp [LB3, UB1]; linarith [h.rowL_0, h.box_11]
  have h32 : LB3 ≤ UB2 := by dsimp [LB3, UB2]; linarith [h.sq1_1, h.box_02]
  have h33 : LB3 ≤ UB3 := by dsimp [LB3, UB3]; linarith [h.box_00, h.box_02, h.box_11]
  have h34 : LB3 ≤ UB4 := by dsimp [LB3, UB4]; linarith [h.box_00, h.off_1_2]
  have h35 : LB3 ≤ UB5 := by dsimp [LB3, UB5]; linarith [h.box_00, h.sq1_1, h.box_11]
  have h40 : LB4 ≤ UB0 := by dsimp [LB4, UB0]; linarith [h.off_2_0]
  have h41 : LB4 ≤ UB1 := by dsimp [LB4, UB1]; linarith [h.sq1_2, h.box_01]
  have h42 : LB4 ≤ UB2 := by dsimp [LB4, UB2]; linarith [h.rowL_0, h.box_22]
  have h43 : LB4 ≤ UB3 := by dsimp [LB4, UB3]; linarith [h.box_00, h.off_2_1]
  have h44 : LB4 ≤ UB4 := by dsimp [LB4, UB4]; linarith [h.box_00, h.box_01, h.box_22]
  have h45 : LB4 ≤ UB5 := by dsimp [LB4, UB5]; linarith [h.box_00, h.sq1_2, h.box_22]
  have h50 : LB5 ≤ UB0 := by dsimp [LB5, UB0]; linarith [h.sq2_0]
  have h51 : LB5 ≤ UB1 := by dsimp [LB5, UB1]; linarith [h.rowL_0, h.sq1_2, h.box_11]
  have h52 : LB5 ≤ UB2 := by dsimp [LB5, UB2]; linarith [h.rowL_0, h.sq1_1, h.box_22]
  have h53 : LB5 ≤ UB3 := by dsimp [LB5, UB3]; linarith [h.box_00, h.sq2_1, h.box_11]
  have h54 : LB5 ≤ UB4 := by dsimp [LB5, UB4]; linarith [h.box_00, h.sq2_2, h.box_22]
  have h55 : LB5 ≤ UB5 := by dsimp [LB5, UB5]; linarith [h.box_00, h.box_11, h.box_22]
  -- Choose `b := max LBᵢ`
  let b : ℚ := max (max (max LB0 LB1) (max LB2 LB3)) (max LB4 LB5)
  have hb_L0 : LB0 ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hb_L1 : LB1 ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hb_L2 : LB2 ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have hb_L3 : LB3 ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have hb_L4 : LB4 ≤ b := le_trans (le_max_left _ _) (le_max_right _ _)
  have hb_L5 : LB5 ≤ b := le_trans (le_max_right _ _) (le_max_right _ _)
  have hb_U0 : b ≤ UB0 := max_le (max_le (max_le h00 h10) (max_le h20 h30)) (max_le h40 h50)
  have hb_U1 : b ≤ UB1 := max_le (max_le (max_le h01 h11) (max_le h21 h31)) (max_le h41 h51)
  have hb_U2 : b ≤ UB2 := max_le (max_le (max_le h02 h12) (max_le h22 h32)) (max_le h42 h52)
  have hb_U3 : b ≤ UB3 := max_le (max_le (max_le h03 h13) (max_le h23 h33)) (max_le h43 h53)
  have hb_U4 : b ≤ UB4 := max_le (max_le (max_le h04 h14) (max_le h24 h34)) (max_le h44 h54)
  have hb_U5 : b ≤ UB5 := max_le (max_le (max_le h05 h15) (max_le h25 h35)) (max_le h45 h55)
  -- Construct `(a, c)` in `[a_lo, a_hi] × [c_lo, c_hi]` with `a + c ∈ [s_lo, s_hi]`
  let a_lo := max (L 1 1) (r 1 - U 0 1 - b)
  let a_hi := min (U 1 1) (r 1 - L 0 1 - b)
  let c_lo := max (L 2 2) (r 2 - U 0 2 - b)
  let c_hi := min (U 2 2) (r 2 - L 0 2 - b)
  let s_lo := L 0 0 - r 0 + r 1 + r 2 - 2 * b
  let s_hi := U 0 0 - r 0 + r 1 + r 2 - 2 * b
  have ha_le : a_lo ≤ a_hi := by
    apply max_le <;> apply le_min
    · exact h.box_11
    · dsimp [UB1] at hb_U1; linarith
    · dsimp [LB1] at hb_L1; linarith
    · linarith [h.box_01]
  have hc_le : c_lo ≤ c_hi := by
    apply max_le <;> apply le_min
    · exact h.box_22
    · dsimp [UB2] at hb_U2; linarith
    · dsimp [LB2] at hb_L2; linarith
    · linarith [h.box_02]
  have hs_le : s_lo ≤ s_hi := by dsimp [s_lo, s_hi]; linarith [h.box_00]
  have hac_hi : a_lo + c_lo ≤ s_hi := by
    have h1 : L 1 1 + L 2 2 ≤ s_hi := by dsimp [s_hi, UB5] at hb_U5 ⊢; linarith
    have h2 : L 1 1 + (r 2 - U 0 2 - b) ≤ s_hi := by dsimp [s_hi, UB3] at hb_U3 ⊢; linarith
    have h3 : (r 1 - U 0 1 - b) + L 2 2 ≤ s_hi := by dsimp [s_hi, UB4] at hb_U4 ⊢; linarith
    have h4 : (r 1 - U 0 1 - b) + (r 2 - U 0 2 - b) ≤ s_hi := by dsimp [s_hi]; linarith [h.rowU_0]
    rcases max_choice (L 1 1) (r 1 - U 0 1 - b) with ha1 | ha2 <;>
      rcases max_choice (L 2 2) (r 2 - U 0 2 - b) with hc1 | hc2 <;>
      dsimp [a_lo, c_lo] <;> linarith
  have hac_lo : s_lo ≤ a_hi + c_hi := by
    have h1 : s_lo ≤ U 1 1 + U 2 2 := by dsimp [s_lo, LB5] at hb_L5 ⊢; linarith
    have h2 : s_lo ≤ U 1 1 + (r 2 - L 0 2 - b) := by dsimp [s_lo, LB3] at hb_L3 ⊢; linarith
    have h3 : s_lo ≤ (r 1 - L 0 1 - b) + U 2 2 := by dsimp [s_lo, LB4] at hb_L4 ⊢; linarith
    have h4 : s_lo ≤ (r 1 - L 0 1 - b) + (r 2 - L 0 2 - b) := by dsimp [s_lo]; linarith [h.rowL_0]
    rcases min_choice (U 1 1) (r 1 - L 0 1 - b) with ha1 | ha2 <;>
      rcases min_choice (U 2 2) (r 2 - L 0 2 - b) with hc1 | hc2 <;>
      dsimp [a_hi, c_hi] <;> linarith
  let sumAC : ℚ := max (a_lo + c_lo) s_lo
  have hsum_ge_ac : a_lo + c_lo ≤ sumAC := le_max_left _ _
  have hsum_ge_s : s_lo ≤ sumAC := le_max_right _ _
  have hsum_le_s : sumAC ≤ s_hi := max_le hac_hi hs_le
  have hsum_le_ac : sumAC ≤ a_hi + c_hi := max_le (by linarith) hac_lo
  let a : ℚ := min a_hi (sumAC - c_lo)
  let c : ℚ := sumAC - a
  have ha_ge : a_lo ≤ a := le_min ha_le (by linarith)
  have ha_ub : a ≤ a_hi := min_le_left _ _
  have hc_ge : c_lo ≤ c := by
    have : a ≤ sumAC - c_lo := min_le_right _ _
    linarith
  have hc_ub : c ≤ c_hi := by
    rcases min_choice a_hi (sumAC - c_lo) with h1 | h2
    · dsimp [c, a]; rw [h1]; linarith
    · dsimp [c, a]; rw [h2]; linarith
  -- Build symmetric matrix `S : Fin 3 → Fin 3 → ℚ`
  let S : Fin 3 → Fin 3 → ℚ := fun u v =>
    match u, v with
    | ⟨0, _⟩, ⟨0, _⟩ => r 0 - r 1 - r 2 + a + 2 * b + c
    | ⟨0, _⟩, ⟨1, _⟩ => r 1 - a - b
    | ⟨1, _⟩, ⟨0, _⟩ => r 1 - a - b
    | ⟨0, _⟩, ⟨2, _⟩ => r 2 - b - c
    | ⟨2, _⟩, ⟨0, _⟩ => r 2 - b - c
    | ⟨1, _⟩, ⟨1, _⟩ => a
    | ⟨1, _⟩, ⟨2, _⟩ => b
    | ⟨2, _⟩, ⟨1, _⟩ => b
    | ⟨2, _⟩, ⟨2, _⟩ => c
  refine ⟨S, ?_, ?_, ?_⟩
  · intro u
    match u with
    | ⟨0, _⟩ => simp only [Fin.sum_univ_three, S]; change _ = r 0; ring
    | ⟨1, _⟩ => simp only [Fin.sum_univ_three, S]; change _ = r 1; ring
    | ⟨2, _⟩ => simp only [Fin.sum_univ_three, S]; change _ = r 2; ring
  · intro v
    match v with
    | ⟨0, _⟩ => simp only [Fin.sum_univ_three, S]; change _ = r 0; ring
    | ⟨1, _⟩ => simp only [Fin.sum_univ_three, S]; change _ = r 1; ring
    | ⟨2, _⟩ => simp only [Fin.sum_univ_three, S]; change _ = r 2; ring
  · intro u v
    have ha1 : L 1 1 ≤ a := le_trans (le_max_left _ _) ha_ge
    have ha2 : r 1 - U 0 1 - b ≤ a := le_trans (le_max_right _ _) ha_ge
    have ha3 : a ≤ U 1 1 := le_trans ha_ub (min_le_left _ _)
    have ha4 : a ≤ r 1 - L 0 1 - b := le_trans ha_ub (min_le_right _ _)
    have hc1 : L 2 2 ≤ c := le_trans (le_max_left _ _) hc_ge
    have hc2 : r 2 - U 0 2 - b ≤ c := le_trans (le_max_right _ _) hc_ge
    have hc3 : c ≤ U 2 2 := le_trans hc_ub (min_le_left _ _)
    have hc4 : c ≤ r 2 - L 0 2 - b := le_trans hc_ub (min_le_right _ _)
    fin_cases u <;> fin_cases v <;> dsimp [S] <;> constructor
    · dsimp [s_lo, c] at hsum_ge_s ⊢; linarith
    · dsimp [s_hi, c] at hsum_le_s ⊢; linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · rw [hL_sym 1 0]; linarith
    · rw [hU_sym 1 0]; linarith
    · exact ha1
    · exact ha3
    · exact hb_L0
    · exact hb_U0
    · rw [hL_sym 2 0]; linarith
    · rw [hU_sym 2 0]; linarith
    · rw [hL_sym 2 1]; exact hb_L0
    · rw [hU_sym 2 1]; exact hb_U0
    · exact hc1
    · exact hc3

/-- **Theorem 3 (Necessity):** Every feasible matrix `S` in `B₄` satisfies all 24 inequalities of `H₂₄`. -/
theorem H24_necessary {L U : Fin 3 → Fin 3 → ℚ} {r : Fin 3 → ℚ}
    (hL_sym : ∀ u v, L u v = L v u)
    (hU_sym : ∀ u v, U u v = U v u)
    (S : Fin 3 → Fin 3 → ℚ)
    (hrow : ∀ u, ∑ v, S u v = r u)
    (hcol : ∀ v, ∑ u, S u v = r v)
    (hbox : ∀ u v, L u v ≤ S u v ∧ S u v ≤ U u v) :
    H24Holds L U r := by
  have hr0 := hrow 0; have hr1 := hrow 1; have hr2 := hrow 2
  have hc0 := hcol 0; have hc1 := hcol 1; have hc2 := hcol 2
  simp only [Fin.sum_univ_three] at hr0 hr1 hr2 hc0 hc1 hc2
  have b00 := hbox 0 0; have b01 := hbox 0 1; have b02 := hbox 0 2
  have b10 := hbox 1 0; have b11 := hbox 1 1; have b12 := hbox 1 2
  have b20 := hbox 2 0; have b21 := hbox 2 1; have b22 := hbox 2 2
  rw [hL_sym 1 0, hU_sym 1 0] at b10
  rw [hL_sym 2 0, hU_sym 2 0] at b20
  rw [hL_sym 2 1, hU_sym 2 1] at b21
  exact {
    box_00 := by linarith, box_01 := by linarith, box_02 := by linarith,
    box_11 := by linarith, box_12 := by linarith, box_22 := by linarith,
    rowU_0 := by linarith, rowL_0 := by linarith,
    rowU_1 := by linarith, rowL_1 := by linarith,
    rowU_2 := by linarith, rowL_2 := by linarith,
    sq1_0 := by linarith, sq2_0 := by linarith,
    sq1_1 := by linarith, sq2_1 := by linarith,
    sq1_2 := by linarith, sq2_2 := by linarith,
    off_0_1 := by linarith, off_1_0 := by linarith,
    off_0_2 := by linarith, off_2_0 := by linarith,
    off_1_2 := by linarith, off_2_1 := by linarith
  }

end WidePartitionQ4

end Papers.wide_partition_q4
