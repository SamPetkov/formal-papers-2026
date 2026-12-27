module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "A Sharp Dimension Dichotomy for Rank-Deficiency Bounds under Random Linear
Scrambling",
Hexagon 2612.01050v1 (29 November 2026), https://hexagonmath.org/2612.01050v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/scrambling-rank-lean/tree/8fa88acc21e33ab0ff116648288bb11fc07ecd5a
-/

public import Papers.scrambling_rank.Part03

/-!
# A Sharp Dimension Dichotomy for Rank-Deficiency Bounds under Random Linear Scrambling (Main
Theorems)

Part 4 of 4 of the Lean 4 formalization of Hexagon `2612.01050v1`.
-/

namespace Papers.scrambling_rank

@[expose] public section

namespace SolveAll.LinearScramblingRankDeficiency
open scoped BigOperators Matrix

/-- Global optimality for `s = 2`: for EVERY pair `G` (singular or nonsingular) and EVERY
`m ≥ 1, r ≥ 1`, `R_{m,r}(G) ≥ min(r, m)`. -/
theorem rankDeficiency_ge_min_dim_two {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (G : Fin 2 → Matrix (Fin m) (Fin m) (ZMod 2)) :
    ((min r m : ℕ) : ℝ) ≤ rankDeficiency G r := by
  by_cases hrm : r ≤ m
  · rw [min_eq_left hrm]
    have hq := rankDeficiency_ge_quadratic (s := 2) le_rfl hr (by omega) G
    simpa using hq
  · push Not at hrm
    rw [min_eq_right (le_of_lt hrm)]
    have hq := rankDeficiency_ge_quadratic (s := 2) le_rfl hm (by omega) G
    have hm_le : (m : ℝ) ≤ rankDeficiency G m := by simpa using hq
    exact le_trans hm_le (rankDeficiency_mono (by omega) G (le_of_lt hrm))

/-- Exact `s = 2` characterization for the anti-diagonal `(0, m, 2)`-net pair `(I_m, J_m)`
under exact `E = ∞` semantics: `R_{m,r}(I_m, J_m) = min(r, m)` for all `m ≥ 1, r ≥ 1`. -/
theorem exact_rankDeficiency_dim_two_antidiag {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    rankDeficiency (![1, antiDiag m] : Fin 2 → Matrix (Fin m) (Fin m) (ZMod 2)) r =
      ((min r m : ℕ) : ℝ) :=
  le_antisymm (rankDeficiency_dim_two_antidiag_le hm) (rankDeficiency_ge_min_dim_two hm hr _)

/-! ### Section 5: Universal Disproofs for `s ≥ 3` and Master Sharp Dichotomy -/

lemma sq_le_two_pow (k : ℕ) (hk : 4 ≤ k) : k ^ 2 ≤ 2 ^ k := by
  refine Nat.le_induction ?base ?step k hk
  case base => decide
  case step =>
    intro n hn ih
    have h2n : 2 * n + 1 ≤ n ^ 2 := by nlinarith
    calc (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
      _ ≤ n ^ 2 + n ^ 2 := Nat.add_le_add_left h2n _
      _ ≤ 2 ^ n + 2 ^ n := Nat.add_le_add ih ih
      _ = 2 ^ (n + 1) := by rw [pow_succ]; ring

/-- Universal disproof of Pan's Remark 8 / SolveAll uniform bound for ALL dimensions `s ≥ 3`:
for EVERY `s ≥ 3` and EVERY real constant `C`, there exist `m ≥ 1` and `r ≥ 1` such that
EVERY tuple of generating matrices `G` (singular or nonsingular) violates
`R_{m,r}(G) ≤ C * r * log₂(m + 1)`. -/
theorem disproof_for_dim_ge_three (s : ℕ) (hs : 3 ≤ s) (C : ℝ) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ r : ℕ, 1 ≤ r ∧ ∀ G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2),
      C * (r : ℝ) * log2 ((m : ℝ) + 1) < rankDeficiency G r := by
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (2 * ((s - 1 : ℕ) : ℝ) * C / ((s - 2 : ℕ) : ℝ))
  let k := max 4 k₀
  have hk4 : 4 ≤ k := le_max_left 4 k₀
  have hs2_pos : (0 : ℝ) < ((s - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkC : 2 * ((s - 1 : ℕ) : ℝ) * C < ((s - 2 : ℕ) : ℝ) * (k : ℝ) := by
    have h1 : 2 * ((s - 1 : ℕ) : ℝ) * C / ((s - 2 : ℕ) : ℝ) < (k : ℝ) :=
      lt_of_lt_of_le hk₀ (Nat.cast_le.mpr (le_max_right 4 k₀))
    have h2 := (div_lt_iff₀ hs2_pos).mp h1
    linarith
  let m : ℕ := 2 ^ k - 1
  have h2k_ge : 16 ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hk4
    omega
  have hm1 : 1 ≤ m := by omega
  let r : ℕ := (s - 1) * m
  have hr1 : 1 ≤ r := Nat.mul_pos (by omega) hm1
  refine ⟨m, hm1, r, hr1, fun G => ?_⟩
  have hlog : log2 ((m : ℝ) + 1) = (k : ℝ) := by
    have hm_eq : (m : ℝ) + 1 = (2 : ℝ) ^ k := by
      have h1 : m + 1 = 2 ^ k := by omega
      exact_mod_cast h1
    rw [hm_eq, log2_two_pow]
  rw [hlog]
  have hlb := rankDeficiency_ge_full_m (by omega) hm1 G
  have hsq : ((k : ℝ) ^ 2) ≤ (2 : ℝ) ^ k := by exact_mod_cast sq_le_two_pow k hk4
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep1 : 2 * ((s - 1 : ℕ) : ℝ) * C * (k : ℝ) < ((s - 2 : ℕ) : ℝ) * (k : ℝ) ^ 2 := by
    have hmul := mul_lt_mul_of_pos_right hkC hk_pos
    have hrhs : ((s - 2 : ℕ) : ℝ) * (k : ℝ) * (k : ℝ) = ((s - 2 : ℕ) : ℝ) * (k : ℝ) ^ 2 := by ring
    linarith only [hmul, hrhs]
  have hstep2 : ((s - 2 : ℕ) : ℝ) * (k : ℝ) ^ 2 < ((s - 2 : ℕ) : ℝ) * (m : ℝ) + (s : ℝ) := by
    have h2k_eq : (2 : ℝ) ^ k = (m : ℝ) + 1 := by
      have h1 : m + 1 = 2 ^ k := by omega
      exact_mod_cast h1.symm
    have hs_eq : (s : ℝ) = ((s - 2 : ℕ) : ℝ) + 2 := by
      have : s = (s - 2) + 2 := by omega
      exact_mod_cast this
    have hmul := mul_le_mul_of_nonneg_left hsq (le_of_lt hs2_pos)
    rw [h2k_eq] at hmul
    linarith only [hmul, hs_eq]
  have hstep3 : C * (r : ℝ) * (k : ℝ) < (((s - 2) * m ^ 2 + s * m : ℕ) : ℝ) / 2 := by
    have hr_cast : (r : ℝ) = ((s - 1 : ℕ) : ℝ) * (m : ℝ) := by
      simp [r, Nat.cast_mul]
    rw [hr_cast]
    have hcomb : 2 * ((s - 1 : ℕ) : ℝ) * C * (k : ℝ) < ((s - 2 : ℕ) : ℝ) * (m : ℝ) + (s : ℝ) :=
      lt_trans hstep1 hstep2
    have hmul := mul_lt_mul_of_pos_right hcomb hm_pos
    push_cast
    linarith only [hmul]
  exact lt_of_lt_of_le hstep3 hlb

/-- Stronger universal disproof in the linear-`r` regime (`1 ≤ r ≤ α * m`):
For EVERY `s ≥ 3`, EVERY arbitrarily small positive slope `α > 0`, and EVERY real constant `C`,
there exist `m ≥ 1` and `r ≥ 1` with `r ≤ α * m` such that EVERY tuple of generating matrices `G`
violates `R_{m,r}(G) ≤ C * r * log₂(m + 1)`. -/
theorem disproof_linear_r_regime (s : ℕ) (hs : 3 ≤ s) (α : ℝ) (hα : 0 < α) (C : ℝ) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ α * (m : ℝ) ∧
      ∀ G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2),
        C * (r : ℝ) * log2 ((m : ℝ) + 1) < rankDeficiency G r := by
  have hs2_pos : (0 : ℝ) < ((s - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * C / ((s - 2 : ℕ) : ℝ))
  let N : ℕ := max 1 N₀
  have hN1 : 1 ≤ N := le_max_left 1 N₀
  have hNC : 2 * C < ((s - 2 : ℕ) : ℝ) * (N : ℝ) := by
    have h1 : 2 * C / ((s - 2 : ℕ) : ℝ) < (N : ℝ) :=
      lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_max_right 1 N₀))
    have h2 := (div_lt_iff₀ hs2_pos).mp h1
    linarith
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt (((N : ℝ) + α) / α)
  let k : ℕ := max 4 (max ((s - 1) * N + 1) k₁)
  have hk4 : 4 ≤ k := le_max_left _ _
  have hk_sr : (s - 1) * N + 1 ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
  have hk_alpha : (N : ℝ) + α ≤ α * (k : ℝ) := by
    have h1 : ((N : ℝ) + α) / α < (k : ℝ) :=
      lt_of_lt_of_le hk₁ (Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_max_right _ _)))
    rw [mul_comm]
    exact le_of_lt ((div_lt_iff₀ hα).mp h1)
  let m : ℕ := 2 ^ k - 1
  have h2k_ge : 16 ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hk4
    omega
  have hm1 : 1 ≤ m := by omega
  let r : ℕ := N * k
  have hr1 : 1 ≤ r := Nat.mul_pos hN1 (by omega)
  have hsq : k ^ 2 ≤ 2 ^ k := sq_le_two_pow k hk4
  have hmr : (s - 1) * r ≤ m := by
    have h1 : (s - 1) * r + 1 ≤ k ^ 2 := by
      have hmul : ((s - 1) * N + 1) * k ≤ k * k := Nat.mul_le_mul_right k hk_sr
      have heq : (s - 1) * (N * k) + k = ((s - 1) * N + 1) * k := by ring
      have hksq : k * k = k ^ 2 := by ring
      dsimp only [r]
      omega
    omega
  have hslope : (r : ℝ) ≤ α * (m : ℝ) := by
    have h2k_eq : (2 : ℝ) ^ k = (m : ℝ) + 1 := by
      have h1 : m + 1 = 2 ^ k := by omega
      exact_mod_cast h1.symm
    have hsq_real : (k : ℝ) ^ 2 ≤ (2 : ℝ) ^ k := by exact_mod_cast hsq
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : (N : ℝ) * (k : ℝ) + α * (k : ℝ) ≤ α * (k : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hk_alpha (le_of_lt hk_pos)
      have hl : ((N : ℝ) + α) * (k : ℝ) = (N : ℝ) * (k : ℝ) + α * (k : ℝ) := by ring
      have hr' : α * (k : ℝ) * (k : ℝ) = α * (k : ℝ) ^ 2 := by ring
      linarith only [hmul, hl, hr']
    have h2 : α ≤ α * (k : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have hmul := mul_le_mul_of_nonneg_left hk1 (le_of_lt hα)
      linarith only [hmul]
    have h3 : α * (k : ℝ) ^ 2 ≤ α * ((m : ℝ) + 1) := by
      rw [← h2k_eq]
      exact mul_le_mul_of_nonneg_left hsq_real (le_of_lt hα)
    have hr_cast : (r : ℝ) = (N : ℝ) * (k : ℝ) := by simp [r, Nat.cast_mul]
    rw [hr_cast]
    linarith only [h1, h2, h3]
  refine ⟨m, hm1, r, hr1, hslope, fun G => ?_⟩
  have hlog : log2 ((m : ℝ) + 1) = (k : ℝ) := by
    have hm_eq : (m : ℝ) + 1 = (2 : ℝ) ^ k := by
      have h1 : m + 1 = 2 ^ k := by omega
      exact_mod_cast h1
    rw [hm_eq, log2_two_pow]
  rw [hlog]
  have hlb := rankDeficiency_ge_quadratic (by omega) hr1 hmr G
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt : C * (r : ℝ) * (k : ℝ) < (((s - 2) * r ^ 2 + s * r : ℕ) : ℝ) / 2 := by
    have hr_cast : (r : ℝ) = (N : ℝ) * (k : ℝ) := by simp [r, Nat.cast_mul]
    have hsr_pos : (0 : ℝ) < (s : ℝ) * (r : ℝ) := mul_pos (Nat.cast_pos.mpr (by omega)) hr_pos
    have h1 : 2 * C * ((r : ℝ) * (k : ℝ)) < ((s - 2 : ℕ) : ℝ) * (N : ℝ) * ((r : ℝ) * (k : ℝ)) :=
      mul_lt_mul_of_pos_right hNC (mul_pos hr_pos hk_pos)
    have h2 : ((s - 2 : ℕ) : ℝ) * (N : ℝ) * ((r : ℝ) * (k : ℝ)) =
      ((s - 2 : ℕ) : ℝ) * (r : ℝ) ^ 2 := by
      rw [hr_cast]; ring
    push_cast
    linarith
  exact lt_of_lt_of_le hlt hlb

/-- Master Sharp Dichotomy (Pan's nonsingular generating-matrix convention `G j ∈ GL_m(𝔽₂)`):
Under exact `E = ∞` random linear scrambling, there exist a constant `C > 0` (depending only on
dimension `s`) and nonsingular generating matrices `G_1, ..., G_s ∈ GL_m(𝔽₂)` satisfying the
uniform bound `R_{m,r}(G) ≤ C * r * log₂(m + 1)` for all `m, r ≥ 1` IF AND ONLY IF `s ≤ 2`. -/
theorem sharp_dichotomy (s : ℕ) (hs : 1 ≤ s) :
    (∃ C > 0, ∀ m : ℕ, 1 ≤ m → ∃ G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2),
      (∀ j, IsUnit (G j).det) ∧
      ∀ r : ℕ, 1 ≤ r → rankDeficiency G r ≤ C * (r : ℝ) * log2 ((m : ℝ) + 1)) ↔ s ≤ 2 := by
  constructor
  · rintro ⟨C, _, hbound⟩
    by_contra hgt
    push Not at hgt
    obtain ⟨m, hm, r, hr, hviol⟩ := disproof_for_dim_ge_three s hgt C
    obtain ⟨G, _, hG⟩ := hbound m hm
    linarith [hG r hr, hviol G]
  · intro hs2
    interval_cases s
    · refine ⟨1, by norm_num, fun m hm => ⟨fun _ => 1, fun _ => by simp, fun r hr => ?_⟩⟩
      rw [exact_rankDeficiency_dim_one (fun _ => 1) (fun _ => by simp)]
      have hlog : 1 ≤ log2 ((m : ℝ) + 1) := by
        calc (1 : ℝ) = log2 2 := log2_two.symm
          _ ≤ log2 ((m : ℝ) + 1) := log2_mono (by norm_num) (by
              have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
              linarith)
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have hprod : 0 ≤ (r : ℝ) * log2 ((m : ℝ) + 1) := mul_nonneg hr0 (by linarith only [hlog])
      linarith only [hprod]
    · refine ⟨1, by norm_num, fun m hm => ⟨![1, antiDiag m], ?_, fun r hr => ?_⟩⟩
      · intro j
        fin_cases j
        · simp
        · exact isUnit_det_antiDiag m
      · rw [exact_rankDeficiency_dim_two_antidiag hm hr]
        have hmin : ((min r m : ℕ) : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (min_le_left r m)
        have hlog : 1 ≤ log2 ((m : ℝ) + 1) := by
          calc (1 : ℝ) = log2 2 := log2_two.symm
            _ ≤ log2 ((m : ℝ) + 1) := log2_mono (by norm_num) (by
                have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
                linarith)
        have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        have hmul : (r : ℝ) * 1 ≤ (r : ℝ) * log2 ((m : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hlog hr0
        linarith only [hmin, hmul]

/-- Master Sharp Dichotomy without invertibility restriction (SolveAll arbitrary-matrix convention):
Existence of `C > 0` and arbitrary generating matrices `G_1, ..., G_s ∈ 𝔽₂^{m × m}` satisfying
`R_{m,r}(G) ≤ C * r * log₂(m + 1)` for all `m, r ≥ 1` holds IF AND ONLY IF `s ≤ 2`. -/
theorem sharp_dichotomy_arbitrary (s : ℕ) (hs : 1 ≤ s) :
    (∃ C > 0, ∀ m : ℕ, 1 ≤ m → ∃ G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2),
      ∀ r : ℕ, 1 ≤ r → rankDeficiency G r ≤ C * (r : ℝ) * log2 ((m : ℝ) + 1)) ↔ s ≤ 2 := by
  constructor
  · rintro ⟨C, _, hbound⟩
    by_contra hgt
    push Not at hgt
    obtain ⟨m, hm, r, hr, hviol⟩ := disproof_for_dim_ge_three s hgt C
    obtain ⟨G, hG⟩ := hbound m hm
    linarith [hG r hr, hviol G]
  · intro hs2
    obtain ⟨C, hC, hbound⟩ := (sharp_dichotomy s hs).mpr hs2
    refine ⟨C, hC, fun m hm => ?_⟩
    obtain ⟨G, _, hG⟩ := hbound m hm
    exact ⟨G, hG⟩

/-- Direct refutation of the all-dimension uniform linear-in-`r` rank-deficiency conjecture. -/
theorem not_exists_uniform_linear_bound :
    ¬ (∀ s : ℕ, 1 ≤ s → ∃ C > 0, ∀ m : ℕ, 1 ≤ m → ∃ G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2),
      ∀ r : ℕ, 1 ≤ r → rankDeficiency G r ≤ C * (r : ℝ) * log2 ((m : ℝ) + 1)) := by
  intro hall
  have h3 := (sharp_dichotomy_arbitrary 3 (by omega)).mp (hall 3 (by omega))
  omega

end SolveAll.LinearScramblingRankDeficiency

end

end Papers.scrambling_rank
