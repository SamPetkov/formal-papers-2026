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

public import Papers.adaptive_minimax_testing.Part13

/-!
# Two-Sided Non-Asymptotic Kraft Duality and Adaptive Minimax Testing over Noncompact and
Anisotropic Sobolev Classes (Part 14)

Part 14 of 19 of the Lean 4 formalization of Hexagon `2612.01046v1`.
-/

namespace Papers.adaptive_minimax_testing

@[expose] public section

open scoped BigOperators ENNReal Topology
open Filter Set Finset
namespace SolveAll.AdaptiveMinimaxNonparametricTesting
section AnisotropicAndGrowingD

lemma card_dyadicC_le_four_mul (m : ℕ) : (dyadicC m).card ≤ 4 * (dyadicJ m).card := by
  rw [card_dyadicJ]
  by_cases hm : m = 0
  · subst hm; simp [dyadicC]
  · simp only [dyadicC, ite_eq_right hm, Int.card_Icc]
    have h2pos : (1 : ℤ) ≤ (2 : ℤ) ^ (m + 1) := by exact_mod_cast (Nat.one_le_two_pow (n := m + 1))
    have h2eq : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := by rw [pow_succ']
    zify
    omega

lemma dyadicB_zero : dyadicB 0 = 1 := by simp [dyadicB]

lemma dyadicB_one : dyadicB 1 = 2 := by simp [dyadicB]; norm_num

lemma dyadicB_ge_one (m : ℕ) : 1 ≤ dyadicB m := by
  unfold dyadicB; split_ifs
  · exact le_rfl
  · linarith only [sq_nonneg (((2 ^ m - 1 : ℕ) : ℝ))]

lemma dyadicB_pos (m : ℕ) : 0 < dyadicB m :=
  lt_of_lt_of_le zero_lt_one (dyadicB_ge_one m)

lemma dyadicB_ge_two {m : ℕ} (hm : 1 ≤ m) : 2 ≤ dyadicB m := by
  unfold dyadicB; rw [ite_eq_right (by omega)]
  have h1 : (1 : ℕ) ≤ 2 ^ m - 1 := by
    have : 2 ≤ 2 ^ m := by calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    omega
  have h1R : (1 : ℝ) ≤ ((2 ^ m - 1 : ℕ) : ℝ) := by exact_mod_cast h1
  nlinarith only [h1R]

lemma dyadicB_mono : Monotone dyadicB := by
  intro m₁ m₂ hle
  by_cases h1 : m₁ = 0
  · subst h1; rw [dyadicB_zero]; exact dyadicB_ge_one m₂
  · have h2 : m₂ ≠ 0 := by omega
    unfold dyadicB; rw [ite_eq_right h1, ite_eq_right h2]
    have hp : 2 ^ m₁ - 1 ≤ 2 ^ m₂ - 1 :=
      Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hle) 1
    have hpR : ((2 ^ m₁ - 1 : ℕ) : ℝ) ≤ ((2 ^ m₂ - 1 : ℕ) : ℝ) := by exact_mod_cast hp
    have hnn : (0 : ℝ) ≤ ((2 ^ m₁ - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith only [hpR, hnn]

lemma dyadicB_bounds {m : ℕ} (hm : 1 ≤ m) :
    (2 : ℝ) ^ (2 * (m - 1)) ≤ dyadicB m ∧ dyadicB m ≤ (2 : ℝ) ^ (2 * m) := by
  unfold dyadicB; rw [ite_eq_right (by omega)]
  have h2m1 : 2 ^ (m - 1) ≤ 2 ^ m - 1 := by
    have heq : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
      calc 2 ^ m = 2 ^ ((m - 1) + 1) := by congr 1; omega
        _ = 2 ^ (m - 1) * 2 := pow_succ 2 (m - 1)
        _ = 2 ^ (m - 1) + 2 ^ (m - 1) := by ring
    have hpos : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
    omega
  constructor
  · have hcast : ((2 ^ (m - 1) : ℕ) : ℝ) ≤ ((2 ^ m - 1 : ℕ) : ℝ) := by exact_mod_cast h2m1
    have hsq : ((2 ^ (m - 1) : ℕ) : ℝ) ^ 2 ≤ ((2 ^ m - 1 : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hcast 2
    have hrew : ((2 ^ (m - 1) : ℕ) : ℝ) ^ 2 = (2 : ℝ) ^ (2 * (m - 1)) := by
      push_cast; rw [← pow_mul, mul_comm]
    linarith only [hsq, hrew]
  · have hsub : ((2 ^ m - 1 : ℕ) : ℝ) = (2 : ℝ) ^ m - 1 := by
      rw [Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [hsub]
    have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
      have : 2 ≤ 2 ^ m := by calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
      exact_mod_cast this
    have hrew : (2 : ℝ) ^ (2 * m) = ((2 : ℝ) ^ m) ^ 2 := by rw [mul_comm, pow_mul]
    rw [hrew]; nlinarith only [h2m]

lemma dyadicB_rpow_bounds {m : ℕ} (hm : 1 ≤ m) :
    rpow 2 (2 * (m : ℝ) - 2) ≤ dyadicB m ∧ dyadicB m ≤ rpow 2 (2 * (m : ℝ)) := by
  have hb := dyadicB_bounds hm
  have h1 : rpow 2 (2 * (m : ℝ) - 2) = (2 : ℝ) ^ (2 * (m - 1)) := by
    rw [← rpow_natCast (by norm_num : (0 : ℝ) < 2)]
    congr 1
    rw [Nat.cast_mul, Nat.cast_sub hm, Nat.cast_ofNat, Nat.cast_one]; ring
  have h2 : rpow 2 (2 * (m : ℝ)) = (2 : ℝ) ^ (2 * m) := by
    rw [← rpow_natCast (by norm_num : (0 : ℝ) < 2)]
    congr 1; push_cast; ring
  rw [h1, h2]; exact hb

lemma dyadicB_tendsto : Tendsto dyadicB atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := exists_nat_gt b
  refine ⟨N + 1, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := by omega
  have h1 := (dyadicB_bounds hm1).1
  have h2 : (N : ℝ) ≤ (2 : ℝ) ^ (2 * (m - 1)) := by
    have hnat : N ≤ 2 ^ (2 * (m - 1)) := by
      calc N ≤ 2 * (m - 1) := by omega
        _ ≤ 2 ^ (2 * (m - 1)) := Nat.le_of_lt Nat.lt_two_pow_self
    exact_mod_cast hnat
  linarith only [hN, h1, h2]

lemma dyadicJ_weight_le_dyadicB (m : ℕ) {k : ℤ} (hk : k ∈ dyadicJ m) :
    1 + (k.natAbs : ℝ) ^ 2 ≤ dyadicB m := by
  by_cases hm : m = 0
  · subst hm
    have hk0 : k = 0 := (mem_dyadicJ_zero k).mp hk
    subst hk0; simp [dyadicB_zero]
  · have hm1 : 1 ≤ m := by omega
    have hk' := (mem_dyadicJ_pos hm1 k).mp hk
    have hle : k.natAbs ≤ 2 ^ m - 1 := by omega
    have hleR : (k.natAbs : ℝ) ≤ ((2 ^ m - 1 : ℕ) : ℝ) := by exact_mod_cast hle
    unfold dyadicB; rw [ite_eq_right hm]
    nlinarith only [hleR, Nat.cast_nonneg (α := ℝ) k.natAbs]

lemma dyadicB_succ_le_of_not_mem_dyadicC (m : ℕ) {k : ℤ} (hk : k ∉ dyadicC m) :
    dyadicB (m + 1) ≤ 1 + (k.natAbs : ℝ) ^ 2 := by
  by_cases hm : m = 0
  · subst hm
    have hkne : k ≠ 0 := fun h => hk ((mem_dyadicC_zero k).mpr h)
    have h1 : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hkne
    have h1R : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast h1
    rw [dyadicB_one]; nlinarith only [h1R]
  · have hm1 : 1 ≤ m := by omega
    have hge : 2 ^ (m + 1) ≤ k.natAbs := by
      have := (mem_dyadicC_pos hm1 k).not.mp hk; omega
    have hle : 2 ^ (m + 1) - 1 ≤ k.natAbs := by omega
    have hleR : ((2 ^ (m + 1) - 1 : ℕ) : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast hle
    unfold dyadicB; rw [ite_eq_right (Nat.succ_ne_zero m)]
    nlinarith only [hleR, Nat.cast_nonneg (α := ℝ) (2 ^ (m + 1) - 1)]

lemma exists_max_dyadicB_le {sr Λ : ℝ} (hsr : 0 < sr) (hΛ : 1 ≤ Λ) :
    ∃ m : ℕ, rpow (dyadicB m) sr ≤ Λ ∧ Λ < rpow (dyadicB (m + 1)) sr := by
  classical
  have hΛpos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ
  let thr : ℝ := rpow (Λ + 1) sr⁻¹
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (dyadicB_tendsto.eventually_ge_atTop thr)
  let P : ℕ → Prop := fun m => rpow (dyadicB m) sr ≤ Λ
  have hP0 : P 0 := by simp only [P, dyadicB_zero, one_rpow]; exact hΛ
  have hPN : ¬ P N := by
    intro hle
    have h1 : thr ≤ dyadicB N := hN N le_rfl
    have h2 : Λ + 1 ≤ rpow (dyadicB N) sr := by
      have hpos : 0 < Λ + 1 := by linarith only [hΛpos]
      have hpow := rpow_le_rpow (rpow_pos hpos sr⁻¹) h1 hsr.le
      rwa [rpow_mul hpos, inv_mul_cancel₀ hsr.ne', rpow_one hpos] at hpow
    linarith only [hle, h2]
  let mStar := Nat.findGreatest P N
  have hmStar_le : mStar ≤ N := Nat.findGreatest_le N
  have hmStar_P : P mStar := Nat.findGreatest_spec (Nat.zero_le N) hP0
  have hmStar_lt : mStar < N := lt_of_le_of_ne hmStar_le (fun h => hPN (h ▸ hmStar_P))
  have hnot_succ : ¬ P (mStar + 1) :=
    Nat.findGreatest_is_greatest (Nat.lt_succ_self mStar) (Nat.succ_le_of_lt hmStar_lt)
  exact ⟨mStar, hmStar_P, not_le.mp hnot_succ⟩

lemma two_pow_le_of_dyadicB_rpow_le {m : ℕ} {sr Λ : ℝ} (hsr : 0 < sr) (hΛ : 1 ≤ Λ)
    (hle : rpow (dyadicB m) sr ≤ Λ) :
    (2 : ℝ) ^ m ≤ 2 * rpow Λ (1 / (2 * sr)) := by
  have hΛpos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ
  by_cases hm : m = 0
  · subst hm
    have h1 : (1 : ℝ) ≤ rpow Λ (1 / (2 * sr)) := by
      conv_lhs => rw [← one_rpow (1 / (2 * sr))]
      exact rpow_le_rpow zero_lt_one hΛ (div_nonneg zero_le_one (by
        linarith only [hsr] : (0 : ℝ) ≤ 2 * sr))
    simp only [pow_zero]; linarith only [h1]
  · have hm1 : 1 ≤ m := by omega
    have hb := (dyadicB_rpow_bounds hm1).1
    have hpow : rpow 2 ((2 * (m : ℝ) - 2) * sr) ≤ Λ := by
      calc rpow 2 ((2 * (m : ℝ) - 2) * sr)
          = rpow (rpow 2 (2 * (m : ℝ) - 2)) sr := (rpow_mul (by norm_num) _ _).symm
        _ ≤ rpow (dyadicB m) sr := rpow_le_rpow (rpow_pos (by norm_num) _) hb hsr.le
        _ ≤ Λ := hle
    have h1 := rpow_le_rpow (rpow_pos (by norm_num : (0 : ℝ) < 2) _) hpow
      (div_nonneg zero_le_one (by linarith only [hsr] : (0 : ℝ) ≤ 2 * sr))
    rw [rpow_mul (by norm_num : (0 : ℝ) < 2),
      show (2 * (m : ℝ) - 2) * sr * (1 / (2 * sr)) = (m : ℝ) - 1 by field_simp [hsr.ne']] at h1
    have h2 : rpow 2 ((m : ℝ) - 1) = (2 : ℝ) ^ m / 2 := by
      rw [rpow_sub (by norm_num : (0 : ℝ) < 2), rpow_natCast (by norm_num : (0 : ℝ) < 2),
        rpow_one (by norm_num : (0 : ℝ) < 2)]
    rw [h2] at h1
    linarith only [h1]

/-- L1 shell index `S(m) = ∑ r, m r`. -/
def anisoS {d : ℕ} (m : Fin d → ℕ) : ℕ := ∑ r : Fin d, m r

/-- Disjoint anisotropic dyadic packing block `R_m = ∏_r J_{m_r}` (`|R_m| = 2^{S(m)}`). -/
def anisoR {d : ℕ} (m : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun r => dyadicJ (m r))

/-- Anisotropic dyadic testing block `Q_m = ∏_r C_{m_r}` (`|Q_m| ≤ 4^d |R_m|`). -/
def anisoQ {d : ℕ} (m : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun r => dyadicC (m r))

lemma card_anisoR {d : ℕ} (m : Fin d → ℕ) : (anisoR m).card = 2 ^ (anisoS m) := by
  unfold anisoR anisoS
  rw [Fintype.card_piFinset]
  simp_rw [card_dyadicJ]
  rw [Finset.prod_pow_eq_pow_sum]

lemma anisoR_nonempty {d : ℕ} (m : Fin d → ℕ) : (anisoR m).Nonempty :=
  Finset.card_pos.mp (by rw [card_anisoR]; exact Nat.pos_of_ne_zero (by positivity))

lemma anisoR_subset_anisoQ {d : ℕ} (m : Fin d → ℕ) : anisoR m ⊆ anisoQ m := by
  intro k hk
  rw [anisoQ, Fintype.mem_piFinset]
  intro r
  exact dyadicJ_subset_dyadicC (m r) (Fintype.mem_piFinset.mp hk r)

lemma anisoQ_nonempty {d : ℕ} (m : Fin d → ℕ) : (anisoQ m).Nonempty :=
  (anisoR_nonempty m).mono (anisoR_subset_anisoQ m)

lemma card_anisoR_le_card_anisoQ {d : ℕ} (m : Fin d → ℕ) : (anisoR m).card ≤ (anisoQ m).card :=
  Finset.card_le_card (anisoR_subset_anisoQ m)

lemma card_anisoQ_le {d : ℕ} (m : Fin d → ℕ) :
    ((anisoQ m).card : ℝ) ≤ (4 : ℝ) ^ d * ((anisoR m).card : ℝ) := by
  have hnat : (anisoQ m).card ≤ 4 ^ d * (anisoR m).card := by
    unfold anisoQ anisoR
    rw [Fintype.card_piFinset, Fintype.card_piFinset]
    calc ∏ r : Fin d, (dyadicC (m r)).card
        ≤ ∏ r : Fin d, (4 * (dyadicJ (m r)).card) :=
          Finset.prod_le_prod fun r _ => card_dyadicC_le_four_mul (m r)
      _ = (∏ _r : Fin d, 4) * ∏ r : Fin d, (dyadicJ (m r)).card := Finset.prod_mul_distrib
      _ = 4 ^ d * ∏ r : Fin d, (dyadicJ (m r)).card := by simp
  exact_mod_cast hnat

lemma anisoR_pairwise_disjoint {d : ℕ} : Pairwise (Function.onFun Disjoint (anisoR (d := d))) := by
  intro m₁ m₂ hne
  change Disjoint (anisoR m₁) (anisoR m₂)
  have hne_r : ∃ r : Fin d, m₁ r ≠ m₂ r := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  rcases hne_r with ⟨r, hr⟩
  rw [Finset.disjoint_left]
  intro k hk1 hk2
  have h1 : k r ∈ dyadicJ (m₁ r) := Fintype.mem_piFinset.mp hk1 r
  have h2 : k r ∈ dyadicJ (m₂ r) := Fintype.mem_piFinset.mp hk2 r
  exact Finset.disjoint_left.mp (dyadicJ_pairwise_disjoint hr) h1 h2

/-! ### Lemma L8.1: Exact Anisotropic Sublevel Product Sandwich & Uniform Non-Adaptive Rate -/

/-- Auxiliary definition `anisoBoxCoord`. -/
noncomputable def anisoBoxCoord (sr Λ : ℝ) : ℕ :=
  Nat.floor (Real.sqrt (rpow Λ sr⁻¹ - 1))

/-- Auxiliary definition `anisoSublevel`. -/
noncomputable def anisoSublevel {d : ℕ} (s : Fin d → ℝ) (Λ : ℝ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun r => Finset.Icc (-(anisoBoxCoord (s r) Λ : ℤ)) (anisoBoxCoord (s r) Λ : ℤ))

lemma mem_anisoSublevel_iff {d : ℕ} (hd : 0 < d) {s : Fin d → ℝ} (hs : ∀ r, 0 < s r)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (k : Fin d → ℤ) :
    k ∈ anisoSublevel s Λ ↔ anisoMaxWeight s k ≤ Λ := by
  have hΛpos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ
  rw [anisoSublevel, Fintype.mem_piFinset, anisoMaxWeight_le_iff hd]
  refine forall_congr' fun r => ?_
  have hsr : 0 < s r := hs r
  have hu1 : 1 ≤ rpow Λ (s r)⁻¹ := by
    rw [← one_rpow (s r)⁻¹]; exact rpow_le_rpow zero_lt_one hΛ (inv_nonneg.mpr hsr.le)
  have hsq_nn : 0 ≤ Real.sqrt (rpow Λ (s r)⁻¹ - 1) := Real.sqrt_nonneg _
  rw [Finset.mem_Icc]
  have hiff1 : -(anisoBoxCoord (s r) Λ : ℤ) ≤ k r ∧ k r ≤ (anisoBoxCoord (s r) Λ : ℤ) ↔
      (k r).natAbs ≤ anisoBoxCoord (s r) Λ := by omega
  rw [hiff1, anisoBoxCoord, Nat.le_floor_iff hsq_nn]
  constructor
  · intro hle
    have hsq : ((k r).natAbs : ℝ) ^ 2 ≤ rpow Λ (s r)⁻¹ - 1 := by
      calc ((k r).natAbs : ℝ) ^ 2
          ≤ (Real.sqrt (rpow Λ (s r)⁻¹ - 1)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
        _ = rpow Λ (s r)⁻¹ - 1 := Real.sq_sqrt (by linarith only [hu1])
    have hbase : 1 + ((k r).natAbs : ℝ) ^ 2 ≤ rpow Λ (s r)⁻¹ := by linarith only [hsq]
    have hpow := rpow_le_rpow (by
      linarith only [sq_nonneg ((k r).natAbs : ℝ)] : (0 : ℝ) < 1 + ((k r).natAbs : ℝ) ^ 2)
      hbase hsr.le
    rwa [rpow_mul hΛpos, inv_mul_cancel₀ hsr.ne', rpow_one hΛpos] at hpow
  · intro hle
    have hpow :=
      rpow_le_rpow (rpow_pos (by
      linarith only [sq_nonneg ((k r).natAbs : ℝ)] : (0 : ℝ) < 1 + ((k r).natAbs : ℝ) ^ 2) (s r))
      hle (inv_nonneg.mpr hsr.le)
    rw [rpow_mul (by linarith only [sq_nonneg ((k r).natAbs : ℝ)]), mul_inv_cancel₀ hsr.ne',
      rpow_one (by linarith only [sq_nonneg ((k r).natAbs : ℝ)])] at hpow
    have hsq : ((k r).natAbs : ℝ) ^ 2 ≤ rpow Λ (s r)⁻¹ - 1 := by linarith only [hpow]
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at hrt

lemma zero_mem_anisoSublevel {d : ℕ} (hd : 0 < d) {s : Fin d → ℝ} (hs : ∀ r, 0 < s r)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) : (0 : Fin d → ℤ) ∈ anisoSublevel s Λ := by
  rw [mem_anisoSublevel_iff hd hs hΛ, anisoMaxWeight_zero]; exact hΛ

lemma anisoSublevel_nonempty {d : ℕ} (hd : 0 < d) {s : Fin d → ℝ} (hs : ∀ r, 0 < s r)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) : (anisoSublevel s Λ).Nonempty :=
  ⟨0, zero_mem_anisoSublevel hd hs hΛ⟩

/-- **Lemma L8.1(1) (Zero-restriction anisotropic sublevel product sandwich):**
For ALL `d ≥ 1`, ALL `s ∈ (0, ∞)^d`, and ALL `Λ ≥ 1`,
`2^{-d/2} Λ^{d / (2 s̄)} ≤ |anisoSublevel s Λ| ≤ 3^d Λ^{d / (2 s̄)}`. -/
lemma aniso_sublevel_sandwich {d : ℕ} (hd : 1 ≤ d) {s : Fin d → ℝ} (hs : ∀ r, 0 < s r)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    rpow 2 (-(d : ℝ) / 2) * rpow Λ ((d : ℝ) / (2 * harmonicMean s)) ≤
      ((anisoSublevel s Λ).card : ℝ) ∧
    ((anisoSublevel s Λ).card : ℝ) ≤ (3 : ℝ) ^ d * rpow Λ ((d : ℝ) / (2 * harmonicMean s)) := by
  have hd0 : 0 < d := by omega
  have hΛpos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ
  have hcard : ((anisoSublevel s Λ).card : ℝ) =
      ∏ r : Fin d, (2 * (anisoBoxCoord (s r) Λ : ℝ) + 1) := by
    unfold anisoSublevel
    rw [Fintype.card_piFinset, Nat.cast_prod]
    refine Finset.prod_congr rfl fun r _ => ?_
    have hc : (Finset.Icc (-(anisoBoxCoord (s r) Λ : ℤ)) (anisoBoxCoord (s r) Λ : ℤ)).card =
        2 * anisoBoxCoord (s r) Λ + 1 := by rw [Int.card_Icc]; omega
    rw [hc]; push_cast; ring
  have hcoord : ∀ r : Fin d,
      rpow 2 (-(1 : ℝ) / 2) * rpow Λ (1 / (2 * s r)) ≤ 2 * (anisoBoxCoord (s r) Λ : ℝ) + 1 ∧
      2 * (anisoBoxCoord (s r) Λ : ℝ) + 1 ≤ 3 * rpow Λ (1 / (2 * s r)) := by
    intro r
    have hsr : 0 < s r := hs r
    let u : ℝ := rpow Λ (s r)⁻¹
    have hu1 : 1 ≤ u := by
      dsimp only [u]; rw [← one_rpow (s r)⁻¹];
        exact rpow_le_rpow zero_lt_one hΛ (inv_nonneg.mpr hsr.le)
    have hupos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
    have hsqrt_u : Real.sqrt u = rpow Λ (1 / (2 * s r)) := by
      rw [← rpow_half_eq_sqrt hupos]; dsimp only [u]
      rw [rpow_mul hΛpos]; congr 1; field_simp [hsr.ne']
    have hN_le : (anisoBoxCoord (s r) Λ : ℝ) ≤ Real.sqrt (u - 1) :=
      Nat.floor_le (Real.sqrt_nonneg _)
    have hN_gt : Real.sqrt (u - 1) - 1 < (anisoBoxCoord (s r) Λ : ℝ) := by
      dsimp only [anisoBoxCoord, u]
      linarith only [Nat.lt_floor_add_one (Real.sqrt (rpow Λ (s r)⁻¹ - 1))]
    have h2inv : rpow 2 (-(1 : ℝ) / 2) = (Real.sqrt 2)⁻¹ := by
      rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, rpow_neg (by norm_num : (0 : ℝ) < 2),
        rpow_half_eq_sqrt (by norm_num : (0 : ℝ) < 2)]
    constructor
    · rw [← hsqrt_u, h2inv]
      by_cases hu2 : u < 2
      · have hrt : Real.sqrt u < Real.sqrt 2 := Real.sqrt_lt_sqrt hupos.le hu2
        have h1 : (Real.sqrt 2)⁻¹ * Real.sqrt u < 1 := by
          rw [inv_mul_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)), mul_one]; exact hrt
        have hnn : (0 : ℝ) ≤ (anisoBoxCoord (s r) Λ : ℝ) := Nat.cast_nonneg _
        linarith only [h1, hnn]
      · push Not at hu2
        have hhalf : u / 2 ≤ u - 1 := by linarith only [hu2]
        have hrt : (Real.sqrt 2)⁻¹ * Real.sqrt u ≤ Real.sqrt (u - 1) := by
          have h1 := Real.sqrt_le_sqrt hhalf
          rw [Real.sqrt_div hupos.le, div_eq_inv_mul] at h1; exact h1
        have hnn : (0 : ℝ) ≤ (anisoBoxCoord (s r) Λ : ℝ) := Nat.cast_nonneg _
        have h2N : Real.sqrt (u - 1) ≤ 2 * (anisoBoxCoord (s r) Λ : ℝ) + 1 := by
          linarith only [hN_gt, hnn]
        exact hrt.trans h2N
    · rw [← hsqrt_u]
      have hrt_le : Real.sqrt (u - 1) ≤ Real.sqrt u := Real.sqrt_le_sqrt (by linarith only [hu1])
      have h1_le : 1 ≤ Real.sqrt u := by rw [Real.one_le_sqrt]; exact hu1
      linarith only [hN_le, hrt_le, h1_le]
  have hsum_exp : ∑ r : Fin d, (1 / (2 * s r)) = (d : ℝ) / (2 * harmonicMean s) := by
    have hrew : (∑ r : Fin d, (1 / (2 * s r))) = (1 / 2 : ℝ) * ∑ r : Fin d, (s r)⁻¹ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    rw [hrew, sum_inv_eq_div_harmonicMean hd0 hs]; ring
  rw [hcard]
  constructor
  · have hprod := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin d)))
      (fun r _ => mul_nonneg (rpow_nonneg (by norm_num : (0 : ℝ) < 2) _) (rpow_nonneg hΛpos _))
      (fun r _ => (hcoord r).1)
    rw [Finset.prod_mul_distrib, finset_prod_rpow _ (by norm_num : (0 : ℝ) < 2),
      finset_prod_rpow _ hΛpos, hsum_exp] at hprod
    have hsum2 : (∑ _r : Fin d, -(1 : ℝ) / 2) = -(d : ℝ) / 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rwa [hsum2] at hprod
  · have hprod := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin d)))
      (fun r _ => by linarith only [Nat.cast_nonneg (α := ℝ) (anisoBoxCoord (s r) Λ)])
      (fun r _ => (hcoord r).2)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      finset_prod_rpow _ hΛpos, hsum_exp] at hprod
    exact hprod

/-! #### Reusable `minimaxRadius` monotonicity, scaling, single-block upper & Rademacher lower
helpers -/

lemma minimaxRadius_mono_weight {ι : Type*} [Countable ι] {n L α β : ℝ}
    (hL : 0 < L) (hα : 0 ≤ α) {w₁ w₂ : ι → ℝ}
    (hw₁ : ∀ i, 1 ≤ w₁ i) (_hw₂ : ∀ i, 1 ≤ w₂ i) (hle : ∀ i, w₁ i ≤ w₂ i) :
    minimaxRadius n L α β w₂ ≤ minimaxRadius n L α β w₁ := by
  have hsub : {ρ : ℝ | 0 < ρ ∧ Achievable n L α β (fun _ : Unit => w₁) Set.univ (fun _ => ρ)} ⊆
      {ρ : ℝ | 0 < ρ ∧ Achievable n L α β (fun _ : Unit => w₂) Set.univ (fun _ => ρ)} := by
    rintro ρ ⟨hρ, ψ, hψ, hI, hII⟩
    refine ⟨hρ, ψ, hψ, hI, fun _ _ θ hθ => hII () trivial θ ⟨?_, hθ.2⟩⟩
    exact (tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hle i) (sq_nonneg (θ i)))).trans hθ.1
  have hne :
    {ρ : ℝ | 0 < ρ ∧ Achievable n L α β (fun _ : Unit => w₁) Set.univ (fun _ => ρ)}.Nonempty := by
    refine ⟨L + 1, by linarith only [hL], fun _ =>
      0, ⟨measurable_const, fun _ => le_rfl, fun _ => zero_le_one⟩, ?_, ?_⟩
    · rw [expectTest_const _ le_rfl]; exact hα
    · intro _ _ θ hθ
      have h1 : l2Sq θ ≤ ENNReal.ofReal (L ^ 2) :=
        (tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal
          (by nlinarith only [hw₁ i, sq_nonneg (θ i)])).trans hθ.1
      have h2 := hθ.2.trans h1
      have h3 := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg L)).mp h2
      nlinarith only [hL, h3]
  exact csInf_le_csInf ⟨0, fun r hr => hr.1.le⟩ hne hsub

lemma minimaxRadius_scale_weight {ι : Type*} [Countable ι] {n L α β c : ℝ} (hc : 0 < c)
    (w : ι → ℝ) :
    minimaxRadius n L α β (fun i => c * w i) = minimaxRadius n (L / Real.sqrt c) α β w := by
  have hEq : Ellipsoid (fun i => c * w i) L = Ellipsoid w (L / Real.sqrt c) := by
    ext θ
    change (∑' i : ι, ENNReal.ofReal (c * w i * (θ i) ^ 2)) ≤ ENNReal.ofReal (L ^ 2) ↔
      (∑' i : ι, ENNReal.ofReal (w i * (θ i) ^ 2)) ≤ ENNReal.ofReal ((L / Real.sqrt c) ^ 2)
    have hmul : (∑' i : ι, ENNReal.ofReal (c * w i * (θ i) ^ 2)) =
        ENNReal.ofReal c * ∑' i : ι, ENNReal.ofReal (w i * (θ i) ^ 2) := by
      rw [← ENNReal.tsum_mul_left]
      congr 1; ext i; rw [← ENNReal.ofReal_mul hc.le, mul_assoc]
    have hLsq : ENNReal.ofReal (L ^ 2) =
      ENNReal.ofReal c * ENNReal.ofReal ((L / Real.sqrt c) ^ 2) := by
      rw [← ENNReal.ofReal_mul hc.le, div_pow, Real.sq_sqrt hc.le, mul_div_cancel₀ _ hc.ne']
    rw [hmul, hLsq]
    have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
    have hctop : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
    constructor
    · intro h
      have := mul_le_mul_of_nonneg_left h (zero_le (a := (ENNReal.ofReal c)⁻¹))
      rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul, one_mul] at this
    · intro h; exact mul_le_mul_of_nonneg_left h (zero_le)
  unfold minimaxRadius
  congr 1; ext ρ
  simp only [Set.mem_ofPred_eq, Achievable, H1Centered, hEq]

lemma minimaxRadius_ge_of_block_le_cam {ι : Type*} [Countable ι]
    {n L α β : ℝ} (hn : 0 < n) (hL : 0 < L) (hα : 0 < α) (_hβ : 0 < β) (hαβ : α + β < 1)
    {w : ι → ℝ} (hw1 : ∀ i, 1 ≤ w i) {B : Finset ι} (hB : B.Nonempty)
    {ρ0 : ℝ} (_hρ0_pos : 0 < ρ0) (_hρ0_L : ρ0 ≤ L)
    (hwt : ∀ i ∈ B, w i * ρ0 ^ 2 ≤ L ^ 2)
    (hexp : min (n ^ 2 * ρ0 ^ 4 / (2 * (B.card : ℝ))) (n * ρ0 ^ 2) ≤ leCamDelta α β) :
    ρ0 ≤ minimaxRadius n L α β w := by
  classical
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB.card_pos
  refine le_minimaxRadius_of_not_achievable hL hα.le hw1 fun ρ hρ hρlt ⟨ψ, ⟨hψm, hψ0, hψ1⟩, hI,
    hII⟩ => ?_
  have hmem : ∀ σ : B → Bool, radVec B ρ σ ∈ H1Centered w L ρ := fun σ =>
    radVec_mem_H1Centered (fun i => zero_le_one.trans (hw1 i)) hB (fun i hi => by
      have hsq : ρ ^ 2 ≤ ρ0 ^ 2 := by nlinarith only [hρ, hρlt]
      have hw_nn : 0 ≤ w i := zero_le_one.trans (hw1 i)
      exact (mul_le_mul_of_nonneg_left hsq hw_nn).trans (hwt i hi)) σ
  have hlc :=
    disjoint_block_rademacher_le_cam (μ := Unit) hn hαβ (M := {()}) (Finset.singleton_nonempty ())
    (fun _ => B) (fun _ _ => hB) (fun _ _ _ _ h => absurd rfl h) (fun _ => ρ) (fun _ _ => hρ)
    hψm hψ0 hψ1 hI (fun _ _ σ => hII () trivial _ (hmem σ))
  simp only [Finset.sum_singleton] at hlc
  have hpos_e : 0 < min (n ^ 2 * ρ ^ 4 / (2 * (B.card : ℝ))) (n * ρ ^ 2) :=
    lt_min (div_pos (mul_pos (sq_pos_of_pos hn) (pow_pos hρ 4)) (mul_pos (by norm_num) hBpos))
      (mul_pos hn (sq_pos_of_pos hρ))
  have hge_δ := (inv_rexp_sub_one_le_leCamC0_iff hαβ hpos_e).mp hlc
  have hlt1 : n ^ 2 * ρ ^ 4 / (2 * (B.card : ℝ)) < n ^ 2 * ρ0 ^ 4 / (2 * (B.card : ℝ)) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hρlt hρ.le (by
      norm_num)) (sq_pos_of_pos hn))
      (mul_pos (by norm_num) hBpos)
  have hlt2 : n * ρ ^ 2 < n * ρ0 ^ 2 :=
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hρlt hρ.le (by norm_num)) hn
  have hlt_min : min (n ^ 2 * ρ ^ 4 / (2 * (B.card : ℝ))) (n * ρ ^ 2) <
      min (n ^ 2 * ρ0 ^ 4 / (2 * (B.card : ℝ))) (n * ρ0 ^ 2) :=
    lt_min (lt_of_le_of_lt (min_le_left _ _) hlt1) (lt_of_le_of_lt (min_le_right _ _) hlt2)
  linarith only [hge_δ, hlt_min, hexp]

lemma minimaxRadius_sq_le_single_block {ι : Type*} [Countable ι]
    {n L α β : ℝ} (hn : 0 < n) (_hL : 0 < L)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    {w : ι → ℝ} (hw1 : ∀ i, 1 ≤ w i) {B : Finset ι} (hB : B.Nonempty)
    {Λ : ℝ} (hΛ : 0 < Λ) (htail : ∀ i ∉ B, Λ ≤ w i) :
    (minimaxRadius n L α β w) ^ 2 ≤ cUp α β * (L ^ 2 / Λ + Real.sqrt (B.card : ℝ) / n) := by
  classical
  have hlα : 0 < rlog (1 / α) := rlog_pos (by rw [one_lt_div hα0]; exact hα1)
  have hcUp1 : 1 < cUp α β := one_lt_cUp hα0 hα1 hβ0 hβ1
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB.card_pos
  have hB1 : (1 : ℝ) ≤ Real.sqrt (B.card : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast hB.card_pos
  let τ : ℝ := (2 / n) * (Real.sqrt ((B.card : ℝ) * rlog (1 / α)) + rlog (1 / α))
  let ρsq : ℝ := L ^ 2 / Λ + cUp α β * (Real.sqrt (B.card : ℝ) / n)
  have hρsq_pos : 0 < ρsq := add_pos_of_nonneg_of_pos
    (div_nonneg (sq_nonneg L) hΛ.le)
    (mul_pos (by linarith only [hcUp1]) (div_pos (Real.sqrt_pos.mpr hBpos) hn))
  let ρ : ℝ := Real.sqrt ρsq
  have hach : AchievableDet n L α β (fun _ : Unit => w) Set.univ (fun _ => ρ) := by
    let A : Set (ι → ℝ) := {y | τ < quadStat n B y}
    have hA : MeasurableSet A := (measurable_quadStat n B) (measurableSet_Ioi_real τ)
    refine ⟨A, hA, ?_, ?_⟩
    · have ht := laurent_massart_block_tail hn hB hlα.le
      have hsub :
        A ⊆ {y | (2 / n) * (Real.sqrt ((B.card : ℝ) * rlog (1 / α)) + rlog (1 / α)) ≤
        quadStat n B y} :=
        fun y hy => by
          dsimp only [A, Set.mem_ofPred_eq] at hy
          change (2 / n) * (Real.sqrt ((B.card : ℝ) * rlog (1 / α)) + rlog (1 / α)) ≤ quadStat n B y
          exact le_of_lt hy
      have hval : rexp (-rlog (1 / α)) = α := by rw [one_div, rlog_inv hα0, neg_neg, rexp_rlog hα0]
      rw [hval] at ht
      exact ((seqMeasure n 0).mono hsub).trans ht
    · intro _ _ θ hθ
      have hμ := sum_sq_block_ge_of_mem_H1 (fun i => zero_le_one.trans (hw1 i)) hΛ htail hθ
      rw [Real.sq_sqrt hρsq_pos.le] at hμ
      have hμ_ge : cUp α β * (Real.sqrt (B.card : ℝ) / n) ≤ ∑ i ∈ B, (θ i) ^ 2 := by
        dsimp only [ρsq] at hμ; linarith only [hμ]
      have h1 : 2 * τ ≤
        (4 * Real.sqrt (rlog (1 / α)) + 4 * rlog (1 / α)) * (Real.sqrt (B.card : ℝ) / n) := by
        dsimp only [τ]
        rw [Real.sqrt_mul hBpos.le]
        have hle_l : rlog (1 / α) ≤ rlog (1 / α) * Real.sqrt (B.card : ℝ) :=
          le_mul_of_one_le_right hlα.le hB1
        have hstep := mul_le_mul_of_nonneg_left
          (by linarith only [hle_l] : Real.sqrt (B.card : ℝ) * Real.sqrt (rlog (1 / α)) +
                rlog (1 / α) ≤
            Real.sqrt (B.card : ℝ) * Real.sqrt (rlog (1 / α)) +
              rlog (1 / α) * Real.sqrt (B.card : ℝ))
          (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hn.le)
        have hrew1 : 2 *
          ((2 / n) * (Real.sqrt (B.card : ℝ) * Real.sqrt (rlog (1 / α)) + rlog (1 / α))) =
            (4 / n) * (Real.sqrt (B.card : ℝ) * Real.sqrt (rlog (1 / α)) + rlog (1 / α)) := by ring
        have hrew2 : (4 / n) *
          (Real.sqrt (B.card : ℝ) * Real.sqrt (rlog (1 / α)) +
          rlog (1 / α) * Real.sqrt (B.card : ℝ)) =
            (4 * Real.sqrt (rlog (1 / α)) + 4 * rlog (1 / α)) * (Real.sqrt (B.card : ℝ) / n) := by
              ring
        linarith only [hstep, hrew1, hrew2]
      have h2 : 32 / (β * n) ≤ (32 / β) * (Real.sqrt (B.card : ℝ) / n) := by
        have hrew : 32 / (β * n) = (32 / β) * (1 / n) := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hB1 hn.le) (div_nonneg (by
          norm_num) hβ0.le)
      have h3 : 4 * Real.sqrt (B.card : ℝ) / (Real.sqrt β * n) =
        (4 / Real.sqrt β) * (Real.sqrt (B.card : ℝ) / n) := by
        ring
      have hsum_eq : cUp α β * (Real.sqrt (B.card : ℝ) / n) =
          (4 * Real.sqrt (rlog (1 / α)) + 4 * rlog (1 / α)) * (Real.sqrt (B.card : ℝ) / n) +
          (4 / Real.sqrt β) * (Real.sqrt (B.card : ℝ) / n) +
          (32 / β) * (Real.sqrt (B.card : ℝ) / n) := by unfold cUp; ring
      have hτ_nn : 0 ≤ τ := mul_nonneg (div_nonneg (by norm_num) hn.le)
        (add_nonneg (Real.sqrt_nonneg _) hlα.le)
      have h2_nn : 0 ≤ 32 / (β * n) := div_nonneg (by norm_num) (mul_pos hβ0 hn).le
      have h3_nn : 0 ≤ 4 * Real.sqrt (B.card : ℝ) / (Real.sqrt β * n) :=
        div_nonneg (mul_nonneg (by
          norm_num) (Real.sqrt_nonneg _)) (mul_pos (Real.sqrt_pos.mpr hβ0) hn).le
      have hA_compl : Aᶜ = {y | quadStat n B y ≤ τ} := by
        ext y; simp [A, Set.mem_compl_iff, not_lt]
      rw [hA_compl]
      exact noncentral_chi2_typeII hn θ hB hβ0 hτ_nn
        (by linarith only [h1, h2, h3, hsum_eq, hμ_ge, h2_nn, h3_nn])
        (by linarith only [h1, h2, h3, hsum_eq, hμ_ge, hτ_nn, h3_nn])
        (by linarith only [h1, h2, h3, hsum_eq, hμ_ge, hτ_nn, h2_nn])
  have hle_ρ : minimaxRadius n L α β w ≤ ρ :=
    minimaxRadius_le_of_achievable (Real.sqrt_pos.mpr hρsq_pos) (hach.toAchievable hα0.le hβ0.le)
  have hsq : (minimaxRadius n L α β w) ^ 2 ≤ ρsq := by
    calc (minimaxRadius n L α β w) ^ 2
        ≤ ρ ^ 2 := pow_le_pow_left₀ (minimaxRadius_nonneg _ _ _ _ _) hle_ρ 2
      _ = ρsq := Real.sq_sqrt hρsq_pos.le
  have hρsq_le : ρsq ≤ cUp α β * (L ^ 2 / Λ + Real.sqrt (B.card : ℝ) / n) := by
    have hL_term : L ^ 2 / Λ ≤ cUp α β * (L ^ 2 / Λ) :=
      le_mul_of_one_le_left (div_nonneg (sq_nonneg L) hΛ.le) hcUp1.le
    dsimp only [ρsq]; linarith only [hL_term]
  exact hsq.trans hρsq_le

/-- **Lemma L8.1(2a) (Uniform non-adaptive anisotropic minimax rate for Def (Max), zero
sorting):** -/
theorem aniso_nonAdaptive_rate_max {d : ℕ} (hd : 1 ≤ d) {n L α β : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β <
      1) (hαβ : α + β < 1)
    (s : Fin d → ℝ) (hs : ∀ r, 0 < s r) :
    let sbar := harmonicMean s
    let rate :=
      rpow L (2 * (d : ℝ) / (4 * sbar + (d : ℝ))) * rpow n (-(4 * sbar / (4 * sbar + (d : ℝ))))
    (1 ≤ n * L ^ 2 →
      cLow α β * rpow 2 (-(d : ℝ) / 4) * rate ≤ (minimaxRadius n L α β (anisoMaxWeight s)) ^ 2 ∧
      (minimaxRadius n L α β (anisoMaxWeight s)) ^ 2 ≤
        cUp α β * (1 + rpow 3 ((d : ℝ) / 2)) * rate) ∧
    (n * L ^ 2 < 1 →
      cLow α β * L ^ 2 ≤ (minimaxRadius n L α β (anisoMaxWeight s)) ^ 2 ∧
      (minimaxRadius n L α β (anisoMaxWeight s)) ^ 2 ≤ L ^ 2) := by
  intro sbar rate
  have hd0 : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
  have hsbar_pos : 0 < sbar := harmonicMean_pos hd0 hs
  have hden_pos : 0 < 4 * sbar + (d : ℝ) := by linarith only [hsbar_pos, hd_pos]
  have hw1 : ∀ k, 1 ≤ anisoMaxWeight s k := one_le_anisoMaxWeight hd0 (fun r => (hs r).le)
  have hδ : 0 < leCamDelta α β := leCamDelta_pos hαβ
  have hcLow_pos : 0 < cLow α β := cLow_pos hαβ
  have hcLow_lt1 : cLow α β < 1 := cLow_lt_one hαβ
  have hcLow_le_sq : cLow α β ≤ Real.sqrt (2 * leCamDelta α β) := by
    unfold cLow
    exact div_le_self (Real.sqrt_nonneg _) (by linarith only [Real.sqrt_nonneg (leCamDelta α β)])
  have hrate_eq : rate = L ^ 2 * rpow (n * L ^ 2) (-(4 * sbar / (4 * sbar + (d : ℝ)))) := by
    dsimp only [rate]
    rw [mul_rpow hn (sq_pos_of_pos hL), ← rpow_two hL, rpow_mul hL, mul_left_comm, ← rpow_add hL,
      mul_comm]
    congr 2; field_simp [hden_pos.ne']; ring
  constructor
  · intro hnL1
    have hnL_pos : 0 < n * L ^ 2 := lt_of_lt_of_le zero_lt_one hnL1
    constructor
    · -- Lower bound for `1 ≤ n * L ^ 2`
      by_cases hsmall : n * L ^ 2 < Real.sqrt (2 * leCamDelta α β)
      · have hge_L : L ≤ minimaxRadius n L α β (anisoMaxWeight s) := by
          refine minimaxRadius_ge_of_block_le_cam hn hL hα0 hβ0 hαβ hw1
            (Finset.singleton_nonempty (0 : Fin d → ℤ))
            hL le_rfl (fun k hk =>
              by rw [Finset.mem_singleton.mp hk, anisoMaxWeight_zero, one_mul]) ?_
          simp only [Finset.card_singleton, Nat.cast_one, mul_one]
          refine (min_le_left _ _).trans ?_
          have hsq : (n * L ^ 2) ^ 2 ≤ 2 * leCamDelta α β := by
            calc (n * L ^ 2) ^ 2 ≤ (Real.sqrt (2 * leCamDelta α β)) ^ 2 :=
                  pow_le_pow_left₀ hnL_pos.le hsmall.le 2
              _ = 2 * leCamDelta α β := Real.sq_sqrt (by linarith only [hδ])
          have hrew : n ^ 2 * L ^ 4 / 2 = (n * L ^ 2) ^ 2 / 2 := by ring
          linarith only [hsq, hrew]
        have hrate_le_L2 : rate ≤ L ^ 2 := by
          rw [hrate_eq]
          have h1 : rpow (n * L ^ 2) (-(4 * sbar / (4 * sbar + (d : ℝ)))) ≤ 1 := by
            rw [← rpow_zero hnL_pos]
            exact rpow_le_rpow_of_exponent_le hnL1 (neg_nonpos.mpr (div_nonneg (by
              linarith only [hsbar_pos]) hden_pos.le))
          nlinarith only [h1, sq_nonneg L]
        have h2le1 : rpow 2 (-(d : ℝ) / 4) ≤ 1 := by
          rw [← rpow_zero (by norm_num : (0 : ℝ) < 2)]
          exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hd_pos])
        have hfac_le1 : cLow α β * rpow 2 (-(d : ℝ) / 4) ≤ 1 := by
          calc cLow α β * rpow 2 (-(d : ℝ) / 4) ≤ 1 * 1 :=
            mul_le_mul hcLow_lt1.le h2le1 (rpow_nonneg (by norm_num) _) zero_le_one
            _ = 1 := one_mul 1
        have hrate_nn : 0 ≤ rate := mul_nonneg (rpow_nonneg hL _) (rpow_nonneg hn _)
        calc cLow α β * rpow 2 (-(d : ℝ) / 4) * rate
            ≤ 1 * rate := mul_le_mul_of_nonneg_right hfac_le1 hrate_nn
          _ = rate := one_mul rate
          _ ≤ L ^ 2 := hrate_le_L2
          _ ≤ (minimaxRadius n L α β (anisoMaxWeight s)) ^ 2 := pow_le_pow_left₀ hL.le hge_L 2
      · push Not at hsmall
        let fac : ℝ := Real.sqrt (2 * leCamDelta α β) * rpow 2 (-(d : ℝ) / 4)
        have hfac_pos : 0 < fac :=
          mul_pos (Real.sqrt_pos.mpr (by linarith only [hδ])) (rpow_pos (by norm_num) _)
        have h2le1 : rpow 2 (-(d : ℝ) / 4) ≤ 1 := by
          rw [← rpow_zero (by norm_num : (0 : ℝ) < 2)]
          exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hd_pos])
        have hfac_le : fac ≤ n * L ^ 2 := by
          calc fac ≤ Real.sqrt (2 * leCamDelta α β) * 1 :=
                mul_le_mul_of_nonneg_left h2le1 (Real.sqrt_nonneg _)
            _ = Real.sqrt (2 * leCamDelta α β) := mul_one _
            _ ≤ n * L ^ 2 := hsmall
        let exp0 : ℝ := 4 * sbar / (4 * sbar + (d : ℝ))
        have hexp0_pos : 0 < exp0 := div_pos (by linarith only [hsbar_pos]) hden_pos
        have hexp0_le1 : exp0 ≤ 1 := (div_le_one hden_pos).mpr (by linarith only [hd_pos])
        let Λ0 : ℝ := rpow (n * L ^ 2 / fac) exp0
        have hratio_ge1 : 1 ≤ n * L ^ 2 / fac := (one_le_div hfac_pos).mpr hfac_le
        have hΛ0_ge1 : 1 ≤ Λ0 := by
          dsimp only [Λ0]; rw [← one_rpow exp0];
            exact rpow_le_rpow zero_lt_one hratio_ge1 hexp0_pos.le
        have hΛ0_pos : 0 < Λ0 := lt_of_lt_of_le zero_lt_one hΛ0_ge1
        let ρ0 : ℝ := Real.sqrt (L ^ 2 / Λ0)
        have hρ0_pos : 0 < ρ0 := Real.sqrt_pos.mpr (div_pos (sq_pos_of_pos hL) hΛ0_pos)
        have hρ0_sq : ρ0 ^ 2 = L ^ 2 / Λ0 := Real.sq_sqrt (div_nonneg (sq_nonneg L) hΛ0_pos.le)
        have hρ0_L : ρ0 ≤ L := by
          have h1 : L ^ 2 / Λ0 ≤ L ^ 2 := div_le_self (sq_nonneg L) hΛ0_ge1
          calc ρ0 = Real.sqrt (L ^ 2 / Λ0) := rfl
            _ ≤ Real.sqrt (L ^ 2) := Real.sqrt_le_sqrt h1
            _ = L := Real.sqrt_sq hL.le
        let B := anisoSublevel s Λ0
        have hB_ne : B.Nonempty := anisoSublevel_nonempty hd0 hs hΛ0_ge1
        have hB_lb := (aniso_sublevel_sandwich hd hs hΛ0_ge1).1
        have hwt : ∀ k ∈ B, anisoMaxWeight s k * ρ0 ^ 2 ≤ L ^ 2 := fun k hk => by
          rw [hρ0_sq]
          have hleΛ := (mem_anisoSublevel_iff hd0 hs hΛ0_ge1 k).mp hk
          calc anisoMaxWeight s k * (L ^ 2 / Λ0) ≤ Λ0 * (L ^ 2 / Λ0) :=
                mul_le_mul_of_nonneg_right hleΛ (div_nonneg (sq_nonneg L) hΛ0_pos.le)
            _ = L ^ 2 := mul_div_cancel₀ _ hΛ0_pos.ne'
        have hexp_le : min (n ^ 2 * ρ0 ^ 4 / (2 * (B.card : ℝ))) (n * ρ0 ^ 2) ≤ leCamDelta α β := by
          refine (min_le_left _ _).trans ?_
          have hpow_tot : Λ0 ^ 2 * rpow Λ0 ((d : ℝ) / (2 * sbar)) = (n * L ^ 2 / fac) ^ 2 := by
            rw [← rpow_two hΛ0_pos, ← rpow_add hΛ0_pos]
            dsimp only [Λ0, exp0]
            rw [rpow_mul (div_pos hnL_pos hfac_pos), ← rpow_two (div_pos hnL_pos hfac_pos)]
            congr 1; field_simp [hsbar_pos.ne', hden_pos.ne']; ring
          have hfac_sq : fac ^ 2 = 2 * leCamDelta α β * rpow 2 (-(d : ℝ) / 2) := by
            dsimp only [fac]
            rw [mul_pow, Real.sq_sqrt (by
              linarith only [hδ]), ← rpow_two (rpow_pos (by norm_num : (0 : ℝ) < 2) _),
              rpow_mul (by norm_num : (0 : ℝ) < 2)]
            congr 2; ring
          have hden_lb : 0 < 2 * (rpow 2 (-(d : ℝ) / 2) * rpow Λ0 ((d : ℝ) / (2 * sbar))) :=
            mul_pos (by norm_num) (mul_pos (rpow_pos (by norm_num) _) (rpow_pos hΛ0_pos _))
          have h1 : n ^ 2 * ρ0 ^ 4 / (2 * (B.card : ℝ)) ≤
              n ^ 2 * (L ^ 2 / Λ0) ^ 2 /
                (2 * (rpow 2 (-(d : ℝ) / 2) * rpow Λ0 ((d : ℝ) / (2 * sbar)))) := by
            rw [show ρ0 ^ 4 = (ρ0 ^ 2) ^ 2 by ring, hρ0_sq]
            exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg n) (sq_nonneg _)) hden_lb
              (mul_le_mul_of_nonneg_left hB_lb (by norm_num))
          have h2 : n ^ 2 *
            (L ^ 2 / Λ0) ^ 2 / (2 * (rpow 2 (-(d : ℝ) / 2) * rpow Λ0 ((d : ℝ) / (2 * sbar)))) =
              leCamDelta α β := by
            have hnum : n ^ 2 * (L ^ 2 / Λ0) ^ 2 = (n * L ^ 2) ^ 2 / Λ0 ^ 2 := by ring
            rw [hnum, div_div,
              show Λ0 ^ 2 * (2 * (rpow 2 (-(d : ℝ) / 2) * rpow Λ0 ((d : ℝ) / (2 * sbar)))) =
              2 * rpow 2 (-(d : ℝ) / 2) * (Λ0 ^ 2 * rpow Λ0 ((d : ℝ) / (2 * sbar))) by ring,
              hpow_tot, div_pow]
            have h2p_ne : rpow 2 (-(d : ℝ) / 2) ≠ 0 := (rpow_pos (by norm_num : (0 : ℝ) < 2) _).ne'
            have hstep : (n * L ^ 2) ^ 2 /
              (2 * rpow 2 (-(d : ℝ) / 2) * ((n * L ^ 2) ^ 2 / fac ^ 2)) =
                fac ^ 2 / (2 * rpow 2 (-(d : ℝ) / 2)) := by
              field_simp [hnL_pos.ne', hfac_pos.ne', h2p_ne]
            rw [hstep, hfac_sq,
              show 2 * leCamDelta α β * rpow 2 (-(d : ℝ) / 2) =
                leCamDelta α β * (2 * rpow 2 (-(d : ℝ) / 2)) by ring,
              mul_div_cancel_right₀ _ (mul_ne_zero (by norm_num) h2p_ne)]
          linarith only [h1, h2]
        have hge_ρ0 :=
          minimaxRadius_ge_of_block_le_cam hn hL hα0 hβ0 hαβ hw1 hB_ne hρ0_pos hρ0_L hwt hexp_le
        have hρ0_rate : ρ0 ^ 2 = rpow fac exp0 * rate := by
          rw [hρ0_sq, hrate_eq]; dsimp only [Λ0]
          rw [div_rpow hnL_pos hfac_pos, rpow_neg hnL_pos]
          field_simp [(rpow_pos hfac_pos exp0).ne', (rpow_pos hnL_pos exp0).ne']; ring
        have hfac_lb : cLow α β * rpow 2 (-(d : ℝ) / 4) ≤ rpow fac exp0 := by
          by_cases hf1 : 1 ≤ fac
          · have h1 : 1 ≤ rpow fac exp0 := by
              rw [← one_rpow exp0]; exact rpow_le_rpow zero_lt_one hf1 hexp0_pos.le
            have h2 : cLow α β * rpow 2 (-(d : ℝ) / 4) ≤ 1 := by
              calc cLow α β * rpow 2 (-(d : ℝ) / 4) ≤ 1 * 1 :=
                    mul_le_mul hcLow_lt1.le h2le1 (rpow_nonneg (by norm_num) _) zero_le_one
                _ = 1 := one_mul 1
            exact h2.trans h1
          · push Not at hf1
            have h1 : fac ≤ rpow fac exp0 := by
              conv_lhs => rw [← rpow_one hfac_pos]
              exact rpow_le_rpow_of_exponent_ge hfac_pos hf1.le hexp0_le1
            have h2 : cLow α β * rpow 2 (-(d : ℝ) / 4) ≤ fac :=
              mul_le_mul_of_nonneg_right hcLow_le_sq (rpow_nonneg (by norm_num) _)
            exact h2.trans h1
        have hrate_nn : 0 ≤ rate := mul_nonneg (rpow_nonneg hL _) (rpow_nonneg hn _)
        calc cLow α β * rpow 2 (-(d : ℝ) / 4) * rate
            ≤ rpow fac exp0 * rate := mul_le_mul_of_nonneg_right hfac_lb hrate_nn
          _ = ρ0 ^ 2 := hρ0_rate.symm
          _ ≤ (minimaxRadius n L α β (anisoMaxWeight s)) ^ 2 := pow_le_pow_left₀ hρ0_pos.le hge_ρ0 2
    · -- Upper bound for `1 ≤ n * L ^ 2`
      let exp0 : ℝ := 4 * sbar / (4 * sbar + (d : ℝ))
      have hexp0_pos : 0 < exp0 := div_pos (by linarith only [hsbar_pos]) hden_pos
      let Λstar : ℝ := rpow (n * L ^ 2) exp0
      have hΛ_ge1 : 1 ≤ Λstar := by
        dsimp only [Λstar]; rw [← one_rpow exp0]; exact rpow_le_rpow zero_lt_one hnL1 hexp0_pos.le
      have hΛ_pos : 0 < Λstar := lt_of_lt_of_le zero_lt_one hΛ_ge1
      let B := anisoSublevel s Λstar
      have hB_ne : B.Nonempty := anisoSublevel_nonempty hd0 hs hΛ_ge1
      have hB_ub := (aniso_sublevel_sandwich hd hs hΛ_ge1).2
      have htail : ∀ k ∉ B, Λstar ≤ anisoMaxWeight s k := fun k hk =>
        le_of_not_ge fun hlt => hk ((mem_anisoSublevel_iff hd0 hs hΛ_ge1 k).mpr hlt)
      have hub := minimaxRadius_sq_le_single_block hn hL hα0 hα1 hβ0 hβ1 hw1 hB_ne hΛ_pos htail
      have hL_term : L ^ 2 / Λstar = rate := by
        rw [hrate_eq]; dsimp only [Λstar]; rw [rpow_neg hnL_pos, div_eq_mul_inv]
      have hsqrt_B : Real.sqrt (B.card : ℝ) / n ≤ rpow 3 ((d : ℝ) / 2) * rate := by
        have hrt := Real.sqrt_le_sqrt hB_ub
        rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ d),
          ← rpow_half_eq_sqrt (pow_pos (by norm_num : (0 : ℝ) < 3) d),
          ← rpow_natCast (by norm_num : (0 : ℝ) < 3) d,
          rpow_mul (by norm_num : (0 : ℝ) < 3),
          show (d : ℝ) * (1 / 2) = (d : ℝ) / 2 by ring,
          ← rpow_half_eq_sqrt (rpow_pos hΛ_pos _),
          rpow_mul hΛ_pos] at hrt
        have hΛ_rate : rpow Λstar ((d : ℝ) / (2 * sbar) * (1 / 2)) / n = rate := by
          rw [hrate_eq]; dsimp only [Λstar, exp0]
          rw [rpow_mul hnL_pos,
            show 4 * sbar / (4 * sbar + (d : ℝ)) * ((d : ℝ) / (2 * sbar) * (1 / 2)) =
              1 - 4 * sbar / (4 * sbar + (d : ℝ)) by field_simp [hsbar_pos.ne', hden_pos.ne']; ring,
            rpow_sub hnL_pos, rpow_one hnL_pos, rpow_neg hnL_pos]
          field_simp [hn.ne', (rpow_pos hnL_pos _).ne']
        have hdiv := div_le_div_of_nonneg_right hrt hn.le
        rw [mul_div_assoc, hΛ_rate] at hdiv
        exact hdiv
      have hsum : L ^ 2 / Λstar + Real.sqrt (B.card : ℝ) / n ≤ (1 + rpow 3 ((d : ℝ) / 2)) * rate :=
        by
        linarith only [hL_term, hsqrt_B]
      have hcUp_pos : 0 < cUp α β := lt_trans zero_lt_one (one_lt_cUp hα0 hα1 hβ0 hβ1)
      rw [mul_assoc]
      exact hub.trans (mul_le_mul_of_nonneg_left hsum hcUp_pos.le)
  · intro hnL_lt1
    constructor
    · -- Lower bound for `n * L ^ 2 < 1`
      let ρ0sq : ℝ := min (L ^ 2) (Real.sqrt (2 * leCamDelta α β) / n)
      have hρ0sq_pos : 0 < ρ0sq :=
        lt_min (sq_pos_of_pos hL) (div_pos (Real.sqrt_pos.mpr (by linarith only [hδ])) hn)
      let ρ0 : ℝ := Real.sqrt ρ0sq
      have hρ0_pos : 0 < ρ0 := Real.sqrt_pos.mpr hρ0sq_pos
      have hρ0_sq : ρ0 ^ 2 = ρ0sq := Real.sq_sqrt hρ0sq_pos.le
      have hρ0_L : ρ0 ≤ L := by
        calc ρ0 = Real.sqrt ρ0sq := rfl
          _ ≤ Real.sqrt (L ^ 2) := Real.sqrt_le_sqrt (min_le_left _ _)
          _ = L := Real.sqrt_sq hL.le
      have hge := minimaxRadius_ge_of_block_le_cam hn hL hα0 hβ0 hαβ hw1
        (Finset.singleton_nonempty (0 : Fin d → ℤ)) hρ0_pos hρ0_L
        (fun k hk => by
          rw [Finset.mem_singleton.mp hk, anisoMaxWeight_zero, one_mul, hρ0_sq]
          exact min_le_left _ _)
        (by
          simp only [Finset.card_singleton, Nat.cast_one, mul_one]
          refine (min_le_left _ _).trans ?_
          have h1 : n * ρ0 ^ 2 ≤ Real.sqrt (2 * leCamDelta α β) := by
            rw [hρ0_sq]
            have := mul_le_mul_of_nonneg_left (min_le_right (L ^ 2) (Real.sqrt (2 *
              leCamDelta α β) / n)) hn.le
            rwa [mul_div_cancel₀ _ hn.ne'] at this
          have hsq : (n * ρ0 ^ 2) ^ 2 ≤ 2 * leCamDelta α β := by
            calc (n * ρ0 ^ 2) ^ 2 ≤ (Real.sqrt (2 * leCamDelta α β)) ^ 2 :=
                  pow_le_pow_left₀ (mul_nonneg hn.le (sq_nonneg ρ0)) h1 2
              _ = 2 * leCamDelta α β := Real.sq_sqrt (by linarith only [hδ])
          have hrew : n ^ 2 * ρ0 ^ 4 / 2 = (n * ρ0 ^ 2) ^ 2 / 2 := by ring
          linarith only [hsq, hrew])
      have hρ0sq_ge : cLow α β * L ^ 2 ≤ ρ0sq := by
        refine le_min (by nlinarith only [hcLow_lt1, sq_nonneg L]) ?_
        have hL2_le : L ^ 2 ≤ 1 / n := by
          rw [le_div_iff₀ hn]; linarith only [hnL_lt1]
        calc cLow α β * L ^ 2
            ≤ Real.sqrt (2 * leCamDelta α β) * (1 / n) :=
              mul_le_mul hcLow_le_sq hL2_le (sq_nonneg L) (Real.sqrt_nonneg _)
          _ = Real.sqrt (2 * leCamDelta α β) / n := by ring
      calc cLow α β * L ^ 2 ≤ ρ0 ^ 2 := by rw [hρ0_sq]; exact hρ0sq_ge
        _ ≤ (minimaxRadius n L α β (anisoMaxWeight s)) ^ 2 := pow_le_pow_left₀ hρ0_pos.le hge 2
    · exact pow_le_pow_left₀ (minimaxRadius_nonneg _ _ _ _ _) (minimaxRadius_le_L hL hα0.le hw1) 2

/-- **Lemma L8.1(2) (Uniform Non-Adaptive Anisotropic Minimax Rate for BOTH Def (Max) and Def
(B)):** -/
theorem aniso_nonAdaptive_rate {d : ℕ} (hd : 1 ≤ d) {n L α β : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β <
      1) (hαβ : α + β < 1)
    (s : Fin d → ℝ) (hs : ∀ r, 0 < s r) :
    let sbar := harmonicMean s
    let rate :=
      rpow L (2 * (d : ℝ) / (4 * sbar + (d : ℝ))) * rpow n (-(4 * sbar / (4 * sbar + (d : ℝ))))
    (1 ≤ n * L ^ 2 →
      (cLow α β * rpow 2 (-(d : ℝ) / 4) * rate ≤ (minimaxRadius n L α β (anisoMaxWeight s)) ^ 2 ∧
       (minimaxRadius n L α β (anisoMaxWeight s)) ^ 2 ≤
         cUp α β * (1 + rpow 3 ((d : ℝ) / 2)) * rate) ∧
      ((cLow α β / (d : ℝ)) * rpow 2 (-(d : ℝ) / 4) * rate ≤
        (minimaxRadius n L α β (anisoAddWeight s)) ^ 2 ∧
       (minimaxRadius n L α β (anisoAddWeight s)) ^ 2 ≤
         cUp α β * (1 + rpow 3 ((d : ℝ) / 2)) * rate)) ∧
    (n * L ^ 2 < 1 →
      (cLow α β * L ^ 2 ≤ (minimaxRadius n L α β (anisoMaxWeight s)) ^ 2 ∧
       (minimaxRadius n L α β (anisoMaxWeight s)) ^ 2 ≤ L ^ 2) ∧
      ((cLow α β / (d : ℝ)) * L ^ 2 ≤ (minimaxRadius n L α β (anisoAddWeight s)) ^ 2 ∧
       (minimaxRadius n L α β (anisoAddWeight s)) ^ 2 ≤ L ^ 2)) := by
  intro sbar rate
  have hd0 : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsbar_pos : 0 < sbar := harmonicMean_pos hd0 hs
  have hden_pos : 0 < 4 * sbar + (d : ℝ) := by linarith only [hsbar_pos, hd_pos]
  have hwMax1 : ∀ k, 1 ≤ anisoMaxWeight s k := one_le_anisoMaxWeight hd0 (fun r => (hs r).le)
  have hwAdd1 : ∀ k, 1 ≤ anisoAddWeight s k := one_le_anisoAddWeight hd0 (fun r => (hs r).le)
  have hwdMax1 : ∀ k, 1 ≤ (d : ℝ) * anisoMaxWeight s k := fun k => by
    nlinarith only [hd1, hwMax1 k]
  have hAdd_le_Max : minimaxRadius n L α β (anisoAddWeight s) ≤
    minimaxRadius n L α β (anisoMaxWeight s) :=
    minimaxRadius_mono_weight hL hα0.le hwMax1 hwAdd1
      (anisoMaxWeight_le_anisoAddWeight hd0 (fun r => (hs r).le))
  have hL'_pos : 0 < L / Real.sqrt (d : ℝ) := div_pos hL (Real.sqrt_pos.mpr hd_pos)
  have hMaxL'_le_Add : minimaxRadius n (L / Real.sqrt (d : ℝ)) α β (anisoMaxWeight s) ≤
      minimaxRadius n L α β (anisoAddWeight s) := by
    rw [← minimaxRadius_scale_weight hd_pos (anisoMaxWeight s)]
    exact minimaxRadius_mono_weight hL hα0.le hwAdd1 hwdMax1
      (anisoAddWeight_le_mul_anisoMaxWeight hd0 (fun r => (hs r).le))
  have hmax := aniso_nonAdaptive_rate_max hd hn hL hα0 hα1 hβ0 hβ1 hαβ s hs
  have hmax' := aniso_nonAdaptive_rate_max hd hn hL'_pos hα0 hα1 hβ0 hβ1 hαβ s hs
  have hL'sq : (L / Real.sqrt (d : ℝ)) ^ 2 = L ^ 2 / (d : ℝ) := by
    rw [div_pow, Real.sq_sqrt hd_pos.le]
  constructor
  · intro hnL1
    refine ⟨hmax.1 hnL1, ?_, ?_⟩
    · -- Def (B) lower bound when `1 ≤ n * L ^ 2`
      by_cases hbig : 1 ≤ n * (L / Real.sqrt (d : ℝ)) ^ 2
      · have hlb' := (hmax'.1 hbig).1
        have hrate_L' : rpow (L / Real.sqrt (d : ℝ)) (2 * (d : ℝ) / (4 * sbar + (d : ℝ))) *
            rpow n (-(4 * sbar / (4 * sbar + (d : ℝ)))) =
            rpow (d : ℝ) (-((d : ℝ) / (4 * sbar + (d : ℝ)))) * rate := by
          dsimp only [rate]
          rw [div_rpow hL (Real.sqrt_pos.mpr hd_pos), ← rpow_half_eq_sqrt hd_pos, rpow_mul hd_pos,
            show (1 / 2 : ℝ) * (2 * (d : ℝ) / (4 * sbar + (d : ℝ))) =
              (d : ℝ) / (4 * sbar + (d : ℝ)) by ring,
            div_eq_mul_inv, ← rpow_neg hd_pos]
          ring
        rw [hrate_L'] at hlb'
        have hd_exp : (d : ℝ)⁻¹ ≤ rpow (d : ℝ) (-((d : ℝ) / (4 * sbar + (d : ℝ)))) := by
          conv_lhs => rw [← rpow_one hd_pos, ← rpow_neg hd_pos]
          refine rpow_le_rpow_of_exponent_le hd1 ?_
          have hle1 : (d : ℝ) / (4 * sbar + (d : ℝ)) ≤ 1 := (div_le_one hden_pos).mpr (by
            linarith only [hsbar_pos])
          linarith only [hle1]
        have hrate_nn : 0 ≤ rate := mul_nonneg (rpow_nonneg hL _) (rpow_nonneg hn _)
        have hlow_le : (cLow α β / (d : ℝ)) * rpow 2 (-(d : ℝ) / 4) * rate ≤
            cLow α β * rpow 2 (-(d : ℝ) / 4) *
              (rpow (d : ℝ) (-((d : ℝ) / (4 * sbar + (d : ℝ)))) * rate) := by
          have hrew : (cLow α β / (d : ℝ)) * rpow 2 (-(d : ℝ) / 4) * rate =
              cLow α β * rpow 2 (-(d : ℝ) / 4) * ((d : ℝ)⁻¹ * rate) := by ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd_exp hrate_nn)
            (mul_nonneg (cLow_pos hαβ).le (rpow_nonneg (by norm_num) _))
        exact hlow_le.trans
          (hlb'.trans (pow_le_pow_left₀ (minimaxRadius_nonneg _ _ _ _ _) hMaxL'_le_Add 2))
      · push Not at hbig
        have hlb' := (hmax'.2 hbig).1
        rw [hL'sq] at hlb'
        have hrate_le_L2 : rate ≤ L ^ 2 := by
          have hrate_eq : rate = L ^ 2 * rpow (n * L ^ 2) (-(4 * sbar / (4 * sbar + (d : ℝ)))) := by
            dsimp only [rate]
            rw [mul_rpow hn (sq_pos_of_pos hL), ← rpow_two hL, rpow_mul hL, mul_left_comm,
              ← rpow_add hL, mul_comm]
            congr 2; field_simp [hden_pos.ne']; ring
          rw [hrate_eq]
          have h1 : rpow (n * L ^ 2) (-(4 * sbar / (4 * sbar + (d : ℝ)))) ≤ 1 := by
            rw [← rpow_zero (lt_of_lt_of_le zero_lt_one hnL1)]
            exact rpow_le_rpow_of_exponent_le hnL1 (neg_nonpos.mpr (div_nonneg (by
              linarith only [hsbar_pos]) hden_pos.le))
          nlinarith only [h1, sq_nonneg L]
        have h2le1 : rpow 2 (-(d : ℝ) / 4) ≤ 1 := by
          rw [← rpow_zero (by norm_num : (0 : ℝ) < 2)]
          exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hd_pos])
        have hrate_nn : 0 ≤ rate := mul_nonneg (rpow_nonneg hL _) (rpow_nonneg hn _)
        have hstep : (cLow α β / (d : ℝ)) * rpow 2 (-(d : ℝ) / 4) * rate ≤
          cLow α β * (L ^ 2 / (d : ℝ)) := by
          calc (cLow α β / (d : ℝ)) * rpow 2 (-(d : ℝ) / 4) * rate
              ≤ (cLow α β / (d : ℝ)) * 1 * L ^ 2 := by
                have h1 := mul_le_mul h2le1 hrate_le_L2 hrate_nn zero_le_one
                have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg (cLow_pos hαβ).le hd_pos.le)
                linarith only [h2]
            _ = cLow α β * (L ^ 2 / (d : ℝ)) := by ring
        exact hstep.trans
          (hlb'.trans (pow_le_pow_left₀ (minimaxRadius_nonneg _ _ _ _ _) hMaxL'_le_Add 2))
    · exact (pow_le_pow_left₀ (minimaxRadius_nonneg _ _ _ _ _) hAdd_le_Max 2).trans (hmax.1 hnL1).2
  · intro hnL_lt1
    refine ⟨hmax.2 hnL_lt1, ?_, ?_⟩
    · have hnL'_lt1 : n * (L / Real.sqrt (d : ℝ)) ^ 2 < 1 := by
        rw [hL'sq]
        have : n * (L ^ 2 / (d : ℝ)) ≤ n * L ^ 2 :=
          mul_le_mul_of_nonneg_left (div_le_self (sq_nonneg L) hd1) hn.le
        linarith only [this, hnL_lt1]
      have hlb' := (hmax'.2 hnL'_lt1).1
      rw [hL'sq] at hlb'
      have hrew : (cLow α β / (d : ℝ)) * L ^ 2 = cLow α β * (L ^ 2 / (d : ℝ)) := by ring
      rw [hrew]
      exact hlb'.trans (pow_le_pow_left₀ (minimaxRadius_nonneg _ _ _ _ _) hMaxL'_le_Add 2)
    · exact pow_le_pow_left₀ (minimaxRadius_nonneg _ _ _ _ _) (minimaxRadius_le_L hL hα0.le hwAdd1)
        2

/-! ### Lemma L8.2: Exact Non-Asymptotic Anisotropic Kraft Duality -/

/-- Unified anisotropic Kraft duality for any weight family `anisoMaxWeight ≤ w ≤ Btail *
anisoMaxWeight`. -/
theorem aniso_kraft_duality_general {d : ℕ} (hd : 1 ≤ d) {n L α β Btail : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) (hBtail : 1 ≤ Btail)
    {𝒮 : Set (Fin d → ℝ)} (h𝒮 : ∀ s ∈ 𝒮, ∀ r, 0 < s r)
    {w : (Fin d → ℝ) → (Fin d → ℤ) → ℝ}
    (hw_ge : ∀ s ∈ 𝒮, ∀ k, anisoMaxWeight s k ≤ w s k)
    (hw_le : ∀ s ∈ 𝒮, ∀ k, w s k ≤ Btail * anisoMaxWeight s k)
    {ρ : (Fin d → ℝ) → ℝ} (hρ : ∀ s ∈ 𝒮, 0 < ρ s) :
    (Achievable n L α β w 𝒮 ρ →
      kraftSum n L w 𝒮 anisoR ρ ≤ ENNReal.ofReal (leCamC0 α β)) ∧
    (kraftSum n L w 𝒮 anisoR ρ ≤ ENNReal.ofReal (leCamC0 α β) →
      AchievableDet n L α β w 𝒮 (fun s => kraftConst α β ((4 : ℝ) ^ d) Btail * ρ s)) := by
  have hd0 : 0 < d := by omega
  have hw1 : ∀ s ∈ 𝒮, ∀ k, 1 ≤ w s k := fun s hs k =>
    (one_le_anisoMaxWeight hd0 (fun r => (h𝒮 s hs r).le) k).trans (hw_ge s hs k)
  have h4d : (1 : ℝ) ≤ (4 : ℝ) ^ d := by
    have : 1 ≤ 4 ^ d := Nat.one_le_pow d 4 (by omega)
    exact_mod_cast this
  constructor
  · exact kraft_necessity hn hαβ (fun s hs k => zero_le_one.trans (hw1 s hs k)) hρ
      anisoR_nonempty anisoR_pairwise_disjoint
  · refine kraft_sufficiency hn hL hα hβ hαβ h4d hBtail hw1 hρ
      anisoR_nonempty anisoQ_nonempty card_anisoQ_le ?_
    intro s hs hρL
    have hρpos : 0 < ρ s := hρ s hs
    have hBpos : 0 < Btail := lt_of_lt_of_le zero_lt_one hBtail
    let Λ : ℝ := L ^ 2 / (Btail * (ρ s) ^ 2)
    have hΛ1 : 1 ≤ Λ := by
      dsimp only [Λ]
      rw [one_le_div (mul_pos hBpos (sq_pos_of_pos hρpos))]
      have := (le_div_iff₀ hBpos).mp hρL
      linarith only [this]
    have hpick : ∀ r : Fin d, ∃ mr : ℕ, rpow (dyadicB mr) (s r) ≤ Λ ∧
      Λ < rpow (dyadicB (mr + 1)) (s r) :=
      fun r => exists_max_dyadicB_le (h𝒮 s hs r) hΛ1
    choose m hm using hpick
    refine ⟨m, ⟨hs, ?_⟩, ?_⟩
    · intro k hk
      have hmax : anisoMaxWeight s k ≤ Λ := by
        rw [anisoMaxWeight_le_iff hd0]
        intro r
        have hkr : k r ∈ dyadicJ (m r) := Fintype.mem_piFinset.mp hk r
        have hbase : 1 + ((k r).natAbs : ℝ) ^ 2 ≤ dyadicB (m r) :=
          dyadicJ_weight_le_dyadicB (m r) hkr
        have hpow := rpow_le_rpow (by
          linarith only [sq_nonneg ((k r).natAbs : ℝ)] : (0 : ℝ) < 1 + ((k r).natAbs : ℝ) ^ 2)
          hbase (h𝒮 s hs r).le
        exact hpow.trans (hm r).1
      calc w s k * (ρ s) ^ 2
          ≤ (Btail * anisoMaxWeight s k) * (ρ s) ^ 2 :=
            mul_le_mul_of_nonneg_right (hw_le s hs k) (sq_nonneg _)
        _ ≤ (Btail * Λ) * (ρ s) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax hBpos.le) (sq_nonneg _)
        _ = L ^ 2 := by dsimp only [Λ]; field_simp [hBpos.ne', (sq_pos_of_pos hρpos).ne']
    · intro k hk
      have hex : ∃ r : Fin d, k r ∉ dyadicC (m r) := by
        by_contra hall; push Not at hall
        exact hk (Fintype.mem_piFinset.mpr hall)
      rcases hex with ⟨r0, hr0⟩
      have hbase := dyadicB_succ_le_of_not_mem_dyadicC (m r0) hr0
      have hpow := rpow_le_rpow (dyadicB_pos (m r0 + 1)) hbase (h𝒮 s hs r0).le
      exact (hm r0).2.le.trans (hpow.trans ((le_anisoMaxWeight hd0 s k r0).trans (hw_ge s hs k)))

/-- **Lemma L8.2 (Def Max):** Exact anisotropic Kraft duality for `anisoMaxWeight` (`κ = 4^d,
B_tail = 1`). -/
theorem aniso_kraft_duality_max {d : ℕ} (hd : 1 ≤ d) {n L α β : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1)
    {𝒮 : Set (Fin d → ℝ)} (h𝒮 : ∀ s ∈ 𝒮, ∀ r, 0 < s r)
    {ρ : (Fin d → ℝ) → ℝ} (hρ : ∀ s ∈ 𝒮, 0 < ρ s) :
    (Achievable n L α β anisoMaxWeight 𝒮 ρ →
      kraftSum n L anisoMaxWeight 𝒮 anisoR ρ ≤ ENNReal.ofReal (leCamC0 α β)) ∧
    (kraftSum n L anisoMaxWeight 𝒮 anisoR ρ ≤ ENNReal.ofReal (leCamC0 α β) →
      AchievableDet n L α β anisoMaxWeight 𝒮 (fun s => kraftConst α β ((4 : ℝ) ^ d) 1 * ρ s)) :=
  aniso_kraft_duality_general hd hn hL hα hβ hαβ le_rfl h𝒮
    (fun _ _ _ => le_rfl) (fun _ _ _ => by rw [one_mul]) hρ

/-- **Lemma L8.2 (Def B):** Exact anisotropic Kraft duality for `anisoAddWeight` (`κ = 4^d, B_tail
= d`). -/
theorem aniso_kraft_duality_add {d : ℕ} (hd : 1 ≤ d) {n L α β : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1)
    {𝒮 : Set (Fin d → ℝ)} (h𝒮 : ∀ s ∈ 𝒮, ∀ r, 0 < s r)
    {ρ : (Fin d → ℝ) → ℝ} (hρ : ∀ s ∈ 𝒮, 0 < ρ s) :
    (Achievable n L α β anisoAddWeight 𝒮 ρ →
      kraftSum n L anisoAddWeight 𝒮 anisoR ρ ≤ ENNReal.ofReal (leCamC0 α β)) ∧
    (kraftSum n L anisoAddWeight 𝒮 anisoR ρ ≤ ENNReal.ofReal (leCamC0 α β) →
      AchievableDet n L α β anisoAddWeight 𝒮 (fun s =>
        kraftConst α β ((4 : ℝ) ^ d) (d : ℝ) * ρ s)) :=
  aniso_kraft_duality_general hd hn hL hα hβ hαβ (by exact_mod_cast hd) h𝒮
    (fun s hs => anisoMaxWeight_le_anisoAddWeight (by omega) (fun r => (h𝒮 s hs r).le))
    (fun s hs => anisoAddWeight_le_mul_anisoMaxWeight (by omega) (fun r => (h𝒮 s hs r).le)) hρ

/-! ### Lemma L8.3: Single Infinite-Horizon Shell-Stratified Test on `𝒮 = (0, ∞)^d` -/

/-- Shell-stratified Type I weight `α_m = α / ((S+1)(S+2) C(S+d-1, d-1))`. -/
noncomputable def shellAlpha (d : ℕ) (α : ℝ) (m : Fin d → ℕ) : ℝ :=
  α / ((((anisoS m + 1 : ℕ) : ℝ) * ((anisoS m + 2 : ℕ) : ℝ)) *
    (((anisoS m + d - 1).choose (d - 1) : ℕ) : ℝ))

/-- Shell-stratified Kraft threshold `t_m = log(1 / α_m)`. -/
noncomputable def shellThresh (d : ℕ) (α : ℝ) (m : Fin d → ℕ) : ℝ :=
  rlog (1 / shellAlpha d α m)

/-- Single infinite-horizon deterministic shell-stratified rejection region (independent of `s, 𝒮,
L`). -/
def shellRegion (d : ℕ) (n α : ℝ) : Set ((Fin d → ℤ) → ℝ) :=
  ⋃ m : Fin d → ℕ, {y | (2 / n) * (Real.sqrt (((anisoQ m).card : ℝ) * shellThresh d α m) +
      shellThresh d α m) ≤ quadStat n (anisoQ m) y}

lemma shellDen_pos {d : ℕ} (hd : 1 ≤ d) (S : ℕ) :
    (0 : ℝ) < (((S + 1 : ℕ) : ℝ) * ((S + 2 : ℕ) : ℝ)) * (((S + d - 1).choose (d - 1) : ℕ) : ℝ) := by
  have h1 : (0 : ℝ) < ((S + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos S
  have h2 : (0 : ℝ) < ((S + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (S + 1)
  have h3 : (0 : ℝ) < (((S + d - 1).choose (d - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : d - 1 ≤ S + d - 1)
  exact mul_pos (mul_pos h1 h2) h3

lemma shellAlpha_pos {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) (m : Fin d → ℕ) :
    0 < shellAlpha d α m :=
  div_pos hα (shellDen_pos hd (anisoS m))

lemma shellThresh_ge_rlog_two {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (m : Fin d →
  ℕ) :
    rlog 2 ≤ shellThresh d α m := by
  unfold shellThresh shellAlpha
  have hden := shellDen_pos hd (anisoS m)
  rw [one_div, inv_div]
  have h1 : (2 : ℝ) ≤ ((((anisoS m + 1 : ℕ) : ℝ) * ((anisoS m + 2 : ℕ) : ℝ)) *
      (((anisoS m + d - 1).choose (d - 1) : ℕ) : ℝ)) / α := by
    rw [le_div_iff₀ hα0]
    have ha : (1 : ℝ) ≤ ((anisoS m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (anisoS m)
    have hb : (2 : ℝ) ≤ ((anisoS m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ anisoS m + 2)
    have hc : (1 : ℝ) ≤ (((anisoS m + d - 1).choose (d - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : d - 1 ≤ anisoS m + d - 1)
    have hab : (2 : ℝ) ≤ ((anisoS m + 1 : ℕ) : ℝ) * ((anisoS m + 2 : ℕ) : ℝ) := by
      nlinarith only [ha, hb]
    have hprod : (2 : ℝ) ≤ (((anisoS m + 1 : ℕ) : ℝ) * ((anisoS m + 2 : ℕ) : ℝ)) *
        (((anisoS m + d - 1).choose (d - 1) : ℕ) : ℝ) := by nlinarith only [hab, hc]
    nlinarith only [hprod, hα1]
  exact rlog_le_rlog (by norm_num) h1

lemma shellThresh_zero {d : ℕ} (_hd : 1 ≤ d) {α : ℝ} (_hα : 0 < α) :
    shellThresh d α 0 = rlog (2 / α) := by
  unfold shellThresh shellAlpha anisoS
  simp only [Pi.zero_apply, Finset.sum_const_zero, zero_add, Nat.choose_self]
  congr 1; norm_num

lemma shellThresh_mono_S {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α)
    {m : Fin d → ℕ} {Smax : ℕ} (hS : anisoS m ≤ Smax) :
    shellThresh d α m ≤ rlog (((((Smax + 1 : ℕ) : ℝ) * ((Smax + 2 : ℕ) : ℝ)) *
      (((Smax + d - 1).choose (d - 1) : ℕ) : ℝ)) / α) := by
  unfold shellThresh shellAlpha
  rw [one_div, inv_div]
  refine rlog_le_rlog (div_pos (shellDen_pos hd (anisoS m)) hα)
    (div_le_div_of_nonneg_right ?_ hα.le)
  have h1 : ((anisoS m + 1 : ℕ) : ℝ) ≤ ((Smax + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right hS 1
  have h2 : ((anisoS m + 2 : ℕ) : ℝ) ≤ ((Smax + 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right hS 2
  have h3 : (((anisoS m + d - 1).choose (d - 1) : ℕ) : ℝ) ≤
    (((Smax + d - 1).choose (d - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_le_choose (d - 1) (by omega)
  have hnn1 : (0 : ℝ) ≤ ((anisoS m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hnn2 : (0 : ℝ) ≤ ((anisoS m + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hnn3 : (0 : ℝ) ≤ (((anisoS m + d - 1).choose (d - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  exact mul_le_mul (mul_le_mul h1 h2 hnn2 (by linarith only [h1, hnn1])) h3 hnn3
    (mul_nonneg (by linarith only [h1, hnn1]) (by linarith only [h2, hnn2]))

lemma measurableSet_shellRegion (d : ℕ) (n α : ℝ) : MeasurableSet (shellRegion d n α) := by
  refine MeasurableSet.iUnion fun m => ?_
  exact (measurable_quadStat n (anisoQ m)) (measurableSet_Ici_real _)

lemma shellRegion_typeI {d : ℕ} (hd : 1 ≤ d) {n α : ℝ} (hn : 0 < n) (hα0 : 0 < α) (hα1 : α < 1) :
    seqMeasure n 0 (shellRegion d n α) ≤ ENNReal.ofReal α := by
  have hstep1 : seqMeasure n 0 (shellRegion d n α) ≤
      ∑' m : Fin d → ℕ, ENNReal.ofReal (shellAlpha d α m) := by
    refine ((seqMeasure n 0).iUnion_countable_le _).trans (tsum_le_tsum fun m => ?_)
    have ht_nn : 0 ≤ shellThresh d α m :=
      rlog_two_pos.le.trans (shellThresh_ge_rlog_two hd hα0 hα1 m)
    have ht := laurent_massart_block_tail hn (anisoQ_nonempty m) ht_nn
    have hval : rexp (-shellThresh d α m) = shellAlpha d α m := by
      unfold shellThresh
      rw [one_div, rlog_inv (shellAlpha_pos hd hα0 m), neg_neg, rexp_rlog (shellAlpha_pos hd hα0 m)]
    rwa [hval] at ht
  refine hstep1.trans ?_
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  let M : ℕ := F.sup anisoS
  let U : Finset (Fin d → ℕ) := (Finset.range (M + 1)).biUnion (simplexShell d)
  have hF_sub : F ⊆ U := by
    intro m hm
    refine Finset.mem_biUnion.mpr ⟨anisoS m,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hm)), ?_⟩
    simp only [simplexShell, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun r => ?_, rfl⟩
    have hle : m r ≤ anisoS m :=
      Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    omega
  have hdisj : Set.PairwiseDisjoint (Finset.range (M + 1) : Set ℕ) (simplexShell d) := by
    intro S₁ _ S₂ _ hne
    change Disjoint (simplexShell d S₁) (simplexShell d S₂)
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [simplexShell, Finset.mem_filter] at hm1 hm2
    exact hne (hm1.2.symm.trans hm2.2)
  have hsum_U : ∑ m ∈ U, ENNReal.ofReal (shellAlpha d α m) =
      ENNReal.ofReal α * ∑ S ∈ Finset.range (M + 1),
        ENNReal.ofReal ((1 : ℝ) / (((S + 1 : ℕ) : ℝ) * ((S + 2 : ℕ) : ℝ))) := by
    rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hconst : ∀ m ∈ simplexShell d S,
        ENNReal.ofReal (shellAlpha d α m) =
          ENNReal.ofReal (α /
            ((((S + 1 : ℕ) : ℝ) * ((S + 2 : ℕ) : ℝ)) * (((S + d - 1).choose (d - 1) : ℕ) : ℝ))) :=
            by
      intro m hm
      have hS : anisoS m = S := (Finset.mem_filter.mp hm).2
      unfold shellAlpha; rw [hS]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_simplexShell d hd S, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul hα0.le]
    congr 1
    have hc_pos : (0 : ℝ) < (((S + d - 1).choose (d - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : d - 1 ≤ S + d - 1)
    field_simp [hc_pos.ne']
  calc ∑ m ∈ F, ENNReal.ofReal (shellAlpha d α m)
      ≤ ∑ m ∈ U, ENNReal.ofReal (shellAlpha d α m) := Finset.sum_le_sum_of_subset hF_sub
    _ = ENNReal.ofReal α * ∑ S ∈ Finset.range (M + 1),
          ENNReal.ofReal ((1 : ℝ) / (((S + 1 : ℕ) : ℝ) * ((S + 2 : ℕ) : ℝ))) := hsum_U
    _ ≤ ENNReal.ofReal α * ∑' S : ℕ,
          ENNReal.ofReal ((1 : ℝ) / (((S + 1 : ℕ) : ℝ) * ((S + 2 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (sum_le_tsum _) (zero_le)
    _ = ENNReal.ofReal α := by rw [telescoping_tsum_ennreal, mul_one]


end AnisotropicAndGrowingD
end SolveAll.AdaptiveMinimaxNonparametricTesting

end

end Papers.adaptive_minimax_testing
