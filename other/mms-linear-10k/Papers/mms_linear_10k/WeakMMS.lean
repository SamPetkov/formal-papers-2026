module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "The Manickam-Miklos-Singhi Conjecture for All n >= 10k via Quartic SOS Moments,
Johnson Down-Up Contraction, and Three-Layer Abel Double-Counting",
Hexagon 2612.01626v1 (2026), https://hexagonmath.org/2612.01626v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/mms-linear-10k-lean/tree/b7d408f300801f907cf73f121be5cdf0a8010497
-/

public import Papers.mms_linear_10k.QuarticMoments

/-!
# Universal Weak MMS Bound and Monotonicity (Lemma 4)

Section 4 of Module 2: `c0`, strict monotonicity, and the universal weak MMS bound.
-/

namespace Papers.mms_linear_10k

@[expose] public section

open scoped BigOperators

namespace MMS10k

/-! ## Section 4: Lemma 4 (Universal Weak MMS Bound & Monotonicity) -/

/-- The universal Weak MMS coefficient `c0(m, k)`. -/
noncomputable def c0 (m k : ℕ) : ℝ :=
  (45 / 97 : ℝ) * (((m : ℝ) - k) * ((m : ℝ) - 2) * ((m : ℝ) - 3)) /
    (((m : ℝ) - 1) * ((m : ℝ) ^ 2 - 3 * k * m + 3 * k ^ 2 - 2 * m + 3))

lemma c0_den_pos {m k : ℕ} (hk : 1 ≤ k) (hm : 6 * k ≤ m) :
    0 < ((m : ℝ) - 1) * ((m : ℝ) ^ 2 - 3 * k * m + 3 * k ^ 2 - 2 * m + 3) := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hmR : 6 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h1 : 0 < (m : ℝ) - 1 := by linarith
  have h2 : 0 < (m : ℝ) ^ 2 - 3 * k * m + 3 * k ^ 2 - 2 * m + 3 := by
    have : (m : ℝ) ^ 2 - 3 * k * m + 3 * k ^ 2 - 2 * m + 3 =
        ((m : ℝ) - 6 * k) * ((m : ℝ) + 3 * k - 2) + 21 * (k : ℝ) ^ 2 - 12 * k + 3 := by ring
    nlinarith
  exact mul_pos h1 h2

lemma c0_pos_and_lt_one {m k : ℕ} (hk : 1 ≤ k) (hm : 6 * k ≤ m) :
    0 < c0 m k ∧ c0 m k < 1 := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hmR : 6 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hden := c0_den_pos hk hm
  unfold c0
  constructor
  · have hnum : 0 < (45 / 97 : ℝ) * (((m : ℝ) - k) * ((m : ℝ) - 2) * ((m : ℝ) - 3)) := by
      have : 0 < (m : ℝ) - k := by linarith
      have : 0 < (m : ℝ) - 2 := by linarith
      have : 0 < (m : ℝ) - 3 := by linarith
      positivity
    exact div_pos hnum hden
  · rw [div_lt_one hden]
    have hq : 2 * ((m : ℝ) ^ 2 - 3 * k * m + 3 * k ^ 2 - 2 * m + 3) -
        ((m : ℝ) - k) * ((m : ℝ) - 2) =
        ((m : ℝ) - 6 * k) * ((m : ℝ) + k - 2) + 12 * (k : ℝ) ^ 2 - 14 * k + 6 := by ring
    have hq_pos : 0 < 2 * ((m : ℝ) ^ 2 - 3 * k * m + 3 * k ^ 2 - 2 * m + 3) -
        ((m : ℝ) - k) * ((m : ℝ) - 2) := by
      have : (0 : ℝ) ≤ ((m : ℝ) - 6 * k) * ((m : ℝ) + k - 2) := by nlinarith
      nlinarith [sq_nonneg ((k : ℝ) - 1)]
    have h3 : ((m : ℝ) - 3) < (m : ℝ) - 1 := by linarith
    have hmk : 0 < ((m : ℝ) - k) * ((m : ℝ) - 2) := by nlinarith
    have hm3 : 0 < (m : ℝ) - 3 := by linarith
    nlinarith

/-- Elementary `∑ x_i^4 ≤ (∑ x_i^2)^2`. -/
lemma sum_fourth_le_sq_sum_sq {α : Type*} (V : Finset α) (x : α → ℝ) :
    ∑ i ∈ V, (x i) ^ 4 ≤ (∑ i ∈ V, (x i) ^ 2) ^ 2 := by
  calc ∑ i ∈ V, (x i) ^ 4
      = ∑ i ∈ V, (x i) ^ 2 * (x i) ^ 2 := Finset.sum_congr rfl (fun _ _ => by ring)
    _ ≤ ∑ i ∈ V, (x i) ^ 2 * (∑ j ∈ V, (x j) ^ 2) := by
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) hi) (sq_nonneg _)
    _ = (∑ i ∈ V, (x i) ^ 2) ^ 2 := by rw [← Finset.sum_mul, sq]

/-- **Lemma 4 (Universal Weak MMS Bound):**
For all `k ≥ 1`, `m = |V| ≥ 6k`, and `∑_{i ∈ V} x_i ≥ 0`,
`c0(m, k) * C(m - 1, k - 1) ≤ nonnegSubsetCountOn V k x`. -/
theorem weak_mms_finset {α : Type*}
    (V : Finset α) (k : ℕ) (hk : 1 ≤ k) (hm : 6 * k ≤ V.card)
    (x : α → ℝ) (hsum : 0 ≤ ∑ i ∈ V, x i) :
    c0 V.card k * (Nat.choose (V.card - 1) (k - 1) : ℝ) ≤
      (nonnegSubsetCountOn V k x : ℝ) := by
  let m := V.card
  have hm_ge6 : 6 ≤ m := by omega
  have hmR : (6 : ℝ) * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  -- Shift to zero sum
  let c : ℝ := (∑ i ∈ V, x i) / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hc : 0 ≤ c := div_nonneg hsum (le_of_lt hm_pos)
  let y : α → ℝ := fun i => x i - c
  have hy0 : ∑ i ∈ V, y i = 0 := by
    simp only [y, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, c]
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    change ∑ i ∈ V, x i - (m : ℝ) * ((∑ i ∈ V, x i) / (m : ℝ)) = 0
    field_simp [hm_ne]; ring
  suffices h : c0 m k * (Nat.choose (m - 1) (k - 1) : ℝ) ≤ (nonnegSubsetCountOn V k y : ℝ) by
    have hshift : (nonnegSubsetCountOn V k y : ℝ) ≤ (nonnegSubsetCountOn V k x : ℝ) := by
      exact_mod_cast nonnegSubsetCountOn_shift_le V k x hc
    exact le_trans h hshift
  by_cases hS2 : ∑ i ∈ V, (y i) ^ 2 = 0
  · rw [nonnegSubsetCountOn_of_zero_sq V k y hS2]
    have hc0_lt : c0 m k < 1 := (c0_pos_and_lt_one hk hm).2
    have hch : (Nat.choose (m - 1) (k - 1) : ℝ) ≤ (Nat.choose m k : ℝ) := by
      exact_mod_cast choose_pred_le_choose hk (by omega)
    have hnn : (0 : ℝ) ≤ (Nat.choose (m - 1) (k - 1) : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have hS2_pos : 0 < ∑ i ∈ V, (y i) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Ne.symm hS2)
    let Ω := V.powersetCard k
    let Z : Finset α → ℝ := fun S => ∑ i ∈ S, y i
    have hZ1 : ∑ S ∈ Ω, Z S = 0 := by
      rw [subsetSum_moment_1 V k (by omega) y, hy0, mul_zero]
    have hZ2 : ∑ S ∈ Ω, (Z S) ^ 2 = (Nat.choose m k : ℝ) * m2Coeff m k * ∑ i ∈ V, (y i) ^ 2 :=
      subsetSum_moment_2_zero_sum V k (by omega) y hy0
    have hZ4 : ∑ S ∈ Ω, (Z S) ^ 4 =
        (Nat.choose m k : ℝ) *
          (c4Coeff m k * (∑ i ∈ V, (y i) ^ 4) +
           c22Coeff m k * (∑ i ∈ V, (y i) ^ 2) ^ 2) :=
      subsetSum_moment_4_zero_sum V k (by omega) y hy0
    have hC_pos : (0 : ℝ) < (Nat.choose m k : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k ≤ m)
    have hm2_pos : 0 < m2Coeff m k := by
      unfold m2Coeff
      have : (0 : ℝ) < (m : ℝ) - k := by linarith
      have : (0 : ℝ) < (m : ℝ) - 1 := by linarith
      positivity
    have hZ2_pos : 0 < ∑ S ∈ Ω, (Z S) ^ 2 := by rw [hZ2]; positivity
    have hq := quartic_nonneg_bound Ω Z hZ1 hZ2_pos
    have hc4_pos : 0 < c4Coeff m k := by
      unfold c4Coeff
      have hquad : 0 < (m : ℝ) ^ 2 + m - 6 * k * m + 6 * k ^ 2 := by
        have : (m : ℝ) ^ 2 + m - 6 * k * m + 6 * k ^ 2 =
            (m : ℝ) * ((m : ℝ) - 6 * k) + m + 6 * (k : ℝ) ^ 2 := by ring
        nlinarith
      have : (0 : ℝ) < (m : ℝ) - k := by linarith
      have : (0 : ℝ) < (m : ℝ) - 1 := by linarith
      have : (0 : ℝ) < (m : ℝ) - 2 := by linarith
      have : (0 : ℝ) < (m : ℝ) - 3 := by linarith
      positivity
    have hZ4_le : ∑ S ∈ Ω, (Z S) ^ 4 ≤
        (Nat.choose m k : ℝ) * (c4Coeff m k + c22Coeff m k) * (∑ i ∈ V, (y i) ^ 2) ^ 2 := by
      rw [hZ4]
      have h4le := sum_fourth_le_sq_sum_sq V y
      have hC4 : 0 < (Nat.choose m k : ℝ) * c4Coeff m k := mul_pos hC_pos hc4_pos
      nlinarith
    have hZ4_pos : 0 < ∑ S ∈ Ω, (Z S) ^ 4 := by
      have hsum_pos : 0 < (c4Coeff m k * (∑ i ∈ V, (y i) ^ 4) +
          c22Coeff m k * (∑ i ∈ V, (y i) ^ 2) ^ 2) := by
        have hS4_nn : 0 ≤ ∑ i ∈ V, (y i) ^ 4 := Finset.sum_nonneg (fun _ _ => by positivity)
        have hc22_nn : 0 ≤ c22Coeff m k := by
          unfold c22Coeff
          have : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
          have : (0 : ℝ) < (m : ℝ) - k := by linarith
          have : (0 : ℝ) ≤ (m : ℝ) - k - 1 := by linarith
          have : (0 : ℝ) < (m : ℝ) - 1 := by linarith
          have : (0 : ℝ) < (m : ℝ) - 2 := by linarith
          have : (0 : ℝ) < (m : ℝ) - 3 := by linarith
          positivity
        have hS4_pos : 0 < ∑ i ∈ V, (y i) ^ 4 := by
          have hex : ∃ i ∈ V, y i ≠ 0 := by
            by_contra h; push Not at h
            exact hS2 (Finset.sum_eq_zero (fun i hi => by simp [h i hi]))
          rcases hex with ⟨i0, hi0, hne⟩
          have : 0 < (y i0) ^ 4 := by have := sq_pos_of_ne_zero hne; nlinarith
          exact lt_of_lt_of_le this
            (Finset.single_le_sum (f := fun i => (y i) ^ 4) (fun _ _ => by positivity) hi0)
        nlinarith
      rw [hZ4]; exact mul_pos hC_pos hsum_pos
    have hc422_pos : 0 < c4Coeff m k + c22Coeff m k := by
      have hprod :
          0 < (Nat.choose m k : ℝ) * (c4Coeff m k + c22Coeff m k) * (∑ i ∈ V, (y i) ^ 2) ^ 2 :=
        lt_of_lt_of_le hZ4_pos hZ4_le
      have hfac : 0 < (Nat.choose m k : ℝ) * (∑ i ∈ V, (y i) ^ 2) ^ 2 :=
        mul_pos hC_pos (sq_pos_of_pos hS2_pos)
      nlinarith
    have hstep_ch := nat_choose_step_real (by omega : 1 ≤ m) hk
    have halg : c0 m k * (Nat.choose (m - 1) (k - 1) : ℝ) =
        (45 / 97 : ℝ) * ((Nat.choose m k : ℝ) * m2Coeff m k * (∑ i ∈ V, (y i) ^ 2)) ^ 2 /
          ((Nat.choose m k : ℝ) * (c4Coeff m k + c22Coeff m k) * (∑ i ∈ V, (y i) ^ 2) ^ 2) := by
      have hsum_c : c4Coeff m k + c22Coeff m k =
          (k : ℝ) * ((m : ℝ) - k) * ((m : ℝ) ^ 2 - 3 * k * m + 3 * k ^ 2 - 2 * m + 3) /
            ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3)) := by
        unfold c4Coeff c22Coeff
        have h0 : (m : ℝ) ≠ 0 := by linarith
        have h1 : (m : ℝ) - 1 ≠ 0 := by linarith
        have h2 : (m : ℝ) - 2 ≠ 0 := by linarith
        have h3 : (m : ℝ) - 3 ≠ 0 := by linarith
        field_simp [h0, h1, h2, h3]
        ring
      rw [hsum_c]
      unfold c0 m2Coeff
      have h0 : (m : ℝ) ≠ 0 := by linarith
      have h1 : (m : ℝ) - 1 ≠ 0 := by linarith
      have h2 : (m : ℝ) - 2 ≠ 0 := by linarith
      have h3 : (m : ℝ) - 3 ≠ 0 := by linarith
      have hk0 : (k : ℝ) ≠ 0 := by linarith
      have hmk : (m : ℝ) - k ≠ 0 := by linarith
      have hqne : (m : ℝ) ^ 2 - 3 * k * m + 3 * k ^ 2 - 2 * m + 3 ≠ 0 := by
        have := c0_den_pos hk hm
        intro heq; rw [heq, mul_zero] at this; exact lt_irrefl 0 this
      have hCne : (Nat.choose m k : ℝ) ≠ 0 := ne_of_gt hC_pos
      have hS2ne : (∑ i ∈ V, (y i) ^ 2) ≠ 0 := ne_of_gt hS2_pos
      have hch_eq :
          (Nat.choose (m - 1) (k - 1) : ℝ) = (k : ℝ) / (m : ℝ) * (Nat.choose m k : ℝ) := by
        rw [div_mul_eq_mul_div, eq_div_iff h0]
        linarith
      rw [hch_eq]
      field_simp [h0, h1, h2, h3, hk0, hmk, hqne, hCne, hS2ne]
    calc c0 m k * (Nat.choose (m - 1) (k - 1) : ℝ)
        = (45 / 97 : ℝ) * (∑ S ∈ Ω, (Z S) ^ 2) ^ 2 /
            ((Nat.choose m k : ℝ) * (c4Coeff m k + c22Coeff m k) * (∑ i ∈ V, (y i) ^ 2) ^ 2) := by
          rw [halg, hZ2]
      _ ≤ (45 / 97 : ℝ) * (∑ S ∈ Ω, (Z S) ^ 2) ^ 2 / (∑ S ∈ Ω, (Z S) ^ 4) := by
          apply div_le_div_of_nonneg_left (by positivity) hZ4_pos hZ4_le
      _ ≤ ((Ω.filter (fun S => 0 ≤ Z S)).card : ℝ) := hq
      _ = (nonnegSubsetCountOn V k y : ℝ) := rfl

/-- **Strict Monotonicity of `c0`:**
`c0(m, k)` is strictly decreasing in `m` for all `k ≥ 2` and `m ≥ 9k`. -/
theorem c0_strictAnti_m {m k : ℕ} (hk : 2 ≤ k) (hm : 9 * k ≤ m) :
    c0 (m + 1) k < c0 m k := by
  have hd1 : 0 < ((m : ℝ) - 1) * ((m : ℝ) ^ 2 - 3 * k * m + 3 * k ^ 2 - 2 * m + 3) :=
    c0_den_pos (by omega) (by omega)
  have hd2 : 0 < (((m + 1 : ℕ) : ℝ) - 1) *
      (((m + 1 : ℕ) : ℝ) ^ 2 - 3 * k * ((m + 1 : ℕ) : ℝ) + 3 * k ^ 2 - 2 * ((m + 1 : ℕ) : ℝ) + 3) :=
    c0_den_pos (by omega) (by omega)
  unfold c0
  rw [div_lt_div_iff₀ hd2 hd1]
  set w : ℝ := (k : ℝ) - 2
  set d : ℝ := (m : ℝ) - 9 * (k : ℝ)
  have hw : 0 ≤ w := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hd : 0 ≤ d := by
    have : 9 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hk_eq : (k : ℝ) = w + 2 := by ring
  have hm_eq : (m : ℝ) = 9 * (w + 2) + d := by ring
  have hm1_eq : ((m + 1 : ℕ) : ℝ) = 9 * (w + 2) + d + 1 := by
    push_cast; linarith
  have hdiff :
      (45 / 97 : ℝ) * (((m : ℝ) - k) * ((m : ℝ) - 2) * ((m : ℝ) - 3)) *
        ((((m + 1 : ℕ) : ℝ) - 1) *
          (((m + 1 : ℕ) : ℝ) ^ 2 - 3 * k * ((m + 1 : ℕ) : ℝ) + 3 * k ^ 2 -
            2 * ((m + 1 : ℕ) : ℝ) + 3)) -
      (45 / 97 : ℝ) * ((((m + 1 : ℕ) : ℝ) - k) * (((m + 1 : ℕ) : ℝ) - 2) *
          (((m + 1 : ℕ) : ℝ) - 3)) *
        (((m : ℝ) - 1) * ((m : ℝ) ^ 2 - 3 * k * m + 3 * k ^ 2 - 2 * m + 3)) =
      (90 / 97 : ℝ) * (d ^ 4 * w + d ^ 4 + 33 * d ^ 3 * w ^ 2 + 100 * d ^ 3 * w + 67 * d ^ 3) +
      (45 / 97 : ℝ) * (813 * d ^ 2 * w ^ 3 + 4125 * d ^ 2 * w ^ 2 + 6667 * d ^ 2 * w +
        3355 * d ^ 2 +
        4428 * d * w ^ 4 + 31587 * d * w ^ 3 + 82365 * d * w ^ 2 + 92419 * d * w + 37213 * d +
        8991 * w ^ 5 + 82836 * w ^ 4 + 299856 * w ^ 3 + 531744 * w ^ 2 + 460053 * w + 154320) := by
    rw [hm1_eq, hm_eq, hk_eq]
    ring
  have hpos : 0 <
      (90 / 97 : ℝ) * (d ^ 4 * w + d ^ 4 + 33 * d ^ 3 * w ^ 2 + 100 * d ^ 3 * w + 67 * d ^ 3) +
      (45 / 97 : ℝ) * (813 * d ^ 2 * w ^ 3 + 4125 * d ^ 2 * w ^ 2 + 6667 * d ^ 2 * w +
        3355 * d ^ 2 +
        4428 * d * w ^ 4 + 31587 * d * w ^ 3 + 82365 * d * w ^ 2 + 92419 * d * w + 37213 * d +
        8991 * w ^ 5 + 82836 * w ^ 4 + 299856 * w ^ 3 + 531744 * w ^ 2 + 460053 * w + 154320) := by
    positivity
  linarith

/-- Non-strict monotonicity of `c0(m, k)` in `m ≥ 9k` for `k ≥ 2`. -/
lemma c0_anti_m {m₁ m₂ k : ℕ} (hk : 2 ≤ k) (hm₁ : 9 * k ≤ m₁) (hle : m₁ ≤ m₂) :
    c0 m₂ k ≤ c0 m₁ k := by
  induction hle with
  | refl => exact le_refl _
  | @step m hge ih =>
      exact le_trans (le_of_lt (c0_strictAnti_m hk (le_trans hm₁ hge))) ih

/-- Uniform Weak MMS bound for Regime A (`k ≥ 80`, `10k ≤ n ≤ 11k - 1`):
`571 / 1000 ≤ c0 (n - k) k`. -/
theorem c0_ge_571_of_k_ge_80 {n k : ℕ} (hk : 80 ≤ k) (hn1 : 10 * k ≤ n) (hn2 : n ≤ 11 * k - 1) :
    (571 / 1000 : ℝ) ≤ c0 (n - k) k := by
  have hmono : c0 (10 * k - 1) k ≤ c0 (n - k) k :=
    c0_anti_m (by omega) (by omega) (by omega)
  suffices h : (571 / 1000 : ℝ) ≤ c0 (10 * k - 1) k from le_trans h hmono
  have hden := c0_den_pos (m := 10 * k - 1) (k := k) (by omega) (by omega)
  unfold c0
  rw [le_div_iff₀ hden]
  set w : ℝ := (k : ℝ) - 80
  have hw : 0 ≤ w := by
    have : (80 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hk_eq : (k : ℝ) = w + 80 := by ring
  have hm_eq : ((10 * k - 1 : ℕ) : ℝ) = 10 * (w + 80) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 10 * k)]
    push_cast
    linarith
  have hdiff :
      (45 / 97 : ℝ) * ((((10 * k - 1 : ℕ) : ℝ) - k) * (((10 * k - 1 : ℕ) : ℝ) - 2) *
          (((10 * k - 1 : ℕ) : ℝ) - 3)) -
      (571 / 1000 : ℝ) * ((((10 * k - 1 : ℕ) : ℝ) - 1) *
          ((((10 * k - 1 : ℕ) : ℝ) ^ 2 - 3 * k * ((10 * k - 1 : ℕ) : ℝ) +
            3 * k ^ 2 - 2 * ((10 * k - 1 : ℕ) : ℝ) + 3))) =
      (1 / 48500 : ℝ) * (33745 * w ^ 3 + 5963646 * w ^ 2 + 306573431 * w + 3636042402) := by
    rw [hm_eq, hk_eq]
    ring
  have hpos : 0 ≤ (1 / 48500 : ℝ) *
      (33745 * w ^ 3 + 5963646 * w ^ 2 + 306573431 * w + 3636042402) := by
    positivity
  linarith

end MMS10k

end

end Papers.mms_linear_10k
