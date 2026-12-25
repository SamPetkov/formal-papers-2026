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

public import Papers.mms_linear_10k.JohnsonContraction

/-!
# Cantelli Degree Bounds, Down-Up Tail Bounds, and 3-Layer Abel Closure

Sections 3-4 of Module 4: Lemma 7 variance/tail bounds and the 3-layer Abel double-counting closure.
-/

namespace Papers.mms_linear_10k

@[expose] public section

open scoped BigOperators

namespace MMS10k

/-! ## Section 3: Lemma 7 (Cantelli Degree Bound, `vYU` Monotonicity, & Down-Up Tail Bound) -/

/-- Upper bound `v_YU(n, k)` on `Var(Y_U)` with `E = 56 / 25`. -/
noncomputable def vYU (n k : ℕ) : ℝ :=
  (((k : ℝ) - 1) * ((n : ℝ) - 2 * k)) / (((n : ℝ) - k - 1) * ((n : ℝ) - k - 2)) * (56 / 25)

/-- **Strict Monotonicity of `v_YU`:**
`v_YU(n, k)` is strictly decreasing in `n` for all `k ≥ 2` and `n ≥ 10k`. -/
theorem vYU_strictAnti_n {n k : ℕ} (hk : 2 ≤ k) (hn : 10 * k ≤ n) :
    vYU (n + 1) k < vYU n k := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnR : 10 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd1 : 0 < ((n : ℝ) - k - 1) * ((n : ℝ) - k - 2) := by
    have : 0 < (n : ℝ) - k - 1 := by linarith
    have : 0 < (n : ℝ) - k - 2 := by linarith
    positivity
  have hd2 : 0 < (((n + 1 : ℕ) : ℝ) - k - 1) * (((n + 1 : ℕ) : ℝ) - k - 2) := by
    push_cast
    have : 0 < (n : ℝ) + 1 - k - 1 := by linarith
    have : 0 < (n : ℝ) + 1 - k - 2 := by linarith
    positivity
  unfold vYU
  apply mul_lt_mul_of_pos_right _ (by norm_num : (0 : ℝ) < 56 / 25)
  rw [div_lt_div_iff₀ hd2 hd1]
  set w : ℝ := (k : ℝ) - 2
  set d : ℝ := (n : ℝ) - 10 * (k : ℝ)
  have hw : 0 ≤ w := by linarith
  have hd : 0 ≤ d := by linarith
  have hk_eq : (k : ℝ) = w + 2 := by ring
  have hn_eq : (n : ℝ) = 10 * (w + 2) + d := by ring
  have hdiff :
      (((k : ℝ) - 1) * ((n : ℝ) - 2 * k)) *
        ((((n + 1 : ℕ) : ℝ) - k - 1) * (((n + 1 : ℕ) : ℝ) - k - 2)) -
      (((k : ℝ) - 1) * (((n + 1 : ℕ) : ℝ) - 2 * k)) *
        (((n : ℝ) - k - 1) * ((n : ℝ) - k - 2)) =
      63 * w ^ 3 + 16 * w ^ 2 * d + 326 * w ^ 2 + w * d ^ 2 + 49 * w * d + 535 * w +
        d ^ 2 + 33 * d + 272 := by
    push_cast; rw [hn_eq, hk_eq]; ring
  have hpos : 0 < 63 * w ^ 3 + 16 * w ^ 2 * d + 326 * w ^ 2 + w * d ^ 2 + 49 * w * d + 535 * w +
      d ^ 2 + 33 * d + 272 := by positivity
  linarith

/-- Non-strict monotonicity of `v_YU(n, k)` in `n ≥ 10k` for `k ≥ 2`. -/
lemma vYU_anti_n {n₁ n₂ k : ℕ} (hk : 2 ≤ k) (hn₁ : 10 * k ≤ n₁) (hle : n₁ ≤ n₂) :
    vYU n₂ k ≤ vYU n₁ k := by
  induction hle with
  | refl => exact le_refl _
  | @step n hge ih =>
      exact le_trans (le_of_lt (vYU_strictAnti_n hk (le_trans hn₁ hge))) ih

/-- Uniform variance upper bound for Regime A (`k ≥ 80`, `n ≥ 10k`):
`v_YU(n, k) ≤ 5531 / 25000`. -/
theorem vYU_le_5531_of_k_ge_80 {n k : ℕ} (hk : 80 ≤ k) (hn : 10 * k ≤ n) :
    vYU n k ≤ 5531 / 25000 := by
  have hmono : vYU n k ≤ vYU (10 * k) k := vYU_anti_n (by omega) (le_refl _) hn
  suffices h : vYU (10 * k) k ≤ 5531 / 25000 from le_trans hmono h
  have hkR : (80 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden : 0 < (((10 * k : ℕ) : ℝ) - k - 1) * (((10 * k : ℕ) : ℝ) - k - 2) := by
    push_cast
    have : 0 < 10 * (k : ℝ) - k - 1 := by linarith
    have : 0 < 10 * (k : ℝ) - k - 2 := by linarith
    positivity
  unfold vYU
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  set w : ℝ := (k : ℝ) - 80
  have hw : 0 ≤ w := by linarith
  have hk_eq : (k : ℝ) = w + 80 := by ring
  have hdiff :
      (5531 / 25000 : ℝ) * ((((10 * k : ℕ) : ℝ) - k - 1) * (((10 * k : ℕ) : ℝ) - k - 2)) -
      (((k : ℝ) - 1) * (((10 * k : ℕ) : ℝ) - 2 * k)) * (56 / 25) =
      (1 / 25000 : ℝ) * (11 * w ^ 2 + 300423 * w + 23974502) := by
    push_cast; rw [hk_eq]; ring
  have hpos : 0 ≤ (1 / 25000 : ℝ) * (11 * w ^ 2 + 300423 * w + 23974502) := by positivity
  linarith

/-- **Lemma 7(1) (Cantelli Degree Bound):**
In the heavy-positive regime (`|V| = n - 1`, `∑_{i ∈ V} x_i = -1`, `∑_{i ∈ V} x_i^2 ≤ 56 / 25`),
for every `U ∈ V.powersetCard k` with `∑_{i ∈ U} x_i < M := α (n - k - 1)/(k - 1) - 1`,
`deg_{B_-}(U) ≤ (vYU n k / (vYU n k + (1 - α)^2)) · C(n - k - 1, k - 1)`. -/
theorem cantelli_deg_bound {α : Type*} [DecidableEq α]
    {n k : ℕ} (hk : 2 ≤ k) (hn : 10 * k ≤ n)
    {V : Finset α} (hVcard : V.card = n - 1) (x : α → ℝ)
    (hVsum : ∑ i ∈ V, x i = -1) (hVsq : ∑ i ∈ V, (x i) ^ 2 ≤ 56 / 25)
    {al : ℝ} (hal1 : al < 1)
    {U : Finset α} (hU : U ∈ V.powersetCard k)
    (hSU : ∑ i ∈ U, x i < al * (((n : ℝ) - k - 1) / ((k : ℝ) - 1)) - 1) :
    let B_minus := (V.powersetCard (k - 1)).filter (fun T => 1 + ∑ i ∈ T, x i < 0)
    ((B_minus.filter (fun T => Disjoint T U)).card : ℝ) ≤
      (vYU n k / (vYU n k + (1 - al) ^ 2)) * (Nat.choose (n - k - 1) (k - 1) : ℝ) := by
  intro B_minus
  have hU' := Finset.mem_powersetCard.mp hU
  let W := V \ U
  have hWcard : W.card = n - k - 1 := by
    rw [Finset.card_sdiff_of_subset hU'.1, hVcard, hU'.2]; omega
  have hWsum : ∑ i ∈ W, x i = -1 - ∑ i ∈ U, x i := by
    have := Finset.sum_sdiff hU'.1 (f := x)
    linarith
  have hWsq : ∑ i ∈ W, (x i) ^ 2 ≤ 56 / 25 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun _ _ _ => sq_nonneg _)) hVsq
  let Ω := W.powersetCard (k - 1)
  have hΩcard : Ω.card = Nat.choose (n - k - 1) (k - 1) := by
    rw [Finset.card_powersetCard, hWcard]
  have hCpos_nat : 0 < Nat.choose (n - k - 1) (k - 1) := Nat.choose_pos (by omega)
  have hΩne : Ω.Nonempty := Finset.card_pos.mp (by rw [hΩcard]; exact hCpos_nat)
  have hCpos : (0 : ℝ) < (Nat.choose (n - k - 1) (k - 1) : ℝ) := by exact_mod_cast hCpos_nat
  have hWcardR : (W.card : ℝ) = (n : ℝ) - k - 1 := by
    rw [hWcard, Nat.cast_sub (by omega : 1 ≤ n - k), Nat.cast_sub (by omega : k ≤ n), Nat.cast_one]
  have hk1R : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnR : 10 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let Y : Finset α → ℝ := fun T => ∑ i ∈ T, x i
  have hmean : (∑ T ∈ Ω, Y T) / (Ω.card : ℝ) =
      (((k : ℝ) - 1) / ((n : ℝ) - k - 1)) * (-1 - ∑ i ∈ U, x i) := by
    have hm1 := subsetSum_moment_1 W (k - 1) (by omega) x
    rw [hΩcard]
    change (∑ T ∈ W.powersetCard (k - 1), ∑ i ∈ T, x i) / (Nat.choose (n - k - 1) (k - 1) : ℝ) = _
    rw [hm1, hWcard, hWsum, hk1R]
    have hcast : ((n - k - 1 : ℕ) : ℝ) = (n : ℝ) - k - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n - k), Nat.cast_sub (by omega : k ≤ n), Nat.cast_one]
    rw [hcast]
    field_simp [ne_of_gt hCpos]
  have hμ_lb : 1 - al ≤ (∑ T ∈ Ω, Y T) / (Ω.card : ℝ) - (-1) := by
    rw [hmean]
    have hnk1 : 0 < (n : ℝ) - k - 1 := by linarith
    have hk1 : 0 < (k : ℝ) - 1 := by linarith
    have h1 : -al < (((k : ℝ) - 1) / ((n : ℝ) - k - 1)) * (-1 - ∑ i ∈ U, x i) := by
      have hmul := mul_lt_mul_of_pos_left hSU (div_pos hk1 hnk1)
      have hrew : ((k : ℝ) - 1) / ((n : ℝ) - k - 1) *
          (al * (((n : ℝ) - k - 1) / ((k : ℝ) - 1)) - 1) =
          al - ((k : ℝ) - 1) / ((n : ℝ) - k - 1) := by
        field_simp [ne_of_gt hnk1, ne_of_gt hk1]
      rw [hrew] at hmul
      linarith
    linarith
  have hvar_ub :
      (∑ T ∈ Ω, (Y T - (∑ T' ∈ Ω, Y T') / (Ω.card : ℝ)) ^ 2) / (Ω.card : ℝ) ≤ vYU n k := by
    have hv := subsetSum_variance_le W (k - 1) (by omega) (by omega) x
    dsimp only at hv
    have hμ_match : (((k - 1 : ℕ) : ℝ) / (W.card : ℝ)) * ∑ i ∈ W, x i =
        (∑ T' ∈ Ω, Y T') / (Ω.card : ℝ) := by
      rw [hmean, hWcardR, hk1R, hWsum]
    rw [hμ_match] at hv
    have hdiv : (∑ T ∈ Ω, (Y T - (∑ T' ∈ Ω, Y T') / (Ω.card : ℝ)) ^ 2) / (Ω.card : ℝ) ≤
        m2Coeff (n - k - 1) (k - 1) * ∑ i ∈ W, (x i) ^ 2 := by
      have hΩpos : (0 : ℝ) < (Ω.card : ℝ) := by rw [hΩcard]; exact hCpos
      rw [div_le_iff₀ hΩpos]
      conv_rhs => rw [hΩcard]
      rw [hWcard] at hv
      linarith
    have hm2_eq : m2Coeff (n - k - 1) (k - 1) * (56 / 25) = vYU n k := by
      unfold m2Coeff vYU
      have hcast : ((n - k - 1 : ℕ) : ℝ) = (n : ℝ) - k - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n - k), Nat.cast_sub (by omega : k ≤ n), Nat.cast_one]
      rw [hcast, hk1R]
      have hsub : ((n : ℝ) - k - 1) - 1 = (n : ℝ) - k - 2 := by ring
      rw [hsub]
      have h1 : (n : ℝ) - k - 1 ≠ 0 := by linarith
      have h2 : (n : ℝ) - k - 2 ≠ 0 := by linarith
      field_simp [h1, h2]
      ring
    have hm2_nn : 0 ≤ m2Coeff (n - k - 1) (k - 1) := by
      unfold m2Coeff
      have hcast : ((n - k - 1 : ℕ) : ℝ) = (n : ℝ) - k - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n - k), Nat.cast_sub (by omega : k ≤ n), Nat.cast_one]
      rw [hcast, hk1R]
      have hsub : ((n : ℝ) - k - 1) - 1 = (n : ℝ) - k - 2 := by ring
      rw [hsub]
      have : 0 < (n : ℝ) - k - 1 := by linarith
      have : 0 < (n : ℝ) - k - 2 := by linarith
      have : 0 ≤ (n : ℝ) - k - 1 - ((k : ℝ) - 1) := by linarith
      have : 0 < (k : ℝ) - 1 := by linarith
      positivity
    exact le_trans hdiv (by rw [← hm2_eq]; exact mul_le_mul_of_nonneg_left hWsq hm2_nn)
  have hcant := cantelli_lt_bound hΩne Y (-1) (1 - al) (vYU n k) (by linarith) hμ_lb hvar_ub
  -- Identify B_minus.filter (Disjoint · U) with Ω.filter (Y · < -1)
  have hflt_eq : B_minus.filter (fun T => Disjoint T U) = Ω.filter (fun T => Y T < -1) := by
    ext T
    simp only [B_minus, Ω, W, Y, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨⟨hTV, hTc⟩, hsum⟩, hdisj⟩
      refine ⟨⟨?_, hTc⟩, by linarith⟩
      intro a ha
      exact Finset.mem_sdiff.mpr ⟨hTV ha, Finset.disjoint_left.mp hdisj ha⟩
    · rintro ⟨⟨hTW, hTc⟩, hsum⟩
      refine ⟨⟨⟨hTW.trans Finset.sdiff_subset, hTc⟩, by linarith⟩, ?_⟩
      rw [Finset.disjoint_left]
      intro a ha
      exact (Finset.mem_sdiff.mp (hTW ha)).2
  rw [hflt_eq]
  rw [hΩcard, div_le_iff₀ hCpos] at hcant
  exact hcant

/-- **Lemma 7(2a):** If `k * (56 / 25) < M^2`, then `A(M) = ∅`. -/
lemma tail_empty_of_kE_lt_sq {α : Type*}
    {V : Finset α} {k : ℕ} (x : α → ℝ) (hVsq : ∑ i ∈ V, (x i) ^ 2 ≤ 56 / 25)
    {M : ℝ} (hM : 0 < M) (hkE : (k : ℝ) * (56 / 25) < M ^ 2) :
    ((V.powersetCard k).filter (fun U => M ≤ ∑ i ∈ U, x i)).card = 0 := by
  apply Finset.card_eq_zero.mpr
  rw [Finset.filter_eq_empty_iff]
  intro U hU hMU
  have hU' := Finset.mem_powersetCard.mp hU
  have hcs := finset_sq_sum_le_card_mul_sum_sq U x
  rw [hU'.2] at hcs
  have hUsq : ∑ i ∈ U, (x i) ^ 2 ≤ 56 / 25 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hU'.1 (fun _ _ _ => sq_nonneg _)) hVsq
  have hMsq : M ^ 2 ≤ (∑ i ∈ U, x i) ^ 2 := by nlinarith
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

/-- **Lemma 7(2b) (Down-Up Threshold Tail Bound):**
In the heavy-positive regime (`|V| = m = n - 1`, `∑_{i ∈ V} x_i = -1`, `∑_{i ∈ V} x_i^2 ≤ 56 / 25`),
for any `1 ≤ s ≤ k - 1`, `M > 0`, assuming `μ_min > 0`, `p_stay > k / (n - k)`,
and `μ(G_+) < k / (n - k)`:
`|A(M)| ≤ (λ_1 / (p_stay - k / (n - k)))^2 · |G_+|`. -/
private lemma downUp_within_var_ub {α : Type*} [DecidableEq α]
    {n k s : ℕ} (hk : 2 ≤ k) (hn : 10 * k ≤ n) (hs1 : 1 ≤ s) (hsk : s ≤ k - 1)
    {V : Finset α} (hVcard : V.card = n - 1) (x : α → ℝ)
    (hVsum : ∑ i ∈ V, x i = -1) (hVsq : ∑ i ∈ V, (x i) ^ 2 ≤ 56 / 25)
    {U : Finset α} (hUpc : U ∈ V.powersetCard k) :
    let m : ℝ := (n : ℝ) - 1
    let Z : (_ : Finset α) × Finset α → ℝ := fun p => (∑ i ∈ p.1, x i) + (∑ i ∈ p.2, x i)
    let μS : Finset α → ℝ :=
      fun S => ((m - k) / (m - s)) * (∑ i ∈ S, x i) - ((k : ℝ) - s) / (m - s)
    let b2 : ℝ := (((k : ℝ) - s) * (m - k)) / ((m - s) * (m - s - 1))
    let EU : ℝ := ∑ i ∈ U, (x i) ^ 2
    ∑ S ∈ U.powersetCard s, ∑ W' ∈ (V \ S).powersetCard (k - s), (Z ⟨S, W'⟩ - μS S) ^ 2 ≤
      (Nat.choose (n - 1 - s) (k - s) : ℝ) * (Nat.choose k s : ℝ) *
        (b2 * (56 / 25 - ((s : ℝ) / k) * EU)) := by
  intro m Z μS b2 EU
  have hU' := Finset.mem_powersetCard.mp hUpc
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnR : 10 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hskR : (s : ℝ) ≤ (k : ℝ) - 1 := by
    have := (Nat.cast_le (α := ℝ)).mpr hsk
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at this; exact this
  have hms_pos : 0 < m - s := by simp only [m]; linarith
  have hms1_pos : 0 < m - s - 1 := by simp only [m]; linarith
  have hmk_pos : 0 < m - k := by simp only [m]; linarith
  have hks_pos : 0 < (k : ℝ) - s := by linarith
  have hCms_pos : (0 : ℝ) < (Nat.choose (n - 1 - s) (k - s) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k - s ≤ n - 1 - s)
  have hinner : ∀ S ∈ U.powersetCard s,
      ∑ W' ∈ (V \ S).powersetCard (k - s), (Z ⟨S, W'⟩ - μS S) ^ 2 ≤
        (Nat.choose (n - 1 - s) (k - s) : ℝ) * b2 * (56 / 25 - ∑ i ∈ S, (x i) ^ 2) := by
    intro S hS
    have hS' := Finset.mem_powersetCard.mp hS
    have hSV : S ⊆ V := hS'.1.trans hU'.1
    have hVScard : (V \ S).card = n - 1 - s := by
      rw [Finset.card_sdiff_of_subset hSV, hVcard, hS'.2]
    have hVSsum : ∑ i ∈ V \ S, x i = -1 - ∑ i ∈ S, x i := by
      have := Finset.sum_sdiff hSV (f := x); linarith
    have hVSsq : ∑ i ∈ V \ S, (x i) ^ 2 ≤ 56 / 25 - ∑ i ∈ S, (x i) ^ 2 := by
      have := Finset.sum_sdiff hSV (f := fun i => (x i) ^ 2); linarith
    have hcast1 : ((n - 1 - s : ℕ) : ℝ) = m - s := by
      rw [Nat.cast_sub (by omega : s ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hcast2 : ((k - s : ℕ) : ℝ) = (k : ℝ) - s := by
      rw [Nat.cast_sub (by omega : s ≤ k)]
    have hpt : ∀ W' ∈ (V \ S).powersetCard (k - s),
        (Z ⟨S, W'⟩ - μS S) ^ 2 =
        (∑ i ∈ W', x i -
          (((k - s : ℕ) : ℝ) / ((n - 1 - s : ℕ) : ℝ)) * ∑ i ∈ V \ S, x i) ^ 2 := by
      intro W' _
      rw [hVSsum, hcast1, hcast2]
      simp only [Z, μS]
      have hdif : (∑ i ∈ S, x i) + (∑ i ∈ W', x i) -
          ((m - k) / (m - s) * (∑ i ∈ S, x i) - ((k : ℝ) - s) / (m - s)) =
          (∑ i ∈ W', x i) - ((k : ℝ) - s) / (m - s) * (-1 - ∑ i ∈ S, x i) := by
        field_simp [ne_of_gt hms_pos]; ring
      rw [hdif]
    rw [Finset.sum_congr rfl hpt]
    have hvVS := subsetSum_variance_le (V \ S) (k - s) (by omega) (by omega) x
    dsimp only at hvVS
    rw [hVScard] at hvVS
    have hm2_eq : m2Coeff (n - 1 - s) (k - s) = b2 := by
      unfold m2Coeff b2
      rw [hcast1, hcast2]
      have h1 : m - s ≠ 0 := ne_of_gt hms_pos
      have h2 : m - s - 1 ≠ 0 := ne_of_gt hms1_pos
      field_simp [h1, h2]; ring
    rw [hm2_eq] at hvVS
    have hb2_nn : 0 ≤ b2 := by unfold b2; positivity
    exact le_trans hvVS
      (mul_le_mul_of_nonneg_left hVSsq (mul_nonneg (le_of_lt hCms_pos) hb2_nn))
  calc ∑ S ∈ U.powersetCard s, ∑ W' ∈ (V \ S).powersetCard (k - s), (Z ⟨S, W'⟩ - μS S) ^ 2
      ≤ ∑ S ∈ U.powersetCard s,
          (Nat.choose (n - 1 - s) (k - s) : ℝ) * b2 * (56 / 25 - ∑ i ∈ S, (x i) ^ 2) :=
        Finset.sum_le_sum hinner
    _ = (Nat.choose (n - 1 - s) (k - s) : ℝ) * b2 *
          ((Nat.choose k s : ℝ) * (56 / 25) - ((s : ℝ) / k) * (Nat.choose k s : ℝ) * EU) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          Finset.card_powersetCard, hU'.2,
          subsetSum_moment_1 U s (by omega) (fun i => (x i) ^ 2), hU'.2]
    _ = (Nat.choose (n - 1 - s) (k - s) : ℝ) * (Nat.choose k s : ℝ) *
          (b2 * (56 / 25 - ((s : ℝ) / k) * EU)) := by ring

private lemma downUp_filter_eq_upOp_downOp {α : Type*} [DecidableEq α]
    {n k s : ℕ} (hsk : s ≤ k) {V : Finset α} (hVcard : V.card = n - 1) (x : α → ℝ)
    {U : Finset α} (hUpc : U ∈ V.powersetCard k) :
    let G_plus := (V.powersetCard k).filter (fun U' => 0 ≤ ∑ i ∈ U', x i)
    let Ω_U := (U.powersetCard s).sigma (fun S => (V \ S).powersetCard (k - s))
    let Z : (_ : Finset α) × Finset α → ℝ := fun p => (∑ i ∈ p.1, x i) + (∑ i ∈ p.2, x i)
    ((Ω_U.filter (fun p => 0 ≤ Z p)).card : ℝ) / (Ω_U.card : ℝ) =
      upOp s k (downOp V k s (indSet G_plus)) U := by
  intro G_plus Ω_U Z
  have hU' := Finset.mem_powersetCard.mp hUpc
  have hΩcard : Ω_U.card = Nat.choose k s * Nat.choose (n - 1 - s) (k - s) := by
    rw [Finset.card_sigma]
    have hinner : ∀ S ∈ U.powersetCard s, ((V \ S).powersetCard (k - s)).card =
        Nat.choose (n - 1 - s) (k - s) := by
      intro S hS
      have hS' := Finset.mem_powersetCard.mp hS
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (hS'.1.trans hU'.1),
        hVcard, hS'.2]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul,
      Finset.card_powersetCard, hU'.2]
  unfold upOp downOp
  rw [hVcard, ← sum_div_const, div_div, hΩcard, Nat.cast_mul, mul_comm (Nat.choose k s : ℝ)]
  congr 1
  have hcard_eq : (Ω_U.filter (fun p => 0 ≤ Z p)).card =
      ∑ S ∈ U.powersetCard s,
        (((V.powersetCard k).filter (fun U' => S ⊆ U')).filter
          (fun U' => U' ∈ G_plus)).card := by
    rw [Finset.card_filter, Finset.sum_sigma]
    refine Finset.sum_congr rfl (fun S hS => ?_)
    have hS' := Finset.mem_powersetCard.mp hS
    have hSV : S ⊆ V := hS'.1.trans hU'.1
    rw [← Finset.card_filter]
    refine Finset.card_bij (fun W' _ => S ∪ W') ?_ ?_ ?_
    · intro W' hW'
      simp only [Finset.mem_filter, Finset.mem_powersetCard, G_plus, Z] at hW' ⊢
      rcases hW' with ⟨⟨hW'sub, hW'card⟩, hZnn⟩
      have hdisj : Disjoint S W' := by
        rw [Finset.disjoint_right]; intro a ha; exact (Finset.mem_sdiff.mp (hW'sub ha)).2
      have hSUsub : S ∪ W' ⊆ V := Finset.union_subset hSV (hW'sub.trans Finset.sdiff_subset)
      have hSUcard : (S ∪ W').card = k := by
        rw [Finset.card_union_of_disjoint hdisj, hS'.2, hW'card]; omega
      have hSUsum : 0 ≤ ∑ i ∈ S ∪ W', x i := by
        rw [Finset.sum_union hdisj]; exact hZnn
      exact ⟨⟨⟨hSUsub, hSUcard⟩, Finset.subset_union_left⟩, ⟨⟨hSUsub, hSUcard⟩, hSUsum⟩⟩
    · intro W₁ hW₁ W₂ hW₂ hEq
      have h1 : Disjoint S W₁ := by
        rw [Finset.disjoint_right]; intro a ha
        exact (Finset.mem_sdiff.mp
          ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hW₁).1).1 ha)).2
      have h2 : Disjoint S W₂ := by
        rw [Finset.disjoint_right]; intro a ha
        exact (Finset.mem_sdiff.mp
          ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hW₂).1).1 ha)).2
      rw [← Finset.union_sdiff_cancel_left h1, ← Finset.union_sdiff_cancel_left h2, hEq]
    · intro U' hU'
      simp only [Finset.mem_filter, Finset.mem_powersetCard, G_plus] at hU'
      rcases hU' with ⟨⟨⟨hU'V, hU'c⟩, hSU'⟩, ⟨_, hU'sum⟩⟩
      refine ⟨U' \ S, ?_, Finset.union_sdiff_of_subset hSU'⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Z]
      refine ⟨⟨Finset.sdiff_subset_sdiff hU'V (Finset.Subset.refl S), ?_⟩, ?_⟩
      · rw [Finset.card_sdiff_of_subset hSU', hU'c, hS'.2]
      · have hsplit := Finset.sum_sdiff hSU' (f := x)
        linarith
  have hsum_ind : ∑ S ∈ U.powersetCard s,
      ∑ U' ∈ (V.powersetCard k).filter (fun U' => S ⊆ U'), indSet G_plus U' =
      ∑ S ∈ U.powersetCard s,
        ((((V.powersetCard k).filter (fun U' => S ⊆ U')).filter
          (fun U' => U' ∈ G_plus)).card : ℝ) := by
    refine Finset.sum_congr rfl (fun S _ => ?_)
    unfold indSet
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_one]
  rw [hsum_ind, ← Nat.cast_sum, hcard_eq]

private lemma downUp_stay_prob_ge {α : Type*} [DecidableEq α]
    {n k s : ℕ} (hk : 2 ≤ k) (hn : 10 * k ≤ n) (hs1 : 1 ≤ s) (hsk : s ≤ k - 1)
    {V : Finset α} (hVcard : V.card = n - 1) (x : α → ℝ)
    (hVsum : ∑ i ∈ V, x i = -1) (hVsq : ∑ i ∈ V, (x i) ^ 2 ≤ 56 / 25)
    {M : ℝ} {U : Finset α} (hUpc : U ∈ V.powersetCard k) (hSUM : M ≤ ∑ i ∈ U, x i) :
    let m : ℝ := (n : ℝ) - 1
    let G_plus := (V.powersetCard k).filter (fun U' => 0 ≤ ∑ i ∈ U', x i)
    let mu_min : ℝ := ((m - k) / (m - s)) * ((s : ℝ) / k) * M - ((k : ℝ) - s) / (m - s)
    let b1 : ℝ :=
      ((m - k) / (m - s)) ^ 2 * ((s : ℝ) * ((k : ℝ) - s)) / ((k : ℝ) * ((k : ℝ) - 1))
    let b2 : ℝ := (((k : ℝ) - s) * (m - k)) / ((m - s) * (m - s - 1))
    let v_up : ℝ := max b2 (b1 + (1 - (s : ℝ) / k) * b2) * (56 / 25)
    let p_stay : ℝ := mu_min ^ 2 / (mu_min ^ 2 + v_up)
    0 < mu_min → p_stay ≤ upOp s k (downOp V k s (indSet G_plus)) U := by
  intro m G_plus mu_min b1 b2 v_up p_stay hmu_pos
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnR : 10 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs1R : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
  have hskR : (s : ℝ) ≤ (k : ℝ) - 1 := by
    have := (Nat.cast_le (α := ℝ)).mpr hsk
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at this; exact this
  have hms_pos : 0 < m - s := by simp only [m]; linarith
  have hmk_pos : 0 < m - k := by simp only [m]; linarith
  have hU' := Finset.mem_powersetCard.mp hUpc
  let Ω_U := (U.powersetCard s).sigma (fun S => (V \ S).powersetCard (k - s))
  have hCks_pos : (0 : ℝ) < (Nat.choose k s : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : s ≤ k)
  have hCms_pos : (0 : ℝ) < (Nat.choose (n - 1 - s) (k - s) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k - s ≤ n - 1 - s)
  have hΩcard : Ω_U.card = Nat.choose k s * Nat.choose (n - 1 - s) (k - s) := by
    rw [Finset.card_sigma]
    have hinner : ∀ S ∈ U.powersetCard s, ((V \ S).powersetCard (k - s)).card =
        Nat.choose (n - 1 - s) (k - s) := by
      intro S hS
      have hS' := Finset.mem_powersetCard.mp hS
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (hS'.1.trans hU'.1),
        hVcard, hS'.2]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul,
      Finset.card_powersetCard, hU'.2]
  have hΩne : Ω_U.Nonempty := Finset.card_pos.mp <| by
    rw [hΩcard]; exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  let Z : (_ : Finset α) × Finset α → ℝ := fun p => (∑ i ∈ p.1, x i) + (∑ i ∈ p.2, x i)
  let μS : Finset α → ℝ :=
    fun S => ((m - k) / (m - s)) * (∑ i ∈ S, x i) - ((k : ℝ) - s) / (m - s)
  have hcond_mean : ∀ S ∈ U.powersetCard s,
      ∑ W' ∈ (V \ S).powersetCard (k - s), Z ⟨S, W'⟩ =
        (Nat.choose (n - 1 - s) (k - s) : ℝ) * μS S := by
    intro S hS
    have hS' := Finset.mem_powersetCard.mp hS
    have hSV : S ⊆ V := hS'.1.trans hU'.1
    have hVScard : (V \ S).card = n - 1 - s := by
      rw [Finset.card_sdiff_of_subset hSV, hVcard, hS'.2]
    have hVSsum : ∑ i ∈ V \ S, x i = -1 - ∑ i ∈ S, x i := by
      have := Finset.sum_sdiff hSV (f := x); linarith
    simp only [Z, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_powersetCard, hVScard]
    rw [subsetSum_moment_1 (V \ S) (k - s) (by omega) x, hVScard, hVSsum]
    have hcast1 : ((n - 1 - s : ℕ) : ℝ) = m - s := by
      rw [Nat.cast_sub (by omega : s ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hcast2 : ((k - s : ℕ) : ℝ) = (k : ℝ) - s := by
      rw [Nat.cast_sub (by omega : s ≤ k)]
    rw [hcast1, hcast2]
    simp only [μS]
    field_simp [ne_of_gt hms_pos]
    ring
  let μU : ℝ := ((m - k) / (m - s)) * ((s : ℝ) / k) * (∑ i ∈ U, x i) - ((k : ℝ) - s) / (m - s)
  have hmean_U : (∑ p ∈ Ω_U, Z p) / (Ω_U.card : ℝ) = μU := by
    rw [Finset.sum_sigma, Finset.sum_congr rfl hcond_mean, ← Finset.mul_sum, hΩcard, Nat.cast_mul]
    have hsum_μS : ∑ S ∈ U.powersetCard s, μS S = (Nat.choose k s : ℝ) * μU := by
      simp only [μS, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
        Finset.card_powersetCard, hU'.2]
      rw [subsetSum_moment_1 U s (by omega) x, hU'.2]
      simp only [μU]; ring
    rw [hsum_μS]
    field_simp [ne_of_gt hCks_pos, ne_of_gt hCms_pos]
  have hμU_ge : mu_min ≤ μU := by
    simp only [mu_min, μU]
    have hfac : 0 ≤ ((m - k) / (m - s)) * ((s : ℝ) / k) := by positivity
    nlinarith
  have hμU_pos : 0 < (∑ p ∈ Ω_U, Z p) / (Ω_U.card : ℝ) := by rw [hmean_U]; linarith
  have hLTV : ∑ p ∈ Ω_U, (Z p - μU) ^ 2 =
      (∑ S ∈ U.powersetCard s, ∑ W' ∈ (V \ S).powersetCard (k - s), (Z ⟨S, W'⟩ - μS S) ^ 2) +
      (Nat.choose (n - 1 - s) (k - s) : ℝ) * ∑ S ∈ U.powersetCard s, (μS S - μU) ^ 2 := by
    rw [Finset.sum_sigma, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun S hS => ?_)
    have hS' := Finset.mem_powersetCard.mp hS
    have hVScard : (V \ S).card = n - 1 - s := by
      rw [Finset.card_sdiff_of_subset (hS'.1.trans hU'.1), hVcard, hS'.2]
    have hpt : ∀ W' ∈ (V \ S).powersetCard (k - s),
        (Z ⟨S, W'⟩ - μU) ^ 2 = (Z ⟨S, W'⟩ - μS S) ^ 2 +
          2 * (μS S - μU) * (Z ⟨S, W'⟩ - μS S) + (μS S - μU) ^ 2 := fun _ _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_sub_distrib, hcond_mean S hS, Finset.sum_const, nsmul_eq_mul,
      Finset.card_powersetCard, hVScard, sub_self, mul_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, Finset.card_powersetCard, hVScard]
  let EU : ℝ := ∑ i ∈ U, (x i) ^ 2
  have hEU_nn : 0 ≤ EU := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hEU_le : EU ≤ 56 / 25 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hU'.1 (fun _ _ _ => sq_nonneg _)) hVsq
  have hterm2 : ∑ S ∈ U.powersetCard s, (μS S - μU) ^ 2 ≤ (Nat.choose k s : ℝ) * (b1 * EU) := by
    have hpt : ∀ S ∈ U.powersetCard s, (μS S - μU) ^ 2 =
        ((m - k) / (m - s)) ^ 2 * (∑ i ∈ S, x i - ((s : ℝ) / (k : ℝ)) * ∑ i ∈ U, x i) ^ 2 := by
      intro S _; simp only [μS, μU]; ring
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
    have hvU := subsetSum_variance_le U s (by omega) (by omega) x
    dsimp only at hvU
    rw [hU'.2] at hvU
    have hm2_eq : ((m - k) / (m - s)) ^ 2 * m2Coeff k s = b1 := by
      unfold m2Coeff b1; ring
    calc ((m - k) / (m - s)) ^ 2 *
            ∑ S ∈ U.powersetCard s, (∑ i ∈ S, x i - ((s : ℝ) / (k : ℝ)) * ∑ i ∈ U, x i) ^ 2
        ≤ ((m - k) / (m - s)) ^ 2 * ((Nat.choose k s : ℝ) * m2Coeff k s * EU) :=
          mul_le_mul_of_nonneg_left hvU (sq_nonneg _)
      _ = (Nat.choose k s : ℝ) * (b1 * EU) := by rw [← hm2_eq]; ring
  have hterm1 := downUp_within_var_ub hk hn hs1 hsk hVcard x hVsum hVsq hUpc
  dsimp only at hterm1
  have hvar_ub :
      (∑ p ∈ Ω_U, (Z p - (∑ p' ∈ Ω_U, Z p') / (Ω_U.card : ℝ)) ^ 2) / (Ω_U.card : ℝ) ≤ v_up := by
    rw [hmean_U, hLTV, hΩcard, Nat.cast_mul, div_le_iff₀ (mul_pos hCks_pos hCms_pos)]
    have haff : b1 * EU + b2 * (56 / 25 - ((s : ℝ) / k) * EU) ≤ v_up := by
      simp only [v_up]
      set t : ℝ := EU / (56 / 25)
      have ht0 : 0 ≤ t := div_nonneg hEU_nn (by norm_num)
      have ht1 : t ≤ 1 := (div_le_one (by norm_num)).mpr hEU_le
      have hEU_eq : EU = t * (56 / 25) := by simp only [t]; ring
      have hrew : b1 * EU + b2 * (56 / 25 - ((s : ℝ) / k) * EU) =
          ((1 - t) * b2 + t * (b1 + (1 - (s : ℝ) / k) * b2)) * (56 / 25) := by
        rw [hEU_eq]; ring
      rw [hrew]
      have hm1 : b2 ≤ max b2 (b1 + (1 - (s : ℝ) / k) * b2) := le_max_left _ _
      have hm2 : b1 + (1 - (s : ℝ) / k) * b2 ≤
          max b2 (b1 + (1 - (s : ℝ) / k) * b2) := le_max_right _ _
      have h1t : 0 ≤ 1 - t := by linarith
      have hbound : (1 - t) * b2 + t * (b1 + (1 - (s : ℝ) / k) * b2) ≤
          (1 - t) * max b2 (b1 + (1 - (s : ℝ) / k) * b2) +
          t * max b2 (b1 + (1 - (s : ℝ) / k) * b2) :=
        add_le_add (mul_le_mul_of_nonneg_left hm1 h1t) (mul_le_mul_of_nonneg_left hm2 ht0)
      have hbound2 : (1 - t) * b2 + t * (b1 + (1 - (s : ℝ) / k) * b2) ≤
          max b2 (b1 + (1 - (s : ℝ) / k) * b2) := by linarith
      exact mul_le_mul_of_nonneg_right hbound2 (by norm_num)
    have htot :
        (∑ S ∈ U.powersetCard s, ∑ W' ∈ (V \ S).powersetCard (k - s), (Z ⟨S, W'⟩ - μS S) ^ 2) +
        (Nat.choose (n - 1 - s) (k - s) : ℝ) * ∑ S ∈ U.powersetCard s, (μS S - μU) ^ 2 ≤
        (Nat.choose k s : ℝ) * (Nat.choose (n - 1 - s) (k - s) : ℝ) *
          (b1 * EU + b2 * (56 / 25 - ((s : ℝ) / k) * EU)) := by
      have h2 := mul_le_mul_of_nonneg_left hterm2 (le_of_lt hCms_pos)
      linarith
    calc _ ≤ (Nat.choose k s : ℝ) * (Nat.choose (n - 1 - s) (k - s) : ℝ) *
            (b1 * EU + b2 * (56 / 25 - ((s : ℝ) / k) * EU)) := htot
      _ ≤ (Nat.choose k s : ℝ) * (Nat.choose (n - 1 - s) (k - s) : ℝ) * v_up :=
          mul_le_mul_of_nonneg_left haff (mul_nonneg (le_of_lt hCks_pos) (le_of_lt hCms_pos))
      _ = v_up * ((Nat.choose k s : ℝ) * (Nat.choose (n - 1 - s) (k - s) : ℝ)) := mul_comm _ _
  have hcant := cantelli_nonneg hΩne Z hμU_pos
  dsimp only at hcant
  have hv_nn :
      0 ≤ (∑ p ∈ Ω_U, (Z p - (∑ p' ∈ Ω_U, Z p') / (Ω_U.card : ℝ)) ^ 2) / (Ω_U.card : ℝ) :=
    div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
  have hp_le : p_stay ≤ ((Ω_U.filter (fun p => 0 ≤ Z p)).card : ℝ) / (Ω_U.card : ℝ) := by
    have hμ_ge' : mu_min ≤ (∑ p ∈ Ω_U, Z p) / (Ω_U.card : ℝ) := by rw [hmean_U]; exact hμU_ge
    exact le_trans (cantelli_lower_mono hmu_pos hμ_ge' hv_nn hvar_ub) hcant
  rw [← downUp_filter_eq_upOp_downOp (by omega : s ≤ k) hVcard x hUpc]
  exact hp_le

theorem downUp_tail_bound {α : Type*}
    {n k s : ℕ} (hk : 2 ≤ k) (hn : 10 * k ≤ n) (hs1 : 1 ≤ s) (hsk : s ≤ k - 1)
    {V : Finset α} (hVcard : V.card = n - 1) (x : α → ℝ)
    (hVsum : ∑ i ∈ V, x i = -1) (hVsq : ∑ i ∈ V, (x i) ^ 2 ≤ 56 / 25)
    {M : ℝ} (_hM : 0 < M) :
    let m : ℝ := (n : ℝ) - 1
    let G_plus := (V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)
    let A_M := G_plus.filter (fun U => M ≤ ∑ i ∈ U, x i)
    let mu_min : ℝ := ((m - k) / (m - s)) * ((s : ℝ) / k) * M - ((k : ℝ) - s) / (m - s)
    let b1 : ℝ :=
      ((m - k) / (m - s)) ^ 2 * ((s : ℝ) * ((k : ℝ) - s)) / ((k : ℝ) * ((k : ℝ) - 1))
    let b2 : ℝ := (((k : ℝ) - s) * (m - k)) / ((m - s) * (m - s - 1))
    let v_up : ℝ := max b2 (b1 + (1 - (s : ℝ) / k) * b2) * (56 / 25)
    let p_stay : ℝ := mu_min ^ 2 / (mu_min ^ 2 + v_up)
    let lam1 : ℝ := ((s : ℝ) * (m - k)) / ((k : ℝ) * (m - s))
    0 < mu_min →
    (k : ℝ) / ((n : ℝ) - k) < p_stay →
    (G_plus.card : ℝ) / (Nat.choose (n - 1) k : ℝ) < (k : ℝ) / ((n : ℝ) - k) →
    (A_M.card : ℝ) ≤ (lam1 / (p_stay - (k : ℝ) / ((n : ℝ) - k))) ^ 2 * (G_plus.card : ℝ) := by
  classical
  intro m G_plus A_M mu_min b1 b2 v_up p_stay lam1 hmu_pos hp_gt hmuG_lt
  by_cases hA_empty : A_M.card = 0
  · rw [hA_empty, Nat.cast_zero]
    exact mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hCk_pos : (0 : ℝ) < (Nat.choose (n - 1) k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ n - 1)
  have hA_sub_G : A_M ⊆ G_plus := Finset.filter_subset _ _
  have hG_sub_V : G_plus ⊆ V.powersetCard k := Finset.filter_subset _ _
  have hA_sub_V : A_M ⊆ V.powersetCard k := hA_sub_G.trans hG_sub_V
  have hstay : ∀ U ∈ A_M, p_stay ≤ upOp s k (downOp V k s (indSet G_plus)) U := by
    intro U hU
    have hUG : U ∈ G_plus := (Finset.mem_filter.mp hU).1
    have hSUM : M ≤ ∑ i ∈ U, x i := (Finset.mem_filter.mp hU).2
    have hUpc : U ∈ V.powersetCard k := (Finset.mem_filter.mp hUG).1
    exact downUp_stay_prob_ge hk hn hs1 hsk hVcard x hVsum hVsq hUpc hSUM hmu_pos
  let μA : ℝ := (A_M.card : ℝ) / (Nat.choose (n - 1) k : ℝ)
  let μG : ℝ := (G_plus.card : ℝ) / (Nat.choose (n - 1) k : ℝ)
  have hμA_pos : 0 < μA := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA_empty)) hCk_pos
  have hG_pos_nat : 0 < G_plus.card :=
    lt_of_lt_of_le (Nat.pos_of_ne_zero hA_empty) (Finset.card_le_card hA_sub_G)
  have hμG_pos : 0 < μG := div_pos (Nat.cast_pos.mpr hG_pos_nat) hCk_pos
  have hlo : μA * p_stay ≤ innerJ V k (indSet A_M) (upOp s k (downOp V k s (indSet G_plus))) := by
    unfold innerJ
    rw [hVcard]
    simp only [μA]
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (le_of_lt hCk_pos)
    have hsum_A : (A_M.card : ℝ) * p_stay = ∑ _U ∈ A_M, p_stay := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsum_A]
    have hle1 : ∑ _U ∈ A_M, p_stay ≤ ∑ U ∈ A_M, upOp s k (downOp V k s (indSet G_plus)) U :=
      Finset.sum_le_sum hstay
    have heq2 : ∑ U ∈ A_M, upOp s k (downOp V k s (indSet G_plus)) U =
        ∑ U ∈ V.powersetCard k, indSet A_M U * upOp s k (downOp V k s (indSet G_plus)) U := by
      rw [← Finset.sum_subset hA_sub_V (fun U _ hnot => by simp [indSet, hnot])]
      refine Finset.sum_congr rfl (fun U hU => by simp [indSet, hU])
    rw [heq2] at hle1
    exact hle1
  have hem := expander_mixing_downUp V hs1 (by omega) (by rw [hVcard]; omega) hA_sub_V hG_sub_V
  dsimp only at hem
  rw [hVcard] at hem
  have hlam_eq :
      ((s : ℝ) * (((n - 1 : ℕ) : ℝ) - k)) / ((k : ℝ) * (((n - 1 : ℕ) : ℝ) - s)) = lam1 := by
    have hcast : ((n - 1 : ℕ) : ℝ) = m := by rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hcast]
  rw [hlam_eq] at hem
  have hcomb : μA * p_stay ≤ μA * μG + lam1 * Real.sqrt (μA * μG) := le_trans hlo hem
  have hgap_pos : 0 < p_stay - (k : ℝ) / ((n : ℝ) - k) := by linarith
  have hgap_le : μA * (p_stay - (k : ℝ) / ((n : ℝ) - k)) ≤ lam1 * Real.sqrt (μA * μG) := by
    have hmu_prod : μA * μG ≤ μA * ((k : ℝ) / ((n : ℝ) - k)) :=
      mul_le_mul_of_nonneg_left (le_of_lt hmuG_lt) (le_of_lt hμA_pos)
    linarith
  have hsq : (μA * (p_stay - (k : ℝ) / ((n : ℝ) - k))) ^ 2 ≤ (lam1 * Real.sqrt (μA * μG)) ^ 2 := by
    have h1 : 0 ≤ μA * (p_stay - (k : ℝ) / ((n : ℝ) - k)) :=
      mul_nonneg (le_of_lt hμA_pos) (le_of_lt hgap_pos)
    rw [sq, sq]
    exact mul_le_mul hgap_le hgap_le h1 (le_trans h1 hgap_le)
  rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt hμA_pos) (le_of_lt hμG_pos))] at hsq
  have hμ_ratio : μA ≤ (lam1 / (p_stay - (k : ℝ) / ((n : ℝ) - k))) ^ 2 * μG := by
    have hden_pos : 0 < (p_stay - (k : ℝ) / ((n : ℝ) - k)) ^ 2 := sq_pos_of_pos hgap_pos
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    have hrew : μA * (μA * (p_stay - (k : ℝ) / ((n : ℝ) - k)) ^ 2) ≤
        μA * (lam1 ^ 2 * μG) := by linarith
    exact le_of_mul_le_mul_left hrew hμA_pos
  simp only [μA, μG] at hμ_ratio
  have hmul := mul_le_mul_of_nonneg_right hμ_ratio (le_of_lt hCk_pos)
  rwa [div_mul_cancel₀ _ (ne_of_gt hCk_pos), mul_div_assoc',
    div_mul_cancel₀ _ (ne_of_gt hCk_pos)] at hmul

/-! ## Section 4: 3-Layer Abel Double-Counting Closure -/

/-- **3-Layer Abel Summation Closure:**
In the heavy-positive regime (`|V| = n - 1`, `∑_{i ∈ V} x_i = -1`, `y i0 = 1`),
given monotonic degree bounds `0 ≤ d1 ≤ d2 ≤ d3 ≤ 1`, tail bounds `|A(Mj)| ≤ ej · |G_+|`,
a Weak MMS lower bound `c0_lb ≤ c0(n - k, k)`, and
`d1 + (d2 - d1)*e1 + (d3 - d2)*e2 + (1 - d3)*e3 < c0_lb`,
concludes `|B_-| ≤ |G_+|`. -/
theorem abel_three_layer_closure {α : Type*} [DecidableEq α]
    {n k : ℕ} (hk : 2 ≤ k) (hn : 10 * k ≤ n)
    {V : Finset α} (hVcard : V.card = n - 1) (x : α → ℝ)
    (hVsum : ∑ i ∈ V, x i = -1)
    {M1 M2 M3 d1 d2 d3 e1 e2 e3 c0_lb : ℝ}
    (hM12 : M1 ≤ M2) (hM23 : M2 ≤ M3)
    (hd12 : d1 ≤ d2) (hd23 : d2 ≤ d3) (hd31 : d3 ≤ 1)
    (hc0_pos : 0 < c0_lb)
    (hc0_le : c0_lb ≤ c0 (n - k) k)
    (hdeg1 : ∀ U ∈ (V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i),
      ∑ i ∈ U, x i < M1 →
      (((V.powersetCard (k - 1)).filter (fun T => 1 + ∑ i ∈ T, x i < 0)).filter
        (fun T => Disjoint T U)).card ≤ d1 * (Nat.choose (n - k - 1) (k - 1) : ℝ))
    (hdeg2 : ∀ U ∈ (V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i),
      ∑ i ∈ U, x i < M2 →
      (((V.powersetCard (k - 1)).filter (fun T => 1 + ∑ i ∈ T, x i < 0)).filter
        (fun T => Disjoint T U)).card ≤ d2 * (Nat.choose (n - k - 1) (k - 1) : ℝ))
    (hdeg3 : ∀ U ∈ (V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i),
      ∑ i ∈ U, x i < M3 →
      (((V.powersetCard (k - 1)).filter (fun T => 1 + ∑ i ∈ T, x i < 0)).filter
        (fun T => Disjoint T U)).card ≤ d3 * (Nat.choose (n - k - 1) (k - 1) : ℝ))
    (htail1 : ((((V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)).filter
        (fun U => M1 ≤ ∑ i ∈ U, x i)).card : ℝ) ≤
      e1 * (((V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)).card : ℝ))
    (htail2 : ((((V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)).filter
        (fun U => M2 ≤ ∑ i ∈ U, x i)).card : ℝ) ≤
      e2 * (((V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)).card : ℝ))
    (htail3 : ((((V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)).filter
        (fun U => M3 ≤ ∑ i ∈ U, x i)).card : ℝ) ≤
      e3 * (((V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)).card : ℝ))
    (hmargin : d1 + (d2 - d1) * e1 + (d3 - d2) * e2 + (1 - d3) * e3 < c0_lb) :
    ((V.powersetCard (k - 1)).filter (fun T => 1 + ∑ i ∈ T, x i < 0)).card ≤
    ((V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)).card := by
  let B_minus := (V.powersetCard (k - 1)).filter (fun T => 1 + ∑ i ∈ T, x i < 0)
  let G_plus := (V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)
  change B_minus.card ≤ G_plus.card
  by_cases hB0 : B_minus.card = 0
  · omega
  let P := (B_minus ×ˢ G_plus).filter (fun p => Disjoint p.1 p.2)
  let C : ℝ := (Nat.choose (n - k - 1) (k - 1) : ℝ)
  have hC_pos : 0 < C := by
    change (0 : ℝ) < (Nat.choose (n - k - 1) (k - 1) : ℝ)
    exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ n - k - 1)
  -- Lower bound on |P| via Weak MMS (Lemma 4)
  have hP_lo : c0_lb * (B_minus.card : ℝ) * C ≤ (P.card : ℝ) := by
    rw [disjoint_pairs_card_eq_sum_left, Nat.cast_sum]
    have hrow : ∀ T ∈ B_minus, c0_lb * C ≤ ((G_plus.filter (fun U => Disjoint T U)).card : ℝ) := by
      intro T hT
      have hT' := Finset.mem_filter.mp hT
      have hTpc := Finset.mem_powersetCard.mp hT'.1
      let W := V \ T
      have hWcard : W.card = n - k := by
        rw [Finset.card_sdiff_of_subset hTpc.1, hVcard, hTpc.2]; omega
      have hWsum : 0 ≤ ∑ i ∈ W, x i := by
        have hsplit := Finset.sum_sdiff hTpc.1 (f := x)
        linarith [hT'.2]
      have hwm := weak_mms_finset W k (by omega) (by omega) x hWsum
      rw [hWcard] at hwm
      have hsub : ((W.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)) ⊆
          G_plus.filter (fun U => Disjoint T U) := by
        intro U hU
        simp only [G_plus, W, Finset.mem_filter, Finset.mem_powersetCard] at hU ⊢
        rcases hU with ⟨⟨hUsub, hUcard⟩, hUsum⟩
        refine ⟨⟨⟨hUsub.trans Finset.sdiff_subset, hUcard⟩, hUsum⟩, ?_⟩
        rw [Finset.disjoint_right]
        intro a haU haT
        exact (Finset.mem_sdiff.mp (hUsub haU)).2 haT
      have hcard_le : (nonnegSubsetCountOn W k x : ℝ) ≤
          ((G_plus.filter (fun U => Disjoint T U)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      exact le_trans (mul_le_mul_of_nonneg_right hc0_le (le_of_lt hC_pos)) (le_trans hwm hcard_le)
    calc c0_lb * (B_minus.card : ℝ) * C
        = ∑ _T ∈ B_minus, (c0_lb * C) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ T ∈ B_minus, ((G_plus.filter (fun U => Disjoint T U)).card : ℝ) :=
          Finset.sum_le_sum hrow
  -- Upper bound on |P| via 3-layer Abel summation
  let A1 := G_plus.filter (fun U => M1 ≤ ∑ i ∈ U, x i)
  let A2 := G_plus.filter (fun U => M2 ≤ ∑ i ∈ U, x i)
  let A3 := G_plus.filter (fun U => M3 ≤ ∑ i ∈ U, x i)
  have hP_hi : (P.card : ℝ) ≤
      (d1 + (d2 - d1) * e1 + (d3 - d2) * e2 + (1 - d3) * e3) * (G_plus.card : ℝ) * C := by
    rw [disjoint_pairs_card_eq_sum_right, Nat.cast_sum]
    have hpt : ∀ U ∈ G_plus, ((B_minus.filter (fun T => Disjoint T U)).card : ℝ) ≤
        (d1 + (if U ∈ A1 then d2 - d1 else 0) + (if U ∈ A2 then d3 - d2 else 0) +
          (if U ∈ A3 then 1 - d3 else 0)) * C := by
      intro U hU
      by_cases h1 : ∑ i ∈ U, x i < M1
      · have hn1 : U ∉ A1 := by simp only [A1, Finset.mem_filter]; intro ⟨_, h⟩; linarith
        have hn2 : U ∉ A2 := by simp only [A2, Finset.mem_filter]; intro ⟨_, h⟩; linarith
        have hn3 : U ∉ A3 := by simp only [A3, Finset.mem_filter]; intro ⟨_, h⟩; linarith
        simp only [hn1, hn2, hn3, ↓reduceIte, add_zero]
        exact hdeg1 U hU h1
      · push Not at h1
        have hm1 : U ∈ A1 := Finset.mem_filter.mpr ⟨hU, h1⟩
        by_cases h2 : ∑ i ∈ U, x i < M2
        · have hn2 : U ∉ A2 := by simp only [A2, Finset.mem_filter]; intro ⟨_, h⟩; linarith
          have hn3 : U ∉ A3 := by simp only [A3, Finset.mem_filter]; intro ⟨_, h⟩; linarith
          simp only [hm1, hn2, hn3, ↓reduceIte, add_zero]
          have hrew : d1 + (d2 - d1) = d2 := by ring
          rw [hrew]; exact hdeg2 U hU h2
        · push Not at h2
          have hm2 : U ∈ A2 := Finset.mem_filter.mpr ⟨hU, h2⟩
          by_cases h3 : ∑ i ∈ U, x i < M3
          · have hn3 : U ∉ A3 := by simp only [A3, Finset.mem_filter]; intro ⟨_, h⟩; linarith
            simp only [hm1, hm2, hn3, ↓reduceIte, add_zero]
            have hrew : d1 + (d2 - d1) + (d3 - d2) = d3 := by ring
            rw [hrew]; exact hdeg3 U hU h3
          · push Not at h3
            have hm3 : U ∈ A3 := Finset.mem_filter.mpr ⟨hU, h3⟩
            simp only [hm1, hm2, hm3, ↓reduceIte]
            have hrew : d1 + (d2 - d1) + (d3 - d2) + (1 - d3) = 1 := by ring
            rw [hrew, one_mul]
            have htriv := card_disjoint_sub_le_choose
              (V := V) (k := k) (B := B_minus) (Finset.filter_subset _ _)
              (Finset.mem_filter.mp hU).1
            have heq : V.card - k = n - k - 1 := by omega
            rw [heq] at htriv
            change _ ≤ (Nat.choose (n - k - 1) (k - 1) : ℝ)
            exact_mod_cast htriv
    have hsum_ite_sub : ∀ (A : Finset (Finset α)) (c : ℝ), A ⊆ G_plus →
        ∑ U ∈ G_plus, (if U ∈ A then c else 0) = (A.card : ℝ) * c := fun A c hAG => by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hflt : G_plus.filter (fun U => U ∈ A) = A := by
        ext U; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hAG h, h⟩⟩
      rw [hflt]
    calc ∑ U ∈ G_plus, ((B_minus.filter (fun T => Disjoint T U)).card : ℝ)
        ≤ ∑ U ∈ G_plus, (d1 + (if U ∈ A1 then d2 - d1 else 0) +
            (if U ∈ A2 then d3 - d2 else 0) + (if U ∈ A3 then 1 - d3 else 0)) * C :=
          Finset.sum_le_sum hpt
      _ = (d1 * (G_plus.card : ℝ) + (d2 - d1) * (A1.card : ℝ) +
            (d3 - d2) * (A2.card : ℝ) + (1 - d3) * (A3.card : ℝ)) * C := by
          rw [← Finset.sum_mul]
          congr 1
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            hsum_ite_sub A1 (d2 - d1) (Finset.filter_subset _ _),
            hsum_ite_sub A2 (d3 - d2) (Finset.filter_subset _ _),
            hsum_ite_sub A3 (1 - d3) (Finset.filter_subset _ _)]
          ring
      _ ≤ (d1 + (d2 - d1) * e1 + (d3 - d2) * e2 + (1 - d3) * e3) * (G_plus.card : ℝ) * C := by
          apply mul_le_mul_of_nonneg_right _ (le_of_lt hC_pos)
          have h1 : 0 ≤ d2 - d1 := by linarith
          have h2 : 0 ≤ d3 - d2 := by linarith
          have h3 : 0 ≤ 1 - d3 := by linarith
          nlinarith
  have hcomb : c0_lb * (B_minus.card : ℝ) * C ≤
      (d1 + (d2 - d1) * e1 + (d3 - d2) * e2 + (1 - d3) * e3) * (G_plus.card : ℝ) * C :=
    le_trans hP_lo hP_hi
  have hcancel : c0_lb * (B_minus.card : ℝ) ≤
      (d1 + (d2 - d1) * e1 + (d3 - d2) * e2 + (1 - d3) * e3) * (G_plus.card : ℝ) :=
    le_of_mul_le_mul_right hcomb hC_pos
  have hreal : (B_minus.card : ℝ) ≤ (G_plus.card : ℝ) := by
    have hG_nn : (0 : ℝ) ≤ (G_plus.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  exact_mod_cast hreal

end MMS10k

end

end Papers.mms_linear_10k
