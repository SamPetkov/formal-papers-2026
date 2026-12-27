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

public import Papers.adaptive_minimax_testing.Part09

/-!
# Two-Sided Non-Asymptotic Kraft Duality and Adaptive Minimax Testing over Noncompact and
Anisotropic Sobolev Classes (Part 10)

Part 10 of 19 of the Lean 4 formalization of Hexagon `2612.01046v1`.
-/

namespace Papers.adaptive_minimax_testing

@[expose] public section

open scoped BigOperators ENNReal Topology
open Filter Set Finset
namespace SolveAll.AdaptiveMinimaxNonparametricTesting
section KraftAndNonAdaptive

/-- **Lemma L6 / Theorem 1 (Uniform Non-Adaptive Minimax Exactness for All `s > 0` and All `n L² >
0`):**
For ANY non-decreasing `a : ℕ → ℝ` with `a 0 = 1` and `a j → ∞`, ANY `n > 0, L > 0, s > 0`, and `α
+ β < 1`:
1. If `n L² < √(2 δ)`, then `minimaxRadius = L` identically.
2. Universally (with zero dependence on `s, d, L, n, a`):
   `cLow(α, β) * nonAdaptProxy n L a s ≤ (minimaxRadius)² ≤ cUp(α, β) * nonAdaptProxy n L a s`. -/
theorem nonAdaptive_minimax_exact {n L α β s : ℝ} (hn : 0 < n) (hL : 0 < L)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hαβ : α + β < 1) (hs : 0 < s)
    {a : ℕ → ℝ} (ha0 : a 0 = 1) (hamono : Monotone a) (hatop : Tendsto a atTop atTop) :
    (n * L ^ 2 < Real.sqrt (2 * leCamDelta α β) →
      minimaxRadius n L α β (fun j => rpow (a j) s) = L) ∧
    (cLow α β * nonAdaptProxy n L a s ≤ (minimaxRadius n L α β (fun j => rpow (a j) s)) ^ 2 ∧
      (minimaxRadius n L α β (fun j => rpow (a j) s)) ^ 2 ≤ cUp α β * nonAdaptProxy n L a s) := by
  have ha1 : ∀ j, 1 ≤ a j := fun j => ha0 ▸ hamono (Nat.zero_le j)
  have ha_pos : ∀ j, 0 < a j := fun j => lt_of_lt_of_le zero_lt_one (ha1 j)
  have hw1 : ∀ j, 1 ≤ rpow (a j) s := fun j => by
    rw [← one_rpow s]; exact rpow_le_rpow zero_lt_one (ha1 j) hs.le
  have hδ : 0 < leCamDelta α β := leCamDelta_pos hαβ
  have hcUp1 : 1 < cUp α β := one_lt_cUp hα0 hα1 hβ0 hβ1
  -- Part A: Exact small-signal regime `n L² < √(2 δ) → minimaxRadius = L`
  have hsmall : n * L ^ 2 < Real.sqrt (2 * leCamDelta α β) →
      minimaxRadius n L α β (fun j => rpow (a j) s) = L := by
    intro hlt
    refine le_antisymm (minimaxRadius_le_L hL hα0.le hw1) ?_
    refine le_minimaxRadius_of_not_achievable hL hα0.le hw1 fun ρ hρ hρL ⟨ψ, ⟨hψm, hψ0, hψ1⟩, hI,
      hII⟩ => ?_
    let B : Finset ℕ := {0}
    have hB_ne : B.Nonempty := Finset.singleton_nonempty 0
    have hmem : ∀ σ : B → Bool, radVec B ρ σ ∈ H1Centered (fun j => rpow (a j) s) L ρ := fun σ =>
      radVec_mem_H1Centered (fun j => zero_le_one.trans (hw1 j)) hB_ne (fun j hj => by
        rw [Finset.mem_singleton.mp hj, ha0, one_rpow, one_mul]; nlinarith) σ
    have hlc :=
      disjoint_block_rademacher_le_cam (μ := Unit) hn hαβ (M := {()}) (Finset.singleton_nonempty ())
      (fun _ => B) (fun _ _ => hB_ne) (fun _ _ _ _ h => absurd rfl h) (fun _ => ρ) (fun _ _ => hρ)
      hψm hψ0 hψ1 hI (fun _ _ σ => hII () trivial _ (hmem σ))
    dsimp only [B] at hlc
    simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, mul_one] at hlc
    have hpos_e : 0 < min (n ^ 2 * ρ ^ 4 / 2) (n * ρ ^ 2) :=
      lt_min (by positivity) (mul_pos hn (sq_pos_of_pos hρ))
    have hge_δ := (inv_rexp_sub_one_le_leCamC0_iff hαβ hpos_e).mp hlc
    have hrew : n ^ 2 * ρ ^ 4 / 2 = (n * ρ ^ 2) ^ 2 / 2 := by ring
    rw [hrew] at hge_δ
    have hge_sq := (min_half_sq_ge_delta_iff hα0 hβ0 hαβ (mul_nonneg hn.le (sq_nonneg ρ))).mp hge_δ
    have : n * ρ ^ 2 < n * L ^ 2 := mul_lt_mul_of_pos_left (by nlinarith) hn
    linarith
  -- Part B: Upper bound `(minimaxRadius)² ≤ cUp * nonAdaptProxy`
  have hupper : (minimaxRadius n L α β (fun j => rpow (a j) s)) ^ 2 ≤
    cUp α β * nonAdaptProxy n L a s := by
    have hle_L : (minimaxRadius n L α β (fun j => rpow (a j) s)) ^ 2 ≤ cUp α β * L ^ 2 := by
      have h1 : (minimaxRadius n L α β (fun j => rpow (a j) s)) ^ 2 ≤ L ^ 2 :=
        pow_le_pow_left₀ (minimaxRadius_nonneg _ _ _ _ _) (minimaxRadius_le_L hL hα0.le hw1) 2
      nlinarith [sq_nonneg L]
    have hle_k : ∀ k : ℕ, (minimaxRadius n L α β (fun j => rpow (a j) s)) ^ 2 ≤
        cUp α β * (L ^ 2 * rpow (a (k + 1)) (-s) + Real.sqrt ((k + 1 : ℕ) : ℝ) / n) := by
      intro k
      let D : ℕ := k + 1
      let B : Finset ℕ := Finset.range D
      have hB_card : B.card = D := Finset.card_range D
      have hB_ne : B.Nonempty := Finset.card_pos.mp (by rw [hB_card]; omega)
      have hlα : 0 < rlog (1 / α) := rlog_pos (by rw [one_lt_div hα0]; exact hα1)
      let τ : ℝ := (2 / n) * (Real.sqrt ((D : ℝ) * rlog (1 / α)) + rlog (1 / α))
      let ρsq : ℝ := L ^ 2 * rpow (a D) (-s) + cUp α β * (Real.sqrt (D : ℝ) / n)
      have hρsq_pos : 0 < ρsq := add_pos_of_nonneg_of_pos
        (mul_nonneg (sq_nonneg L) (rpow_nonneg (ha_pos D) _))
        (mul_pos (by linarith) (div_pos (Real.sqrt_pos.mpr (by exact_mod_cast Nat.succ_pos k)) hn))
      let ρ : ℝ := Real.sqrt ρsq
      have hach :
        AchievableDet n L α β (fun _ : Unit => fun j => rpow (a j) s) Set.univ (fun _ => ρ) := by
        let A : Set (ℕ → ℝ) := {y | τ < quadStat n B y}
        have hA : MeasurableSet A := (measurable_quadStat n B) (measurableSet_Ioi_real τ)
        refine ⟨A, hA, ?_, ?_⟩
        · have ht := laurent_massart_block_tail hn hB_ne hlα.le
          have hsub :
            A ⊆ {y | (2 / n) * (Real.sqrt ((B.card : ℝ) * rlog (1 / α)) + rlog (1 / α)) ≤
            quadStat n B y} := by
            intro y hy
            dsimp only [A, Set.mem_ofPred_eq] at hy
            change (2 / n) * (Real.sqrt ((B.card : ℝ) * rlog (1 / α)) + rlog (1 / α)) ≤
              quadStat n B y
            rw [hB_card]; exact hy.le
          have hval : rexp (-rlog (1 / α)) = α := by
            rw [one_div, rlog_inv hα0, neg_neg, rexp_rlog hα0]
          rw [hval] at ht
          exact ((seqMeasure n 0).mono hsub).trans ht
        · intro _ _ θ hθ
          have houter : ∀ j ∉ B, rpow (a D) s ≤ rpow (a j) s := fun j hj => by
            have hge : D ≤ j := by simp only [B, Finset.mem_range, not_lt] at hj; exact hj
            exact rpow_le_rpow (ha_pos D) (hamono hge) hs.le
          have hμ := sum_sq_block_ge_of_mem_H1 (fun j => zero_le_one.trans (hw1 j))
            (rpow_pos (ha_pos D) s) houter hθ
          rw [Real.sq_sqrt hρsq_pos.le] at hμ
          have hdiv_eq : L ^ 2 / rpow (a D) s = L ^ 2 * rpow (a D) (-s) := by
            rw [rpow_neg (ha_pos D), div_eq_mul_inv]
          rw [hdiv_eq] at hμ
          have hμ_ge : cUp α β * (Real.sqrt (D : ℝ) / n) ≤ ∑ j ∈ B, (θ j) ^ 2 := by
            dsimp only [ρsq] at hμ; linarith
          have hD1 : (1 : ℝ) ≤ Real.sqrt (D : ℝ) := by
            rw [Real.one_le_sqrt]; exact_mod_cast Nat.succ_pos k
          have h1 : 2 * τ ≤
            (4 * Real.sqrt (rlog (1 / α)) + 4 * rlog (1 / α)) * (Real.sqrt (D : ℝ) / n) := by
            dsimp only [τ]
            rw [Real.sqrt_mul (Nat.cast_nonneg D)]
            have hle_l : rlog (1 / α) ≤ rlog (1 / α) * Real.sqrt (D : ℝ) := by nlinarith
            have : (4 / n) * (Real.sqrt (D : ℝ) * Real.sqrt (rlog (1 / α)) + rlog (1 / α)) ≤
                (4 / n) *
                  (Real.sqrt (D : ℝ) * Real.sqrt (rlog (1 / α)) +
                  rlog (1 / α) * Real.sqrt (D : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            linarith [show 2 *
              ((2 / n) * (Real.sqrt (D : ℝ) * Real.sqrt (rlog (1 / α)) + rlog (1 / α))) =
                (4 / n) * (Real.sqrt (D : ℝ) * Real.sqrt (rlog (1 / α)) + rlog (1 / α)) by ring,
              show (4 / n) *
                (Real.sqrt (D : ℝ) * Real.sqrt (rlog (1 / α)) + rlog (1 / α) * Real.sqrt (D : ℝ)) =
                (4 * Real.sqrt (rlog (1 / α)) + 4 * rlog (1 / α)) * (Real.sqrt (D : ℝ) / n) by ring]
          have h2 : 32 / (β * n) ≤ (32 / β) * (Real.sqrt (D : ℝ) / n) := by
            have : 32 / (β * n) = (32 / β) * (1 / n) := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hD1 hn.le) (by positivity)
          have h3 : 4 * Real.sqrt (B.card : ℝ) / (Real.sqrt β * n) =
            (4 / Real.sqrt β) * (Real.sqrt (D : ℝ) / n) := by
            rw [hB_card]; ring
          have hsum : 2 * τ + 32 / (β * n) + 4 * Real.sqrt (B.card : ℝ) / (Real.sqrt β * n) ≤
              ∑ j ∈ B, (θ j) ^ 2 := by
            have : cUp α β * (Real.sqrt (D : ℝ) / n) =
                (4 * Real.sqrt (rlog (1 / α)) + 4 * rlog (1 / α)) * (Real.sqrt (D : ℝ) / n) +
                (4 / Real.sqrt β) * (Real.sqrt (D : ℝ) / n) +
                (32 / β) * (Real.sqrt (D : ℝ) / n) := by unfold cUp; ring
            linarith
          have hAc : Aᶜ = {y | quadStat n B y ≤ τ} := by ext y; simp [A]
          rw [hAc]
          exact noncentral_chi2_typeII hn θ hB_ne hβ0 (by positivity)
            (by linarith [show 0 ≤ 32 / (β * n) by positivity,
                  show 0 ≤ 4 * Real.sqrt (B.card : ℝ) / (Real.sqrt β * n) by positivity])
            (by linarith [show 0 ≤ 2 * τ by positivity,
                  show 0 ≤ 4 * Real.sqrt (B.card : ℝ) / (Real.sqrt β * n) by positivity])
            (by linarith [show 0 ≤ 2 * τ by positivity, show 0 ≤ 32 / (β * n) by positivity])
      have hle_ρ :=
        minimaxRadius_le_of_achievable (Real.sqrt_pos.mpr hρsq_pos)
        (hach.toAchievable hα0.le hβ0.le)
      calc (minimaxRadius n L α β (fun j => rpow (a j) s)) ^ 2
          ≤ ρ ^ 2 := pow_le_pow_left₀ (minimaxRadius_nonneg _ _ _ _ _) hle_ρ 2
        _ = ρsq := Real.sq_sqrt hρsq_pos.le
        _ ≤ cUp α β * (L ^ 2 * rpow (a D) (-s) + Real.sqrt (D : ℝ) / n) := by
            dsimp only [ρsq]; nlinarith [mul_nonneg (sq_nonneg L) (rpow_nonneg (ha_pos D) (-s))]
    unfold nonAdaptProxy
    rw [mul_min_of_nonneg _ _ (by linarith)]
    refine le_min hle_L ?_
    rw [← div_le_iff₀' (by linarith : 0 < cUp α β)]
    refine le_ciInf fun k => ?_
    rw [div_le_iff₀' (by linarith : 0 < cUp α β)]
    exact hle_k k
  -- Part C: Lower bound `cLow * nonAdaptProxy ≤ (minimaxRadius)²`
  have hlower : cLow α β * nonAdaptProxy n L a s ≤
    (minimaxRadius n L α β (fun j => rpow (a j) s)) ^ 2 := by
    by_cases hlt : n * L ^ 2 < Real.sqrt (2 * leCamDelta α β)
    · rw [hsmall hlt]
      have h1 : nonAdaptProxy n L a s ≤ L ^ 2 := nonAdaptProxy_le_L_sq n L a s
      have h2 := cLow_lt_one hαβ
      nlinarith [cLow_pos hαβ, sq_nonneg L]
    · push Not at hlt
      obtain ⟨D0, hD0_1, _, hD0_next, hD0_lb⟩ :=
        nonAdapt_oracle_exists hn hL hα0 hβ0 hαβ hs ha0 hamono hatop hlt
      let c1 := Real.sqrt (2 * leCamDelta α β)
      have hc1_pos : 0 < c1 := Real.sqrt_pos.mpr (by linarith)
      have hD0_sq : Real.sqrt ((D0 + 1 : ℕ) : ℝ) ≤ Real.sqrt 2 * Real.sqrt (D0 : ℝ) := by
        rw [← Real.sqrt_mul (by norm_num)]
        apply Real.sqrt_le_sqrt
        have : (D0 + 1 : ℕ) ≤ 2 * D0 := by omega
        exact_mod_cast this
      have hproxy_le : nonAdaptProxy n L a s ≤ (c1 * Real.sqrt 2 + 1) * (Real.sqrt (D0 : ℝ) / n) :=
        by
        calc nonAdaptProxy n L a s
            ≤ L ^ 2 * rpow (a D0) (-s) + Real.sqrt (D0 : ℝ) / n :=
              nonAdaptProxy_le_at hn a ha_pos s D0 hD0_1
          _ ≤ c1 * Real.sqrt ((D0 + 1 : ℕ) : ℝ) / n + Real.sqrt (D0 : ℝ) / n :=
            add_le_add hD0_next.le le_rfl
          _ ≤ c1 * (Real.sqrt 2 * Real.sqrt (D0 : ℝ)) / n + Real.sqrt (D0 : ℝ) / n := by
              gcongr
          _ = (c1 * Real.sqrt 2 + 1) * (Real.sqrt (D0 : ℝ) / n) := by ring
      have hprod_eq : cLow α β * (c1 * Real.sqrt 2 + 1) = c1 := by
        unfold cLow
        have h1 : c1 * Real.sqrt 2 = 2 * Real.sqrt (leCamDelta α β) := by
          dsimp only [c1]
          rw [Real.sqrt_mul (by
            norm_num), mul_comm (Real.sqrt 2), mul_assoc, Real.mul_self_sqrt (by
            norm_num), mul_comm]
        rw [h1]
        have hden : 1 + 2 * Real.sqrt (leCamDelta α β) ≠ 0 := by positivity
        dsimp only [c1]
        field_simp [hden]; ring
      calc cLow α β * nonAdaptProxy n L a s
          ≤ cLow α β * ((c1 * Real.sqrt 2 + 1) * (Real.sqrt (D0 : ℝ) / n)) :=
            mul_le_mul_of_nonneg_left hproxy_le (cLow_pos hαβ).le
        _ = c1 * Real.sqrt (D0 : ℝ) / n := by rw [← mul_assoc, hprod_eq]; ring
        _ ≤ (minimaxRadius n L α β (fun j => rpow (a j) s)) ^ 2 := hD0_lb
  exact ⟨hsmall, hlower, hupper⟩

end KraftAndNonAdaptive

/-! ## Section 7: Lemma L7 / Theorem 3 — Noncompact `𝒮 = (0, ∞)` Resolution (Isotropic Kraft
Duality, Discrete-Cube Lattice Geometry, Telescoping Test + 3-Case Bootstrap, Pareto Frontier &
Sharp Lower Bounds) -/

section IsotropicNoncompact

/-! ### Elementary Helpers for Sections 7 & 8 -/

lemma rlog_le_mul_rpow {y k : ℝ} (hy : 0 < y) (hk : 0 < k) :
    rlog y ≤ k * rpow y (1 / k) := by
  have h1 := rlog_le_sub_one (rpow_pos hy (1 / k))
  rw [rlog_rpow hy] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hk.le
  have h3 : k * (1 / k * rlog y) = rlog y := by field_simp [hk.ne']
  linarith

lemma rlog_one_add_ge_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ rlog (1 + x) := by
  have hpos : 0 < 1 + x := by linarith
  have h1 := rlog_le_sub_one (inv_pos.mpr hpos)
  rw [rlog_inv hpos] at h1
  have h2 : (1 + x)⁻¹ ≤ 1 - x / 2 := by
    rw [inv_le_iff_one_le_mul₀' hpos]; nlinarith
  linarith

lemma rlog2_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : rlog2 a ≤ rlog2 b :=
  div_le_div_of_nonneg_right (rlog_le_rlog ha hab) rlog_two_pos.le

lemma rlog2_pow_two (m : ℕ) : rlog2 ((2 : ℝ) ^ m) = (m : ℝ) := by
  unfold rlog2; rw [rlog_pow (by norm_num) m, mul_div_cancel_right₀ _ rlog_two_pos.ne']

lemma rlog2_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : rlog2 (a * b) = rlog2 a + rlog2 b := by
  unfold rlog2; rw [rlog_mul ha hb, add_div]

lemma rlog2_rpow {a : ℝ} (ha : 0 < a) (s : ℝ) : rlog2 (rpow a s) = s * rlog2 a := by
  unfold rlog2; rw [rlog_rpow ha, mul_div_assoc]

lemma rpow_two_rlog2 {x : ℝ} (hx : 0 < x) : rpow 2 (rlog2 x) = x := by
  rw [rpow_of_pos (by norm_num), rlog2, div_mul_cancel₀ _ rlog_two_pos.ne', rexp_rlog hx]

lemma finset_cauchy_schwarz {d : ℕ} (a b : Fin d → ℝ) :
    (∑ r : Fin d, a r * b r) ^ 2 ≤ (∑ r : Fin d, (a r) ^ 2) * (∑ r : Fin d, (b r) ^ 2) := by
  have h0 : 0 ≤ ∑ r : Fin d, ∑ j : Fin d, (a r * b j - a j * b r) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ r : Fin d, ∑ j : Fin d, (a r * b j - a j * b r) ^ 2 =
      2 * ((∑ r : Fin d, (a r) ^ 2) * (∑ r : Fin d, (b r) ^ 2) - (∑ r : Fin d, a r * b r) ^ 2) := by
    have hpt : ∀ r j : Fin d, (a r * b j - a j * b r) ^ 2 =
        (a r) ^ 2 * (b j) ^ 2 + (a j) ^ 2 * (b r) ^ 2 - 2 * ((a r * b r) * (a j * b j)) :=
          fun r j => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ r : Fin d, ∑ j : Fin d,
      (a r) ^ 2 * (b j) ^ 2 = (∑ r : Fin d, (a r) ^ 2) * (∑ j : Fin d, (b j) ^ 2) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h2 : ∑ r : Fin d, ∑ j : Fin d,
      (a j) ^ 2 * (b r) ^ 2 = (∑ r : Fin d, (a r) ^ 2) * (∑ j : Fin d, (b j) ^ 2) := by
      rw [Finset.sum_comm]; exact h1
    have h3 : ∑ r : Fin d, ∑ j : Fin d,
      2 * ((a r * b r) * (a j * b j)) = 2 * (∑ r : Fin d, a r * b r) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
    rw [h1, h2, h3]; ring
  linarith

lemma finset_norm_add_le {d : ℕ} (a b : Fin d → ℝ) :
    Real.sqrt (∑ r : Fin d, (a r + b r) ^ 2) ≤
      Real.sqrt (∑ r : Fin d, (a r) ^ 2) + Real.sqrt (∑ r : Fin d, (b r) ^ 2) := by
  have hA : 0 ≤ ∑ r : Fin d, (a r) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ ∑ r : Fin d, (b r) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs := finset_cauchy_schwarz a b
  have hdot : ∑ r : Fin d,
    a r * b r ≤ Real.sqrt (∑ r : Fin d, (a r) ^ 2) * Real.sqrt (∑ r : Fin d, (b r) ^ 2) := by
    rw [← Real.sqrt_mul hA]
    have h1 : (∑ r : Fin d, a r * b r) ≤ |∑ r : Fin d, a r * b r| := le_abs_self _
    have h2 : |∑ r : Fin d,
      a r * b r| ≤ Real.sqrt ((∑ r : Fin d, (a r) ^ 2) * (∑ r : Fin d, (b r) ^ 2)) := by
      rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]; exact Real.sqrt_le_sqrt hcs
    exact h1.trans h2
  have hsq : ∑ r : Fin d, (a r + b r) ^ 2 ≤
      (Real.sqrt (∑ r : Fin d, (a r) ^ 2) + Real.sqrt (∑ r : Fin d, (b r) ^ 2)) ^ 2 := by
    have hexp : ∑ r : Fin d, (a r + b r) ^ 2 =
        (∑ r : Fin d, (a r) ^ 2) + 2 * (∑ r : Fin d, a r * b r) + (∑ r : Fin d, (b r) ^ 2) := by
      have : ∀ r : Fin d, (a r + b r) ^ 2 = (a r) ^ 2 + 2 * (a r * b r) + (b r) ^ 2 :=
        fun _ => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp, add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
    linarith
  calc Real.sqrt (∑ r : Fin d, (a r + b r) ^ 2)
      ≤ Real.sqrt ((Real.sqrt (∑ r : Fin d, (a r) ^ 2) + Real.sqrt (∑ r : Fin d, (b r) ^ 2)) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (∑ r : Fin d, (a r) ^ 2) + Real.sqrt (∑ r : Fin d, (b r) ^ 2) :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-! ### Lemma L7.1: Isotropic / General Monotone Ellipsoid Kraft Duality -/

/-- Dyadic lower shells `R_0 = {0}`, `R_m = [2^(m-1), 2^m)` (`m ≥ 1`). -/
def isoBlockR (m : ℕ) : Finset ℕ :=
  if m = 0 then {0} else Finset.Ico (2 ^ (m - 1)) (2 ^ m)

/-- Dyadic upper test blocks `Q_m = [0, 2^(m+1))`. -/
def isoBlockQ (m : ℕ) : Finset ℕ := Finset.range (2 ^ (m + 1))

lemma isoBlockR_card (m : ℕ) : (isoBlockR m).card = if m = 0 then 1 else 2 ^ (m - 1) := by
  unfold isoBlockR
  split_ifs with hm
  · simp
  · rw [Nat.card_Ico]
    have hpow : 2 ^ m = 2 ^ (m - 1) * 2 := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    omega

lemma isoBlockR_nonempty (m : ℕ) : (isoBlockR m).Nonempty :=
  Finset.card_pos.mp (by rw [isoBlockR_card]; split_ifs <;> positivity)

lemma isoBlockQ_card (m : ℕ) : (isoBlockQ m).card = 2 ^ (m + 1) := Finset.card_range _

lemma isoBlockQ_nonempty (m : ℕ) : (isoBlockQ m).Nonempty :=
  Finset.card_pos.mp (by rw [isoBlockQ_card]; positivity)

lemma isoBlockQ_card_le (m : ℕ) : ((isoBlockQ m).card : ℝ) ≤ 4 * ((isoBlockR m).card : ℝ) := by
  rw [isoBlockQ_card, isoBlockR_card]
  split_ifs with hm
  · subst hm; norm_num
  · have hnat : 2 ^ (m + 1) = 4 * 2 ^ (m - 1) := by
      have : m + 1 = (m - 1) + 2 := by omega
      rw [this, pow_add]; ring
    exact_mod_cast hnat.le

lemma isoBlockR_pairwise_disjoint : Pairwise (Function.onFun Disjoint isoBlockR) := by
  intro m₁ m₂ hne
  dsimp only [Function.onFun]
  wlog hlt : m₁ < m₂ generalizing m₁ m₂
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  unfold isoBlockR at hj₁ hj₂
  have hm2 : m₂ ≠ 0 := by omega
  rw [ite_eq_right hm2, Finset.mem_Ico] at hj₂
  split_ifs at hj₁ with hm1
  · subst hm1
    rw [Finset.mem_singleton.mp hj₁] at hj₂
    have : 1 ≤ 2 ^ (m₂ - 1) := Nat.one_le_pow _ _ (by norm_num)
    omega
  · rw [Finset.mem_Ico] at hj₁
    have hpow : 2 ^ m₁ ≤ 2 ^ (m₂ - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

lemma isoBlockR_le_max (m : ℕ) {j : ℕ} (hj : j ∈ isoBlockR m) : j ≤ 2 ^ m - 1 := by
  unfold isoBlockR at hj
  split_ifs at hj with hm
  · subst hm; simp [Finset.mem_singleton.mp hj]
  · rw [Finset.mem_Ico] at hj; omega

/-- **Lemma L7.1 (Isotropic / General Monotone Ellipsoid Kraft Duality):**
For ANY non-decreasing `1 = a 0 ≤ a 1 ≤ ... → ∞`, ANY `𝒮 ⊆ (0, ∞)`, and ANY `ρ : ℝ → ℝ` (`> 0` on
`𝒮`),
`Achievable 𝒮 ρ → Kraft(ρ) ≤ C_0 → AchievableDet 𝒮 (K(α, β, 4, 1) * ρ)`. -/
theorem isotropic_kraft_duality {n L α β : ℝ} (hn : 0 < n) (hL : 0 < L)
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1)
    {a : ℕ → ℝ} (ha0 : a 0 = 1) (hamono : Monotone a) (hatop : Tendsto a atTop atTop)
    {𝒮 : Set ℝ} (h𝒮 : ∀ s ∈ 𝒮, 0 < s) {ρ : ℝ → ℝ} (hρ : ∀ s ∈ 𝒮, 0 < ρ s) :
    (Achievable n L α β (fun s j => rpow (a j) s) 𝒮 ρ →
      kraftSum n L (fun s j => rpow (a j) s) 𝒮 isoBlockR ρ ≤ ENNReal.ofReal (leCamC0 α β)) ∧
    (kraftSum n L (fun s j => rpow (a j) s) 𝒮 isoBlockR ρ ≤ ENNReal.ofReal (leCamC0 α β) →
      AchievableDet n L α β (fun s j => rpow (a j) s) 𝒮 (fun s => kraftConst α β 4 1 * ρ s)) := by
  have ha1 : ∀ j, 1 ≤ a j := fun j => ha0 ▸ hamono (Nat.zero_le j)
  have ha_pos : ∀ j, 0 < a j := fun j => lt_of_lt_of_le zero_lt_one (ha1 j)
  have hw1 : ∀ s ∈ 𝒮, ∀ j, 1 ≤ rpow (a j) s := fun s hs j => by
    calc (1 : ℝ) = rpow 1 s := (one_rpow s).symm
      _ ≤ rpow (a j) s := rpow_le_rpow zero_lt_one (ha1 j) (h𝒮 s hs).le
  constructor
  · exact kraft_necessity hn hαβ (fun s hs j => zero_le_one.trans (hw1 s hs j)) hρ
      isoBlockR_nonempty isoBlockR_pairwise_disjoint
  · refine kraft_sufficiency hn hL hα hβ hαβ (by norm_num : (1 : ℝ) ≤ 4) le_rfl hw1 hρ
      isoBlockR_nonempty isoBlockQ_nonempty isoBlockQ_card_le ?_
    intro s hs hρL
    rw [div_one] at hρL
    have hs0 : 0 < s := h𝒮 s hs
    have hρ0 : 0 < ρ s := hρ s hs
    let P : ℕ → Prop := fun m => rpow (a (2 ^ m - 1)) s * (ρ s) ^ 2 ≤ L ^ 2
    have hP0 : P 0 := by simp [P, ha0, one_rpow, hρL]
    let thr : ℝ := rpow (L ^ 2 / (ρ s) ^ 2 + 1) s⁻¹
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hatop.eventually_ge_atTop thr)
    have hPbdd : ∀ m, P m → m ≤ N + 1 := by
      intro m hm
      by_contra hgt; push Not at hgt
      have h2m : N ≤ 2 ^ m - 1 := by
        have : m < 2 ^ m := Nat.lt_two_pow_self
        omega
      have ha_ge : thr ≤ a (2 ^ m - 1) := hN (2 ^ m - 1) h2m
      have hpow_ge : L ^ 2 / (ρ s) ^ 2 + 1 ≤ rpow (a (2 ^ m - 1)) s := by
        have hpos_t : 0 < L ^ 2 / (ρ s) ^ 2 + 1 := by positivity
        have := rpow_le_rpow (rpow_pos hpos_t s⁻¹) ha_ge hs0.le
        rwa [rpow_mul hpos_t, inv_mul_cancel₀ hs0.ne', rpow_one hpos_t] at this
      have hmul := mul_le_mul_of_nonneg_right hpow_ge (sq_nonneg (ρ s))
      have hrew : (L ^ 2 / (ρ s) ^ 2 + 1) * (ρ s) ^ 2 = L ^ 2 + (ρ s) ^ 2 := by
        field_simp [(sq_pos_of_pos hρ0).ne']
      linarith [sq_pos_of_pos hρ0]
    let mStar := Nat.findGreatest P (N + 1)
    have hmStar : P mStar := Nat.findGreatest_spec (m := 0) (Nat.zero_le _) hP0
    have hmNext : ¬ P (mStar + 1) := fun hPsucc => by
      have := Nat.le_findGreatest (hPbdd (mStar + 1) hPsucc) hPsucc; omega
    refine ⟨mStar, ⟨hs, fun j hj => ?_⟩, fun j hj => ?_⟩
    · have hj_le := isoBlockR_le_max mStar hj
      calc rpow (a j) s * (ρ s) ^ 2
          ≤ rpow (a (2 ^ mStar - 1)) s * (ρ s) ^ 2 :=
            mul_le_mul_of_nonneg_right (rpow_le_rpow (ha_pos j) (hamono hj_le) hs0.le) (sq_nonneg _)
        _ ≤ L ^ 2 := hmStar
    · have hj_ge : 2 ^ (mStar + 1) - 1 ≤ j := by
        simp only [isoBlockQ, Finset.mem_range, not_lt] at hj; omega
      have hlt : L ^ 2 < rpow (a (2 ^ (mStar + 1) - 1)) s * (ρ s) ^ 2 := by
        dsimp only [P] at hmNext; linarith
      rw [one_mul, div_le_iff₀ (sq_pos_of_pos hρ0)]
      exact hlt.le.trans
        (mul_le_mul_of_nonneg_right (rpow_le_rpow (ha_pos _) (hamono hj_ge) hs0.le) (sq_nonneg _))

/-! ### Lemma L7.2: `ℤ^d` Lattice Enumeration, Elementary Discrete-Cube Ratio, Global Sandwich &
`q = 1` Doubling -/

/-- Exact finite `ℤ^d` shell `{k : Fin d → ℤ | ‖k‖₂² = m}`. -/
def shellLat (d m : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(m : ℤ)) (m : ℤ))).filter (fun k =>
    latNormSq k = m)

lemma int_natAbs_sq_cast (z : ℤ) : ((z.natAbs : ℝ) ^ 2) = (z : ℝ) ^ 2 := by
  simp

lemma int_Icc_of_natAbs_le {z : ℤ} {m : ℕ} (h : z.natAbs ≤ m) : -(m : ℤ) ≤ z ∧ z ≤ (m : ℤ) := by
  omega

lemma mem_shellLat_iff {d m : ℕ} {k : Fin d → ℤ} :
    k ∈ shellLat d m ↔ latNormSq k = m := by
  simp only [shellLat, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro h r
  have h1 : (k r).natAbs ^ 2 ≤ m := h ▸ Finset.single_le_sum
    (f := fun j : Fin d => (k j).natAbs ^ 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
  have h2 : (k r).natAbs ≤ m := by nlinarith
  exact int_Icc_of_natAbs_le h2

lemma shellLat_zero (d : ℕ) : shellLat d 0 = {0} := by
  ext k; rw [mem_shellLat_iff, Finset.mem_singleton]
  constructor
  · intro h; by_contra hne; have := latNormSq_pos_of_ne_zero hne; omega
  · rintro rfl; exact latNormSq_zero d

/-- Cumulative lattice point count `∑_{m < M} |shellLat d m|`. -/
def cumCard (d M : ℕ) : ℕ := ∑ m ∈ Finset.range M, (shellLat d m).card

lemma cumCard_zero (d : ℕ) : cumCard d 0 = 0 := by simp [cumCard]

lemma cumCard_one (d : ℕ) : cumCard d 1 = 1 := by
  simp [cumCard, shellLat_zero]

lemma cumCard_mono (d : ℕ) : Monotone (cumCard d) := by
  intro a b hab
  unfold cumCard
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)

lemma cumCard_succ (d m : ℕ) : cumCard d (m + 1) = cumCard d m + (shellLat d m).card :=
  Finset.sum_range_succ _ m

lemma shellLat_sq_card_pos {d : ℕ} (hd : 1 ≤ d) (j : ℕ) : 1 ≤ (shellLat d (j ^ 2)).card := by
  let k : Fin d → ℤ := fun r => if r = ⟨0, hd⟩ then (j : ℤ) else 0
  have hk : k ∈ shellLat d (j ^ 2) := by
    rw [mem_shellLat_iff]; unfold latNormSq
    rw [Finset.sum_eq_single ⟨0, hd⟩]
    · simp [k]
    · intro r _ hne; simp [k, hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  exact Finset.card_pos.mpr ⟨k, hk⟩

lemma cumCard_unbounded {d : ℕ} (hd : 1 ≤ d) (n : ℕ) : ∃ M : ℕ, n < cumCard d M := by
  refine ⟨n ^ 2 + 1, ?_⟩
  induction n with
  | zero =>
    simp [cumCard_one]
  | succ k ih =>
    have h1 : k ^ 2 + 1 ≤ (k + 1) ^ 2 := by nlinarith
    have h2 : cumCard d (k ^ 2 + 1) ≤ cumCard d ((k + 1) ^ 2) := cumCard_mono d h1
    have h3 : cumCard d ((k + 1) ^ 2 + 1) =
      cumCard d ((k + 1) ^ 2) + (shellLat d ((k + 1) ^ 2)).card :=
      cumCard_succ d ((k + 1) ^ 2)
    have h4 := shellLat_sq_card_pos hd (k + 1)
    omega

/-- Unique shell index `m` such that `cumCard d m ≤ n < cumCard d (m + 1)`. -/
noncomputable def shellOfIdx {d : ℕ} (hd : 1 ≤ d) (n : ℕ) : ℕ :=
  Nat.find (cumCard_unbounded hd n) - 1

lemma shellOfIdx_spec {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    cumCard d (shellOfIdx hd n) ≤ n ∧ n < cumCard d (shellOfIdx hd n + 1) := by
  let M := Nat.find (cumCard_unbounded hd n)
  have hM : n < cumCard d M := Nat.find_spec (cumCard_unbounded hd n)
  have hMpos : 1 ≤ M := by
    by_contra h0; have : M = 0 := by omega
    rw [this, cumCard_zero] at hM; omega
  have hprev : ¬ (n < cumCard d (M - 1)) := Nat.find_min (cumCard_unbounded hd n) (by omega)
  change cumCard d (M - 1) ≤ n ∧ n < cumCard d (M - 1 + 1)
  rw [Nat.sub_add_cancel hMpos]
  exact ⟨not_lt.mp hprev, hM⟩

lemma shellOfIdx_unique {d : ℕ} (hd : 1 ≤ d) {n m : ℕ}
    (h1 : cumCard d m ≤ n) (h2 : n < cumCard d (m + 1)) : shellOfIdx hd n = m := by
  have ⟨s1, s2⟩ := shellOfIdx_spec hd n
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := cumCard_mono d (show shellOfIdx hd n + 1 ≤ m by omega); omega
  · have := cumCard_mono d (show m + 1 ≤ shellOfIdx hd n by omega); omega

/-- Non-decreasing enumeration bijection `isoEnum d : ℕ ≃ (Fin d → ℤ)` sorted by `latNormSq`. -/
noncomputable def isoEnum (d : ℕ) (hd : 1 ≤ d) : ℕ ≃ (Fin d → ℤ) where
  toFun n :=
    let m := shellOfIdx hd n
    have hlt : n - cumCard d m < (shellLat d m).card := by
      have ⟨h1, h2⟩ := shellOfIdx_spec hd n; rw [cumCard_succ] at h2; dsimp only [m]; omega
    ((shellLat d m).equivFin.symm ⟨n - cumCard d m, hlt⟩).val
  invFun k :=
    let m := latNormSq k
    cumCard d m + ((shellLat d m).equivFin ⟨k, mem_shellLat_iff.mpr rfl⟩).val
  left_inv n := by
    dsimp only
    let m := shellOfIdx hd n
    have hlt : n - cumCard d m < (shellLat d m).card := by
      have ⟨h1, h2⟩ := shellOfIdx_spec hd n; rw [cumCard_succ] at h2; dsimp only [m]; omega
    let x := (shellLat d m).equivFin.symm ⟨n - cumCard d m, hlt⟩
    have hmx : latNormSq x.val = m := mem_shellLat_iff.mp x.property
    change cumCard d (latNormSq x.val) + ((shellLat d (latNormSq x.val)).equivFin ⟨x.val, _⟩).val =
      n
    have hsub : ∀ m' (hm' : m' = m) (hx : x.val ∈ shellLat d m'),
        cumCard d m' + ((shellLat d m').equivFin ⟨x.val, hx⟩).val = n := by
      rintro _ rfl hx
      have h1 := Equiv.apply_symm_apply (shellLat d m).equivFin ⟨n - cumCard d m, hlt⟩
      have h2 : (⟨x.val, hx⟩ : shellLat d m) = x := Subtype.ext rfl
      rw [h2]
      change cumCard d m +
        (((shellLat d m).equivFin ((shellLat d m).equivFin.symm ⟨n - cumCard d m, hlt⟩)).val) = n
      rw [h1]; dsimp only
      have ⟨hlo, _⟩ := shellOfIdx_spec hd n; dsimp only [m]; omega
    exact hsub (latNormSq x.val) hmx _
  right_inv k := by
    dsimp only
    let m := latNormSq k
    let idx := (shellLat d m).equivFin ⟨k, mem_shellLat_iff.mpr rfl⟩
    have hsh : shellOfIdx hd (cumCard d m + idx.val) = m :=
      shellOfIdx_unique hd (Nat.le_add_right _ _) (by
        rw [cumCard_succ]; exact Nat.add_lt_add_left idx.isLt _)
    have hfin :
      ∀ m' (hm' : m' = m) (hlt : cumCard d m + idx.val - cumCard d m' < (shellLat d m').card),
        ((shellLat d m').equivFin.symm ⟨cumCard d m + idx.val - cumCard d m', hlt⟩).val = k := by
      rintro _ rfl hlt
      have heq : (⟨cumCard d m + idx.val - cumCard d m, hlt⟩ : Fin (shellLat d m).card) = idx := by
        apply Fin.ext; dsimp only; omega
      rw [heq]
      exact congr_arg Subtype.val (Equiv.symm_apply_apply (shellLat d m).equivFin ⟨k,
        mem_shellLat_iff.mpr rfl⟩)
    exact hfin (shellOfIdx hd (cumCard d m + idx.val)) hsh _

/-- Sorted isotropic eigenvalue sequence `a_j = 1 + ‖isoEnum j‖₂²` (0-indexed: `a 0 = 1, a 1 =
2`). -/
noncomputable def isoSeq (d : ℕ) (hd : 1 ≤ d) (j : ℕ) : ℝ :=
  1 + (latNormSq (isoEnum d hd j) : ℝ)

lemma isoEnum_latNormSq_eq (d : ℕ) (hd : 1 ≤ d) (j : ℕ) :
    latNormSq (isoEnum d hd j) = shellOfIdx hd j := by
  dsimp only [isoEnum]
  exact mem_shellLat_iff.mp ((shellLat d (shellOfIdx hd j)).equivFin.symm _).property

lemma isoSeq_zero (d : ℕ) (hd : 1 ≤ d) : isoSeq d hd 0 = 1 := by
  unfold isoSeq; rw [isoEnum_latNormSq_eq]
  have h0 : shellOfIdx hd 0 = 0 := shellOfIdx_unique hd (by simp [cumCard_zero]) (by
    simp [cumCard_one])
  simp [h0]

lemma isoSeq_one (d : ℕ) (hd : 1 ≤ d) : isoSeq d hd 1 = 2 := by
  unfold isoSeq; rw [isoEnum_latNormSq_eq]
  have hcard1 : 1 ≤ (shellLat d 1).card := by
    let e0 : Fin d → ℤ := fun r => if r = ⟨0, hd⟩ then 1 else 0
    refine Finset.card_pos.mpr ⟨e0, mem_shellLat_iff.mpr ?_⟩
    unfold latNormSq; rw [Finset.sum_eq_single ⟨0, hd⟩]
    · simp [e0]
    · intro r _ hne; simp [e0, hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have h1 : shellOfIdx hd 1 = 1 :=
    shellOfIdx_unique hd (by simp [cumCard_one]) (by rw [cumCard_succ, cumCard_one]; omega)
  rw [h1]; norm_num

lemma isoSeq_mono (d : ℕ) (hd : 1 ≤ d) : Monotone (isoSeq d hd) := by
  intro j₁ j₂ hle
  unfold isoSeq; rw [isoEnum_latNormSq_eq, isoEnum_latNormSq_eq]
  have hsh : shellOfIdx hd j₁ ≤ shellOfIdx hd j₂ := by
    by_contra hgt; push Not at hgt
    have ⟨h1, _⟩ := shellOfIdx_spec hd j₁
    have ⟨_, h2⟩ := shellOfIdx_spec hd j₂
    have := cumCard_mono d (show shellOfIdx hd j₂ + 1 ≤ shellOfIdx hd j₁ by omega)
    omega
  have : (shellOfIdx hd j₁ : ℝ) ≤ (shellOfIdx hd j₂ : ℝ) := by exact_mod_cast hsh
  linarith

lemma isoSeq_tendsto (d : ℕ) (hd : 1 ≤ d) : Tendsto (isoSeq d hd) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  let M : ℕ := Nat.ceil (max 0 b) + 1
  refine ⟨cumCard d M, fun j hj => ?_⟩
  unfold isoSeq; rw [isoEnum_latNormSq_eq]
  have hge : M ≤ shellOfIdx hd j := by
    by_contra hlt; push Not at hlt
    have ⟨_, h2⟩ := shellOfIdx_spec hd j
    have := cumCard_mono d (show shellOfIdx hd j + 1 ≤ M by omega)
    omega
  have hMb : b ≤ (M : ℝ) := by
    have := Nat.le_ceil (max 0 b)
    have h1 : max 0 b ≤ (M : ℝ) := by dsimp only [M]; push_cast; linarith
    exact (le_max_right 0 b).trans h1
  have hshR : (M : ℝ) ≤ (shellOfIdx hd j : ℝ) := by exact_mod_cast hge
  linarith

/-- Closed and open `ℤ^d` Euclidean lattice balls `N(R)` and `N°(R)`. -/
noncomputable def latBall (d : ℕ) (R : ℝ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset (fun _ : Fin d =>
    Finset.Icc (-(Nat.ceil (max 0 R) : ℤ)) (Nat.ceil (max 0 R) : ℤ))).filter
    (fun k => (latNormSq k : ℝ) ≤ R ^ 2)

/-- Auxiliary definition `latBallOpen`. -/
noncomputable def latBallOpen (d : ℕ) (R : ℝ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset (fun _ : Fin d =>
    Finset.Icc (-(Nat.ceil (max 0 R) : ℤ)) (Nat.ceil (max 0 R) : ℤ))).filter
    (fun k => (latNormSq k : ℝ) < R ^ 2)

lemma mem_latBall_iff {d : ℕ} {R : ℝ} (hR : 0 ≤ R) {k : Fin d → ℤ} :
    k ∈ latBall d R ↔ (latNormSq k : ℝ) ≤ R ^ 2 := by
  simp only [latBall, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro h r
  have h1 : ((k r).natAbs : ℝ) ^ 2 ≤ R ^ 2 := by
    have hnat : (k r).natAbs ^ 2 ≤ latNormSq k := Finset.single_le_sum
      (f := fun j : Fin d => (k j).natAbs ^ 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    exact (by exact_mod_cast hnat : ((k r).natAbs : ℝ) ^ 2 ≤ (latNormSq k : ℝ)).trans h
  have h2 : ((k r).natAbs : ℝ) ≤ R := by nlinarith [Nat.cast_nonneg (α := ℝ) (k r).natAbs]
  have h3 : (k r).natAbs ≤ Nat.ceil (max 0 R) := by
    exact_mod_cast h2.trans ((le_max_right 0 R).trans (Nat.le_ceil _))
  exact int_Icc_of_natAbs_le h3

lemma mem_latBallOpen_iff {d : ℕ} {R : ℝ} (hR : 0 < R) {k : Fin d → ℤ} :
    k ∈ latBallOpen d R ↔ (latNormSq k : ℝ) < R ^ 2 := by
  simp only [latBallOpen, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro h r
  have h1 : ((k r).natAbs : ℝ) ^ 2 ≤ R ^ 2 := by
    have hnat : (k r).natAbs ^ 2 ≤ latNormSq k := Finset.single_le_sum
      (f := fun j : Fin d => (k j).natAbs ^ 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    exact (by exact_mod_cast hnat : ((k r).natAbs : ℝ) ^ 2 ≤ (latNormSq k : ℝ)).trans h.le
  have h2 : ((k r).natAbs : ℝ) ≤ R := by nlinarith [Nat.cast_nonneg (α := ℝ) (k r).natAbs]
  have h3 : (k r).natAbs ≤ Nat.ceil (max 0 R) := by
    exact_mod_cast h2.trans ((le_max_right 0 R).trans (Nat.le_ceil _))
  exact int_Icc_of_natAbs_le h3

lemma latBallOpen_card_le_index {d : ℕ} (hd : 1 ≤ d) (j : ℕ)
    (hpos : 0 < Real.sqrt (isoSeq d hd j - 1)) :
    (latBallOpen d (Real.sqrt (isoSeq d hd j - 1))).card ≤ j := by
  let R := Real.sqrt (isoSeq d hd j - 1)
  have hRsq : R ^ 2 = (latNormSq (isoEnum d hd j) : ℝ) := by
    dsimp only [R, isoSeq]; rw [add_sub_cancel_left, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hsub : (latBallOpen d R).image (isoEnum d hd).symm ⊆ Finset.range j := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨k, hk, rfl⟩
    rw [Finset.mem_range]
    have hlt : latNormSq k < latNormSq (isoEnum d hd j) := by
      have h1 := (mem_latBallOpen_iff hpos).mp hk
      rw [hRsq] at h1; exact_mod_cast h1
    by_contra hge; push Not at hge
    have hmono := isoSeq_mono d hd hge
    unfold isoSeq at hmono; simp only [Equiv.apply_symm_apply] at hmono
    have : (latNormSq (isoEnum d hd j) : ℝ) ≤ (latNormSq k : ℝ) := by linarith
    have : latNormSq (isoEnum d hd j) ≤ latNormSq k := by exact_mod_cast this
    omega
  calc (latBallOpen d R).card
      = ((latBallOpen d R).image (isoEnum d hd).symm).card :=
        (Finset.card_image_of_injective _ (isoEnum d hd).symm.injective).symm
    _ ≤ (Finset.range j).card := Finset.card_le_card hsub
    _ = j := Finset.card_range j

lemma index_succ_le_latBall_card {d : ℕ} (hd : 1 ≤ d) (j : ℕ) :
    j + 1 ≤ (latBall d (Real.sqrt (isoSeq d hd j - 1))).card := by
  let R := Real.sqrt (isoSeq d hd j - 1)
  have hRnn : 0 ≤ R := Real.sqrt_nonneg _
  have hRsq : R ^ 2 = (latNormSq (isoEnum d hd j) : ℝ) := by
    dsimp only [R, isoSeq]; rw [add_sub_cancel_left, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hsub : (Finset.range (j + 1)).image (isoEnum d hd) ⊆ latBall d R := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
    rw [mem_latBall_iff hRnn, hRsq]
    have hmono := isoSeq_mono d hd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    unfold isoSeq at hmono; linarith
  calc j + 1 = (Finset.range (j + 1)).card := (Finset.card_range _).symm
    _ = ((Finset.range (j + 1)).image (isoEnum d hd)).card :=
        (Finset.card_image_of_injective _ (isoEnum d hd).injective).symm
    _ ≤ (latBall d R).card := Finset.card_le_card hsub

/-- **Lemma L7.2 (1) — Elementary Discrete-Cube Lattice Ratio (Zero Haar Measure):**
For all `d ≥ 1`, `R₁ > √d / 2`, and `R₂ ≥ 0`:
`N(R₂) * (R₁ - √d / 2)^d ≤ N°(R₁) * (R₂ + √d / 2)^d`. -/
lemma latBall_ratio_le {d : ℕ} (hd : 1 ≤ d) {R₁ R₂ : ℝ}
    (hR₁ : Real.sqrt (d : ℝ) / 2 < R₁) (hR₂ : 0 ≤ R₂) :
    ((latBall d R₂).card : ℝ) * (R₁ - Real.sqrt (d : ℝ) / 2) ^ d ≤
      ((latBallOpen d R₁).card : ℝ) * (R₂ + Real.sqrt (d : ℝ) / 2) ^ d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hR₁_pos : 0 < R₁ := lt_trans (div_pos (Real.sqrt_pos.mpr hd_pos) (by norm_num)) hR₁
  let L : ℝ := R₂ + Real.sqrt (d : ℝ) / 2
  let M : ℝ := R₁ - Real.sqrt (d : ℝ) / 2
  have hL : 0 < L := by dsimp only [L]; positivity
  have hM : 0 < M := sub_pos.mpr hR₁
  -- Key integer-cube packing step: for any `p, q : ℕ` (`p, q ≥ 1`) with `q * L < p * M`,
  -- `N(R₂) * q^d ≤ N°(R₁) * p^d`.
  have hrat : ∀ p q : ℕ, 1 ≤ p → 1 ≤ q → (q : ℝ) * L < (p : ℝ) * M →
      (latBall d R₂).card * q ^ d ≤ (latBallOpen d R₁).card * p ^ d := by
    intro p q hp hq hqp
    let Cq : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ : Fin d => Finset.Ico (-(q : ℤ)) (q : ℤ))
    let Cp : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ : Fin d => Finset.Ico (-(p : ℤ)) (p : ℤ))
    have hCq_card : Cq.card = (2 * q) ^ d := by
      dsimp only [Cq]; rw [Fintype.card_piFinset]
      have hc : (Finset.Ico (-(q : ℤ)) (q : ℤ)).card = 2 * q := by
        rw [Int.card_Ico]; omega
      simp [hc]
    have hCp_card : Cp.card = (2 * p) ^ d := by
      dsimp only [Cp]; rw [Fintype.card_piFinset]
      have hc : (Finset.Ico (-(p : ℤ)) (p : ℤ)).card = 2 * p := by
        rw [Int.card_Ico]; omega
      simp [hc]
    let Rbig : ℝ := 2 * (q : ℝ) * L
    have hRbig_nn : 0 ≤ Rbig := by dsimp only [Rbig]; positivity
    -- 1. Injection `(latBall d R₂) × Cq ↪ latBall d Rbig`
    let f : (Fin d → ℤ) × (Fin d → ℤ) → (Fin d → ℤ) :=
      fun kc r => (2 * (q : ℤ)) * kc.1 r + kc.2 r
    have hf_inj : Set.InjOn f ((latBall d R₂ ×ˢ Cq : Finset _) : Set _) := by
      rintro ⟨k₁, c₁⟩ h1 ⟨k₂, c₂⟩ h2 hEq
      have hc1 : ∀ r, -(q : ℤ) ≤ c₁ r ∧ c₁ r < (q : ℤ) := fun r =>
        Finset.mem_Ico.mp (Fintype.mem_piFinset.mp (Finset.mem_product.mp h1).2 r)
      have hc2 : ∀ r, -(q : ℤ) ≤ c₂ r ∧ c₂ r < (q : ℤ) := fun r =>
        Finset.mem_Ico.mp (Fintype.mem_piFinset.mp (Finset.mem_product.mp h2).2 r)
      have hpair : ∀ r, k₁ r = k₂ r ∧ c₁ r = c₂ r := fun r => by
        have hr := congr_fun hEq r; dsimp only [f] at hr
        have hq0 : (0 : ℤ) < 2 * (q : ℤ) := by omega
        have h1' := hc1 r; have h2' := hc2 r
        have hk : k₁ r = k₂ r := by nlinarith
        exact ⟨hk, by nlinarith⟩
      exact Prod.ext (funext fun r => (hpair r).1) (funext fun r => (hpair r).2)
    have hf_sub : (latBall d R₂ ×ˢ Cq).image f ⊆ latBall d Rbig := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨k, c⟩, hkc, rfl⟩
      rw [mem_latBall_iff hRbig_nn]
      have hk := (mem_latBall_iff hR₂).mp (Finset.mem_product.mp hkc).1
      have hc : ∀ r, ((c r).natAbs : ℝ) ≤ (q : ℝ) := fun r => by
        have hmem := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp (Finset.mem_product.mp hkc).2 r)
        dsimp only at hmem
        have hnat : (c r).natAbs ≤ q := by omega
        exact_mod_cast hnat
      have hnorm : Real.sqrt (latNormSq (f (k, c)) : ℝ) ≤ Rbig := by
        have hsum_eq : (latNormSq (f (k, c)) : ℝ) = ∑ r : Fin d,
          ((2 * (q : ℝ) * (k r : ℝ)) + (c r : ℝ)) ^ 2 := by
          unfold latNormSq; push_cast
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [int_natAbs_sq_cast]; dsimp only [f]; push_cast; rfl
        rw [hsum_eq]
        have htri := finset_norm_add_le (fun r => 2 * (q : ℝ) * (k r : ℝ)) (fun r => (c r : ℝ))
        have hA : Real.sqrt (∑ r : Fin d, (2 * (q : ℝ) * (k r : ℝ)) ^ 2) ≤ 2 * (q : ℝ) * R₂ := by
          have heq : ∑ r : Fin d,
            (2 * (q : ℝ) * (k r : ℝ)) ^ 2 = (2 * (q : ℝ)) ^ 2 * (latNormSq k : ℝ) := by
            unfold latNormSq; push_cast; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by rw [int_natAbs_sq_cast]; ring
          rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
          exact mul_le_mul_of_nonneg_left
            ((Real.sqrt_le_sqrt hk).trans_eq (Real.sqrt_sq hR₂)) (by positivity)
        have hB : Real.sqrt (∑ r : Fin d, (c r : ℝ) ^ 2) ≤ (q : ℝ) * Real.sqrt (d : ℝ) := by
          have hle : ∑ r : Fin d, (c r : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 * (d : ℝ) := by
            calc ∑ r : Fin d, (c r : ℝ) ^ 2
                = ∑ r : Fin d, ((c r).natAbs : ℝ) ^ 2 :=
                  Finset.sum_congr rfl fun r _ => (int_natAbs_sq_cast (c r)).symm
              _ ≤ ∑ _r : Fin d, (q : ℝ) ^ 2 := Finset.sum_le_sum fun r _ =>
                  pow_le_pow_left₀ (Nat.cast_nonneg _) (hc r) 2
              _ = (q : ℝ) ^ 2 * (d : ℝ) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
          calc Real.sqrt (∑ r : Fin d, (c r : ℝ) ^ 2)
              ≤ Real.sqrt ((q : ℝ) ^ 2 * (d : ℝ)) := Real.sqrt_le_sqrt hle
            _ = (q : ℝ) * Real.sqrt (d : ℝ) := by
                rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
        calc Real.sqrt (∑ r : Fin d, (2 * (q : ℝ) * (k r : ℝ) + (c r : ℝ)) ^ 2)
            ≤ 2 * (q : ℝ) * R₂ + (q : ℝ) * Real.sqrt (d : ℝ) := htri.trans (add_le_add hA hB)
          _ = Rbig := by dsimp only [Rbig, L]; ring
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm 2
      rwa [Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
    have hlow : (latBall d R₂).card * (2 * q) ^ d ≤ (latBall d Rbig).card := by
      calc (latBall d R₂).card * (2 * q) ^ d
          = (latBall d R₂ ×ˢ Cq).card := by rw [Finset.card_product, hCq_card]
        _ = ((latBall d R₂ ×ˢ Cq).image f).card := (Finset.card_image_of_injOn hf_inj).symm
        _ ≤ (latBall d Rbig).card := Finset.card_le_card hf_sub
    -- 2. Covering `latBall d Rbig ⊆ image g (latBallOpen d R₁ × Cp)`
    let g : (Fin d → ℤ) × (Fin d → ℤ) → (Fin d → ℤ) :=
      fun kc r => (2 * (p : ℤ)) * kc.1 r + kc.2 r
    have hg_cov : latBall d Rbig ⊆ (latBallOpen d R₁ ×ˢ Cp).image g := by
      intro x hx
      have hx_norm := (mem_latBall_iff hRbig_nn).mp hx
      let k : Fin d → ℤ := fun r => (x r + (p : ℤ)) / (2 * (p : ℤ))
      let c : Fin d → ℤ := fun r => (x r + (p : ℤ)) % (2 * (p : ℤ)) - (p : ℤ)
      have hdecomp : ∀ r, g (k, c) r = x r := fun r => by
        dsimp only [g, k, c]
        have hdiv := Int.mul_ediv_add_emod (x r + (p : ℤ)) (2 * (p : ℤ))
        omega
      have hc_mem : c ∈ Cp := by
        dsimp only [Cp]; rw [Fintype.mem_piFinset]; intro r
        rw [Finset.mem_Ico]; dsimp only [c]
        have hpos2p : (0 : ℤ) < 2 * (p : ℤ) := by omega
        have h1 := Int.emod_nonneg (x r + (p : ℤ)) hpos2p.ne'
        have h2 := Int.emod_lt_of_pos (x r + (p : ℤ)) hpos2p
        omega
      have hk_mem : k ∈ latBallOpen d R₁ := by
        rw [mem_latBallOpen_iff hR₁_pos]
        have h2p_norm : Real.sqrt ((2 * (p : ℝ)) ^ 2 * (latNormSq k : ℝ)) < 2 * (p : ℝ) * R₁ := by
          have heq : (2 * (p : ℝ)) ^ 2 * (latNormSq k : ℝ) = ∑ r : Fin d,
            ((x r : ℝ) + (-(c r : ℝ))) ^ 2 := by
            unfold latNormSq; push_cast; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            have hr : (2 * (p : ℝ)) * (k r : ℝ) = (x r : ℝ) + (-(c r : ℝ)) := by
              have h := hdecomp r; dsimp only [g] at h
              have hR : (2 * (p : ℝ)) * (k r : ℝ) + (c r : ℝ) = (x r : ℝ) := by exact_mod_cast h
              linarith
            rw [int_natAbs_sq_cast, ← mul_pow, hr]
          rw [heq]
          have htri := finset_norm_add_le (fun r => (x r : ℝ)) (fun r => -(c r : ℝ))
          have hX : Real.sqrt (∑ r : Fin d, (x r : ℝ) ^ 2) ≤ Rbig := by
            have hx_eq : ∑ r : Fin d, (x r : ℝ) ^ 2 = (latNormSq x : ℝ) := by
              unfold latNormSq; push_cast
              refine Finset.sum_congr rfl fun r _ => (int_natAbs_sq_cast (x r)).symm
            rw [hx_eq]
            exact (Real.sqrt_le_sqrt hx_norm).trans_eq (Real.sqrt_sq hRbig_nn)
          have hC : Real.sqrt (∑ r : Fin d, (-(c r : ℝ)) ^ 2) ≤ (p : ℝ) * Real.sqrt (d : ℝ) := by
            have hle : ∑ r : Fin d, (-(c r : ℝ)) ^ 2 ≤ (p : ℝ) ^ 2 * (d : ℝ) := by
              calc ∑ r : Fin d, (-(c r : ℝ)) ^ 2
                  = ∑ r : Fin d, ((c r).natAbs : ℝ) ^ 2 :=
                    Finset.sum_congr rfl fun r _ =>
                      by rw [neg_sq]; exact (int_natAbs_sq_cast (c r)).symm
                _ ≤ ∑ _r : Fin d, (p : ℝ) ^ 2 := Finset.sum_le_sum fun r _ => by
                    have hmem := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hc_mem r)
                    have hnat : (c r).natAbs ≤ p := by omega
                    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hnat) 2
                _ = (p : ℝ) ^ 2 * (d : ℝ) := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                      mul_comm]
            calc Real.sqrt (∑ r : Fin d, (-(c r : ℝ)) ^ 2)
                ≤ Real.sqrt ((p : ℝ) ^ 2 * (d : ℝ)) := Real.sqrt_le_sqrt hle
              _ = (p : ℝ) * Real.sqrt (d : ℝ) := by
                  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
          calc Real.sqrt (∑ r : Fin d, ((x r : ℝ) + -(c r : ℝ)) ^ 2)
              ≤ Rbig + (p : ℝ) * Real.sqrt (d : ℝ) := htri.trans (add_le_add hX hC)
            _ < 2 * (p : ℝ) * M + (p : ℝ) * Real.sqrt (d : ℝ) := by dsimp only [Rbig]; linarith
            _ = 2 * (p : ℝ) * R₁ := by dsimp only [M]; ring
        have hsq := pow_lt_pow_left₀ h2p_norm (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
        rw [Real.sq_sqrt (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))] at hsq
        have hsq' : (2 * (p : ℝ)) ^ 2 * (latNormSq k : ℝ) < (2 * (p : ℝ)) ^ 2 * R₁ ^ 2 := by
          nlinarith
        exact lt_of_mul_lt_mul_left hsq' (sq_nonneg (2 * (p : ℝ)))
      exact Finset.mem_image.mpr ⟨(k, c), Finset.mem_product.mpr ⟨hk_mem, hc_mem⟩, funext hdecomp⟩
    have hup : (latBall d Rbig).card ≤ (latBallOpen d R₁).card * (2 * p) ^ d := by
      calc (latBall d Rbig).card
          ≤ ((latBallOpen d R₁ ×ˢ Cp).image g).card := Finset.card_le_card hg_cov
        _ ≤ (latBallOpen d R₁ ×ˢ Cp).card := Finset.card_image_le
        _ = (latBallOpen d R₁).card * (2 * p) ^ d := by rw [Finset.card_product, hCp_card]
    have hcomb := hlow.trans hup
    rw [mul_pow, mul_pow] at hcomb
    have h2d : 0 < 2 ^ d := by positivity
    have hcomb' : 2 ^ d * ((latBall d R₂).card * q ^ d) ≤
      2 ^ d * ((latBallOpen d R₁).card * p ^ d) := by
      linarith
    exact Nat.le_of_mul_le_mul_left hcomb' h2d
  -- Take rational approximations `p / q → (L / M)⁺`
  have hdiv_le : ((latBall d R₂).card : ℝ) ≤ ((latBallOpen d R₁).card : ℝ) * (L / M) ^ d := by
    have hε : ∀ ε : ℝ, 0 < ε →
      ((latBall d R₂).card : ℝ) ≤ ((latBallOpen d R₁).card : ℝ) * (L / M + ε) ^ d := by
      intro ε hε
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show L / M < L / M + ε by linarith)
      have hr_pos : (0 : ℚ) < r := by
        have : (0 : ℝ) < (r : ℝ) := lt_trans (div_pos hL hM) hr1
        exact_mod_cast this
      have hp : 1 ≤ r.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hr_pos).ne'
      have hq : 1 ≤ r.den := r.pos
      have hr_eq : (r : ℝ) = (r.num.natAbs : ℝ) / (r.den : ℝ) := by
        rw [Rat.cast_def]
        have hnum : (r.num : ℝ) = (r.num.natAbs : ℝ) := by
          rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_pos.mpr hr_pos).le]
        rw [hnum]
      have hqp : (r.den : ℝ) * L < (r.num.natAbs : ℝ) * M := by
        rw [hr_eq, div_lt_div_iff₀ hM (by exact_mod_cast hq)] at hr1
        linarith
      have hnat := hrat r.num.natAbs r.den hp hq hqp
      have hreal : ((latBall d R₂).card : ℝ) * (r.den : ℝ) ^ d ≤
          ((latBallOpen d R₁).card : ℝ) * (r.num.natAbs : ℝ) ^ d := by exact_mod_cast hnat
      have hdiv : ((latBall d R₂).card : ℝ) ≤
        ((latBallOpen d R₁).card : ℝ) * ((r.num.natAbs : ℝ) / (r.den : ℝ)) ^ d := by
        rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos (by exact_mod_cast hq) d)]
        exact hreal
      rw [← hr_eq] at hdiv
      exact hdiv.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by
        positivity) hr2.le d) (Nat.cast_nonneg _))
    have hlim : Tendsto (fun k : ℕ => ((latBallOpen d R₁).card : ℝ) * (L / M + ((k : ℝ) + 1)⁻¹) ^ d)
        atTop (𝓝 (((latBallOpen d R₁).card : ℝ) * (L / M) ^ d)) := by
      have h0 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R :=
          ℝ)).atTop_add tendsto_const_nhds)
      have hadd : Tendsto (fun k : ℕ => L / M + ((k : ℝ) + 1)⁻¹) atTop (𝓝 (L / M)) := by
        simpa using tendsto_const_nhds.add h0
      exact (hadd.pow d).const_mul _
    exact ge_of_tendsto hlim (Eventually.of_forall fun k => hε _ (by positivity))
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hM d)] at hdiv_le
  exact hdiv_le

/-- **Lemma L7.2 (2) — Global Polynomial Sandwich on `ℤ^d` (all `D ≥ 1`):**
`(1/9) D^{2/d} ≤ isoSeq (D - 1) ≤ 5 d D^{2/d}`, plus `D ≤ (3 √(isoSeq (D - 1) - 1))^d` for `D ≥
2`. -/
lemma isoSeq_sandwich {d : ℕ} (hd : 1 ≤ d) {D : ℕ} (hD : 1 ≤ D) :
    (1 / 9 : ℝ) * rpow (D : ℝ) (2 / (d : ℝ)) ≤ isoSeq d hd (D - 1) ∧
    isoSeq d hd (D - 1) ≤ 5 * (d : ℝ) * rpow (D : ℝ) (2 / (d : ℝ)) ∧
    (2 ≤ D → (D : ℝ) ≤ (3 * Real.sqrt (isoSeq d hd (D - 1) - 1)) ^ d) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  let R := Real.sqrt (isoSeq d hd (D - 1) - 1)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = isoSeq d hd (D - 1) - 1 := by
    have h1 : 1 ≤ isoSeq d hd (D - 1) := isoSeq_zero d hd ▸ isoSeq_mono d hd (Nat.zero_le _)
    exact Real.sq_sqrt (by linarith)
  have hcard_box : ∀ r : ℝ, 0 ≤ r → ((latBall d r).card : ℝ) ≤ (2 * r + 1) ^ d := by
    intro r hr
    let N : ℕ := Nat.floor r
    have hsub : latBall d r ⊆ Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(N : ℤ)) (N : ℤ)) :=
      by
      intro k hk
      rw [Fintype.mem_piFinset]; intro i
      rw [Finset.mem_Icc]
      have hsq := (mem_latBall_iff hr).mp hk
      have hnat : (k i).natAbs ^ 2 ≤ latNormSq k := Finset.single_le_sum
        (f := fun j : Fin d => (k j).natAbs ^ 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hle : ((k i).natAbs : ℝ) ≤ r := by
        have : ((k i).natAbs : ℝ) ^ 2 ≤ r ^ 2 := (by
          exact_mod_cast hnat : ((k i).natAbs : ℝ) ^ 2 ≤ _).trans hsq
        nlinarith [Nat.cast_nonneg (α := ℝ) (k i).natAbs]
      have hN : (k i).natAbs ≤ N := Nat.le_floor hle
      exact int_Icc_of_natAbs_le hN
    have hcard_le : (latBall d r).card ≤ (2 * N + 1) ^ d := by
      calc (latBall d r).card
          ≤ (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(N : ℤ)) (N : ℤ))).card :=
            Finset.card_le_card hsub
        _ = (2 * N + 1) ^ d := by
            rw [Fintype.card_piFinset]
            have hc : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
              rw [Int.card_Icc]; omega
            simp [hc]
    calc ((latBall d r).card : ℝ)
        ≤ ((2 * N + 1 : ℕ) : ℝ) ^ d := by exact_mod_cast hcard_le
      _ ≤ (2 * r + 1) ^ d := by
          apply pow_le_pow_left₀ (by positivity)
          push_cast; linarith [Nat.floor_le hr]
  have hge2_bound : 2 ≤ D → (D : ℝ) ≤ (3 * R) ^ d := by
    intro hD2
    have hR1 : 1 ≤ R := by
      have ha2 : 2 ≤ isoSeq d hd (D - 1) := isoSeq_one d hd ▸ isoSeq_mono d hd (by omega)
      have : 1 ≤ R ^ 2 := by linarith
      nlinarith
    have h1 : (D : ℝ) ≤ ((latBall d R).card : ℝ) := by
      have := index_succ_le_latBall_card hd (D - 1)
      rw [Nat.sub_add_cancel hD] at this; exact_mod_cast this
    calc (D : ℝ) ≤ ((latBall d R).card : ℝ) := h1
      _ ≤ (2 * R + 1) ^ d := hcard_box R hR_nn
      _ ≤ (3 * R) ^ d := pow_le_pow_left₀ (by linarith) (by linarith) d
  -- Lower bound `(1/9) D^{2/d} ≤ isoSeq (D - 1)`
  have hlow : (1 / 9 : ℝ) * rpow (D : ℝ) (2 / (d : ℝ)) ≤ isoSeq d hd (D - 1) := by
    by_cases hD1 : D = 1
    · subst hD1; simp [isoSeq_zero, one_rpow]; norm_num
    · have hD2 : 2 ≤ D := by omega
      have h3R := hge2_bound hD2
      have hR_ge : rpow (D : ℝ) (1 / (d : ℝ)) ≤ 3 * R := by
        have hpos3R : 0 < 3 * R := by
          have : 0 < (3 * R) ^ d := lt_of_lt_of_le hD_pos h3R
          by_contra h; push Not at h
          have : 3 * R = 0 := le_antisymm h (by linarith)
          rw [this, zero_pow (by omega)] at h3R; linarith
        calc rpow (D : ℝ) (1 / (d : ℝ))
            ≤ rpow ((3 * R) ^ d) (1 / (d : ℝ)) := rpow_le_rpow hD_pos h3R (by positivity)
          _ = 3 * R := by
              rw [← rpow_natCast hpos3R d, rpow_mul hpos3R, mul_one_div_cancel hd_pos.ne',
                rpow_one hpos3R]
      have hsq := pow_le_pow_left₀ (rpow_nonneg hD_pos _) hR_ge 2
      rw [← rpow_two (rpow_pos hD_pos _), rpow_mul hD_pos,
        show 1 / (d : ℝ) * 2 = 2 / (d : ℝ) by ring] at hsq
      linarith
  -- Upper bound `isoSeq (D - 1) ≤ 5 d D^{2/d}`
  have hup : isoSeq d hd (D - 1) ≤ 5 * (d : ℝ) * rpow (D : ℝ) (2 / (d : ℝ)) := by
    let M : ℕ := Nat.ceil (rpow (D : ℝ) (1 / (d : ℝ)))
    have hM1 : 1 ≤ M := by
      have : (1 : ℝ) ≤ rpow (D : ℝ) (1 / (d : ℝ)) := by
        calc (1 : ℝ) = rpow 1 (1 / (d : ℝ)) := (one_rpow _).symm
          _ ≤ rpow (D : ℝ) (1 / (d : ℝ)) := rpow_le_rpow zero_lt_one (by exact_mod_cast hD) (by
            positivity)
      exact_mod_cast this.trans (Nat.le_ceil _)
    have hM_le : (M : ℝ) ≤ 2 * rpow (D : ℝ) (1 / (d : ℝ)) := by
      have hlt := Nat.ceil_lt_add_one (rpow_nonneg hD_pos (1 / (d : ℝ)))
      have hge1 : (1 : ℝ) ≤ rpow (D : ℝ) (1 / (d : ℝ)) := by
        calc (1 : ℝ) = rpow 1 (1 / (d : ℝ)) := (one_rpow _).symm
          _ ≤ rpow (D : ℝ) (1 / (d : ℝ)) := rpow_le_rpow zero_lt_one (by exact_mod_cast hD) (by
            positivity)
      linarith
    let Box : Finset (Fin d → ℤ) :=
      Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(M : ℤ)) (M : ℤ))
    have hBox_card : D < Box.card := by
      have hc : Box.card = (2 * M + 1) ^ d := by
        dsimp only [Box]; rw [Fintype.card_piFinset]
        have h1 : (Finset.Icc (-(M : ℤ)) (M : ℤ)).card = 2 * M + 1 := by rw [Int.card_Icc]; omega
        simp [h1]
      rw [hc]
      have hD_le : (D : ℝ) ≤ (M : ℝ) ^ d := by
        calc (D : ℝ) = rpow (rpow (D : ℝ) (1 / (d : ℝ))) (d : ℝ) := by
              rw [rpow_mul hD_pos, one_div_mul_cancel hd_pos.ne', rpow_one hD_pos]
          _ ≤ rpow (M : ℝ) (d : ℝ) := rpow_le_rpow (rpow_pos hD_pos _) (Nat.le_ceil _) hd_pos.le
          _ = (M : ℝ) ^ d := rpow_natCast (by exact_mod_cast (by omega : 0 < M)) d
      have hlt : (M : ℝ) ^ d < ((2 * M + 1 : ℕ) : ℝ) ^ d :=
        pow_lt_pow_left₀ (by push_cast; linarith [show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM1])
          (Nat.cast_nonneg M) (by omega)
      exact_mod_cast lt_of_le_of_lt hD_le hlt
    have hex : ∃ k ∈ Box, D - 1 ≤ (isoEnum d hd).symm k := by
      by_contra hall; push Not at hall
      have hsub : Box.image (isoEnum d hd).symm ⊆ Finset.range (D - 1) := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
        exact Finset.mem_range.mpr (hall k hk)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (isoEnum d hd).symm.injective,
        Finset.card_range] at hcard
      omega
    rcases hex with ⟨k, hk, hidx⟩
    have hmono := isoSeq_mono d hd hidx
    have hk_eq : isoSeq d hd ((isoEnum d hd).symm k) = 1 + (latNormSq k : ℝ) := by
      unfold isoSeq; simp
    rw [hk_eq] at hmono
    have hk_norm : (latNormSq k : ℝ) ≤ (d : ℝ) * (M : ℝ) ^ 2 := by
      unfold latNormSq; push_cast
      calc ∑ r : Fin d, ((k r).natAbs : ℝ) ^ 2
          ≤ ∑ _r : Fin d, (M : ℝ) ^ 2 := Finset.sum_le_sum fun r _ => by
            have hmem := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hk r)
            have hnat : (k r).natAbs ≤ M := by omega
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hnat) 2
        _ = (d : ℝ) * (M : ℝ) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hM2 : (M : ℝ) ^ 2 ≤ 4 * rpow (D : ℝ) (2 / (d : ℝ)) := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le 2
      rw [mul_pow, ← rpow_two (rpow_pos hD_pos _), rpow_mul hD_pos,
        show 1 / (d : ℝ) * 2 = 2 / (d : ℝ) by ring] at this
      linarith
    have hge1 : (1 : ℝ) ≤ (d : ℝ) * rpow (D : ℝ) (2 / (d : ℝ)) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hr1 : (1 : ℝ) ≤ rpow (D : ℝ) (2 / (d : ℝ)) := by
        calc (1 : ℝ) = rpow 1 (2 / (d : ℝ)) := (one_rpow _).symm
          _ ≤ rpow (D : ℝ) (2 / (d : ℝ)) := rpow_le_rpow zero_lt_one (by exact_mod_cast hD) (by
            positivity)
      nlinarith
    nlinarith
  exact ⟨hlow, hup, hge2_bound⟩

/-- Exact doubling threshold `m_min(d)` for Lemma L7.2(3). -/
noncomputable def mMinIso (d : ℕ) : ℕ :=
  Nat.ceil ((d : ℝ) * rlog2 (2 * (4 * (d : ℝ) * Real.sqrt (d : ℝ) / rlog 2) + 1)) + 1


end IsotropicNoncompact
end SolveAll.AdaptiveMinimaxNonparametricTesting

end

end Papers.adaptive_minimax_testing
