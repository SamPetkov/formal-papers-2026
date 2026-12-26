module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Local Charge Fluctuations and a Screening Bound for the Lieb-Oxford Constant",
Hexagon 2612.03324v1 (2026), https://hexagonmath.org/2612.03324v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/lieb-oxford-screening/tree/98e163b25435f85fc38aae70f351b424f0ceaa53
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Exact Cubic Certificate for the Continuous Slope-Cost Function `c_min(d)` and `c_eff(d)`

Author: Samuil Petkov

This module gives a 100% self-contained Lean 4 kernel proof of Lemma 2.3 from our Lieb–Oxford
upper-bound proof:

1. `slopeCost_eq_decomp`, `slopeCost_pos`, `slopeCost_antitone_d`:
   Algebraic positivity and monotonicity in `d ∈ (0, 1)` of
   `slopeCost d u = 1 / (d * u) + ((1 - d) / d) * (2 * u ^ 2 - 3 * u)`.
2. `cubic_certificate_identity`, `cubic_certificate_nonneg`, `cMin_ge_of_cubic_cert`:
   The exact two-line cubic polynomial certificate proving that for any `d ∈ (0, 1)` and any
   witness `u₀ > 0` satisfying `4 * (1 - d) * u₀ ^ 3 - 3 * (1 - d) * u₀ ^ 2 ≥ 1`,
   the lower bound `cMin d ≥ (2 / u₀ - 2 * (1 - d) * u₀ ^ 2) / d` holds unconditionally.
3. `cMin_antitone`, `cEff_antitone`, `cEff_le_convex_comb`:
   Monotonicity of `cEff d = min (2/3) ((4/3) * cMin d)` on `[0, 1]` and the convex-combination
   bridge `(1 - tc) * (2/3) + tc * ((4/3) * cMin d) ≥ cEff d` for `tc ∈ [0, 1]`.
4. Concrete kernel-verified slope-ladder certificates matching `lts/run.py`:
   - `cEff_eq_two_thirds_at_098`: `cEff ((49/50)^2) = 2/3` (strictly beating Pálsson's `4/9`).
   - `cEff_eq_two_thirds_le_099`: `cEff d = 2/3` for all `d ∈ [0, (99/100)^2]`, certifying all
     eight ladder nodes `σ ≤ 0.99` simultaneously.
   - `cEff_ge_at_0996`, `cEff_ge_at_0999`, `cEff_ge_at_09998`: exact rational lower bounds at the
     remaining steep-slope ladder nodes.
-/

namespace Papers.lieb_oxford_screening

@[expose] public section

namespace LiebOxford

/-- Pointwise slope-cost integrand `1 / (d * u) + ((1 - d) / d) * (2 * u^2 - 3 * u)`. -/
noncomputable def slopeCost (d u : ℝ) : ℝ :=
  1 / (d * u) + ((1 - d) / d) * (2 * u ^ 2 - 3 * u)

/-- Exact algebraic decomposition exposing monotonicity in `d` via `(u - 1)^2 (2 u + 1) / u ≥ 0`. -/
theorem slopeCost_eq_decomp {d u : ℝ} (hd : d ≠ 0) (hu : u ≠ 0) :
    slopeCost d u = (1 / d) * ((u - 1) ^ 2 * (2 * u + 1) / u) + (3 * u - 2 * u ^ 2) := by
  unfold slopeCost
  field_simp [hd, hu]
  ring

/-- Single-fraction positivity representation of `slopeCost d u`. -/
theorem slopeCost_eq_div {d u : ℝ} (hd : d ≠ 0) (hu : u ≠ 0) :
    slopeCost d u = (d + (1 - d) * (u - 1) ^ 2 * (2 * u + 1)) / (d * u) := by
  unfold slopeCost
  field_simp [hd, hu]
  ring

/-- Strict positivity of `slopeCost d u` for `d ∈ (0, 1)` and `u > 0`. -/
theorem slopeCost_pos {d u : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hu : 0 < u) :
    0 < slopeCost d u := by
  rw [slopeCost_eq_div hd0.ne' hu.ne']
  have h1d : 0 < 1 - d := sub_pos.mpr hd1
  have hterm : 0 ≤ (1 - d) * (u - 1) ^ 2 * (2 * u + 1) := by positivity
  have hnum : 0 < d + (1 - d) * (u - 1) ^ 2 * (2 * u + 1) := by linarith
  have hden : 0 < d * u := mul_pos hd0 hu
  exact div_pos hnum hden

/-- At `u = 1`, `slopeCost d 1 = 1` for every `d ≠ 0`. -/
theorem slopeCost_at_one {d : ℝ} (hd : d ≠ 0) : slopeCost d 1 = 1 := by
  unfold slopeCost
  field_simp [hd]
  ring

/-- `slopeCost d u` is antitone (nonincreasing) in `d > 0` for every fixed `u > 0`. -/
theorem slopeCost_antitone_d {d₁ d₂ u : ℝ} (hd₁ : 0 < d₁) (hd₁₂ : d₁ ≤ d₂) (hu : 0 < u) :
    slopeCost d₂ u ≤ slopeCost d₁ u := by
  have hd₂ : 0 < d₂ := lt_of_lt_of_le hd₁ hd₁₂
  have hdiff : slopeCost d₁ u - slopeCost d₂ u =
      ((d₂ - d₁) * (u - 1) ^ 2 * (2 * u + 1)) / (d₁ * d₂ * u) := by
    unfold slopeCost
    field_simp [hd₁.ne', hd₂.ne', hu.ne']
    ring
  have hsub : 0 ≤ d₂ - d₁ := sub_nonneg.mpr hd₁₂
  have hnn : 0 ≤ ((d₂ - d₁) * (u - 1) ^ 2 * (2 * u + 1)) / (d₁ * d₂ * u) := by positivity
  linarith

/-- **Exact two-line cubic certificate identity (Lemma 2.3(2)).** -/
theorem cubic_certificate_identity {d u u₀ : ℝ} (hu₀ : u₀ ≠ 0) :
    2 * (1 - d) * u ^ 3 - 3 * (1 - d) * u ^ 2 - (2 / u₀ - 2 * (1 - d) * u₀ ^ 2) * u + 1 =
      (u - u₀) ^ 2 * (2 * (1 - d) * u + 1 / u₀ ^ 2) +
        u ^ 2 * (4 * (1 - d) * u₀ - 3 * (1 - d) - 1 / u₀ ^ 2) := by
  field_simp [hu₀]
  ring

/-- Nonnegativity of the certified cubic polynomial for all `u > 0` whenever
`4 (1 - d) u₀^3 - 3 (1 - d) u₀^2 ≥ 1`. -/
theorem cubic_certificate_nonneg {d u u₀ : ℝ} (hd1 : d ≤ 1) (hu : 0 < u) (hu₀ : 0 < u₀)
    (hcert : 1 ≤ 4 * (1 - d) * u₀ ^ 3 - 3 * (1 - d) * u₀ ^ 2) :
    0 ≤ 2 * (1 - d) * u ^ 3 - 3 * (1 - d) * u ^ 2 - (2 / u₀ - 2 * (1 - d) * u₀ ^ 2) * u + 1 := by
  have hu₀_sq : 0 < u₀ ^ 2 := sq_pos_of_pos hu₀
  have hrem_eq : 4 * (1 - d) * u₀ - 3 * (1 - d) - 1 / u₀ ^ 2 =
      (4 * (1 - d) * u₀ ^ 3 - 3 * (1 - d) * u₀ ^ 2 - 1) / u₀ ^ 2 := by
    field_simp [hu₀.ne']
  have hrem_nn : 0 ≤ 4 * (1 - d) * u₀ - 3 * (1 - d) - 1 / u₀ ^ 2 := by
    rw [hrem_eq]
    exact div_nonneg (by linarith) (le_of_lt hu₀_sq)
  have h1d : 0 ≤ 1 - d := sub_nonneg.mpr hd1
  rw [cubic_certificate_identity hu₀.ne']
  positivity

/-- Pointwise lower bound on `slopeCost d u` from any valid witness `u₀ > 0`. -/
theorem slopeCost_ge_of_cubic_cert {d u u₀ : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    (hu : 0 < u) (hu₀ : 0 < u₀)
    (hcert : 1 ≤ 4 * (1 - d) * u₀ ^ 3 - 3 * (1 - d) * u₀ ^ 2) :
    (2 / u₀ - 2 * (1 - d) * u₀ ^ 2) / d ≤ slopeCost d u := by
  have hdiff : slopeCost d u - (2 / u₀ - 2 * (1 - d) * u₀ ^ 2) / d =
      (2 * (1 - d) * u ^ 3 - 3 * (1 - d) * u ^ 2 -
        (2 / u₀ - 2 * (1 - d) * u₀ ^ 2) * u + 1) / (d * u) := by
    unfold slopeCost
    field_simp [hd0.ne', hu.ne', hu₀.ne']
    ring
  have hnum : 0 ≤ 2 * (1 - d) * u ^ 3 - 3 * (1 - d) * u ^ 2 -
      (2 / u₀ - 2 * (1 - d) * u₀ ^ 2) * u + 1 :=
    cubic_certificate_nonneg (le_of_lt hd1) hu hu₀ hcert
  have hden : 0 ≤ d * u := le_of_lt (mul_pos hd0 hu)
  have hnn : 0 ≤ slopeCost d u - (2 / u₀ - 2 * (1 - d) * u₀ ^ 2) / d := by
    rw [hdiff]
    exact div_nonneg hnum hden
  linarith

/-- Continuous slope-cost infimum `c_min(d) = inf_{u > 0} slopeCost d u`. -/
noncomputable def cMin (d : ℝ) : ℝ :=
  sInf (Set.range (fun u : {x : ℝ // 0 < x} => slopeCost d u.val))

lemma slopeCost_range_nonempty (d : ℝ) :
    (Set.range (fun u : {x : ℝ // 0 < x} => slopeCost d u.val)).Nonempty :=
  ⟨slopeCost d 1, ⟨1, zero_lt_one⟩, rfl⟩

lemma slopeCost_range_bddBelow {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    BddBelow (Set.range (fun u : {x : ℝ // 0 < x} => slopeCost d u.val)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨⟨u, hu⟩, rfl⟩
  exact le_of_lt (slopeCost_pos hd0 hd1 hu)

/-- `0 ≤ cMin d` for every `d ∈ (0, 1)`. -/
theorem cMin_nonneg {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) : 0 ≤ cMin d := by
  apply le_csInf (slopeCost_range_nonempty d)
  rintro _ ⟨⟨u, hu⟩, rfl⟩
  exact le_of_lt (slopeCost_pos hd0 hd1 hu)

/-- `cMin d ≤ 1` for every `d ∈ (0, 1)` (witnessed by `u = 1`). -/
theorem cMin_le_one {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) : cMin d ≤ 1 := by
  have hmem : (1 : ℝ) ∈ Set.range (fun u : {x : ℝ // 0 < x} => slopeCost d u.val) :=
    ⟨⟨1, zero_lt_one⟩, slopeCost_at_one hd0.ne'⟩
  exact csInf_le (slopeCost_range_bddBelow hd0 hd1) hmem

/-- **Master Cubic Certificate Theorem for `cMin d` (Lemma 2.3(2)).** -/
theorem cMin_ge_of_cubic_cert {d u₀ : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hu₀ : 0 < u₀)
    (hcert : 1 ≤ 4 * (1 - d) * u₀ ^ 3 - 3 * (1 - d) * u₀ ^ 2) :
    (2 / u₀ - 2 * (1 - d) * u₀ ^ 2) / d ≤ cMin d := by
  apply le_csInf (slopeCost_range_nonempty d)
  rintro _ ⟨⟨u, hu⟩, rfl⟩
  exact slopeCost_ge_of_cubic_cert hd0 hd1 hu hu₀ hcert

/-- `cMin` is antitone (nonincreasing) on `(0, 1)`. -/
theorem cMin_antitone {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₁₂ : d₁ ≤ d₂) (hd₂ : d₂ < 1) :
    cMin d₂ ≤ cMin d₁ := by
  have hd₂_pos : 0 < d₂ := lt_of_lt_of_le hd₁ hd₁₂
  apply le_csInf (slopeCost_range_nonempty d₁)
  rintro _ ⟨⟨u, hu⟩, rfl⟩
  have hle : cMin d₂ ≤ slopeCost d₂ u :=
    csInf_le (slopeCost_range_bddBelow hd₂_pos hd₂) ⟨⟨u, hu⟩, rfl⟩
  exact le_trans hle (slopeCost_antitone_d hd₁ hd₁₂ hu)

/-- Effective differential slope coefficient `c_eff(d) = min(2/3, (4/3) c_min(d))` on `[0, 1]`,
with boundary values `c_eff(0) = 2/3` and `c_eff(1) = 0`. -/
noncomputable def cEff (d : ℝ) : ℝ :=
  if d ≤ 0 then (2 : ℝ) / 3
  else if 1 ≤ d then 0
  else min ((2 : ℝ) / 3) ((4 : ℝ) / 3 * cMin d)

theorem cEff_nonneg (d : ℝ) : 0 ≤ cEff d := by
  unfold cEff
  split_ifs with h0 h1
  · norm_num
  · norm_num
  · push Not at h0 h1
    have hcm : 0 ≤ cMin d := cMin_nonneg h0 h1
    exact le_min (by norm_num) (by linarith)

theorem cEff_le_two_thirds (d : ℝ) : cEff d ≤ (2 : ℝ) / 3 := by
  unfold cEff
  split_ifs
  · exact le_rfl
  · norm_num
  · exact min_le_left _ _

/-- `cEff` is antitone (nonincreasing) across all of `[0, 1]` (Lemma 2.3(1)). -/
theorem cEff_antitone {d₁ d₂ : ℝ} (_hd₁ : 0 ≤ d₁) (hd₁₂ : d₁ ≤ d₂) (_hd₂ : d₂ ≤ 1) :
    cEff d₂ ≤ cEff d₁ := by
  by_cases h10 : d₁ ≤ 0
  · have heq : cEff d₁ = (2 : ℝ) / 3 := by
      unfold cEff
      rw [ite_eq_left h10]
    rw [heq]
    exact cEff_le_two_thirds d₂
  · push Not at h10
    have h20 : 0 < d₂ := lt_of_lt_of_le h10 hd₁₂
    by_cases h21 : 1 ≤ d₂
    · have heq : cEff d₂ = 0 := by
        unfold cEff
        rw [ite_eq_right (not_le.mpr h20), ite_eq_left h21]
      rw [heq]
      exact cEff_nonneg d₁
    · push Not at h21
      have h11 : d₁ < 1 := lt_of_le_of_lt hd₁₂ h21
      have heq1 : cEff d₁ = min ((2 : ℝ) / 3) ((4 : ℝ) / 3 * cMin d₁) := by
        unfold cEff
        rw [ite_eq_right (not_le.mpr h10), ite_eq_right (not_le.mpr h11)]
      have heq2 : cEff d₂ = min ((2 : ℝ) / 3) ((4 : ℝ) / 3 * cMin d₂) := by
        unfold cEff
        rw [ite_eq_right (not_le.mpr h20), ite_eq_right (not_le.mpr h21)]
      rw [heq1, heq2]
      have hcm : cMin d₂ ≤ cMin d₁ := cMin_antitone h10 hd₁₂ h21
      exact le_min (min_le_left _ _) (le_trans (min_le_right _ _) (by linarith))

/-- Convex-combination bound from Lemma 2.3(1): for `tc ∈ [0, 1]` and `d ∈ (0, 1)`,
`cEff d ≤ (1 - tc) * (2/3) + tc * ((4/3) * cMin d)`. -/
theorem cEff_le_convex_comb {tc d : ℝ} (htc0 : 0 ≤ tc) (htc1 : tc ≤ 1)
    (hd0 : 0 < d) (hd1 : d < 1) :
    cEff d ≤ (1 - tc) * ((2 : ℝ) / 3) + tc * ((4 : ℝ) / 3 * cMin d) := by
  have heq : cEff d = min ((2 : ℝ) / 3) ((4 : ℝ) / 3 * cMin d) := by
    unfold cEff
    rw [ite_eq_right (not_le.mpr hd0), ite_eq_right (not_le.mpr hd1)]
  have h1 : cEff d ≤ (2 : ℝ) / 3 := by
    rw [heq]
    exact min_le_left _ _
  have h2 : cEff d ≤ (4 : ℝ) / 3 * cMin d := by
    rw [heq]
    exact min_le_right _ _
  have h1m : 0 ≤ 1 - tc := sub_nonneg.mpr htc1
  have hm1 : (1 - tc) * cEff d ≤ (1 - tc) * ((2 : ℝ) / 3) :=
    mul_le_mul_of_nonneg_left h1 h1m
  have hm2 : tc * cEff d ≤ tc * ((4 : ℝ) / 3 * cMin d) :=
    mul_le_mul_of_nonneg_left h2 htc0
  linarith

/-- Helper: certifying `cEff d ≥ c` from a rational witness `u₀` with `c ≤ 2/3`. -/
theorem cEff_ge_of_cubic_cert {d u₀ c : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hu₀ : 0 < u₀)
    (hcert : 1 ≤ 4 * (1 - d) * u₀ ^ 3 - 3 * (1 - d) * u₀ ^ 2)
    (hc1 : c ≤ (2 : ℝ) / 3)
    (hc2 : c ≤ (4 : ℝ) / 3 * ((2 / u₀ - 2 * (1 - d) * u₀ ^ 2) / d)) :
    c ≤ cEff d := by
  have heq : cEff d = min ((2 : ℝ) / 3) ((4 : ℝ) / 3 * cMin d) := by
    unfold cEff
    rw [ite_eq_right (not_le.mpr hd0), ite_eq_right (not_le.mpr hd1)]
  rw [heq]
  have hcm := cMin_ge_of_cubic_cert hd0 hd1 hu₀ hcert
  exact le_min hc1 (by linarith)

/-! ### Kernel-Verified Slope-Ladder Instances Matching `lts/run.py` -/

/-- At `σ = 0.98` (`d = 2401/2500`), `cEff` attains the full ceiling `2/3`, strictly improving
Pálsson and PR #301894's constant `4/9` (`cMin ≥ 1/3`). -/
theorem cEff_eq_two_thirds_at_098 : cEff (((49 : ℝ) / 50) ^ 2) = (2 : ℝ) / 3 := by
  apply le_antisymm (cEff_le_two_thirds _)
  apply cEff_ge_of_cubic_cert (u₀ := (427 : ℝ) / 200)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

/-- At `σ = 0.99` (`d = 9801/10000`), `cEff` still attains the full ceiling `2/3`. -/
theorem cEff_eq_two_thirds_at_099 : cEff (((99 : ℝ) / 100) ^ 2) = (2 : ℝ) / 3 := by
  apply le_antisymm (cEff_le_two_thirds _)
  apply cEff_ge_of_cubic_cert (u₀ := (5207 : ℝ) / 2000)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

/-- For every `d ∈ [0, (99/100)^2]`, `cEff d = 2/3` (certifying all 8 ladder points `σ ≤ 0.99`). -/
theorem cEff_eq_two_thirds_le_099 {d : ℝ} (hd0 : 0 ≤ d) (hd99 : d ≤ ((99 : ℝ) / 100) ^ 2) :
    cEff d = (2 : ℝ) / 3 := by
  apply le_antisymm (cEff_le_two_thirds d)
  have hanti : cEff (((99 : ℝ) / 100) ^ 2) ≤ cEff d :=
    cEff_antitone hd0 hd99 (by norm_num)
  rw [cEff_eq_two_thirds_at_099] at hanti
  exact hanti

/-- Exact kernel lower bound at ladder node `σ = 0.996`: `cEff((0.996)^2) ≥ 5339 / 10000`. -/
theorem cEff_ge_at_0996 : (5339 : ℝ) / 10000 ≤ cEff (((249 : ℝ) / 250) ^ 2) := by
  apply cEff_ge_of_cubic_cert (u₀ := (8557 : ℝ) / 2500)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

/-- Exact kernel lower bound at ladder node `σ = 0.999`: `cEff((0.999)^2) ≥ 3596 / 10000`. -/
theorem cEff_ge_at_0999 : (3596 : ℝ) / 10000 ≤ cEff (((999 : ℝ) / 1000) ^ 2) := by
  apply cEff_ge_of_cubic_cert (u₀ := (26319 : ℝ) / 5000)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

/-- Exact kernel lower bound at ladder node `σ = 0.9998`: `cEff((0.9998)^2) ≥ 2201 / 10000`. -/
theorem cEff_ge_at_09998 : (2201 : ℝ) / 10000 ≤ cEff (((4999 : ℝ) / 5000) ^ 2) := by
  apply cEff_ge_of_cubic_cert (u₀ := (88077 : ℝ) / 10000)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

end LiebOxford

end

end Papers.lieb_oxford_screening
