module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Anytime Query Sub-Optimality of Non-Adaptive First-Order Algorithms in Stochastic
Least Squares",
Hexagon 2612.01041v1 (3 December 2026), https://hexagonmath.org/2612.01041v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/colt19-bad-queries-lean/tree/6737e036469fe5648da26345795f108d07ab140e
-/

public import Papers.colt19_bad_queries.Part08

/-!
# Anytime Query Sub-Optimality of Non-Adaptive First-Order Algorithms in Stochastic Least Squares
(Main Theorems)

Part 9 of 9 of the Lean 4 formalization of Hexagon `2612.01041v1`.
-/

namespace Papers.colt19_bad_queries

@[expose] public section

open scoped BigOperators Matrix
open Filter
namespace SolveAll.NonAdaptiveAlgorithmsQueryBadPoints

/-- **Exact Asymptotic Optimality of `sgdHarmonic d L` at `κ = 1` (`μ = L`):**
`limsup_{t → ∞} (E_{t+1}(sgdHarmonic d L, L) / R_{t+1}*(L)) = 1`,
proving that strict `> 1` asymptotic separation (Claim (II)) does not extend to `κ = 1`. -/
theorem kappa_eq_one_limsup_eq_one {d : ℕ} {L D σ : ℝ}
    (hd : 0 < d) (hL : 0 < L) (hD : 0 < D) (hσ : 0 < σ) :
    Filter.limsup (fun t : ℕ =>
      supNonAdaptiveRisk (sgdHarmonic d L) (InLSClass d L L D σ) (t + 1) /
        minimaxRate d (InLSClass d L L D σ) (t + 1)) Filter.atTop = 1 := by
  let f : ℕ → ENNReal := fun t =>
    supNonAdaptiveRisk (sgdHarmonic d L) (InLSClass d L L D σ) (t + 1) /
      minimaxRate d (InLSClass d L L D σ) (t + 1)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  refine le_antisymm ?_ ?_
  · -- Upper bound: `Filter.limsup f atTop ≤ 1`
    by_contra hgt
    push Not at hgt
    -- Pick `r > 1` with `ENNReal.ofReal r < Filter.limsup f atTop`
    have hex_r : ∃ r : ℝ, 1 < r ∧ ENNReal.ofReal r < Filter.limsup f Filter.atTop := by
      by_cases htop : Filter.limsup f Filter.atTop = ⊤
      · exact ⟨2, by norm_num, htop ▸ ENNReal.ofReal_lt_top⟩
      · have h1_lt : 1 < (Filter.limsup f Filter.atTop).toReal := by
          have := ENNReal.toReal_strict_mono htop hgt
          simpa using this
        refine ⟨(1 + (Filter.limsup f Filter.atTop).toReal) / 2, by linarith, ?_⟩
        conv_rhs => rw [← ENNReal.ofReal_toReal htop]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    obtain ⟨r, hr1, hr_lt⟩ := hex_r
    let ε : ℝ := r - 1
    have hε_pos : 0 < ε := by dsimp only [ε]; linarith
    -- Choose `δ₀ > 0` small enough that `1 / (1 - 4 δ₀²) ≤ 1 + ε/2`, `δ₀ < 1/2`, and `(4σ²d/L)δ₀²
    -- ≤ D²`
    let δ₀ : ℝ := min (min (1 / 4) (Real.sqrt L * D / (2 * σ * Real.sqrt (d : ℝ))))
      (Real.sqrt (ε / (4 * (2 + ε))))
    have hδ0_pos : 0 < δ₀ := by
      dsimp only [δ₀]; positivity
    have hδ0_le_q : δ₀ ≤ 1 / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hδ0_lt_half : δ₀ < 1 / 2 := by linarith
    have hδ0_le_D : δ₀ ≤ Real.sqrt L * D / (2 * σ * Real.sqrt (d : ℝ)) :=
      le_trans (min_le_left _ _) (min_le_right _ _)
    have hδ0_le_eps : δ₀ ≤ Real.sqrt (ε / (4 * (2 + ε))) := min_le_right _ _
    have hδD : 4 * σ ^ 2 * (d : ℝ) / L * δ₀ ^ 2 ≤ D ^ 2 := by
      have hsq := pow_le_pow_left₀ hδ0_pos.le hδ0_le_D 2
      have hsqL : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL.le
      have hsqd : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
      have hrw : (Real.sqrt L * D / (2 * σ * Real.sqrt (d : ℝ))) ^ 2 =
          L * D ^ 2 / (4 * σ ^ 2 * (d : ℝ)) := by
        rw [div_pow, mul_pow, mul_pow, mul_pow, hsqL, hsqd]; ring
      rw [hrw] at hsq
      calc
        4 * σ ^ 2 * (d : ℝ) / L * δ₀ ^ 2
          ≤ 4 * σ ^ 2 * (d : ℝ) / L * (L * D ^ 2 / (4 * σ ^ 2 * (d : ℝ))) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = D ^ 2 := by field_simp [hL.ne', hσ.ne', hd_pos.ne']
    have h1m4_pos : 0 < 1 - 4 * δ₀ ^ 2 := by nlinarith
    have h4δ2_le : 4 * δ₀ ^ 2 ≤ ε / (2 + ε) := by
      have hsq := pow_le_pow_left₀ hδ0_pos.le hδ0_le_eps 2
      rw [Real.sq_sqrt (by positivity)] at hsq
      have hrw : 4 * (ε / (4 * (2 + ε))) = ε / (2 + ε) := by field_simp
      linarith
    have hinv_le : 1 / (1 - 4 * δ₀ ^ 2) ≤ 1 + ε / 2 := by
      rw [div_le_iff₀ h1m4_pos]
      have h1 : 2 / (2 + ε) ≤ 1 - 4 * δ₀ ^ 2 := by
        have hrw : 1 - ε / (2 + ε) = 2 / (2 + ε) := by
          field_simp [(by linarith : 2 + ε ≠ 0)]; ring
        linarith
      have h2 : (1 + ε / 2) * (2 / (2 + ε)) = 1 := by
        field_simp [(by linarith : 2 + ε ≠ 0)]
      calc (1 : ℝ) = (1 + ε / 2) * (2 / (2 + ε)) := h2.symm
        _ ≤ (1 + ε / 2) * (1 - 4 * δ₀ ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
    -- Pick `T₀ ≥ 1` so that for all `t ≥ T₀`, the finite-`t` ratio is `≤ r`
    let K : ℝ := 1 / (1 - 4 * δ₀ ^ 2) + 27 / (2 * δ₀ ^ 2)
    have hK_pos : 0 < K := by dsimp only [K]; positivity
    obtain ⟨T₁, hT₁⟩ := exists_nat_gt (2 * K / ε)
    let T₀ : ℕ := max 1 T₁
    have hev : ∀ᶠ t : ℕ in Filter.atTop, f t ≤ ENNReal.ofReal r := by
      rw [Filter.eventually_atTop]
      refine ⟨T₀, fun t ht => ?_⟩
      have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
      have ht_T1 : T₁ ≤ t := le_trans (le_max_right _ _) ht
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
      have hnum := kappa_eq_one_sharpness (d := d) (L := L) (D := D) (σ := σ) hL t ht1
      have hden := minimaxRate_ge_van_trees (d := d) (t := t + 1) (μ := L) (L := L)
        (D := D) (σ := σ) (δ₀ := δ₀) hd (Nat.succ_pos t) hL le_rfl hD hσ hδ0_pos hδ0_lt_half hδD
      have hden_pos_r : 0 < 2 * σ ^ 2 * (d : ℝ) /
          (4 * ((t + 1 : ℕ) : ℝ) / (1 - 4 * δ₀ ^ 2) + 54 / δ₀ ^ 2) := by positivity
      have hden_pos : (0 : ENNReal) < ENNReal.ofReal (2 * σ ^ 2 * (d : ℝ) /
          (4 * ((t + 1 : ℕ) : ℝ) / (1 - 4 * δ₀ ^ 2) + 54 / δ₀ ^ 2)) :=
        ENNReal.ofReal_pos.mpr hden_pos_r
      have hR_pos := minimaxRate_pos (d := d) (t := t + 1) (μ := L) (L := L) (D := D) (σ := σ)
        hd (Nat.succ_pos t) hL le_rfl hD hσ
      have hR_top := minimaxRate_ne_top_stronglyConvex (d := d) (t := t + 1) (μ := L) (L := L)
        (D := D) (σ := σ) (Nat.succ_pos t) hL hL
      have hdiv_le : f t ≤ ENNReal.ofReal (σ ^ 2 * (d : ℝ) / (2 * (t : ℝ))) /
          ENNReal.ofReal (2 * σ ^ 2 * (d : ℝ) /
            (4 * ((t + 1 : ℕ) : ℝ) / (1 - 4 * δ₀ ^ 2) + 54 / δ₀ ^ 2)) := by
        dsimp only [f]
        exact ENNReal.div_le_div hnum hden
      have hreal_div : (σ ^ 2 * (d : ℝ) / (2 * (t : ℝ))) /
          (2 * σ ^ 2 * (d : ℝ) / (4 * ((t + 1 : ℕ) : ℝ) / (1 - 4 * δ₀ ^ 2) + 54 / δ₀ ^ 2)) =
          1 / (1 - 4 * δ₀ ^ 2) + K / (t : ℝ) := by
        dsimp only [K]; push_cast
        have hsd : σ ^ 2 * (d : ℝ) ≠ 0 := by positivity
        field_simp [hsd, ht_pos.ne', h1m4_pos.ne', hδ0_pos.ne']; ring
      have hKt_le : K / (t : ℝ) ≤ ε / 2 := by
        rw [div_le_iff₀ ht_pos]
        have h1 : 2 * K / ε < (t : ℝ) := lt_of_lt_of_le hT₁ (Nat.cast_le.mpr ht_T1)
        have h2 := (div_lt_iff₀ hε_pos).mp h1
        linarith
      have hval_le : 1 / (1 - 4 * δ₀ ^ 2) + K / (t : ℝ) ≤ r := by
        dsimp only [ε] at hinv_le hKt_le; linarith
      calc
        f t ≤ ENNReal.ofReal (σ ^ 2 * (d : ℝ) / (2 * (t : ℝ))) /
              ENNReal.ofReal (2 * σ ^ 2 * (d : ℝ) /
                (4 * ((t + 1 : ℕ) : ℝ) / (1 - 4 * δ₀ ^ 2) + 54 / δ₀ ^ 2)) := hdiv_le
        _ = ENNReal.ofReal ((σ ^ 2 * (d : ℝ) / (2 * (t : ℝ))) /
              (2 * σ ^ 2 * (d : ℝ) /
                (4 * ((t + 1 : ℕ) : ℝ) / (1 - 4 * δ₀ ^ 2) + 54 / δ₀ ^ 2))) :=
            (ENNReal.ofReal_div_of_pos hden_pos_r).symm
        _ = ENNReal.ofReal (1 / (1 - 4 * δ₀ ^ 2) + K / (t : ℝ)) := by rw [hreal_div]
        _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hval_le
    have hlim_le : Filter.limsup f Filter.atTop ≤ ENNReal.ofReal r :=
      Filter.limsup_le_of_le (by isBoundedDefault) hev
    exact not_le_of_gt hr_lt hlim_le
  · -- Lower bound: `1 ≤ Filter.limsup f atTop`
    by_contra hlt
    push Not at hlt
    have htop : Filter.limsup f Filter.atTop ≠ ⊤ := ne_top_of_lt hlt
    have hlt1 : (Filter.limsup f Filter.atTop).toReal < 1 := by
      have := ENNReal.toReal_strict_mono ENNReal.one_ne_top hlt
      simpa using this
    let r : ℝ := ((Filter.limsup f Filter.atTop).toReal + 1) / 2
    have hr_pos : 0 < r := by
      have : 0 ≤ (Filter.limsup f Filter.atTop).toReal := ENNReal.toReal_nonneg
      dsimp only [r]; linarith
    have hr_lt1 : r < 1 := by dsimp only [r]; linarith
    have hlim_lt : Filter.limsup f Filter.atTop < ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (by dsimp only [r]; linarith)
    have hev_lt : ∀ᶠ t : ℕ in Filter.atTop, f t < ENNReal.ofReal r :=
      Filter.eventually_lt_of_limsup_lt hlim_lt
    rw [Filter.eventually_atTop] at hev_lt
    obtain ⟨T₁, hT₁⟩ := hev_lt
    obtain ⟨T₂, hT₂⟩ := exists_nat_gt (r * (L * D ^ 2) / ((1 - r) * (σ ^ 2 * (d : ℝ))))
    let t : ℕ := max 1 (max T₁ T₂)
    have ht1 : 1 ≤ t := le_max_left _ _
    have ht_T1 : T₁ ≤ t := le_trans (le_max_left _ _) (le_max_right _ _)
    have ht_T2 : T₂ ≤ t := le_trans (le_max_right _ _) (le_max_right _ _)
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
    have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by linarith
    have hft_lt : f t < ENNReal.ofReal r := hT₁ t ht_T1
    have hnum_eq := kappa_eq_one_risk_eq (d := d) (L := L) (D := D) (σ := σ) hL t ht1
    have hden_le := minimaxRate_le_stronglyConvex (d := d) (t := t + 1) (μ := L) (L := L)
      (D := D) (σ := σ) (Nat.succ_pos t) hL hL
    have hden_pos_r : 0 < σ ^ 2 * (d : ℝ) / (2 * ((t + 1 : ℕ) : ℝ)) +
        L ^ 2 * D ^ 2 / (2 * L * ((t + 1 : ℕ) : ℝ) ^ 2) := by positivity
    have hft_ge : ENNReal.ofReal ((σ ^ 2 * (d : ℝ) / (2 * (t : ℝ))) /
        (σ ^ 2 * (d : ℝ) / (2 * ((t + 1 : ℕ) : ℝ)) +
          L ^ 2 * D ^ 2 / (2 * L * ((t + 1 : ℕ) : ℝ) ^ 2))) ≤ f t := by
      dsimp only [f]
      rw [hnum_eq, ENNReal.ofReal_div_of_pos hden_pos_r]
      exact ENNReal.div_le_div_left hden_le _
    have hratio_ge : r ≤ (σ ^ 2 * (d : ℝ) / (2 * (t : ℝ))) /
        (σ ^ 2 * (d : ℝ) / (2 * ((t + 1 : ℕ) : ℝ)) +
          L ^ 2 * D ^ 2 / (2 * L * ((t + 1 : ℕ) : ℝ) ^ 2)) := by
      rw [le_div_iff₀ hden_pos_r]
      have hgt : r * (L * D ^ 2) / ((1 - r) * (σ ^ 2 * (d : ℝ))) < (t : ℝ) + 1 := by
        have : (T₂ : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht_T2
        linarith
      have hden_pos' : 0 < (1 - r) * (σ ^ 2 * (d : ℝ)) :=
        mul_pos (sub_pos.mpr hr_lt1) (by positivity)
      have h1 : r * (L * D ^ 2) ≤ ((t : ℝ) + 1) * ((1 - r) * (σ ^ 2 * (d : ℝ))) :=
        ((div_lt_iff₀ hden_pos').mp hgt).le
      push_cast
      have hdiff : σ ^ 2 * (d : ℝ) / (2 * (t : ℝ)) -
          r * (σ ^ 2 * (d : ℝ) / (2 * ((t : ℝ) + 1)) +
            L ^ 2 * D ^ 2 / (2 * L * ((t : ℝ) + 1) ^ 2)) =
          (σ ^ 2 * (d : ℝ) * ((t : ℝ) + 1) +
            (t : ℝ) * (((t : ℝ) + 1) * ((1 - r) * (σ ^ 2 * (d : ℝ))) - r * (L * D ^ 2))) /
            (2 * (t : ℝ) * ((t : ℝ) + 1) ^ 2) := by
        field_simp [hL.ne', ht_pos.ne', ht1_pos.ne']; ring
      have hnn : 0 ≤ (σ ^ 2 * (d : ℝ) * ((t : ℝ) + 1) +
          (t : ℝ) * (((t : ℝ) + 1) * ((1 - r) * (σ ^ 2 * (d : ℝ))) - r * (L * D ^ 2))) /
          (2 * (t : ℝ) * ((t : ℝ) + 1) ^ 2) := by
        refine div_nonneg ?_ (by positivity)
        have ha : 0 ≤ σ ^ 2 * (d : ℝ) * ((t : ℝ) + 1) := by positivity
        have hb : 0 ≤ (t : ℝ) * (((t : ℝ) + 1) * ((1 - r) * (σ ^ 2 * (d : ℝ))) - r * (L * D ^ 2)) :=
          mul_nonneg ht_pos.le (by linarith)
        linarith
      linarith
    have hcontra : ENNReal.ofReal r ≤ f t :=
      le_trans (ENNReal.ofReal_le_ofReal hratio_ge) hft_ge
    exact not_le_of_gt hft_lt hcontra

end SolveAll.NonAdaptiveAlgorithmsQueryBadPoints

/-! ## Top-Level Authoritative Target Theorem -/

section
open SolveAll.NonAdaptiveAlgorithmsQueryBadPoints

/-- Statement of the positive resolution of the COLT 2019 Open Problem ("Do Good Algorithms
Necessarily Query Bad Points?"). -/
abbrev SolveAll.NonAdaptiveAlgorithmsQueryBadPointsStatement (d : ℕ) (L D σ : ℝ) : Prop :=
    (∀ t : ℕ, 1 ≤ t →
      0 < minimaxRate d (InLSClass d 0 L D σ) t ∧
      minimaxRate d (InLSClass d 0 L D σ) t < ⊤) ∧
    (∀ (alg : NonAdaptiveAlgorithm d) (C : ℝ) (T₀ : ℕ),
      ∃ t : ℕ, T₀ ≤ t ∧ 1 ≤ t ∧
        ENNReal.ofReal C * minimaxRate d (InLSClass d 0 L D σ) t <
          supNonAdaptiveRisk alg (InLSClass d 0 L D σ) t) ∧
    (∀ alg : NonAdaptiveAlgorithm d,
      Filter.limsup (fun t : ℕ =>
        supNonAdaptiveRisk alg (InLSClass d 0 L D σ) (t + 1) /
          minimaxRate d (InLSClass d 0 L D σ) (t + 1)) Filter.atTop = ⊤) ∧
    (∀ μ : ℝ, 0 < μ → μ < L →
      (∀ t : ℕ, 1 ≤ t →
        0 < minimaxRate d (InLSClass d μ L D σ) t ∧
        minimaxRate d (InLSClass d μ L D σ) t < ⊤) ∧
      (∀ alg : NonAdaptiveAlgorithm d,
        ENNReal.ofReal (1 + (1 - μ / L) ^ 2 / 36) ≤
          Filter.limsup (fun t : ℕ =>
            supNonAdaptiveRisk alg (InLSClass d μ L D σ) (t + 1) /
              minimaxRate d (InLSClass d μ L D σ) (t + 1)) Filter.atTop ∧
        (∀ V : ℝ, 1 ≤ V →
          Filter.limsup (fun t : ℕ =>
            supNonAdaptiveRisk alg (InLSClass d μ L D σ) (t + 1) /
              minimaxRate d (InLSClass d μ L D σ) (t + 1)) Filter.atTop < ENNReal.ofReal V →
          L / μ ≤ 2 * rpowa (2 * V * (d : ℝ)) (4 * V * (d : ℝ) - 1)))) ∧
    ((∀ t : ℕ, 1 ≤ t →
      0 < minimaxRate d (InLSClass d L L D σ) t ∧
      minimaxRate d (InLSClass d L L D σ) t < ⊤) ∧
     (∃ alg : NonAdaptiveAlgorithm d,
      (∀ k : ℕ, 1 ≤ k →
        supNonAdaptiveRisk alg (InLSClass d L L D σ) (k + 1) =
          ENNReal.ofReal (σ ^ 2 * (d : ℝ) / (2 * (k : ℝ)))) ∧
      Filter.limsup (fun t : ℕ =>
        supNonAdaptiveRisk alg (InLSClass d L L D σ) (t + 1) /
          minimaxRate d (InLSClass d L L D σ) (t + 1)) Filter.atTop = 1))

/-- **Positive Resolution of COLT 2019 Open Problem ("Do Good Algorithms Necessarily Query Bad
Points?"):**
On the canonical stochastic least-squares class `InLSClass d μ L D σ`, proves:
(1) `0 < R_t* < ∞` for all `t ≥ 1`;
(2) unbounded blow-up for smooth least squares (`μ = 0`);
(3) infinite asymptotic ratio (`limsup = ⊤`) for `μ = 0`;
(4) strongly convex (`0 < μ < L`) lower bound `≥ 1 + (1 - μ/L)²/36` and Hadamard `κ`-growth bound;
(5) exact asymptotic optimality (`limsup = 1`) at `κ = 1` (`μ = L`). -/
theorem SolveAll.NonAdaptiveAlgorithmsQueryBadPoints
    {d : ℕ} {L D σ : ℝ} (hd : 0 < d) (hL : 0 < L) (hD : 0 < D) (hσ : 0 < σ) :
    SolveAll.NonAdaptiveAlgorithmsQueryBadPointsStatement d L D σ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact ⟨minimaxRate_pos hd ht hL hL.le hD hσ,
      lt_of_le_of_lt (minimaxRate_le_smooth ht hL) ENNReal.ofReal_lt_top⟩
  · intro alg C T₀
    exact smooth_unbounded_gap alg hd hL hD hσ C T₀
  · intro alg
    exact smooth_limsup_eq_top alg hd hL hD hσ
  · intro μ hμ hμL
    refine ⟨?_, ?_⟩
    · intro t ht
      exact ⟨minimaxRate_pos hd ht hL hμL.le hD hσ,
        lt_of_le_of_lt (minimaxRate_le_stronglyConvex ht hμ hL) ENNReal.ofReal_lt_top⟩
    · intro alg
      refine ⟨stronglyConvex_limsup_ge_trace_bound alg hd hμ hμL hD hσ, ?_⟩
      intro V hV hlim
      exact stronglyConvex_hadamard_kappa_bound alg hd hμ hμL hD hσ hV hlim
  · refine ⟨?_, ?_⟩
    · intro t ht
      exact ⟨minimaxRate_pos hd ht hL le_rfl hD hσ,
        lt_of_le_of_lt (minimaxRate_le_stronglyConvex ht hL hL) ENNReal.ofReal_lt_top⟩
    · exact ⟨sgdHarmonic d L, kappa_eq_one_risk_eq hL,
        kappa_eq_one_limsup_eq_one hd hL hD hσ⟩

end

end

end Papers.colt19_bad_queries
