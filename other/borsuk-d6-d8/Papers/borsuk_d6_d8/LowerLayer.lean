module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Quantitative Borsuk Partitions in Dimensions Six and Eight via Contact-Point Covariance",
Hexagon 2612.02355v1 (2026), https://hexagonmath.org/2612.02355v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/borsuk-d6-d8-lean/tree/ba2728ae552a4087ca613e52076ebb5a2dbf3526
-/

public import Papers.borsuk_d6_d8.CovarianceLemma
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Lens Lower-Layer and Single-Cap Bounds (Purely Algebraic)

Proves:
1. `single_cap_diam_sq_le`: `B(0, R) ∩ {x_d ≥ t}` has squared diameter `≤ 4 (R^2 - t^2)`.
2. `lower_layer_diam_sq_le`: In the lens `L_R = B(0, R) ∩ B(R e_d, 1)` truncated at `x_d ≤ t`,
   any two points `x, y` whose horizontal projections satisfy `dot x' y' ≥ -μ ‖x'‖ ‖y'‖` obey
   `‖x - y‖^2 ≤ 1 - η` under simple exact rational inequalities (no calculus/derivatives needed!).
-/

namespace Papers.borsuk_d6_d8

@[expose] public section

namespace BorsukCov

open Finset BigOperators

/-- Horizontal projection of `x : Fin (k + 1) → ℝ` onto the first `k` coordinates. -/
def horiz {k : ℕ} (x : Fin (k + 1) → ℝ) : Fin k → ℝ :=
  fun i => x i.castSucc

lemma normSq_split {k : ℕ} (x : Fin (k + 1) → ℝ) :
    normSq x = normSq (horiz x) + (x (Fin.last k)) ^ 2 := by
  simp only [normSq, horiz, Fin.sum_univ_castSucc]

lemma dot_split {k : ℕ} (x y : Fin (k + 1) → ℝ) :
    dot x y = dot (horiz x) (horiz y) + x (Fin.last k) * y (Fin.last k) := by
  simp only [dot, horiz, Fin.sum_univ_castSucc]

/-- **Case I Single Upper Cap Bound**:
    Any `x, y ∈ B(0, R)` with `x_d, y_d ≥ t ≥ 0` satisfy `‖x - y‖^2 ≤ 4 (R^2 - t^2)`. -/
theorem single_cap_diam_sq_le {k : ℕ} {R t : ℝ} (ht : 0 ≤ t)
    (x y : Fin (k + 1) → ℝ)
    (hxR : normSq x ≤ R ^ 2) (hyR : normSq y ≤ R ^ 2)
    (hxt : t ≤ x (Fin.last k)) (hyt : t ≤ y (Fin.last k)) :
    normSq (fun i => x i - y i) ≤ 4 * (R ^ 2 - t ^ 2) := by
  have hx' : normSq (horiz x) ≤ R ^ 2 - t ^ 2 := by
    rw [normSq_split] at hxR; nlinarith
  have hy' : normSq (horiz y) ≤ R ^ 2 - t ^ 2 := by
    rw [normSq_split] at hyR; nlinarith
  have hcs : -dot (horiz x) (horiz y) ≤ R ^ 2 - t ^ 2 := by
    have h1 := cauchy_schwarz (horiz x) (horiz y)
    have hRt : 0 ≤ R ^ 2 - t ^ 2 := le_trans (normSq_nonneg _) hx'
    have h2 : normSq (horiz x) * normSq (horiz y) ≤ (R ^ 2 - t ^ 2) ^ 2 := by
      rw [sq]; exact mul_le_mul hx' hy' (normSq_nonneg _) hRt
    by_contra hlt
    push Not at hlt
    have hsq_lt : (R ^ 2 - t ^ 2) ^ 2 < (-dot (horiz x) (horiz y)) ^ 2 := by
      have hm := mul_lt_mul'' hlt hlt hRt hRt
      rwa [← sq, ← sq] at hm
    have hneg : (-dot (horiz x) (horiz y)) ^ 2 = (dot (horiz x) (horiz y)) ^ 2 := by ring
    linarith
  have hxy : normSq (fun i => x i - y i) =
      normSq x + normSq y - 2 * dot (horiz x) (horiz y) - 2 * (x (Fin.last k) * y (Fin.last k)) := by
    rw [normSq_sub, dot_split]; ring
  nlinarith [hxy, hxR, hyR, hcs, hxt, hyt]

/-- **Elementary Derivative-Free Monotonicity Lemma**:
    On `[a0, t] × [b0, b]`, `f(α, β) = 2 R^2 + 2 α β + 2 μ √(R^2 - α^2) √(R^2 - β^2)`
    is bounded by `f(t, b)` whenever `b0^2 (R^2 - t^2) ≥ μ^2 t^2 (R^2 - b0^2)` and
    `a0^2 (R^2 - b^2) ≥ μ^2 b^2 (R^2 - a0^2)`!
    Proof uses ONLY algebraic rationalization `√u - √v = (u - v)/(√u + √v)` — ZERO calculus! -/
lemma f_monotone_in_first {R μ a1 a2 β : ℝ}
    (hμ : 0 ≤ μ) (ha1 : 0 ≤ a1) (ha12 : a1 ≤ a2) (ha2R : a2 < R) (hβR : β ≤ R) (hβ0 : 0 ≤ β)
    (hderiv : β ^ 2 * (R ^ 2 - a2 ^ 2) ≥ μ ^ 2 * a2 ^ 2 * (R ^ 2 - β ^ 2)) :
    2 * R ^ 2 + 2 * a1 * β + 2 * μ * Real.sqrt (R ^ 2 - a1 ^ 2) * Real.sqrt (R ^ 2 - β ^ 2) ≤
    2 * R ^ 2 + 2 * a2 * β + 2 * μ * Real.sqrt (R ^ 2 - a2 ^ 2) * Real.sqrt (R ^ 2 - β ^ 2) := by
  -- Equivalent to: μ * (√(R^2 - a1^2) - √(R^2 - a2^2)) * √(R^2 - β^2) ≤ (a2 - a1) * β
  have hs1_nonneg : 0 ≤ R ^ 2 - a1 ^ 2 := by nlinarith
  have hs2_pos : 0 < R ^ 2 - a2 ^ 2 := by nlinarith
  have hsβ_nonneg : 0 ≤ R ^ 2 - β ^ 2 := by nlinarith
  set s1 := Real.sqrt (R ^ 2 - a1 ^ 2)
  set s2 := Real.sqrt (R ^ 2 - a2 ^ 2)
  set sβ := Real.sqrt (R ^ 2 - β ^ 2)
  have hs2_gt : 0 < s2 := Real.sqrt_pos.mpr hs2_pos
  have hs1_ge : s2 ≤ s1 := Real.sqrt_le_sqrt (by nlinarith)
  have hsum_pos : 0 < s1 + s2 := by linarith
  have hdiff : (s1 - s2) * (s1 + s2) = (a2 - a1) * (a1 + a2) := by
    have h1 : s1 ^ 2 = R ^ 2 - a1 ^ 2 := Real.sq_sqrt hs1_nonneg
    have h2 : s2 ^ 2 = R ^ 2 - a2 ^ 2 := Real.sq_sqrt (le_of_lt hs2_pos)
    nlinarith
  -- Since s1 + s2 ≥ 2 * s2 and a1 + a2 ≤ 2 * a2:
  --   (s1 - s2) * (2 * s2) ≤ (s1 - s2) * (s1 + s2) = (a2 - a1) * (a1 + a2) ≤ (a2 - a1) * (2 * a2)
  -- Hence (s1 - s2) * s2 ≤ (a2 - a1) * a2!
  have hstep1 : (s1 - s2) * s2 ≤ (a2 - a1) * a2 := by
    have hA : (s1 - s2) * (2 * s2) ≤ (s1 - s2) * (s1 + s2) :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hs1_ge)
    have hB : (a2 - a1) * (a1 + a2) ≤ (a2 - a1) * (2 * a2) :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr ha12)
    linarith
  -- From hderiv: (μ * a2 * sβ)^2 ≤ (β * s2)^2 => μ * a2 * sβ ≤ β * s2
  have hstep2 : μ * a2 * sβ ≤ β * s2 := by
    have hsq : (μ * a2 * sβ) ^ 2 ≤ (β * s2) ^ 2 := by
      have h1 : s2 ^ 2 = R ^ 2 - a2 ^ 2 := Real.sq_sqrt (le_of_lt hs2_pos)
      have h2 : sβ ^ 2 = R ^ 2 - β ^ 2 := Real.sq_sqrt hsβ_nonneg
      calc (μ * a2 * sβ) ^ 2 = μ ^ 2 * a2 ^ 2 * sβ ^ 2 := by ring
        _ = μ ^ 2 * a2 ^ 2 * (R ^ 2 - β ^ 2) := by rw [h2]
        _ ≤ β ^ 2 * (R ^ 2 - a2 ^ 2) := hderiv
        _ = β ^ 2 * s2 ^ 2 := by rw [h1]
        _ = (β * s2) ^ 2 := by ring
    have hβs2_nonneg : 0 ≤ β * s2 := mul_nonneg hβ0 (le_of_lt hs2_gt)
    by_contra hlt
    push Not at hlt
    have hlt_sq : (β * s2) ^ 2 < (μ * a2 * sβ) ^ 2 := by
      rw [sq, sq]; exact mul_lt_mul'' hlt hlt hβs2_nonneg hβs2_nonneg
    linarith
  -- Combine: μ * (s1 - s2) * sβ * s2 ≤ μ * (a2 - a1) * a2 * sβ ≤ (a2 - a1) * β * s2!
  have hcomb : μ * (s1 - s2) * sβ * s2 ≤ (a2 - a1) * β * s2 := by
    have h1 : μ * (s1 - s2) * sβ * s2 = (μ * sβ) * ((s1 - s2) * s2) := by ring
    have h2 : (μ * sβ) * ((s1 - s2) * s2) ≤ (μ * sβ) * ((a2 - a1) * a2) :=
      mul_le_mul_of_nonneg_left hstep1 (mul_nonneg hμ (Real.sqrt_nonneg _))
    have h3 : (μ * sβ) * ((a2 - a1) * a2) = (a2 - a1) * (μ * a2 * sβ) := by ring
    have h4 : (a2 - a1) * (μ * a2 * sβ) ≤ (a2 - a1) * (β * s2) :=
      mul_le_mul_of_nonneg_left hstep2 (sub_nonneg.mpr ha12)
    linarith
  have hfinal : μ * (s1 - s2) * sβ ≤ (a2 - a1) * β := by nlinarith
  linarith

/-- **Complete Lower-Layer Diameter Theorem** in the lens `L_R = B(0, R) ∩ B(R e_d, 1)` truncated at `x_d ≤ t`:
    Purely algebraic, zero calculus, explicit uniform upper bound `1 - η`! -/
theorem lower_layer_diam_sq_le {k : ℕ} {R t μ a0 b0 η : ℝ}
    (hR_pos : 0 < R) (hμ_nonneg : 0 ≤ μ)
    (ht_pos : 0 < t) (ht_lt_R : t < R)
    (ha0_pos : 0 < a0) (ha0_le_t : a0 ≤ t)
    (hb0_pos : 0 < b0)
    (hR2_lt : 2 * R ^ 2 < 1)
    (hb_ge_b0 : b0 ≤ (1 - 2 * R ^ 2) / (2 * R))
    (hb_lt_R : (1 - 2 * R ^ 2) / (2 * R) < R)
    (hss : 2 * R ^ 2 * (1 + μ) ≤ 1 - η)
    (hcrude_a : 2 * R ^ 2 * (1 + μ) + 2 * a0 * ((1 - 2 * R ^ 2) / (2 * R)) ≤ 1 - η)
    (hcrude_b : 2 * R ^ 2 * (1 + μ) + 2 * t * b0 ≤ 1 - η)
    (hderiv_a : b0 ^ 2 * (R ^ 2 - t ^ 2) ≥ μ ^ 2 * t ^ 2 * (R ^ 2 - b0 ^ 2))
    (hderiv_b : a0 ^ 2 * (R ^ 2 - ((1 - 2 * R ^ 2) / (2 * R)) ^ 2) ≥
      μ ^ 2 * ((1 - 2 * R ^ 2) / (2 * R)) ^ 2 * (R ^ 2 - a0 ^ 2))
    (hcorner_rhs : 0 ≤ (1 - η) - 2 * R ^ 2 - 2 * t * ((1 - 2 * R ^ 2) / (2 * R)))
    (hcorner_sq : 4 * μ ^ 2 * (R ^ 2 - t ^ 2) * (R ^ 2 - ((1 - 2 * R ^ 2) / (2 * R)) ^ 2) ≤
      ((1 - η) - 2 * R ^ 2 - 2 * t * ((1 - 2 * R ^ 2) / (2 * R))) ^ 2)
    (x y : Fin (k + 1) → ℝ)
    (hx_ball : normSq x ≤ R ^ 2) (hy_ball : normSq y ≤ R ^ 2)
    (hx_lens : normSq (fun i => x i - if i = Fin.last k then R else 0) ≤ 1)
    (hy_lens : normSq (fun i => y i - if i = Fin.last k then R else 0) ≤ 1)
    (hx_t : x (Fin.last k) ≤ t) (hy_t : y (Fin.last k) ≤ t)
    (hcone : -μ * Real.sqrt (normSq (horiz x)) * Real.sqrt (normSq (horiz y)) ≤
      dot (horiz x) (horiz y)) :
    normSq (fun i => x i - y i) ≤ 1 - η := by
  set b : ℝ := (1 - 2 * R ^ 2) / (2 * R)
  have hb_pos : 0 < b := div_pos (by linarith) (by linarith)
  have hdist_expand : normSq (fun i => x i - y i) ≤
      normSq x + normSq y - 2 * (x (Fin.last k) * y (Fin.last k)) +
      2 * μ * Real.sqrt (normSq (horiz x)) * Real.sqrt (normSq (horiz y)) := by
    rw [normSq_sub, dot_split]; linarith
  -- Case 1: Same-sign heights (x_d * y_d ≥ 0)
  by_cases hsign : 0 ≤ x (Fin.last k) * y (Fin.last k)
  · have hsx : Real.sqrt (normSq (horiz x)) ≤ R := by
      have : normSq (horiz x) ≤ R ^ 2 := by rw [normSq_split] at hx_ball; nlinarith
      calc Real.sqrt (normSq (horiz x)) ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt this
        _ = R := Real.sqrt_sq (le_of_lt hR_pos)
    have hsy : Real.sqrt (normSq (horiz y)) ≤ R := by
      have : normSq (horiz y) ≤ R ^ 2 := by rw [normSq_split] at hy_ball; nlinarith
      calc Real.sqrt (normSq (horiz y)) ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt this
        _ = R := Real.sqrt_sq (le_of_lt hR_pos)
    have hprod : Real.sqrt (normSq (horiz x)) * Real.sqrt (normSq (horiz y)) ≤ R ^ 2 := by
      rw [sq]; exact mul_le_mul hsx hsy (Real.sqrt_nonneg _) (le_of_lt hR_pos)
    have hμ_prod : 2 * μ * Real.sqrt (normSq (horiz x)) * Real.sqrt (normSq (horiz y)) ≤ 2 * μ * R ^ 2 := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod (by linarith)
    have hss' : 2 * R ^ 2 * (1 + μ) = 2 * R ^ 2 + 2 * μ * R ^ 2 := by ring
    linarith
  · -- Case 2: Opposite-sign heights. WLOG α ≥ 0, -β ≤ 0!
    push Not at hsign
    -- Helper for the oriented case hx ≥ 0, hy ≤ 0:
    have horient : ∀ (p q : Fin (k + 1) → ℝ),
        normSq p ≤ R ^ 2 → normSq q ≤ R ^ 2 →
        normSq (fun i => q i - if i = Fin.last k then R else 0) ≤ 1 →
        0 ≤ p (Fin.last k) → p (Fin.last k) ≤ t → q (Fin.last k) ≤ 0 →
        normSq p + normSq q - 2 * (p (Fin.last k) * q (Fin.last k)) +
          2 * μ * Real.sqrt (normSq (horiz p)) * Real.sqrt (normSq (horiz q)) ≤ 1 - η := by
      intro p q hpR hqR hqL hp0 hpt hq0
      set α := p (Fin.last k)
      set β := -q (Fin.last k)
      have hβ0 : 0 ≤ β := by linarith
      have hp' : normSq (horiz p) ≤ R ^ 2 - α ^ 2 := by rw [normSq_split] at hpR; linarith
      have hsp : Real.sqrt (normSq (horiz p)) ≤ Real.sqrt (R ^ 2 - α ^ 2) := Real.sqrt_le_sqrt hp'
      have hqL_exp : normSq q + 2 * R * β + R ^ 2 ≤ 1 := by
        have h1 : normSq (fun i => q i - if i = Fin.last k then R else 0) =
            normSq (horiz q) + (q (Fin.last k) - R) ^ 2 := by
          rw [normSq_split]
          have hh : horiz (fun i => q i - if i = Fin.last k then R else 0) = horiz q := by
            ext i; simp [horiz, Fin.castSucc_ne_last]
          rw [hh]; simp
        rw [h1] at hqL
        rw [normSq_split]
        have hq_exp : (q (Fin.last k) - R) ^ 2 = (q (Fin.last k)) ^ 2 + 2 * R * β + R ^ 2 := by
          simp only [β]; ring
        linarith
      -- Reduce β > b to β_eff = min β b ≤ b!
      set βe := min β b
      have hβe0 : 0 ≤ βe := le_min hβ0 (le_of_lt hb_pos)
      have hβeb : βe ≤ b := min_le_right _ _
      have hmain_red :
          normSq p + normSq q - 2 * (p (Fin.last k) * q (Fin.last k)) +
            2 * μ * Real.sqrt (normSq (horiz p)) * Real.sqrt (normSq (horiz q)) ≤
          2 * R ^ 2 + 2 * α * βe +
            2 * μ * Real.sqrt (R ^ 2 - α ^ 2) * Real.sqrt (R ^ 2 - βe ^ 2) := by
        by_cases hβ_le : β ≤ b
        · have hβe_eq : βe = β := min_eq_left hβ_le
          rw [hβe_eq]
          have hq' : normSq (horiz q) ≤ R ^ 2 - β ^ 2 := by
            rw [normSq_split] at hqR
            have hq_sq : (q (Fin.last k)) ^ 2 = β ^ 2 := by simp only [β]; ring
            linarith
          have hsq : Real.sqrt (normSq (horiz q)) ≤ Real.sqrt (R ^ 2 - β ^ 2) := Real.sqrt_le_sqrt hq'
          have hmul : Real.sqrt (normSq (horiz p)) * Real.sqrt (normSq (horiz q)) ≤
              Real.sqrt (R ^ 2 - α ^ 2) * Real.sqrt (R ^ 2 - β ^ 2) :=
            mul_le_mul hsp hsq (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          have hμ_mul : 2 * μ * Real.sqrt (normSq (horiz p)) * Real.sqrt (normSq (horiz q)) ≤
              2 * μ * Real.sqrt (R ^ 2 - α ^ 2) * Real.sqrt (R ^ 2 - β ^ 2) := by
            have h := mul_le_mul_of_nonneg_left hmul (by linarith : 0 ≤ 2 * μ)
            linarith [h, show 2 * μ * (Real.sqrt (normSq (horiz p)) * Real.sqrt (normSq (horiz q))) =
                2 * μ * Real.sqrt (normSq (horiz p)) * Real.sqrt (normSq (horiz q)) by ring,
              show 2 * μ * (Real.sqrt (R ^ 2 - α ^ 2) * Real.sqrt (R ^ 2 - β ^ 2)) =
                2 * μ * Real.sqrt (R ^ 2 - α ^ 2) * Real.sqrt (R ^ 2 - β ^ 2) by ring]
          have hprod_eq : -2 * (p (Fin.last k) * q (Fin.last k)) = 2 * α * β := by
            simp only [α, β]; ring
          linarith
        · push Not at hβ_le
          have hβe_eq : βe = b := min_eq_right (le_of_lt hβ_le)
          rw [hβe_eq]
          have hb_id : 2 * R * b = 1 - 2 * R ^ 2 := by
            simp only [b]; field_simp
          have hq_norm_le : normSq q ≤ R ^ 2 - 2 * R * (β - b) := by linarith
          have hq'_le : normSq (horiz q) ≤ R ^ 2 - b ^ 2 := by
            rw [normSq_split] at hq_norm_le
            have hq_last : (q (Fin.last k)) ^ 2 = β ^ 2 := by simp only [β]; ring
            have hpos : 0 ≤ (β - b) * (2 * R + β + b) := mul_nonneg (by linarith) (by linarith)
            have hid : (R ^ 2 - b ^ 2) - (R ^ 2 - 2 * R * (β - b) - β ^ 2) =
                (β - b) * (2 * R + β + b) := by ring
            linarith
          have hsq : Real.sqrt (normSq (horiz q)) ≤ Real.sqrt (R ^ 2 - b ^ 2) := Real.sqrt_le_sqrt hq'_le
          have hmul : Real.sqrt (normSq (horiz p)) * Real.sqrt (normSq (horiz q)) ≤
              Real.sqrt (R ^ 2 - α ^ 2) * Real.sqrt (R ^ 2 - b ^ 2) :=
            mul_le_mul hsp hsq (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          have hμ_mul : 2 * μ * Real.sqrt (normSq (horiz p)) * Real.sqrt (normSq (horiz q)) ≤
              2 * μ * Real.sqrt (R ^ 2 - α ^ 2) * Real.sqrt (R ^ 2 - b ^ 2) := by
            have h := mul_le_mul_of_nonneg_left hmul (by linarith : 0 ≤ 2 * μ)
            linarith [h, show 2 * μ * (Real.sqrt (normSq (horiz p)) * Real.sqrt (normSq (horiz q))) =
                2 * μ * Real.sqrt (normSq (horiz p)) * Real.sqrt (normSq (horiz q)) by ring,
              show 2 * μ * (Real.sqrt (R ^ 2 - α ^ 2) * Real.sqrt (R ^ 2 - b ^ 2)) =
                2 * μ * Real.sqrt (R ^ 2 - α ^ 2) * Real.sqrt (R ^ 2 - b ^ 2) by ring]
          have hprod_eq : -2 * (p (Fin.last k) * q (Fin.last k)) = 2 * α * β := by
            simp only [α, β]; ring
          have hbal : 2 * α * β = 2 * α * b + 2 * α * (β - b) := by ring
          have hneg : 2 * α * (β - b) ≤ 2 * R * (β - b) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          linarith
      -- Now bound 2*R^2 + 2*α*βe + 2*μ*√(R^2-α^2)*√(R^2-βe^2) ≤ 1 - η for α ∈ [0, t], βe ∈ [0, b]!
      have hf_le : 2 * R ^ 2 + 2 * α * βe +
          2 * μ * Real.sqrt (R ^ 2 - α ^ 2) * Real.sqrt (R ^ 2 - βe ^ 2) ≤ 1 - η := by
        have hsqrt_le : ∀ z : ℝ, 0 ≤ z → z ≤ R → Real.sqrt (R ^ 2 - z ^ 2) ≤ R := by
          intro z _ _
          calc Real.sqrt (R ^ 2 - z ^ 2) ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg z])
            _ = R := Real.sqrt_sq (le_of_lt hR_pos)
        by_cases ha_small : α ≤ a0
        · have hs1 := hsqrt_le α hp0 (by linarith)
          have hs2 := hsqrt_le βe hβe0 (by linarith)
          have hmul : Real.sqrt (R ^ 2 - α ^ 2) * Real.sqrt (R ^ 2 - βe ^ 2) ≤ R ^ 2 :=
            calc Real.sqrt (R ^ 2 - α ^ 2) * Real.sqrt (R ^ 2 - βe ^ 2)
                ≤ R * R := mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (le_of_lt hR_pos)
              _ = R ^ 2 := (sq R).symm
          have h1 : 2 * μ * Real.sqrt (R ^ 2 - α ^ 2) * Real.sqrt (R ^ 2 - βe ^ 2) ≤ 2 * μ * R ^ 2 := by
            have h := mul_le_mul_of_nonneg_left hmul (by linarith : 0 ≤ 2 * μ)
            linarith [h, show 2 * μ * (Real.sqrt (R ^ 2 - α ^ 2) * Real.sqrt (R ^ 2 - βe ^ 2)) =
                2 * μ * Real.sqrt (R ^ 2 - α ^ 2) * Real.sqrt (R ^ 2 - βe ^ 2) by ring]
          have h2 : 2 * α * βe ≤ 2 * a0 * b :=
            mul_le_mul (by linarith) hβeb hβe0 (by linarith)
          have h3 : 2 * R ^ 2 * (1 + μ) = 2 * R ^ 2 + 2 * μ * R ^ 2 := by ring
          linarith
        · by_cases hb_small : βe ≤ b0
          · have hs1 := hsqrt_le α hp0 (by linarith)
            have hs2 := hsqrt_le βe hβe0 (by linarith)
            have hmul : Real.sqrt (R ^ 2 - α ^ 2) * Real.sqrt (R ^ 2 - βe ^ 2) ≤ R ^ 2 :=
              calc Real.sqrt (R ^ 2 - α ^ 2) * Real.sqrt (R ^ 2 - βe ^ 2)
                  ≤ R * R := mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (le_of_lt hR_pos)
                _ = R ^ 2 := (sq R).symm
            have h1 : 2 * μ * Real.sqrt (R ^ 2 - α ^ 2) * Real.sqrt (R ^ 2 - βe ^ 2) ≤ 2 * μ * R ^ 2 := by
              have h := mul_le_mul_of_nonneg_left hmul (by linarith : 0 ≤ 2 * μ)
              linarith [h, show 2 * μ * (Real.sqrt (R ^ 2 - α ^ 2) * Real.sqrt (R ^ 2 - βe ^ 2)) =
                  2 * μ * Real.sqrt (R ^ 2 - α ^ 2) * Real.sqrt (R ^ 2 - βe ^ 2) by ring]
            have h2 : 2 * α * βe ≤ 2 * t * b0 :=
              mul_le_mul (by linarith) hb_small hβe0 (by linarith)
            have h3 : 2 * R ^ 2 * (1 + μ) = 2 * R ^ 2 + 2 * μ * R ^ 2 := by ring
            linarith
          · push Not at ha_small hb_small
            -- Monotonicity in α up to t, then in βe up to b!
            have hda_β : βe ^ 2 * (R ^ 2 - t ^ 2) ≥ μ ^ 2 * t ^ 2 * (R ^ 2 - βe ^ 2) := by
              have h1 : b0 ^ 2 ≤ βe ^ 2 := pow_le_pow_left₀ (le_of_lt hb0_pos) (le_of_lt hb_small) 2
              have h3 : 0 ≤ R ^ 2 - t ^ 2 :=
                sub_nonneg.mpr (pow_le_pow_left₀ (le_of_lt ht_pos) (le_of_lt ht_lt_R) 2)
              have hA : b0 ^ 2 * (R ^ 2 - t ^ 2) ≤ βe ^ 2 * (R ^ 2 - t ^ 2) :=
                mul_le_mul_of_nonneg_right h1 h3
              have hB : μ ^ 2 * t ^ 2 * (R ^ 2 - βe ^ 2) ≤ μ ^ 2 * t ^ 2 * (R ^ 2 - b0 ^ 2) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              linarith [hA, hB, hderiv_a]
            have hstepA := f_monotone_in_first hμ_nonneg hp0 hpt ht_lt_R (by linarith) hβe0 hda_β
            have hdb_t : t ^ 2 * (R ^ 2 - b ^ 2) ≥ μ ^ 2 * b ^ 2 * (R ^ 2 - t ^ 2) := by
              have h1 : a0 ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (le_of_lt ha0_pos) ha0_le_t 2
              have h3 : 0 ≤ R ^ 2 - b ^ 2 :=
                sub_nonneg.mpr (pow_le_pow_left₀ (le_of_lt hb_pos) (le_of_lt hb_lt_R) 2)
              have hA : a0 ^ 2 * (R ^ 2 - b ^ 2) ≤ t ^ 2 * (R ^ 2 - b ^ 2) :=
                mul_le_mul_of_nonneg_right h1 h3
              have hB : μ ^ 2 * b ^ 2 * (R ^ 2 - t ^ 2) ≤ μ ^ 2 * b ^ 2 * (R ^ 2 - a0 ^ 2) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              linarith [hA, hB, hderiv_b]
            have hstepB := f_monotone_in_first hμ_nonneg hβe0 hβeb hb_lt_R (by linarith) (le_of_lt ht_pos) hdb_t
            have hstepB' :
                2 * R ^ 2 + 2 * t * βe + 2 * μ * Real.sqrt (R ^ 2 - t ^ 2) * Real.sqrt (R ^ 2 - βe ^ 2) ≤
                2 * R ^ 2 + 2 * t * b + 2 * μ * Real.sqrt (R ^ 2 - t ^ 2) * Real.sqrt (R ^ 2 - b ^ 2) := by
              linarith [hstepB, show 2 * t * βe = 2 * βe * t by ring, show 2 * t * b = 2 * b * t by ring,
                show 2 * μ * Real.sqrt (R ^ 2 - t ^ 2) * Real.sqrt (R ^ 2 - βe ^ 2) =
                  2 * μ * Real.sqrt (R ^ 2 - βe ^ 2) * Real.sqrt (R ^ 2 - t ^ 2) by ring,
                show 2 * μ * Real.sqrt (R ^ 2 - t ^ 2) * Real.sqrt (R ^ 2 - b ^ 2) =
                  2 * μ * Real.sqrt (R ^ 2 - b ^ 2) * Real.sqrt (R ^ 2 - t ^ 2) by ring]
            -- Finally bound the corner (t, b) via hcorner_sq!
            have hcorner : 2 * R ^ 2 + 2 * t * b +
                2 * μ * Real.sqrt (R ^ 2 - t ^ 2) * Real.sqrt (R ^ 2 - b ^ 2) ≤ 1 - η := by
              set L := 2 * μ * Real.sqrt (R ^ 2 - t ^ 2) * Real.sqrt (R ^ 2 - b ^ 2)
              set RHS := (1 - η) - 2 * R ^ 2 - 2 * t * b
              have hL_sq : L ^ 2 = 4 * μ ^ 2 * (R ^ 2 - t ^ 2) * (R ^ 2 - b ^ 2) := by
                simp only [L]
                have h1 : (Real.sqrt (R ^ 2 - t ^ 2)) ^ 2 = R ^ 2 - t ^ 2 :=
                  Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ (le_of_lt ht_pos) (le_of_lt ht_lt_R) 2))
                have h2 : (Real.sqrt (R ^ 2 - b ^ 2)) ^ 2 = R ^ 2 - b ^ 2 :=
                  Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ (le_of_lt hb_pos) (le_of_lt hb_lt_R) 2))
                calc (2 * μ * Real.sqrt (R ^ 2 - t ^ 2) * Real.sqrt (R ^ 2 - b ^ 2)) ^ 2
                    = 4 * μ ^ 2 * (Real.sqrt (R ^ 2 - t ^ 2)) ^ 2 * (Real.sqrt (R ^ 2 - b ^ 2)) ^ 2 := by ring
                  _ = 4 * μ ^ 2 * (R ^ 2 - t ^ 2) * (R ^ 2 - b ^ 2) := by rw [h1, h2]
              by_contra hlt
              push Not at hlt
              have hRHS_lt : RHS < L := by simp only [RHS]; linarith
              have hsq_lt : RHS ^ 2 < L ^ 2 := by
                rw [sq, sq]; exact mul_lt_mul'' hRHS_lt hRHS_lt hcorner_rhs hcorner_rhs
              linarith
            linarith
      linarith
    by_cases hx0 : 0 ≤ x (Fin.last k)
    · have hy0 : y (Fin.last k) ≤ 0 := by
        by_contra h; push Not at h
        have := mul_nonneg hx0 (le_of_lt h); linarith [hsign]
      exact hdist_expand.trans (horient x y hx_ball hy_ball hy_lens hx0 hx_t hy0)
    · push Not at hx0
      have hy0 : 0 ≤ y (Fin.last k) := by
        by_contra h; push Not at h
        have := mul_pos_of_neg_of_neg hx0 h; linarith [hsign]
      have hcomm : normSq x + normSq y - 2 * (x (Fin.last k) * y (Fin.last k)) +
          2 * μ * Real.sqrt (normSq (horiz x)) * Real.sqrt (normSq (horiz y)) =
          normSq y + normSq x - 2 * (y (Fin.last k) * x (Fin.last k)) +
          2 * μ * Real.sqrt (normSq (horiz y)) * Real.sqrt (normSq (horiz x)) := by ring
      rw [hcomm] at hdist_expand
      exact hdist_expand.trans (horient y x hy_ball hx_ball hx_lens hy0 hy_t (le_of_lt hx0))

end BorsukCov

end Papers.borsuk_d6_d8
