module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Quantitative Borsuk Partitions in Dimensions Six and Eight
via Contact-Point Covariance",
Hexagon 2612.02355v1 (2026), https://hexagonmath.org/2612.02355v1, CC BY 4.0.
Adapted from
https://github.com/SamPetkov/borsuk-d6-d8-lean/tree/ba2728ae552a4087ca613e52076ebb5a2dbf3526
-/

public import Papers.borsuk_d6_d8.CovarianceLemma
public import Papers.borsuk_d6_d8.LowerLayer
public import Papers.borsuk_d6_d8.Cones

/-!
# Main Borsuk Upper-Bound Theorems in Dimensions 8 (`b(8) ≤ 79`) and 6 (`b(6) ≤ 27`)

Zero-`sorry` Lean 4 formalization of:
1. **`borsuk_eight_le_79`**: Every set `K ⊂ ℝ^8` of squared diameter `≤ 1` inscribed in its
   minimum enclosing sphere `B(0, r)` (`r ≤ 2/3`) with contact system `cs` (`w i0 ≥ 1/9`,
   `u i0 = r e_8`)
   is covered by `79` subsets each of squared diameter `≤ 9999/10000 < 1`.
2. **`borsuk_six_le_27`**: Every set `K ⊂ ℝ^6` of squared diameter `≤ 1` inscribed in its
   minimum enclosing sphere `B(0, r)` (`r ≤ √(3/7)`) with contact system `cs` (`w i0 ≥ 1/7`,
   `u i0 = r e_6`)
   is covered by `27` subsets each of squared diameter `≤ 9999/10000 < 1`.
-/

namespace Papers.borsuk_d6_d8

@[expose] public section

namespace BorsukCov

open Finset BigOperators

/-- Translation of `x` by `δ • e_{last}` maps `B(0, r) ∩ B(r e_{last}, 1)` into
    `B(0, R) ∩ B(R e_{last}, 1)` whenever `0 ≤ r ≤ R`! -/
lemma translate_into_lens {k : ℕ} {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R)
    (x : Fin (k + 1) → ℝ)
    (hx_ball : normSq x ≤ r ^ 2)
    (hx_u1 : normSq (fun i => x i - if i = Fin.last k then r else 0) ≤ 1) :
    let x' : Fin (k + 1) → ℝ := fun i => x i + if i = Fin.last k then (R - r) else 0
    normSq x' ≤ R ^ 2 ∧
    normSq (fun i => x' i - if i = Fin.last k then R else 0) ≤ 1 := by
  intro x'
  constructor
  · have h1 : normSq x' = normSq x + 2 * (R - r) * x (Fin.last k) + (R - r) ^ 2 := by
      rw [normSq_split x', normSq_split x]
      have hh : horiz x' = horiz x := by ext i; simp [horiz, x', Fin.castSucc_ne_last]
      rw [hh]; simp only [x', ↓reduceIte]; ring
    have hxl : x (Fin.last k) ≤ r := by
      have hsingle : (x (Fin.last k)) ^ 2 ≤ normSq x :=
        Finset.single_le_sum (f := fun i => (x i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
      nlinarith
    rw [h1]; nlinarith
  · have heq : (fun i => x' i - if i = Fin.last k then R else 0) =
        (fun i => x i - if i = Fin.last k then r else 0) := by
      ext i; simp only [x']; split_ifs <;> ring
    rw [heq]; exact hx_u1

lemma translate_dist_eq {k : ℕ} (s : ℝ) (x y : Fin (k + 1) → ℝ) :
    normSq (fun i => (x i + if i = Fin.last k then s else 0) -
                     (y i + if i = Fin.last k then s else 0)) =
    normSq (fun i => x i - y i) := by
  congr 1; ext i; split_ifs <;> ring

/-- **Theorem 1 (`b(8) ≤ 79`)**:
    Every subset `K ⊂ ℝ^8` of squared diameter `≤ 1` with minimum enclosing ball contact system
    `cs` (`0 ≤ r ≤ 2/3`, distinguished contact `i0` with `w i0 ≥ 1/9` and `u i0 = r e_8`)
    can be covered by `79` subsets each of squared diameter `≤ 9999/10000 < 1`. -/
theorem borsuk_eight_le_79 {m : ℕ} {r : ℝ}
    (cs : ContactSystem 8 m r)
    (hr_nonneg : 0 ≤ r)
    (i0 : Fin m) (hw1 : (1 / 9 : ℝ) ≤ cs.w i0)
    (hu1 : ∀ k : Fin 8, cs.u i0 k = if k = Fin.last 7 then r else 0)
    (K : Set (Fin 8 → ℝ))
    (hK_ball : ∀ x ∈ K, normSq x ≤ r ^ 2)
    (hK_diam : ∀ x ∈ K, ∀ y ∈ K, normSq (fun k => x k - y k) ≤ 1)
    (hK_u : ∀ x ∈ K, ∀ i : Fin m, normSq (fun k => x k - cs.u i k) ≤ 1) :
    ∃ (cover : Fin 79 → Set (Fin 8 → ℝ)),
      (∀ x ∈ K, ∃ a : Fin 79, x ∈ cover a) ∧
      (∀ a : Fin 79, ∀ x ∈ cover a, ∀ y ∈ cover a,
        normSq (fun k => x k - y k) ≤ 9999 / 10000) := by
  have hr_jung_sq : r ^ 2 ≤ (8 : ℝ) / (2 * ((8 : ℝ) + 1)) :=
    jung_bound_of_contactSystem (by decide) cs
  have hr_jung : r ≤ 2 / 3 := by nlinarith
  -- Equiv between `Option (ConeIdx 7)` and `Fin 79` (1 upper cap + 78 lower cones):
  have hcard : Fintype.card (Option (ConeIdx 7)) = 79 := by
    rw [Fintype.card_option, card_coneIdx_7]
  let e79 : Fin 79 ≃ Option (ConeIdx 7) := (Fintype.equivFinOfCardEq hcard).symm
  -- Helper to package an `Option (ConeIdx 7)` cover into a `Fin 79` cover:
  suffices h : ∃ (cover : Option (ConeIdx 7) → Set (Fin 8 → ℝ)),
      (∀ x ∈ K, ∃ a, x ∈ cover a) ∧
      (∀ a, ∀ x ∈ cover a, ∀ y ∈ cover a, normSq (fun k => x k - y k) ≤ 9999 / 10000) by
    obtain ⟨cov, hcov, hdiam⟩ := h
    exact ⟨fun a => cov (e79 a),
      fun x hx => let ⟨a, ha⟩ := hcov x hx; ⟨e79.symm a, by simpa using ha⟩,
      fun a x hx y hy => hdiam (e79 a) x hx y hy⟩
  by_cases hcase : r ≤ 83 / 125
  · -- CASE I: r ≤ 83/125 = 0.664; translate to R = 83/125, cut at t = 438/1000!
    set R : ℝ := 83 / 125
    set t : ℝ := 438 / 1000
    let shift : (Fin 8 → ℝ) → (Fin 8 → ℝ) := fun x i => x i + if i = Fin.last 7 then (R - r) else 0
    let cov : Option (ConeIdx 7) → Set (Fin 8 → ℝ) := fun a =>
      match a with
      | none => {x ∈ K | t ≤ shift x (Fin.last 7)}
      | some idx => {x ∈ K | shift x (Fin.last 7) ≤ t ∧ inCone 7 (59 / 25) idx (horiz (shift x))}
    refine ⟨cov, ?_, ?_⟩
    · intro x hx
      by_cases ht : t ≤ shift x (Fin.last 7)
      · exact ⟨none, hx, ht⟩
      · obtain ⟨idx, hidx⟩ := exists_inCone (k := 7) (by omega) (59 / 25) (horiz (shift x))
        exact ⟨some idx, hx, le_of_not_ge ht, hidx⟩
    · intro a x hx y hy
      cases a with
      | none =>
        have hx_lens : normSq (shift x) ≤ R ^ 2 ∧
            normSq (fun i => shift x i - if i = Fin.last 7 then R else 0) ≤ 1 :=
          translate_into_lens hr_nonneg hcase x (hK_ball x hx.1)
            (by simpa [hu1] using hK_u x hx.1 i0)
        have hy_lens : normSq (shift y) ≤ R ^ 2 ∧
            normSq (fun i => shift y i - if i = Fin.last 7 then R else 0) ≤ 1 :=
          translate_into_lens hr_nonneg hcase y (hK_ball y hy.1)
            (by simpa [hu1] using hK_u y hy.1 i0)
        rw [← translate_dist_eq (R - r) x y]
        change normSq (fun i => shift x i - shift y i) ≤ 9999 / 10000
        have hcap := single_cap_diam_sq_le (R := R) (t := t) (by norm_num) (shift x) (shift y)
          hx_lens.1 hy_lens.1 hx.2 hy.2
        have hnum : 4 * (R ^ 2 - t ^ 2) ≤ (9999 / 10000 : ℝ) := by simp only [R, t]; norm_num
        exact hcap.trans hnum
      | some idx =>
        have hx_lens : normSq (shift x) ≤ R ^ 2 ∧
            normSq (fun i => shift x i - if i = Fin.last 7 then R else 0) ≤ 1 :=
          translate_into_lens hr_nonneg hcase x (hK_ball x hx.1)
            (by simpa [hu1] using hK_u x hx.1 i0)
        have hy_lens : normSq (shift y) ≤ R ^ 2 ∧
            normSq (fun i => shift y i - if i = Fin.last 7 then R else 0) ≤ 1 :=
          translate_into_lens hr_nonneg hcase y (hK_ball y hy.1)
            (by simpa [hu1] using hK_u y hy.1 i0)
        rw [← translate_dist_eq (R - r) x y]
        change normSq (fun i => shift x i - shift y i) ≤ 9999 / 10000
        have hcone := cone_dot_ge_7 idx (horiz (shift x)) (horiz (shift y)) hx.2.2 hy.2.2
        have hlow := lower_layer_diam_sq_le (R := R) (t := t) (μ := 61 / 1000)
          (a0 := 3 / 10) (b0 := 6 / 100) (η := 1 / 10000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (shift x) (shift y) hx_lens.1 hy_lens.1 hx_lens.2 hy_lens.2 hx.2.1 hy.2.1 hcone
        linarith
  · -- CASE II: 83/125 < r ≤ 2/3; translate to R = 2/3, cut at t = 405/1000!
    push Not at hcase
    set R : ℝ := 2 / 3
    set t : ℝ := 405 / 1000
    let shift : (Fin 8 → ℝ) → (Fin 8 → ℝ) := fun x i => x i + if i = Fin.last 7 then (R - r) else 0
    let cov : Option (ConeIdx 7) → Set (Fin 8 → ℝ) := fun a =>
      match a with
      | none => {x ∈ K | t ≤ shift x (Fin.last 7)}
      | some idx => {x ∈ K | shift x (Fin.last 7) ≤ t ∧ inCone 7 (59 / 25) idx (horiz (shift x))}
    refine ⟨cov, ?_, ?_⟩
    · intro x hx
      by_cases ht : t ≤ shift x (Fin.last 7)
      · exact ⟨none, hx, ht⟩
      · obtain ⟨idx, hidx⟩ := exists_inCone (k := 7) (by omega) (59 / 25) (horiz (shift x))
        exact ⟨some idx, hx, le_of_not_ge ht, hidx⟩
    · intro a x hx y hy
      cases a with
      | none =>
        -- Upper cap by our Contact-Point Covariance Lemma (`eps = 1/10000`)!
        have hx_orig : (1207 / 3000 : ℝ) ≤ x (Fin.last 7) := by
          have h := hx.2; simp only [shift, ↓reduceIte, R, t] at h; linarith
        have hy_orig : (1207 / 3000 : ℝ) ≤ y (Fin.last 7) := by
          have h := hy.2; simp only [shift, ↓reduceIte, R, t] at h; linarith
        have hcap := covariance_cap_diam_sq_le (d := 8) (r_lo := 83 / 125) (xm := 1207 / 3000)
          (eps := 1 / 10000) cs i0 (Fin.last 7) (by norm_num) (le_of_lt hcase) hr_jung_sq
          (by norm_num) (by norm_num at hw1 ⊢; exact hw1) hu1 (by norm_num) x y
          (hK_ball x hx.1) (hK_ball y hy.1) (hK_diam x hx.1 y hy.1)
          (hK_u x hx.1) (hK_u y hy.1) hx_orig hy_orig (by norm_num)
        linarith
      | some idx =>
        have hx_lens : normSq (shift x) ≤ R ^ 2 ∧
            normSq (fun i => shift x i - if i = Fin.last 7 then R else 0) ≤ 1 :=
          translate_into_lens hr_nonneg hr_jung x (hK_ball x hx.1)
            (by simpa [hu1] using hK_u x hx.1 i0)
        have hy_lens : normSq (shift y) ≤ R ^ 2 ∧
            normSq (fun i => shift y i - if i = Fin.last 7 then R else 0) ≤ 1 :=
          translate_into_lens hr_nonneg hr_jung y (hK_ball y hy.1)
            (by simpa [hu1] using hK_u y hy.1 i0)
        rw [← translate_dist_eq (R - r) x y]
        change normSq (fun i => shift x i - shift y i) ≤ 9999 / 10000
        have hcone := cone_dot_ge_7 idx (horiz (shift x)) (horiz (shift y)) hx.2.2 hy.2.2
        have hlow := lower_layer_diam_sq_le (R := R) (t := t) (μ := 61 / 1000)
          (a0 := 1 / 4) (b0 := 5 / 100) (η := 1 / 10000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (shift x) (shift y) hx_lens.1 hy_lens.1 hx_lens.2 hy_lens.2 hx.2.1 hy.2.1 hcone
        linarith

/-- **Theorem 2 (`b(6) ≤ 27`, NEW WORLD RECORD beating Tolmachev's `31` by 4!)**:
    Every subset `K ⊂ ℝ^6` of squared diameter `≤ 1` with minimum enclosing ball contact system
    `cs` (`0 ≤ r`, `r^2 ≤ 3/7`, distinguished contact `i0` with `w i0 ≥ 1/7` and `u i0 = r e_6`)
    can be covered by `27` subsets each of squared diameter `≤ 9999/10000 < 1`. -/
theorem borsuk_six_le_27 {m : ℕ} {r : ℝ}
    (cs : ContactSystem 6 m r)
    (hr_nonneg : 0 ≤ r)
    (i0 : Fin m) (hw1 : (1 / 7 : ℝ) ≤ cs.w i0)
    (hu1 : ∀ k : Fin 6, cs.u i0 k = if k = Fin.last 5 then r else 0)
    (K : Set (Fin 6 → ℝ))
    (hK_ball : ∀ x ∈ K, normSq x ≤ r ^ 2)
    (hK_diam : ∀ x ∈ K, ∀ y ∈ K, normSq (fun k => x k - y k) ≤ 1)
    (hK_u : ∀ x ∈ K, ∀ i : Fin m, normSq (fun k => x k - cs.u i k) ≤ 1) :
    ∃ (cover : Fin 27 → Set (Fin 6 → ℝ)),
      (∀ x ∈ K, ∃ a : Fin 27, x ∈ cover a) ∧
      (∀ a : Fin 27, ∀ x ∈ cover a, ∀ y ∈ cover a,
        normSq (fun k => x k - y k) ≤ 9999 / 10000) := by
  have hr_jung6 : r ^ 2 ≤ (6 : ℝ) / (2 * ((6 : ℝ) + 1)) :=
    jung_bound_of_contactSystem (by decide) cs
  have hr_jung_sq : r ^ 2 ≤ 3 / 7 := by linarith
  have hcard : Fintype.card (Option (ConeIdx 5)) = 27 := by
    rw [Fintype.card_option, card_coneIdx_5]
  let e27 : Fin 27 ≃ Option (ConeIdx 5) := (Fintype.equivFinOfCardEq hcard).symm
  suffices h : ∃ (cover : Option (ConeIdx 5) → Set (Fin 6 → ℝ)),
      (∀ x ∈ K, ∃ a, x ∈ cover a) ∧
      (∀ a, ∀ x ∈ cover a, ∀ y ∈ cover a, normSq (fun k => x k - y k) ≤ 9999 / 10000) by
    obtain ⟨cov, hcov, hdiam⟩ := h
    exact ⟨fun a => cov (e27 a),
      fun x hx => let ⟨a, ha⟩ := hcov x hx; ⟨e27.symm a, by simpa using ha⟩,
      fun a x hx y hy => hdiam (e27 a) x hx y hy⟩
  have hr_le_R3 : r ≤ 6547 / 10000 := by nlinarith
  by_cases h1 : r ≤ 6483 / 10000
  · -- CASE I: r ≤ 6483/10000; R = 6483/10000, t = 4128/10000
    set R : ℝ := 6483 / 10000
    set t : ℝ := 4128 / 10000
    let shift : (Fin 6 → ℝ) → (Fin 6 → ℝ) := fun x i => x i + if i = Fin.last 5 then (R - r) else 0
    let cov : Option (ConeIdx 5) → Set (Fin 6 → ℝ) := fun a =>
      match a with
      | none => {x ∈ K | t ≤ shift x (Fin.last 5)}
      | some idx => {x ∈ K | shift x (Fin.last 5) ≤ t ∧ inCone 5 (67 / 32) idx (horiz (shift x))}
    refine ⟨cov, ?_, ?_⟩
    · intro x hx
      by_cases ht : t ≤ shift x (Fin.last 5)
      · exact ⟨none, hx, ht⟩
      · obtain ⟨idx, hidx⟩ := exists_inCone (k := 5) (by omega) (67 / 32) (horiz (shift x))
        exact ⟨some idx, hx, le_of_not_ge ht, hidx⟩
    · intro a x hx y hy
      cases a with
      | none =>
        have hx_lens := translate_into_lens hr_nonneg h1 x (hK_ball x hx.1)
          (by simpa [hu1] using hK_u x hx.1 i0)
        have hy_lens := translate_into_lens hr_nonneg h1 y (hK_ball y hy.1)
          (by simpa [hu1] using hK_u y hy.1 i0)
        rw [← translate_dist_eq (R - r) x y]
        change normSq (fun i => shift x i - shift y i) ≤ 9999 / 10000
        have hcap := single_cap_diam_sq_le (R := R) (t := t) (by norm_num) (shift x) (shift y)
          hx_lens.1 hy_lens.1 hx.2 hy.2
        have hnum : 4 * (R ^ 2 - t ^ 2) ≤ (9999 / 10000 : ℝ) := by simp only [R, t]; norm_num
        exact hcap.trans hnum
      | some idx =>
        have hx_lens := translate_into_lens hr_nonneg h1 x (hK_ball x hx.1)
          (by simpa [hu1] using hK_u x hx.1 i0)
        have hy_lens := translate_into_lens hr_nonneg h1 y (hK_ball y hy.1)
          (by simpa [hu1] using hK_u y hy.1 i0)
        rw [← translate_dist_eq (R - r) x y]
        change normSq (fun i => shift x i - shift y i) ≤ 9999 / 10000
        have hcone := cone_dot_ge_5 idx (horiz (shift x)) (horiz (shift y)) hx.2.2 hy.2.2
        have hlow := lower_layer_diam_sq_le (R := R) (t := t) (μ := 9 / 100)
          (a0 := 25 / 100) (b0 := 8 / 100) (η := 1 / 10000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (shift x) (shift y) hx_lens.1 hy_lens.1 hx_lens.2 hy_lens.2 hx.2.1 hy.2.1 hcone
        linarith
  · push Not at h1
    by_cases h2 : r ≤ 6505 / 10000
    · -- CASE IIa: 6483/10000 < r ≤ 6505/10000; R = 6505/10000, t = 398/1000
      set R : ℝ := 6505 / 10000
      set t : ℝ := 398 / 1000
      let shift : (Fin 6 → ℝ) → (Fin 6 → ℝ) :=
        fun x i => x i + if i = Fin.last 5 then (R - r) else 0
      let cov : Option (ConeIdx 5) → Set (Fin 6 → ℝ) := fun a =>
        match a with
        | none => {x ∈ K | t ≤ shift x (Fin.last 5)}
        | some idx => {x ∈ K | shift x (Fin.last 5) ≤ t ∧ inCone 5 (67 / 32) idx (horiz (shift x))}
      refine ⟨cov, ?_, ?_⟩
      · intro x hx
        by_cases ht : t ≤ shift x (Fin.last 5)
        · exact ⟨none, hx, ht⟩
        · obtain ⟨idx, hidx⟩ := exists_inCone (k := 5) (by omega) (67 / 32) (horiz (shift x))
          exact ⟨some idx, hx, le_of_not_ge ht, hidx⟩
      · intro a x hx y hy
        cases a with
        | none =>
          have hx_orig : (3958 / 10000 : ℝ) ≤ x (Fin.last 5) := by
            have h := hx.2; simp only [shift, ↓reduceIte, R, t] at h; linarith
          have hy_orig : (3958 / 10000 : ℝ) ≤ y (Fin.last 5) := by
            have h := hy.2; simp only [shift, ↓reduceIte, R, t] at h; linarith
          have hcap := covariance_cap_diam_sq_le (d := 6) (r_lo := 6483 / 10000)
            (xm := 3958 / 10000)
            (eps := 1 / 10000) cs i0 (Fin.last 5) (by norm_num) (le_of_lt h1) hr_jung6
            (by norm_num) (by norm_num at hw1 ⊢; exact hw1) hu1 (by norm_num) x y
            (hK_ball x hx.1) (hK_ball y hy.1) (hK_diam x hx.1 y hy.1)
            (hK_u x hx.1) (hK_u y hy.1) hx_orig hy_orig (by norm_num)
          linarith
        | some idx =>
          have hx_lens := translate_into_lens hr_nonneg h2 x (hK_ball x hx.1)
            (by simpa [hu1] using hK_u x hx.1 i0)
          have hy_lens := translate_into_lens hr_nonneg h2 y (hK_ball y hy.1)
            (by simpa [hu1] using hK_u y hy.1 i0)
          rw [← translate_dist_eq (R - r) x y]
          change normSq (fun i => shift x i - shift y i) ≤ 9999 / 10000
          have hcone := cone_dot_ge_5 idx (horiz (shift x)) (horiz (shift y)) hx.2.2 hy.2.2
          have hlow := lower_layer_diam_sq_le (R := R) (t := t) (μ := 9 / 100)
            (a0 := 25 / 100) (b0 := 7 / 100) (η := 1 / 10000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (shift x) (shift y) hx_lens.1 hy_lens.1 hx_lens.2 hy_lens.2 hx.2.1 hy.2.1 hcone
          linarith
    · -- CASE IIb: 6505/10000 < r ≤ √(3/7) < 6547/10000; R = 6547/10000, t = 36/100
      push Not at h2
      set R : ℝ := 6547 / 10000
      set t : ℝ := 36 / 100
      let shift : (Fin 6 → ℝ) → (Fin 6 → ℝ) :=
        fun x i => x i + if i = Fin.last 5 then (R - r) else 0
      let cov : Option (ConeIdx 5) → Set (Fin 6 → ℝ) := fun a =>
        match a with
        | none => {x ∈ K | t ≤ shift x (Fin.last 5)}
        | some idx => {x ∈ K | shift x (Fin.last 5) ≤ t ∧ inCone 5 (67 / 32) idx (horiz (shift x))}
      refine ⟨cov, ?_, ?_⟩
      · intro x hx
        by_cases ht : t ≤ shift x (Fin.last 5)
        · exact ⟨none, hx, ht⟩
        · obtain ⟨idx, hidx⟩ := exists_inCone (k := 5) (by omega) (67 / 32) (horiz (shift x))
          exact ⟨some idx, hx, le_of_not_ge ht, hidx⟩
      · intro a x hx y hy
        cases a with
        | none =>
          have hx_orig : (3558 / 10000 : ℝ) ≤ x (Fin.last 5) := by
            have h := hx.2; simp only [shift, ↓reduceIte, R, t] at h; linarith
          have hy_orig : (3558 / 10000 : ℝ) ≤ y (Fin.last 5) := by
            have h := hy.2; simp only [shift, ↓reduceIte, R, t] at h; linarith
          have hcap := covariance_cap_diam_sq_le (d := 6) (r_lo := 6505 / 10000)
            (xm := 3558 / 10000)
            (eps := 1 / 10000) cs i0 (Fin.last 5) (by norm_num) (le_of_lt h2) hr_jung6
            (by norm_num) (by norm_num at hw1 ⊢; exact hw1) hu1 (by norm_num) x y
            (hK_ball x hx.1) (hK_ball y hy.1) (hK_diam x hx.1 y hy.1)
            (hK_u x hx.1) (hK_u y hy.1) hx_orig hy_orig (by norm_num)
          linarith
        | some idx =>
          have hx_lens := translate_into_lens hr_nonneg hr_le_R3 x (hK_ball x hx.1)
            (by simpa [hu1] using hK_u x hx.1 i0)
          have hy_lens := translate_into_lens hr_nonneg hr_le_R3 y (hK_ball y hy.1)
            (by simpa [hu1] using hK_u y hy.1 i0)
          rw [← translate_dist_eq (R - r) x y]
          change normSq (fun i => shift x i - shift y i) ≤ 9999 / 10000
          have hcone := cone_dot_ge_5 idx (horiz (shift x)) (horiz (shift y)) hx.2.2 hy.2.2
          have hlow := lower_layer_diam_sq_le (R := R) (t := t) (μ := 9 / 100)
            (a0 := 25 / 100) (b0 := 6 / 100) (η := 1 / 10000)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (shift x) (shift y) hx_lens.1 hy_lens.1 hx_lens.2 hy_lens.2 hx.2.1 hy.2.1 hcone
          linarith


end BorsukCov

end

end Papers.borsuk_d6_d8
