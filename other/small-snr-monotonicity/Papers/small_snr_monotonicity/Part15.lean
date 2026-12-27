module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Noise-Induced Spectral Outliers and Non-Monotonicity in SNR for High-Dimensional
Mixture Models",
Hexagon 2612.01055v1 (30 November 2026), https://hexagonmath.org/2612.01055v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/small-snr-monotonicity-lean/tree/e3628960cc343105228fad220a247d0ea617bd0f
-/

public import Papers.small_snr_monotonicity.Part14

/-!
# Noise-Induced Spectral Outliers and Non-Monotonicity in SNR for High-Dimensional Mixture Models
(Part 15)

Part 15 of 17 of the Lean 4 formalization of Hexagon `2612.01055v1`.
-/

namespace Papers.small_snr_monotonicity

@[expose] public section

open Filter Topology
open scoped BigOperators Matrix
namespace SolveAll.SmallSNRMonotonicity
section SharedConeTools

lemma coneSoftmax_large_beta {m : ℝ} (hm : 1 ≤ m) :
    ∀ R > 0, ∀ ε > 0, ∀ᶠ β in atTop,
      ∀ x y : ℝ, |x| ≤ R → |y| ≤ R → |coneSoftmax m β x y - (m + 2)⁻¹| ≤ ε := by
  intro R hR ε hε
  set β₀ : ℝ := max ((3 * R) ^ 2 / 2) ((12 * R / ε) ^ 2 / 2) + 1
  filter_upwards [eventually_ge_atTop β₀] with β hβ x y hx hy
  have hβ_pos : 0 < β := lt_of_lt_of_le (by dsimp only [β₀]; positivity) hβ
  have hs2β : 0 < Real.sqrt (2 * β) := Real.sqrt_pos.mpr (by positivity)
  have h3R_le : 3 * R ≤ Real.sqrt (2 * β) := by
    have h1 : (3 * R) ^ 2 ≤ 2 * β := by
      have : (3 * R) ^ 2 / 2 ≤ β :=
        ((le_max_left _ _).trans (by dsimp only [β₀]; linarith)).trans hβ
      linarith
    exact (Real.le_sqrt (by positivity) (by positivity)).mpr h1
  have h12R_le : 12 * R / ε ≤ Real.sqrt (2 * β) := by
    have h1 : (12 * R / ε) ^ 2 ≤ 2 * β := by
      have : (12 * R / ε) ^ 2 / 2 ≤ β :=
        ((le_max_right _ _).trans (by dsimp only [β₀]; linarith)).trans hβ
      linarith
    exact (Real.le_sqrt (by positivity) (by positivity)).mpr h1
  have hs3_le2 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  have harg_bd : ∀ a : ℝ, |a| ≤ 3 * R →
    |rexp (a / Real.sqrt (2 * β)) - 1| ≤ 6 * R / Real.sqrt (2 * β) := by
    intro a ha
    have ht_le : |a / Real.sqrt (2 * β)| ≤ 3 * R / Real.sqrt (2 * β) := by
      rw [abs_div, abs_of_pos hs2β]; exact div_le_div_of_nonneg_right ha hs2β.le
    have ht1 : |a / Real.sqrt (2 * β)| ≤ 1 := ht_le.trans ((div_le_one hs2β).mpr h3R_le)
    have htail := rexp_tail_bound ht1
    have hsq_le : (a / Real.sqrt (2 * β)) ^ 2 ≤ |a / Real.sqrt (2 * β)| := by
      rw [← sq_abs]; nlinarith [abs_nonneg (a / Real.sqrt (2 * β))]
    have htri :=
      abs_add_le (rexp (a / Real.sqrt (2 * β)) - 1 - a / Real.sqrt (2 * β)) (a / Real.sqrt (2 * β))
    have hrew : (rexp (a / Real.sqrt (2 * β)) - 1 - a / Real.sqrt (2 * β)) + a / Real.sqrt (2 * β) =
        rexp (a / Real.sqrt (2 * β)) - 1 := by ring
    rw [hrew] at htri
    have h2mul : 2 * (3 * R / Real.sqrt (2 * β)) = 6 * R / Real.sqrt (2 * β) := by ring
    linarith
  have ha1 : |-(Real.sqrt 3 * x - y)| ≤ 3 * R := by
    rw [abs_neg]
    calc |Real.sqrt 3 * x - y| ≤ |Real.sqrt 3 * x| + |y| := abs_sub _ _
      _ = Real.sqrt 3 * |x| + |y| := by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ 2 * R + R := by nlinarith [abs_nonneg x]
      _ = 3 * R := by ring
  have ha2 : |-(Real.sqrt 3 * x + y)| ≤ 3 * R := by
    rw [abs_neg]
    calc |Real.sqrt 3 * x + y| ≤ |Real.sqrt 3 * x| + |y| := abs_add_le _ _
      _ = Real.sqrt 3 * |x| + |y| := by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ 2 * R + R := by nlinarith [abs_nonneg x]
      _ = 3 * R := by ring
  have hr1 := harg_bd _ ha1
  have hr2 := harg_bd _ ha2
  set D := m + rexp (-(Real.sqrt 3 * x - y) / Real.sqrt (2 * β)) +
    rexp (-(Real.sqrt 3 * x + y) / Real.sqrt (2 * β))
  have hD_ge1 : 1 ≤ D := by
    have he1 := rexp_pos (-(Real.sqrt 3 * x - y) / Real.sqrt (2 * β))
    have he2 := rexp_pos (-(Real.sqrt 3 * x + y) / Real.sqrt (2 * β))
    dsimp only [D]; linarith
  have hm2_ge1 : 1 ≤ m + 2 := by linarith
  have hD_diff : |D - (m + 2)| ≤ 12 * R / Real.sqrt (2 * β) := by
    have hrew : D - (m + 2) =
        (rexp (-(Real.sqrt 3 * x - y) / Real.sqrt (2 * β)) - 1) +
        (rexp (-(Real.sqrt 3 * x + y) / Real.sqrt (2 * β)) - 1) := by dsimp only [D]; ring
    rw [hrew]
    have h2mul : 6 * R / Real.sqrt (2 * β) + 6 * R / Real.sqrt (2 * β) =
      12 * R / Real.sqrt (2 * β) := by ring
    exact (abs_add_le _ _).trans (by linarith)
  have hinv_eq : D⁻¹ - (m + 2)⁻¹ = -((D - (m + 2)) / (D * (m + 2))) := by
    rw [inv_eq_one_div, inv_eq_one_div,
      div_sub_div _ _ (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]; ring
  change |D⁻¹ - (m + 2)⁻¹| ≤ ε
  rw [hinv_eq, abs_neg, abs_div,
    abs_of_pos (mul_pos (show 0 < D by linarith) (show 0 < m + 2 by linarith))]
  have hprod_ge1 : 1 ≤ D * (m + 2) := by nlinarith
  calc |D - (m + 2)| / (D * (m + 2)) ≤ |D - (m + 2)| / 1 :=
        div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hprod_ge1
    _ = |D - (m + 2)| := div_one _
    _ ≤ 12 * R / Real.sqrt (2 * β) := hD_diff
    _ ≤ 12 * R / (12 * R / ε) := div_le_div_of_nonneg_left (by positivity) (by positivity) h12R_le
    _ = ε := by field_simp [hR.ne', hε.ne']

lemma continuous_of_prod_fin {q : ℕ} (i j : Fin q) {F : ℝ × ℝ → ℝ}
    (hF : Continuous F) :
    Continuous (fun u : Fin q → ℝ => F (u i, u j)) := by
  have hpair : Continuous (fun u : Fin q → ℝ => (u i, u j)) :=
    (continuous_apply i).prodMk (continuous_apply j)
  exact hF.comp hpair

/-- Exact 2D polynomial expectations used for Markov tail bounds. -/
lemma gaussExpect2_quad_tail (ε B R : ℝ) (_hR : 0 < R) :
    gaussExpect 2 (fun u => ε + B * ((u 0) ^ 2 + (u 1) ^ 2) / R ^ 2) = ε + 2 * B / R ^ 2 := by
  rw [gaussExpect2_eq_iter (fun x y => ε + B * (x ^ 2 + y ^ 2) / R ^ 2)]
  have hinner : ∀ x : ℝ, gaussExpect1D (fun y => ε + B * (x ^ 2 + y ^ 2) / R ^ 2) =
      (ε + B / R ^ 2) + (B / R ^ 2) * x ^ 2 := fun x => by
    have hrew : (fun y : ℝ => ε + B * (x ^ 2 + y ^ 2) / R ^ 2) =
        fun y => (ε + B * x ^ 2 / R ^ 2) + (B / R ^ 2) * y ^ 2 := funext fun y => by ring
    rw [hrew]
    have h1 : ImpIntegrable (fun y => (ε + B * x ^ 2 / R ^ 2) * gaussPdf y) :=
      impIntegrable_poly_gaussPdf continuous_const (C := |ε + B * x ^ 2 / R ^ 2|) (m :=
        0) (abs_nonneg _) fun y => by
        simp; linarith [abs_nonneg (ε + B * x ^ 2 / R ^ 2)]
    have h2 : ImpIntegrable (fun y => ((B / R ^ 2) * y ^ 2) * gaussPdf y) :=
      impIntegrable_poly_gaussPdf (continuous_const.mul (continuous_pow 2)) (C :=
        |B / R ^ 2|) (m := 2) (abs_nonneg _) fun y => by
        rw [abs_mul, abs_of_nonneg (sq_nonneg y), ← sq_abs y]; nlinarith [abs_nonneg (B / R ^ 2)]
    have h2' : ImpIntegrable (fun y => y ^ 2 * gaussPdf y) :=
      impIntegrable_poly_gaussPdf (continuous_pow 2) (C := 1) (m := 2) zero_le_one fun y => by
        rw [abs_of_nonneg (sq_nonneg y), ← sq_abs y]; linarith
    rw [gaussExpect1D_add h1 h2, gaussExpect1D_const, gaussExpect1D_const_mul _ h2',
      gaussExpect1D_sq]
    ring
  rw [gaussExpect1D_congr hinner]
  have h1 : ImpIntegrable (fun x => (ε + B / R ^ 2) * gaussPdf x) :=
    impIntegrable_poly_gaussPdf continuous_const (C := |ε + B / R ^ 2|) (m :=
      0) (abs_nonneg _) fun x => by
      simp; linarith [abs_nonneg (ε + B / R ^ 2)]
  have h2 : ImpIntegrable (fun x => ((B / R ^ 2) * x ^ 2) * gaussPdf x) :=
    impIntegrable_poly_gaussPdf (continuous_const.mul (continuous_pow 2)) (C := |B / R ^ 2|) (m :=
      2) (abs_nonneg _) fun x => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg x), ← sq_abs x]; nlinarith [abs_nonneg (B / R ^ 2)]
  have h2' : ImpIntegrable (fun x => x ^ 2 * gaussPdf x) :=
    impIntegrable_poly_gaussPdf (continuous_pow 2) (C := 1) (m := 2) zero_le_one fun x => by
      rw [abs_of_nonneg (sq_nonneg x), ← sq_abs x]; linarith
  rw [gaussExpect1D_add h1 h2, gaussExpect1D_const, gaussExpect1D_const_mul _ h2', gaussExpect1D_sq]
  ring

lemma gaussExpect2_quartic_tail_x (ε B R : ℝ) (_hR : 0 < R) :
    gaussExpect 2 (fun u => (ε + B * ((u 0) ^ 2 + (u 1) ^ 2) / R ^ 2) * ((u 0) ^ 2 + 1)) =
      2 * ε + 6 * B / R ^ 2 := by
  rw [gaussExpect2_eq_iter (fun x y => (ε + B * (x ^ 2 + y ^ 2) / R ^ 2) * (x ^ 2 + 1))]
  have hint_sq : ImpIntegrable (fun t => t ^ 2 * gaussPdf t) :=
    impIntegrable_poly_gaussPdf (continuous_pow 2) (C := 1) (m := 2) zero_le_one fun t => by
      rw [abs_of_nonneg (sq_nonneg t), ← sq_abs t]; linarith
  have hint_4 : ImpIntegrable (fun t => t ^ 4 * gaussPdf t) :=
    impIntegrable_poly_gaussPdf (continuous_pow 4) (C := 1) (m := 4) zero_le_one fun t => by
      have h4 : |t| ^ 4 = t ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
      rw [abs_of_nonneg (by positivity), h4]; linarith
  have hinner : ∀ x : ℝ, gaussExpect1D (fun y => (ε + B * (x ^ 2 + y ^ 2) / R ^ 2) * (x ^ 2 + 1)) =
      (ε + B / R ^ 2) + (ε + 2 * B / R ^ 2) * x ^ 2 + (B / R ^ 2) * x ^ 4 := fun x => by
    have hrew : (fun y : ℝ => (ε + B * (x ^ 2 + y ^ 2) / R ^ 2) * (x ^ 2 + 1)) =
        fun y => (ε + B * x ^ 2 / R ^ 2) * (x ^ 2 + 1) + ((B / R ^ 2) * (x ^ 2 + 1)) * y ^ 2 :=
          funext fun y => by ring
    rw [hrew]
    have h1 : ImpIntegrable (fun y => ((ε + B * x ^ 2 / R ^ 2) * (x ^ 2 + 1)) * gaussPdf y) :=
      impIntegrable_poly_gaussPdf continuous_const (C :=
        |(ε + B * x ^ 2 / R ^ 2) * (x ^ 2 + 1)|) (m := 0) (abs_nonneg _) fun y => by
        simp; linarith [mul_nonneg (abs_nonneg (ε + B * x ^ 2 / R ^ 2)) (abs_nonneg (x ^ 2 + 1))]
    have h2 : ImpIntegrable (fun y => (((B / R ^ 2) * (x ^ 2 + 1)) * y ^ 2) * gaussPdf y) :=
      impIntegrable_poly_gaussPdf (continuous_const.mul (continuous_pow 2)) (C :=
        |(B / R ^ 2) * (x ^ 2 + 1)|) (m := 2) (abs_nonneg _) fun y => by
        rw [abs_mul, abs_of_nonneg (sq_nonneg y), ← sq_abs y];
          nlinarith [abs_nonneg ((B / R ^ 2) * (x ^ 2 + 1))]
    rw [gaussExpect1D_add h1 h2, gaussExpect1D_const, gaussExpect1D_const_mul _ hint_sq,
      gaussExpect1D_sq]
    ring
  rw [gaussExpect1D_congr hinner]
  have h1 : ImpIntegrable (fun x => (ε + B / R ^ 2) * gaussPdf x) :=
    impIntegrable_poly_gaussPdf continuous_const (C := |ε + B / R ^ 2|) (m :=
      0) (abs_nonneg _) fun x => by
      simp; linarith [abs_nonneg (ε + B / R ^ 2)]
  have h2 : ImpIntegrable (fun x => ((ε + 2 * B / R ^ 2) * x ^ 2) * gaussPdf x) :=
    impIntegrable_poly_gaussPdf (continuous_const.mul (continuous_pow 2)) (C :=
      |ε + 2 * B / R ^ 2|) (m := 2) (abs_nonneg _) fun x => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg x), ← sq_abs x];
        nlinarith [abs_nonneg (ε + 2 * B / R ^ 2)]
  have h3 : ImpIntegrable (fun x => ((B / R ^ 2) * x ^ 4) * gaussPdf x) :=
    impIntegrable_poly_gaussPdf (continuous_const.mul (continuous_pow 4)) (C := |B / R ^ 2|) (m :=
      4) (abs_nonneg _) fun x => by
      have h4 : |x| ^ 4 = x ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
      have hx4 : 0 ≤ x ^ 4 := by rw [← h4]; positivity
      rw [abs_mul, abs_of_nonneg hx4, h4]; nlinarith [abs_nonneg (B / R ^ 2)]
  obtain ⟨I1, hI1⟩ := h1
  obtain ⟨I2, hI2⟩ := h2
  have h12 :
    ImpIntegrable (fun x => ((ε + B / R ^ 2) + (ε + 2 * B / R ^ 2) * x ^ 2) * gaussPdf x) := by
    have : (fun x => ((ε + B / R ^ 2) + (ε + 2 * B / R ^ 2) * x ^ 2) * gaussPdf x) =
        fun x => (ε + B / R ^ 2) * gaussPdf x + ((ε + 2 * B / R ^ 2) * x ^ 2) * gaussPdf x :=
          funext fun x => by ring
    rw [this]; exact ⟨I1 + I2, hasImpInt_add hI1 hI2⟩
  rw [gaussExpect1D_add h12 h3, gaussExpect1D_add ⟨I1, hI1⟩ ⟨I2, hI2⟩, gaussExpect1D_const,
    gaussExpect1D_const_mul _ hint_sq, gaussExpect1D_const_mul _ hint_4, gaussExpect1D_sq,
      gaussExpect1D_pow4]
  ring

/-- Polynomial Markov bounds for 2D Gaussian expectations of bounded functions small on `[-R,
R]²`. -/
lemma gaussExpect2_bounds_of_compact {F : ℝ → ℝ → ℝ} (hFc : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    {B ε R : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε) (hR : 0 < R)
    (hglob : ∀ x y : ℝ, |F x y| ≤ B)
    (hcomp : ∀ x y : ℝ, |x| ≤ R → |y| ≤ R → |F x y| ≤ ε) :
    |gaussExpect 2 (fun u => F (u 0) (u 1))| ≤ ε + 2 * B / R ^ 2 ∧
    |gaussExpect 2 (fun u => F (u 0) (u 1) * ((u 0) ^ 2 - 1))| ≤ 2 * ε + 6 * B / R ^ 2 ∧
    |gaussExpect 2 (fun u => F (u 0) (u 1) * ((u 1) ^ 2 - 1))| ≤ 2 * ε + 6 * B / R ^ 2 := by
  have hpt : ∀ x y : ℝ, |F x y| ≤ ε + B * (x ^ 2 + y ^ 2) / R ^ 2 := fun x y => by
    by_cases hxy : |x| ≤ R ∧ |y| ≤ R
    · have h1 := hcomp x y hxy.1 hxy.2
      have h2 : 0 ≤ B * (x ^ 2 + y ^ 2) / R ^ 2 := by positivity
      linarith
    · have hgt : R ^ 2 ≤ x ^ 2 + y ^ 2 := by
        rw [not_and_or] at hxy
        rcases hxy with hx | hy
        · have hx' : R ≤ |x| := le_of_not_ge hx
          have := pow_le_pow_left₀ hR.le hx' 2
          rw [sq_abs] at this; linarith [sq_nonneg y]
        · have hy' : R ≤ |y| := le_of_not_ge hy
          have := pow_le_pow_left₀ hR.le hy' 2
          rw [sq_abs] at this; linarith [sq_nonneg x]
      have h1 : 1 ≤ (x ^ 2 + y ^ 2) / R ^ 2 := (one_le_div (sq_pos_of_pos hR)).mpr hgt
      have h2 : B ≤ B * ((x ^ 2 + y ^ 2) / R ^ 2) := by nlinarith
      calc |F x y| ≤ B := hglob x y
        _ ≤ B * ((x ^ 2 + y ^ 2) / R ^ 2) := h2
        _ = B * (x ^ 2 + y ^ 2) / R ^ 2 := by ring
        _ ≤ ε + B * (x ^ 2 + y ^ 2) / R ^ 2 := by linarith
  have hF_c2 : Continuous (fun u : Fin 2 → ℝ => F (u 0) (u 1)) :=
    continuous_of_prod_fin (0 : Fin 2) 1 hFc
  have hpgF : PolyGrowth 2 (fun u => F (u 0) (u 1)) :=
    polyGrowth_of_bounded (M := B) hF_c2 hB fun u => hglob (u 0) (u 1)
  have hpgU : PolyGrowth 2 (fun u => ε + B * ((u 0) ^ 2 + (u 1) ^ 2) / R ^ 2) := by
    have h0 : PolyGrowth 2 (fun u : Fin 2 → ℝ => (u 0) ^ 2) := by
      simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 0) (polyGrowth_coord (q := 2) 0)
    have h1 : PolyGrowth 2 (fun u : Fin 2 → ℝ => (u 1) ^ 2) := by
      simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 1) (polyGrowth_coord (q := 2) 1)
    have h2 :=
      polyGrowth_add (polyGrowth_const (q :=
      2) ε) (polyGrowth_const_mul (B / R ^ 2) (polyGrowth_add h0 h1))
    convert h2 using 1; ext u; ring
  have hpg_x2_sub : PolyGrowth 2 (fun u : Fin 2 → ℝ => (u 0) ^ 2 - 1) :=
    polyGrowth_sub (by
      simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 0) (polyGrowth_coord (q := 2) 0))
      (polyGrowth_const 1)
  have hpg_x2_add : PolyGrowth 2 (fun u : Fin 2 → ℝ => (u 0) ^ 2 + 1) :=
    polyGrowth_add (by
      simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 0) (polyGrowth_coord (q := 2) 0))
      (polyGrowth_const 1)
  have hpg_y2_sub : PolyGrowth 2 (fun u : Fin 2 → ℝ => (u 1) ^ 2 - 1) :=
    polyGrowth_sub (by
      simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 1) (polyGrowth_coord (q := 2) 1))
      (polyGrowth_const 1)
  have hpg_y2_add : PolyGrowth 2 (fun u : Fin 2 → ℝ => (u 1) ^ 2 + 1) :=
    polyGrowth_add (by
      simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 1) (polyGrowth_coord (q := 2) 1))
      (polyGrowth_const 1)
  have habs_le_of_pg : ∀ {G U : (Fin 2 → ℝ) → ℝ}, PolyGrowth 2 G → PolyGrowth 2 U →
      (∀ u, |G u| ≤ U u) → |gaussExpect 2 G| ≤ gaussExpect 2 U := fun {G U} hG hU hbd => by
    have h1 := gaussExpect_mono hG hU fun u => (le_abs_self (G u)).trans (hbd u)
    have h2 := gaussExpect_mono (polyGrowth_const_mul (-1) hU) hG fun u => by
      have := (abs_le.mp (hbd u)).1; linarith
    rw [gaussExpect_const_mul (-1) hU] at h2
    exact abs_le.mpr ⟨by linarith, h1⟩
  refine ⟨?_, ?_, ?_⟩
  · calc |gaussExpect 2 (fun u => F (u 0) (u 1))|
        ≤ gaussExpect 2 (fun u => ε + B * ((u 0) ^ 2 + (u 1) ^ 2) / R ^ 2) :=
          habs_le_of_pg hpgF hpgU fun u => hpt (u 0) (u 1)
      _ = ε + 2 * B / R ^ 2 := gaussExpect2_quad_tail ε B R hR
  · calc |gaussExpect 2 (fun u => F (u 0) (u 1) * ((u 0) ^ 2 - 1))|
        ≤ gaussExpect 2 (fun u => (ε + B * ((u 0) ^ 2 + (u 1) ^ 2) / R ^ 2) * ((u 0) ^ 2 + 1)) :=
          habs_le_of_pg (polyGrowth_mul hpgF hpg_x2_sub) (polyGrowth_mul hpgU hpg_x2_add) fun u =>
            by
            rw [abs_mul]
            have h1 : |(u 0) ^ 2 - 1| ≤ (u 0) ^ 2 + 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
            exact mul_le_mul (hpt (u 0) (u 1)) h1 (abs_nonneg _) (by positivity)
      _ = 2 * ε + 6 * B / R ^ 2 := gaussExpect2_quartic_tail_x ε B R hR
  · have hswap :
      gaussExpect 2 (fun u => (ε + B * ((u 0) ^ 2 + (u 1) ^ 2) / R ^ 2) * ((u 1) ^ 2 + 1)) =
        gaussExpect 2 (fun u => (ε + B * ((u 0) ^ 2 + (u 1) ^ 2) / R ^ 2) * ((u 0) ^ 2 + 1)) := by
      have hs := gaussExpect_swap_zero_one (q := 0) (polyGrowth_mul hpgU hpg_y2_add)
      rw [← hs]; refine gaussExpect_congr fun u => ?_
      simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
    calc |gaussExpect 2 (fun u => F (u 0) (u 1) * ((u 1) ^ 2 - 1))|
        ≤ gaussExpect 2 (fun u => (ε + B * ((u 0) ^ 2 + (u 1) ^ 2) / R ^ 2) * ((u 1) ^ 2 + 1)) :=
          habs_le_of_pg (polyGrowth_mul hpgF hpg_y2_sub) (polyGrowth_mul hpgU hpg_y2_add) fun u =>
            by
            rw [abs_mul]
            have h1 : |(u 1) ^ 2 - 1| ≤ (u 1) ^ 2 + 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
            exact mul_le_mul (hpt (u 0) (u 1)) h1 (abs_nonneg _) (by positivity)
      _ = 2 * ε + 6 * B / R ^ 2 := by rw [hswap, gaussExpect2_quartic_tail_x ε B R hR]

/-- Exact orthogonal conjugation formula for `deltaMatrix` when `k = 1` and `p = 1`. -/
lemma deltaMatrix_conj_orth_one {C : ℕ} (M : Mode) (c : Fin 1 → Fin C) (α : Fin C)
    (G : Matrix (Fin (C + 1)) (Fin (C + 1)) ℝ) (β t c₀ : ℝ)
    (Q : Matrix (Fin (C + 1)) (Fin (C + 1)) ℝ) (hQ : Qᵀ * Q = 1)
    (hc₀ : c₀ < 1) (htW : ∀ g, t * fWeight M c α G β 0 g ≤ c₀) (a b : Fin (C + 1)) :
    (Qᵀ * deltaMatrix M (fun _ => 1) c α G β t * Q) a b =
      gaussExpect (C + 1) (fun u =>
        let fb := fWeight M c α G β 0 (Q *ᵥ u)
        let w := Qᵀ *ᵥ (fun i => psdSqrt G i (idxMu (0 : Fin 1)))
        (fb / (1 - t * fb)) *
          (u a * u b - (if a = b then (1 : ℝ) else 0) +
            Real.sqrt β * (u a * w b + w a * u b) + β * w a * w b)) := by
  let W := fWeight M c α G β 0
  have hWc : Continuous W := continuous_fWeight M c α G β 0
  have hW0 : ∀ g, 0 ≤ W g := fWeight_nonneg M c α G β 0
  have hW1 : ∀ g, W g ≤ 1 := fWeight_le_one M c α G β 0
  have h1c : 0 < 1 - c₀ := sub_pos.mpr hc₀
  have hpg_r : PolyGrowth (C + 1) (fun g => W g / (1 - t * W g)) := by
    have hc : Continuous (fun g => W g / (1 - t * W g)) :=
      hWc.div (continuous_const.sub (continuous_const.mul hWc)) fun g => ne_of_gt (by
        linarith [htW g])
    refine polyGrowth_of_bounded (M := (1 - c₀)⁻¹) hc (by positivity) fun g => ?_
    rw [abs_of_nonneg (div_nonneg (hW0 g) (by linarith [htW g])), ← one_div]
    exact div_le_div₀ zero_le_one (hW1 g) h1c (by linarith [htW g])
  let v : Fin (C + 1) → ℝ := fun i => psdSqrt G i (idxMu (0 : Fin 1))
  let term : Fin (C + 1) → Fin (C + 1) → (Fin (C + 1) → ℝ) → ℝ := fun i j g =>
    (W g / (1 - t * W g)) *
      (g i * g j - (if i = j then (1 : ℝ) else 0) +
        Real.sqrt β * (g i * v j + v i * g j) + β * v i * v j)
  have hpg_term : ∀ i j, PolyGrowth (C + 1) (term i j) := fun i j => by
    have hci := polyGrowth_coord (q := C + 1) i
    have hcj := polyGrowth_coord (q := C + 1) j
    have hq : PolyGrowth (C + 1) (fun g : Fin (C + 1) → ℝ =>
        g i * g j - (if i = j then (1 : ℝ) else 0) +
          Real.sqrt β * (g i * v j + v i * g j) + β * v i * v j) :=
      polyGrowth_add (polyGrowth_add (polyGrowth_sub (polyGrowth_mul hci hcj) (polyGrowth_const _))
        (polyGrowth_const_mul _ (polyGrowth_add (polyGrowth_mul hci (polyGrowth_const _))
          (polyGrowth_mul (polyGrowth_const _) hcj)))) (polyGrowth_const _)
    exact polyGrowth_mul hpg_r hq
  have hΔ : ∀ i j, deltaMatrix M (fun _ => 1) c α G β t i j = gaussExpect (C + 1) (term i j) :=
    fun i j => by
    unfold deltaMatrix mixExpect
    simp only [Fin.sum_univ_one, one_mul]; rfl
  have hexp : (Qᵀ * deltaMatrix M (fun _ => 1) c α G β t * Q) a b =
      ∑ j : Fin (C + 1), ∑ i : Fin (C + 1), (Q i a * Q j b) * gaussExpect (C + 1) (term i j) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hΔ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hexp]
  have hsum_in : ∑ j : Fin (C + 1), ∑ i : Fin (C + 1),
    (Q i a * Q j b) * gaussExpect (C + 1) (term i j) =
      gaussExpect (C + 1) (fun g =>
        ∑ j : Fin (C + 1), ∑ i : Fin (C + 1), (Q i a * Q j b) * term i j g) := by
    rw [gaussExpect_sum Finset.univ _ (fun j _ => by
      have h1 : PolyGrowth (C + 1) (fun g => ∑ i : Fin (C + 1), (Q i a * Q j b) * term i j g) := by
        clear * - hpg_term
        induction (Finset.univ : Finset (Fin (C + 1))) using Finset.induction with
        | empty => simpa using polyGrowth_const (q := C + 1) 0
        | insert x s hx ih =>
          have : (fun g => ∑ i ∈ insert x s, (Q i a * Q j b) * term i j g) =
              fun g => (Q x a * Q j b) * term x j g + ∑ i ∈ s, (Q i a * Q j b) * term i j g :=
            funext fun g => Finset.sum_insert hx
          rw [this]; exact polyGrowth_add (polyGrowth_const_mul _ (hpg_term x j)) ih
      exact h1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [gaussExpect_sum Finset.univ _ (fun i _ => polyGrowth_const_mul _ (hpg_term i j))]
    refine Finset.sum_congr rfl fun i _ =>
      (gaussExpect_const_mul (Q i a * Q j b) (hpg_term i j)).symm
  rw [hsum_in]
  let w : Fin (C + 1) → ℝ := Qᵀ *ᵥ v
  have hcollapse : ∀ g : Fin (C + 1) → ℝ,
      ∑ j : Fin (C + 1), ∑ i : Fin (C + 1), (Q i a * Q j b) * term i j g =
        (W g / (1 - t * W g)) *
          ((Qᵀ *ᵥ g) a * (Qᵀ *ᵥ g) b - (if a = b then (1 : ℝ) else 0) +
            Real.sqrt β * ((Qᵀ *ᵥ g) a * w b + w a * (Qᵀ *ᵥ g) b) + β * w a * w b) := fun g => by
    have hmul_out : ∑ j : Fin (C + 1), ∑ i : Fin (C + 1), (Q i a * Q j b) * term i j g =
        (W g / (1 - t * W g)) * ∑ j : Fin (C + 1), ∑ i : Fin (C + 1),
          (Q i a * Q j b) * (g i * g j - (if i = j then (1 : ℝ) else 0) +
            Real.sqrt β * (g i * v j + v i * g j) + β * v i * v j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by dsimp only [term]; ring
    rw [hmul_out]; congr 1
    have hsplit : ∀ j i, (Q i a * Q j b) * (g i * g j - (if i = j then (1 : ℝ) else 0) +
          Real.sqrt β * (g i * v j + v i * g j) + β * v i * v j) =
        ((Q i a * g i) * (Q j b * g j) - (Q i a * Q j b) * (if i = j then (1 : ℝ) else 0)) +
        ((Real.sqrt β * ((Q i a * g i) * (Q j b * v j)) +
          Real.sqrt β * ((Q i a * v i) * (Q j b * g j))) +
          β * ((Q i a * v i) * (Q j b * v j))) := fun j i => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hQab : ∑ j : Fin (C + 1), ∑ i : Fin (C + 1),
      Q i a * Q j b * (if i = j then (1 : ℝ) else 0) =
        if a = b then (1 : ℝ) else 0 := by
      have h1 : ∀ j, ∑ i : Fin (C + 1),
        Q i a * Q j b * (if i = j then (1 : ℝ) else 0) = Q j a * Q j b := fun j => by
        rw [Finset.sum_eq_single j (fun i _ hij => by simp [hij]) (fun h =>
          absurd (Finset.mem_univ j) h)]
        simp
      simp_rw [h1]
      have h2 := congrFun (congrFun hQ a) b
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h2
    have hmul_sum_pair : ∀ (x y : Fin (C + 1) → ℝ),
        ∑ j : Fin (C + 1), ∑ i : Fin (C + 1), (Q i a * x i) * (Q j b * y j) =
          (Qᵀ *ᵥ x) a * (Qᵀ *ᵥ y) b := fun x y => by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      simp [Matrix.mulVec, dotProduct]
    rw [hmul_sum_pair g g, hQab, hmul_sum_pair g v, hmul_sum_pair v g, hmul_sum_pair v v]
    change _ = (Qᵀ *ᵥ g) a * (Qᵀ *ᵥ g) b - (if a = b then (1 : ℝ) else 0) +
      Real.sqrt β * ((Qᵀ *ᵥ g) a * (Qᵀ *ᵥ v) b + (Qᵀ *ᵥ v) a * (Qᵀ *ᵥ g) b) +
        β * (Qᵀ *ᵥ v) a * (Qᵀ *ᵥ v) b
    ring
  rw [gaussExpect_congr hcollapse]
  have hpg_col : PolyGrowth (C + 1) (fun g => (W g / (1 - t * W g)) *
      ((Qᵀ *ᵥ g) a * (Qᵀ *ᵥ g) b - (if a = b then (1 : ℝ) else 0) +
        Real.sqrt β * ((Qᵀ *ᵥ g) a * w b + w a * (Qᵀ *ᵥ g) b) + β * w a * w b)) := by
    have hlin : ∀ k : Fin (C + 1), PolyGrowth (C + 1) (fun g : Fin (C + 1) → ℝ => (Qᵀ *ᵥ g) k) :=
      fun k => by
      have hrew : (fun g : Fin (C + 1) → ℝ => (Qᵀ *ᵥ g) k) = fun g =>
        ∑ i : Fin (C + 1), Q i k * g i :=
        funext fun g => by simp [Matrix.mulVec, dotProduct]
      rw [hrew]
      clear * -
      induction (Finset.univ : Finset (Fin (C + 1))) using Finset.induction with
      | empty => simpa using polyGrowth_const (q := C + 1) 0
      | insert x s hx ih =>
        have : (fun g : Fin (C + 1) → ℝ => ∑ i ∈ insert x s, Q i k * g i) =
            fun g => Q x k * g x + ∑ i ∈ s, Q i k * g i := funext fun g => Finset.sum_insert hx
        rw [this]; exact polyGrowth_add (polyGrowth_const_mul _ (polyGrowth_coord x)) ih
    exact polyGrowth_mul hpg_r (polyGrowth_add (polyGrowth_add
      (polyGrowth_sub (polyGrowth_mul (hlin a) (hlin b)) (polyGrowth_const _))
      (polyGrowth_const_mul _ (polyGrowth_add (polyGrowth_mul (hlin a) (polyGrowth_const _))
        (polyGrowth_mul (polyGrowth_const _) (hlin b))))) (polyGrowth_const _))
  rw [← gaussExpect_orth hQ hpg_col]
  refine gaussExpect_congr fun u => ?_
  have hQu : Qᵀ *ᵥ (Q *ᵥ u) = u := by rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  rw [hQu]

end SharedConeTools

section CounterexampleA

/-- Mode-dependent weight profile `w_H(s) = s(1 - s)` and `w_I(s) = s^2` (when `c(0) ≠ α`). -/
def modeWeight (M : Mode) (s : ℝ) : ℝ :=
  match M with
  | Mode.H => s * (1 - s)
  | Mode.I => s ^ 2

lemma modeWeight_nonneg (M : Mode) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : 0 ≤ modeWeight M s := by
  cases M <;> unfold modeWeight <;> nlinarith

lemma modeWeight_le_quarter (M : Mode) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 1 / 2) : modeWeight M s ≤
  1 / 4 := by
  cases M <;> unfold modeWeight <;> nlinarith [sq_nonneg (s - 1 / 2)]

lemma modeWeight_lipschitz (M : Mode) {s₁ s₂ : ℝ} (h10 : 0 ≤ s₁) (h11 : s₁ ≤ 1)
    (h20 : 0 ≤ s₂) (h21 : s₂ ≤ 1) : |modeWeight M s₁ - modeWeight M s₂| ≤ 2 * |s₁ - s₂| := by
  cases M <;> unfold modeWeight
  · have hrew : s₁ * (1 - s₁) - s₂ * (1 - s₂) = (1 - s₁ - s₂) * (s₁ - s₂) := by ring
    rw [hrew, abs_mul]
    have hbd : |1 - s₁ - s₂| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
  · have hrew : s₁ ^ 2 - s₂ ^ 2 = (s₁ + s₂) * (s₁ - s₂) := by ring
    rw [hrew, abs_mul]
    have hbd : |s₁ + s₂| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)

/-- Concrete Counterexample A data: `C = 4, k = 1, p = ![1], c = ![2], α = 0, φ = 25`. -/
def pA : Fin 1 → ℝ := fun _ => 1
/-- Auxiliary definition `cA`. -/
def cA : Fin 1 → Fin 4 := fun _ => ⟨2, by decide⟩
/-- Auxiliary definition `αA`. -/
def αA : Fin 4 := 0
/-- Auxiliary definition `φA`. -/
def φA : ℝ := 25

/-- Auxiliary definition `xA`. -/
def xA : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of ![![1, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

/-- Auxiliary definition `μA`. -/
def μA : Matrix (Fin 3) (Fin 1) ℝ := 0

/-- Auxiliary definition `GA`. -/
def GA : Matrix (Fin (4 + 1)) (Fin (4 + 1)) ℝ :=
  (joinCols xA μA)ᵀ * joinCols xA μA

lemma pA_pos : ∀ b : Fin 1, 0 < pA b := fun _ => zero_lt_one
lemma pA_nonneg : ∀ b : Fin 1, 0 ≤ pA b := fun _ => zero_le_one
lemma pA_sum : ∑ b : Fin 1, pA b = 1 := by simp [pA]
lemma φA_pos : 0 < φA := by norm_num [φA]
lemma isFeasibleGram_GA : IsFeasibleGram GA := ⟨3, xA, μA, rfl⟩

/-- Explicit PSD square root of `topLeftBlock GA`. -/
noncomputable def R4A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![
  ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0, 0],
  ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0, 0],
  ![0, 0, 1, 0],
  ![0, 0, 0, 1]
]

/-- Explicit PSD square root of `GA`. -/
noncomputable def R5A : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of ![
  ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0, 0, 0],
  ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0, 0, 0],
  ![0, 0, 1, 0, 0],
  ![0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 0]
]

lemma psdSqrt_topLeftBlock_GA : psdSqrt (topLeftBlock GA) = R4A := by
  have hGpsd : IsPsd GA := isPsd_of_isFeasibleGram isFeasibleGram_GA
  have hTL : IsPsd (topLeftBlock GA) := isPsd_submatrix hGpsd idxX
  have hR : IsPsd R4A := by
    refine ⟨?_, fun v => ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [R4A]
    · have hq : v ⬝ᵥ (R4A *ᵥ v) = (1 / Real.sqrt 2) * (v 0 + v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, R4A]; ring
      rw [hq]; positivity
  rw [psdSqrt_eq_iff hTL hR]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [R4A, topLeftBlock, GA, joinCols, xA, μA, idxX, Matrix.mul_apply, Fin.sum_univ_four,
      Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.transpose_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Nat.reduceAdd, Fin.reduceFinMk] <;>
    norm_num <;> (field_simp [hs2_ne]; linarith [hs2])

lemma psdSqrt_GA : psdSqrt GA = R5A := by
  have hGpsd : IsPsd GA := isPsd_of_isFeasibleGram isFeasibleGram_GA
  have hR : IsPsd R5A := by
    refine ⟨?_, fun v => ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [R5A]
    · have hq : v ⬝ᵥ (R5A *ᵥ v) = (1 / Real.sqrt 2) * (v 0 + v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_five, R5A]; ring
      rw [hq]; positivity
  rw [psdSqrt_eq_iff hGpsd hR]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [R5A, GA, joinCols, xA, μA, Matrix.mul_apply, Fin.sum_univ_five, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.transpose_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, Nat.reduceAdd,
      Fin.reduceFinMk] <;>
    norm_num <;> (field_simp [hs2_ne]; linarith [hs2])

lemma psdSqrt_GA_muCol (i : Fin 5) : psdSqrt GA i (idxMu (0 : Fin 1)) = 0 := by
  rw [psdSqrt_GA]; fin_cases i <;> simp [R5A, idxMu]

lemma muColX_GA (i : Fin 4) : muColX GA (0 : Fin 1) i = 0 := by
  fin_cases i <;> simp [muColX, GA, joinCols, xA, μA, idxX, idxMu, Matrix.mul_apply]

/-- Explicit 5×5 orthogonal change of coordinates for Counterexample A. -/
noncomputable def QA : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of ![
  ![1 / Real.sqrt 3, 0, 1 / Real.sqrt 6, 1 / Real.sqrt 2, 0],
  ![1 / Real.sqrt 3, 0, 1 / Real.sqrt 6, -(1 / Real.sqrt 2), 0],
  ![-(1 / Real.sqrt 6), 1 / Real.sqrt 2, 1 / Real.sqrt 3, 0, 0],
  ![-(1 / Real.sqrt 6), -(1 / Real.sqrt 2), 1 / Real.sqrt 3, 0, 0],
  ![0, 0, 0, 0, 1]
]

lemma QA_orth : QAᵀ * QA = 1 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h6ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext i j
  fin_cases i <;> fin_cases j <;> (
    simp only [QA, Matrix.mul_apply, Fin.sum_univ_five, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Matrix.transpose_apply, Matrix.one_apply,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    field_simp [h2ne, h3ne, h6ne]; nlinarith [hs2, hs3, hs6])

/-- Exact softmax reduction for Counterexample A under `g = QA *ᵥ u`. -/
lemma softmax_GA_QA {β : ℝ} (hβ : 0 < β) (u : Fin 5 → ℝ) :
    softmax αA (softmaxArg GA β 0 (QA *ᵥ u)) = coneSoftmax 2 β (u 0) (u 1) := by
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h6ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hβne : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  have hs6_eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2β : Real.sqrt (2 * β) = Real.sqrt 2 * Real.sqrt β := Real.sqrt_mul (by norm_num) β
  set z0 := (2 / Real.sqrt 6) * u 0 + (1 / Real.sqrt 3) * u 2
  set z1 := -(1 / Real.sqrt 6) * u 0 + (1 / Real.sqrt 2) * u 1 + (1 / Real.sqrt 3) * u 2
  set z2 := -(1 / Real.sqrt 6) * u 0 - (1 / Real.sqrt 2) * u 1 + (1 / Real.sqrt 3) * u 2
  have harg : ∀ j : Fin 4, softmaxArg GA β 0 (QA *ᵥ u) j =
      (match j with | ⟨0, _⟩ => z0 | ⟨1, _⟩ => z0 | ⟨2, _⟩ => z1 | ⟨3, _⟩ => z2) / Real.sqrt β := by
    intro j
    unfold softmaxArg
    rw [muColX_GA, zero_add, psdSqrt_topLeftBlock_GA]
    congr 1
    fin_cases j <;>
      simp only [R4A, headX, idxX, QA, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Fin.sum_univ_five, z0, z1, z2, hs6_eq, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Nat.reduceAdd] <;>
      norm_num <;>
      (field_simp [h2ne, h3ne]; ring_nf) <;> (simp only [hs2]; ring)
  unfold softmax αA
  rw [Fin.sum_univ_four, harg 0, harg 1, harg 2, harg 3]
  have hpos := rexp_pos (z0 / Real.sqrt β)
  have hdiff1 : z1 / Real.sqrt β - z0 / Real.sqrt β =
    -(Real.sqrt 3 * u 0 - u 1) / Real.sqrt (2 * β) := by
    dsimp only [z0, z1]; rw [hs6_eq, hs2β]; field_simp [h2ne, h3ne, hβne]; ring_nf; simp only [hs3]
  have hdiff2 : z2 / Real.sqrt β - z0 / Real.sqrt β =
    -(Real.sqrt 3 * u 0 + u 1) / Real.sqrt (2 * β) := by
    dsimp only [z0, z2]; rw [hs6_eq, hs2β]; field_simp [h2ne, h3ne, hβne]; ring_nf; simp only [hs3]
  unfold coneSoftmax
  rw [← hdiff1, ← hdiff2, rexp_sub, rexp_sub]
  have hden : 2 + rexp (z1 / Real.sqrt β) / rexp (z0 / Real.sqrt β) +
      rexp (z2 / Real.sqrt β) / rexp (z0 / Real.sqrt β) ≠ 0 := by
    have := rexp_pos (z1 / Real.sqrt β)
    have := rexp_pos (z2 / Real.sqrt β)
    positivity
  rw [inv_eq_one_div, div_eq_div_iff (by
    linarith [rexp_pos (z1 / Real.sqrt β), rexp_pos (z2 / Real.sqrt β)]) hden]
  field_simp [hpos.ne']; ring

lemma fWeight_GA_QA (M : Mode) {β : ℝ} (hβ : 0 < β) (u : Fin 5 → ℝ) :
    fWeight M cA αA GA β 0 (QA *ᵥ u) = modeWeight M (coneSoftmax 2 β (u 0) (u 1)) := by
  unfold fWeight
  rw [softmax_GA_QA hβ u]
  cases M
  · rfl
  · have hne : cA 0 ≠ αA := by decide
    simp [modeWeight, hne]

lemma fWeight_GA_le_quarter (M : Mode) {β : ℝ} (hβ : 0 < β) (g : Fin 5 → ℝ) :
    fWeight M cA αA GA β 0 g ≤ 1 / 4 := by
  have hQg : QA *ᵥ (QAᵀ *ᵥ g) = g := by
    have h1 : QA * QAᵀ = 1 := mul_eq_one_comm.mp QA_orth
    rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  rw [← hQg, fWeight_GA_QA M hβ]
  exact modeWeight_le_quarter M (coneSoftmax_pos (m := 2) (by norm_num) _ _).le
    (by simpa [one_div] using coneSoftmax_le_inv (m := 2) (by
          norm_num) ((QAᵀ *ᵥ g) 0) ((QAᵀ *ᵥ g) 1))

lemma coneSoftmax2_pos (β x y : ℝ) : 0 < coneSoftmax 2 β x y :=
  coneSoftmax_pos (m := 2) (by norm_num) x y

lemma coneSoftmax2_le_half (β x y : ℝ) : coneSoftmax 2 β x y ≤ 1 / 2 := by
  simpa [one_div] using coneSoftmax_le_inv (m := 2) (by norm_num) x y

lemma modeWeight_cone2_nonneg (M : Mode) (β x y : ℝ) :
    0 ≤ modeWeight M (coneSoftmax 2 β x y) :=
  modeWeight_nonneg M (coneSoftmax2_pos β x y).le ((coneSoftmax2_le_half β x y).trans (by norm_num))

lemma modeWeight_cone2_le_quarter (M : Mode) (β x y : ℝ) :
    modeWeight M (coneSoftmax 2 β x y) ≤ 1 / 4 :=
  modeWeight_le_quarter M (coneSoftmax2_pos β x y).le (coneSoftmax2_le_half β x y)

lemma modeWeight_cone2_cont (M : Mode) (β : ℝ) :
    Continuous (fun p : ℝ × ℝ => modeWeight M (coneSoftmax 2 β p.1 p.2)) := by
  have hcs := coneSoftmax_continuous (m := 2) (β := β) (by norm_num)
  cases M <;> unfold modeWeight
  · exact hcs.mul (continuous_const.sub hcs)
  · exact hcs.pow 2

/-- 2D eigenvalue functions for Counterexample A after diagonalization by `QA`. -/
noncomputable def lam0A (M : Mode) (β t : ℝ) : ℝ :=
  gaussExpect 2 (fun u =>
    let w := modeWeight M (coneSoftmax 2 β (u 0) (u 1))
    (w / (1 - t * w)) * ((u 0) ^ 2 - 1))

/-- Auxiliary definition `lam1A`. -/
noncomputable def lam1A (M : Mode) (β t : ℝ) : ℝ :=
  gaussExpect 2 (fun u =>
    let w := modeWeight M (coneSoftmax 2 β (u 0) (u 1))
    (w / (1 - t * w)) * ((u 1) ^ 2 - 1))

/-- Dropping the 3 trailing standard Gaussian coordinates of a 5D expectation depending only on
`(u 0, u 1)`. -/
lemma gaussExpect5_drop_tail (f : ℝ → ℝ → ℝ) :
    gaussExpect 5 (fun u => f (u 0) (u 1)) = gaussExpect 2 (fun u => f (u 0) (u 1)) := by
  simp only [gaussExpect, Fin.cons_zero, Fin.cons_one, gaussExpect1D_const]

/-- 5D expectation of `h(u 0, u 1) * (u a ^ 2 - 1)` vanishes for `a ∈ {2, 3, 4}`. -/
lemma gaussExpect5_tail_sq_sub_one (f : ℝ → ℝ → ℝ) (a : Fin 5) (ha : 2 ≤ a.val) :
    gaussExpect 5 (fun u => f (u 0) (u 1) * ((u a) ^ 2 - 1)) = 0 := by
  have hint_sq : ImpIntegrable (fun t => t ^ 2 * gaussPdf t) :=
    impIntegrable_poly_gaussPdf (continuous_pow 2) (C := 1) (m := 2) zero_le_one fun t => by
      rw [abs_of_nonneg (sq_nonneg t), ← sq_abs]; linarith
  have hint_1 : ImpIntegrable (fun t => (1 : ℝ) * gaussPdf t) :=
    impIntegrable_poly_gaussPdf continuous_const (C := 1) (m := 0) zero_le_one fun t => by simp
  have h1d : ∀ c : ℝ, gaussExpect1D (fun t => c * (t ^ 2 - 1)) = 0 := fun c => by
    obtain ⟨I1, hI1⟩ := hint_sq
    obtain ⟨I2, hI2⟩ := hint_1
    have hsub : ImpIntegrable (fun t => (t ^ 2 - 1) * gaussPdf t) := by
      have : (fun t => (t ^ 2 - 1) * gaussPdf t) = fun t =>
        t ^ 2 * gaussPdf t - (1 : ℝ) * gaussPdf t := funext fun t => by ring
      rw [this]; exact ⟨I1 - I2, hasImpInt_sub hI1 hI2⟩
    rw [gaussExpect1D_const_mul c hsub, gaussExpect1D_sub ⟨I1, hI1⟩ ⟨I2, hI2⟩, gaussExpect1D_sq,
      gaussExpect1D_const]
    ring
  have h2 : (⟨2, by decide⟩ : Fin 5) = Fin.succ (Fin.succ 0) := rfl
  have h3 : (⟨3, by decide⟩ : Fin 5) = Fin.succ (Fin.succ (Fin.succ 0)) := rfl
  have h4 : (⟨4, by decide⟩ : Fin 5) = Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))) := rfl
  fin_cases a
  · dsimp at ha; omega
  · dsimp at ha; omega
  · simp only [gaussExpect, h2, Fin.cons_zero, Fin.cons_one, Fin.cons_succ, gaussExpect1D_const,
      h1d]
  · simp only [gaussExpect, h3, Fin.cons_zero, Fin.cons_one, Fin.cons_succ, gaussExpect1D_const,
      h1d]
  · simp only [gaussExpect, h4, Fin.cons_zero, Fin.cons_one, Fin.cons_succ, gaussExpect1D_const,
      h1d]

/-- Exact diagonalization of `deltaMatrix` for Counterexample A by `QA`. -/
lemma deltaMatrix_GA_diag (M : Mode) {β t : ℝ} (hβ : 0 < β) (ht0 : 0 ≤ t) (ht4 : t < 4) :
    QAᵀ * deltaMatrix M pA cA αA GA β t * QA =
      Matrix.diagonal ![lam0A M β t, lam1A M β t, 0, 0, 0] := by
  have htW : ∀ g, t * fWeight M cA αA GA β 0 g ≤ t / 4 := fun g => by
    have := mul_le_mul_of_nonneg_left (fWeight_GA_le_quarter M hβ g) ht0; linarith
  have hc₀ : t / 4 < 1 := by linarith
  have h1c : 0 < 1 - t / 4 := by linarith
  let ρ : ℝ → ℝ → ℝ := fun x y =>
    let w := modeWeight M (coneSoftmax 2 β x y)
    w / (1 - t * w)
  have hρ_even : ∀ x y, ρ x (-y) = ρ x y := fun x y => by dsimp only [ρ]; rw [coneSoftmax_even]
  have hρ_cont : Continuous (fun p : ℝ × ℝ => ρ p.1 p.2) :=
    (modeWeight_cone2_cont M β).div
      (continuous_const.sub (continuous_const.mul (modeWeight_cone2_cont M β))) fun p =>
      ne_of_gt (by nlinarith [modeWeight_cone2_le_quarter M β p.1 p.2])
  have hρ_bd : ∀ x y, |ρ x y| ≤ (1 - t / 4)⁻¹ := fun x y => by
    have hw0 := modeWeight_cone2_nonneg M β x y
    have hw4 := modeWeight_cone2_le_quarter M β x y
    have hden : 1 - t / 4 ≤ 1 - t * modeWeight M (coneSoftmax 2 β x y) := by nlinarith
    dsimp only [ρ]; rw [abs_of_nonneg (div_nonneg hw0 (by linarith)), ← one_div]
    exact div_le_div₀ zero_le_one (by linarith) h1c hden
  ext a b
  change (QAᵀ * deltaMatrix M (fun _ => 1) cA αA GA β t * QA) a b = _
  rw [deltaMatrix_conj_orth_one M cA αA GA β t (t / 4) QA QA_orth hc₀ htW a b]
  have hw0 : QAᵀ *ᵥ (fun i => psdSqrt GA i (idxMu (0 : Fin 1))) = 0 := by
    ext i; simp [Matrix.mulVec, dotProduct, psdSqrt_GA_muCol]
  have hrew : ∀ u : Fin 5 → ℝ,
      (let fb := fWeight M cA αA GA β 0 (QA *ᵥ u)
       let w := QAᵀ *ᵥ (fun i => psdSqrt GA i (idxMu (0 : Fin 1)))
       (fb / (1 - t * fb)) * (u a * u b - (if a = b then (1 : ℝ) else 0) +
         Real.sqrt β * (u a * w b + w a * u b) + β * w a * w b)) =
      ρ (u 0) (u 1) * (u a * u b - (if a = b then (1 : ℝ) else 0)) := fun u => by
    dsimp only; rw [hw0, fWeight_GA_QA M hβ u]; simp [ρ]
  rw [gaussExpect_congr hrew]
  by_cases hab : a = b
  · subst hab
    simp only [ite_true, Matrix.diagonal_apply_eq]
    fin_cases a <;> dsimp only
    · change (gaussExpect 5 fun u => ρ (u 0) (u 1) * (u 0 * u 0 - 1)) = lam0A M β t
      rw [gaussExpect_congr (fun u =>
        by ring : ∀ u : Fin 5 →
        ℝ, ρ (u 0) (u 1) * (u 0 * u 0 - 1) = ρ (u 0) (u 1) * ((u 0) ^ 2 - 1))]
      exact gaussExpect5_drop_tail (fun x y => ρ x y * (x ^ 2 - 1))
    · change (gaussExpect 5 fun u => ρ (u 0) (u 1) * (u 1 * u 1 - 1)) = lam1A M β t
      rw [gaussExpect_congr (fun u =>
        by ring : ∀ u : Fin 5 →
        ℝ, ρ (u 0) (u 1) * (u 1 * u 1 - 1) = ρ (u 0) (u 1) * ((u 1) ^ 2 - 1))]
      exact gaussExpect5_drop_tail (fun x y => ρ x y * (y ^ 2 - 1))
    · rw [gaussExpect_congr (fun u =>
        by ring : ∀ u : Fin 5 →
        ℝ, ρ (u 0) (u 1) * (u ⟨2, by decide⟩ * u ⟨2, by decide⟩ - 1) =
        ρ (u 0) (u 1) * ((u ⟨2, by decide⟩) ^ 2 - 1))]
      exact gaussExpect5_tail_sq_sub_one ρ ⟨2, by decide⟩ (by decide)
    · rw [gaussExpect_congr (fun u =>
        by ring : ∀ u : Fin 5 →
        ℝ, ρ (u 0) (u 1) * (u ⟨3, by decide⟩ * u ⟨3, by decide⟩ - 1) =
        ρ (u 0) (u 1) * ((u ⟨3, by decide⟩) ^ 2 - 1))]
      exact gaussExpect5_tail_sq_sub_one ρ ⟨3, by decide⟩ (by decide)
    · rw [gaussExpect_congr (fun u =>
        by ring : ∀ u : Fin 5 →
        ℝ, ρ (u 0) (u 1) * (u ⟨4, by decide⟩ * u ⟨4, by decide⟩ - 1) =
        ρ (u 0) (u 1) * ((u ⟨4, by decide⟩) ^ 2 - 1))]
      exact gaussExpect5_tail_sq_sub_one ρ ⟨4, by decide⟩ (by decide)
  · simp only [ite_eq_right hab, sub_zero, Matrix.diagonal_apply_ne _ hab]
    -- Show E[ρ(u 0, u 1) * u a * u b] = 0 by flipping an odd coordinate k ∈ {a, b} with k ≠ 0
    have hρ_c5 : Continuous (fun u : Fin 5 → ℝ => ρ (u 0) (u 1)) :=
      continuous_of_prod_fin (0 : Fin 5) 1 hρ_cont
    have hpg : PolyGrowth 5 (fun u => ρ (u 0) (u 1) * (u a * u b)) :=
      polyGrowth_mul (polyGrowth_of_bounded (M := (1 - t / 4)⁻¹) hρ_c5 (by
        positivity) fun u => hρ_bd (u 0) (u 1))
        (polyGrowth_mul (polyGrowth_coord a) (polyGrowth_coord b))
    have hflip : ∃ k : Fin 5, (k = a ∨ k = b) ∧ k ≠ 0 := by
      by_cases ha0 : a = 0
      · exact ⟨b, Or.inr rfl, fun hb0 => hab (ha0.trans hb0.symm)⟩
      · exact ⟨a, Or.inl rfl, ha0⟩
    obtain ⟨k, hkab, hk0⟩ := hflip
    have hneg := gaussExpect_neg_coord k hpg
    have hodd : ∀ u : Fin 5 → ℝ,
        ρ (Function.update u k (-u k) 0) (Function.update u k (-u k) 1) *
          (Function.update u k (-u k) a * Function.update u k (-u k) b) =
        (-1 : ℝ) * (ρ (u 0) (u 1) * (u a * u b)) := fun u => by
      have h0 : Function.update u k (-u k) 0 = u 0 := Function.update_of_ne hk0.symm _ _
      have hρ_eq : ρ (Function.update u k (-u k) 0) (Function.update u k (-u k) 1) =
        ρ (u 0) (u 1) := by
        rw [h0]
        by_cases hk1 : k = 1
        · subst hk1; simp [hρ_even]
        · rw [Function.update_of_ne (Ne.symm hk1)]
      rw [hρ_eq]
      rcases hkab with rfl | rfl
      · rw [Function.update_self, Function.update_of_ne (Ne.symm hab)]; ring
      · rw [Function.update_self, Function.update_of_ne hab]; ring
    rw [gaussExpect_congr hodd, gaussExpect_const_mul (-1) hpg] at hneg
    linarith

lemma det_counterexampleA (M : Mode) {β t : ℝ} (hβ : 0 < β) (ht0 : 0 ≤ t) (ht4 : t < 4) :
    Matrix.det ((1 : Matrix (Fin 5) (Fin 5) ℝ) - (φA * t) • deltaMatrix M pA cA αA GA β t) =
      (1 - φA * t * lam0A M β t) * (1 - φA * t * lam1A M β t) := by
  rw [← det_conj_orth QA_orth]
  have hconj : QAᵀ * ((1 : Matrix (Fin 5) (Fin 5) ℝ) - (φA * t) • deltaMatrix M pA cA αA GA β t) *
    QA =
      Matrix.diagonal ![1 - φA * t * lam0A M β t, 1 - φA * t * lam1A M β t, 1, 1, 1] := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, QA_orth, Matrix.mul_smul, Matrix.smul_mul,
      deltaMatrix_GA_diag M hβ ht0 ht4]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hconj, Matrix.det_diagonal, Fin.prod_univ_five]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Exact `bFunc` formula in 2D coordinates for Counterexample A. -/
lemma bFunc_GA_eq (M : Mode) {β t : ℝ} (hβ : 0 < β) (ht0 : 0 ≤ t) (ht4 : t < 4) :
    bFunc pA (fWeight M cA αA GA β) φA t =
      φA * gaussExpect 2 (fun u =>
        let w := modeWeight M (coneSoftmax 2 β (u 0) (u 1))
        (t * w / (1 - t * w)) ^ 2) := by
  unfold bFunc mixExpect
  simp only [Fin.sum_univ_one, pA, one_mul]
  congr 1
  have htW : ∀ g, t * fWeight M cA αA GA β 0 g ≤ t / 4 := fun g => by
    have := mul_le_mul_of_nonneg_left (fWeight_GA_le_quarter M hβ g) ht0; linarith
  have hpg := polyGrowth_real_bTerm (continuous_fWeight M cA αA GA β) (fWeight_nonneg M cA αA GA β)
    (fWeight_le_one M cA αA GA β) ht0 (by
      linarith : t / 4 < 1) (fun b g => by fin_cases b; exact htW g) 0
  have hpg_sq :
    PolyGrowth 5 (fun g =>
    (t * fWeight M cA αA GA β 0 g / (1 - t * fWeight M cA αA GA β 0 g)) ^ 2) := by
    have h1 := polyGrowth_mul hpg hpg
    convert h1 using 1; ext g; rw [sq]
  rw [← gaussExpect_orth QA_orth hpg_sq]
  have hrew : ∀ u : Fin 5 → ℝ,
      (t * fWeight M cA αA GA β 0 (QA *ᵥ u) / (1 - t * fWeight M cA αA GA β 0 (QA *ᵥ u))) ^ 2 =
      (t * modeWeight M (coneSoftmax 2 β (u 0) (u 1)) /
        (1 - t * modeWeight M (coneSoftmax 2 β (u 0) (u 1)))) ^ 2 := fun u => by
    rw [fWeight_GA_QA M hβ u]
  rw [gaussExpect_congr hrew]
  exact gaussExpect5_drop_tail (fun x y => (t * modeWeight M (coneSoftmax 2 β x y) /
    (1 - t * modeWeight M (coneSoftmax 2 β x y))) ^ 2)

/-- Small-`β` outlier existence for Counterexample A (both `Mode.H` and `Mode.I`). -/
lemma counterexampleA_small_beta_nonempty (M : Mode) :
    ∃ β₀ > 0, ∀ β : ℝ, (hβ : 0 < β) → β < β₀ →
      (effectiveRightOutliers M pA cA αA φA β GA pA_nonneg pA_sum φA_pos hβ).Nonempty := by
  have hlip_r : ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ 1 / 2 → 0 ≤ s₂ → s₂ ≤ 1 / 2 →
      |modeWeight M s₁ / (1 - modeWeight M s₁) - modeWeight M s₂ / (1 - modeWeight M s₂)| ≤
        4 * |s₁ - s₂| := by
    intro s₁ s₂ h10 h12 h20 h22
    have hw1 := modeWeight_le_quarter M h10 h12
    have hw2 := modeWeight_le_quarter M h20 h22
    have hd1 : 3 / 4 ≤ 1 - modeWeight M s₁ := by linarith
    have hd2 : 3 / 4 ≤ 1 - modeWeight M s₂ := by linarith
    have heq : modeWeight M s₁ / (1 - modeWeight M s₁) - modeWeight M s₂ / (1 - modeWeight M s₂) =
        (modeWeight M s₁ - modeWeight M s₂) / ((1 - modeWeight M s₁) * (1 - modeWeight M s₂)) := by
      rw [div_sub_div _ _ (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]; ring
    rw [heq, abs_div,
      abs_of_pos (mul_pos (show 0 < 1 - modeWeight M s₁ by linarith) (show 0 <
      1 - modeWeight M s₂ by linarith))]
    calc |modeWeight M s₁ - modeWeight M s₂| / ((1 - modeWeight M s₁) * (1 - modeWeight M s₂))
        ≤ (2 * |s₁ - s₂|) / ((3 / 4) * (3 / 4)) :=
          div_le_div₀ (by
            positivity) (modeWeight_lipschitz M h10 (by linarith) h20 (by linarith)) (by norm_num)
            (mul_le_mul hd1 hd2 (by norm_num) (by linarith))
      _ = (32 / 9) * |s₁ - s₂| := by ring
      _ ≤ 4 * |s₁ - s₂| := by linarith [abs_nonneg (s₁ - s₂)]
  have hw_half : modeWeight M (1 / 2) = 1 / 4 := by cases M <;> norm_num [modeWeight]
  have hw_zero : modeWeight M 0 = 0 := by cases M <;> norm_num [modeWeight]
  have hr_bd : ∀ β x y : ℝ,
      0 ≤ modeWeight M (coneSoftmax 2 β x y) / (1 - modeWeight M (coneSoftmax 2 β x y)) ∧
      modeWeight M (coneSoftmax 2 β x y) / (1 - modeWeight M (coneSoftmax 2 β x y)) ≤ 1 / 3 :=
        fun β x y => by
    have hw0 := modeWeight_cone2_nonneg M β x y
    have hw4 := modeWeight_cone2_le_quarter M β x y
    refine ⟨div_nonneg hw0 (by linarith), ?_⟩
    rw [div_le_iff₀ (by linarith)]; linarith
  have hr_cont : ∀ β : ℝ, Continuous (fun p : ℝ × ℝ =>
      modeWeight M (coneSoftmax 2 β p.1 p.2) / (1 - modeWeight M (coneSoftmax 2 β p.1 p.2))) :=
        fun β =>
    (modeWeight_cone2_cont M β).div (continuous_const.sub (modeWeight_cone2_cont M β)) fun p =>
      ne_of_gt (by linarith [modeWeight_cone2_le_quarter M β p.1 p.2])
  -- Limit 1: bFunc(1) → 25/27 < 1
  have hb_lim : Tendsto (fun β => gaussExpect 2 (fun u =>
      (modeWeight M (coneSoftmax 2 β (u 0) (u 1)) /
        (1 - modeWeight M (coneSoftmax 2 β (u 0) (u 1)))) ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 9 : ℝ) / 3)) := by
    refine gaussExpect2D_cone_const_limit
      (h := fun β x y =>
        (modeWeight M (coneSoftmax 2 β x y) / (1 - modeWeight M (coneSoftmax 2 β x y))) ^ 2)
      (M := 1 / 9) (c₀ := 1 / 9) (by norm_num) (fun β _ => (hr_cont β).pow 2)
      (fun β _ x y => by
        obtain ⟨hr0, hr1⟩ := hr_bd β x y
        rw [abs_of_nonneg (sq_nonneg _)]; nlinarith) ?_ ?_
    · intro δ hδ ε hε
      filter_upwards [coneSoftmax_in_cone (m := 2) (by norm_num) δ hδ (ε / 4) (by
        positivity)] with β hβ x y hxy
      have h1 :=
        hlip_r (coneSoftmax 2 β x y) (1 /
        2) (coneSoftmax2_pos β x y).le (coneSoftmax2_le_half β x y) (by norm_num) (by norm_num)
      have h2 := hβ x y hxy
      rw [hw_half] at h1
      set r := modeWeight M (coneSoftmax 2 β x y) / (1 - modeWeight M (coneSoftmax 2 β x y))
      obtain ⟨hr0, hr1⟩ := hr_bd β x y
      have h1' : |r - 1 / 3| ≤ 4 * |coneSoftmax 2 β x y - 2⁻¹| := by
        dsimp only [r]; norm_num at h1 ⊢; exact h1
      have hrew : r ^ 2 - (1 / 9 : ℝ) = (r + 1 / 3) * (r - 1 / 3) := by ring
      rw [hrew, abs_mul, abs_of_nonneg (by linarith)]
      nlinarith [abs_nonneg (r - 1 / 3)]
    · intro δ hδ ε hε
      filter_upwards [coneSoftmax_out_cone (m := 2) (by norm_num) δ hδ (ε / 4) (by
        positivity)] with β hβ x y hxy
      have h1 :=
        hlip_r (coneSoftmax 2 β x y) 0 (coneSoftmax2_pos β x y).le (coneSoftmax2_le_half β x y)
        le_rfl (by norm_num)
      have h2 := hβ x y hxy
      rw [hw_zero, zero_div, sub_zero, sub_zero] at h1
      set r := modeWeight M (coneSoftmax 2 β x y) / (1 - modeWeight M (coneSoftmax 2 β x y))
      obtain ⟨hr0, hr1⟩ := hr_bd β x y
      rw [abs_of_nonneg (sq_nonneg r)]
      rw [abs_of_nonneg hr0] at h1
      nlinarith
  -- Limit 2: lam0A M β 1 → (1/3) * √3 / (2 Z_G²)
  have hlam_lim :
    Tendsto (fun β =>
    lam0A M β 1) (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 3 : ℝ) * Real.sqrt 3 / (2 * gaussZ ^ 2))) := by
    have hlim := gaussExpect2D_cone_limit (h := fun β x y =>
        modeWeight M (coneSoftmax 2 β x y) / (1 - modeWeight M (coneSoftmax 2 β x y)))
      (M := 1 / 3) (c₀ := 1 / 3) (by norm_num)
      (fun β _ => hr_cont β)
      (fun β _ x y => by obtain ⟨hr0, hr1⟩ := hr_bd β x y; rw [abs_of_nonneg hr0]; exact hr1)
      (fun δ hδ ε hε => by
        filter_upwards [coneSoftmax_in_cone (m := 2) (by norm_num) δ hδ (ε / 4) (by
          positivity)] with β hβ x y hxy
        have h1 :=
          hlip_r (coneSoftmax 2 β x y) (1 /
          2) (coneSoftmax2_pos β x y).le (coneSoftmax2_le_half β x y) (by norm_num) (by norm_num)
        rw [hw_half] at h1
        have h2 := hβ x y hxy
        have h1' : |modeWeight M (coneSoftmax 2 β x y) / (1 - modeWeight M (coneSoftmax 2 β x y)) -
          1 / 3| ≤
            4 * |coneSoftmax 2 β x y - 2⁻¹| := by norm_num at h1 ⊢; exact h1
        linarith)
      (fun δ hδ ε hε => by
        filter_upwards [coneSoftmax_out_cone (m := 2) (by norm_num) δ hδ (ε / 4) (by
          positivity)] with β hβ x y hxy
        have h1 :=
          hlip_r (coneSoftmax 2 β x y) 0 (coneSoftmax2_pos β x y).le (coneSoftmax2_le_half β x y)
          le_rfl (by norm_num)
        rw [hw_zero, zero_div, sub_zero, sub_zero] at h1
        linarith [hβ x y hxy])
    refine hlim.congr fun β => by unfold lam0A; exact gaussExpect_congr fun u => by simp
  -- Extract β₀ > 0 where bFunc(1) < 1 and 25 * lam0A M β 1 > 1
  have hb_ev : ∀ᶠ β in 𝓝[>] (0 : ℝ),
      φA * gaussExpect 2 (fun u =>
        (modeWeight M (coneSoftmax 2 β (u 0) (u 1)) /
          (1 - modeWeight M (coneSoftmax 2 β (u 0) (u 1)))) ^ 2) < 1 := by
    have hlim' := hb_lim.const_mul φA
    have hlt : φA * ((1 / 9 : ℝ) / 3) < 1 := by norm_num [φA]
    exact hlim'.eventually (Iio_mem_nhds hlt)
  have hlam_ev : ∀ᶠ β in 𝓝[>] (0 : ℝ), 1 < φA * lam0A M β 1 := by
    have hlim' := hlam_lim.const_mul φA
    have hgt : 1 < φA * ((1 / 3 : ℝ) * Real.sqrt 3 / (2 * gaussZ ^ 2)) := by
      have heq : φA * ((1 / 3 : ℝ) * Real.sqrt 3 / (2 * gaussZ ^ 2)) =
        25 * Real.sqrt 3 / (6 * gaussZ ^ 2) := by
        dsimp only [φA]; ring
      rw [heq]; exact counterexampleA_ratio_gt_one
    exact hlim'.eventually (Ioi_mem_nhds hgt)
  have hboth := hb_ev.and hlam_ev
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hboth
  obtain ⟨β₀, hβ₀, hβ₀_prop⟩ := hboth
  refine ⟨β₀, hβ₀, fun β hβ hβ_lt => ?_⟩
  have hmem : β ∈ Set.Ioi (0 : ℝ) := hβ
  have hdist : dist β 0 < β₀ := by rw [Real.dist_eq, sub_zero, abs_of_pos hβ]; exact hβ_lt
  obtain ⟨hB_lt1, hlam_gt1⟩ := hβ₀_prop hdist hmem
  have hB1 : bFunc pA (fWeight M cA αA GA β) φA 1 < 1 := by
    rw [bFunc_GA_eq M hβ zero_le_one (by norm_num)]
    simpa only [one_mul] using hB_lt1
  -- Continuity of g(t) := 1 - 25 * t * lam0A M β t on [0, 1] via direct Lipschitz bound
  let gFn : ℝ → ℝ := fun t => 1 - φA * t * lam0A M β t
  have hg_cont : ContinuousOn gFn (Set.Icc 0 1) := by
    have hlam_lip : ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
        |lam0A M β t₁ - lam0A M β t₂| ≤ 2 * |t₁ - t₂| := by
      intro t₁ ht₁ t₂ ht₂
      let w : (Fin 2 → ℝ) → ℝ := fun u => modeWeight M (coneSoftmax 2 β (u 0) (u 1))
      have hw_c : Continuous w := continuous_of_prod_fin (0 : Fin 2) 1 (modeWeight_cone2_cont M β)
      have hw0 : ∀ u, 0 ≤ w u := fun u => modeWeight_cone2_nonneg M β (u 0) (u 1)
      have hw4 : ∀ u, w u ≤ 1 / 4 := fun u => modeWeight_cone2_le_quarter M β (u 0) (u 1)
      have hpg_t : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        PolyGrowth 2 (fun u => (w u / (1 - t * w u)) * ((u 0) ^ 2 - 1)) := fun t ht =>
        polyGrowth_mul (polyGrowth_of_bounded (M := 1 / 3)
          (hw_c.div (continuous_const.sub (continuous_const.mul hw_c)) fun u => ne_of_gt (by
            nlinarith [hw0 u, hw4 u, ht.1, ht.2]))
          (by norm_num) fun u => by
            rw [abs_of_nonneg (div_nonneg (hw0 u) (by nlinarith [hw0 u, hw4 u, ht.1, ht.2])),
              div_le_iff₀ (by nlinarith [hw0 u, hw4 u, ht.1, ht.2])]
            nlinarith [hw0 u, hw4 u, ht.1, ht.2])
          (polyGrowth_sub (by
            simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 0) (polyGrowth_coord (q :=
            2) 0)) (polyGrowth_const 1))
      unfold lam0A
      rw [← gaussExpect_sub (hpg_t t₁ ht₁) (hpg_t t₂ ht₂)]
      have hpg_bd : PolyGrowth 2 (fun u : Fin 2 → ℝ => |t₁ - t₂| * ((u 0) ^ 2 + 1)) :=
        polyGrowth_const_mul _ (polyGrowth_add (by
          simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 0) (polyGrowth_coord (q :=
          2) 0)) (polyGrowth_const 1))
      have hpt_bd : ∀ u : Fin 2 →
        ℝ, |(w u / (1 - t₁ * w u)) * ((u 0) ^ 2 - 1) - (w u / (1 - t₂ * w u)) * ((u 0) ^ 2 - 1)| ≤
          |t₁ - t₂| * ((u 0) ^ 2 + 1) := fun u => by
        have hd1 : 3 / 4 ≤ 1 - t₁ * w u := by nlinarith [hw0 u, hw4 u, ht₁.1, ht₁.2]
        have hd2 : 3 / 4 ≤ 1 - t₂ * w u := by nlinarith [hw0 u, hw4 u, ht₂.1, ht₂.2]
        have heq : (w u / (1 - t₁ * w u)) * ((u 0) ^ 2 - 1) -
          (w u / (1 - t₂ * w u)) * ((u 0) ^ 2 - 1) =
            ((t₁ - t₂) * w u ^ 2 / ((1 - t₁ * w u) * (1 - t₂ * w u))) * ((u 0) ^ 2 - 1) := by
          rw [← sub_mul, div_sub_div _ _ (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]; ring
        rw [heq, abs_mul, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (w u)),
          abs_of_pos (mul_pos (show 0 < 1 - t₁ * w u by linarith) (show 0 <
            1 - t₂ * w u by linarith))]
        have hfrac : |t₁ - t₂| * w u ^ 2 / ((1 - t₁ * w u) * (1 - t₂ * w u)) ≤ |t₁ - t₂| := by
          have hw2 : w u ^ 2 ≤ 1 / 16 := by nlinarith [hw0 u, hw4 u]
          calc |t₁ - t₂| * w u ^ 2 / ((1 - t₁ * w u) * (1 - t₂ * w u))
              ≤ (|t₁ - t₂| * (1 / 16)) / ((3 / 4) * (3 / 4)) :=
                div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hw2 (abs_nonneg _)) (by
                  norm_num)
                  (mul_le_mul hd1 hd2 (by norm_num) (by linarith))
            _ = (1 / 9) * |t₁ - t₂| := by ring
            _ ≤ |t₁ - t₂| := by linarith [abs_nonneg (t₁ - t₂)]
        have hx2 : |(u 0) ^ 2 - 1| ≤ (u 0) ^ 2 + 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
        exact mul_le_mul hfrac hx2 (abs_nonneg _) (abs_nonneg _)
      have h1 :=
        gaussExpect_mono (polyGrowth_sub (hpg_t t₁ ht₁) (hpg_t t₂ ht₂)) hpg_bd fun u =>
        (le_abs_self _).trans (hpt_bd u)
      have h2 :=
        gaussExpect_mono (polyGrowth_const_mul (-1) hpg_bd)
        (polyGrowth_sub (hpg_t t₁ ht₁) (hpg_t t₂ ht₂)) fun u => by
        have := (abs_le.mp (hpt_bd u)).1; linarith
      rw [gaussExpect_const_mul (-1) hpg_bd] at h2
      have hval : gaussExpect 2 (fun u : Fin 2 → ℝ => |t₁ - t₂| * ((u 0) ^ 2 + 1)) =
        2 * |t₁ - t₂| := by
        rw [gaussExpect2_eq_iter (fun x _ => |t₁ - t₂| * (x ^ 2 + 1))]
        have h1d : ∀ x : ℝ,
          gaussExpect1D (fun _ => |t₁ - t₂| * (x ^ 2 + 1)) = |t₁ - t₂| * (x ^ 2 + 1) :=
          fun x => gaussExpect1D_const _
        rw [gaussExpect1D_congr h1d]
        have hsq : ImpIntegrable (fun x => x ^ 2 * gaussPdf x) :=
          impIntegrable_poly_gaussPdf (continuous_pow 2) (C := 1) (m := 2) zero_le_one fun x => by
            rw [abs_of_nonneg (sq_nonneg x), ← sq_abs]; linarith
        have hone : ImpIntegrable (fun x => (1 : ℝ) * gaussPdf x) :=
          impIntegrable_poly_gaussPdf continuous_const (C := 1) (m := 0) zero_le_one fun x =>
            by simp
        obtain ⟨I1, hI1⟩ := hsq
        obtain ⟨I2, hI2⟩ := hone
        have hadd : ImpIntegrable (fun x => (x ^ 2 + 1) * gaussPdf x) := by
          have : (fun x => (x ^ 2 + 1) * gaussPdf x) = fun x =>
            x ^ 2 * gaussPdf x + (1 : ℝ) * gaussPdf x := funext fun x => by ring
          rw [this]; exact ⟨I1 + I2, hasImpInt_add hI1 hI2⟩
        rw [gaussExpect1D_const_mul _ hadd, gaussExpect1D_add ⟨I1, hI1⟩ ⟨I2, hI2⟩,
          gaussExpect1D_sq, gaussExpect1D_const]; ring
      rw [hval] at h1 h2
      exact abs_le.mpr ⟨by linarith, h1⟩
    have hlam_cont : ContinuousOn (lam0A M β) (Set.Icc 0 1) := by
      intro t₀ ht₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
      refine ⟨ε / 3, by positivity, fun t ht hdist => ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      linarith [hlam_lip t ht t₀ ht₀]
    exact continuousOn_const.sub ((continuousOn_const.mul continuousOn_id).mul hlam_cont)
  have hg0 : gFn 0 = 1 := by simp [gFn]
  have hg1 : gFn 1 < 0 := by dsimp only [gFn]; linarith
  have hmem0 : (0 : ℝ) ∈ Set.Icc (gFn 1) (gFn 0) := ⟨hg1.le, by linarith [hg0]⟩
  obtain ⟨t_star, ht_mem, ht_eq⟩ := intermediate_value_Icc' zero_le_one hg_cont hmem0
  have ht_pos : 0 < t_star :=
    lt_of_le_of_ne ht_mem.1 fun h0 => by rw [← h0, hg0] at ht_eq; norm_num at ht_eq
  have ht_lt1 : t_star < 1 := lt_of_le_of_ne ht_mem.2 fun h1 => by rw [h1] at ht_eq; linarith
  refine ⟨zZero pA (fWeight M cA αA GA β) φA β t_star, ?_⟩
  rw [zZero_mem_effectiveRightOutliers_iff M pA cA αA φA β t_star 1 (1 /
    4) GA pA_nonneg pA_sum φA_pos hβ
    ht_pos ht_lt1 (by
      norm_num) (fun b g => by fin_cases b; simpa using fWeight_GA_le_quarter M hβ g) hB1]
  rw [det_counterexampleA M hβ ht_pos.le (by linarith)]
  have hfac : 1 - φA * t_star * lam0A M β t_star = 0 := ht_eq
  rw [hfac, zero_mul]

/-- Leaf 1 for large-`β` Counterexample A: `bFunc(3) > 1` for all sufficiently large `β`. -/
lemma counterexampleA_large_beta_bFunc (M : Mode) :
    ∃ β_b > 0, ∀ β : ℝ, 0 < β → β_b ≤ β → 1 < bFunc pA (fWeight M cA αA GA β) φA 3 := by
  let c_inf : ℝ := modeWeight M (1 / 4)
  have hc_inf_0 : 0 ≤ c_inf := modeWeight_nonneg M (by norm_num) (by norm_num)
  have hc_inf_4 : c_inf ≤ 1 / 4 := modeWeight_le_quarter M (by norm_num) (by norm_num)
  have hlim_gt1 : 1 < φA * (3 * c_inf / (1 - 3 * c_inf)) ^ 2 := by
    cases M <;> dsimp only [c_inf, modeWeight, φA] <;> norm_num
  set gap : ℝ := φA * (3 * c_inf / (1 - 3 * c_inf)) ^ 2 - 1
  have hgap : 0 < gap := sub_pos.mpr hlim_gt1
  let B_b : ℝ := 18
  set R_b : ℝ := Real.sqrt (4 * φA * B_b / gap) + 1
  have hRb : 0 < R_b := by positivity
  have htail_b : φA * (2 * B_b / R_b ^ 2) < gap / 2 := by
    have hR2 : 4 * φA * B_b / gap < R_b ^ 2 := by
      have h1 : Real.sqrt (4 * φA * B_b / gap) < R_b := by dsimp only [R_b]; linarith
      have h2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (by positivity [φA_pos])] at h2
    rw [div_lt_iff₀ hgap] at hR2
    rw [mul_div_assoc', div_lt_iff₀ (sq_pos_of_pos hRb)]
    nlinarith [φA_pos]
  set ε_b : ℝ := gap / (4 * φA)
  have hεb : 0 < ε_b := by positivity [φA_pos]
  have hβ_b_ev : ∀ᶠ β in atTop, ∀ x y : ℝ, |x| ≤ R_b → |y| ≤ R_b →
      |coneSoftmax 2 β x y - (2 + 2 : ℝ)⁻¹| ≤ ε_b / 1000 :=
    coneSoftmax_large_beta (m := 2) (by norm_num) R_b hRb (ε_b / 1000) (by positivity)
  rw [Filter.eventually_atTop] at hβ_b_ev
  obtain ⟨β_b, hβ_b⟩ := hβ_b_ev
  refine ⟨max β_b 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun β hβ hβ_ge => ?_⟩
  have hcs_b := hβ_b β ((le_max_left _ _).trans hβ_ge)
  rw [bFunc_GA_eq M hβ (by norm_num) (by norm_num)]
  let F : ℝ → ℝ → ℝ := fun x y =>
    (3 * modeWeight M (coneSoftmax 2 β x y) / (1 - 3 * modeWeight M (coneSoftmax 2 β x y))) ^ 2 -
    (3 * c_inf / (1 - 3 * c_inf)) ^ 2
  have hq3_cont : Continuous (fun p : ℝ × ℝ =>
      3 * modeWeight M (coneSoftmax 2 β p.1 p.2) /
        (1 - 3 * modeWeight M (coneSoftmax 2 β p.1 p.2))) :=
    (continuous_const.mul (modeWeight_cone2_cont M β)).div
      (continuous_const.sub (continuous_const.mul (modeWeight_cone2_cont M β))) fun p =>
        ne_of_gt (by linarith [modeWeight_cone2_le_quarter M β p.1 p.2])
  have hq3_sq_cont : Continuous (fun p : ℝ × ℝ =>
      (3 * modeWeight M (coneSoftmax 2 β p.1 p.2) /
        (1 - 3 * modeWeight M (coneSoftmax 2 β p.1 p.2))) ^ 2) :=
    hq3_cont.pow 2
  have hFc : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := hq3_sq_cont.sub continuous_const
  have hglob : ∀ x y, |F x y| ≤ B_b := fun x y => by
    have hw0 := modeWeight_cone2_nonneg M β x y
    have hw4 := modeWeight_cone2_le_quarter M β x y
    have h1 : 0 ≤
      3 * modeWeight M (coneSoftmax 2 β x y) / (1 - 3 * modeWeight M (coneSoftmax 2 β x y)) :=
      div_nonneg (by linarith) (by linarith)
    have h2 : 3 *
      modeWeight M (coneSoftmax 2 β x y) / (1 - 3 * modeWeight M (coneSoftmax 2 β x y)) ≤ 3 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have h3 : 0 ≤ 3 * c_inf / (1 - 3 * c_inf) := div_nonneg (by linarith) (by linarith)
    have h4 : 3 * c_inf / (1 - 3 * c_inf) ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
    dsimp only [F, B_b]; rw [abs_le]; constructor <;> nlinarith
  have hcomp : ∀ x y, |x| ≤ R_b → |y| ≤ R_b → |F x y| ≤ ε_b := fun x y hx hy => by
    have hcs := hcs_b x y hx hy
    have h22 : (2 + 2 : ℝ)⁻¹ = 1 / 4 := by norm_num
    rw [h22] at hcs
    have hw_diff := modeWeight_lipschitz M (s₂ := 1 / 4) (coneSoftmax2_pos β x y).le
      ((coneSoftmax2_le_half β x y).trans (by norm_num)) (by norm_num) (by norm_num)
    have hw0 := modeWeight_cone2_nonneg M β x y
    have hw4 := modeWeight_cone2_le_quarter M β x y
    set a1 := 3 * modeWeight M (coneSoftmax 2 β x y) / (1 - 3 * modeWeight M (coneSoftmax 2 β x y))
    set a2 := 3 * c_inf / (1 - 3 * c_inf)
    have ha1_bd : 0 ≤ a1 ∧ a1 ≤ 3 :=
      ⟨div_nonneg (by linarith) (by
      linarith), by dsimp only [a1]; rw [div_le_iff₀ (by linarith)]; linarith⟩
    have ha2_bd : 0 ≤ a2 ∧ a2 ≤ 3 :=
      ⟨div_nonneg (by linarith) (by
      linarith), by dsimp only [a2]; rw [div_le_iff₀ (by linarith)]; linarith⟩
    have hdiff_a : |a1 - a2| ≤ 48 * |modeWeight M (coneSoftmax 2 β x y) - c_inf| := by
      have heq : a1 - a2 = 3 * (modeWeight M (coneSoftmax 2 β x y) - c_inf) /
          ((1 - 3 * modeWeight M (coneSoftmax 2 β x y)) * (1 - 3 * c_inf)) := by
        dsimp only [a1, a2];
          rw [div_sub_div _ _ (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]; ring
      rw [heq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_of_pos (mul_pos (show 0 <
          1 - 3 * modeWeight M (coneSoftmax 2 β x y) by linarith) (show 0 <
          1 - 3 * c_inf by linarith))]
      calc 3 * |modeWeight M (coneSoftmax 2 β x y) - c_inf| /
              ((1 - 3 * modeWeight M (coneSoftmax 2 β x y)) * (1 - 3 * c_inf))
          ≤ 3 * |modeWeight M (coneSoftmax 2 β x y) - c_inf| / ((1 / 4) * (1 / 4)) :=
            div_le_div_of_nonneg_left (by positivity) (by
              norm_num) (mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith))
        _ = 48 * |modeWeight M (coneSoftmax 2 β x y) - c_inf| := by ring
    dsimp only [F]; change |a1 ^ 2 - a2 ^ 2| ≤ ε_b
    rw [show a1 ^ 2 - a2 ^ 2 = (a1 + a2) * (a1 - a2) by ring, abs_mul, abs_of_nonneg (by linarith)]
    have h1 : |a1 - a2| ≤ 96 * (ε_b / 1000) := by linarith
    have h2 : (a1 + a2) * |a1 - a2| ≤ 6 * (96 * (ε_b / 1000)) :=
      mul_le_mul (by linarith) h1 (abs_nonneg _) (by norm_num)
    linarith
  have hbd :=
    (gaussExpect2_bounds_of_compact hFc (by norm_num : (0 : ℝ) ≤ B_b) hεb.le hRb hglob hcomp).1
  have hpg_sq : PolyGrowth 2 (fun u => (3 * modeWeight M (coneSoftmax 2 β (u 0) (u 1)) /
      (1 - 3 * modeWeight M (coneSoftmax 2 β (u 0) (u 1)))) ^ 2) :=
    polyGrowth_of_bounded (M := 9)
      (continuous_of_prod_fin (0 : Fin 2) 1 hq3_sq_cont)
      (by norm_num) fun u => by
        have hw0 := modeWeight_cone2_nonneg M β (u 0) (u 1)
        have hw4 := modeWeight_cone2_le_quarter M β (u 0) (u 1)
        rw [abs_of_nonneg (sq_nonneg _)]
        have h1 : 0 ≤
          3 * modeWeight M (coneSoftmax 2 β (u 0) (u 1)) /
          (1 - 3 * modeWeight M (coneSoftmax 2 β (u 0) (u 1))) :=
          div_nonneg (by linarith) (by linarith)
        have h2 : 3 *
          modeWeight M (coneSoftmax 2 β (u 0) (u 1)) /
          (1 - 3 * modeWeight M (coneSoftmax 2 β (u 0) (u 1))) ≤ 3 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        nlinarith
  have hsub_eq : gaussExpect 2 (fun u => F (u 0) (u 1)) =
      gaussExpect 2 (fun u => (3 * modeWeight M (coneSoftmax 2 β (u 0) (u 1)) /
        (1 - 3 * modeWeight M (coneSoftmax 2 β (u 0) (u 1)))) ^ 2) -
          (3 * c_inf / (1 - 3 * c_inf)) ^ 2 := by
    dsimp only [F]; rw [gaussExpect_sub hpg_sq (polyGrowth_const _), gaussExpect_const]
  rw [hsub_eq] at hbd
  have hlow := (abs_le.mp hbd).1
  have hmul := mul_le_mul_of_nonneg_left hlow φA_pos.le
  have hφ_ε : φA * ε_b = gap / 4 := by dsimp only [ε_b]; field_simp [φA_pos.ne']
  linarith [hgap]


end CounterexampleA
end SolveAll.SmallSNRMonotonicity

end

end Papers.small_snr_monotonicity
