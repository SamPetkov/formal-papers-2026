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

public import Papers.small_snr_monotonicity.Part04

/-!
# Noise-Induced Spectral Outliers and Non-Monotonicity in SNR for High-Dimensional Mixture Models
(Part 5)

Part 5 of 17 of the Lean 4 formalization of Hexagon `2612.01055v1`.
-/

namespace Papers.small_snr_monotonicity

@[expose] public section

open Filter Topology
open scoped BigOperators Matrix
namespace SolveAll.SmallSNRMonotonicity
section GaussianExpectation

/-- 2D Givens rotation invariance of standard 2D Gaussian expectation via LDU shear factorization.
-/
theorem gaussExpect2D_givens {H : ℝ × ℝ → ℝ} (hH : Continuous H) {C : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (hbd : ∀ x y : ℝ, |H (x, y)| ≤ C * (1 + |x| ^ m) * (1 + |y| ^ m))
    {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    gaussExpect1D (fun x => gaussExpect1D (fun y => H (c * x - s * y, s * x + c * y))) =
      gaussExpect1D (fun x => gaussExpect1D (fun y => H (x, y))) := by
  by_cases hc0 : c = 0
  · subst hc0; exact gaussExpect2D_givens_zero hH hC hbd (by linarith)
  obtain ⟨K1, hK1, hlin1⟩ := poly_abs_linear_bound c (-s) m
  obtain ⟨K2, hK2, hlin2⟩ := poly_abs_linear_bound s c m
  have hrot_bd : ∀ x y : ℝ, |H (c * x - s * y, s * x + c * y)| ≤
      (C * K1 * K2 * 4) * (1 + |x| ^ (2 * m)) * (1 + |y| ^ (2 * m)) := by
    intro x y
    have h0 := hbd (c * x - s * y) (s * x + c * y)
    have h1 : 1 + |c * x - s * y| ^ m ≤ K1 * (1 + |x| ^ m) * (1 + |y| ^ m) := by
      have := hlin1 x y; convert this using 3; ring
    have h2 := hlin2 x y
    have hsq : ∀ t : ℝ, (1 + |t| ^ m) ^ 2 ≤ 2 * (1 + |t| ^ (2 * m)) := fun t => by
      have hpow : (|t| ^ m) ^ 2 = |t| ^ (2 * m) := by rw [← pow_mul, mul_comm]
      nlinarith [sq_nonneg (|t| ^ m - 1)]
    have hmul1 : (1 + |c * x - s * y| ^ m) * (1 + |s * x + c * y| ^ m) ≤
        K1 * K2 * (1 + |x| ^ m) ^ 2 * (1 + |y| ^ m) ^ 2 := by
      calc (1 + |c * x - s * y| ^ m) * (1 + |s * x + c * y| ^ m)
          ≤ (K1 * (1 + |x| ^ m) * (1 + |y| ^ m)) * (K2 * (1 + |x| ^ m) * (1 + |y| ^ m)) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = K1 * K2 * (1 + |x| ^ m) ^ 2 * (1 + |y| ^ m) ^ 2 := by ring
    have hmul2 : (1 + |x| ^ m) ^ 2 * (1 + |y| ^ m) ^ 2 ≤
        4 * (1 + |x| ^ (2 * m)) * (1 + |y| ^ (2 * m)) := by
      have hprod := mul_le_mul (hsq x) (hsq y) (by positivity) (by positivity)
      linarith
    have hmul3 : C * ((1 + |c * x - s * y| ^ m) * (1 + |s * x + c * y| ^ m)) ≤
        C * (K1 * K2 * (4 * (1 + |x| ^ (2 * m)) * (1 + |y| ^ (2 * m)))) :=
      mul_le_mul_of_nonneg_left (hmul1.trans (by
        have := mul_le_mul_of_nonneg_left hmul2 (show 0 ≤ K1 * K2 by positivity)
        linarith)) hC
    linarith
  have hrot_cont : Continuous (fun p : ℝ × ℝ => H (c * p.1 - s * p.2, s * p.1 + c * p.2)) :=
    hH.comp
      (((continuous_const.mul continuous_fst).sub (continuous_const.mul continuous_snd)).prodMk
      ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)))
  have hc_abs_pos : 0 < |c| := abs_pos.mpr hc0
  have hc_sq_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc0
  have hs_lt_one : |s| < 1 := by
    have h2 : s ^ 2 < 1 ^ 2 := by linarith
    exact (sq_lt_sq.mp h2).trans_eq (abs_of_pos zero_lt_one)
  rw [gaussExpect1D_swap_of_poly (H := fun p => H (c * p.1 - s * p.2, s * p.1 + c * p.2))
    hrot_cont (by positivity) hrot_bd]
  let G : ℝ × ℝ → ℝ := fun p =>
    |c|⁻¹ * H (p.1, (s * p.1 + p.2) / c) * gaussPdf p.1 * gaussPdf ((s * p.1 + p.2) / c)
  have hGc : Continuous G := by
    have hlin : Continuous (fun p : ℝ × ℝ => (s * p.1 + p.2) / c) :=
      ((continuous_const.mul continuous_fst).add continuous_snd).div_const c
    exact ((continuous_const.mul (hH.comp (continuous_fst.prodMk hlin))).mul
      (continuous_gaussPdf.comp continuous_fst)).mul (continuous_gaussPdf.comp hlin)
  set α : ℝ := (1 - |s|) / (2 * c ^ 2)
  have hα_pos : 0 < α := div_pos (by linarith) (by positivity)
  have hquad : ∀ u y : ℝ,
      gaussPdf u * gaussPdf ((s * u + y) / c) ≤ rexp (-(α * u ^ 2)) * rexp (-(α * y ^ 2)) := by
    intro u y
    unfold gaussPdf
    rw [← rexp_add, ← rexp_add]
    apply rexp_mono
    have hcross : 2 * s * u * y ≥ -|s| * (u ^ 2 + y ^ 2) := by
      have h1 : -|s * (2 * u * y)| ≤ s * (2 * u * y) := neg_abs_le _
      have h2 : |s * (2 * u * y)| = |s| * (2 * |u| * |y|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_two]
      have h3 : 2 * |u| * |y| ≤ u ^ 2 + y ^ 2 := by
        nlinarith [sq_nonneg (|u| - |y|), sq_abs u, sq_abs y]
      have h4 : |s| * (2 * |u| * |y|) ≤ |s| * (u ^ 2 + y ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (abs_nonneg s)
      linarith
    have hid : -(u ^ 2) / 2 + -(((s * u + y) / c) ^ 2) / 2 =
        -(u ^ 2 + 2 * s * u * y + y ^ 2) / (2 * c ^ 2) := by
      have hnum : c ^ 2 * u ^ 2 + (s * u + y) ^ 2 =
        (c ^ 2 + s ^ 2) * u ^ 2 + 2 * s * u * y + y ^ 2 := by ring
      rw [hcs, one_mul] at hnum
      field_simp [hc0]; linarith
    rw [hid]
    have hrhs : -(α * u ^ 2) + -(α * y ^ 2) = -((1 - |s|) * (u ^ 2 + y ^ 2)) / (2 * c ^ 2) := by
      dsimp only [α]; field_simp [hc0]; ring
    rw [hrhs, div_le_div_iff_of_pos_right (by positivity)]
    linarith
  obtain ⟨Ks, hKs, hlin_s⟩ := poly_abs_linear_bound (s / c) (1 / c) m
  obtain ⟨Ka, hKa, hKa_bd⟩ := exp_neg_alpha_sq_poly_bound hα_pos (2 * m)
  have hGbd : ∀ u y : ℝ,
    |G (u, y)| ≤ (|c|⁻¹ * C * Ks * 4 * Ka ^ 2) / ((1 + u ^ 2) * (1 + y ^ 2)) := by
    intro u y
    dsimp only [G]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hc_abs_pos),
      abs_of_pos (gaussPdf_pos u), abs_of_pos (gaussPdf_pos _)]
    have hH0 := hbd u ((s * u + y) / c)
    have hlin' : 1 + |(s * u + y) / c| ^ m ≤ Ks * (1 + |u| ^ m) * (1 + |y| ^ m) := by
      have := hlin_s u y; convert this using 3; ring
    have hsq_u : (1 + |u| ^ m) ^ 2 ≤ 2 * (1 + |u| ^ (2 * m)) := by
      have : (|u| ^ m) ^ 2 = |u| ^ (2 * m) := by rw [← pow_mul, mul_comm]
      nlinarith [sq_nonneg (|u| ^ m - 1)]
    have hy_le2 : 1 + |y| ^ m ≤ 2 * (1 + |y| ^ (2 * m)) := by
      by_cases hy1 : |y| ≤ 1
      · linarith [pow_le_one₀ (abs_nonneg y) hy1 (n := m), pow_nonneg (abs_nonneg y) (2 * m)]
      · push Not at hy1
        have hpow := pow_le_pow_right₀ hy1.le (show m ≤ 2 * m by omega)
        linarith [pow_nonneg (abs_nonneg y) (2 * m)]
    have hH1 : |H (u, (s * u + y) / c)| ≤ C * Ks * 4 * (1 + |u| ^ (2 * m)) * (1 + |y| ^ (2 * m)) :=
      by
      have ha : (1 + |u| ^ m) * (1 + |(s * u + y) / c| ^ m) ≤
          Ks * ((1 + |u| ^ m) ^ 2 * (1 + |y| ^ m)) :=
        (mul_le_mul_of_nonneg_left hlin' (show 0 ≤ 1 + |u| ^ m by positivity)).trans_eq (by ring)
      have hb : (1 + |u| ^ m) ^ 2 * (1 + |y| ^ m) ≤ 4 * (1 + |u| ^ (2 * m)) * (1 + |y| ^ (2 * m)) :=
        (mul_le_mul hsq_u hy_le2 (by positivity) (by positivity)).trans_eq (by ring)
      have h1 : Ks * ((1 + |u| ^ m) ^ 2 * (1 + |y| ^ m)) ≤
          Ks * (4 * (1 + |u| ^ (2 * m)) * (1 + |y| ^ (2 * m))) :=
        mul_le_mul_of_nonneg_left hb hKs.le
      have h2 := mul_le_mul_of_nonneg_left (ha.trans h1) hC
      calc |H (u, (s * u + y) / c)| ≤ C * ((1 + |u| ^ m) * (1 + |(s * u + y) / c| ^ m)) :=
            hH0.trans_eq (by ring)
        _ ≤ C * (Ks * (4 * (1 + |u| ^ (2 * m)) * (1 + |y| ^ (2 * m)))) := h2
        _ = C * Ks * 4 * (1 + |u| ^ (2 * m)) * (1 + |y| ^ (2 * m)) := by ring
    have hKa_u : (1 + |u| ^ (2 * m)) * rexp (-(α * u ^ 2)) ≤ Ka / (1 + u ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; linarith [hKa_bd u]
    have hKa_y : (1 + |y| ^ (2 * m)) * rexp (-(α * y ^ 2)) ≤ Ka / (1 + y ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; linarith [hKa_bd y]
    have hq := hquad u y
    calc |c|⁻¹ * |H (u, (s * u + y) / c)| * gaussPdf u * gaussPdf ((s * u + y) / c)
        = |c|⁻¹ * |H (u, (s * u + y) / c)| * (gaussPdf u * gaussPdf ((s * u + y) / c)) := by ring
      _ ≤ |c|⁻¹ * (C * Ks * 4 * (1 + |u| ^ (2 * m)) * (1 + |y| ^ (2 * m))) *
            (rexp (-(α * u ^ 2)) * rexp (-(α * y ^ 2))) := by
          have h1 := mul_le_mul_of_nonneg_left hH1 (inv_nonneg.mpr hc_abs_pos.le)
          exact mul_le_mul h1 hq (mul_nonneg (gaussPdf_nonneg _) (gaussPdf_nonneg _)) (by
            positivity)
      _ = (|c|⁻¹ * C * Ks * 4) * ((1 + |u| ^ (2 * m)) * rexp (-(α * u ^ 2))) *
            ((1 + |y| ^ (2 * m)) * rexp (-(α * y ^ 2))) := by ring
      _ ≤ (|c|⁻¹ * C * Ks * 4) * (Ka / (1 + u ^ 2)) * (Ka / (1 + y ^ 2)) := by
          have h1 := mul_le_mul_of_nonneg_left hKa_u (by positivity : 0 ≤ |c|⁻¹ * C * Ks * 4)
          exact mul_le_mul h1 hKa_y (by positivity [rexp_pos (-(α * y ^ 2))]) (by positivity)
      _ = (|c|⁻¹ * C * Ks * 4 * Ka ^ 2) / ((1 + u ^ 2) * (1 + y ^ 2)) := by
          field_simp [show (1 + u ^ 2 : ℝ) ≠ 0 by positivity,
            show (1 + y ^ 2 : ℝ) ≠ 0 by positivity]
  set MG : ℝ := |c|⁻¹ * C * Ks * 4 * Ka ^ 2
  have hMG_nn : 0 ≤ MG := by positivity
  have hstep2 : ∀ y : ℝ,
      gaussExpect1D (fun x => H (c * x - s * y, s * x + c * y)) * gaussPdf y =
        gaussZ⁻¹ * impInt (fun u => G (u, y)) := by
    intro y
    unfold gaussExpect1D
    have hx_int : ImpIntegrable (fun x => H (c * x - s * y, s * x + c * y) * gaussPdf x) :=
      impIntegrable_poly_gaussPdf (hrot_cont.comp (continuous_id.prodMk continuous_const))
        (C := C * K1 * K2 * 4 * (1 + |y| ^ (2 * m))) (m := 2 * m) (by positivity)
        (fun x => (hrot_bd x y).trans_eq (by ring))
    let fy : ℝ → ℝ := fun u => H (u, (s * u + y) / c) * gaussPdf u * gaussPdf ((s * u + y) / c)
    have hfy_c : Continuous fy := by
      have hlin : Continuous (fun u : ℝ => (s * u + y) / c) :=
        ((continuous_const.mul continuous_id).add continuous_const).div_const c
      exact ((hH.comp (continuous_id.prodMk hlin)).mul continuous_gaussPdf).mul
        (continuous_gaussPdf.comp hlin)
    have hfy_tail : ∀ u : ℝ, 1 ≤ |u| → |fy u| ≤ (|c| * MG) / u ^ 2 := fun u hu => by
      have hG := hGbd u y
      have hGu : |G (u, y)| = |c|⁻¹ * |fy u| := by
        dsimp only [G, fy]
        rw [show |c|⁻¹ * H (u, (s * u + y) / c) * gaussPdf u * gaussPdf ((s * u + y) / c) =
          |c|⁻¹ * (H (u, (s * u + y) / c) * gaussPdf u * gaussPdf ((s * u + y) / c)) by ring,
          abs_mul, abs_of_pos (inv_pos.mpr hc_abs_pos)]
      rw [hGu] at hG
      have h1 : |fy u| ≤ |c| * (MG / ((1 + u ^ 2) * (1 + y ^ 2))) := by
        have := mul_le_mul_of_nonneg_left hG hc_abs_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hc_abs_pos.ne', one_mul] at this
      have hu2 : 0 < u ^ 2 := by rw [← sq_abs]; positivity
      calc |fy u| ≤ (|c| * MG) / ((1 + u ^ 2) * (1 + y ^ 2)) := h1.trans_eq (by ring)
        _ ≤ (|c| * MG) / u ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) hu2 (by nlinarith [sq_nonneg y])
    have hfy_imp : ImpIntegrable fy :=
      (impIntegrable_of_continuous_tail (by positivity) hfy_c hfy_tail).1
    have hshift : HasImpInt (fun t => fy (t + (-s * y))) (impInt fy) :=
      impInt_add_const_of_continuous_tail (-s * y) (by positivity) hfy_c hfy_tail
    have hscale : HasImpInt (fun x => fy (c * x + (-s * y))) (|c|⁻¹ * impInt fy) :=
      hasImpInt_const_mul_arg (f := fun t => fy (t + (-s * y))) hc0 hshift
    have hmatch : ∀ x : ℝ, fy (c * x + (-s * y)) =
        gaussPdf y * (H (c * x - s * y, s * x + c * y) * gaussPdf x) := fun x => by
      dsimp only [fy]
      have harg1 : c * x + (-s * y) = c * x - s * y := by ring
      have harg2 : (s * (c * x - s * y) + y) / c = s * x + c * y := by
        have h1 : s * (c * x - s * y) + y = c * (s * x + c * y) := by
          have : 1 - s ^ 2 = c ^ 2 := by linarith
          calc s * (c * x - s * y) + y = c * s * x + (1 - s ^ 2) * y := by ring
            _ = c * s * x + c ^ 2 * y := by rw [this]
            _ = c * (s * x + c * y) := by ring
        rw [h1, mul_div_cancel_left₀ _ hc0]
      have hpdf : gaussPdf (c * x - s * y) * gaussPdf (s * x + c * y) = gaussPdf x * gaussPdf y :=
        by
        unfold gaussPdf
        rw [← rexp_add, ← rexp_add]
        congr 1
        have hsq : (c * x - s * y) ^ 2 + (s * x + c * y) ^ 2 = x ^ 2 + y ^ 2 := by
          calc (c * x - s * y) ^ 2 + (s * x + c * y) ^ 2
              = (c ^ 2 + s ^ 2) * (x ^ 2 + y ^ 2) := by ring
            _ = 1 * (x ^ 2 + y ^ 2) := by rw [hcs]
            _ = x ^ 2 + y ^ 2 := one_mul _
        linarith
      rw [harg1, harg2]
      calc H (c * x - s * y, s * x + c * y) * gaussPdf (c * x - s * y) * gaussPdf (s * x + c * y)
          = H (c * x - s * y, s * x + c * y) *
            (gaussPdf (c * x - s * y) * gaussPdf (s * x + c * y)) := by ring
        _ = H (c * x - s * y, s * x + c * y) * (gaussPdf x * gaussPdf y) := by rw [hpdf]
        _ = gaussPdf y * (H (c * x - s * y, s * x + c * y) * gaussPdf x) := by ring
    have hscale' : HasImpInt (fun x => gaussPdf y * (H (c * x - s * y, s * x + c * y) * gaussPdf x))
        (|c|⁻¹ * impInt fy) := hasImpInt_congr hmatch hscale
    have hlhs_eq : impInt (fun x => gaussPdf y * (H (c * x - s * y, s * x + c * y) * gaussPdf x)) =
        gaussPdf y * impInt (fun x => H (c * x - s * y, s * x + c * y) * gaussPdf x) :=
      impInt_const_mul (gaussPdf y) hx_int
    have hG_eq : impInt (fun u => G (u, y)) = |c|⁻¹ * impInt fy := by
      have heq : (fun u => G (u, y)) = fun u => |c|⁻¹ * fy u := by
        ext u; dsimp only [G, fy]; ring
      rw [heq, impInt_const_mul |c|⁻¹ hfy_imp]
    have hval := impInt_eq_of_hasImpInt hscale'
    rw [hlhs_eq] at hval
    rw [hG_eq, ← hval]; ring
  have hG_swap := impInt_swap_of_sep_tail hGc hMG_nn hGbd
  have hG_imp_u : ImpIntegrable (fun u => impInt (fun y => G (u, y))) :=
    (impIntegrable_slice_of_sep_tail hGc hMG_nn hGbd).2.1
  have hG_imp_y : ImpIntegrable (fun y => impInt (fun u => G (u, y))) := by
    have hsw := (impIntegrable_slice_of_sep_tail (G := fun p => G (p.2, p.1))
      (hGc.comp continuous_swap) (M := MG) hMG_nn
      (fun y u => by rw [mul_comm (1 + y ^ 2)]; exact hGbd u y)).2.1
    simpa using hsw
  calc gaussExpect1D (fun y => gaussExpect1D (fun x => H (c * x - s * y, s * x + c * y)))
      = gaussZ⁻¹ * impInt (fun y => gaussZ⁻¹ * impInt (fun u => G (u, y))) := by
        unfold gaussExpect1D; congr 1; congr 1; ext y; exact hstep2 y
    _ = gaussZ⁻¹ * (gaussZ⁻¹ * impInt (fun y => impInt (fun u => G (u, y)))) := by
        rw [impInt_const_mul gaussZ⁻¹ hG_imp_y]
    _ = gaussZ⁻¹ * (gaussZ⁻¹ * impInt (fun u => impInt (fun y => G (u, y)))) := by
        rw [← hG_swap]
    _ = gaussZ⁻¹ * impInt (fun u => gaussZ⁻¹ * impInt (fun y => G (u, y))) := by
        rw [impInt_const_mul gaussZ⁻¹ hG_imp_u]
    _ = gaussExpect1D (fun u => gaussExpect1D (fun v => H (u, v))) := by
        unfold gaussExpect1D; congr 1; congr 1; ext u
        rw [gaussExpect2D_givens_step3 hH hC hbd hc0 u]; ring

/-! ### 5.4 Multivariate Gaussian Expectation `gaussExpect` and Full `O(q)` Invariance -/

/-- Recursive standard multivariate Gaussian expectation `E_{g ~ N(0, I_q)}[h(g)]`. -/
noncomputable def gaussExpect : (q : ℕ) → ((Fin q → ℝ) → ℝ) → ℝ
  | 0, h => h Fin.elim0
  | q + 1, h => gaussExpect1D (fun x => gaussExpect q (fun v => h (Fin.cons x v)))

/-- Continuous functions on `ℝ^q` with polynomial growth. -/
def PolyGrowth (q : ℕ) (h : (Fin q → ℝ) → ℝ) : Prop :=
  Continuous h ∧ ∃ C ≥ 0, ∃ m : ℕ, ∀ g : Fin q → ℝ, |h g| ≤ C * (1 + ∑ i : Fin q, |g i| ^ m)

/-- Absolute `m`-th moment `E[|Z|^m]` of a standard normal variable. -/
noncomputable def gaussAbsMoment (m : ℕ) : ℝ := gaussExpect1D (fun t => |t| ^ m)

lemma impIntegrable_abs_pow_gaussPdf (m : ℕ) :
    ImpIntegrable (fun t : ℝ => |t| ^ m * gaussPdf t) :=
  impIntegrable_poly_gaussPdf (continuous_abs.pow m) (C := 1) (m := m) zero_le_one
    (fun t => by rw [abs_of_nonneg (pow_nonneg (abs_nonneg t) m)]; linarith)

lemma gaussAbsMoment_nonneg (m : ℕ) : 0 ≤ gaussAbsMoment m := by
  unfold gaussAbsMoment
  have h0 := gaussExpect1D_mono
    (impIntegrable_poly_gaussPdf (f := fun _ => 0) continuous_const (C := 1) (m := 0) zero_le_one
      (fun _ => by norm_num))
    (impIntegrable_abs_pow_gaussPdf m) (fun t => pow_nonneg (abs_nonneg t) m)
  rwa [gaussExpect1D_const 0] at h0

/-- Parametric continuity of compact 1D Riemann integrals over any topological parameter space. -/
lemma continuous_rInt_param_top {α : Type*} [TopologicalSpace α] {H : α × ℝ → ℝ} {c d : ℝ}
    (hcd : c ≤ d) (hH : Continuous H) :
    Continuous (fun a => rInt c d (fun y => H (a, y))) := by
  rw [continuous_iff_continuousAt]
  intro a₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hdc1 : 0 < d - c + 1 := by linarith
  set η : ℝ := ε / (2 * (d - c + 1))
  have hη : 0 < η := div_pos hε (by positivity)
  have hcover : ∀ y ∈ Set.Icc c d, ∃ U ∈ 𝓝 a₀, ∃ V ∈ 𝓝 y, IsOpen V ∧
      ∀ a ∈ U, ∀ y' ∈ V, |H (a, y') - H (a₀, y)| < η / 2 := by
    intro y _
    have hca : ContinuousAt H (a₀, y) := hH.continuousAt
    have hpre : H ⁻¹' Metric.ball (H (a₀, y)) (η / 2) ∈ 𝓝 (a₀, y) :=
      hca (Metric.ball_mem_nhds _ (by positivity))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
    obtain ⟨U, hU, V₀, hV₀, hsub⟩ := hpre
    obtain ⟨V, hV_sub, hV_open, hyV⟩ := mem_nhds_iff.mp hV₀
    refine ⟨U, hU, V, hV_open.mem_nhds hyV, hV_open, fun a ha y' hy' => ?_⟩
    have hmem : H (a, y') ∈ Metric.ball (H (a₀, y)) (η / 2) := hsub ⟨ha, hV_sub hy'⟩
    simpa [Metric.mem_ball, Real.dist_eq] using hmem
  choose U hU V hV hV_open hUV using fun y : Set.Icc c d => hcover y.val y.property
  have hopen_cov : Set.Icc c d ⊆ ⋃ y : Set.Icc c d, V y := fun y hy =>
    Set.mem_iUnion.mpr ⟨⟨y, hy⟩, mem_of_mem_nhds (hV ⟨y, hy⟩)⟩
  obtain ⟨s, hs⟩ :=
    isCompact_Icc.elim_finite_subcover (fun y : Set.Icc c d => V y) hV_open hopen_cov
  have hU_inter : (⋂ y ∈ s, U y) ∈ 𝓝 a₀ := (Filter.biInter_finset_mem s).mpr fun y _ => hU y
  refine Filter.Eventually.mono hU_inter fun a ha => ?_
  rw [Real.dist_eq]
  have hslice_a : ContinuousOn (fun y => H (a, y)) (Set.Icc c d) :=
    (hH.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hslice_0 : ContinuousOn (fun y => H (a₀, y)) (Set.Icc c d) :=
    (hH.comp (continuous_const.prodMk continuous_id)).continuousOn
  have ha_int := hasRInt_rInt (rIntegrable_of_continuousOn hcd hslice_a)
  have h0_int := hasRInt_rInt (rIntegrable_of_continuousOn hcd hslice_0)
  have hpt : ∀ y ∈ Set.Icc c d, |H (a, y) - H (a₀, y)| ≤ η := by
    intro y hy
    obtain ⟨yi, hyi_s, hyV⟩ := Set.mem_iUnion₂.mp (hs hy)
    have haU : a ∈ U yi := (Set.mem_iInter₂.mp ha) yi hyi_s
    have ha0U : a₀ ∈ U yi := mem_of_mem_nhds (hU yi)
    have h1 := hUV yi a haU y hyV
    have h2 := hUV yi a₀ ha0U y hyV
    have htri := abs_sub_le (H (a, y)) (H (a₀, yi.val)) (H (a₀, y))
    rw [abs_sub_comm (H (a₀, yi.val)) (H (a₀, y))] at htri
    linarith
  have hbd := abs_hasRInt_le_const hcd (hasRInt_sub ha_int h0_int) hpt
  have hlt : η * (d - c) < ε := by
    dsimp only [η]
    have hrew : ε / (2 * (d - c + 1)) * (d - c) = (ε / 2) * ((d - c) / (d - c + 1)) := by
      field_simp [hdc1.ne']
    rw [hrew]
    have hfrac : (d - c) / (d - c + 1) < 1 := by rw [div_lt_one hdc1]; linarith
    nlinarith
  exact hbd.trans_lt hlt

/-- Parametric continuity of improper 1D integrals over any topological space with locally uniform
`M/y^2` tail. -/
lemma continuous_impInt_param_top {α : Type*} [TopologicalSpace α] {H : α × ℝ →
  ℝ} (hH : Continuous H)
    (htail : ∀ a₀ : α, ∃ U ∈ 𝓝 a₀, ∃ M ≥ 0, ∀ a ∈ U, ∀ y : ℝ, 1 ≤ |y| → |H (a, y)| ≤ M / y ^ 2) :
    Continuous (fun a => impInt (fun y => H (a, y))) := by
  rw [continuous_iff_continuousAt]
  intro a₀
  obtain ⟨U, hU, M, hM, hM_bd⟩ := htail a₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  set R : ℝ := max 1 (6 * M / ε + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_err : 2 * M / R < ε / 3 := by
    have hRpos : 0 < R := by linarith
    have hR_big : 6 * M / ε < R := lt_of_lt_of_le (by linarith) (le_max_right 1 _)
    have hmul : 6 * M < R * ε := (div_lt_iff₀ hε).mp hR_big
    rw [div_lt_iff₀ hRpos]; linarith
  have hcont_r : Continuous (fun a => rInt (-R) R (fun y => H (a, y))) :=
    continuous_rInt_param_top (by linarith) hH
  have hnear : ∀ᶠ a in 𝓝 a₀,
    |rInt (-R) R (fun y => H (a, y)) - rInt (-R) R (fun y => H (a₀, y))| < ε / 3 := by
    have h := (Metric.continuousAt_iff'.mp (hcont_r.continuousAt (x := a₀))) (ε / 3) (by positivity)
    exact h.mono fun a ha => by simpa [Real.dist_eq] using ha
  filter_upwards [hU, hnear] with a haU ha_near
  rw [Real.dist_eq]
  have ha0U : a₀ ∈ U := mem_of_mem_nhds hU
  have ha_slice : Continuous (fun y => H (a, y)) := hH.comp (continuous_const.prodMk continuous_id)
  have ha0_slice : Continuous (fun y => H (a₀, y)) :=
    hH.comp (continuous_const.prodMk continuous_id)
  have herr_a := (impIntegrable_of_continuous_tail hM ha_slice (hM_bd a haU)).2 R hR1
  have herr_a0 := (impIntegrable_of_continuous_tail hM ha0_slice (hM_bd a₀ ha0U)).2 R hR1
  have htri : |impInt (fun y => H (a, y)) - impInt (fun y => H (a₀, y))| ≤
      |impInt (fun y => H (a, y)) - rInt (-R) R (fun y => H (a, y))| +
      |rInt (-R) R (fun y => H (a, y)) - rInt (-R) R (fun y => H (a₀, y))| +
      |impInt (fun y => H (a₀, y)) - rInt (-R) R (fun y => H (a₀, y))| := by
    have hrew : impInt (fun y => H (a, y)) - impInt (fun y => H (a₀, y)) =
        (impInt (fun y => H (a, y)) - rInt (-R) R (fun y => H (a, y))) +
        (rInt (-R) R (fun y => H (a, y)) - rInt (-R) R (fun y => H (a₀, y))) +
        -(impInt (fun y => H (a₀, y)) - rInt (-R) R (fun y => H (a₀, y))) := by ring
    rw [hrew]
    have h1 := abs_add_le
      ((impInt (fun y => H (a, y)) - rInt (-R) R (fun y => H (a, y))) +
       (rInt (-R) R (fun y => H (a, y)) - rInt (-R) R (fun y => H (a₀, y))))
      (-(impInt (fun y => H (a₀, y)) - rInt (-R) R (fun y => H (a₀, y))))
    have h2 := abs_add_le
      (impInt (fun y => H (a, y)) - rInt (-R) R (fun y => H (a, y)))
      (rInt (-R) R (fun y => H (a, y)) - rInt (-R) R (fun y => H (a₀, y)))
    rw [abs_neg] at h1; linarith
  linarith

/-- Uniform polynomial bound and parametric continuity of `gaussExpect q` simultaneously by
induction on `q`. -/
lemma gaussExpect_param_continuous_and_bound : ∀ (q : ℕ) {α : Type*} [TopologicalSpace α]
    {H : α × (Fin q → ℝ) → ℝ}, Continuous H →
    (∀ a₀ : α, ∃ U ∈ 𝓝 a₀, ∃ C ≥ 0, ∃ m : ℕ,
      ∀ a ∈ U, ∀ g : Fin q → ℝ, |H (a, g)| ≤ C * (1 + ∑ i : Fin q, |g i| ^ m)) →
    Continuous (fun a => gaussExpect q (fun g => H (a, g))) ∧
    ∀ {a : α} {C : ℝ} {m : ℕ}, 0 ≤ C →
      (∀ g : Fin q → ℝ, |H (a, g)| ≤ C * (1 + ∑ i : Fin q, |g i| ^ m)) →
      |gaussExpect q (fun g => H (a, g))| ≤ C * (1 + gaussAbsMoment m) ^ q := by
  intro q
  induction q with
  | zero =>
    intro α _ H hH _
    refine ⟨hH.comp (continuous_id.prodMk continuous_const), fun {a C m} hC hbd => ?_⟩
    simp only [gaussExpect, Finset.univ_eq_empty, Finset.sum_empty, pow_zero, mul_one,
      add_zero] at hbd ⊢
    exact hbd Fin.elim0
  | succ q ih =>
    intro α _ H hH hloc
    let G : (α × ℝ) × (Fin q → ℝ) → ℝ := fun p => H (p.1.1, Fin.cons p.1.2 p.2)
    have hGc : Continuous G := by
      refine hH.comp ((continuous_fst.comp continuous_fst).prodMk ?_)
      refine continuous_pi fun i => ?_
      refine Fin.cases (continuous_snd.comp continuous_fst) (fun j =>
        (continuous_apply j).comp continuous_snd) i
    have hGloc : ∀ p₀ : α × ℝ, ∃ W ∈ 𝓝 p₀, ∃ C ≥ 0, ∃ m : ℕ,
        ∀ p ∈ W, ∀ v : Fin q → ℝ, |G (p, v)| ≤ C * (1 + ∑ i : Fin q, |v i| ^ m) := by
      intro ⟨a₀, y₀⟩
      obtain ⟨U, hU, C, hC, m, hbd⟩ := hloc a₀
      refine ⟨U ×ˢ Set.Ioo (y₀ - 1) (y₀ + 1),
        prod_mem_nhds hU (Ioo_mem_nhds (by linarith) (by linarith)),
        C * (1 + (|y₀| + 1) ^ m), by positivity, m, fun ⟨a, y⟩ ⟨haU, hy⟩ v => ?_⟩
      dsimp only [G]
      have hy_abs : |y| ≤ |y₀| + 1 := by
        rw [abs_le]; constructor <;> linarith [hy.1, hy.2, neg_abs_le y₀, le_abs_self y₀]
      have hy_pow : |y| ^ m ≤ (|y₀| + 1) ^ m := pow_le_pow_left₀ (abs_nonneg y) hy_abs m
      have hsum : ∑ i : Fin (q + 1), |(Fin.cons y v : Fin (q + 1) → ℝ) i| ^ m =
          |y| ^ m + ∑ j : Fin q, |v j| ^ m := by
        rw [Fin.sum_univ_succ]; simp [Fin.cons_zero, Fin.cons_succ]
      have h0 := hbd a haU (Fin.cons y v)
      rw [hsum] at h0
      have h1 : 1 + (|y| ^ m + ∑ j : Fin q, |v j| ^ m) ≤
          (1 + (|y₀| + 1) ^ m) * (1 + ∑ j : Fin q, |v j| ^ m) := by
        have hnn : 0 ≤ ∑ j : Fin q, |v j| ^ m :=
          Finset.sum_nonneg fun j _ => pow_nonneg (abs_nonneg _) m
        nlinarith [pow_nonneg (show 0 ≤ |y₀| + 1 by positivity) m]
      calc |H (a, Fin.cons y v)| ≤ C * (1 + (|y| ^ m + ∑ j : Fin q, |v j| ^ m)) := h0
        _ ≤ C * ((1 + (|y₀| + 1) ^ m) * (1 + ∑ j : Fin q, |v j| ^ m)) :=
            mul_le_mul_of_nonneg_left h1 hC
        _ = C * (1 + (|y₀| + 1) ^ m) * (1 + ∑ j : Fin q, |v j| ^ m) := by ring
    obtain ⟨hF_cont, hF_bd⟩ := ih (α := α × ℝ) hGc hGloc
    have hinner_bd : ∀ {a : α} {C : ℝ} {m : ℕ}, 0 ≤ C →
        (∀ g : Fin (q + 1) → ℝ, |H (a, g)| ≤ C * (1 + ∑ i : Fin (q + 1), |g i| ^ m)) →
        ∀ x : ℝ, |gaussExpect q (fun v => H (a, Fin.cons x v))| ≤
          (C * (1 + gaussAbsMoment m) ^ q) * (1 + |x| ^ m) := by
      intro a C m hC hbd x
      have hslice : ∀ v : Fin q → ℝ,
          |G ((a, x), v)| ≤ (C * (1 + |x| ^ m)) * (1 + ∑ j : Fin q, |v j| ^ m) := by
        intro v
        dsimp only [G]
        have hsum : ∑ i : Fin (q + 1), |(Fin.cons x v : Fin (q + 1) → ℝ) i| ^ m =
            |x| ^ m + ∑ j : Fin q, |v j| ^ m := by
          rw [Fin.sum_univ_succ]; simp [Fin.cons_zero, Fin.cons_succ]
        have h0 := hbd (Fin.cons x v)
        rw [hsum] at h0
        have h1 : 1 + (|x| ^ m + ∑ j : Fin q, |v j| ^ m) ≤
            (1 + |x| ^ m) * (1 + ∑ j : Fin q, |v j| ^ m) := by
          have hnn : 0 ≤ ∑ j : Fin q, |v j| ^ m :=
            Finset.sum_nonneg fun j _ => pow_nonneg (abs_nonneg _) m
          nlinarith [pow_nonneg (abs_nonneg x) m]
        calc |H (a, Fin.cons x v)| ≤ C * (1 + (|x| ^ m + ∑ j : Fin q, |v j| ^ m)) := h0
          _ ≤ C * ((1 + |x| ^ m) * (1 + ∑ j : Fin q, |v j| ^ m)) := mul_le_mul_of_nonneg_left h1 hC
          _ = C * (1 + |x| ^ m) * (1 + ∑ j : Fin q, |v j| ^ m) := by ring
      have hres := hF_bd (a := (a, x)) (by positivity) hslice
      exact hres.trans_eq (by ring)
    constructor
    · -- Continuity of a ↦ gaussExpect (q+1) (H(a, ·))
      change Continuous (fun a =>
        gaussZ⁻¹ * impInt (fun x => gaussExpect q (fun v => H (a, Fin.cons x v)) * gaussPdf x))
      refine continuous_const.mul (continuous_impInt_param_top
        (H := fun p : α × ℝ => gaussExpect q (fun v => H (p.1, Fin.cons p.2 v)) * gaussPdf p.2)
        (hF_cont.mul (continuous_gaussPdf.comp continuous_snd)) ?_)
      intro a₀
      obtain ⟨U, hU, C, hC, m, hbd⟩ := hloc a₀
      obtain ⟨K, hK, hKbd⟩ := gaussPdf_poly_tail m
      refine ⟨U, hU, C * (1 + gaussAbsMoment m) ^ q * K, by positivity [gaussAbsMoment_nonneg m],
        fun a haU x hx => ?_⟩
      rw [abs_mul, abs_of_pos (gaussPdf_pos x)]
      have hx2 : 0 < x ^ 2 := by rw [← sq_abs]; positivity
      have hb := hinner_bd hC (hbd a haU) x
      calc |gaussExpect q (fun v => H (a, Fin.cons x v))| * gaussPdf x
          ≤ (C * (1 + gaussAbsMoment m) ^ q * (1 + |x| ^ m)) * gaussPdf x :=
            mul_le_mul_of_nonneg_right hb (gaussPdf_nonneg x)
        _ = (C * (1 + gaussAbsMoment m) ^ q) * ((1 + |x| ^ m) * gaussPdf x) := by ring
        _ ≤ (C * (1 + gaussAbsMoment m) ^ q) * (K / (1 + x ^ 2)) :=
            mul_le_mul_of_nonneg_left (hKbd x) (by positivity [gaussAbsMoment_nonneg m])
        _ = (C * (1 + gaussAbsMoment m) ^ q * K) / (1 + x ^ 2) := by ring
        _ ≤ (C * (1 + gaussAbsMoment m) ^ q * K) / x ^ 2 :=
            div_le_div_of_nonneg_left (by positivity [gaussAbsMoment_nonneg m]) hx2 (by linarith)
    · -- Quantitative polynomial bound
      intro a C m hC hbd
      set D : ℝ := C * (1 + gaussAbsMoment m) ^ q
      have hD : 0 ≤ D := by positivity [gaussAbsMoment_nonneg m]
      have hfc : Continuous (fun x => gaussExpect q (fun v => H (a, Fin.cons x v))) :=
        hF_cont.comp (continuous_const.prodMk continuous_id)
      have hf_imp :
        ImpIntegrable (fun x => gaussExpect q (fun v => H (a, Fin.cons x v)) * gaussPdf x) :=
        impIntegrable_poly_gaussPdf hfc hD (hinner_bd hC hbd)
      have h1_imp : ImpIntegrable (fun x => (1 : ℝ) * gaussPdf x) :=
        ⟨gaussZ, by simpa [one_mul] using hasImpInt_gaussPdf⟩
      have h1m_imp : ImpIntegrable (fun x => (1 + |x| ^ m) * gaussPdf x) := by
        have h :=
          hasImpInt_add (hasImpInt_impInt h1_imp)
          (hasImpInt_impInt (impIntegrable_abs_pow_gaussPdf m))
        refine ⟨_, hasImpInt_congr (fun x => by ring) h⟩
      have hdom_imp : ImpIntegrable (fun x => (D * (1 + |x| ^ m)) * gaussPdf x) := by
        have h := hasImpInt_const_mul D (hasImpInt_impInt h1m_imp)
        refine ⟨_, hasImpInt_congr (fun x => by ring) h⟩
      have hle := abs_gaussExpect1D_le hf_imp hdom_imp (hinner_bd hC hbd)
      have hdom_val : gaussExpect1D (fun x => D * (1 + |x| ^ m)) = D * (1 + gaussAbsMoment m) := by
        rw [gaussExpect1D_const_mul D h1m_imp,
          gaussExpect1D_add h1_imp (impIntegrable_abs_pow_gaussPdf m),
          gaussExpect1D_one]
        rfl
      rw [gaussExpect]
      calc |gaussExpect1D (fun x => gaussExpect q (fun v => H (a, Fin.cons x v)))|
          ≤ D * (1 + gaussAbsMoment m) := hle.trans_eq hdom_val
        _ = C * (1 + gaussAbsMoment m) ^ (q + 1) := by dsimp only [D]; rw [pow_succ]; ring

lemma continuous_gaussExpect_param {α : Type*} [TopologicalSpace α] (q : ℕ)
    {H : α × (Fin q → ℝ) → ℝ} (hH : Continuous H)
    (hloc : ∀ a₀ : α, ∃ U ∈ 𝓝 a₀, ∃ C ≥ 0, ∃ m : ℕ,
      ∀ a ∈ U, ∀ g : Fin q → ℝ, |H (a, g)| ≤ C * (1 + ∑ i : Fin q, |g i| ^ m)) :
    Continuous (fun a => gaussExpect q (fun g => H (a, g))) :=
  (gaussExpect_param_continuous_and_bound q hH hloc).1

lemma abs_gaussExpect_le_poly {q : ℕ} {h : (Fin q → ℝ) → ℝ} (hh : Continuous h)
    {C : ℝ} {m : ℕ} (hC : 0 ≤ C) (hbd : ∀ g : Fin q → ℝ, |h g| ≤ C * (1 + ∑ i : Fin q, |g i| ^ m)) :
    |gaussExpect q h| ≤ C * (1 + gaussAbsMoment m) ^ q := by
  obtain ⟨_, hres⟩ := gaussExpect_param_continuous_and_bound q (α := Unit) (H := fun p => h p.2)
    (hh.comp continuous_snd) (fun _ => ⟨Set.univ, Filter.univ_mem, C, hC, m, fun _ _ g => hbd g⟩)
  exact hres (a := ()) hC hbd

lemma polyGrowth_cons_slice {q : ℕ} {h : (Fin (q + 1) → ℝ) →
  ℝ} (hh : PolyGrowth (q + 1) h) (x : ℝ) :
    PolyGrowth q (fun v => h (Fin.cons x v)) := by
  rcases hh with ⟨hc, C, hC, m, hbd⟩
  have hcons_c : Continuous (fun v : Fin q → ℝ => (Fin.cons x v : Fin (q + 1) → ℝ)) :=
    continuous_pi fun i =>
      Fin.cases (motive :=
        fun k => Continuous fun v : Fin q → ℝ => (Fin.cons x v : Fin (q + 1) → ℝ) k)
        continuous_const (fun j => continuous_apply j) i
  refine ⟨hc.comp hcons_c, C * (1 + |x| ^ m), by positivity, m, fun v => ?_⟩
  have hsum : ∑ i : Fin (q + 1), |(Fin.cons x v : Fin (q + 1) → ℝ) i| ^ m =
      |x| ^ m + ∑ j : Fin q, |v j| ^ m := by
    rw [Fin.sum_univ_succ]; simp [Fin.cons_zero, Fin.cons_succ]
  have h0 := hbd (Fin.cons x v)
  rw [hsum] at h0
  have h1 : 1 + (|x| ^ m + ∑ j : Fin q, |v j| ^ m) ≤
    (1 + |x| ^ m) * (1 + ∑ j : Fin q, |v j| ^ m) := by
    have hnn : 0 ≤ ∑ j : Fin q, |v j| ^ m :=
      Finset.sum_nonneg fun j _ => pow_nonneg (abs_nonneg _) m
    nlinarith [pow_nonneg (abs_nonneg x) m]
  calc |h (Fin.cons x v)| ≤ C * (1 + (|x| ^ m + ∑ j : Fin q, |v j| ^ m)) := h0
    _ ≤ C * ((1 + |x| ^ m) * (1 + ∑ j : Fin q, |v j| ^ m)) := mul_le_mul_of_nonneg_left h1 hC
    _ = C * (1 + |x| ^ m) * (1 + ∑ j : Fin q, |v j| ^ m) := by ring

lemma polyGrowth_impIntegrable_slice {q : ℕ} {h : (Fin (q + 1) → ℝ) →
  ℝ} (hh : PolyGrowth (q + 1) h) :
    ImpIntegrable (fun x => gaussExpect q (fun v => h (Fin.cons x v)) * gaussPdf x) := by
  rcases hh with ⟨hc, C, hC, m, hbd⟩
  have hGc : Continuous (fun p : ℝ × (Fin q → ℝ) => h (Fin.cons p.1 p.2)) :=
    hc.comp (continuous_pi fun i =>
      Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i)
  have hGloc : ∀ x₀ : ℝ, ∃ U ∈ 𝓝 x₀, ∃ D ≥ 0, ∃ k : ℕ,
      ∀ x ∈ U, ∀ v : Fin q → ℝ, |h (Fin.cons x v)| ≤ D * (1 + ∑ j : Fin q, |v j| ^ k) := by
    intro x₀
    refine ⟨Set.Ioo (x₀ - 1) (x₀ + 1), Ioo_mem_nhds (by linarith) (by linarith),
      C * (1 + (|x₀| + 1) ^ m), by positivity, m, fun x hx v => ?_⟩
    have hx_abs : |x| ≤ |x₀| + 1 := by
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2, neg_abs_le x₀, le_abs_self x₀]
    have hx_pow : |x| ^ m ≤ (|x₀| + 1) ^ m := pow_le_pow_left₀ (abs_nonneg x) hx_abs m
    have hsum : ∑ i : Fin (q + 1), |(Fin.cons x v : Fin (q + 1) → ℝ) i| ^ m =
        |x| ^ m + ∑ j : Fin q, |v j| ^ m := by
      rw [Fin.sum_univ_succ]; simp [Fin.cons_zero, Fin.cons_succ]
    have h0 := hbd (Fin.cons x v)
    rw [hsum] at h0
    have h1 : 1 + (|x| ^ m + ∑ j : Fin q, |v j| ^ m) ≤
        (1 + (|x₀| + 1) ^ m) * (1 + ∑ j : Fin q, |v j| ^ m) := by
      have hnn : 0 ≤ ∑ j : Fin q, |v j| ^ m :=
        Finset.sum_nonneg fun j _ => pow_nonneg (abs_nonneg _) m
      nlinarith [pow_nonneg (show 0 ≤ |x₀| + 1 by positivity) m]
    calc |h (Fin.cons x v)| ≤ C * (1 + (|x| ^ m + ∑ j : Fin q, |v j| ^ m)) := h0
      _ ≤ C * ((1 + (|x₀| + 1) ^ m) * (1 + ∑ j : Fin q, |v j| ^ m)) :=
        mul_le_mul_of_nonneg_left h1 hC
      _ = C * (1 + (|x₀| + 1) ^ m) * (1 + ∑ j : Fin q, |v j| ^ m) := by ring
  have hfc := continuous_gaussExpect_param q hGc hGloc
  refine impIntegrable_poly_gaussPdf hfc (C := C * (1 + gaussAbsMoment m) ^ q) (m := m)
    (by positivity [gaussAbsMoment_nonneg m]) fun x => ?_
  have hsc := polyGrowth_cons_slice ⟨hc, C, hC, m, hbd⟩ x
  have hbd_x : ∀ v : Fin q →
    ℝ, |h (Fin.cons x v)| ≤ (C * (1 + |x| ^ m)) * (1 + ∑ j : Fin q, |v j| ^ m) := by
    intro v
    have hsum : ∑ i : Fin (q + 1), |(Fin.cons x v : Fin (q + 1) → ℝ) i| ^ m =
        |x| ^ m + ∑ j : Fin q, |v j| ^ m := by
      rw [Fin.sum_univ_succ]; simp [Fin.cons_zero, Fin.cons_succ]
    have h0 := hbd (Fin.cons x v); rw [hsum] at h0
    have h1 : 1 + (|x| ^ m + ∑ j : Fin q, |v j| ^ m) ≤
      (1 + |x| ^ m) * (1 + ∑ j : Fin q, |v j| ^ m) := by
      have hnn : 0 ≤ ∑ j : Fin q, |v j| ^ m :=
        Finset.sum_nonneg fun j _ => pow_nonneg (abs_nonneg _) m
      nlinarith [pow_nonneg (abs_nonneg x) m]
    calc |h (Fin.cons x v)| ≤ C * (1 + (|x| ^ m + ∑ j : Fin q, |v j| ^ m)) := h0
      _ ≤ C * ((1 + |x| ^ m) * (1 + ∑ j : Fin q, |v j| ^ m)) := mul_le_mul_of_nonneg_left h1 hC
      _ = C * (1 + |x| ^ m) * (1 + ∑ j : Fin q, |v j| ^ m) := by ring
  exact (abs_gaussExpect_le_poly hsc.1 (by positivity) hbd_x).trans_eq (by ring)

/-! #### Closure properties of `PolyGrowth` -/

lemma polyGrowth_of_bounded {q : ℕ} {h : (Fin q → ℝ) → ℝ} (hc : Continuous h) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ g, |h g| ≤ M) : PolyGrowth q h :=
  ⟨hc, M, hM, 0, fun g => by
    have hnn : (0 : ℝ) ≤ ∑ _i : Fin q, (1 : ℝ) := Finset.sum_nonneg fun _ _ => zero_le_one
    simp only [pow_zero]; nlinarith [hbd g]⟩

lemma polyGrowth_const {q : ℕ} (c : ℝ) : PolyGrowth q (fun _ => c) :=
  polyGrowth_of_bounded continuous_const (abs_nonneg c) (fun _ => le_rfl)

lemma polyGrowth_coord {q : ℕ} (i : Fin q) : PolyGrowth q (fun g => g i) :=
  ⟨continuous_apply i, 1, zero_le_one, 1, fun g => by
    rw [one_mul]
    have hle : |g i| ≤ ∑ j : Fin q, |g j| :=
      Finset.single_le_sum (f := fun j => |g j|) (fun j _ => abs_nonneg (g j)) (Finset.mem_univ i)
    simp only [pow_one]; linarith⟩

lemma polyGrowth_neg {q : ℕ} {h : (Fin q → ℝ) → ℝ} (hh : PolyGrowth q h) :
    PolyGrowth q (fun g => -h g) := by
  rcases hh with ⟨hc, C, hC, m, hbd⟩
  exact ⟨hc.neg, C, hC, m, fun g => by rw [abs_neg]; exact hbd g⟩

lemma polyGrowth_const_mul {q : ℕ} (a : ℝ) {h : (Fin q → ℝ) → ℝ} (hh : PolyGrowth q h) :
    PolyGrowth q (fun g => a * h g) := by
  rcases hh with ⟨hc, C, hC, m, hbd⟩
  refine ⟨continuous_const.mul hc, |a| * C, by positivity, m, fun g => ?_⟩
  rw [abs_mul]
  calc |a| * |h g| ≤ |a| * (C * (1 + ∑ i : Fin q, |g i| ^ m)) :=
    mul_le_mul_of_nonneg_left (hbd g) (abs_nonneg a)
    _ = |a| * C * (1 + ∑ i : Fin q, |g i| ^ m) := by ring

lemma polyGrowth_abs {q : ℕ} {h : (Fin q → ℝ) → ℝ} (hh : PolyGrowth q h) :
    PolyGrowth q (fun g => |h g|) := by
  rcases hh with ⟨hc, C, hC, m, hbd⟩
  exact ⟨continuous_abs.comp hc, C, hC, m, fun g => by rw [abs_abs]; exact hbd g⟩

lemma pow_le_one_add_pow_of_le {x : ℝ} (hx : 0 ≤ x) {m n : ℕ} (hmn : m ≤ n) :
    x ^ m ≤ 1 + x ^ n := by
  by_cases h1 : x ≤ 1
  · linarith [pow_le_one₀ hx h1 (n := m), pow_nonneg hx n]
  · push Not at h1
    linarith [pow_le_pow_right₀ h1.le hmn]

lemma polyGrowth_add {q : ℕ} {h₁ h₂ : (Fin q → ℝ) →
  ℝ} (h1 : PolyGrowth q h₁) (h2 : PolyGrowth q h₂) :
    PolyGrowth q (fun g => h₁ g + h₂ g) := by
  rcases h1 with ⟨hc1, C1, hC1, m1, hbd1⟩
  rcases h2 with ⟨hc2, C2, hC2, m2, hbd2⟩
  set m := max m1 m2
  set C := (C1 + C2) * ((q : ℝ) + 1)
  refine ⟨hc1.add hc2, C, by positivity, m, fun g => ?_⟩
  have hle : ∀ k : ℕ, k ≤ m →
    1 + ∑ i : Fin q, |g i| ^ k ≤ ((q : ℝ) + 1) * (1 + ∑ i : Fin q, |g i| ^ m) := by
    intro k hkm
    have hsum : ∑ i : Fin q, |g i| ^ k ≤ (q : ℝ) + ∑ i : Fin q, |g i| ^ m := by
      calc ∑ i : Fin q, |g i| ^ k ≤ ∑ i : Fin q, (1 + |g i| ^ m) :=
            Finset.sum_le_sum fun i _ => pow_le_one_add_pow_of_le (abs_nonneg _) hkm
        _ = (q : ℝ) + ∑ i : Fin q, |g i| ^ m := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]
    have hnn : 0 ≤ ∑ i : Fin q, |g i| ^ m :=
      Finset.sum_nonneg fun i _ => pow_nonneg (abs_nonneg _) m
    have hq : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    nlinarith
  have b1 := (hbd1 g).trans (mul_le_mul_of_nonneg_left (hle m1 (le_max_left _ _)) hC1)
  have b2 := (hbd2 g).trans (mul_le_mul_of_nonneg_left (hle m2 (le_max_right _ _)) hC2)
  have htri := abs_add_le (h₁ g) (h₂ g)
  dsimp only [C]; linarith

lemma polyGrowth_sub {q : ℕ} {h₁ h₂ : (Fin q → ℝ) →
  ℝ} (h1 : PolyGrowth q h₁) (h2 : PolyGrowth q h₂) :
    PolyGrowth q (fun g => h₁ g - h₂ g) := by
  simpa [sub_eq_add_neg] using polyGrowth_add h1 (polyGrowth_neg h2)

lemma polyGrowth_mul {q : ℕ} {h₁ h₂ : (Fin q → ℝ) →
  ℝ} (h1 : PolyGrowth q h₁) (h2 : PolyGrowth q h₂) :
    PolyGrowth q (fun g => h₁ g * h₂ g) := by
  rcases h1 with ⟨hc1, C1, hC1, m1, hbd1⟩
  rcases h2 with ⟨hc2, C2, hC2, m2, hbd2⟩
  set m := m1 + m2
  set C := C1 * C2 * ((q : ℝ) + 2) ^ 2
  refine ⟨hc1.mul hc2, C, by positivity, m, fun g => ?_⟩
  rw [abs_mul]
  have hsum_le : ∀ (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b), a ^ m1 * b ^ m2 ≤ a ^ m + b ^ m := by
    intro a b ha hb
    rcases le_total a b with h | h
    · have h1 : a ^ m1 ≤ b ^ m1 := pow_le_pow_left₀ ha h m1
      have h2 : a ^ m1 * b ^ m2 ≤ b ^ m1 * b ^ m2 :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg hb m2)
      rw [← pow_add] at h2
      linarith [pow_nonneg ha m]
    · have h1 : b ^ m2 ≤ a ^ m2 := pow_le_pow_left₀ hb h m2
      have h2 : a ^ m1 * b ^ m2 ≤ a ^ m1 * a ^ m2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg ha m1)
      rw [← pow_add] at h2
      linarith [pow_nonneg hb m]
  have hprod : (1 + ∑ i : Fin q, |g i| ^ m1) * (1 + ∑ j : Fin q, |g j| ^ m2) ≤
      ((q : ℝ) + 2) ^ 2 * (1 + ∑ i : Fin q, |g i| ^ m) := by
    have hS1 : ∑ i : Fin q, |g i| ^ m1 ≤ (q : ℝ) + ∑ i : Fin q, |g i| ^ m := by
      calc ∑ i : Fin q, |g i| ^ m1 ≤ ∑ i : Fin q, (1 + |g i| ^ m) :=
            Finset.sum_le_sum fun i _ => pow_le_one_add_pow_of_le (abs_nonneg _) (by omega)
        _ = (q : ℝ) + ∑ i : Fin q, |g i| ^ m := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]
    have hS2 : ∑ j : Fin q, |g j| ^ m2 ≤ (q : ℝ) + ∑ i : Fin q, |g i| ^ m := by
      calc ∑ j : Fin q, |g j| ^ m2 ≤ ∑ j : Fin q, (1 + |g j| ^ m) :=
            Finset.sum_le_sum fun j _ => pow_le_one_add_pow_of_le (abs_nonneg _) (by omega)
        _ = (q : ℝ) + ∑ i : Fin q, |g i| ^ m := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]
    have hS12 : (∑ i : Fin q, |g i| ^ m1) * (∑ j : Fin q, |g j| ^ m2) ≤
        2 * (q : ℝ) * ∑ i : Fin q, |g i| ^ m := by
      rw [Finset.sum_mul]
      calc ∑ i : Fin q, |g i| ^ m1 * ∑ j : Fin q, |g j| ^ m2
          = ∑ i : Fin q, ∑ j : Fin q, |g i| ^ m1 * |g j| ^ m2 :=
            Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        _ ≤ ∑ i : Fin q, ∑ j : Fin q, (|g i| ^ m + |g j| ^ m) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              hsum_le |g i| |g j| (abs_nonneg _) (abs_nonneg _)
        _ = 2 * (q : ℝ) * ∑ i : Fin q, |g i| ^ m := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.mul_sum]
            ring
    have hnn : 0 ≤ ∑ i : Fin q, |g i| ^ m :=
      Finset.sum_nonneg fun i _ => pow_nonneg (abs_nonneg _) m
    have hq : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have hexp1 : (1 + ∑ i : Fin q, |g i| ^ m1) * (1 + ∑ j : Fin q, |g j| ^ m2) =
        1 + (∑ i : Fin q, |g i| ^ m1) + (∑ j : Fin q, |g j| ^ m2) +
        (∑ i : Fin q, |g i| ^ m1) * (∑ j : Fin q, |g j| ^ m2) := by ring
    have hexp2 : ((q : ℝ) + 2) ^ 2 * (1 + ∑ i : Fin q, |g i| ^ m) =
        ((q : ℝ) ^ 2 + 4 * (q : ℝ) + 4) + ((q : ℝ) ^ 2 + 4 * (q : ℝ) + 4) * ∑ i : Fin q,
          |g i| ^ m := by ring
    rw [hexp1, hexp2]
    nlinarith [sq_nonneg (q : ℝ), mul_nonneg (sq_nonneg (q : ℝ)) hnn, mul_nonneg hq hnn]
  calc |h₁ g| * |h₂ g| ≤
    (C1 * (1 + ∑ i : Fin q, |g i| ^ m1)) * (C2 * (1 + ∑ j : Fin q, |g j| ^ m2)) :=
        mul_le_mul (hbd1 g) (hbd2 g) (abs_nonneg _) (by positivity)
    _ = C1 * C2 * ((1 + ∑ i : Fin q, |g i| ^ m1) * (1 + ∑ j : Fin q, |g j| ^ m2)) := by ring
    _ ≤ C1 * C2 * (((q : ℝ) + 2) ^ 2 * (1 + ∑ i : Fin q, |g i| ^ m)) :=
        mul_le_mul_of_nonneg_left hprod (mul_nonneg hC1 hC2)
    _ = C * (1 + ∑ i : Fin q, |g i| ^ m) := by dsimp only [C]; ring

lemma polyGrowth_comp_mulVec {q r : ℕ} (A : Matrix (Fin r) (Fin q) ℝ) {h : (Fin r → ℝ) → ℝ}
    (hh : PolyGrowth r h) : PolyGrowth q (fun g => h (A *ᵥ g)) := by
  rcases hh with ⟨hc, C, hC, m, hbd⟩
  have hAc : Continuous (fun g : Fin q → ℝ => A *ᵥ g) :=
    continuous_pi fun i => by
      change Continuous fun g : Fin q → ℝ => ∑ j : Fin q, A i j * g j
      exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
  set M : ℝ := (∑ i : Fin r, ∑ j : Fin q, |A i j|) + 1
  have hM : 0 < M := by positivity
  refine ⟨hc.comp hAc, C * ((r : ℝ) * M ^ m + 1), by positivity, m, fun g => ?_⟩
  have hrow : ∀ i : Fin r, |(A *ᵥ g) i| ^ m ≤ M ^ m * (1 + ∑ j : Fin q, |g j| ^ m) := by
    intro i
    by_cases hq0 : q = 0
    · subst hq0
      have h0 : (A *ᵥ g) i = 0 := by simp [Matrix.mulVec, dotProduct]
      rw [h0, abs_zero]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · rw [zero_pow hm0]; positivity
    · have hqpos : 0 < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq0)
      -- Bound |(A *ᵥ g) i| ≤ M * max_j |g j|
      have hne : (Finset.univ : Finset (Fin q)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hq0⟩, Finset.mem_univ _⟩
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j : Fin q => |g j|) hne
      have hlin : |(A *ᵥ g) i| ≤ M * |g j₀| := by
        calc |(A *ᵥ g) i| = |∑ j : Fin q, A i j * g j| := rfl
          _ ≤ ∑ j : Fin q, |A i j * g j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin q, |A i j| * |g j| := Finset.sum_congr rfl fun j _ => abs_mul _ _
          _ ≤ ∑ j : Fin q, |A i j| * |g j₀| :=
              Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left (hj₀ j (Finset.mem_univ j)) (abs_nonneg _)
          _ = (∑ j : Fin q, |A i j|) * |g j₀| := (Finset.sum_mul _ _ _).symm
          _ ≤ M * |g j₀| := by
              have hle : ∑ j : Fin q, |A i j| ≤ M := by
                have h1 : ∑ j : Fin q, |A i j| ≤ ∑ i' : Fin r, ∑ j : Fin q, |A i' j| :=
                  Finset.single_le_sum (f := fun i' => ∑ j : Fin q, |A i' j|)
                    (fun i' _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)
                dsimp only [M]; linarith
              exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
      have hpow : |(A *ᵥ g) i| ^ m ≤ M ^ m * |g j₀| ^ m := by
        calc |(A *ᵥ g) i| ^ m ≤ (M * |g j₀|) ^ m := pow_le_pow_left₀ (abs_nonneg _) hlin m
          _ = M ^ m * |g j₀| ^ m := mul_pow _ _ _
      have hj_le : |g j₀| ^ m ≤ 1 + ∑ j : Fin q, |g j| ^ m := by
        have := Finset.single_le_sum (f := fun j : Fin q => |g j| ^ m)
          (fun j _ => pow_nonneg (abs_nonneg _) m) (Finset.mem_univ j₀)
        linarith
      exact hpow.trans (mul_le_mul_of_nonneg_left hj_le (pow_nonneg hM.le m))
  have hsum : 1 + ∑ i : Fin r,
    |(A *ᵥ g) i| ^ m ≤ ((r : ℝ) * M ^ m + 1) * (1 + ∑ j : Fin q, |g j| ^ m) := by
    have h1 : ∑ i : Fin r, |(A *ᵥ g) i| ^ m ≤ (r : ℝ) * (M ^ m * (1 + ∑ j : Fin q, |g j| ^ m)) := by
      calc ∑ i : Fin r, |(A *ᵥ g) i| ^ m ≤ ∑ _i : Fin r, (M ^ m * (1 + ∑ j : Fin q, |g j| ^ m)) :=
            Finset.sum_le_sum fun i _ => hrow i
        _ = (r : ℝ) * (M ^ m * (1 + ∑ j : Fin q, |g j| ^ m)) := by simp
    have hnn : 0 ≤ ∑ j : Fin q, |g j| ^ m :=
      Finset.sum_nonneg fun j _ => pow_nonneg (abs_nonneg _) m
    nlinarith
  calc |h (A *ᵥ g)| ≤ C * (1 + ∑ i : Fin r, |(A *ᵥ g) i| ^ m) := hbd (A *ᵥ g)
    _ ≤ C * (((r : ℝ) * M ^ m + 1) * (1 + ∑ j : Fin q, |g j| ^ m)) :=
      mul_le_mul_of_nonneg_left hsum hC
    _ = C * ((r : ℝ) * M ^ m + 1) * (1 + ∑ j : Fin q, |g j| ^ m) := by ring

/-! #### Basic algebraic and order properties of `gaussExpect` -/

lemma gaussExpect_congr : ∀ {q : ℕ} {h₁ h₂ : (Fin q → ℝ) → ℝ},
    (∀ g, h₁ g = h₂ g) → gaussExpect q h₁ = gaussExpect q h₂
  | 0, _, _, h => h Fin.elim0
  | _ + 1, _, _, h => gaussExpect1D_congr fun x => gaussExpect_congr fun v => h (Fin.cons x v)

lemma gaussExpect_const : ∀ (q : ℕ) (c : ℝ), gaussExpect q (fun _ => c) = c
  | 0, _ => rfl
  | q + 1, c => by
      simp only [gaussExpect, gaussExpect_const q c, gaussExpect1D_const]

lemma gaussExpect_add : ∀ {q : ℕ} {h₁ h₂ : (Fin q → ℝ) → ℝ},
    PolyGrowth q h₁ → PolyGrowth q h₂ →
    gaussExpect q (fun g => h₁ g + h₂ g) = gaussExpect q h₁ + gaussExpect q h₂
  | 0, _, _, _, _ => rfl
  | q + 1, h₁, h₂, hh1, hh2 => by
      simp only [gaussExpect]
      have hinner : ∀ x : ℝ, gaussExpect q (fun v => h₁ (Fin.cons x v) + h₂ (Fin.cons x v)) =
          gaussExpect q (fun v => h₁ (Fin.cons x v)) + gaussExpect q (fun v => h₂ (Fin.cons x v)) :=
        fun x => gaussExpect_add (polyGrowth_cons_slice hh1 x) (polyGrowth_cons_slice hh2 x)
      rw [gaussExpect1D_congr hinner]
      exact gaussExpect1D_add (polyGrowth_impIntegrable_slice hh1)
        (polyGrowth_impIntegrable_slice hh2)

lemma gaussExpect_sub {q : ℕ} {h₁ h₂ : (Fin q → ℝ) → ℝ}
    (hh1 : PolyGrowth q h₁) (hh2 : PolyGrowth q h₂) :
    gaussExpect q (fun g => h₁ g - h₂ g) = gaussExpect q h₁ - gaussExpect q h₂ := by
  have h1 : ∀ g, h₁ g - h₂ g = h₁ g + (-h₂ g) := fun g => sub_eq_add_neg _ _
  have hneg : gaussExpect q (fun g => -h₂ g) = -gaussExpect q h₂ := by
    have h0 : gaussExpect q (fun g => h₂ g + (-h₂ g)) = 0 := by
      rw [gaussExpect_congr (fun g => add_neg_cancel (h₂ g)), gaussExpect_const]
    rw [gaussExpect_add hh2 (polyGrowth_neg hh2)] at h0; linarith
  rw [gaussExpect_congr h1, gaussExpect_add hh1 (polyGrowth_neg hh2), hneg]; ring

lemma gaussExpect_const_mul : ∀ {q : ℕ} (a : ℝ) {h : (Fin q → ℝ) → ℝ},
    PolyGrowth q h → gaussExpect q (fun g => a * h g) = a * gaussExpect q h
  | 0, _, _, _ => rfl
  | q + 1, a, h, hh => by
      simp only [gaussExpect]
      have hinner : ∀ x : ℝ, gaussExpect q (fun v => a * h (Fin.cons x v)) =
          a * gaussExpect q (fun v => h (Fin.cons x v)) :=
        fun x => gaussExpect_const_mul a (polyGrowth_cons_slice hh x)
      rw [gaussExpect1D_congr hinner]
      exact gaussExpect1D_const_mul a (polyGrowth_impIntegrable_slice hh)

lemma gaussExpect_mono : ∀ {q : ℕ} {h₁ h₂ : (Fin q → ℝ) → ℝ},
    PolyGrowth q h₁ → PolyGrowth q h₂ → (∀ g, h₁ g ≤ h₂ g) →
    gaussExpect q h₁ ≤ gaussExpect q h₂
  | 0, _, _, _, _, hle => hle Fin.elim0
  | q + 1, h₁, h₂, hh1, hh2, hle => by
      simp only [gaussExpect]
      exact gaussExpect1D_mono (polyGrowth_impIntegrable_slice hh1)
        (polyGrowth_impIntegrable_slice hh2)
        fun x => gaussExpect_mono (polyGrowth_cons_slice hh1 x) (polyGrowth_cons_slice hh2 x)
          fun v => hle (Fin.cons x v)

lemma abs_gaussExpect_le {q : ℕ} {h : (Fin q → ℝ) → ℝ} (hh : PolyGrowth q h) :
    |gaussExpect q h| ≤ gaussExpect q (fun g => |h g|) := by
  rw [abs_le]
  constructor
  · have h1 := gaussExpect_mono (polyGrowth_neg (polyGrowth_abs hh)) hh (fun g => neg_abs_le (h g))
    have h2 : gaussExpect q (fun g => -|h g|) = -gaussExpect q (fun g => |h g|) := by
      have := gaussExpect_const_mul (-1) (polyGrowth_abs hh)
      simpa using this
    linarith
  · exact gaussExpect_mono hh (polyGrowth_abs hh) (fun g => le_abs_self (h g))

lemma polyGrowth_sum {q : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin q → ℝ) → ℝ)
    (hf : ∀ i ∈ s, PolyGrowth q (f i)) : PolyGrowth q (fun g => ∑ i ∈ s, f i g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polyGrowth_const (q := q) 0
  | insert a s ha ih =>
    have hfa : PolyGrowth q (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : PolyGrowth q (fun g => ∑ i ∈ s, f i g) :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hrew : (fun g => ∑ i ∈ insert a s, f i g) = fun g => f a g + ∑ i ∈ s, f i g := by
      ext g; exact Finset.sum_insert ha
    rw [hrew]
    exact polyGrowth_add hfa hfs

lemma gaussExpect_sum {q : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin q → ℝ) → ℝ)
    (hf : ∀ i ∈ s, PolyGrowth q (f i)) :
    gaussExpect q (fun g => ∑ i ∈ s, f i g) = ∑ i ∈ s, gaussExpect q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gaussExpect_const]
  | insert a s ha ih =>
    have hfa : PolyGrowth q (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : PolyGrowth q (fun g => ∑ i ∈ s, f i g) :=
      polyGrowth_sum s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hrew : ∀ g, ∑ i ∈ insert a s, f i g = f a g + ∑ i ∈ s, f i g :=
      fun g => Finset.sum_insert ha
    rw [gaussExpect_congr hrew, gaussExpect_add hfa hfs, Finset.sum_insert ha,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Factoring an independent first coordinate out of `gaussExpect (q + 1)`. -/
lemma gaussExpect_mul_first {q : ℕ} {f : ℝ → ℝ} {h : (Fin q → ℝ) → ℝ}
    (hf : PolyGrowth 1 (fun v => f (v 0))) (hh : PolyGrowth q h) :
    gaussExpect (q + 1) (fun g => f (g 0) * h (Fin.tail g)) = gaussExpect1D f * gaussExpect q h :=
      by
  simp only [gaussExpect, Fin.cons_zero, Fin.tail_cons]
  have hinner : ∀ x : ℝ, gaussExpect q (fun v => f x * h v) = f x * gaussExpect q h :=
    fun x => gaussExpect_const_mul (f x) hh
  rw [gaussExpect1D_congr hinner]
  rcases hf with ⟨hfc, C, hC, m, hbd⟩
  have hf1 : Continuous f := hfc.comp (continuous_pi fun _ => continuous_id)
  have hf_imp : ImpIntegrable (fun x => f x * gaussPdf x) :=
    impIntegrable_poly_gaussPdf hf1 hC (m := m) fun x => by
      have := hbd (fun _ => x); simpa using this
  have hrew : (fun x => f x * gaussExpect q h) = fun x => gaussExpect q h * f x := by ext x; ring
  rw [hrew, gaussExpect1D_const_mul (gaussExpect q h) hf_imp]; ring

/-- Expectation of a function depending only on the first coordinate `g 0`. -/
lemma gaussExpect_only_first {q : ℕ} {f : ℝ → ℝ}
    (hf : PolyGrowth 1 (fun v => f (v 0))) :
    gaussExpect (q + 1) (fun g => f (g 0)) = gaussExpect1D f := by
  have h := gaussExpect_mul_first (q := q) (h := fun _ => 1) hf (polyGrowth_const 1)
  simpa [gaussExpect_const] using h

/-! #### Coordinate Negations, Swaps, Givens Rotations, and Full `O(q)` Invariance -/

lemma gaussExpect_neg_coord : ∀ {q : ℕ} (i : Fin q) {h : (Fin q → ℝ) → ℝ},
    PolyGrowth q h → gaussExpect q (fun g => h (Function.update g i (-g i))) = gaussExpect q h
  | 0, i, _, _ => Fin.elim0 i
  | q + 1, i, h, hh => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [gaussExpect]
        have hrew : ∀ x : ℝ,
            gaussExpect q (fun v =>
              h (Function.update (Fin.cons x v : Fin (q + 1) →
              ℝ) 0 (-((Fin.cons x v : Fin (q + 1) → ℝ) 0)))) =
            gaussExpect q (fun v => h (Fin.cons (-x) v)) := fun x =>
          gaussExpect_congr fun v => by
            congr 1; ext k
            refine Fin.cases ?_ (fun l => ?_) k
            · simp [Fin.cons_zero]
            · simp [Fin.cons_succ]
        rw [gaussExpect1D_congr hrew]
        exact gaussExpect1D_neg_arg (f := fun x => gaussExpect q (fun v => h (Fin.cons x v)))
          (polyGrowth_impIntegrable_slice hh)
      · simp only [gaussExpect]
        refine gaussExpect1D_congr fun x => ?_
        have hrew : ∀ v : Fin q → ℝ,
            h (Function.update (Fin.cons x v : Fin (q + 1) →
              ℝ) j.succ (-((Fin.cons x v : Fin (q + 1) → ℝ) j.succ))) =
              h (Fin.cons x (Function.update v j (-v j))) := fun v => by
          congr 1; ext k
          refine Fin.cases ?_ (fun l => ?_) k
          · simp [Function.update, Fin.cons_zero, (Fin.succ_ne_zero j).symm]
          · simp only [Fin.cons_succ]
            by_cases hlj : l = j
            · subst hlj; simp
            · have hne : l.succ ≠ j.succ := fun heq => hlj (Fin.succ_inj.mp heq)
              simp [Function.update, hlj, hne, Fin.cons_succ]
        rw [gaussExpect_congr hrew]
        exact gaussExpect_neg_coord j (polyGrowth_cons_slice hh x)

lemma polyGrowth_two_slice {q : ℕ} {h : (Fin (q + 2) → ℝ) → ℝ} (hh : PolyGrowth (q + 2) h) :
    Continuous (fun p : ℝ × ℝ => gaussExpect q (fun v => h (Fin.cons p.1 (Fin.cons p.2 v)))) ∧
    ∃ C ≥ 0, ∃ m : ℕ, ∀ x y : ℝ,
      |gaussExpect q (fun v => h (Fin.cons x (Fin.cons y v)))| ≤
        C * (1 + |x| ^ m) * (1 + |y| ^ m) := by
  rcases hh with ⟨hc, C, hC, m, hbd⟩
  let H : (ℝ × ℝ) × (Fin q → ℝ) → ℝ := fun p => h (Fin.cons p.1.1 (Fin.cons p.1.2 p.2))
  have hHc : Continuous H := by
    refine hc.comp (continuous_pi fun i => ?_)
    refine Fin.cases (continuous_fst.comp continuous_fst)
      (fun j => Fin.cases (continuous_snd.comp continuous_fst)
        (fun k => (continuous_apply k).comp continuous_snd) j) i
  have hsum_cons2 : ∀ (x y : ℝ) (v : Fin q → ℝ),
      ∑ i : Fin (q + 2), |(Fin.cons x (Fin.cons y v) : Fin (q + 2) → ℝ) i| ^ m =
        |x| ^ m + |y| ^ m + ∑ k : Fin q, |v k| ^ m := fun x y v => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp [Fin.cons_zero, Fin.cons_succ]; ring
  have hH_bd_xy : ∀ (x y : ℝ) (v : Fin q → ℝ),
      |H ((x, y), v)| ≤ (C * (1 + |x| ^ m) * (1 + |y| ^ m)) * (1 + ∑ k : Fin q, |v k| ^ m) := by
    intro x y v
    dsimp only [H]
    have h0 := hbd (Fin.cons x (Fin.cons y v))
    rw [hsum_cons2] at h0
    have hnn : 0 ≤ ∑ k : Fin q, |v k| ^ m :=
      Finset.sum_nonneg fun k _ => pow_nonneg (abs_nonneg _) m
    have h1 : 1 + (|x| ^ m + |y| ^ m + ∑ k : Fin q, |v k| ^ m) ≤
        (1 + |x| ^ m) * (1 + |y| ^ m) * (1 + ∑ k : Fin q, |v k| ^ m) := by
      have hx := pow_nonneg (abs_nonneg x) m
      have hy := pow_nonneg (abs_nonneg y) m
      have hxy : 1 + |x| ^ m + |y| ^ m ≤ (1 + |x| ^ m) * (1 + |y| ^ m) := by nlinarith
      nlinarith
    calc |h (Fin.cons x (Fin.cons y v))| ≤
      C * (1 + (|x| ^ m + |y| ^ m + ∑ k : Fin q, |v k| ^ m)) := h0
      _ ≤ C * ((1 + |x| ^ m) * (1 + |y| ^ m) * (1 + ∑ k : Fin q, |v k| ^ m)) :=
          mul_le_mul_of_nonneg_left h1 hC
      _ = C * (1 + |x| ^ m) * (1 + |y| ^ m) * (1 + ∑ k : Fin q, |v k| ^ m) := by ring
  have hHloc : ∀ p₀ : ℝ × ℝ, ∃ W ∈ 𝓝 p₀, ∃ D ≥ 0, ∃ k : ℕ,
      ∀ p ∈ W, ∀ v : Fin q → ℝ, |H (p, v)| ≤ D * (1 + ∑ j : Fin q, |v j| ^ k) := by
    intro ⟨x₀, y₀⟩
    refine ⟨Set.Ioo (x₀ - 1) (x₀ + 1) ×ˢ Set.Ioo (y₀ - 1) (y₀ + 1),
      prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)) (Ioo_mem_nhds (by linarith) (by
        linarith)),
      C * (1 + (|x₀| + 1) ^ m) * (1 + (|y₀| + 1) ^ m), by positivity, m, fun ⟨x, y⟩ ⟨hx, hy⟩ v =>
        ?_⟩
    have hx_pow : |x| ^ m ≤ (|x₀| + 1) ^ m := pow_le_pow_left₀ (abs_nonneg x)
      (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, neg_abs_le x₀, le_abs_self x₀]) m
    have hy_pow : |y| ^ m ≤ (|y₀| + 1) ^ m := pow_le_pow_left₀ (abs_nonneg y)
      (by rw [abs_le]; constructor <;> linarith [hy.1, hy.2, neg_abs_le y₀, le_abs_self y₀]) m
    have hnn : 0 ≤ 1 + ∑ k : Fin q, |v k| ^ m := by
      have h0 : 0 ≤ ∑ k : Fin q, |v k| ^ m :=
        Finset.sum_nonneg fun k _ => pow_nonneg (abs_nonneg (v k)) m
      linarith
    calc |H ((x, y), v)| ≤ (C * (1 + |x| ^ m) * (1 + |y| ^ m)) * (1 + ∑ k : Fin q, |v k| ^ m) :=
      hH_bd_xy x y v
      _ ≤ (C * (1 + (|x₀| + 1) ^ m) * (1 + (|y₀| + 1) ^ m)) * (1 + ∑ k : Fin q, |v k| ^ m) := by
          have h1 : (1 + |x| ^ m) * (1 + |y| ^ m) ≤ (1 + (|x₀| + 1) ^ m) * (1 + (|y₀| + 1) ^ m) :=
            mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
          have h2 : C * (1 + |x| ^ m) * (1 + |y| ^ m) ≤
            C * (1 + (|x₀| + 1) ^ m) * (1 + (|y₀| + 1) ^ m) := by
            have := mul_le_mul_of_nonneg_left h1 hC; linarith
          exact mul_le_mul_of_nonneg_right h2 hnn
  obtain ⟨hcont, hbound⟩ := gaussExpect_param_continuous_and_bound q hHc hHloc
  refine ⟨hcont, C * (1 + gaussAbsMoment m) ^ q, by positivity [gaussAbsMoment_nonneg m], m,
    fun x y => ?_⟩
  exact (hbound (a := (x, y)) (by positivity) (hH_bd_xy x y)).trans_eq (by ring)

lemma gaussExpect_swap_zero_one {q : ℕ} {h : (Fin (q + 2) → ℝ) → ℝ} (hh : PolyGrowth (q + 2) h) :
    gaussExpect (q + 2) (fun g => h (g ∘ Equiv.swap (0 : Fin (q + 2)) 1)) =
      gaussExpect (q + 2) h := by
  obtain ⟨hFc, C, hC, m, hFbd⟩ := polyGrowth_two_slice hh
  have hmatch : ∀ x y : ℝ,
      gaussExpect q (fun v => h ((Fin.cons x (Fin.cons y v)) ∘ Equiv.swap (0 : Fin (q + 2)) 1)) =
        gaussExpect q (fun v => h (Fin.cons y (Fin.cons x v))) := fun x y =>
    gaussExpect_congr fun v => by
      congr 1; ext k
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) k
      · simp [Function.comp, Equiv.swap_apply_left]
      · simp [Function.comp, Equiv.swap_apply_right]
      · have h0 : l.succ.succ ≠ (0 : Fin (q + 2)) := Fin.succ_ne_zero _
        have h1 : l.succ.succ ≠ (1 : Fin (q + 2)) := fun heq => by
          have := congrArg Fin.val heq; simp at this
        simp [Function.comp, Equiv.swap_apply_of_ne_of_ne h0 h1]
  simp only [gaussExpect]
  rw [gaussExpect1D_congr fun x => gaussExpect1D_congr fun y => hmatch x y]
  have hsw :=
    gaussExpect1D_swap_of_poly (H :=
    fun p => gaussExpect q (fun v => h (Fin.cons p.2 (Fin.cons p.1 v))))
    (hFc.comp continuous_swap) hC (fun x y => (hFbd y x).trans_eq (by ring))
  exact hsw

lemma polyGrowth_comp_perm {q : ℕ} (σ : Equiv.Perm (Fin q)) {h : (Fin q → ℝ) →
  ℝ} (hh : PolyGrowth q h) :
    PolyGrowth q (fun g => h (g ∘ σ)) := by
  rcases hh with ⟨hc, C, hC, m, hbd⟩
  refine ⟨hc.comp (continuous_pi fun i => continuous_apply (σ i)), C, hC, m, fun g => ?_⟩
  have h0 := hbd (g ∘ σ)
  have hsum : ∑ i : Fin q, |(g ∘ σ) i| ^ m = ∑ i : Fin q, |g i| ^ m :=
    Equiv.sum_comp σ (fun i => |g i| ^ m)
  rwa [hsum] at h0

lemma gaussExpect_swap_zero : ∀ {q : ℕ} (j : Fin (q + 1)) {h : (Fin (q + 1) → ℝ) → ℝ},
    PolyGrowth (q + 1) h →
    gaussExpect (q + 1) (fun g => h (g ∘ Equiv.swap 0 j)) = gaussExpect (q + 1) h := by
  intro q
  induction q with
  | zero =>
    intro j h _
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    exact gaussExpect_congr fun g => by simp
  | succ q ih =>
    intro j h hh
    refine Fin.cases ?_ (fun j' => ?_) j
    · exact gaussExpect_congr fun g => by simp
    · refine Fin.cases ?_ (fun k => ?_) j'
      · exact gaussExpect_swap_zero_one hh
      · set j0 : Fin (q + 2) := k.succ.succ
        have h01 : (0 : Fin (q + 2)) ≠ 1 := Fin.ne_of_val_ne (by simp)
        have hj0_ne0 : j0 ≠ 0 := Fin.succ_ne_zero _
        have hj0_ne1 : j0 ≠ 1 := fun heq => by have := congrArg Fin.val heq; simp [j0] at this
        have hcomp : ∀ g : Fin (q + 2) → ℝ,
            g ∘ Equiv.swap 0 j0 =
              ((g ∘ Equiv.swap 0 1) ∘ Equiv.swap 1 j0) ∘ Equiv.swap 0 1 := fun g => by
          ext i; simp only [Function.comp_apply]
          by_cases h0 : i = 0
          · subst h0
            simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hj0_ne0 hj0_ne1]
          · by_cases h1 : i = 1
            · subst h1
              rw [Equiv.swap_apply_of_ne_of_ne h01.symm hj0_ne1.symm, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne h01 hj0_ne0.symm, Equiv.swap_apply_left]
            · by_cases hj : i = j0
              · subst hj
                simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hj0_ne0 hj0_ne1]
              · simp [Equiv.swap_apply_of_ne_of_ne h0 hj, Equiv.swap_apply_of_ne_of_ne h0 h1,
                  Equiv.swap_apply_of_ne_of_ne h1 hj]
        have h1 : PolyGrowth (q + 2) (fun g => h ((g ∘ Equiv.swap 1 j0) ∘ Equiv.swap 0 1)) :=
          polyGrowth_comp_perm (Equiv.swap 1 j0) (polyGrowth_comp_perm (Equiv.swap 0 1) hh)
        have h2 : PolyGrowth (q + 2) (fun g => h (g ∘ Equiv.swap 0 1)) :=
          polyGrowth_comp_perm (Equiv.swap 0 1) hh
        calc gaussExpect (q + 2) (fun g => h (g ∘ Equiv.swap 0 j0))
            = gaussExpect (q + 2) (fun g =>
              h (((g ∘ Equiv.swap 0 1) ∘ Equiv.swap 1 j0) ∘ Equiv.swap 0 1)) :=
              gaussExpect_congr fun g => by rw [hcomp g]
          _ = gaussExpect (q + 2) (fun g => h ((g ∘ Equiv.swap 1 j0) ∘ Equiv.swap 0 1)) :=
              gaussExpect_swap_zero_one (h :=
                fun g => h ((g ∘ Equiv.swap 1 j0) ∘ Equiv.swap 0 1)) h1
          _ = gaussExpect (q + 2) (fun g => h (g ∘ Equiv.swap 0 1)) := by
              change gaussExpect1D (fun x =>
                gaussExpect (q + 1) (fun v =>
                h (((Fin.cons x v) ∘ Equiv.swap 1 j0) ∘ Equiv.swap 0 1))) =
                gaussExpect1D (fun x =>
                  gaussExpect (q + 1) (fun v => h ((Fin.cons x v) ∘ Equiv.swap 0 1)))
              refine gaussExpect1D_congr fun x => ?_
              have htail : ∀ v : Fin (q + 1) → ℝ,
                  (Fin.cons x v) ∘ Equiv.swap 1 j0 = Fin.cons x (v ∘ Equiv.swap 0 k.succ) :=
                    fun v => by
                ext i
                refine Fin.cases ?_ (fun l => ?_) i
                · simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h01 hj0_ne0.symm]
                · simp only [Function.comp_apply, Fin.cons_succ]
                  by_cases hl0 : l = 0
                  · subst hl0; simp [j0, Equiv.swap_apply_left]
                  · by_cases hlk : l = k.succ
                    · subst hlk; simp [j0, Equiv.swap_apply_right]
                    · have hne1 : l.succ ≠ (1 : Fin (q + 2)) := fun heq => hl0 (Fin.succ_inj.mp heq)
                      have hnej : l.succ ≠ j0 := fun heq => hlk (Fin.succ_inj.mp heq)
                      simp [Equiv.swap_apply_of_ne_of_ne hne1 hnej,
                        Equiv.swap_apply_of_ne_of_ne hl0 hlk]
              have hrew : ∀ v : Fin (q + 1) → ℝ,
                  h (((Fin.cons x v) ∘ Equiv.swap 1 j0) ∘ Equiv.swap 0 1) =
                    h ((Fin.cons x (v ∘ Equiv.swap 0 k.succ)) ∘ Equiv.swap 0 1) :=
                      fun v => by rw [htail v]
              rw [gaussExpect_congr hrew]
              exact ih k.succ (h :=
                fun v => h ((Fin.cons x v) ∘ Equiv.swap 0 1)) (polyGrowth_cons_slice h2 x)
          _ = gaussExpect (q + 2) h := gaussExpect_swap_zero_one hh

lemma gaussExpect_swap {q : ℕ} (i j : Fin q) {h : (Fin q → ℝ) → ℝ} (hh : PolyGrowth q h) :
    gaussExpect q (fun g => h (g ∘ Equiv.swap i j)) = gaussExpect q h := by
  cases q with
  | zero => exact Fin.elim0 i
  | succ q =>
    by_cases hij : i = j
    · subst hij; exact gaussExpect_congr fun g => by simp
    by_cases hi0 : i = 0
    · subst hi0; exact gaussExpect_swap_zero j hh
    by_cases hj0 : j = 0
    · subst hj0; rw [Equiv.swap_comm]; exact gaussExpect_swap_zero i hh
    have hcomp : ∀ g : Fin (q + 1) → ℝ,
        g ∘ Equiv.swap i j = ((g ∘ Equiv.swap 0 i) ∘ Equiv.swap 0 j) ∘ Equiv.swap 0 i := fun g => by
      ext k; simp only [Function.comp_apply]
      by_cases hk0 : k = 0
      · subst hk0
        rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hi0) (Ne.symm hj0), Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hi0 hij, Equiv.swap_apply_right]
      · by_cases hki : k = i
        · subst hki; simp [Equiv.swap_apply_right, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hj0 (Ne.symm hij)]
        · by_cases hkj : k = j
          · subst hkj; simp [Equiv.swap_apply_right, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne hj0 (Ne.symm hij)]
          · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, Equiv.swap_apply_of_ne_of_ne hk0 hki,
              Equiv.swap_apply_of_ne_of_ne hk0 hkj]
    have h1 : PolyGrowth (q + 1) (fun g => h ((g ∘ Equiv.swap 0 j) ∘ Equiv.swap 0 i)) :=
      polyGrowth_comp_perm (Equiv.swap 0 j) (polyGrowth_comp_perm (Equiv.swap 0 i) hh)
    have h2 : PolyGrowth (q + 1) (fun g => h (g ∘ Equiv.swap 0 i)) :=
      polyGrowth_comp_perm (Equiv.swap 0 i) hh
    calc gaussExpect (q + 1) (fun g => h (g ∘ Equiv.swap i j))
        = gaussExpect (q + 1) (fun g =>
          h (((g ∘ Equiv.swap 0 i) ∘ Equiv.swap 0 j) ∘ Equiv.swap 0 i)) :=
          gaussExpect_congr fun g => by rw [hcomp g]
      _ = gaussExpect (q + 1) (fun g => h ((g ∘ Equiv.swap 0 j) ∘ Equiv.swap 0 i)) :=
          gaussExpect_swap_zero i (h := fun g => h ((g ∘ Equiv.swap 0 j) ∘ Equiv.swap 0 i)) h1
      _ = gaussExpect (q + 1) (fun g => h (g ∘ Equiv.swap 0 i)) :=
          gaussExpect_swap_zero j (h := fun g => h (g ∘ Equiv.swap 0 i)) h2
      _ = gaussExpect (q + 1) h := gaussExpect_swap_zero i hh

/-- 2D Givens rotation matrix in the `(i, j)` plane (`i ≠ j`) with `c^2 + s^2 = 1`. -/
def givensMat {q : ℕ} (i j : Fin q) (c s : ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  fun r col =>
    if r = i then
      if col = i then c else if col = j then -s else 0
    else if r = j then
      if col = i then s else if col = j then c else 0
    else if r = col then 1 else 0


end GaussianExpectation
end SolveAll.SmallSNRMonotonicity

end

end Papers.small_snr_monotonicity
