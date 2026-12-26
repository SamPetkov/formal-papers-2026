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
public import Papers.borsuk_d6_d8.MainTheorems
public import Papers.borsuk_d6_d8.JungContact

/-!
# Upper-cap exclusion on a radius interval

This is the regime-dependent proposition in Section 7. The trace bound uses the
left endpoint. The lower bound on the contact term and the estimate on the sum
of radial deficits use the right endpoint. No limit at either endpoint is needed.
-/

namespace Papers.borsuk_d6_d8

@[expose] public section

namespace BorsukCov

noncomputable section

open Finset BigOperators

/-- At every radius in the specified closed interval, the scalar gap bounds all
squared distances between admissible points of the upper cap. -/
theorem regime_cap_diam_sq_le {d m : ℕ} {r r_lo R xm eps : ℝ}
    (cs : ContactSystem d m r)
    (i0 : Fin m) (k0 : Fin d)
    (hr_lo : 0 < r_lo) (hr_ge : r_lo ≤ r)
    (hrR : r ≤ R) (hR : 2 * R ^ 2 < 1)
    (hr_jung : r ^ 2 ≤ (d : ℝ) / (2 * ((d : ℝ) + 1)))
    (hxm : 0 ≤ xm)
    (hw1 : (1 : ℝ) / ((d : ℝ) + 1) ≤ cs.w i0)
    (hu1 : ∀ k : Fin d, cs.u i0 k = if k = k0 then r else 0)
    (_heps_nonneg : 0 ≤ eps)
    (x y : Fin d → ℝ)
    (hx_ball : normSq x ≤ r ^ 2) (hy_ball : normSq y ≤ r ^ 2)
    (hxy_diam : normSq (fun k => x k - y k) ≤ 1)
    (hx_u : ∀ i : Fin m, normSq (fun k => x k - cs.u i k) ≤ 1)
    (hy_u : ∀ i : Fin m, normSq (fun k => y k - cs.u i k) ≤ 1)
    (hx_cap : xm ≤ x k0) (hy_cap : xm ≤ y k0)
    (hgap :
      let c_lo : ℝ := 1 / 2 - R ^ 2
      let trD_hi : ℝ := (d : ℝ) / 2 - ((d : ℝ) + 1) * r_lo ^ 2
      let S_hi : ℝ := 2 * R ^ 2 - (1 - eps) / 2 - 2 * xm ^ 2
      (1 / ((d : ℝ) + 1)) * (r_lo * xm + c_lo) ^ 2 >
        (1 / 2 - r_lo ^ 2) * eps / 2 + (max 0 S_hi) ^ 2 / 16 + trD_hi / 4) :
    normSq (fun k => x k - y k) ≤ 1 - eps := by
  by_contra hlt
  push Not at hlt
  set c : ℝ := 1 / 2 - r ^ 2
  set dx : ℝ := r ^ 2 - normSq x
  set dy : ℝ := r ^ 2 - normSq y
  set hx : ℝ := c + dx / 2
  set hy : ℝ := c + dy / 2
  have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hr_pos : 0 ≤ r := le_trans (le_of_lt hr_lo) hr_ge
  have hr_sq : r_lo ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (le_of_lt hr_lo) hr_ge 2
  have hrR_sq : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr_pos hrR 2
  have hc_floor : 0 < 1 / 2 - R ^ 2 := by linarith only [hR]
  have hc_lo : 1 / 2 - R ^ 2 ≤ c := sub_le_sub_left hrR_sq _
  have hc_hi : c ≤ 1 / 2 - r_lo ^ 2 := sub_le_sub_left hr_sq _
  have hdx_nonneg : 0 ≤ dx := sub_nonneg.mpr hx_ball
  have hdy_nonneg : 0 ≤ dy := sub_nonneg.mpr hy_ball
  -- Nonnegativity of every summand in Q:
  have hterm_x : ∀ i : Fin m, 0 ≤ dot (cs.u i) x + hx := by
    intro i
    have h := hx_u i
    rw [normSq_sub, cs.hu_norm i, dot_comm x (cs.u i)] at h
    simp only [hx, c, dx]
    linarith only [h]
  have hterm_y : ∀ i : Fin m, 0 ≤ dot (cs.u i) y + hy := by
    intro i
    have h := hy_u i
    rw [normSq_sub, cs.hu_norm i, dot_comm y (cs.u i)] at h
    simp only [hy, c, dy]
    linarith only [h]
  -- Lower bound on Q from distinguished contact i0:
  set Q : ℝ := ∑ i : Fin m, cs.w i * (dot (cs.u i) x + hx) * (dot (cs.u i) y + hy)
  have hQ_ge_i0 : cs.w i0 * (dot (cs.u i0) x + hx) * (dot (cs.u i0) y + hy) ≤ Q :=
    Finset.single_le_sum (f := fun i => cs.w i * (dot (cs.u i) x + hx) * (dot (cs.u i) y + hy))
      (fun i _ => mul_nonneg (mul_nonneg (cs.hw_nonneg i) (hterm_x i)) (hterm_y i))
      (Finset.mem_univ i0)
  have hdot_i0_x : dot (cs.u i0) x = r * x k0 := by
    simp only [dot, hu1]
    have h : ∀ k : Fin d, (if k = k0 then r else 0) * x k = if k = k0 then r * x k0 else 0 := by
      intro k; split_ifs with hk <;> subst_vars <;> ring
    simp_rw [h]; rw [Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]
  have hdot_i0_y : dot (cs.u i0) y = r * y k0 := by
    simp only [dot, hu1]
    have h : ∀ k : Fin d, (if k = k0 then r else 0) * y k = if k = k0 then r * y k0 else 0 := by
      intro k; split_ifs with hk <;> subst_vars <;> ring
    simp_rw [h]; rw [Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]
  have hfx : r_lo * xm + (1 / 2 - R ^ 2) ≤ dot (cs.u i0) x + hx := by
    have hmul_x : r_lo * xm ≤ r * x k0 := mul_le_mul hr_ge hx_cap hxm hr_pos
    rw [hdot_i0_x]
    exact add_le_add hmul_x
      (hc_lo.trans (le_add_of_nonneg_right (div_nonneg hdx_nonneg zero_le_two)))
  have hfy : r_lo * xm + (1 / 2 - R ^ 2) ≤ dot (cs.u i0) y + hy := by
    have hmul_y : r_lo * xm ≤ r * y k0 := mul_le_mul hr_ge hy_cap hxm hr_pos
    rw [hdot_i0_y]
    exact add_le_add hmul_y
      (hc_lo.trans (le_add_of_nonneg_right (div_nonneg hdy_nonneg zero_le_two)))
  have hpos_f : 0 ≤ r_lo * xm + (1 / 2 - R ^ 2) :=
    add_nonneg (mul_nonneg hr_lo.le hxm) hc_floor.le
  have hQ_lo : (1 / ((d : ℝ) + 1)) * (r_lo * xm + (1 / 2 - R ^ 2)) ^ 2 ≤ Q := by
    have hprod : (r_lo * xm + (1 / 2 - R ^ 2)) ^ 2 ≤
        (dot (cs.u i0) x + hx) * (dot (cs.u i0) y + hy) := by
      rw [sq]; exact mul_le_mul hfx hfy hpos_f (by linarith)
    calc (1 / ((d : ℝ) + 1)) * (r_lo * xm + (1 / 2 - R ^ 2)) ^ 2
        ≤ cs.w i0 * ((dot (cs.u i0) x + hx) * (dot (cs.u i0) y + hy)) :=
          mul_le_mul hw1 hprod (sq_nonneg _) (cs.hw_nonneg i0)
      _ = cs.w i0 * (dot (cs.u i0) x + hx) * (dot (cs.u i0) y + hy) := by ring
      _ ≤ Q := hQ_ge_i0
  -- Upper bound on Q via weighted_product_identity + trace bound + parallelogram:
  have hQ_id := weighted_product_identity cs x y
  have hnegD : -resForm cs x y ≤ ((d : ℝ) / 2 - ((d : ℝ) + 1) * r_lo ^ 2) / 4 := by
    have h1 := neg_resForm_le cs x y
    have h2 := covariance_trace_bound cs (fun k => x k - y k)
    have htr_nonneg : 0 ≤ (d : ℝ) / 2 - ((d : ℝ) + 1) * r ^ 2 := by
      have : ((d : ℝ) + 1) * r ^ 2 ≤ (d : ℝ) / 2 := by
        have := mul_le_mul_of_nonneg_left hr_jung (le_of_lt hd_pos)
        have hsimp : ((d : ℝ) + 1) * ((d : ℝ) / (2 * ((d : ℝ) + 1))) = (d : ℝ) / 2 := by
          field_simp
        linarith
      linarith
    have htr_le : (d : ℝ) / 2 - ((d : ℝ) + 1) * r ^ 2 ≤ (d : ℝ) / 2 - ((d : ℝ) + 1) * r_lo ^ 2 := by
      have hmul : ((d : ℝ) + 1) * r_lo ^ 2 ≤ ((d : ℝ) + 1) * r ^ 2 :=
        mul_le_mul_of_nonneg_left hr_sq (le_of_lt hd_pos)
      linarith
    have h3 : resForm cs (fun k => x k - y k) (fun k => x k - y k) ≤
        (d : ℝ) / 2 - ((d : ℝ) + 1) * r_lo ^ 2 := by
      calc resForm cs (fun k => x k - y k) (fun k => x k - y k)
          ≤ ((d : ℝ) / 2 - ((d : ℝ) + 1) * r ^ 2) * normSq (fun k => x k - y k) := h2
        _ ≤ ((d : ℝ) / 2 - ((d : ℝ) + 1) * r ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left hxy_diam htr_nonneg
        _ ≤ (d : ℝ) / 2 - ((d : ℝ) + 1) * r_lo ^ 2 := by linarith
    linarith
  have hadd_sq : (2 * xm) ^ 2 ≤ normSq (fun k => x k + y k) := by
    have hsingle : (x k0 + y k0) ^ 2 ≤ normSq (fun k => x k + y k) :=
      Finset.single_le_sum (f := fun k => (x k + y k) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ k0)
    have h2 : (2 * xm) ^ 2 ≤ (x k0 + y k0) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith
  have hdxdy_sum : dx + dy ≤ 2 * R ^ 2 - (1 - eps) / 2 - 2 * xm ^ 2 := by
    have hp := parallelogram x y
    have h4xm : 4 * xm ^ 2 ≤ normSq (fun k => x k + y k) := by
      have : (2 * xm) ^ 2 = 4 * xm ^ 2 := by ring
      linarith
    simp only [dx, dy]
    linarith only [hrR_sq, hp, h4xm, hlt]
  have hdxdy_prod : dx * dy / 4 ≤
      (max 0 (2 * R ^ 2 - (1 - eps) / 2 - 2 * xm ^ 2)) ^ 2 / 16 := by
    have hsq_id : (dx + dy) ^ 2 - 4 * (dx * dy) = (dx - dy) ^ 2 := by ring
    have hamgm : 4 * (dx * dy) ≤ (dx + dy) ^ 2 := by linarith [sq_nonneg (dx - dy)]
    have hsum_le : dx + dy ≤ max 0 (2 * R ^ 2 - (1 - eps) / 2 - 2 * xm ^ 2) :=
      hdxdy_sum.trans (le_max_right _ _)
    have hsq : (dx + dy) ^ 2 ≤ (max 0 (2 * R ^ 2 - (1 - eps) / 2 - 2 * xm ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hsum_le 2
    linarith
  have hc_term : c * (1 - normSq (fun k => x k - y k)) / 2 ≤ (1 / 2 - r_lo ^ 2) * eps / 2 := by
    have h1 : 0 ≤ 1 - normSq (fun k => x k - y k) := by linarith
    have h2 : 1 - normSq (fun k => x k - y k) ≤ eps := by linarith
    have h3 : 0 ≤ c := hc_floor.le.trans hc_lo
    have h4 : 0 ≤ 1 / 2 - r_lo ^ 2 := le_trans h3 hc_hi
    have hmul : c * (1 - normSq (fun k => x k - y k)) ≤ (1 / 2 - r_lo ^ 2) * eps :=
      mul_le_mul hc_hi h2 h1 h4
    linarith
  have hQ_eq : Q = c * (1 - normSq (fun k => x k - y k)) / 2 + dx * dy / 4 - resForm cs x y := hQ_id
  dsimp only at hgap
  linarith only [hQ_lo, hQ_eq, hnegD, hdxdy_prod, hc_term, hgap]

end

end BorsukCov

end

end Papers.borsuk_d6_d8
