module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Non-Frobenius Schatten-p Triangle Constants for the Arithmetic Symmetric
Modulus: Universal Upper Bounds, Fixed-Dimension All-p Lower Bounds, Parity Monotonicity, and a
Rank-One Pitchfork Bifurcation at Dimension Three",
Hexagon 2612.01739v1 (2026), https://hexagonmath.org/2612.01739v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/mi09-schatten-p-triangle-lean/tree/2ca647b91a4c42ac19665d06b14e366490ddf1fd
-/

public import Papers.mi09_schatten_p_triangle.PitchforkThreshold

/-!
# Dimension-3 Pitchfork Bifurcation: Third Derivative, Uniqueness, and p = 5/4 Witness
-/

namespace Papers.mi09_schatten_p_triangle

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix Real

namespace MI09.Lower


section PitchforkBifurcation

/-! ### Exact Third Derivative `H'''(p) < 0` on `[1, 2]` (Rolle Uniqueness of `p_*`) -/

private noncomputable def H_exp (p : ℝ) : ℝ :=
  let L := Real.log 2
  (8 * p - 16) * Real.exp (-2 * L / p) +
  8 * p * Real.exp (-L / p) -
  (2 * p - 1) * Real.exp (L * p) -
  4 * Real.exp (L * (p - 2 / p)) +
  4 * Real.exp (L * (p - 1 / p)) - 2 * p

private noncomputable def H1_exp (p : ℝ) : ℝ :=
  let L := Real.log 2
  8 * (2 * L * (p - 2) + p ^ 2) / p ^ 2 * Real.exp (-2 * L / p) +
  8 * (L + p) / p * Real.exp (-L / p) +
  (-2 * L * p + L - 2) * Real.exp (L * p) -
  4 * L * (p ^ 2 + 2) / p ^ 2 * Real.exp (L * (p - 2 / p)) +
  4 * L * (p ^ 2 + 1) / p ^ 2 * Real.exp (L * (p - 1 / p)) - 2

private noncomputable def H2_exp (p : ℝ) : ℝ :=
  let L := Real.log 2
  32 * L * (p ^ 2 + (L - p) * (p - 2)) / p ^ 4 * Real.exp (-2 * L / p) +
  8 * L ^ 2 / p ^ 3 * Real.exp (-L / p) +
  L * (-2 * L * p + L - 4) * Real.exp (L * p) -
  4 * L * (L * (p ^ 2 + 2) ^ 2 - 4 * p) / p ^ 4 * Real.exp (L * (p - 2 / p)) +
  4 * L * (L * (p ^ 2 + 1) ^ 2 - 2 * p) / p ^ 4 * Real.exp (L * (p - 1 / p))

private noncomputable def H3_exp (p : ℝ) : ℝ :=
  let L := Real.log 2
  32 * L * (2 * L ^ 2 * p - 4 * L ^ 2 - 3 * L * p ^ 2 + 12 * L * p - 6 * p ^ 2) / p ^ 6 * Real.exp
  (-2 * L / p) +
  8 * L ^ 2 * (L - 3 * p) / p ^ 5 * Real.exp (-L / p) +
  L ^ 2 * (-2 * L * p + L - 6) * Real.exp (L * p) -
  4 * L * (L ^ 2 * (p ^ 2 + 2) ^ 3 - 12 * L * p * (p ^ 2 + 2) + 12 * p ^ 2) / p ^ 6 * Real.exp (L *
  (p - 2 / p)) +
  4 * L * (L ^ 2 * (p ^ 2 + 1) ^ 3 - 6 * L * p * (p ^ 2 + 1) + 6 * p ^ 2) / p ^ 6 * Real.exp (L * (p
  - 1 / p))

private lemma H_pitchfork_eq_H_exp (p : ℝ) : HPitchfork p = H_exp p := by
  unfold HPitchfork H_exp
  simp only [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 : Real.log 2 * (-2 / p) = -2 * Real.log 2 / p := by ring
  have h2 : Real.log 2 * (-1 / p) = -Real.log 2 / p := by ring
  rw [h1, h2]; ring

/-- Helper: derivative of `c / p^k * exp(g p)` when `p ≠ 0`. -/
private lemma hasDerivAt_neg_c_div {c p : ℝ} (hp : p ≠ 0) :
    HasDerivAt (fun x => -c / x) (c / p ^ 2) p := by
  have h1 : HasDerivAt (fun x => x⁻¹) (-(p ^ 2)⁻¹) p := hasDerivAt_inv hp
  have h2 := h1.const_mul (-c)
  have heq : (fun x => -c / x) = fun x => -c * x⁻¹ := by funext x; ring
  rw [heq]
  convert h2 using 1
  field_simp [hp]

private lemma hasDerivAt_sub_c_div {c L p : ℝ} (hp : p ≠ 0) :
    HasDerivAt (fun x => L * (x - c / x)) (L * (1 + c / p ^ 2)) p := by
  have h1 : HasDerivAt (fun x => x) 1 p := hasDerivAt_id p
  have h2 : HasDerivAt (fun x => c * x⁻¹) (c * -(p ^ 2)⁻¹) p := (hasDerivAt_inv hp).const_mul c
  have h3 := (h1.sub h2).const_mul L
  have heq : (fun x => L * (x - c / x)) = fun x => L * (x - c * x⁻¹) := by funext x; ring
  rw [heq]
  convert h3 using 1
  field_simp [hp]; ring

private lemma hasDerivAt_H_exp {p : ℝ} (hp : 0 < p) :
    HasDerivAt H_exp (H1_exp p) p := by
  have hpne : p ≠ 0 := hp.ne'
  set L := Real.log 2
  have he1 : HasDerivAt (fun x => Real.exp (-2 * L / x))
      (Real.exp (-2 * L / p) * (2 * L / p ^ 2)) p := by
    have h := (hasDerivAt_neg_c_div (c := 2 * L) hpne).exp
    simpa [neg_mul] using h
  have hd1 : HasDerivAt (fun x => (8 * x - 16) * Real.exp (-2 * L / x))
      (8 * (2 * L * (p - 2) + p ^ 2) / p ^ 2 * Real.exp (-2 * L / p)) p := by
    have ha : HasDerivAt (fun x => 8 * x - 16) 8 p := by
      simpa using ((hasDerivAt_id p).const_mul (8 : ℝ)).sub_const 16
    convert ha.mul he1 using 1; field_simp [hpne]; ring
  have he2 : HasDerivAt (fun x => Real.exp (-L / x))
      (Real.exp (-L / p) * (L / p ^ 2)) p := (hasDerivAt_neg_c_div (c := L) hpne).exp
  have hd2 : HasDerivAt (fun x => 8 * x * Real.exp (-L / x))
      (8 * (L + p) / p * Real.exp (-L / p)) p := by
    have ha : HasDerivAt (fun x => 8 * x) 8 p := by
      simpa using (hasDerivAt_id p).const_mul (8 : ℝ)
    convert ha.mul he2 using 1; field_simp [hpne]; ring
  have he3 : HasDerivAt (fun x => Real.exp (L * x)) (Real.exp (L * p) * L) p := by
    have h : HasDerivAt (fun x => L * x) L p := by simpa using (hasDerivAt_id p).const_mul L
    exact h.exp
  have hd3 : HasDerivAt (fun x => -(2 * x - 1) * Real.exp (L * x))
      ((-2 * L * p + L - 2) * Real.exp (L * p)) p := by
    have ha : HasDerivAt (fun x => -(2 * x - 1)) (-2) p := by
      have h := (((hasDerivAt_id p).const_mul (2 : ℝ)).sub_const 1).fun_neg
      simpa using h
    convert ha.mul he3 using 1; ring
  have he4 : HasDerivAt (fun x => Real.exp (L * (x - 2 / x)))
      (Real.exp (L * (p - 2 / p)) * (L * (1 + 2 / p ^ 2))) p :=
    (hasDerivAt_sub_c_div (c := 2) (L := L) hpne).exp
  have hd4 : HasDerivAt (fun x => 4 * Real.exp (L * (x - 2 / x)))
      (4 * L * (p ^ 2 + 2) / p ^ 2 * Real.exp (L * (p - 2 / p))) p := by
    convert he4.const_mul 4 using 1; field_simp [hpne]
  have he5 : HasDerivAt (fun x => Real.exp (L * (x - 1 / x)))
      (Real.exp (L * (p - 1 / p)) * (L * (1 + 1 / p ^ 2))) p :=
    (hasDerivAt_sub_c_div (c := 1) (L := L) hpne).exp
  have hd5 : HasDerivAt (fun x => 4 * Real.exp (L * (x - 1 / x)))
      (4 * L * (p ^ 2 + 1) / p ^ 2 * Real.exp (L * (p - 1 / p))) p := by
    convert he5.const_mul 4 using 1; field_simp [hpne]
  have hd6 : HasDerivAt (fun x => 2 * x) 2 p := by
    simpa using (hasDerivAt_id p).const_mul (2 : ℝ)
  have htot := ((((hd1.fun_add hd2).fun_add hd3).fun_sub hd4).fun_add hd5).fun_sub hd6
  have hfun : (fun x => (8 * x - 16) * Real.exp (-2 * L / x) +
      8 * x * Real.exp (-L / x) +
      -(2 * x - 1) * Real.exp (L * x) -
      4 * Real.exp (L * (x - 2 / x)) +
      4 * Real.exp (L * (x - 1 / x)) -
      2 * x) = H_exp := by
    funext x; unfold H_exp; ring
  rw [hfun] at htot
  simpa [H1_exp, L] using htot

private lemma hasDerivAt_H1_exp {p : ℝ} (hp : 0 < p) :
    HasDerivAt H1_exp (H2_exp p) p := by
  have hpne : p ≠ 0 := hp.ne'
  set L := Real.log 2
  have he1 : HasDerivAt (fun x => Real.exp (-2 * L / x))
      (Real.exp (-2 * L / p) * (2 * L / p ^ 2)) p := by
    simpa [neg_mul] using (hasDerivAt_neg_c_div (c := 2 * L) hpne).exp
  have hd1 : HasDerivAt (fun x => 8 * (2 * L * (x - 2) + x ^ 2) / x ^ 2 * Real.exp (-2 * L / x))
      (32 * L * (p ^ 2 + (L - p) * (p - 2)) / p ^ 4 * Real.exp (-2 * L / p)) p := by
    have hnum : HasDerivAt (fun x => 8 * (2 * L * (x - 2) + x ^ 2)) (8 * (2 * L + 2 * p)) p := by
      have ha : HasDerivAt (fun x => 2 * L * (x - 2)) (2 * L) p := by
        simpa using ((hasDerivAt_id p).sub_const 2).const_mul (2 * L)
      have hb : HasDerivAt (fun x => x ^ 2) (2 * p) p := by
        simpa using hasDerivAt_pow 2 p
      exact (ha.add hb).const_mul 8
    have hden : HasDerivAt (fun x => x ^ 2) (2 * p) p := by simpa using hasDerivAt_pow 2 p
    have hq := hnum.div hden (pow_ne_zero 2 hpne)
    convert hq.mul he1 using 1
    simp only [Pi.div_apply]; field_simp [hpne]; ring
  have he2 : HasDerivAt (fun x => Real.exp (-L / x))
      (Real.exp (-L / p) * (L / p ^ 2)) p := (hasDerivAt_neg_c_div (c := L) hpne).exp
  have hd2 : HasDerivAt (fun x => 8 * (L + x) / x * Real.exp (-L / x))
      (8 * L ^ 2 / p ^ 3 * Real.exp (-L / p)) p := by
    have hnum : HasDerivAt (fun x => 8 * (L + x)) 8 p := by
      simpa using ((hasDerivAt_id p).const_add L).const_mul 8
    have hid : HasDerivAt (fun x : ℝ => x) 1 p := hasDerivAt_id p
    have hq := hnum.fun_div hid hpne
    convert hq.fun_mul he2 using 1
    field_simp [hpne]; ring
  have he3 : HasDerivAt (fun x => Real.exp (L * x)) (Real.exp (L * p) * L) p := by
    have h : HasDerivAt (fun x => L * x) L p := by simpa using (hasDerivAt_id p).const_mul L
    exact h.exp
  have hd3 : HasDerivAt (fun x => (-2 * L * x + L - 2) * Real.exp (L * x))
      (L * (-2 * L * p + L - 4) * Real.exp (L * p)) p := by
    have ha : HasDerivAt (fun x => -2 * L * x + L - 2) (-2 * L) p := by
      simpa using (((hasDerivAt_id p).const_mul (-2 * L)).add_const L).sub_const 2
    convert ha.mul he3 using 1; ring
  have he4 : HasDerivAt (fun x => Real.exp (L * (x - 2 / x)))
      (Real.exp (L * (p - 2 / p)) * (L * (1 + 2 / p ^ 2))) p :=
    (hasDerivAt_sub_c_div (c := 2) (L := L) hpne).exp
  have hd4 : HasDerivAt (fun x => 4 * L * (x ^ 2 + 2) / x ^ 2 * Real.exp (L * (x - 2 / x)))
      (4 * L * (L * (p ^ 2 + 2) ^ 2 - 4 * p) / p ^ 4 * Real.exp (L * (p - 2 / p))) p := by
    have hnum : HasDerivAt (fun x => 4 * L * (x ^ 2 + 2)) (4 * L * (2 * p)) p := by
      simpa using ((hasDerivAt_pow 2 p).add_const 2).const_mul (4 * L)
    have hden : HasDerivAt (fun x => x ^ 2) (2 * p) p := by simpa using hasDerivAt_pow 2 p
    have hq := hnum.div hden (pow_ne_zero 2 hpne)
    convert hq.mul he4 using 1
    simp only [Pi.div_apply]; field_simp [hpne]; ring
  have he5 : HasDerivAt (fun x => Real.exp (L * (x - 1 / x)))
      (Real.exp (L * (p - 1 / p)) * (L * (1 + 1 / p ^ 2))) p :=
    (hasDerivAt_sub_c_div (c := 1) (L := L) hpne).exp
  have hd5 : HasDerivAt (fun x => 4 * L * (x ^ 2 + 1) / x ^ 2 * Real.exp (L * (x - 1 / x)))
      (4 * L * (L * (p ^ 2 + 1) ^ 2 - 2 * p) / p ^ 4 * Real.exp (L * (p - 1 / p))) p := by
    have hnum : HasDerivAt (fun x => 4 * L * (x ^ 2 + 1)) (4 * L * (2 * p)) p := by
      simpa using ((hasDerivAt_pow 2 p).add_const 1).const_mul (4 * L)
    have hden : HasDerivAt (fun x => x ^ 2) (2 * p) p := by simpa using hasDerivAt_pow 2 p
    have hq := hnum.div hden (pow_ne_zero 2 hpne)
    convert hq.mul he5 using 1
    simp only [Pi.div_apply]; field_simp [hpne]; ring
  have htot := ((((hd1.fun_add hd2).fun_add hd3).fun_sub hd4).fun_add hd5).sub_const 2
  have hfun : (fun x =>
      8 * (2 * L * (x - 2) + x ^ 2) / x ^ 2 * Real.exp (-2 * L / x) +
      8 * (L + x) / x * Real.exp (-L / x) +
      (-2 * L * x + L - 2) * Real.exp (L * x) -
      4 * L * (x ^ 2 + 2) / x ^ 2 * Real.exp (L * (x - 2 / x)) +
      4 * L * (x ^ 2 + 1) / x ^ 2 * Real.exp (L * (x - 1 / x)) - 2) = H1_exp := by
    funext x; unfold H1_exp; rfl
  rw [hfun] at htot
  exact htot

private lemma hasDerivAt_H2_exp {p : ℝ} (hp : 0 < p) :
    HasDerivAt H2_exp (H3_exp p) p := by
  have hpne : p ≠ 0 := hp.ne'
  set L := Real.log 2
  have he1 : HasDerivAt (fun x => Real.exp (-2 * L / x))
      (Real.exp (-2 * L / p) * (2 * L / p ^ 2)) p := by
    simpa [neg_mul] using (hasDerivAt_neg_c_div (c := 2 * L) hpne).exp
  have hd1 : HasDerivAt (fun x => 32 * L * (x ^ 2 + (L - x) * (x - 2)) / x ^ 4 * Real.exp (-2 * L /
    x))
      (32 * L * (2 * L ^ 2 * p - 4 * L ^ 2 - 3 * L * p ^ 2 + 12 * L * p - 6 * p ^ 2) / p ^ 6 *
        Real.exp (-2 * L / p)) p := by
    have hnum : HasDerivAt (fun x => 32 * L * (x ^ 2 + (L - x) * (x - 2)))
        (32 * L * (2 * p + ((-1) * (p - 2) + (L - p) * 1))) p := by
      have ha : HasDerivAt (fun x => x ^ 2) (2 * p) p := by simpa using hasDerivAt_pow 2 p
      have hb1 : HasDerivAt (fun x => L - x) (-1) p := by simpa using (hasDerivAt_id p).const_sub L
      have hb2 : HasDerivAt (fun x => x - 2) 1 p := (hasDerivAt_id p).sub_const 2
      exact (ha.add (hb1.mul hb2)).const_mul (32 * L)
    have hden : HasDerivAt (fun x => x ^ 4) (4 * p ^ 3) p := by simpa using hasDerivAt_pow 4 p
    have hq := hnum.div hden (pow_ne_zero 4 hpne)
    convert hq.mul he1 using 1
    simp only [Pi.div_apply]; field_simp [hpne]; ring
  have he2 : HasDerivAt (fun x => Real.exp (-L / x))
      (Real.exp (-L / p) * (L / p ^ 2)) p := (hasDerivAt_neg_c_div (c := L) hpne).exp
  have hd2 : HasDerivAt (fun x => 8 * L ^ 2 / x ^ 3 * Real.exp (-L / x))
      (8 * L ^ 2 * (L - 3 * p) / p ^ 5 * Real.exp (-L / p)) p := by
    have hnum : HasDerivAt (fun _ : ℝ => 8 * L ^ 2) 0 p := hasDerivAt_const p _
    have hden : HasDerivAt (fun x => x ^ 3) (3 * p ^ 2) p := by simpa using hasDerivAt_pow 3 p
    have hq := hnum.div hden (pow_ne_zero 3 hpne)
    convert hq.mul he2 using 1
    simp only [Pi.div_apply]; field_simp [hpne]; ring
  have he3 : HasDerivAt (fun x => Real.exp (L * x)) (Real.exp (L * p) * L) p := by
    have h : HasDerivAt (fun x => L * x) L p := by simpa using (hasDerivAt_id p).const_mul L
    exact h.exp
  have hd3 : HasDerivAt (fun x => L * (-2 * L * x + L - 4) * Real.exp (L * x))
      (L ^ 2 * (-2 * L * p + L - 6) * Real.exp (L * p)) p := by
    have ha : HasDerivAt (fun x => L * (-2 * L * x + L - 4)) (L * (-2 * L)) p := by
      simpa using ((((hasDerivAt_id p).const_mul (-2 * L)).add_const L).sub_const 4).const_mul L
    convert ha.mul he3 using 1; ring
  have he4 : HasDerivAt (fun x => Real.exp (L * (x - 2 / x)))
      (Real.exp (L * (p - 2 / p)) * (L * (1 + 2 / p ^ 2))) p :=
    (hasDerivAt_sub_c_div (c := 2) (L := L) hpne).exp
  have hd4 : HasDerivAt (fun x => 4 * L * (L * (x ^ 2 + 2) ^ 2 - 4 * x) / x ^ 4 * Real.exp (L * (x -
    2 / x)))
      (4 * L * (L ^ 2 * (p ^ 2 + 2) ^ 3 - 12 * L * p * (p ^ 2 + 2) + 12 * p ^ 2) / p ^ 6 *
        Real.exp (L * (p - 2 / p))) p := by
    have hnum : HasDerivAt (fun x => 4 * L * (L * (x ^ 2 + 2) ^ 2 - 4 * x))
        (4 * L * (L * (2 * (p ^ 2 + 2) * (2 * p)) - 4)) p := by
      have ha : HasDerivAt (fun x => x ^ 2 + 2) (2 * p) p := by
        simpa using (hasDerivAt_pow 2 p).add_const 2
      have hb : HasDerivAt (fun x => (x ^ 2 + 2) ^ 2) (2 * (p ^ 2 + 2) ^ 1 * (2 * p)) p := ha.pow 2
      have hc : HasDerivAt (fun x => 4 * x) 4 p := by
        simpa using (hasDerivAt_id p).const_mul (4 : ℝ)
      have hsub := (hb.const_mul L).sub hc
      convert hsub.const_mul (4 * L) using 1; ring
    have hden : HasDerivAt (fun x => x ^ 4) (4 * p ^ 3) p := by simpa using hasDerivAt_pow 4 p
    have hq := hnum.div hden (pow_ne_zero 4 hpne)
    convert hq.mul he4 using 1
    simp only [Pi.div_apply]; field_simp [hpne]; ring
  have he5 : HasDerivAt (fun x => Real.exp (L * (x - 1 / x)))
      (Real.exp (L * (p - 1 / p)) * (L * (1 + 1 / p ^ 2))) p :=
    (hasDerivAt_sub_c_div (c := 1) (L := L) hpne).exp
  have hd5 : HasDerivAt (fun x => 4 * L * (L * (x ^ 2 + 1) ^ 2 - 2 * x) / x ^ 4 * Real.exp (L * (x -
    1 / x)))
      (4 * L * (L ^ 2 * (p ^ 2 + 1) ^ 3 - 6 * L * p * (p ^ 2 + 1) + 6 * p ^ 2) / p ^ 6 *
        Real.exp (L * (p - 1 / p))) p := by
    have hnum : HasDerivAt (fun x => 4 * L * (L * (x ^ 2 + 1) ^ 2 - 2 * x))
        (4 * L * (L * (2 * (p ^ 2 + 1) * (2 * p)) - 2)) p := by
      have ha : HasDerivAt (fun x => x ^ 2 + 1) (2 * p) p := by
        simpa using (hasDerivAt_pow 2 p).add_const 1
      have hb : HasDerivAt (fun x => (x ^ 2 + 1) ^ 2) (2 * (p ^ 2 + 1) ^ 1 * (2 * p)) p := ha.pow 2
      have hc : HasDerivAt (fun x => 2 * x) 2 p := by
        simpa using (hasDerivAt_id p).const_mul (2 : ℝ)
      have hsub := (hb.const_mul L).sub hc
      convert hsub.const_mul (4 * L) using 1; ring
    have hden : HasDerivAt (fun x => x ^ 4) (4 * p ^ 3) p := by simpa using hasDerivAt_pow 4 p
    have hq := hnum.div hden (pow_ne_zero 4 hpne)
    convert hq.mul he5 using 1
    simp only [Pi.div_apply]; field_simp [hpne]; ring
  exact (((hd1.add hd2).add hd3).sub hd4).add hd5

private lemma H_exp_at_one : H_exp 1 = 0 := by
  unfold H_exp; dsimp only
  have h1 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have h2 : Real.exp (-Real.log 2) = 1 / 2 := by rw [Real.exp_neg, h1]; norm_num
  have h3 : Real.exp (-2 * Real.log 2) = 1 / 4 := by
    rw [show -2 * Real.log 2 = -(Real.log 2 + Real.log 2) by ring, Real.exp_neg, Real.exp_add,
      h1]; norm_num
  have h4 : Real.exp (Real.log 2 * (1 - 2 / 1)) = 1 / 2 := by
    rw [show Real.log 2 * (1 - 2 / (1 : ℝ)) = -Real.log 2 by ring, h2]
  have h5 : Real.exp (Real.log 2 * (1 - 1 / 1)) = 1 := by
    rw [show Real.log 2 * (1 - 1 / (1 : ℝ)) = 0 by ring, Real.exp_zero]
  have h6 : Real.exp (-2 * Real.log 2 / 1) = 1 / 4 := by simpa using h3
  have h7 : Real.exp (-Real.log 2 / 1) = 1 / 2 := by simpa using h2
  have h8 : Real.exp (Real.log 2 * 1) = 2 := by simpa using h1
  rw [h6, h7, h8, h4, h5]; norm_num

private lemma H1_exp_at_one : H1_exp 1 = 0 := by
  unfold H1_exp; dsimp only
  have h1 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have h2 : Real.exp (-Real.log 2) = 1 / 2 := by rw [Real.exp_neg, h1]; norm_num
  have h3 : Real.exp (-2 * Real.log 2) = 1 / 4 := by
    rw [show -2 * Real.log 2 = -(Real.log 2 + Real.log 2) by ring, Real.exp_neg, Real.exp_add,
      h1]; norm_num
  have h4 : Real.exp (Real.log 2 * (1 - 2 / 1)) = 1 / 2 := by
    rw [show Real.log 2 * (1 - 2 / (1 : ℝ)) = -Real.log 2 by ring, h2]
  have h5 : Real.exp (Real.log 2 * (1 - 1 / 1)) = 1 := by
    rw [show Real.log 2 * (1 - 1 / (1 : ℝ)) = 0 by ring, Real.exp_zero]
  have h6 : Real.exp (-2 * Real.log 2 / 1) = 1 / 4 := by simpa using h3
  have h7 : Real.exp (-Real.log 2 / 1) = 1 / 2 := by simpa using h2
  have h8 : Real.exp (Real.log 2 * 1) = 2 := by simpa using h1
  rw [h6, h7, h8, h4, h5]; ring

private lemma H2_exp_at_one_pos : 0 < H2_exp 1 := by
  unfold H2_exp; dsimp only
  have h1 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have h2 : Real.exp (-Real.log 2) = 1 / 2 := by rw [Real.exp_neg, h1]; norm_num
  have h3 : Real.exp (-2 * Real.log 2) = 1 / 4 := by
    rw [show -2 * Real.log 2 = -(Real.log 2 + Real.log 2) by ring, Real.exp_neg, Real.exp_add,
      h1]; norm_num
  have h4 : Real.exp (Real.log 2 * (1 - 2 / 1)) = 1 / 2 := by
    rw [show Real.log 2 * (1 - 2 / (1 : ℝ)) = -Real.log 2 by ring, h2]
  have h5 : Real.exp (Real.log 2 * (1 - 1 / 1)) = 1 := by
    rw [show Real.log 2 * (1 - 1 / (1 : ℝ)) = 0 by ring, Real.exp_zero]
  have h6 : Real.exp (-2 * Real.log 2 / 1) = 1 / 4 := by simpa using h3
  have h7 : Real.exp (-Real.log 2 / 1) = 1 / 2 := by simpa using h2
  have h8 : Real.exp (Real.log 2 * 1) = 2 := by simpa using h1
  rw [h6, h7, h8, h4, h5]
  have hLlo : (693 / 1000 : ℝ) < Real.log 2 := lt_trans (by norm_num) log_two_bounds.1
  have hLhi : Real.log 2 < (694 / 1000 : ℝ) := lt_trans log_two_bounds.2 (by norm_num)
  have heq : 32 * Real.log 2 * (1 ^ 2 + (Real.log 2 - 1) * (1 - 2)) / 1 ^ 4 * (1 / 4) +
      8 * Real.log 2 ^ 2 / 1 ^ 3 * (1 / 2) +
      Real.log 2 * (-2 * Real.log 2 * 1 + Real.log 2 - 4) * 2 -
      4 * Real.log 2 * (Real.log 2 * (1 ^ 2 + 2) ^ 2 - 4 * 1) / 1 ^ 4 * (1 / 2) +
      4 * Real.log 2 * (Real.log 2 * (1 ^ 2 + 1) ^ 2 - 2 * 1) / 1 ^ 4 * 1 =
      8 * Real.log 2 * (1 - Real.log 2) := by ring
  rw [heq]; nlinarith

/-- Exact 7-term positive Bernstein certificate proving `P₁(x) ≤ 8/5` on `x ∈ [1/2, 1]`! -/
private lemma P1_bernstein_bound {L x : ℝ} (hLlo : (693 / 1000 : ℝ) < L)
    (hLhi : L < (694 / 1000 : ℝ)) (hx1 : (1 / 2 : ℝ) ≤ x) (hx2 : x ≤ 1) :
    L ^ 2 * (1 + x ^ 2) ^ 3 - 6 * L * x ^ 3 * (1 + x ^ 2) + 6 * x ^ 4 ≤ 8 / 5 := by
  have hx0 : 0 ≤ x := by linarith
  have h1 : L ^ 2 * (1 + x ^ 2) ^ 3 ≤ (694 / 1000 : ℝ) ^ 2 * (1 + x ^ 2) ^ 3 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have h2 : -6 * L * x ^ 3 * (1 + x ^ 2) ≤ -6 * (693 / 1000 : ℝ) * x ^ 3 * (1 + x ^ 2) := by
    have : 0 ≤ 6 * x ^ 3 * (1 + x ^ 2) := by positivity
    nlinarith
  set a : ℝ := 2 * x - 1
  set b : ℝ := 2 - 2 * x
  have ha : 0 ≤ a := by simp only [a]; linarith
  have hb : 0 ≤ b := by simp only [b]; linarith
  have hbern : (8 / 5 : ℝ) - ((694 / 1000 : ℝ) ^ 2 * (1 + x ^ 2) ^ 3 -
      6 * (693 / 1000 : ℝ) * x ^ 3 * (1 + x ^ 2) + 6 * x ^ 4) =
      (983 / 15625 : ℝ) * a ^ 6 + (95319 / 62500 : ℝ) * a ^ 5 * b +
      (857577 / 125000 : ℝ) * a ^ 4 * b ^ 2 + (6329479 / 500000 : ℝ) * a ^ 3 * b ^ 3 +
      (4601229 / 400000 : ℝ) * a ^ 2 * b ^ 4 + (829449 / 160000 : ℝ) * a * b ^ 5 +
      (119551 / 128000 : ℝ) * b ^ 6 := by
    simp only [a, b]; ring
  have hnn : 0 ≤ (8 / 5 : ℝ) - ((694 / 1000 : ℝ) ^ 2 * (1 + x ^ 2) ^ 3 -
      6 * (693 / 1000 : ℝ) * x ^ 3 * (1 + x ^ 2) + 6 * x ^ 4) := by
    rw [hbern]; positivity
  linarith

/-- **Key Analytic Sign Lemma:** `H'''(p) < 0` for EVERY `p ∈ [1, 2]`! -/
private lemma H3_exp_neg_on_Icc {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) : H3_exp p < 0 := by
  set L := Real.log 2
  have hLlo : (693 / 1000 : ℝ) < L := lt_trans (by norm_num) log_two_bounds.1
  have hLhi : L < (694 / 1000 : ℝ) := lt_trans log_two_bounds.2 (by norm_num)
  have hp0 : 0 < p := by linarith
  have hpne : p ≠ 0 := hp0.ne'
  set x : ℝ := 1 / p
  have hx1 : (1 / 2 : ℝ) ≤ x := by simp only [x]; rw [div_le_div_iff₀ (by norm_num) hp0]; linarith
  have hx2 : x ≤ 1 := by simp only [x]; rw [div_le_one hp0]; exact hp1
  have hx0 : 0 < x := by linarith
  unfold H3_exp
  -- Term 1: 32 * L * (...) / p^6 * exp(-2L/p) < 0
  have ht1 : 32 * L * (2 * L ^ 2 * p - 4 * L ^ 2 - 3 * L * p ^ 2 + 12 * L * p - 6 * p ^ 2) /
      p ^ 6 * Real.exp (-2 * L / p) < 0 := by
    set u : ℝ := p - 1
    have hu : 0 ≤ u := by simp only [u]; linarith
    have hpoly : -(2 * L ^ 2 * p - 4 * L ^ 2 - 3 * L * p ^ 2 + 12 * L * p - 6 * p ^ 2) =
        (6 - 9 * L + 2 * L ^ 2) + (12 - 6 * L - 2 * L ^ 2) * u + (6 + 3 * L) * u ^ 2 := by
      simp only [u]; ring
    have hc0 : 0 < 6 - 9 * L + 2 * L ^ 2 := by nlinarith
    have hc1 : 0 < 12 - 6 * L - 2 * L ^ 2 := by nlinarith
    have hc2 : 0 < 6 + 3 * L := by linarith
    have hneg : 2 * L ^ 2 * p - 4 * L ^ 2 - 3 * L * p ^ 2 + 12 * L * p - 6 * p ^ 2 < 0 := by
      nlinarith [sq_nonneg u]
    have hpos : 0 < 32 * L / p ^ 6 * Real.exp (-2 * L / p) := by positivity
    have hrew : 32 * L * (2 * L ^ 2 * p - 4 * L ^ 2 - 3 * L * p ^ 2 + 12 * L * p - 6 * p ^ 2) /
        p ^ 6 * Real.exp (-2 * L / p) =
        (32 * L / p ^ 6 * Real.exp (-2 * L / p)) *
        (2 * L ^ 2 * p - 4 * L ^ 2 - 3 * L * p ^ 2 + 12 * L * p - 6 * p ^ 2) := by ring
    rw [hrew]; nlinarith
  -- Term 2: 8 * L^2 * (L - 3 * p) / p^5 * exp(-L/p) < 0
  have ht2 : 8 * L ^ 2 * (L - 3 * p) / p ^ 5 * Real.exp (-L / p) < 0 := by
    have hneg : L - 3 * p < 0 := by linarith
    have hpos : 0 < 8 * L ^ 2 / p ^ 5 * Real.exp (-L / p) := by positivity
    have hrew : 8 * L ^ 2 * (L - 3 * p) / p ^ 5 * Real.exp (-L / p) =
        (8 * L ^ 2 / p ^ 5 * Real.exp (-L / p)) * (L - 3 * p) := by ring
    rw [hrew]; nlinarith
  -- Term 4: -4 * L * (...) / p^6 * exp(L*(p - 2/p)) ≤ 0 by EXACT SOS!
  have ht4 : 0 ≤ 4 * L * (L ^ 2 * (p ^ 2 + 2) ^ 3 - 12 * L * p * (p ^ 2 + 2) + 12 * p ^ 2) /
      p ^ 6 * Real.exp (L * (p - 2 / p)) := by
    have hsos : (1 + 2 * x ^ 2) *
        ((L ^ 2 * (p ^ 2 + 2) ^ 3 - 12 * L * p * (p ^ 2 + 2) + 12 * p ^ 2) / p ^ 6) =
        (L * (1 + 2 * x ^ 2) ^ 2 - 6 * x ^ 3) ^ 2 + 12 * x ^ 4 * (1 - x ^ 2) := by
      simp only [x]; field_simp [hpne]; ring
    have h1mx2 : 0 ≤ 1 - x ^ 2 := by nlinarith
    have hrhs_nn : 0 ≤ (L * (1 + 2 * x ^ 2) ^ 2 - 6 * x ^ 3) ^ 2 + 12 * x ^ 4 * (1 - x ^ 2) := by
      positivity
    have hfac_pos : 0 < 1 + 2 * x ^ 2 := by positivity
    have hq_nn : 0 ≤ (L ^ 2 * (p ^ 2 + 2) ^ 3 - 12 * L * p * (p ^ 2 + 2) + 12 * p ^ 2) / p ^ 6 := by
      nlinarith
    have hrew : 4 * L * (L ^ 2 * (p ^ 2 + 2) ^ 3 - 12 * L * p * (p ^ 2 + 2) + 12 * p ^ 2) /
        p ^ 6 * Real.exp (L * (p - 2 / p)) =
        (4 * L * Real.exp (L * (p - 2 / p))) *
        ((L ^ 2 * (p ^ 2 + 2) ^ 3 - 12 * L * p * (p ^ 2 + 2) + 12 * p ^ 2) / p ^ 6) := by ring
    rw [hrew]
    exact mul_nonneg (by positivity) hq_nn
  -- Terms 3 + 5: exp(L*p) * (4 * exp(-L*x) * L * P₁(x) - (2*p*L - L + 6) * L^2) < 0
  have ht35 : L ^ 2 * (-2 * L * p + L - 6) * Real.exp (L * p) +
      4 * L * (L ^ 2 * (p ^ 2 + 1) ^ 3 - 6 * L * p * (p ^ 2 + 1) + 6 * p ^ 2) /
        p ^ 6 * Real.exp (L * (p - 1 / p)) < 0 := by
    have hP1_eq : (L ^ 2 * (p ^ 2 + 1) ^ 3 - 6 * L * p * (p ^ 2 + 1) + 6 * p ^ 2) / p ^ 6 =
        L ^ 2 * (1 + x ^ 2) ^ 3 - 6 * L * x ^ 3 * (1 + x ^ 2) + 6 * x ^ 4 := by
      simp only [x]; field_simp [hpne]
    have hP1_le : L ^ 2 * (1 + x ^ 2) ^ 3 - 6 * L * x ^ 3 * (1 + x ^ 2) + 6 * x ^ 4 ≤ 8 / 5 :=
      P1_bernstein_bound hLlo hLhi hx1 hx2
    have hexp_split : Real.exp (L * (p - 1 / p)) = Real.exp (L * p) * Real.exp (-L * x) := by
      rw [← Real.exp_add]; congr 1; simp only [x]; ring
    have hexp_le : Real.exp (-L * x) ≤ 71 / 100 := by
      have h1 : Real.exp (-L * x) ≤ Real.exp (-L / 2) :=
        Real.exp_le_exp.mpr (by nlinarith only [hLlo, hx1])
      have hsq : Real.exp (-L / 2) ^ 2 = 1 / 2 := by
        rw [sq, ← Real.exp_add, show -L / 2 + -L / 2 = -L by ring,
            Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
      have h2 : Real.exp (-L / 2) ≤ 71 / 100 := by
        have hpos := (Real.exp_pos (-L / 2)).le
        nlinarith only [hsq, hpos]
      exact le_trans h1 h2
    have hterm5_le : 4 * Real.exp (-L * x) * L *
        (L ^ 2 * (1 + x ^ 2) ^ 3 - 6 * L * x ^ 3 * (1 + x ^ 2) + 6 * x ^ 4) ≤
        4 * (71 / 100) * (694 / 1000) * (8 / 5) := by
      by_cases hP1_nn : 0 ≤ L ^ 2 * (1 + x ^ 2) ^ 3 - 6 * L * x ^ 3 * (1 + x ^ 2) + 6 * x ^ 4
      · have hA : 4 * Real.exp (-L * x) * L ≤ 4 * (71 / 100) * (694 / 1000) := by
          have hexp_pos : 0 < Real.exp (-L * x) := Real.exp_pos _
          nlinarith only [hexp_le, hexp_pos, hLlo, hLhi]
        exact mul_le_mul hA hP1_le hP1_nn (by norm_num)
      · push Not at hP1_nn
        have hleft_neg : 4 * Real.exp (-L * x) * L *
            (L ^ 2 * (1 + x ^ 2) ^ 3 - 6 * L * x ^ 3 * (1 + x ^ 2) + 6 * x ^ 4) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hP1_nn.le
        exact le_trans hleft_neg (by norm_num)
    have hterm3_ge : (693 / 1000 + 6 : ℝ) * (693 / 1000) ^ 2 ≤ (2 * L * p - L + 6) * L ^ 2 := by
      have hA : (693 / 1000 + 6 : ℝ) ≤ 2 * L * p - L + 6 := by nlinarith only [hLlo, hp1]
      have hB : (693 / 1000 : ℝ) ^ 2 ≤ L ^ 2 := by nlinarith only [hLlo]
      exact mul_le_mul hA hB (by norm_num) (by linarith only [hA])
    have hnum_strict : 4 * (71 / 100 : ℝ) * (694 / 1000) * (8 / 5) <
        (693 / 1000 + 6) * (693 / 1000) ^ 2 := by norm_num
    have hrew : L ^ 2 * (-2 * L * p + L - 6) * Real.exp (L * p) +
        4 * L * (L ^ 2 * (p ^ 2 + 1) ^ 3 - 6 * L * p * (p ^ 2 + 1) + 6 * p ^ 2) /
          p ^ 6 * Real.exp (L * (p - 1 / p)) =
        Real.exp (L * p) *
          (4 * Real.exp (-L * x) * L *
              (L ^ 2 * (1 + x ^ 2) ^ 3 - 6 * L * x ^ 3 * (1 + x ^ 2) + 6 * x ^ 4) -
            (2 * L * p - L + 6) * L ^ 2) := by
      rw [hexp_split, ← hP1_eq]; ring
    rw [hrew]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith only [hterm5_le, hterm3_ge,
      hnum_strict])
  linarith only [ht1, ht2, ht4, ht35]

/-- Helper: if `f a = 0` and `HasDerivAt f d a` with `d > 0`, then `f > 0` on `(a, a + δ)`. -/
private lemma exists_pos_right_of_hasDerivAt_pos {f : ℝ → ℝ} {a d : ℝ}
    (hf : HasDerivAt f d a) (hf0 : f a = 0) (hd : 0 < d) :
    ∃ δ > 0, ∀ x, a < x → x < a + δ → 0 < f x := by
  have ht := hasDerivAt_iff_tendsto_slope.mp hf
  rw [Metric.tendsto_nhds] at ht
  have hev := ht (d / 2) (half_pos hd)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨δ, hδ, fun x hax hxd => ?_⟩
  have hne : x ≠ a := hax.ne'
  have hdist : dist x a < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hax)]; linarith
  have hsl : dist (slope f a x) d < d / 2 := hball ⟨Metric.mem_ball.mpr hdist, hne⟩
  rw [Real.dist_eq, slope_def_field, hf0, sub_zero] at hsl
  have hgt : d / 2 < f x / (x - a) := by linarith [(abs_lt.mp hsl).1]
  have hmul : (d / 2) * (x - a) < f x := (lt_div_iff₀ (sub_pos.mpr hax)).mp hgt
  have hpos : 0 < (d / 2) * (x - a) := mul_pos (half_pos hd) (sub_pos.mpr hax)
  linarith

/-- **Theorem 3E Part 1 (Analytic Uniqueness & Global Sign Theorem):**
There exists a UNIQUE root `p_* ∈ (1, ∞)` of `gPitchfork p = 0`, satisfying
`1.4154 < p_* < 1.4155`, such that `gPitchfork p > 0` for ALL `p ∈ (1, p_*)` and
`gPitchfork p < 0` for ALL `p ∈ (p_*, ∞)`! -/
theorem mi09_thm3E_pitchfork_unique_threshold :
    ∃ pstar : ℝ,
      (14154 / 10000 : ℝ) < pstar ∧ pstar < (14155 / 10000 : ℝ) ∧
      gPitchfork pstar = 0 ∧
      (∀ p : ℝ, 1 < p → p < pstar → 0 < gPitchfork p) ∧
      (∀ p : ℝ, pstar < p → gPitchfork p < 0) ∧
      (∀ q : ℝ, 1 < q → gPitchfork q = 0 → q = pstar) := by
  have hsign : ∀ p : ℝ, 0 < p → (0 < gPitchfork p ↔ 0 < H_exp p) ∧
      (gPitchfork p < 0 ↔ H_exp p < 0) ∧ (gPitchfork p = 0 ↔ H_exp p = 0) := by
    intro p hp
    rw [g_pitchfork_eq_H hp, H_pitchfork_eq_H_exp]
    have hden : 0 < 4 * ((2 : ℝ) ^ (1 - 1 / p)) ^ 2 * (2 + (2 : ℝ) ^ p) := by positivity
    refine ⟨?_, ?_, ?_⟩
    · rw [div_pos_iff_of_pos_right hden, mul_pos_iff_of_pos_left hp]
    · constructor <;> intro h
      · by_contra hge; push Not at hge
        exact not_lt.mpr (div_nonneg (mul_nonneg hp.le hge) hden.le) h
      · exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp h) hden
    · rw [div_eq_zero_iff, or_iff_left hden.ne', mul_eq_zero, or_iff_right hp.ne']
  -- Step 1: H2_exp is strictly decreasing on [1, 2]
  have hH2_anti : StrictAntiOn H2_exp (Set.Icc 1 2) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 1 2)
    · intro x hx; exact (hasDerivAt_H2_exp (by linarith [hx.1])).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_H2_exp (by linarith [hx.1])).deriv]
      exact H3_exp_neg_on_Icc hx.1.le hx.2.le
  -- Step 2: At most ONE root of H_exp in (1, 2] via Rolle twice!
  have h_uniq_Ioc : ∀ p₁ p₂ : ℝ, 1 < p₁ → p₁ < p₂ → p₂ ≤ 2 →
      H_exp p₁ = 0 → H_exp p₂ = 0 → False := by
    intro p₁ p₂ hp1 h12 hp2 h01 h02
    have hH_cont : ∀ a b : ℝ, 1 ≤ a → ContinuousOn H_exp (Set.Icc a b) := fun a b ha x hx =>
      (hasDerivAt_H_exp (by linarith [hx.1])).continuousAt.continuousWithinAt
    have hH1_cont : ∀ a b : ℝ, 1 ≤ a → ContinuousOn H1_exp (Set.Icc a b) := fun a b ha x hx =>
      (hasDerivAt_H1_exp (by linarith [hx.1])).continuousAt.continuousWithinAt
    obtain ⟨c₁, hc1, hHc1⟩ := exists_hasDerivAt_eq_zero hp1 (hH_cont 1 p₁ le_rfl)
      (by rw [H_exp_at_one, h01]) (fun x hx => hasDerivAt_H_exp (by linarith [hx.1]))
    obtain ⟨c₂, hc2, hHc2⟩ := exists_hasDerivAt_eq_zero h12 (hH_cont p₁ p₂ hp1.le)
      (by rw [h01, h02]) (fun x hx => hasDerivAt_H_exp (by linarith [hx.1]))
    have hc12 : c₁ < c₂ := lt_trans hc1.2 hc2.1
    obtain ⟨d₁, hd1, hHd1⟩ := exists_hasDerivAt_eq_zero hc1.1 (hH1_cont 1 c₁ le_rfl)
      (by rw [H1_exp_at_one, hHc1]) (fun x hx => hasDerivAt_H1_exp (by linarith [hx.1]))
    obtain ⟨d₂, hd2, hHd2⟩ := exists_hasDerivAt_eq_zero hc12 (hH1_cont c₁ c₂ hc1.1.le)
      (by rw [hHc1, hHc2]) (fun x hx => hasDerivAt_H1_exp (by linarith [hx.1, hc1.1]))
    have hd1_mem : d₁ ∈ Set.Icc (1 : ℝ) 2 := ⟨hd1.1.le, by linarith [hd1.2, hc1.2, h12, hp2]⟩
    have hd2_mem : d₂ ∈ Set.Icc (1 : ℝ) 2 := ⟨by linarith [hd2.1, hc1.1], by linarith [hd2.2, hc2.2,
      hp2]⟩
    have hlt := hH2_anti hd1_mem hd2_mem (lt_trans hd1.2 hd2.1)
    linarith
  -- Step 3: Existence of p_* ∈ (1.4154, 1.4155) by IVT on [-H_exp]
  have hpos_a : 0 < H_exp (14154 / 10000 : ℝ) := by
    rw [show (14154 / 10000 : ℝ) = (7077 / 5000 : ℝ) by norm_num, ← H_pitchfork_eq_H_exp]
    exact H_pitchfork_pos_14154
  have hneg_b : H_exp (14155 / 10000 : ℝ) < 0 := by
    rw [show (14155 / 10000 : ℝ) = (2831 / 2000 : ℝ) by norm_num, ← H_pitchfork_eq_H_exp]
    exact H_pitchfork_neg_14155
  have hcont_neg : ContinuousOn (fun x => -H_exp x) (Set.Icc (14154 / 10000 : ℝ) (14155 / 10000)) :=
    fun x hx => (hasDerivAt_H_exp (by linarith [hx.1])).continuousAt.neg.continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-H_exp (14154 / 10000 : ℝ)) (-H_exp (14155 / 10000 : ℝ)) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨pstar, hpstar_mem, hpstar_eq⟩ :=
    intermediate_value_Icc (by norm_num : (14154 / 10000 : ℝ) ≤ 14155 / 10000) hcont_neg h0_mem
  have hpstar_zero : H_exp pstar = 0 := by linarith
  have hpstar_gt : (14154 / 10000 : ℝ) < pstar := by
    rcases eq_or_lt_of_le hpstar_mem.1 with rfl | h; · linarith
    · exact h
  have hpstar_lt : pstar < (14155 / 10000 : ℝ) := by
    rcases eq_or_lt_of_le hpstar_mem.2 with rfl | h; · linarith
    · exact h
  -- Step 4: H_exp > 0 on ALL (1, pstar)
  have h_all_pos : ∀ p : ℝ, 1 < p → p < pstar → 0 < H_exp p := by
    -- First find some p0 ∈ (1, pstar) with H_exp p0 > 0 via H1(1)=0, H2(1)>0
    obtain ⟨δ, hδ, hH1_pos⟩ := exists_pos_right_of_hasDerivAt_pos
      (hasDerivAt_H1_exp (by norm_num)) H1_exp_at_one H2_exp_at_one_pos
    intro p hp1 hpp
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with h0 | hneg
    · exact h_uniq_Ioc p pstar hp1 hpp (by linarith) h0 hpstar_zero
    · set p0 : ℝ := 1 + min (δ / 2) ((p - 1) / 2)
      have hp0_gt1 : 1 < p0 := by
        have : 0 < min (δ / 2) ((p - 1) / 2) := lt_min (by linarith) (by linarith)
        simp only [p0]; linarith
      have hp0_ltp : p0 < p := by
        have : min (δ / 2) ((p - 1) / 2) ≤ (p - 1) / 2 := min_le_right _ _
        simp only [p0]; linarith
      have hH_p0_pos : 0 < H_exp p0 := by
        have hcont : ContinuousOn H_exp (Set.Icc 1 p0) := fun x hx =>
          (hasDerivAt_H_exp (by linarith [hx.1])).continuousAt.continuousWithinAt
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope H_exp H1_exp hp0_gt1 hcont
          (fun x hx => hasDerivAt_H_exp (by linarith [hx.1]))
        have hξ_lt : ξ < 1 + δ := by
          have hmin : min (δ / 2) ((p - 1) / 2) ≤ δ / 2 := min_le_left _ _
          have hξ2 : ξ < 1 + min (δ / 2) ((p - 1) / 2) := hξ.2
          linarith
        have hdpos : 0 < H1_exp ξ := hH1_pos ξ hξ.1 hξ_lt
        rw [H_exp_at_one, sub_zero] at hslope
        have : 0 < H_exp p0 / (p0 - 1) := by linarith
        exact (div_pos_iff_of_pos_right (by linarith)).mp this
      have hcont : ContinuousOn (fun x => -H_exp x) (Set.Icc p0 p) := fun x hx =>
        (hasDerivAt_H_exp (by linarith [hx.1])).continuousAt.neg.continuousWithinAt
      have h0_sub : (0 : ℝ) ∈ Set.Icc (-H_exp p0) (-H_exp p) := ⟨by linarith, by linarith⟩
      obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hp0_ltp.le hcont h0_sub
      have hr_zero : H_exp r = 0 := by linarith
      exact h_uniq_Ioc r pstar (by linarith [hr_mem.1]) (by linarith [hr_mem.2])
        (by linarith) hr_zero hpstar_zero
  -- Step 5: H_exp < 0 on ALL (pstar, ∞)
  have h_all_neg : ∀ p : ℝ, pstar < p → H_exp p < 0 := by
    intro p hpp
    by_cases hp2 : 2 ≤ p
    · rw [← H_pitchfork_eq_H_exp]; exact H_pitchfork_neg_of_ge_two hp2
    · push Not at hp2
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with h0 | hpos
      · exact h_uniq_Ioc pstar p (by linarith) hpp hp2.le hpstar_zero h0.symm
      · have hH2_neg : H_exp 2 < 0 := by
          rw [← H_pitchfork_eq_H_exp]; exact H_pitchfork_neg_of_ge_two le_rfl
        have hcont : ContinuousOn (fun x => -H_exp x) (Set.Icc p 2) := fun x hx =>
          (hasDerivAt_H_exp (by linarith [hx.1])).continuousAt.neg.continuousWithinAt
        have h0_sub : (0 : ℝ) ∈ Set.Icc (-H_exp p) (-H_exp 2) := ⟨by linarith, by linarith⟩
        obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hp2.le hcont h0_sub
        have hr_zero : H_exp r = 0 := by linarith
        exact h_uniq_Ioc pstar r (by linarith) (by linarith [hr_mem.1]) hr_mem.2 hpstar_zero hr_zero
  -- Step 6: Package everything via hsign!
  refine ⟨pstar, hpstar_gt, hpstar_lt, (hsign pstar (by linarith)).2.2.mpr hpstar_zero,
    fun p hp1 hpp => (hsign p (by linarith)).1.mpr (h_all_pos p hp1 hpp),
    fun p hpp => (hsign p (by linarith)).2.1.mpr (h_all_neg p hpp),
    fun q hq1 hq0 => ?_⟩
  have hH0 : H_exp q = 0 := (hsign q (by linarith)).2.2.mp hq0
  rcases lt_trichotomy q pstar with hlt | rfl | hgt
  · linarith [h_all_pos q hq1 hlt]
  · rfl
  · linarith [h_all_neg q hgt]

/-! ### From `gPitchfork p > 0` to `n = 3, m = 2` Rank-1 Witnesses for ALL `p ∈ (1, p_*)` -/

/-- Generic second-derivative rule at `0` for `t ↦ (f t)^p`:
given `HasDerivAt f (f' t) t` near `0` and `HasDerivAt f' f''0 0` with `f 0 > 0`. -/
private lemma hasDerivAt_rpow_comp_first {f f' : ℝ → ℝ} {p t : ℝ}
    (hf : HasDerivAt f (f' t) t) (hft : 0 < f t) :
    HasDerivAt (fun x => (f x) ^ p) (p * (f t) ^ (p - 1) * f' t) t := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ p) (p * (f t) ^ (p - 1)) (f t) :=
    Real.hasDerivAt_rpow_const (Or.inl hft.ne')
  simpa [Function.comp_def, mul_assoc] using h1.comp t hf

private lemma hasDerivAt_rpow_comp_second {f f' : ℝ → ℝ} {p f''0 : ℝ}
    (hf0 : HasDerivAt f (f' 0) 0) (hf'0 : HasDerivAt f' f''0 0) (hpos : 0 < f 0) :
    HasDerivAt (fun x => p * (f x) ^ (p - 1) * f' x)
      (p * (p - 1) * (f 0) ^ (p - 2) * (f' 0) ^ 2 + p * (f 0) ^ (p - 1) * f''0) 0 := by
  have h1 : HasDerivAt (fun x => (f x) ^ (p - 1)) ((p - 1) * (f 0) ^ ((p - 1) - 1) * f' 0) 0 :=
    hasDerivAt_rpow_comp_first hf0 hpos
  have h2 := (h1.const_mul p).mul hf'0
  convert h2 using 1
  rw [show (p - 1) - 1 = p - 2 by ring]; ring

/-- **Theorem 3E Part 2 (Strict Improvement Over Hernandez in `n = 3, m = 2` for ALL `p ∈ (1,
    p_*)`):**
For EVERY `p > 1` with `gPitchfork p > 0` (in particular, EVERY `p ∈ (1, p_*)`), there exist TWO
explicit real rank-1 `3 × 3` matrices `A₁ = u₁ v₁ᵀ, A₂ = u₂ v₂ᵀ` strictly beating `hernandezLP p`!
-/
theorem mi09_thm3E_dim3_beats_hernandez_of_g_pos {p : ℝ} (hp : 1 < p) (hg : 0 < gPitchfork p) :
    ∃ u₁ v₁ u₂ v₂ : Fin 3 → ℝ,
      let A1 := realRank1 u₁ v₁
      let A2 := realRank1 u₂ v₂
      hernandezLP p * schattenP (symModulus_add_posSemidef A1 A2) p <
        schattenP (symModulus_posSemidef (A1 + A2)) p := by
  have hp0 : 0 < p := by linarith
  set a : ℝ := (2 : ℝ) ^ ((1 - 1 / p) / 2)
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  set s : ℝ := a ^ 2
  have hs1 : 1 < s := by
    have he : (0 : ℝ) < 1 - 1 / p := by rw [sub_pos, div_lt_one hp0]; exact hp
    have h1 : (2 : ℝ) ^ (0 : ℝ) < (2 : ℝ) ^ ((1 - 1 / p) / 2) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    simp only [Real.rpow_zero] at h1
    simp only [s]; nlinarith
  set M : ℝ := hernandezLPPow p
  -- Define c1(t) = √((s+t)(1+t)), c2(t) = √((1-t)(s-t)) and their exact derivatives on (-1, 1)
  set c1 : ℝ → ℝ := fun t => Real.sqrt ((s + t) * (1 + t))
  set c2 : ℝ → ℝ := fun t => Real.sqrt ((1 - t) * (s - t))
  set c1' : ℝ → ℝ := fun t => (s + 1 + 2 * t) / (2 * c1 t)
  set c2' : ℝ → ℝ := fun t => (-(s + 1) + 2 * t) / (2 * c2 t)
  have hc1_pos : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, 0 < c1 t := fun t ht =>
    Real.sqrt_pos.mpr (mul_pos (by linarith [ht.1]) (by linarith [ht.1]))
  have hc2_pos : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, 0 < c2 t := fun t ht =>
    Real.sqrt_pos.mpr (mul_pos (by linarith [ht.2]) (by linarith [ht.2]))
  have hc1_0 : c1 0 = a := by
    simp only [c1, s, add_zero, mul_one, Real.sqrt_sq ha.le]
  have hc2_0 : c2 0 = a := by
    simp only [c2, s, sub_zero, one_mul, Real.sqrt_sq ha.le]
  have hc1_deriv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt c1 (c1' t) t := by
    intro t ht
    have hq_pos : 0 < (s + t) * (1 + t) := mul_pos (by linarith [ht.1]) (by linarith [ht.1])
    have hq : HasDerivAt (fun x => (s + x) * (1 + x)) (s + 1 + 2 * t) t := by
      have ha' : HasDerivAt (fun x => s + x) 1 t := (hasDerivAt_id t).const_add s
      have hb' : HasDerivAt (fun x => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
      convert ha'.mul hb' using 1; ring
    have hsqrt : HasDerivAt (fun y : ℝ => y ^ (1 / 2 : ℝ)) ((1 / 2 : ℝ) * ((s + t) * (1 +
      t)) ^ ((1 / 2 : ℝ) - 1))
        ((s + t) * (1 + t)) := Real.hasDerivAt_rpow_const (Or.inl hq_pos.ne')
    have hcomp := hsqrt.comp t hq
    have heq : ((fun y : ℝ => y ^ (1 / 2 : ℝ)) ∘ fun x => (s + x) * (1 + x)) = c1 := by
      funext x; exact (Real.sqrt_eq_rpow _).symm
    rw [heq] at hcomp
    convert hcomp using 1
    simp only [c1', c1]
    rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring,
        Real.rpow_neg hq_pos.le]
    field_simp [(Real.rpow_pos_of_pos hq_pos _).ne']
  have hc2_deriv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt c2 (c2' t) t := by
    intro t ht
    have hq_pos : 0 < (1 - t) * (s - t) := mul_pos (by linarith [ht.2]) (by linarith [ht.2])
    have hq : HasDerivAt (fun x => (1 - x) * (s - x)) (-(s + 1) + 2 * t) t := by
      have ha' : HasDerivAt (fun x => 1 - x) (-1) t := by simpa using (hasDerivAt_id t).const_sub 1
      have hb' : HasDerivAt (fun x => s - x) (-1) t := by simpa using (hasDerivAt_id t).const_sub s
      convert ha'.mul hb' using 1; ring
    have hsqrt : HasDerivAt (fun y : ℝ => y ^ (1 / 2 : ℝ)) ((1 / 2 : ℝ) * ((1 - t) * (s -
      t)) ^ ((1 / 2 : ℝ) - 1))
        ((1 - t) * (s - t)) := Real.hasDerivAt_rpow_const (Or.inl hq_pos.ne')
    have hcomp := hsqrt.comp t hq
    have heq : ((fun y : ℝ => y ^ (1 / 2 : ℝ)) ∘ fun x => (1 - x) * (s - x)) = c2 := by
      funext x; exact (Real.sqrt_eq_rpow _).symm
    rw [heq] at hcomp
    convert hcomp using 1
    simp only [c2', c2]
    rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring,
        Real.rpow_neg hq_pos.le]
    field_simp [(Real.rpow_pos_of_pos hq_pos _).ne']
  have hc1'_0 : c1' 0 = (a ^ 2 + 1) / (2 * a) := by simp [c1', hc1_0, s]
  have hc2'_0 : c2' 0 = -(a ^ 2 + 1) / (2 * a) := by simp [c2', hc2_0, s]
  have hc1''_0 : HasDerivAt c1' (-(a ^ 2 - 1) ^ 2 / (4 * a ^ 3)) 0 := by
    have hnum : HasDerivAt (fun x => s + 1 + 2 * x) 2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).const_add (s + 1)
    have hden : HasDerivAt (fun x => 2 * c1 x) (2 * c1' 0) 0 :=
      (hc1_deriv 0 ⟨by norm_num, by norm_num⟩).const_mul 2
    have hq := hnum.div hden (by rw [hc1_0]; positivity)
    convert hq using 1
    rw [hc1_0, hc1'_0]; simp only [s]; field_simp [ha.ne']; ring
  have hc2''_0 : HasDerivAt c2' (-(a ^ 2 - 1) ^ 2 / (4 * a ^ 3)) 0 := by
    have hnum : HasDerivAt (fun x => -(s + 1) + 2 * x) 2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).const_add (-(s + 1))
    have hden : HasDerivAt (fun x => 2 * c2 x) (2 * c2' 0) 0 :=
      (hc2_deriv 0 ⟨by norm_num, by norm_num⟩).const_mul 2
    have hq := hnum.div hden (by rw [hc2_0]; positivity)
    convert hq using 1
    rw [hc2_0, hc2'_0]; simp only [s]; field_simp [ha.ne']; ring
  -- Now define φ(t) = N3Fn p s t - M * D3Fn p s t and its exact first derivative φ1(t)
  set φ : ℝ → ℝ := fun t => N3Fn p s t - M * D3Fn p s t
  set φ1 : ℝ → ℝ := fun t =>
    p * (c1 t) ^ (p - 1) * c1' t +
    p * (c1 t + c2 t) ^ (p - 1) * (c1' t + c2' t) +
    p * (c2 t) ^ (p - 1) * c2' t -
    M * (p * (s + t) ^ (p - 1) * 1 + p * (s - t) ^ (p - 1) * (-1))
  have hφ_deriv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt φ (φ1 t) t := by
    intro t ht
    have hN1 := hasDerivAt_rpow_comp_first (p := p) (hc1_deriv t ht) (hc1_pos t ht)
    have h12 : HasDerivAt (fun x => c1 x + c2 x) (c1' t + c2' t) t :=
      (hc1_deriv t ht).add (hc2_deriv t ht)
    have hN2 := hasDerivAt_rpow_comp_first (f := fun x => c1 x + c2 x) (f' := fun x => c1' x +
      c2' x)
      (p := p) h12 (add_pos (hc1_pos t ht) (hc2_pos t ht))
    have hN3 := hasDerivAt_rpow_comp_first (p := p) (hc2_deriv t ht) (hc2_pos t ht)
    have hD1 := hasDerivAt_rpow_comp_first (f := fun x => s + x) (f' := fun _ => 1)
      (p := p) ((hasDerivAt_id t).const_add s) (by linarith [ht.1])
    have hD3 := hasDerivAt_rpow_comp_first (f := fun x => s - x) (f' := fun _ => -1)
      (p := p) (by simpa using (hasDerivAt_id t).const_sub s) (by linarith [ht.2])
    have hD := (hD1.add_const ((2 : ℝ) ^ p)).fun_add hD3
    have htot := ((hN1.fun_add hN2).fun_add hN3).fun_sub (hD.const_mul M)
    have hfun : (fun x => c1 x ^ p + (c1 x + c2 x) ^ p + c2 x ^ p -
        M * ((s + x) ^ p + 2 ^ p + (s - x) ^ p)) = φ := by
      funext x; simp only [φ, N3Fn, D3Fn, c1, c2]
    rw [hfun] at htot
    exact htot
  have hφ_0 : φ 0 = 0 := by
    simp only [φ, N3Fn, D3Fn, add_zero, sub_zero, mul_one, one_mul, s, Real.sqrt_sq ha.le, M]
    have hbal := hernandez_balance_eq hp0
    dsimp only at hbal
    have h2a : a + a = 2 * a := by ring
    rw [h2a]
    linarith
  have hφ1_0 : φ1 0 = 0 := by
    simp only [φ1, hc1_0, hc2_0, hc1'_0, hc2'_0, add_zero, sub_zero]
    ring
  -- Compute exact φ''(0) = N3(0) * gPitchfork p > 0!
  set N0 : ℝ := 2 * a ^ p + (2 * a) ^ p
  have hN0_pos : 0 < N0 := by positivity
  have hφ2_0 : HasDerivAt φ1 (N0 * gPitchfork p) 0 := by
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hA := hasDerivAt_rpow_comp_second (p := p) (hc1_deriv 0 h0_mem) hc1''_0 (hc1_pos 0 h0_mem)
    have h12_0 : HasDerivAt (fun x => c1 x + c2 x) (c1' 0 + c2' 0) 0 :=
      (hc1_deriv 0 h0_mem).add (hc2_deriv 0 h0_mem)
    have h12'_0 : HasDerivAt (fun x => c1' x + c2' x)
        (-(a ^ 2 - 1) ^ 2 / (4 * a ^ 3) + -(a ^ 2 - 1) ^ 2 / (4 * a ^ 3)) 0 :=
      hc1''_0.add hc2''_0
    have hB := hasDerivAt_rpow_comp_second (f := fun x => c1 x + c2 x) (f' := fun x => c1' x +
      c2' x)
      (p := p) h12_0 h12'_0 (add_pos (hc1_pos 0 h0_mem) (hc2_pos 0 h0_mem))
    have hC := hasDerivAt_rpow_comp_second (p := p) (hc2_deriv 0 h0_mem) hc2''_0 (hc2_pos 0 h0_mem)
    have hD1 := hasDerivAt_rpow_comp_second (f := fun x => s + x) (f' := fun _ => 1)
      (p := p) ((hasDerivAt_id (0 : ℝ)).const_add s) (hasDerivAt_const 0 (1 : ℝ)) (by linarith)
    have hD3 := hasDerivAt_rpow_comp_second (f := fun x => s - x) (f' := fun _ => -1)
      (p := p) (by simpa using (hasDerivAt_id (0 : ℝ)).const_sub s) (hasDerivAt_const 0 (-1 : ℝ))
        (by linarith)
    have htot := ((hA.add hB).add hC).sub ((hD1.add hD3).const_mul M)
    convert htot using 1
    -- Pure algebraic identity: φ''(0) = N0 * gPitchfork p!
    simp only [hc1_0, hc2_0, hc1'_0, hc2'_0, add_zero, sub_zero, s, M, N0]
    have hD0 : (2 : ℝ) ^ p + 2 * a ^ (2 * p) ≠ 0 := by positivity
    have hM_eq : hernandezLPPow p = (2 * a ^ p + (2 * a) ^ p) / ((2 : ℝ) ^ p + 2 * a ^ (2 *
      p)) := by
      have hbal : 2 * a ^ p + (2 * a) ^ p = hernandezLPPow p * (2 * (a ^ 2) ^ p + (2 : ℝ) ^ p) :=
        hernandez_balance_eq hp0
      have ha2p : (a ^ 2) ^ p = a ^ (2 * p) := by
        rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le]; norm_num
      rw [ha2p] at hbal
      rw [eq_div_iff hD0]; linarith
    have ha_pm1 : a ^ (p - 1) = a ^ (p - 4) * a ^ 3 := by
      rw [← Real.rpow_natCast a 3, ← Real.rpow_add ha]; congr 1; push_cast; ring
    have ha_pm2 : a ^ (p - 2) = a ^ (p - 4) * a ^ 2 := by
      rw [← Real.rpow_natCast a 2, ← Real.rpow_add ha]; congr 1; push_cast; ring
    have h2a_pm1 : (a + a) ^ (p - 1) = (2 : ℝ) ^ p / 2 * (a ^ (p - 4) * a ^ 3) := by
      rw [show a + a = 2 * a by ring, Real.mul_rpow (by norm_num) ha.le,
          Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one, ha_pm1]
    have ha2_pm2 : (a ^ 2) ^ (p - 2) = a ^ (2 * p - 4) := by
      rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le]; congr 1; push_cast; ring
    have hg_eq : gPitchfork p =
        p * (-a ^ (p - 4) * ((2 : ℝ) ^ p + 2 * a ^ (2 * p)) *
              ((2 : ℝ) ^ p * (a ^ 2 - 1) ^ 2 + 4 * (a ^ 4 + 1) - 2 * p * (a ^ 2 + 1) ^ 2) -
            8 * a ^ (2 * p - 4) * (2 * a ^ p + (2 * a) ^ p) * (p - 1)) /
          (4 * ((2 : ℝ) ^ p + 2 * a ^ (2 * p)) * (2 * a ^ p + (2 * a) ^ p)) := rfl
    rw [hg_eq, hM_eq, ha_pm1, ha_pm2, h2a_pm1, ha2_pm2]
    have hN0_ne : 2 * a ^ p + (2 * a) ^ p ≠ 0 := by positivity
    field_simp [ha.ne', hD0, hN0_ne]
    ring
  -- Step 3: From φ1(0) = 0 and φ1'(0) > 0, get δ > 0 with φ1 > 0 on (0, δ), then MVT!
  obtain ⟨δ, hδ, hφ1_pos⟩ := exists_pos_right_of_hasDerivAt_pos hφ2_0 hφ1_0 (mul_pos hN0_pos hg)
  set t0 : ℝ := min (δ / 2) (1 / 2)
  have ht0_pos : 0 < t0 := lt_min (by linarith) (by norm_num)
  have ht0_lt1 : t0 < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have ht0_ltδ : t0 < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hcont : ContinuousOn φ (Set.Icc 0 t0) := fun t ht =>
    (hφ_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ φ1 ht0_pos hcont
    (fun t ht => hφ_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hφ1_ξ : 0 < φ1 ξ := hφ1_pos ξ hξ.1 (by linarith [hξ.2, ht0_ltδ])
  rw [hφ_0, sub_zero, sub_zero] at hslope
  have hφ_t0_pos : 0 < φ t0 := (div_pos_iff_of_pos_right ht0_pos).mp (by linarith)
  have hgt : hernandezLPPow p * D3Fn p s t0 < N3Fn p s t0 := by
    simp only [φ, M] at hφ_t0_pos; linarith
  refine ⟨wit3Up s t0, wit3Vp s t0, wit3Um s t0, wit3Vm s t0, ?_⟩
  exact wit3_beats_of_N3_gt hp0 (by linarith) (by linarith) (by linarith) (by linarith) hgt

/-- **Theorem 3E Master Corollary:** Unifies Parts 1 & 2 into a single headline statement. -/
theorem mi09_thm3E_dim3_beats_hernandez_all_lt_pstar :
    ∃ pstar : ℝ,
      (14154 / 10000 : ℝ) < pstar ∧ pstar < (14155 / 10000 : ℝ) ∧
      gPitchfork pstar = 0 ∧
      (∀ p : ℝ, pstar < p → gPitchfork p < 0) ∧
      (∀ p : ℝ, 1 < p → p < pstar →
        ∃ u₁ v₁ u₂ v₂ : Fin 3 → ℝ,
          let A1 := realRank1 u₁ v₁
          let A2 := realRank1 u₂ v₂
          hernandezLP p * schattenP (symModulus_add_posSemidef A1 A2) p <
            schattenP (symModulus_posSemidef (A1 + A2)) p) := by
  obtain ⟨pstar, hlo, hhi, hz, hpos, hneg, _⟩ := mi09_thm3E_pitchfork_unique_threshold
  exact ⟨pstar, hlo, hhi, hz, hneg, fun p hp1 hpp =>
    mi09_thm3E_dim3_beats_hernandez_of_g_pos hp1 (hpos p hp1 hpp)⟩

/-! ### Concrete `p = 5/4` Real Rank-1 `3 × 3` Witness (Pure Integer Powers!) -/

private lemma rpow_five_fourths_ge {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (h : b ^ 4 ≤ x ^ 5) :
    b ≤ x ^ (5 / 4 : ℝ) := by
  have h1 : (b ^ (4 : ℕ)) ^ (1 / 4 : ℝ) ≤ (x ^ (5 : ℕ)) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) h (by norm_num)
  rw [← Real.rpow_natCast b 4, ← Real.rpow_mul hb,
      ← Real.rpow_natCast x 5, ← Real.rpow_mul hx] at h1
  norm_num at h1
  exact h1

private lemma rpow_five_fourths_le {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (h : x ^ 5 ≤ b ^ 4) :
    x ^ (5 / 4 : ℝ) ≤ b := by
  have h1 : (x ^ (5 : ℕ)) ^ (1 / 4 : ℝ) ≤ (b ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) h (by norm_num)
  rw [← Real.rpow_natCast b 4, ← Real.rpow_mul hb,
      ← Real.rpow_natCast x 5, ← Real.rpow_mul hx] at h1
  norm_num at h1
  exact h1

private lemma two_rpow_neg_eighth_le {k : ℕ} {b : ℝ} (hb : 0 < b) (h : 1 ≤ b ^ 8 * (2 : ℝ) ^ k) :
    (2 : ℝ) ^ (-(k : ℝ) / 8) ≤ b := by
  have h1 : (1 : ℝ) ≤ (b * (2 : ℝ) ^ ((k : ℝ) / 8)) ^ (8 : ℕ) := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((k : ℝ) / 8)) 8,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : (k : ℝ) / 8 * ((8 : ℕ) : ℝ) = (k : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]; exact h
  have h2 : (1 : ℝ) ≤ b * (2 : ℝ) ^ ((k : ℝ) / 8) := by
    by_contra hlt; push Not at hlt
    have hnn : 0 ≤ b * (2 : ℝ) ^ ((k : ℝ) / 8) := by positivity
    have hpow : (b * (2 : ℝ) ^ ((k : ℝ) / 8)) ^ (8 : ℕ) < 1 ^ (8 : ℕ) :=
      pow_lt_pow_left₀ hlt hnn (by norm_num)
    norm_num at hpow; linarith
  have h2pos : 0 < (2 : ℝ) ^ ((k : ℝ) / 8) := Real.rpow_pos_of_pos (by norm_num) _
  rw [show -(k : ℝ) / 8 = -((k : ℝ) / 8) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  exact (inv_le_iff_one_le_mul₀ h2pos).mpr (by linarith)

/-- **Theorem 3E Part 3 (Explicit Concrete `n = 3, m = 2` Rank-1 Witness at `p = 5/4`):**
The explicit rational-parameter rank-1 pair `wit3A1 (23/20) (2/5)`, `wit3A2 (23/20) (2/5)` strictly
beats `hernandezLP (5/4)` (proved unconditionally via pure 2nd/4th/5th/8th integer powers!). -/
theorem mi09_thm3E_dim3_witness_p_five_fourths :
    let A1 := wit3A1 (23 / 20) (2 / 5)
    let A2 := wit3A2 (23 / 20) (2 / 5)
    hernandezLP (5 / 4) * schattenP (symModulus_add_posSemidef A1 A2) (5 / 4) <
      schattenP (symModulus_posSemidef (A1 + A2)) (5 / 4) := by
  apply wit3_beats_of_N3_gt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold N3Fn D3Fn hernandezLPPow
  have hc1 : (147309 / 100000 : ℝ) ≤ Real.sqrt ((23 / 20 + 2 / 5) * (1 + 2 / 5)) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hc2 : (33541 / 50000 : ℝ) ≤ Real.sqrt ((1 - 2 / 5) * (23 / 20 - 2 / 5)) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hn1 : (10143 / 6250 : ℝ) ≤ (Real.sqrt ((23 / 20 + 2 / 5) * (1 + 2 / 5))) ^ (5 / 4 : ℝ) :=
    le_trans (rpow_five_fourths_ge (x := 147309 / 100000) (by norm_num) (by norm_num) (by norm_num))
      (Real.rpow_le_rpow (by norm_num) hc1 (by norm_num))
  have hn2 : (129711 / 50000 : ℝ) ≤
      (Real.sqrt ((23 / 20 + 2 / 5) * (1 + 2 / 5)) + Real.sqrt ((1 - 2 / 5) * (23 / 20 - 2 /
        5))) ^ (5 / 4 : ℝ) :=
    le_trans (rpow_five_fourths_ge (x := 147309 / 100000 + 33541 /
      50000) (by norm_num) (by norm_num) (by norm_num))
      (Real.rpow_le_rpow (by norm_num) (by linarith only [hc1, hc2]) (by norm_num))
  have hn3 : (60709 / 100000 : ℝ) ≤ (Real.sqrt ((1 - 2 / 5) * (23 / 20 - 2 / 5))) ^ (5 / 4 : ℝ) :=
    le_trans (rpow_five_fourths_ge (x := 33541 / 50000) (by norm_num) (by norm_num) (by norm_num))
      (Real.rpow_le_rpow (by norm_num) hc2 (by norm_num))
  have hd1 : (23 / 20 + 2 / 5 : ℝ) ^ (5 / 4 : ℝ) ≤ 43237 / 25000 :=
    rpow_five_fourths_le (by norm_num) (by norm_num) (by norm_num)
  have hd2 : (2 : ℝ) ^ (5 / 4 : ℝ) ≤ 118921 / 50000 :=
    rpow_five_fourths_le (by norm_num) (by norm_num) (by norm_num)
  have hd3 : (23 / 20 - 2 / 5 : ℝ) ^ (5 / 4 : ℝ) ≤ 17449 / 25000 :=
    rpow_five_fourths_le (by norm_num) (by norm_num) (by norm_num)
  have hr1 : (2 : ℝ) ^ (((5 / 4 : ℝ) - 3) / 2) ≤ 27263 / 50000 := by
    rw [show ((5 / 4 : ℝ) - 3) / 2 = -((7 : ℕ) : ℝ) / 8 by norm_num]
    exact two_rpow_neg_eighth_le (by norm_num) (by norm_num)
  have hr2 : (2 : ℝ) ^ (-((5 / 4 : ℝ) + 1) / 2) ≤ 45851 / 100000 := by
    rw [show -((5 / 4 : ℝ) + 1) / 2 = -((9 : ℕ) : ℝ) / 8 by norm_num]
    exact two_rpow_neg_eighth_le (by norm_num) (by norm_num)
  have hLp : (2 : ℝ) ^ (((5 / 4 : ℝ) - 3) / 2) + (2 : ℝ) ^ (-((5 / 4 : ℝ) + 1) / 2) ≤
      27263 / 50000 + 45851 / 100000 := add_le_add hr1 hr2
  have hD : (23 / 20 + 2 / 5 : ℝ) ^ (5 / 4 : ℝ) + (2 : ℝ) ^ (5 / 4 : ℝ) +
      (23 / 20 - 2 / 5 : ℝ) ^ (5 / 4 : ℝ) ≤ 43237 / 25000 + 118921 / 50000 + 17449 / 25000 := by
    linarith
  have hD_nn : 0 ≤ (23 / 20 + 2 / 5 : ℝ) ^ (5 / 4 : ℝ) + (2 : ℝ) ^ (5 / 4 : ℝ) +
      (23 / 20 - 2 / 5 : ℝ) ^ (5 / 4 : ℝ) := by positivity
  have hmul : ((2 : ℝ) ^ (((5 / 4 : ℝ) - 3) / 2) + (2 : ℝ) ^ (-((5 / 4 : ℝ) + 1) / 2)) *
      ((23 / 20 + 2 / 5 : ℝ) ^ (5 / 4 : ℝ) + (2 : ℝ) ^ (5 / 4 : ℝ) +
        (23 / 20 - 2 / 5 : ℝ) ^ (5 / 4 : ℝ)) ≤
      (27263 / 50000 + 45851 / 100000) * (43237 / 25000 + 118921 / 50000 + 17449 / 25000) :=
    mul_le_mul hLp hD hD_nn (by norm_num)
  have hN : (10143 / 6250 + 129711 / 50000 + 60709 / 100000 : ℝ) ≤
      (Real.sqrt ((23 / 20 + 2 / 5) * (1 + 2 / 5))) ^ (5 / 4 : ℝ) +
      (Real.sqrt ((23 / 20 + 2 / 5) * (1 + 2 / 5)) + Real.sqrt ((1 - 2 / 5) * (23 / 20 - 2 / 5))) ^
      (5 / 4 : ℝ) +
      (Real.sqrt ((1 - 2 / 5) * (23 / 20 - 2 / 5))) ^ (5 / 4 : ℝ) := by linarith
  have hgap : (27263 / 50000 + 45851 / 100000 : ℝ) *
      (43237 / 25000 + 118921 / 50000 + 17449 / 25000) <
      10143 / 6250 + 129711 / 50000 + 60709 / 100000 := by norm_num
  linarith

end PitchforkBifurcation

end MI09.Lower

end

end Papers.mi09_schatten_p_triangle
