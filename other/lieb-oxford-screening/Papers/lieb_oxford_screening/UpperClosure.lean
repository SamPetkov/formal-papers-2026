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

public import Papers.lieb_oxford_screening.CubicCMin
public import Papers.lieb_oxford_screening.NonSeparableVariance
public import Papers.lieb_oxford_screening.QuantileAndDip
public import Papers.lieb_oxford_screening.SingularityFreeOccupancy
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Exact Layer-Cake Assembly and Final Ion-Sphere Upper Closure (`C_LO ≤
1.450792756325144650505193072407`)

Author: Samuil Petkov

This module proves the algebraic layer-cake summation, two-case closure, monotone ion-sphere
cube-root conversion, and exact 35-digit rational arithmetic closure connecting the audited
exact-rational bin/ODE certificate (`lts/run.py`) and Pálsson's Lean-4-verified physical closure
(`arXiv:2612.12980v1`, `T2L0Statement`) to our certified 30-decimal upper endpoint:

1. `bin_packing_assembly`:
   Per-bin division by `c_{L,hi} > 0` and weighting by `w_m ∈ [0, 1]`.
2. `layer_cake_finite_assembly`:
   Finite Tonelli summation over `M` disjoint layer-cake bins coupled with the 1D variance ODE
   reserve `J - (3/8) Var ≥ ∑_m Φ_m V_m + c_{T,tot} T`, yielding `(∑_m dI_m) I ≤ J - (3/8) Var + L`.
3. `two_case_closure`:
   Unconditional combination of Case 1 (`η_T ≥ ε₀`) and Case 2 (`η_T < ε₀`), proving
   `min ((4/3) ε₀ λ_{T,1}) I_tot * I ≤ J - (3/8) Var + L`.
4. `ion_sphere_upper_closure`:
   Monotone cube-root conversion from Pálsson's physical closure
   `C_LO ≤ (9/10 - δ) (4 π / 3)^(1/3)` and `((9/10 - δ_lo)³) (4 π_hi / 3) ≤ C_hi³` to `C_LO ≤ C_hi`.
5. `deltaCertLo_eq`, `deltaCertLo_le_case1`, `certified_cube_ineq`, `certified_beats_pr301894`,
   and `certified_upper_endpoint_closure`:
   Exact kernel verification of the 10-bin sum `δ_lo = 1.420402887517566... × 10⁻⁹`, the
   35-digit Machin `π` cube inequality, strict improvement over PR #301894
   (`1.450792758431319697673174357680`), and the final upper bound
   `C_LO ≤ 1.450792756325144650505193072407`.
-/

namespace Papers.lieb_oxford_screening

@[expose] public section

namespace LiebOxford

open scoped BigOperators

/-! ### 1. Layer-Cake Bin Assembly and Two-Case Unconditional Closure (Section 5.3) -/

/-- Per-bin uniform packing rearrangement (Section 5.3): dividing the uniform-on-bin packing
inequality `cI * W₀ * I ≤ Hv * W₂ * V_m + HT * W₀ * T + cL * L_bin` by `cL > 0` and scaling by
`w_m ≥ 0` yields the bin contribution to `L`. -/
theorem bin_packing_assembly {wm W₀ W₂ cI Hv HT cL I Vm T Lbin : ℝ}
    (hwm : 0 ≤ wm) (hcL : 0 < cL)
    (hpack : cI * W₀ * I ≤ Hv * W₂ * Vm + HT * W₀ * T + cL * Lbin) :
    (wm * W₀ * (cI / cL)) * I - (wm * W₂ * (Hv / cL)) * Vm - (wm * W₀ * (HT / cL)) * T ≤
      wm * Lbin := by
  have hscale : 0 ≤ wm / cL := div_nonneg hwm (le_of_lt hcL)
  have hmul := mul_le_mul_of_nonneg_left hpack hscale
  have hlhs : (wm / cL) * (cI * W₀ * I) = (wm * W₀ * (cI / cL)) * I := by
    ring
  have hrhs : (wm / cL) * (Hv * W₂ * Vm + HT * W₀ * T + cL * Lbin) =
      (wm * W₂ * (Hv / cL)) * Vm + (wm * W₀ * (HT / cL)) * T + wm * Lbin := by
    field_simp [hcL.ne']
  linarith

/-- **Finite Tonelli Layer-Cake Assembly (Section 5.3, eqs. 5.8–5.9).**
Summing `M` disjoint layer-cake bins against the coupled 1D variance ODE reserve
`J - (3/8) Var ≥ ∑_m phi_m V_m + cT_tot * T` gives `(∑_m dI_m) * I ≤ (J - (3/8) Var) + L`. -/
theorem layer_cake_finite_assembly (M : ℕ)
    (dI phi dT Vm Lbin : ℕ → ℝ) (I T J Var L : ℝ)
    (hbin : ∀ m ∈ Finset.range M, dI m * I - phi m * Vm m - dT m * T ≤ Lbin m)
    (htonelli : ∑ m ∈ Finset.range M, Lbin m ≤ L)
    (hode : (∑ m ∈ Finset.range M, phi m * Vm m) + (∑ m ∈ Finset.range M, dT m) * T ≤
      J - (3 / 8 : ℝ) * Var) :
    (∑ m ∈ Finset.range M, dI m) * I ≤ (J - (3 / 8 : ℝ) * Var) + L := by
  have hsum :
      ∑ m ∈ Finset.range M, (dI m * I - phi m * Vm m - dT m * T) ≤
        ∑ m ∈ Finset.range M, Lbin m :=
    Finset.sum_le_sum hbin
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul] at hsum
  linarith

/-- **Unconditional Two-Case Closure (Lemmas 3.2 & Section 5.3):**
Combining Case 1 (`3 T / (4 I) ≥ ε₀`) and Case 2 (`3 T / (4 I) < ε₀`) yields
`min ((4/3) ε₀ λ_{T,1}) I_tot * I ≤ (J - (3/8) Var) + L` unconditionally for every `I > 0`. -/
theorem two_case_closure {I T eps0 lamT1 Itot J Var L : ℝ}
    (hI : 0 < I) (hlam : 0 ≤ lamT1) (hL_nn : 0 ≤ L)
    (hcase1_ode : lamT1 * T ≤ J - (3 / 8 : ℝ) * Var)
    (hcase2 : 3 * T / (4 * I) < eps0 → Itot * I ≤ (J - (3 / 8 : ℝ) * Var) + L) :
    min ((4 / 3 : ℝ) * eps0 * lamT1) Itot * I ≤ (J - (3 / 8 : ℝ) * Var) + L := by
  by_cases h1 : eps0 ≤ 3 * T / (4 * I)
  · have hc1 : (4 / 3 : ℝ) * eps0 * lamT1 * I ≤ J - (3 / 8 : ℝ) * Var :=
      case1_closure hI hlam h1 hcase1_ode
    have hmin : min ((4 / 3 : ℝ) * eps0 * lamT1) Itot * I ≤ (4 / 3 : ℝ) * eps0 * lamT1 * I :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt hI)
    linarith
  · push Not at h1
    have hc2 : Itot * I ≤ (J - (3 / 8 : ℝ) * Var) + L := hcase2 h1
    have hmin : min ((4 / 3 : ℝ) * eps0 * lamT1) Itot * I ≤ Itot * I :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hI)
    linarith

/-! ### 2. Monotone Ion-Sphere Cube-Root Conversion -/

/-- Monotone real cube comparison: for `0 ≤ a`, `0 ≤ b`, `a³ ≤ b³` implies `a ≤ b`. -/
lemma le_of_cube_le_cube {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hcube : a ^ 3 ≤ b ^ 3) :
    a ≤ b := by
  by_contra hlt
  push Not at hlt
  have hdiff : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
  have hpos : 0 < (a - b) * (a ^ 2 + a * b + b ^ 2) :=
    mul_pos (by linarith) (by nlinarith)
  linarith

/-- **Ion-Sphere Physical-to-Raw Upper Closure (Section 5.3):**
From Pálsson's physical closure `C_LO ≤ (9/10 - δ) (4 π / 3)^(1/3)` together with
`δ_lo ≤ δ ≤ 9/10`, `0 < π ≤ π_hi`, and the exact rational cube inequality
`(9/10 - δ_lo)³ (4 π_hi / 3) ≤ C_hi³`, concludes `C_LO ≤ C_hi`. -/
theorem ion_sphere_upper_closure {C_LO δ δ_lo pi pi_hi C_hi : ℝ}
    (hδ_le : δ ≤ (9 : ℝ) / 10) (hδ_lo : δ_lo ≤ δ)
    (hpi_pos : 0 < pi) (hpi_le : pi ≤ pi_hi)
    (hChi_nn : 0 ≤ C_hi)
    (hpalsson : C_LO ≤ ((9 : ℝ) / 10 - δ) * ((4 * pi / 3) ^ ((1 : ℝ) / 3)))
    (hcube : ((9 : ℝ) / 10 - δ_lo) ^ 3 * (4 * pi_hi / 3) ≤ C_hi ^ 3) :
    C_LO ≤ C_hi := by
  have hfac_nn : 0 ≤ (9 : ℝ) / 10 - δ := sub_nonneg.mpr hδ_le
  have h4pi_pos : 0 < 4 * pi / 3 := by positivity
  have hrpow_pos : 0 < (4 * pi / 3) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos h4pi_pos _
  have hrhs_nn : 0 ≤ ((9 : ℝ) / 10 - δ) * ((4 * pi / 3) ^ ((1 : ℝ) / 3)) :=
    mul_nonneg hfac_nn (le_of_lt hrpow_pos)
  have hrpow_cube : ((4 * pi / 3) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 4 * pi / 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt h4pi_pos)]
    have hexp : ((1 : ℝ) / 3) * (3 : ℕ) = 1 := by norm_num
    rw [hexp, Real.rpow_one]
  have hcube_lhs : (((9 : ℝ) / 10 - δ) * ((4 * pi / 3) ^ ((1 : ℝ) / 3))) ^ 3 ≤ C_hi ^ 3 := by
    rw [mul_pow, hrpow_cube]
    have h9δ : (9 : ℝ) / 10 - δ ≤ (9 : ℝ) / 10 - δ_lo := by linarith
    have hpow_le : ((9 : ℝ) / 10 - δ) ^ 3 ≤ ((9 : ℝ) / 10 - δ_lo) ^ 3 :=
      pow_le_pow_left₀ hfac_nn h9δ 3
    have hpi4 : 4 * pi / 3 ≤ 4 * pi_hi / 3 := by linarith
    have hmul : ((9 : ℝ) / 10 - δ) ^ 3 * (4 * pi / 3) ≤
        ((9 : ℝ) / 10 - δ_lo) ^ 3 * (4 * pi_hi / 3) :=
      mul_le_mul hpow_le hpi4 (le_of_lt h4pi_pos) (pow_nonneg (by linarith) 3)
    exact le_trans hmul hcube
  exact le_trans hpalsson (le_of_cube_le_cube hrhs_nn hChi_nn hcube_lhs)

/-! ### 3. Exact 10-Bin Rational Certificate & 30-Decimal Upper Endpoint Closure -/

/-- Exact 36-decimal downward floors of the 10 certified layer-cake bin contributions
`w_m W_{0,m} (c_{I,lo,m} / c_{L,hi,m})` on `z ∈ [0.9920, 1.0000]` from `lts/run.py`. -/
noncomputable def binDeltaLoNat : ℕ → ℝ
  | 0 => (217222431995423952852481877 : ℝ) / 10 ^ 36
  | 1 => (251345035182029611323686793 : ℝ) / 10 ^ 36
  | 2 => (242483246654806790233963827 : ℝ) / 10 ^ 36
  | 3 => (233218316891127719089885011 : ℝ) / 10 ^ 36
  | 4 => (195824548396234047296433450 : ℝ) / 10 ^ 36
  | 5 => (149868963649997818593529135 : ℝ) / 10 ^ 36
  | 6 => (55228240077009240415424426 : ℝ) / 10 ^ 36
  | 7 => (41194551456855421196509284 : ℝ) / 10 ^ 36
  | 8 => (25052724031631954489957479 : ℝ) / 10 ^ 36
  | 9 => (8964829182449530534760783 : ℝ) / 10 ^ 36
  | _ => 0

/-- Total certified normalized decrement floor `δ_lo = ∑_{m=0}^9 binDeltaLoNat m`. -/
noncomputable def deltaCertLo : ℝ :=
  ∑ m ∈ Finset.range 10, binDeltaLoNat m

/-- 35-decimal rational upper bound on `π` certified by Machin's alternating series in `lts/run.py`.
-/
noncomputable def piHiCert : ℝ :=
  (314159265358979323846264338327950289 : ℝ) / 10 ^ 35

/-- Our certified 30-decimal upper endpoint `1.450792756325144650505193072407` in atomic units. -/
noncomputable def upperCert : ℝ :=
  (1450792756325144650505193072407 : ℝ) / 10 ^ 30

/-- Prior frontier upper endpoint from open-math-agents PR #301894. -/
noncomputable def pr301894Upper : ℝ :=
  (1450792758431319697673174357680 : ℝ) / 10 ^ 30

/-- Exact kernel evaluation of the 10-bin sum `deltaCertLo`. -/
theorem deltaCertLo_eq :
    deltaCertLo = (1420402887517566086026632065 : ℝ) / 10 ^ 36 := by
  unfold deltaCertLo
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  simp only [binDeltaLoNat]
  norm_num

/-- `deltaCertLo` is strictly smaller than the Case 1 reserve `1 / 15000000`, so Case 2 governs
`min (δ_case1, I_tot)`. -/
theorem deltaCertLo_le_case1 :
    deltaCertLo ≤ (4 / 3 : ℝ) * ((1 : ℝ) / 10000) * ((1 : ℝ) / 2000) := by
  rw [deltaCertLo_eq]
  norm_num

/-- Exact 35-digit rational cube inequality certifying `upperCert =
    1.450792756325144650505193072407`. -/
theorem certified_cube_ineq :
    ((9 : ℝ) / 10 - deltaCertLo) ^ 3 * (4 * piHiCert / 3) < upperCert ^ 3 := by
  rw [deltaCertLo_eq]
  unfold piHiCert upperCert
  norm_num

/-- Strict improvement of `upperCert` over PR #301894 (`1.450792758431319697673174357680`). -/
theorem certified_beats_pr301894 : upperCert < pr301894Upper := by
  unfold upperCert pr301894Upper
  norm_num

/-- **Master Upper-Bound Closure Theorem:**
Given Pálsson's physical-to-raw closure (`C_LO ≤ (9/10 - δ) (4 π / 3)^(1/3)`), Machin's
upper enclosure `0 < π ≤ piHiCert`, and a normalized decrement `δ ≤ 9/10` bounded below by
`min (δ_case1, ∑_{m=0}^9 dI_m)` with `binDeltaLoNat m ≤ dI m` for each of the 10 layer-cake bins,
concludes `C_LO ≤ 1.450792756325144650505193072407`. -/
theorem certified_upper_endpoint_closure {C_LO δ pi : ℝ} {dI : ℕ → ℝ}
    (hδ_le : δ ≤ (9 : ℝ) / 10)
    (hbins : ∀ m ∈ Finset.range 10, binDeltaLoNat m ≤ dI m)
    (hδ_ge : min ((4 / 3 : ℝ) * ((1 : ℝ) / 10000) * ((1 : ℝ) / 2000))
      (∑ m ∈ Finset.range 10, dI m) ≤ δ)
    (hpi_pos : 0 < pi)
    (hpi_le : pi ≤ piHiCert)
    (hpalsson : C_LO ≤ ((9 : ℝ) / 10 - δ) * ((4 * pi / 3) ^ ((1 : ℝ) / 3))) :
    C_LO ≤ upperCert := by
  have hsum_ge : deltaCertLo ≤ ∑ m ∈ Finset.range 10, dI m :=
    Finset.sum_le_sum hbins
  have hδ_lo : deltaCertLo ≤ δ :=
    le_trans (le_min deltaCertLo_le_case1 hsum_ge) hδ_ge
  have hChi_nn : 0 ≤ upperCert := by
    unfold upperCert
    norm_num
  exact ion_sphere_upper_closure hδ_le hδ_lo hpi_pos hpi_le hChi_nn hpalsson
    (le_of_lt certified_cube_ineq)

end LiebOxford

end

end Papers.lieb_oxford_screening
