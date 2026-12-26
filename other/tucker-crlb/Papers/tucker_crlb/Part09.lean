module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "General-Rank Intrinsic Cramér–Rao Lower Bounds and Curvature Geometry on Tucker
Manifolds",
Hexagon 2612.01057v1 (30 November 2026), https://hexagonmath.org/2612.01057v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/tucker-crlb-lean/tree/d0de2c50a5c798576f5e88943bd70189560ae060
-/

public import Papers.tucker_crlb.Part08

/-!
# General-Rank Intrinsic Cramér–Rao Lower Bounds and Curvature Geometry on Tucker Manifolds (Part
9)

Part 9 of 13 of the Lean 4 formalization of Hexagon `2612.01057v1`.
-/

namespace Papers.tucker_crlb

@[expose] public section

open scoped BigOperators Matrix ENNReal
open Finset Filter Topology
namespace SolveAll.TuckerManifoldIntrinsicCRLB
section ObservationModel

/-- Fundamental theorem: the product of any two `L²(P_{T₀})` estimators is integrable against
`obsDens T₀`. -/
lemma isL2_isLebInt_mul {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    {T₀ : Tensor d} {σ : ℝ} (hσ : 0 < σ) {f h : Sample d n → ℝ}
    (hf : IsL2 T₀ σ f) (hh : IsL2 T₀ σ h) (ω : Fin n → TensorIdx d) :
    IsLebInt (fun y : Fin n → ℝ =>
      f (fun t => (ω t, y t)) * h (fun t => (ω t, y t)) * obsDens T₀ σ ω y) := by
  have hf_lt := isL2_upperInt_sq_lt_top hσ hf ω
  have hh_lt := isL2_upperInt_sq_lt_top hσ hh ω
  set Mf :=
    (upperInt (fun y => ENNReal.ofReal ((f (fun t => (ω t, y t))) ^ 2 * obsDens T₀ σ ω y))).toReal
  set Mh :=
    (upperInt (fun y => ENNReal.ofReal ((h (fun t => (ω t, y t))) ^ 2 * obsDens T₀ σ ω y))).toReal
  have hMf_nn : 0 ≤ Mf := ENNReal.toReal_nonneg
  have hMh_nn : 0 ≤ Mh := ENNReal.toReal_nonneg
  have hMf_eq : ENNReal.ofReal Mf =
    upperInt (fun y => ENNReal.ofReal ((f (fun t => (ω t, y t))) ^ 2 * obsDens T₀ σ ω y)) :=
    ENNReal.ofReal_toReal hf_lt.ne
  have hMh_eq : ENNReal.ofReal Mh =
    upperInt (fun y => ENNReal.ofReal ((h (fun t => (ω t, y t))) ^ 2 * obsDens T₀ σ ω y)) :=
    ENNReal.ofReal_toReal hh_lt.ne
  refine isLebInt_of_approx_isLebInt fun ε hε => ?_
  let η : ℝ := ε / (6 * (Mf + Mh + 2))
  have hη_pos : 0 < η := div_pos hε (by linarith)
  let δ : ℝ := min 1 (min (ε / 6) (ε * η / 6))
  have hδ_pos : 0 < δ :=
    lt_min one_pos (lt_min (by linarith) (div_pos (mul_pos hε hη_pos) (by norm_num)))
  obtain ⟨Lf, hLf⟩ := hf ω δ hδ_pos
  obtain ⟨Lh, hLh⟩ := hh ω δ hδ_pos
  refine ⟨fun y => evalStep (mulStep Lf Lh) y * obsDens T₀ σ ω y,
    isLebInt_evalStep_mul_obsDens T₀ hσ ω (mulStep Lf Lh), ?_⟩
  have hpt : ∀ y : Fin n → ℝ,
      ENNReal.ofReal |f (fun t => (ω t, y t)) * h (fun t => (ω t, y t)) * obsDens T₀ σ ω y -
        evalStep (mulStep Lf Lh) y * obsDens T₀ σ ω y| ≤
      ENNReal.ofReal (1 / 2 + (2 * η)⁻¹) *
        ENNReal.ofReal ((f (fun t => (ω t, y t)) - evalStep Lf y) ^ 2 * obsDens T₀ σ ω y) +
      (ENNReal.ofReal (1 / 2 + (2 * η)⁻¹) *
        ENNReal.ofReal ((h (fun t => (ω t, y t)) - evalStep Lh y) ^ 2 * obsDens T₀ σ ω y) +
      (ENNReal.ofReal (η / 2) * ENNReal.ofReal ((evalStep Lh y) ^ 2 * obsDens T₀ σ ω y) +
       ENNReal.ofReal (η / 2) * ENNReal.ofReal ((evalStep Lf y) ^ 2 * obsDens T₀ σ ω y))) := by
    intro y
    have hw : 0 < obsDens T₀ σ ω y := obsDens_pos T₀ hσ ω y
    rw [evalStep_mulStep, ← sub_mul, abs_mul, abs_of_pos hw]
    set a := f (fun t => (ω t, y t)) - evalStep Lf y
    set b := h (fun t => (ω t, y t)) - evalStep Lh y
    set sf := evalStep Lf y
    set sh := evalStep Lh y
    have hsplit : f (fun t => (ω t, y t)) * h (fun t => (ω t, y t)) - sf * sh =
        a * b + a * sh + sf * b := by dsimp only [a, b, sf, sh]; ring
    have ham1 : |a * b| ≤ (1 / 2) * a ^ 2 + (1 / 2) * b ^ 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
    have ham2 : |a * sh| ≤ (2 * η)⁻¹ * a ^ 2 + (η / 2) * sh ^ 2 := by
      rw [abs_mul]
      have hsq : 0 ≤ (|a| / Real.sqrt η - |sh| * Real.sqrt η) ^ 2 := sq_nonneg _
      have hrt : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη_pos).ne'
      have hrt2 : (Real.sqrt η) ^ 2 = η := Real.sq_sqrt hη_pos.le
      have hexp : (|a| / Real.sqrt η - |sh| * Real.sqrt η) ^ 2 =
          a ^ 2 / η - 2 * |a| * |sh| + η * sh ^ 2 := by
        rw [sub_sq, div_pow, mul_pow, hrt2, sq_abs, sq_abs]
        field_simp [hrt]
      have h2η : (2 * η)⁻¹ * a ^ 2 = a ^ 2 / η / 2 := by field_simp [hη_pos.ne']
      linarith
    have ham3 : |sf * b| ≤ (2 * η)⁻¹ * b ^ 2 + (η / 2) * sf ^ 2 := by
      rw [abs_mul]
      have hsq : 0 ≤ (|b| / Real.sqrt η - |sf| * Real.sqrt η) ^ 2 := sq_nonneg _
      have hrt : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη_pos).ne'
      have hrt2 : (Real.sqrt η) ^ 2 = η := Real.sq_sqrt hη_pos.le
      have hexp : (|b| / Real.sqrt η - |sf| * Real.sqrt η) ^ 2 =
          b ^ 2 / η - 2 * |b| * |sf| + η * sf ^ 2 := by
        rw [sub_sq, div_pow, mul_pow, hrt2, sq_abs, sq_abs]
        field_simp [hrt]
      have h2η : (2 * η)⁻¹ * b ^ 2 = b ^ 2 / η / 2 := by field_simp [hη_pos.ne']
      linarith
    have hcomb : |f (fun t => (ω t, y t)) * h (fun t => (ω t, y t)) - sf * sh| ≤
        (1 / 2 + (2 * η)⁻¹) * a ^ 2 + (1 / 2 + (2 * η)⁻¹) * b ^ 2 +
        (η / 2) * sh ^ 2 + (η / 2) * sf ^ 2 := by
      rw [hsplit]
      have htri1 := abs_add_le (a * b + a * sh) (sf * b)
      have htri2 := abs_add_le (a * b) (a * sh)
      linarith
    have hc1 : 0 ≤ 1 / 2 + (2 * η)⁻¹ := by positivity
    have hc2 : 0 ≤ η / 2 := by positivity
    rw [← ENNReal.ofReal_mul hc1, ← ENNReal.ofReal_mul hc1, ← ENNReal.ofReal_mul hc2,
      ← ENNReal.ofReal_mul hc2, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith
  have hsf_ub : upperInt (fun y => ENNReal.ofReal ((evalStep Lf y) ^ 2 * obsDens T₀ σ ω y)) ≤
      ENNReal.ofReal (2 * Mf + 2 * δ) := by
    have ht : ∀ y, ENNReal.ofReal ((evalStep Lf y) ^ 2 * obsDens T₀ σ ω y) ≤
        ENNReal.ofReal 2 * ENNReal.ofReal ((f (fun t => (ω t, y t))) ^ 2 * obsDens T₀ σ ω y) +
        ENNReal.ofReal 2 *
          ENNReal.ofReal ((f (fun t => (ω t, y t)) - evalStep Lf y) ^ 2 * obsDens T₀ σ ω y) := by
      intro y
      have hw := obsDens_pos T₀ hσ ω y
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : (evalStep Lf y) ^ 2 ≤
        2 * (f (fun t => (ω t, y t))) ^ 2 + 2 * (f (fun t => (ω t, y t)) - evalStep Lf y) ^ 2 := by
        nlinarith [sq_nonneg (evalStep Lf y - 2 * f (fun t => (ω t, y t)))]
      nlinarith
    calc upperInt (fun y => ENNReal.ofReal ((evalStep Lf y) ^ 2 * obsDens T₀ σ ω y))
        ≤ ENNReal.ofReal 2 *
          upperInt (fun y => ENNReal.ofReal ((f (fun t => (ω t, y t))) ^ 2 * obsDens T₀ σ ω y)) +
          ENNReal.ofReal 2 *
            upperInt (fun y =>
            ENNReal.ofReal ((f (fun t => (ω t, y t)) - evalStep Lf y) ^ 2 * obsDens T₀ σ ω y)) :=
          le_trans (upperInt_mono ht) (le_trans (upperInt_add_le _ _)
            (add_le_add (upperInt_smul_le (by norm_num) _) (upperInt_smul_le (by norm_num) _)))
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal Mf + ENNReal.ofReal 2 * ENNReal.ofReal δ :=
          add_le_add (mul_le_mul_right hMf_eq.ge _) (mul_le_mul_right hLf.le _)
      _ = ENNReal.ofReal (2 * Mf + 2 * δ) := by
          rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hsh_ub : upperInt (fun y => ENNReal.ofReal ((evalStep Lh y) ^ 2 * obsDens T₀ σ ω y)) ≤
      ENNReal.ofReal (2 * Mh + 2 * δ) := by
    have ht : ∀ y, ENNReal.ofReal ((evalStep Lh y) ^ 2 * obsDens T₀ σ ω y) ≤
        ENNReal.ofReal 2 * ENNReal.ofReal ((h (fun t => (ω t, y t))) ^ 2 * obsDens T₀ σ ω y) +
        ENNReal.ofReal 2 *
          ENNReal.ofReal ((h (fun t => (ω t, y t)) - evalStep Lh y) ^ 2 * obsDens T₀ σ ω y) := by
      intro y
      have hw := obsDens_pos T₀ hσ ω y
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : (evalStep Lh y) ^ 2 ≤
        2 * (h (fun t => (ω t, y t))) ^ 2 + 2 * (h (fun t => (ω t, y t)) - evalStep Lh y) ^ 2 := by
        nlinarith [sq_nonneg (evalStep Lh y - 2 * h (fun t => (ω t, y t)))]
      nlinarith
    calc upperInt (fun y => ENNReal.ofReal ((evalStep Lh y) ^ 2 * obsDens T₀ σ ω y))
        ≤ ENNReal.ofReal 2 *
          upperInt (fun y => ENNReal.ofReal ((h (fun t => (ω t, y t))) ^ 2 * obsDens T₀ σ ω y)) +
          ENNReal.ofReal 2 *
            upperInt (fun y =>
            ENNReal.ofReal ((h (fun t => (ω t, y t)) - evalStep Lh y) ^ 2 * obsDens T₀ σ ω y)) :=
          le_trans (upperInt_mono ht) (le_trans (upperInt_add_le _ _)
            (add_le_add (upperInt_smul_le (by norm_num) _) (upperInt_smul_le (by norm_num) _)))
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal Mh + ENNReal.ofReal 2 * ENNReal.ofReal δ :=
          add_le_add (mul_le_mul_right hMh_eq.ge _) (mul_le_mul_right hLh.le _)
      _ = ENNReal.ofReal (2 * Mh + 2 * δ) := by
          rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hc1 : 0 ≤ 1 / 2 + (2 * η)⁻¹ := by positivity
  have hc2 : 0 ≤ η / 2 := by positivity
  have hle_sum :
    upperInt (fun y =>
    ENNReal.ofReal |f (fun t => (ω t, y t)) * h (fun t => (ω t, y t)) * obsDens T₀ σ ω y -
        evalStep (mulStep Lf Lh) y * obsDens T₀ σ ω y|) ≤
      ENNReal.ofReal ((1 / 2 + (2 * η)⁻¹) * δ + (1 / 2 + (2 * η)⁻¹) * δ +
        (η / 2) * (2 * Mh + 2 * δ) + (η / 2) * (2 * Mf + 2 * δ)) := by
    have h1 := le_trans (upperInt_mono hpt) (upperInt_add_le _ _)
    have h2 := upperInt_add_le
      (fun y =>
        ENNReal.ofReal (1 / 2 + (2 * η)⁻¹) *
        ENNReal.ofReal ((h (fun t => (ω t, y t)) - evalStep Lh y) ^ 2 * obsDens T₀ σ ω y))
      (fun y => ENNReal.ofReal (η / 2) * ENNReal.ofReal ((evalStep Lh y) ^ 2 * obsDens T₀ σ ω y) +
                ENNReal.ofReal (η / 2) * ENNReal.ofReal ((evalStep Lf y) ^ 2 * obsDens T₀ σ ω y))
    have h3 := upperInt_add_le
      (fun y => ENNReal.ofReal (η / 2) * ENNReal.ofReal ((evalStep Lh y) ^ 2 * obsDens T₀ σ ω y))
      (fun y => ENNReal.ofReal (η / 2) * ENNReal.ofReal ((evalStep Lf y) ^ 2 * obsDens T₀ σ ω y))
    have ha := le_trans (upperInt_smul_le hc1 _) (mul_le_mul_right hLf.le _)
    have hb := le_trans (upperInt_smul_le hc1 _) (mul_le_mul_right hLh.le _)
    have hc := le_trans (upperInt_smul_le hc2 _) (mul_le_mul_right hsh_ub _)
    have hd := le_trans (upperInt_smul_le hc2 _) (mul_le_mul_right hsf_ub _)
    have hcomb :=
      le_trans h1 (add_le_add ha (le_trans h2 (add_le_add hb (le_trans h3 (add_le_add hc hd)))))
    refine le_trans hcomb ?_
    rw [← ENNReal.ofReal_mul hc1, ← ENNReal.ofReal_mul hc2, ← ENNReal.ofReal_mul hc2,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_; ring_nf; exact le_rfl
  refine lt_of_le_of_lt hle_sum ((ENNReal.ofReal_lt_ofReal_iff hε).mpr ?_)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ ε / 6 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ3 : δ ≤ ε * η / 6 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hinv_δ : (2 * η)⁻¹ * δ ≤ ε / 12 := by
    have hmul := mul_le_mul_of_nonneg_left hδ3 (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * η))
    have hcancel : (2 * η)⁻¹ * (ε * η / 6) = ε / 12 := by field_simp [hη_pos.ne']; norm_num
    linarith
  have hη_bound : η * (Mf + Mh + 2) = ε / 6 := by
    dsimp only [η]; field_simp [(by linarith : Mf + Mh + 2 ≠ 0)]
  nlinarith only [hε, hη_pos, hδ_pos, hδ1, hδ2, hinv_δ, hη_bound, hMf_nn, hMh_nn]

/-- 1D weighted `L²` approximation helper for continuous functions with linear-exponential growth.
-/
lemma isL2_1d_continuous_exp_growth {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) (ψ : ℝ → ℝ)
    (hψ_cont : Continuous ψ)
    (hψ_grow : ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ x : ℝ, |ψ x| ≤ C * realExp (A * |x|)) :
    upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal ((ψ (y 0)) ^ 2 * gaussDens μ σ (y 0))) < ⊤ ∧
    ∀ δ > 0, ∃ L : List (ℝ × Box 1),
      upperInt (fun y : Fin 1 → ℝ =>
        ENNReal.ofReal ((ψ (y 0) - evalStep L y) ^ 2 * gaussDens μ σ (y 0))) <
        ENNReal.ofReal δ := by
  obtain ⟨C, A, hC, hA, hψ_dom⟩ := hψ_grow
  have hdom_sq : ∃ K > 0, ∀ x : ℝ, (ψ x) ^ 2 * gaussDens μ σ x ≤ K * realExp (-|x|) := by
    have hα : 0 < (2 * σ ^ 2)⁻¹ := inv_pos.mpr (by positivity)
    let β : ℝ := 2 * A + |μ| / σ ^ 2
    obtain ⟨D, hD, hquad⟩ := realExp_quad_dom hα β
    let K : ℝ := (C ^ 2 + 1) * (gaussZ * σ)⁻¹ * realExp (-(μ ^ 2) / (2 * σ ^ 2)) * D
    have hK_pos : 0 < K := by
      dsimp only [K]; have := gaussZ_pos; have := realExp_pos (-(μ ^ 2) / (2 * σ ^ 2)); positivity
    refine ⟨K, hK_pos, fun x => ?_⟩
    have hψ2 : (ψ x) ^ 2 ≤ (C ^ 2 + 1) * realExp (2 * A * |x|) := by
      have h1 := hψ_dom x
      have hsq : (ψ x) ^ 2 ≤ (C * realExp (A * |x|)) ^ 2 := by
        rw [← sq_abs (ψ x)]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hexp2 : (realExp (A * |x|)) ^ 2 = realExp (2 * A * |x|) := by
        rw [sq, ← realExp_add]; congr 1; ring
      rw [mul_pow, hexp2] at hsq
      nlinarith [realExp_pos (2 * A * |x|)]
    have hgd : gaussDens μ σ x ≤ (gaussZ * σ)⁻¹ * realExp (-(μ ^ 2) / (2 * σ ^ 2)) *
        realExp (-(2 * σ ^ 2)⁻¹ * x ^ 2 + (|μ| / σ ^ 2) * |x|) := by
      unfold gaussDens
      rw [mul_assoc, ← realExp_add]
      refine mul_le_mul_of_nonneg_left (realExp_mono ?_) (inv_nonneg.mpr (mul_pos gaussZ_pos hσ).le)
      have hxm : x * μ ≤ |x| * |μ| := by
        have := le_abs_self (x * μ); rwa [abs_mul] at this
      have halg : -(x - μ) ^ 2 / (2 * σ ^ 2) =
        -(μ ^ 2) / (2 * σ ^ 2) + (-(2 * σ ^ 2)⁻¹ * x ^ 2 + (x * μ) / σ ^ 2) := by
        field_simp [hσ.ne']; ring
      rw [halg]
      have hdiv : x * μ / σ ^ 2 ≤ |μ| / σ ^ 2 * |x| := by
        rw [show |μ| / σ ^ 2 * |x| = |x| * |μ| / σ ^ 2 by ring]
        exact div_le_div_of_nonneg_right hxm (sq_nonneg σ)
      linarith
    have hmul_le :=
      mul_le_mul hψ2 hgd (gaussDens_pos μ hσ x).le (mul_nonneg (by positivity) (realExp_pos _).le)
    have hcomb : realExp (2 * A * |x|) * realExp (-(2 * σ ^ 2)⁻¹ * x ^ 2 + (|μ| / σ ^ 2) * |x|) =
        realExp (-(2 * σ ^ 2)⁻¹ * x ^ 2 + β * |x|) := by
      rw [← realExp_add]; congr 1; dsimp only [β]; ring
    calc (ψ x) ^ 2 * gaussDens μ σ x
        ≤ ((C ^ 2 + 1) * realExp (2 * A * |x|)) *
            ((gaussZ * σ)⁻¹ * realExp (-(μ ^ 2) / (2 * σ ^ 2)) *
             realExp (-(2 * σ ^ 2)⁻¹ * x ^ 2 + (|μ| / σ ^ 2) * |x|)) := hmul_le
      _ = (C ^ 2 + 1) * (gaussZ * σ)⁻¹ * realExp (-(μ ^ 2) / (2 * σ ^ 2)) *
            realExp (-(2 * σ ^ 2)⁻¹ * x ^ 2 + β * |x|) := by rw [← hcomb]; ring
      _ ≤ (C ^ 2 + 1) * (gaussZ * σ)⁻¹ * realExp (-(μ ^ 2) / (2 * σ ^ 2)) * (D * realExp (-|x|)) :=
          mul_le_mul_of_nonneg_left (hquad x) (by
            have := gaussZ_pos
            have := realExp_pos (-(μ ^ 2) / (2 * σ ^ 2))
            positivity)
      _ = K * realExp (-|x|) := by dsimp only [K]; ring
  obtain ⟨K, hK_pos, hK_dom⟩ := hdom_sq
  have hψsq_int : IsLebInt1 (fun x => (ψ x) ^ 2 * gaussDens μ σ x) := by
    refine isLebInt1_of_continuous_exp_dom ((hψ_cont.pow 2).mul (gaussDens_continuous μ σ))
      hK_pos.le one_pos fun x => ?_
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (gaussDens_pos μ hσ x).le), neg_one_mul]
    exact hK_dom x
  refine ⟨?_, ?_⟩
  · refine lt_of_le_of_lt (upperInt_mono fun y => ENNReal.ofReal_le_ofReal (le_abs_self _))
      (isLebInt_upperInt_lt_top hψsq_int)
  · intro δ hδ
    have hr_pos : 0 < realExp (-1) := realExp_pos (-1)
    have hr_lt1 : realExp (-1) < 1 := by
      have hgt1 : 1 < realExp 1 := by linarith [realExp_ge_one_add_of_nonneg zero_le_one]
      rw [realExp_neg]; exact inv_lt_one_of_one_lt₀ hgt1
    have h1mr : 0 < 1 - realExp (-1) := by linarith
    have hlim :
      Tendsto (fun R : ℕ => K * (2 * (realExp (-1)) ^ R / (1 - realExp (-1)))) atTop (𝓝 0) := by
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt1
      simpa using ((h0.const_mul 2).div_const (1 - realExp (-1))).const_mul K
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨R0, hR0⟩ := hlim (δ / 2) (half_pos hδ)
    let R : ℕ := R0 + 1
    have hR_tail : K * (2 * (realExp (-1)) ^ R / (1 - realExp (-1))) < δ / 2 := by
      have h := hR0 R (Nat.le_succ R0)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact h
    have hgd_lt := isLebInt_upperInt_lt_top (isLebInt1_gaussDens μ hσ)
    set Mg := (upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |gaussDens μ σ (y 0)|)).toReal
    have hMg_eq : ENNReal.ofReal Mg =
      upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |gaussDens μ σ (y 0)|) :=
      ENNReal.ofReal_toReal hgd_lt.ne
    have hMg_nn : 0 ≤ Mg := ENNReal.toReal_nonneg
    let tol : ℝ := Real.sqrt (δ / (2 * (Mg + 1)))
    have htol_pos : 0 < tol := Real.sqrt_pos.mpr (div_pos hδ (by linarith))
    have htol_sq : tol ^ 2 = δ / (2 * (Mg + 1)) := Real.sq_sqrt (by positivity)
    have huc : UniformContinuousOn ψ (Set.Icc (-(R : ℝ)) (R : ℝ)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hψ_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨η, hη, hball⟩ := huc tol htol_pos
    have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
    obtain ⟨N0, hN0⟩ := exists_nat_gt ((2 * (R : ℝ)) / η)
    let M : ℕ := N0 + 1
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    let step : ℝ := (2 * (R : ℝ)) / (M : ℝ)
    have hstep_pos : 0 < step := div_pos (by linarith) hM_pos
    have hstep_lt : step < η := by
      have hM_gt : 2 * (R : ℝ) / η < (M : ℝ) := by
        have : (N0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.lt_succ_self N0
        linarith
      have := (div_lt_iff₀ hη).mp hM_gt
      exact (div_lt_iff₀ hM_pos).mpr (by linarith)
    let L : List (ℝ × Box 1) := (List.range M).map fun (k : ℕ) =>
      (ψ (-(R : ℝ) + (k : ℝ) * step),
        ⟨fun _ => -(R : ℝ) + (k : ℝ) * step,
         fun _ => -(R : ℝ) + ((k : ℝ) + 1) * step, fun _ => by linarith⟩)
    have hL_eval : ∀ x : ℝ, evalStep L (fun _ => x) =
        ∑ k ∈ Finset.range M, ψ (-(R : ℝ) + (k : ℝ) * step) *
          box1 (-(R : ℝ) + (k : ℝ) * step) (-(R : ℝ) + ((k : ℝ) + 1) * step) x := by
      intro x; simp only [L, evalStep, List.map_map, boxInd, Fin.prod_univ_one]; rfl
    refine ⟨L, ?_⟩
    have hpt : ∀ y : Fin 1 → ℝ,
        ENNReal.ofReal ((ψ (y 0) - evalStep L y) ^ 2 * gaussDens μ σ (y 0)) ≤
        ENNReal.ofReal (tol ^ 2) * ENNReal.ofReal |gaussDens μ σ (y 0)| +
        ENNReal.ofReal K *
          (if (R : ℝ) ≤ |y 0| then ENNReal.ofReal (realExp (-1 * |y 0|)) else 0) := by
      intro y
      have hy_eq : y = fun _ => y 0 := funext fun i => by fin_cases i; rfl
      have hgy_pos := gaussDens_pos μ hσ (y 0)
      by_cases hy : -(R : ℝ) ≤ y 0 ∧ y 0 < (R : ℝ)
      · have hdiv_nn : 0 ≤ (y 0 - (-(R : ℝ))) / step := div_nonneg (by linarith) hstep_pos.le
        have hMstep : (M : ℝ) * step = 2 * (R : ℝ) := mul_div_cancel₀ _ hM_pos.ne'
        have hdiv_lt : (y 0 - (-(R : ℝ))) / step < (M : ℝ) := by
          rw [div_lt_iff₀ hstep_pos]; linarith
        let k₀ : ℕ := Nat.floor ((y 0 - (-(R : ℝ))) / step)
        have hk₀_lt : k₀ < M := (Nat.floor_lt hdiv_nn).mpr hdiv_lt
        have hk₀_le : (k₀ : ℝ) ≤ (y 0 - (-(R : ℝ))) / step := Nat.floor_le hdiv_nn
        have hk₀_gt : (y 0 - (-(R : ℝ))) / step < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one _
        have hx_in : -(R : ℝ) + (k₀ : ℝ) * step ≤ y 0 ∧ y 0 < -(R : ℝ) + ((k₀ : ℝ) + 1) * step := by
          have h1 := (le_div_iff₀ hstep_pos).mp hk₀_le
          have h2 := (div_lt_iff₀ hstep_pos).mp hk₀_gt
          exact ⟨by linarith, by linarith⟩
        have heval_k0 : evalStep L y = ψ (-(R : ℝ) + (k₀ : ℝ) * step) := by
          rw [hy_eq, hL_eval (y 0), Finset.sum_eq_single k₀]
          · simp only [box1, ite_eq_left hx_in, mul_one]
          · intro k _ hkne
            simp only [box1]; rw [ite_eq_right, mul_zero]
            rintro ⟨h1, h2⟩
            rcases lt_or_gt_of_ne hkne with hlt | hgt
            · have hlt' : (k : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast hlt
              nlinarith only [hlt', hstep_pos, h1, h2, hx_in.1, hx_in.2]
            · have hgt' : (k₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
              nlinarith only [hgt', hstep_pos, h1, h2, hx_in.1, hx_in.2]
          · intro hnot; exact absurd (Finset.mem_range.mpr hk₀_lt) hnot
        have hk₀_Icc : -(R : ℝ) + (k₀ : ℝ) * step ∈ Set.Icc (-(R : ℝ)) (R : ℝ) := by
          have hknn : (0 : ℝ) ≤ (k₀ : ℝ) := Nat.cast_nonneg k₀
          have hkle : (k₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk₀_lt.le
          have hlo : 0 ≤ (k₀ : ℝ) * step := mul_nonneg hknn hstep_pos.le
          have hhi : (k₀ : ℝ) * step ≤ (M : ℝ) * step :=
            mul_le_mul_of_nonneg_right hkle hstep_pos.le
          exact ⟨by linarith only [hlo], by linarith only [hhi, hMstep]⟩
        have hdist : dist (y 0) (-(R : ℝ) + (k₀ : ℝ) * step) < η := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith only [hx_in.1])];
            linarith only [hx_in.2, hstep_lt]
        have hdiff := hball (y 0) ⟨hy.1, hy.2.le⟩ _ hk₀_Icc hdist
        rw [Real.dist_eq, ← heval_k0] at hdiff
        have hsq_le : (ψ (y 0) - evalStep L y) ^ 2 ≤ tol ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hdiff.le 2
        refine le_trans ?_ le_self_add
        rw [← ENNReal.ofReal_mul (sq_nonneg tol), abs_of_pos hgy_pos]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hsq_le hgy_pos.le)
      · have hge : (R : ℝ) ≤ |y 0| := by
          by_contra hlt; push Not at hlt
          exact hy ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2⟩
        have heval0 : evalStep L y = 0 := by
          rw [hy_eq, hL_eval (y 0)]
          refine Finset.sum_eq_zero fun k hk => ?_
          have hk_lt : k < M := Finset.mem_range.mp hk
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have hk1_le : (k : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hk_lt
          have hMstep : (M : ℝ) * step = 2 * (R : ℝ) := mul_div_cancel₀ _ hM_pos.ne'
          simp only [box1]; rw [ite_eq_right, mul_zero]
          rintro ⟨h1, h2⟩
          have hlo : 0 ≤ (k : ℝ) * step := mul_nonneg hk_nn hstep_pos.le
          have hhi : ((k : ℝ) + 1) * step ≤ (M : ℝ) * step :=
            mul_le_mul_of_nonneg_right hk1_le hstep_pos.le
          exact hy ⟨by linarith only [h1, hlo], by linarith only [h2, hhi, hMstep]⟩
        refine le_trans ?_ le_add_self
        rw [heval0, sub_zero, ite_eq_left hge, ← ENNReal.ofReal_mul hK_pos.le, neg_one_mul]
        exact ENNReal.ofReal_le_ofReal (hK_dom (y 0))
    calc upperInt (fun y : Fin 1 → ℝ =>
      ENNReal.ofReal ((ψ (y 0) - evalStep L y) ^ 2 * gaussDens μ σ (y 0)))
        ≤ ENNReal.ofReal (tol ^ 2) *
          upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |gaussDens μ σ (y 0)|) +
          ENNReal.ofReal K * upperInt (fun y : Fin 1 → ℝ =>
            if (R : ℝ) ≤ |y 0| then ENNReal.ofReal (realExp (-1 * |y 0|)) else 0) :=
          le_trans (upperInt_mono hpt) (le_trans (upperInt_add_le _ _)
            (add_le_add (upperInt_smul_le (sq_nonneg tol) _) (upperInt_smul_le hK_pos.le _)))
      _ ≤ ENNReal.ofReal (tol ^ 2) * ENNReal.ofReal Mg +
          ENNReal.ofReal K * ENNReal.ofReal (2 * (realExp (-1)) ^ R / (1 - realExp (-1))) :=
          add_le_add (mul_le_mul_right hMg_eq.ge _)
            (mul_le_mul_right (upperInt1_exp_tail_le one_pos R) _)
      _ = ENNReal.ofReal (tol ^ 2 * Mg + K * (2 * (realExp (-1)) ^ R / (1 - realExp (-1)))) := by
          rw [← ENNReal.ofReal_mul (sq_nonneg tol), ← ENNReal.ofReal_mul hK_pos.le,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ < ENNReal.ofReal δ := by
          refine (ENNReal.ofReal_lt_ofReal_iff hδ).mpr ?_
          have h1 : tol ^ 2 * Mg < δ / 2 := by
            rw [htol_sq]
            have hden : 0 < 2 * (Mg + 1) := by linarith
            rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
            nlinarith
          linarith

/-- Product-of-1D-continuous-exponential-growth criterion for `IsL2 T₀ σ`. -/
lemma isL2_of_prod_continuous_exp_growth {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ)
    (φ : (Fin n → TensorIdx d) → Fin n → ℝ → ℝ)
    (hcont : ∀ ω t, Continuous (φ ω t))
    (hgrow : ∀ ω t, ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ x : ℝ, |φ ω t x| ≤ C * realExp (A * |x|)) :
    IsL2 T₀ σ (fun z => ∏ t : Fin n, φ (fun s => (z s).1) t (z t).2) := by
  intro ω
  have hprod_ind : ∀ (k : ℕ) (ψ : Fin k → ℝ → ℝ) (μ : Fin k → ℝ),
      (∀ t, Continuous (ψ t)) →
      (∀ t, ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ x : ℝ, |ψ t x| ≤ C * realExp (A * |x|)) →
      ∀ ε > 0, ∃ L : List (ℝ × Box k),
        upperInt (fun y : Fin k → ℝ =>
          ENNReal.ofReal (((∏ t : Fin k, ψ t (y t)) - evalStep L y) ^ 2 * ∏ t : Fin k,
            gaussDens (μ t) σ (y t))) <
        ENNReal.ofReal ε := by
    intro k
    induction k with
    | zero =>
        intro ψ μ _ _ ε hε
        let B0 : Box 0 := ⟨Fin.elim0, Fin.elim0, fun t => Fin.elim0 t⟩
        refine ⟨[(1, B0)], ?_⟩
        simp only [Finset.univ_eq_empty, Finset.prod_empty, evalStep, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, boxInd, mul_one, sub_self, sq, mul_zero,
          ENNReal.ofReal_zero, upperInt_zero]
        exact ENNReal.ofReal_pos.mpr hε
    | succ k ih =>
        intro ψ μ hψc hψg ε hε
        have h0_res := isL2_1d_continuous_exp_growth hσ (μ 0) (ψ 0) (hψc 0) (hψg 0)
        set M0 :=
          (upperInt (fun y : Fin 1 → ℝ =>
          ENNReal.ofReal ((ψ 0 (y 0)) ^ 2 * gaussDens (μ 0) σ (y 0)))).toReal
        have hM0_nn : 0 ≤ M0 := ENNReal.toReal_nonneg
        have hM0_eq : ENNReal.ofReal M0 =
            upperInt (fun y : Fin 1 → ℝ =>
              ENNReal.ofReal ((ψ 0 (y 0)) ^ 2 * gaussDens (μ 0) σ (y 0))) :=
          ENNReal.ofReal_toReal h0_res.1.ne
        have htail_lt : upperInt (fun y : Fin k → ℝ =>
            ENNReal.ofReal ((∏ t : Fin k, ψ t.succ (y t)) ^ 2 * ∏ t : Fin k,
              gaussDens (μ t.succ) σ (y t))) < ⊤ := by
          have hfac_lt : ∀ t : Fin k, upperInt (fun y : Fin 1 → ℝ =>
              ENNReal.ofReal ((ψ t.succ (y 0)) ^ 2 * gaussDens (μ t.succ) σ (y 0))) ≠ ⊤ :=
            fun t =>
              (isL2_1d_continuous_exp_growth hσ (μ t.succ) (ψ t.succ) (hψc t.succ)
              (hψg t.succ)).1.ne
          have hp := upperInt_prod_le
            (fun t : Fin k => fun y : Fin 1 → ℝ =>
              ENNReal.ofReal ((ψ t.succ (y 0)) ^ 2 * gaussDens (μ t.succ) σ (y 0))) hfac_lt
          have hprod_ne : (∏ t : Fin k, upperInt (fun y : Fin 1 → ℝ =>
              ENNReal.ofReal ((ψ t.succ (y 0)) ^ 2 * gaussDens (μ t.succ) σ (y 0)))) ≠ ⊤ :=
            ENNReal.prod_ne_top fun t _ => hfac_lt t
          have hpt : ∀ y : Fin k → ℝ,
              ENNReal.ofReal ((∏ t : Fin k, ψ t.succ (y t)) ^ 2 * ∏ t : Fin k,
                gaussDens (μ t.succ) σ (y t)) =
              ∏ t : Fin k, ENNReal.ofReal ((ψ t.succ (y t)) ^ 2 * gaussDens (μ t.succ) σ (y t)) :=
                by
            intro y
            rw [← ENNReal.ofReal_prod_of_nonneg (fun t _ =>
              mul_nonneg (sq_nonneg _) (gaussDens_pos _ hσ _).le)]
            congr 1; rw [Finset.prod_mul_distrib, Finset.prod_pow]
          simp_rw [hpt]
          exact lt_of_le_of_lt hp (lt_top_iff_ne_top.mpr hprod_ne)
        set M1 := (upperInt (fun y : Fin k → ℝ =>
            ENNReal.ofReal ((∏ t : Fin k, ψ t.succ (y t)) ^ 2 * ∏ t : Fin k,
              gaussDens (μ t.succ) σ (y t)))).toReal
        have hM1_nn : 0 ≤ M1 := ENNReal.toReal_nonneg
        have hM1_eq : ENNReal.ofReal M1 = upperInt (fun y : Fin k → ℝ =>
            ENNReal.ofReal ((∏ t : Fin k, ψ t.succ (y t)) ^ 2 * ∏ t : Fin k,
              gaussDens (μ t.succ) σ (y t))) :=
          ENNReal.ofReal_toReal htail_lt.ne
        let δ₀ : ℝ := min 1 (ε / (4 * (M1 + 1)))
        have hδ₀_pos : 0 < δ₀ := lt_min one_pos (div_pos hε (by linarith))
        obtain ⟨L₀, hL₀⟩ := h0_res.2 δ₀ hδ₀_pos
        -- Bound upperInt ((evalStep L₀)^2 * gaussDens (μ 0)) ≤ 2*M0 + 2*δ₀
        have hs0_ub :
          upperInt (fun y : Fin 1 → ℝ =>
          ENNReal.ofReal ((evalStep L₀ y) ^ 2 * gaussDens (μ 0) σ (y 0))) ≤
            ENNReal.ofReal (2 * M0 + 2 * δ₀) := by
          have ht : ∀ y : Fin 1 → ℝ,
              ENNReal.ofReal ((evalStep L₀ y) ^ 2 * gaussDens (μ 0) σ (y 0)) ≤
              ENNReal.ofReal 2 * ENNReal.ofReal ((ψ 0 (y 0)) ^ 2 * gaussDens (μ 0) σ (y 0)) +
              ENNReal.ofReal 2 *
                ENNReal.ofReal ((ψ 0 (y 0) - evalStep L₀ y) ^ 2 * gaussDens (μ 0) σ (y 0)) := by
            intro y
            have hg := gaussDens_pos (μ 0) hσ (y 0)
            rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hsq : (evalStep L₀ y) ^ 2 ≤
              2 * (ψ 0 (y 0)) ^ 2 + 2 * (ψ 0 (y 0) - evalStep L₀ y) ^ 2 := by
              nlinarith [sq_nonneg (evalStep L₀ y - 2 * ψ 0 (y 0))]
            nlinarith
          calc upperInt (fun y : Fin 1 → ℝ =>
            ENNReal.ofReal ((evalStep L₀ y) ^ 2 * gaussDens (μ 0) σ (y 0)))
              ≤ ENNReal.ofReal 2 *
                upperInt (fun y : Fin 1 → ℝ =>
                ENNReal.ofReal ((ψ 0 (y 0)) ^ 2 * gaussDens (μ 0) σ (y 0))) +
                ENNReal.ofReal 2 *
                  upperInt (fun y : Fin 1 → ℝ =>
                  ENNReal.ofReal ((ψ 0 (y 0) - evalStep L₀ y) ^ 2 * gaussDens (μ 0) σ (y 0))) :=
                le_trans (upperInt_mono ht) (le_trans (upperInt_add_le _ _)
                  (add_le_add (upperInt_smul_le (by norm_num) _)
                    (upperInt_smul_le (by norm_num) _)))
            _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal M0 + ENNReal.ofReal 2 * ENNReal.ofReal δ₀ :=
                add_le_add (mul_le_mul_right hM0_eq.ge _) (mul_le_mul_right hL₀.le _)
            _ = ENNReal.ofReal (2 * M0 + 2 * δ₀) := by
                rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
                  ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
                  ← ENNReal.ofReal_add (by positivity) (by positivity)]
        let δ₁ : ℝ := ε / (4 * (2 * M0 + 2 * δ₀ + 1))
        have hδ₁_pos : 0 < δ₁ := div_pos hε (by linarith)
        obtain ⟨L₁, hL₁⟩ := ih (fun t => ψ t.succ) (fun t => μ t.succ)
          (fun t => hψc t.succ) (fun t => hψg t.succ) δ₁ hδ₁_pos
        refine ⟨consStep L₀ L₁, ?_⟩
        have hpt : ∀ y : Fin (k + 1) → ℝ,
            ENNReal.ofReal (((∏ t : Fin (k + 1), ψ t (y t)) - evalStep (consStep L₀ L₁) y) ^ 2 *
              ∏ t : Fin (k + 1), gaussDens (μ t) σ (y t)) ≤
            ENNReal.ofReal 2 *
              (ENNReal.ofReal ((ψ 0 (y 0) - evalStep L₀ (fun _ => y 0)) ^ 2 *
              gaussDens (μ 0) σ (y 0)) *
              ENNReal.ofReal ((∏ t : Fin k, ψ t.succ (y t.succ)) ^ 2 * ∏ t : Fin k,
                gaussDens (μ t.succ) σ (y t.succ))) +
            ENNReal.ofReal 2 *
              (ENNReal.ofReal ((evalStep L₀ (fun _ => y 0)) ^ 2 * gaussDens (μ 0) σ (y 0)) *
              ENNReal.ofReal (((∏ t : Fin k, ψ t.succ (y t.succ)) -
                evalStep L₁ (fun t => y t.succ)) ^ 2 *
                ∏ t : Fin k, gaussDens (μ t.succ) σ (y t.succ))) := by
          intro y
          have hg0 := gaussDens_pos (μ 0) hσ (y 0)
          have hgt : 0 < ∏ t : Fin k, gaussDens (μ t.succ) σ (y t.succ) :=
            Finset.prod_pos fun t _ => gaussDens_pos _ hσ _
          have ha_nn : 0 ≤ (ψ 0 (y 0) - evalStep L₀ (fun _ => y 0)) ^ 2 * gaussDens (μ 0) σ (y 0) :=
            mul_nonneg (sq_nonneg _) hg0.le
          have hb_nn : 0 ≤ (evalStep L₀ (fun _ => y 0)) ^ 2 * gaussDens (μ 0) σ (y 0) :=
            mul_nonneg (sq_nonneg _) hg0.le
          have hterm1_nn : 0 ≤
            2 * ((ψ 0 (y 0) - evalStep L₀ (fun _ => y 0)) ^ 2 * gaussDens (μ 0) σ (y 0) *
              ((∏ t : Fin k, ψ t.succ (y t.succ)) ^ 2 * ∏ t : Fin k,
                gaussDens (μ t.succ) σ (y t.succ))) :=
            mul_nonneg (by norm_num) (mul_nonneg ha_nn (mul_nonneg (sq_nonneg _) hgt.le))
          have hterm2_nn : 0 ≤ 2 * ((evalStep L₀ (fun _ => y 0)) ^ 2 * gaussDens (μ 0) σ (y 0) *
              ((∏ t : Fin k, ψ t.succ (y t.succ) - evalStep L₁ (fun t => y t.succ)) ^ 2 *
                ∏ t : Fin k, gaussDens (μ t.succ) σ (y t.succ))) :=
            mul_nonneg (by norm_num) (mul_nonneg hb_nn (mul_nonneg (sq_nonneg _) hgt.le))
          rw [← ENNReal.ofReal_mul ha_nn, ← ENNReal.ofReal_mul hb_nn,
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← ENNReal.ofReal_add hterm1_nn hterm2_nn]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Fin.prod_univ_succ (fun t => ψ t (y t)),
            Fin.prod_univ_succ (fun t => gaussDens (μ t) σ (y t)),
            evalStep_consStep]
          set a := ψ 0 (y 0)
          set s0 := evalStep L₀ (fun _ => y 0)
          set b := ∏ t : Fin k, ψ t.succ (y t.succ)
          set s1 := evalStep L₁ (fun t => y t.succ)
          have hsq : (a * b - s0 * s1) ^ 2 ≤ 2 * ((a - s0) * b) ^ 2 + 2 * (s0 * (b - s1)) ^ 2 := by
            have hEq : a * b - s0 * s1 = (a - s0) * b + s0 * (b - s1) := by ring
            rw [hEq]
            nlinarith [sq_nonneg ((a - s0) * b - s0 * (b - s1))]
          have hmul := mul_le_mul_of_nonneg_right hsq (mul_pos hg0 hgt).le
          linarith [show 2 * ((a - s0) * b) ^ 2 *
            (gaussDens (μ 0) σ (y 0) * ∏ t : Fin k, gaussDens (μ t.succ) σ (y t.succ)) =
              2 * ((a - s0) ^ 2 * gaussDens (μ 0) σ (y 0) *
                (b ^ 2 * ∏ t : Fin k, gaussDens (μ t.succ) σ (y t.succ))) by ring,
            show 2 * (s0 * (b - s1)) ^ 2 *
              (gaussDens (μ 0) σ (y 0) * ∏ t : Fin k, gaussDens (μ t.succ) σ (y t.succ)) =
              2 * (s0 ^ 2 * gaussDens (μ 0) σ (y 0) *
                ((b - s1) ^ 2 * ∏ t : Fin k, gaussDens (μ t.succ) σ (y t.succ))) by ring]
        have hs0_lt :
          upperInt (fun y : Fin 1 → ℝ =>
          ENNReal.ofReal ((evalStep L₀ y) ^ 2 * gaussDens (μ 0) σ (y 0))) ≠ ⊤ :=
          (lt_of_le_of_lt hs0_ub ENNReal.ofReal_lt_top).ne
        have hcp1 := upperInt_cons_prod_le
          (fun y : Fin 1 → ℝ =>
            ENNReal.ofReal ((ψ 0 (y 0) - evalStep L₀ y) ^ 2 * gaussDens (μ 0) σ (y 0)))
          (fun y : Fin k → ℝ =>
            ENNReal.ofReal ((∏ t : Fin k, ψ t.succ (y t)) ^ 2 * ∏ t : Fin k,
            gaussDens (μ t.succ) σ (y t)))
          (lt_trans hL₀ ENNReal.ofReal_lt_top).ne htail_lt.ne
        have hcp2 := upperInt_cons_prod_le
          (fun y : Fin 1 → ℝ => ENNReal.ofReal ((evalStep L₀ y) ^ 2 * gaussDens (μ 0) σ (y 0)))
          (fun y : Fin k → ℝ =>
            ENNReal.ofReal (((∏ t : Fin k, ψ t.succ (y t)) - evalStep L₁ y) ^ 2 *
            ∏ t : Fin k, gaussDens (μ t.succ) σ (y t)))
          hs0_lt (lt_trans hL₁ ENNReal.ofReal_lt_top).ne
        calc upperInt (fun y : Fin (k + 1) → ℝ =>
          ENNReal.ofReal (((∏ t : Fin (k + 1), ψ t (y t)) - evalStep (consStep L₀ L₁) y) ^ 2 *
                ∏ t : Fin (k + 1), gaussDens (μ t) σ (y t)))
            ≤ ENNReal.ofReal 2 *
              (upperInt (fun y : Fin 1 → ℝ =>
              ENNReal.ofReal ((ψ 0 (y 0) - evalStep L₀ y) ^ 2 * gaussDens (μ 0) σ (y 0))) *
                upperInt (fun y : Fin k → ℝ =>
                  ENNReal.ofReal ((∏ t : Fin k, ψ t.succ (y t)) ^ 2 * ∏ t : Fin k,
                  gaussDens (μ t.succ) σ (y t)))) +
              ENNReal.ofReal 2 *
                (upperInt (fun y : Fin 1 → ℝ =>
                ENNReal.ofReal ((evalStep L₀ y) ^ 2 * gaussDens (μ 0) σ (y 0))) *
                upperInt (fun y : Fin k → ℝ =>
                  ENNReal.ofReal (((∏ t : Fin k, ψ t.succ (y t)) - evalStep L₁ y) ^ 2 *
                  ∏ t : Fin k, gaussDens (μ t.succ) σ (y t)))) :=
              le_trans (upperInt_mono hpt) (le_trans (upperInt_add_le _ _)
                (add_le_add (le_trans (upperInt_smul_le (by norm_num) _) (mul_le_mul_right hcp1 _))
                  (le_trans (upperInt_smul_le (by norm_num) _) (mul_le_mul_right hcp2 _))))
          _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal δ₀ * ENNReal.ofReal M1) +
              ENNReal.ofReal 2 * (ENNReal.ofReal (2 * M0 + 2 * δ₀) * ENNReal.ofReal δ₁) :=
              add_le_add (mul_le_mul_right (mul_le_mul' hL₀.le hM1_eq.ge) _)
                (mul_le_mul_right (mul_le_mul' hs0_ub hL₁.le) _)
          _ = ENNReal.ofReal (2 * (δ₀ * M1) + 2 * ((2 * M0 + 2 * δ₀) * δ₁)) := by
              rw [← ENNReal.ofReal_mul hδ₀_pos.le,
                ← ENNReal.ofReal_mul (by linarith : 0 ≤ 2 * M0 + 2 * δ₀),
                ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
                  ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
          _ < ENNReal.ofReal ε := by
              refine (ENNReal.ofReal_lt_ofReal_iff hε).mpr ?_
              have h1 : 2 * (δ₀ * M1) < ε / 2 := by
                have hδ0_le : δ₀ ≤ ε / (4 * (M1 + 1)) := min_le_right _ _
                have hden : 0 < 4 * (M1 + 1) := by linarith
                have hm := (le_div_iff₀ hden).mp hδ0_le
                nlinarith
              have h2 : 2 * ((2 * M0 + 2 * δ₀) * δ₁) < ε / 2 := by
                dsimp only [δ₁]
                have hden : 0 < 4 * (2 * M0 + 2 * δ₀ + 1) := by linarith
                have hcancel : 4 * (2 * M0 + 2 * δ₀ + 1) * (ε / (4 * (2 * M0 + 2 * δ₀ + 1))) = ε :=
                  mul_div_cancel₀ _ hden.ne'
                nlinarith
              linarith
  exact hprod_ind n (φ ω) (fun t => T₀ (ω t)) (hcont ω) (hgrow ω)

lemma isL2_const {m : ℕ} {d : Fin m → ℕ} (n : ℕ)
    (T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    IsL2 T₀ σ (fun _ : Sample d n => c) := by
  have h1 : IsL2 T₀ σ (fun _ : Sample d n => (1 : ℝ)) := by
    have h0 := isL2_of_prod_continuous_exp_growth (n := n) T₀ hσ (fun _ _ _ => (1 : ℝ))
      (fun _ _ => continuous_const)
      (fun _ _ => ⟨1, 0, zero_le_one, le_rfl, fun x => by simp [realExp_zero]⟩)
    simpa using h0
  intro ω ε hε
  by_cases hc : c = 0
  · subst hc
    refine ⟨[], ?_⟩
    simp [evalStep, upperInt_zero, ENNReal.ofReal_pos.mpr hε]
  · have hc2 : 0 < c ^ 2 := sq_pos_of_pos (abs_pos.mpr hc) |>.trans_eq (sq_abs c)
    obtain ⟨L, hL⟩ := h1 ω (ε / c ^ 2) (div_pos hε hc2)
    refine ⟨scaleStep c L, ?_⟩
    have heq :
      (fun y : Fin n → ℝ =>
      ENNReal.ofReal ((c - evalStep (scaleStep c L) y) ^ 2 * obsDens T₀ σ ω y)) =
        (fun y : Fin n → ℝ =>
          ENNReal.ofReal (c ^ 2) * ENNReal.ofReal ((1 - evalStep L y) ^ 2 * obsDens T₀ σ ω y)) := by
      ext y
      rw [evalStep_scale, ← ENNReal.ofReal_mul (sq_nonneg c)]
      congr 1; ring
    rw [heq, upperInt_smul_eq hc2]
    calc ENNReal.ofReal (c ^ 2) *
      upperInt (fun y => ENNReal.ofReal ((1 - evalStep L y) ^ 2 * obsDens T₀ σ ω y))
        < ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (ε / c ^ 2) :=
          ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hc2).ne' ENNReal.ofReal_ne_top hL
      _ = ENNReal.ofReal (c ^ 2 * (ε / c ^ 2)) := (ENNReal.ofReal_mul (sq_nonneg c)).symm
      _ = ENNReal.ofReal ε := by rw [mul_div_cancel₀ _ hc2.ne']

lemma isL2_isLebInt {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    {T₀ : Tensor d} {σ : ℝ} (hσ : 0 < σ) {f : Sample d n → ℝ} (hf : IsL2 T₀ σ f)
    (ω : Fin n → TensorIdx d) :
    IsLebInt (fun y : Fin n → ℝ => f (fun t => (ω t, y t)) * obsDens T₀ σ ω y) :=
  isLebInt_congr (isL2_isLebInt_mul hσ hf (isL2_const n T₀ hσ 1) ω) fun y => by ring

lemma isL2_add {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    {T₀ : Tensor d} {σ : ℝ} (hσ : 0 < σ) {f h : Sample d n → ℝ}
    (hf : IsL2 T₀ σ f) (hh : IsL2 T₀ σ h) :
    IsL2 T₀ σ (fun z => f z + h z) := by
  intro ω ε hε
  obtain ⟨Lf, hLf⟩ := hf ω (ε / 4) (by linarith)
  obtain ⟨Lh, hLh⟩ := hh ω (ε / 4) (by linarith)
  refine ⟨Lf ++ Lh, ?_⟩
  have hpt : ∀ y : Fin n → ℝ,
      ENNReal.ofReal (((f (fun t => (ω t, y t)) + h (fun t => (ω t, y t))) -
        evalStep (Lf ++ Lh) y) ^ 2 * obsDens T₀ σ ω y) ≤
      ENNReal.ofReal 2 *
        ENNReal.ofReal ((f (fun t => (ω t, y t)) - evalStep Lf y) ^ 2 * obsDens T₀ σ ω y) +
      ENNReal.ofReal 2 *
        ENNReal.ofReal ((h (fun t => (ω t, y t)) - evalStep Lh y) ^ 2 * obsDens T₀ σ ω y) := by
    intro y
    have hw := obsDens_pos T₀ hσ ω y
    rw [evalStep_append, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [sq_nonneg ((f (fun t => (ω t, y t)) - evalStep Lf y) -
      (h (fun t => (ω t, y t)) - evalStep Lh y))]
  calc upperInt (fun y =>
    ENNReal.ofReal (((f (fun t => (ω t, y t)) + h (fun t => (ω t, y t))) -
    evalStep (Lf ++ Lh) y) ^ 2 * obsDens T₀ σ ω y))
      ≤ ENNReal.ofReal 2 *
        upperInt (fun y =>
        ENNReal.ofReal ((f (fun t => (ω t, y t)) - evalStep Lf y) ^ 2 * obsDens T₀ σ ω y)) +
        ENNReal.ofReal 2 *
          upperInt (fun y =>
          ENNReal.ofReal ((h (fun t => (ω t, y t)) - evalStep Lh y) ^ 2 * obsDens T₀ σ ω y)) :=
        le_trans (upperInt_mono hpt) (le_trans (upperInt_add_le _ _)
          (add_le_add (upperInt_smul_le (by norm_num) _) (upperInt_smul_le (by norm_num) _)))
    _ < ENNReal.ofReal 2 * ENNReal.ofReal (ε / 4) + ENNReal.ofReal 2 * ENNReal.ofReal (ε / 4) :=
        ENNReal.add_lt_add
          (ENNReal.mul_lt_mul_right (by norm_num) ENNReal.ofReal_ne_top hLf)
          (ENNReal.mul_lt_mul_right (by norm_num) ENNReal.ofReal_ne_top hLh)
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

lemma isL2_smul {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    {T₀ : Tensor d} {σ : ℝ} (hσ : 0 < σ) (c : ℝ) {f : Sample d n → ℝ} (hf : IsL2 T₀ σ f) :
    IsL2 T₀ σ (fun z => c * f z) := by
  by_cases hc : c = 0
  · subst hc; simpa using isL2_const n T₀ hσ 0
  have hc2 : 0 < c ^ 2 := by positivity
  intro ω ε hε
  obtain ⟨L, hL⟩ := hf ω (ε / c ^ 2) (div_pos hε hc2)
  refine ⟨scaleStep c L, ?_⟩
  have heq :
    (fun y : Fin n → ℝ =>
    ENNReal.ofReal ((c * f (fun t => (ω t, y t)) - evalStep (scaleStep c L) y) ^ 2 *
    obsDens T₀ σ ω y)) =
      (fun y : Fin n → ℝ =>
        ENNReal.ofReal (c ^ 2) *
        ENNReal.ofReal ((f (fun t => (ω t, y t)) - evalStep L y) ^ 2 * obsDens T₀ σ ω y)) := by
    ext y; rw [evalStep_scale, ← ENNReal.ofReal_mul (sq_nonneg c)]; congr 1; ring
  rw [heq, upperInt_smul_eq hc2]
  calc ENNReal.ofReal (c ^ 2) *
    upperInt (fun y =>
    ENNReal.ofReal ((f (fun t => (ω t, y t)) - evalStep L y) ^ 2 * obsDens T₀ σ ω y))
      < ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (ε / c ^ 2) :=
        ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hc2).ne' ENNReal.ofReal_ne_top hL
    _ = ENNReal.ofReal (c ^ 2 * (ε / c ^ 2)) := (ENNReal.ofReal_mul (sq_nonneg c)).symm
    _ = ENNReal.ofReal ε := by rw [mul_div_cancel₀ _ hc2.ne']

lemma isL2_sub {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    {T₀ : Tensor d} {σ : ℝ} (hσ : 0 < σ) {f h : Sample d n → ℝ}
    (hf : IsL2 T₀ σ f) (hh : IsL2 T₀ σ h) :
    IsL2 T₀ σ (fun z => f z - h z) := by
  convert isL2_add hσ hf (isL2_smul hσ (-1) hh) using 1; ext z; ring

lemma isL2_finset_sum {m : ℕ} {d : Fin m → ℕ} {n : ℕ} {ι : Type*}
    {T₀ : Tensor d} {σ : ℝ} (hσ : 0 < σ) (s : Finset ι)
    (f : ι → Sample d n → ℝ) (hf : ∀ i ∈ s, IsL2 T₀ σ (f i)) :
    IsL2 T₀ σ (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isL2_const n T₀ hσ 0
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact isL2_add hσ (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma card_tensorIdx_eq_dStar {m : ℕ} (d : Fin m → ℕ) :
    Fintype.card (TensorIdx d) = dStar d := by
  simp [TensorIdx, dStar, Fintype.card_pi, Fintype.card_fin]

lemma expect_const {m : ℕ} {d : Fin m → ℕ} (n : ℕ)
    (hd : ∀ j, 0 < d j) (T : Tensor d) {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    expect T σ (fun _ : Sample d n => c) = c := by
  unfold expect
  have hterm : ∀ ω : Fin n → TensorIdx d,
      lebInt (fun y : Fin n → ℝ => c * obsDens T σ ω y) = c := fun ω => by
    rw [lebInt_smul c (isLebInt_obsDens T hσ ω), lebInt_obsDens T hσ ω, mul_one]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    card_tensorIdx_eq_dStar, nsmul_eq_mul, Nat.cast_pow]
  have hd_pos : 0 < dStar d := Finset.prod_pos fun j _ => hd j
  have hd_ne : ((dStar d : ℝ) ^ n) ≠ 0 := pow_ne_zero n (Nat.cast_pos.mpr hd_pos).ne'
  rw [← mul_assoc, inv_mul_cancel₀ hd_ne, one_mul]

lemma expect_add {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T : Tensor d) (σ : ℝ) {f h : Sample d n → ℝ}
    (hf : ∀ ω, IsLebInt (fun y => f (fun t => (ω t, y t)) * obsDens T σ ω y))
    (hh : ∀ ω, IsLebInt (fun y => h (fun t => (ω t, y t)) * obsDens T σ ω y)) :
    expect T σ (fun z => f z + h z) = expect T σ f + expect T σ h := by
  unfold expect
  have hterm : ∀ ω : Fin n → TensorIdx d,
      lebInt (fun y => (f (fun t => (ω t, y t)) + h (fun t => (ω t, y t))) * obsDens T σ ω y) =
      lebInt (fun y => f (fun t => (ω t, y t)) * obsDens T σ ω y) +
      lebInt (fun y => h (fun t => (ω t, y t)) * obsDens T σ ω y) := fun ω => by
    rw [← lebInt_add (hf ω) (hh ω)]
    exact lebInt_congr fun y => add_mul _ _ _
  simp_rw [hterm, Finset.sum_add_distrib, mul_add]

lemma expect_smul {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T : Tensor d) (σ : ℝ) (c : ℝ) {f : Sample d n → ℝ}
    (hf : ∀ ω, IsLebInt (fun y => f (fun t => (ω t, y t)) * obsDens T σ ω y)) :
    expect T σ (fun z => c * f z) = c * expect T σ f := by
  unfold expect
  have hterm : ∀ ω : Fin n → TensorIdx d,
      lebInt (fun y => (c * f (fun t => (ω t, y t))) * obsDens T σ ω y) =
      c * lebInt (fun y => f (fun t => (ω t, y t)) * obsDens T σ ω y) := fun ω => by
    rw [← lebInt_smul c (hf ω)]
    exact lebInt_congr fun y => mul_assoc _ _ _
  simp_rw [hterm, ← Finset.mul_sum]; ring

lemma expect_sub {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T : Tensor d) (σ : ℝ) {f h : Sample d n → ℝ}
    (hf : ∀ ω, IsLebInt (fun y => f (fun t => (ω t, y t)) * obsDens T σ ω y))
    (hh : ∀ ω, IsLebInt (fun y => h (fun t => (ω t, y t)) * obsDens T σ ω y)) :
    expect T σ (fun z => f z - h z) = expect T σ f - expect T σ h := by
  unfold expect
  have hterm : ∀ ω : Fin n → TensorIdx d,
      lebInt (fun y => (f (fun t => (ω t, y t)) - h (fun t => (ω t, y t))) * obsDens T σ ω y) =
      lebInt (fun y => f (fun t => (ω t, y t)) * obsDens T σ ω y) -
      lebInt (fun y => h (fun t => (ω t, y t)) * obsDens T σ ω y) := fun ω => by
    rw [← lebInt_sub (hf ω) (hh ω)]
    exact lebInt_congr fun y => sub_mul _ _ _
  simp_rw [hterm, Finset.sum_sub_distrib, mul_sub]

lemma expect_finset_sum {m : ℕ} {d : Fin m → ℕ} {n : ℕ} {ι : Type*}
    (T : Tensor d) (σ : ℝ) (s : Finset ι) (f : ι → Sample d n → ℝ)
    (hf : ∀ i ∈ s, ∀ ω, IsLebInt (fun y => f i (fun t => (ω t, y t)) * obsDens T σ ω y)) :
    expect T σ (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, expect T σ (f i) := by
  unfold expect
  have hterm : ∀ ω : Fin n → TensorIdx d,
      lebInt (fun y => (∑ i ∈ s, f i (fun t => (ω t, y t))) * obsDens T σ ω y) =
      ∑ i ∈ s, lebInt (fun y => f i (fun t => (ω t, y t)) * obsDens T σ ω y) := fun ω => by
    rw [← lebInt_finset_sum s (fun i y => f i (fun t => (ω t, y t)) * obsDens T σ ω y)
      (fun i hi => hf i hi ω)]
    exact lebInt_congr fun y => Finset.sum_mul _ _ _
  simp_rw [hterm]
  rw [Finset.sum_comm, Finset.mul_sum]

lemma expect_nonneg {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T : Tensor d) {σ : ℝ} (hσ : 0 < σ) {f : Sample d n → ℝ}
    (hf : ∀ ω, IsLebInt (fun y => f (fun t => (ω t, y t)) * obsDens T σ ω y))
    (hnn : ∀ z, 0 ≤ f z) : 0 ≤ expect T σ f := by
  unfold expect
  refine mul_nonneg (inv_nonneg.mpr (by positivity)) (Finset.sum_nonneg fun ω _ => ?_)
  exact lebInt_nonneg (hf ω) fun y => mul_nonneg (hnn _) (obsDens_pos T hσ ω y).le

lemma var_nonneg {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    {T₀ : Tensor d} {σ : ℝ} (hσ : 0 < σ) {g : Sample d n → ℝ} (hg : IsL2 T₀ σ g) :
    0 ≤ var T₀ σ g := by
  have hc : IsL2 T₀ σ (fun z => g z - expect T₀ σ g) := isL2_sub hσ hg (isL2_const n T₀ hσ _)
  have hint : ∀ ω,
    IsLebInt (fun y => (g (fun t => (ω t, y t)) - expect T₀ σ g) ^ 2 * obsDens T₀ σ ω y) := fun ω =>
    isLebInt_congr (isL2_isLebInt_mul hσ hc hc ω) fun y => by ring
  exact expect_nonneg T₀ hσ hint fun z => sq_nonneg _

lemma expect_congr {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T : Tensor d) (σ : ℝ) {f g : Sample d n → ℝ} (h : ∀ z, f z = g z) :
    expect T σ f = expect T σ g := by
  have hfg : f = g := funext h; rw [hfg]

lemma cov_add_right {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ) {f h₁ h₂ : Sample d n → ℝ}
    (hf : IsL2 T₀ σ f) (hh₁ : IsL2 T₀ σ h₁) (hh₂ : IsL2 T₀ σ h₂) :
    cov T₀ σ f (fun z => h₁ z + h₂ z) = cov T₀ σ f h₁ + cov T₀ σ f h₂ := by
  have hsum : expect T₀ σ (fun z => h₁ z + h₂ z) = expect T₀ σ h₁ + expect T₀ σ h₂ :=
    expect_add T₀ σ (f := h₁) (h := h₂) (isL2_isLebInt hσ hh₁) (isL2_isLebInt hσ hh₂)
  have hfc := isL2_sub hσ hf (isL2_const n T₀ hσ (expect T₀ σ f))
  have hh₁c := isL2_sub hσ hh₁ (isL2_const n T₀ hσ (expect T₀ σ h₁))
  have hh₂c := isL2_sub hσ hh₂ (isL2_const n T₀ hσ (expect T₀ σ h₂))
  have hi1 := isL2_isLebInt_mul hσ hfc hh₁c
  have hi2 := isL2_isLebInt_mul hσ hfc hh₂c
  have halg : ∀ a b c d e k : ℝ,
    (a - b) * (c + d - (e + k)) = (a - b) * (c - e) + (a - b) * (d - k) := by
    intros; ring
  calc cov T₀ σ f (fun z => h₁ z + h₂ z)
      = expect T₀ σ (fun z => (f z - expect T₀ σ f) * (h₁ z - expect T₀ σ h₁) +
          (f z - expect T₀ σ f) * (h₂ z - expect T₀ σ h₂)) :=
        expect_congr T₀ σ fun z => by
          dsimp only; rw [hsum]; exact halg _ _ _ _ _ _
    _ = cov T₀ σ f h₁ + cov T₀ σ f h₂ :=
        expect_add T₀ σ (f := fun z => (f z - expect T₀ σ f) * (h₁ z - expect T₀ σ h₁))
          (h := fun z => (f z - expect T₀ σ f) * (h₂ z - expect T₀ σ h₂)) hi1 hi2

lemma cov_smul_right {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ) (c : ℝ) {f h : Sample d n → ℝ}
    (hf : IsL2 T₀ σ f) (hh : IsL2 T₀ σ h) :
    cov T₀ σ f (fun z => c * h z) = c * cov T₀ σ f h := by
  have hsc : expect T₀ σ (fun z => c * h z) = c * expect T₀ σ h :=
    expect_smul T₀ σ c (f := h) (isL2_isLebInt hσ hh)
  have hfc := isL2_sub hσ hf (isL2_const n T₀ hσ (expect T₀ σ f))
  have hhc := isL2_sub hσ hh (isL2_const n T₀ hσ (expect T₀ σ h))
  have hi := isL2_isLebInt_mul hσ hfc hhc
  have halg : ∀ a b u v : ℝ, (a - b) * (c * u - c * v) = c * ((a - b) * (u - v)) := by
    intros; ring
  calc cov T₀ σ f (fun z => c * h z)
      = expect T₀ σ (fun z => c * ((f z - expect T₀ σ f) * (h z - expect T₀ σ h))) :=
        expect_congr T₀ σ fun z => by
          dsimp only; rw [hsc]; exact halg _ _ _ _
    _ = c * cov T₀ σ f h :=
        expect_smul T₀ σ c (f := fun z => (f z - expect T₀ σ f) * (h z - expect T₀ σ h)) hi

lemma cov_const_right {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (hd : ∀ j, 0 < d j) (T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ) (f : Sample d n → ℝ) (c : ℝ) :
    cov T₀ σ f (fun _ => c) = 0 := by
  unfold cov
  rw [expect_const n hd T₀ hσ c]
  simp [expect, lebInt_zero]

lemma cov_eq_expect_mul_of_mean_zero {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ) {f h : Sample d n → ℝ}
    (hf : IsL2 T₀ σ f) (hh : IsL2 T₀ σ h) (hh0 : expect T₀ σ h = 0) :
    cov T₀ σ f h = expect T₀ σ (fun z => f z * h z) := by
  have h1 := isL2_isLebInt_mul hσ hf hh
  have h2 := isL2_isLebInt_mul hσ (isL2_const n T₀ hσ (expect T₀ σ f)) hh
  have hsub := expect_sub T₀ σ (f := fun z => f z * h z) (h := fun z => expect T₀ σ f * h z) h1 h2
  have hsm := expect_smul T₀ σ (expect T₀ σ f) (f := h) (isL2_isLebInt hσ hh)
  have halg : ∀ a b u : ℝ, (a - b) * (u - 0) = a * u - b * u := by intros; ring
  calc cov T₀ σ f h
      = expect T₀ σ (fun z => f z * h z - expect T₀ σ f * h z) :=
        expect_congr T₀ σ fun z => by rw [hh0]; exact halg _ _ _
    _ = expect T₀ σ (fun z => f z * h z) - expect T₀ σ (fun z => expect T₀ σ f * h z) := hsub
    _ = expect T₀ σ (fun z => f z * h z) - expect T₀ σ f * expect T₀ σ h := by rw [hsm]
    _ = expect T₀ σ (fun z => f z * h z) := by rw [hh0, mul_zero, sub_zero]

lemma var_eq_expect_sq_of_mean_zero {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T₀ : Tensor d) (σ : ℝ) {h : Sample d n → ℝ} (hh0 : expect T₀ σ h = 0) :
    var T₀ σ h = expect T₀ σ (fun z => (h z) ^ 2) := by
  unfold var; simp only [hh0, sub_zero]

lemma var_linear_comb {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ) (α β : ℝ) {f h : Sample d n → ℝ}
    (hf : IsL2 T₀ σ f) (hh : IsL2 T₀ σ h) :
    var T₀ σ (fun z => α * f z + β * h z) =
      α ^ 2 * var T₀ σ f + 2 * α * β * cov T₀ σ f h + β ^ 2 * var T₀ σ h := by
  have hαf := isL2_smul hσ α hf
  have hβh := isL2_smul hσ β hh
  have hmean : expect T₀ σ (fun z => α * f z + β * h z) = α * expect T₀ σ f + β * expect T₀ σ h :=
    by
    calc expect T₀ σ (fun z => α * f z + β * h z)
        = expect T₀ σ (fun z => α * f z) + expect T₀ σ (fun z => β * h z) :=
          expect_add T₀ σ (f := fun z => α * f z) (h := fun z => β * h z)
            (isL2_isLebInt hσ hαf) (isL2_isLebInt hσ hβh)
      _ = α * expect T₀ σ f + β * expect T₀ σ h := by
          rw [expect_smul T₀ σ α (f := f) (isL2_isLebInt hσ hf),
            expect_smul T₀ σ β (f := h) (isL2_isLebInt hσ hh)]
  have hfc := isL2_sub hσ hf (isL2_const n T₀ hσ (expect T₀ σ f))
  have hhc := isL2_sub hσ hh (isL2_const n T₀ hσ (expect T₀ σ h))
  have hff_raw := isL2_isLebInt_mul hσ hfc hfc
  have hhh_raw := isL2_isLebInt_mul hσ hhc hhc
  have hfh := isL2_isLebInt_mul hσ hfc hhc
  have hff : ∀ ω,
    IsLebInt (fun y => ((f (fun t => (ω t, y t)) - expect T₀ σ f) ^ 2) * obsDens T₀ σ ω y) :=
    fun ω => isLebInt_congr (hff_raw ω) fun y => by rw [sq]
  have hhh : ∀ ω,
    IsLebInt (fun y => ((h (fun t => (ω t, y t)) - expect T₀ σ h) ^ 2) * obsDens T₀ σ ω y) :=
    fun ω => isLebInt_congr (hhh_raw ω) fun y => by rw [sq]
  have h1 : ∀ ω,
    IsLebInt (fun y =>
    (α ^ 2 * (f (fun t => (ω t, y t)) - expect T₀ σ f) ^ 2) * obsDens T₀ σ ω y) :=
    fun ω => isLebInt_congr (isLebInt_smul (α ^ 2) (hff ω)) fun y => by rw [mul_assoc]
  have h2 : ∀ ω, IsLebInt (fun y => ((2 * α * β) * ((f (fun t => (ω t, y t)) - expect T₀ σ f) *
      (h (fun t => (ω t, y t)) - expect T₀ σ h))) * obsDens T₀ σ ω y) :=
    fun ω => isLebInt_congr (isLebInt_smul (2 * α * β) (hfh ω)) fun y =>
      (mul_assoc (2 * α * β) _ _).symm
  have h3 : ∀ ω,
    IsLebInt (fun y =>
    (β ^ 2 * (h (fun t => (ω t, y t)) - expect T₀ σ h) ^ 2) * obsDens T₀ σ ω y) :=
    fun ω => isLebInt_congr (isLebInt_smul (β ^ 2) (hhh ω)) fun y => by rw [mul_assoc]
  have h12 : ∀ ω, IsLebInt (fun y => ((α ^ 2 * (f (fun t => (ω t, y t)) - expect T₀ σ f) ^ 2 +
      (2 * α * β) *
        ((f (fun t => (ω t, y t)) - expect T₀ σ f) * (h (fun t => (ω t, y t)) - expect T₀ σ h)))) *
      obsDens T₀ σ ω y) :=
    fun ω => isLebInt_congr (isLebInt_add (h1 ω) (h2 ω)) fun y => by rw [add_mul]
  have ha1 := expect_add T₀ σ
    (f := fun z => α ^ 2 * (f z - expect T₀ σ f) ^ 2 +
      (2 * α * β) * ((f z - expect T₀ σ f) * (h z - expect T₀ σ h)))
    (h := fun z => β ^ 2 * (h z - expect T₀ σ h) ^ 2) h12 h3
  have ha2 := expect_add T₀ σ
    (f := fun z => α ^ 2 * (f z - expect T₀ σ f) ^ 2)
    (h := fun z => (2 * α * β) * ((f z - expect T₀ σ f) * (h z - expect T₀ σ h))) h1 h2
  have hs1 := expect_smul T₀ σ (α ^ 2) (f := fun z => (f z - expect T₀ σ f) ^ 2) hff
  have hs2 :=
    expect_smul T₀ σ (2 * α * β) (f := fun z => (f z - expect T₀ σ f) * (h z - expect T₀ σ h)) hfh
  have hs3 := expect_smul T₀ σ (β ^ 2) (f := fun z => (h z - expect T₀ σ h) ^ 2) hhh
  have halg : ∀ a b u v : ℝ, (α * a + β * u - (α * b + β * v)) ^ 2 =
      (α ^ 2 * (a - b) ^ 2 + (2 * α * β) * ((a - b) * (u - v))) + β ^ 2 * (u - v) ^ 2 := by
    intros; ring
  calc var T₀ σ (fun z => α * f z + β * h z)
      = expect T₀ σ (fun z => (α ^ 2 * (f z - expect T₀ σ f) ^ 2 +
          (2 * α * β) * ((f z - expect T₀ σ f) * (h z - expect T₀ σ h))) +
          β ^ 2 * (h z - expect T₀ σ h) ^ 2) :=
        expect_congr T₀ σ fun z => by dsimp only; rw [hmean]; exact halg _ _ _ _
    _ = expect T₀ σ (fun z => α ^ 2 * (f z - expect T₀ σ f) ^ 2 +
          (2 * α * β) * ((f z - expect T₀ σ f) * (h z - expect T₀ σ h))) +
        expect T₀ σ (fun z => β ^ 2 * (h z - expect T₀ σ h) ^ 2) := ha1
    _ = (expect T₀ σ (fun z => α ^ 2 * (f z - expect T₀ σ f) ^ 2) +
         expect T₀ σ (fun z => (2 * α * β) * ((f z - expect T₀ σ f) * (h z - expect T₀ σ h)))) +
        expect T₀ σ (fun z => β ^ 2 * (h z - expect T₀ σ h) ^ 2) := by rw [ha2]
    _ = α ^ 2 * var T₀ σ f + 2 * α * β * cov T₀ σ f h + β ^ 2 * var T₀ σ h := by
        rw [hs1, hs2, hs3]; rfl

/-- Exact Cauchy–Schwarz inequality in `L²(P_{T₀})`: `Cov(f, h)² ≤ Var(f) * Var(h)`. -/
lemma cov_sq_le_var_mul_var {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ) {f h : Sample d n → ℝ}
    (hf : IsL2 T₀ σ f) (hh : IsL2 T₀ σ h) :
    (cov T₀ σ f h) ^ 2 ≤ var T₀ σ f * var T₀ σ h := by
  have hquad : ∀ t : ℝ, 0 ≤ var T₀ σ f - 2 * t * cov T₀ σ f h + t ^ 2 * var T₀ σ h := by
    intro t
    have hnn := var_nonneg hσ (isL2_add hσ (isL2_smul hσ 1 hf) (isL2_smul hσ (-t) hh))
    rw [var_linear_comb T₀ hσ 1 (-t) hf hh] at hnn
    linarith
  have hv_nn : 0 ≤ var T₀ σ h := var_nonneg hσ hh
  by_cases hv0 : var T₀ σ h = 0
  · have hcov0 : cov T₀ σ f h = 0 := by
      by_contra hne
      have h1 := hquad ((var T₀ σ f + 1) / (2 * cov T₀ σ f h))
      rw [hv0, mul_zero, add_zero] at h1
      have hcancel : 2 * ((var T₀ σ f + 1) / (2 * cov T₀ σ f h)) * cov T₀ σ f h = var T₀ σ f + 1 :=
        by
        field_simp [hne]
      linarith
    rw [hcov0, hv0]; norm_num
  · have hv_pos : 0 < var T₀ σ h := lt_of_le_of_ne hv_nn (Ne.symm hv0)
    have h1 := hquad (cov T₀ σ f h / var T₀ σ h)
    have hmul := mul_nonneg h1 hv_pos.le
    have halg : (var T₀ σ f - 2 * (cov T₀ σ f h / var T₀ σ h) * cov T₀ σ f h +
        (cov T₀ σ f h / var T₀ σ h) ^ 2 * var T₀ σ h) * var T₀ σ h =
        var T₀ σ f * var T₀ σ h - (cov T₀ σ f h) ^ 2 := by
      field_simp [hv_pos.ne']; ring
    linarith

/-- Exact Gaussian likelihood ratio `L_{T/T₀}(ω, Y) = dP_T / dP_{T₀}`. -/
noncomputable def likelihoodRatio {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T T₀ : Tensor d) (σ : ℝ) (z : Sample d n) : ℝ :=
  ∏ t : Fin n,
    realExp (((T (z t).1 - T₀ (z t).1) * ((z t).2 - T₀ (z t).1)) / σ ^ 2 -
      (T (z t).1 - T₀ (z t).1) ^ 2 / (2 * σ ^ 2))

lemma likelihoodRatio_mul_obsDens {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ) (ω : Fin n → TensorIdx d) (y : Fin n → ℝ) :
    likelihoodRatio T T₀ σ (fun t => (ω t, y t)) * obsDens T₀ σ ω y = obsDens T σ ω y := by
  simp only [likelihoodRatio, obsDens, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  unfold gaussDens
  rw [mul_left_comm, ← realExp_add]
  congr 2
  field_simp [hσ.ne']; ring

lemma likelihoodRatio_isL2 {m : ℕ} {d : Fin m → ℕ} (n : ℕ)
    (T T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ) :
    IsL2 T₀ σ (likelihoodRatio (n := n) T T₀ σ) := by
  let φ : (Fin n → TensorIdx d) → Fin n → ℝ → ℝ := fun ω t x =>
    realExp (((T (ω t) - T₀ (ω t)) * (x - T₀ (ω t))) / σ ^ 2 -
      (T (ω t) - T₀ (ω t)) ^ 2 / (2 * σ ^ 2))
  refine isL2_of_prod_continuous_exp_growth T₀ hσ φ ?_ ?_
  · intro ω t
    dsimp only [φ]
    exact realExp_continuous.comp
      ((((continuous_const.mul (continuous_id.sub continuous_const)).div_const (σ ^ 2)).sub
        continuous_const))
  · intro ω t
    let Δ := T (ω t) - T₀ (ω t)
    let μ₀ := T₀ (ω t)
    let C := realExp (|Δ * μ₀| / σ ^ 2 + Δ ^ 2 / (2 * σ ^ 2))
    let A := |Δ| / σ ^ 2
    refine ⟨C, A, (realExp_pos _).le, by positivity, fun x => ?_⟩
    dsimp only [φ]
    rw [abs_of_pos (realExp_pos _), ← realExp_add]
    refine realExp_mono ?_
    have h1 : Δ * x ≤ |Δ| * |x| := by have := le_abs_self (Δ * x); rwa [abs_mul] at this
    have h2 : -(Δ * μ₀) ≤ |Δ * μ₀| := neg_le_abs _
    have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
    have hsplit : (Δ * (x - μ₀)) / σ ^ 2 - Δ ^ 2 / (2 * σ ^ 2) =
        (Δ * x) / σ ^ 2 + (-(Δ * μ₀)) / σ ^ 2 - Δ ^ 2 / (2 * σ ^ 2) := by ring
    rw [hsplit]
    have hd1 : Δ * x / σ ^ 2 ≤ |Δ| / σ ^ 2 * |x| := by
      rw [show |Δ| / σ ^ 2 * |x| = |Δ| * |x| / σ ^ 2 by ring]
      exact div_le_div_of_nonneg_right h1 hσ2.le
    have hd2 : -(Δ * μ₀) / σ ^ 2 ≤ |Δ * μ₀| / σ ^ 2 := div_le_div_of_nonneg_right h2 hσ2.le
    have hd3 : 0 ≤ Δ ^ 2 / (2 * σ ^ 2) := by positivity
    linarith

lemma expect_eq_expect_mul_likelihoodRatio {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ) (g : Sample d n → ℝ) :
    expect T σ g = expect T₀ σ (fun z => g z * likelihoodRatio T T₀ σ z) := by
  unfold expect
  congr 1
  refine Finset.sum_congr rfl fun ω _ => lebInt_congr fun y => ?_
  rw [mul_assoc, likelihoodRatio_mul_obsDens T T₀ hσ ω y]

lemma expect_likelihoodRatio_eq_one {m : ℕ} {d : Fin m → ℕ} (n : ℕ)
    (hd : ∀ j, 0 < d j) (T T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ) :
    expect T₀ σ (likelihoodRatio (n := n) T T₀ σ) = 1 := by
  have h1 := expect_eq_expect_mul_likelihoodRatio T T₀ hσ (fun _ : Sample d n => (1 : ℝ))
  rw [expect_const n hd T hσ 1] at h1
  simpa using h1.symm

lemma cov_likelihoodRatio {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (hd : ∀ j, 0 < d j) (T T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ)
    {g : Sample d n → ℝ} (hg : IsL2 T₀ σ g) :
    cov T₀ σ g (likelihoodRatio T T₀ σ) = expect T σ g - expect T₀ σ g := by
  have hL := likelihoodRatio_isL2 n T T₀ hσ
  have hL1 := expect_likelihoodRatio_eq_one n hd T T₀ hσ
  have hLm : expect T₀ σ (fun z : Sample d n => likelihoodRatio T T₀ σ z - 1) = 0 := by
    have hsub := expect_sub T₀ σ (f := likelihoodRatio T T₀ σ) (h := fun _ => 1)
      (isL2_isLebInt hσ hL) (isL2_isLebInt hσ (isL2_const n T₀ hσ 1))
    rw [hsub, hL1, expect_const n hd T₀ hσ 1, sub_self]
  have hcov_eq : cov T₀ σ g (likelihoodRatio T T₀ σ) =
      cov T₀ σ g (fun z : Sample d n => likelihoodRatio T T₀ σ z - 1) := by
    have hsub : (fun z : Sample d n => likelihoodRatio T T₀ σ z - 1) =
        (fun z : Sample d n => likelihoodRatio T T₀ σ z + (-1)) := by ext z; ring
    rw [hsub, cov_add_right T₀ hσ hg hL (isL2_const n T₀ hσ (-1)), cov_const_right hd T₀ hσ g (-1),
      add_zero]
  have hsub2 := expect_sub T₀ σ (f := fun z => g z * likelihoodRatio T T₀ σ z) (h := g)
    (isL2_isLebInt_mul hσ hg hL) (isL2_isLebInt hσ hg)
  calc cov T₀ σ g (likelihoodRatio T T₀ σ)
      = cov T₀ σ g (fun z : Sample d n => likelihoodRatio T T₀ σ z - 1) := hcov_eq
    _ = expect T₀ σ (fun z : Sample d n => g z * (likelihoodRatio T T₀ σ z - 1)) :=
        cov_eq_expect_mul_of_mean_zero T₀ hσ hg (isL2_sub hσ hL (isL2_const n T₀ hσ 1)) hLm
    _ = expect T₀ σ (fun z : Sample d n => g z * likelihoodRatio T T₀ σ z - g z) :=
        expect_congr T₀ σ fun z => by ring
    _ = expect T₀ σ (fun z : Sample d n => g z * likelihoodRatio T T₀ σ z) - expect T₀ σ g := hsub2
    _ = expect T σ g - expect T₀ σ g := by rw [← expect_eq_expect_mul_likelihoodRatio T T₀ hσ g]

/-- Exact Gaussian likelihood-ratio Gram kernel:
`E_{T₀}[L_{T₁} L_{T₂}] = ((1/d*) ∑_ω exp((T₁ - T₀)_ω (T₂ - T₀)_ω / σ²))^n`. -/
lemma expect_likelihoodRatio_mul {m : ℕ} {d : Fin m → ℕ} (n : ℕ)
    {σ : ℝ} (hσ : 0 < σ) (T₀ T₁ T₂ : Tensor d) :
    expect T₀ σ (fun z : Sample d n => likelihoodRatio T₁ T₀ σ z * likelihoodRatio T₂ T₀ σ z) =
      ((dStar d : ℝ)⁻¹ * ∑ idx : TensorIdx d,
        realExp ((T₁ idx - T₀ idx) * (T₂ idx - T₀ idx) / σ ^ 2)) ^ n := by
  have h1d : ∀ idx : TensorIdx d,
      lebInt1 (fun x =>
        realExp (((T₁ idx - T₀ idx) * (x - T₀ idx)) / σ ^ 2 - (T₁ idx - T₀ idx) ^ 2 / (2 * σ ^ 2)) *
        realExp (((T₂ idx - T₀ idx) * (x - T₀ idx)) / σ ^ 2 - (T₂ idx - T₀ idx) ^ 2 / (2 * σ ^ 2)) *
        gaussDens (T₀ idx) σ x) =
      realExp ((T₁ idx - T₀ idx) * (T₂ idx - T₀ idx) / σ ^ 2) := by
    intro idx
    set Δ₁ := T₁ idx - T₀ idx
    set Δ₂ := T₂ idx - T₀ idx
    set μ₀ := T₀ idx
    set t := (Δ₁ + Δ₂) / σ ^ 2
    set c := -((Δ₁ + Δ₂) * μ₀) / σ ^ 2 - (Δ₁ ^ 2 + Δ₂ ^ 2) / (2 * σ ^ 2)
    have hpt : ∀ x : ℝ,
        realExp ((Δ₁ * (x - μ₀)) / σ ^ 2 - Δ₁ ^ 2 / (2 * σ ^ 2)) *
        realExp ((Δ₂ * (x - μ₀)) / σ ^ 2 - Δ₂ ^ 2 / (2 * σ ^ 2)) *
        gaussDens μ₀ σ x =
        realExp c * (realExp (t * x) * gaussDens μ₀ σ x) := by
      intro x
      rw [← mul_assoc, ← realExp_add, ← realExp_add]
      have hexp : Δ₁ * (x - μ₀) / σ ^ 2 - Δ₁ ^ 2 / (2 * σ ^ 2) +
          (Δ₂ * (x - μ₀) / σ ^ 2 - Δ₂ ^ 2 / (2 * σ ^ 2)) = c + t * x := by
        dsimp only [t, c]; field_simp [hσ.ne']; ring
      rw [hexp]
    have hcongr : lebInt1 (fun x =>
        realExp ((Δ₁ * (x - μ₀)) / σ ^ 2 - Δ₁ ^ 2 / (2 * σ ^ 2)) *
        realExp ((Δ₂ * (x - μ₀)) / σ ^ 2 - Δ₂ ^ 2 / (2 * σ ^ 2)) *
        gaussDens μ₀ σ x) =
        lebInt1 (fun x => realExp c * (realExp (t * x) * gaussDens μ₀ σ x)) :=
      lebInt_congr fun y => hpt (y 0)
    rw [hcongr,
      lebInt1_smul (realExp c) (isLebInt1_exp_mul_gaussDens t μ₀ hσ),
      lebInt1_gauss_mgf t μ₀ hσ, ← realExp_add]
    have hexp2 : c + (μ₀ * t + σ ^ 2 * t ^ 2 / 2) = Δ₁ * Δ₂ / σ ^ 2 := by
      dsimp only [t, c]; field_simp [hσ.ne']; ring
    rw [hexp2]
  have h1d_int : ∀ idx : TensorIdx d,
      IsLebInt1 (fun x =>
        realExp (((T₁ idx - T₀ idx) * (x - T₀ idx)) / σ ^ 2 - (T₁ idx - T₀ idx) ^ 2 / (2 * σ ^ 2)) *
        realExp (((T₂ idx - T₀ idx) * (x - T₀ idx)) / σ ^ 2 - (T₂ idx - T₀ idx) ^ 2 / (2 * σ ^ 2)) *
        gaussDens (T₀ idx) σ x) := by
    intro idx
    set Δ₁ := T₁ idx - T₀ idx
    set Δ₂ := T₂ idx - T₀ idx
    set μ₀ := T₀ idx
    set t := (Δ₁ + Δ₂) / σ ^ 2
    set c := -((Δ₁ + Δ₂) * μ₀) / σ ^ 2 - (Δ₁ ^ 2 + Δ₂ ^ 2) / (2 * σ ^ 2)
    refine isLebInt_congr (isLebInt1_smul (realExp c) (isLebInt1_exp_mul_gaussDens t μ₀ hσ)) fun
      y => ?_
    dsimp only
    rw [← mul_assoc, ← realExp_add, ← realExp_add]
    have hexp : c + t * y 0 = Δ₁ * (y 0 - μ₀) / σ ^ 2 - Δ₁ ^ 2 / (2 * σ ^ 2) +
        (Δ₂ * (y 0 - μ₀) / σ ^ 2 - Δ₂ ^ 2 / (2 * σ ^ 2)) := by
      dsimp only [t, c]; field_simp [hσ.ne']; ring
    rw [hexp]
  unfold expect
  have hω : ∀ ω : Fin n → TensorIdx d,
      lebInt (fun y : Fin n → ℝ =>
        (likelihoodRatio T₁ T₀ σ (fun t => (ω t, y t)) *
         likelihoodRatio T₂ T₀ σ (fun t => (ω t, y t))) * obsDens T₀ σ ω y) =
      ∏ t : Fin n, realExp ((T₁ (ω t) - T₀ (ω t)) * (T₂ (ω t) - T₀ (ω t)) / σ ^ 2) := by
    intro ω
    have hprod_eq : ∀ y : Fin n → ℝ,
        (likelihoodRatio T₁ T₀ σ (fun t => (ω t, y t)) *
         likelihoodRatio T₂ T₀ σ (fun t => (ω t, y t))) * obsDens T₀ σ ω y =
        ∏ t : Fin n,
          (realExp (((T₁ (ω t) - T₀ (ω t)) * (y t - T₀ (ω t))) / σ ^ 2 -
            (T₁ (ω t) - T₀ (ω t)) ^ 2 / (2 * σ ^ 2)) *
           realExp (((T₂ (ω t) - T₀ (ω t)) * (y t - T₀ (ω t))) / σ ^ 2 -
             (T₂ (ω t) - T₀ (ω t)) ^ 2 / (2 * σ ^ 2)) *
           gaussDens (T₀ (ω t)) σ (y t)) := by
      intro y
      simp only [likelihoodRatio, obsDens, ← Finset.prod_mul_distrib]
    rw [lebInt_congr hprod_eq, lebInt_prod
      (fun t x =>
        realExp (((T₁ (ω t) - T₀ (ω t)) * (x - T₀ (ω t))) / σ ^ 2 -
        (T₁ (ω t) - T₀ (ω t)) ^ 2 / (2 * σ ^ 2)) *
        realExp (((T₂ (ω t) - T₀ (ω t)) * (x - T₀ (ω t))) / σ ^ 2 -
          (T₂ (ω t) - T₀ (ω t)) ^ 2 / (2 * σ ^ 2)) *
        gaussDens (T₀ (ω t)) σ x)
      (fun t => h1d_int (ω t))]
    exact Finset.prod_congr rfl fun t _ => h1d (ω t)
  simp_rw [hω]
  have hsum_pow : (∑ ω : Fin n → TensorIdx d,
      ∏ t : Fin n, realExp ((T₁ (ω t) - T₀ (ω t)) * (T₂ (ω t) - T₀ (ω t)) / σ ^ 2)) =
      (∑ idx : TensorIdx d, realExp ((T₁ idx - T₀ idx) * (T₂ idx - T₀ idx) / σ ^ 2)) ^ n := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) (idx : TensorIdx d) =>
      realExp ((T₁ idx - T₀ idx) * (T₂ idx - T₀ idx) / σ ^ 2)), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  rw [hsum_pow, mul_pow, inv_pow]

/-- Global unbiasedness on the fixed-multilinear-rank Tucker manifold `M_r`
for the linear functional `g_I(T) = ⟨T, I⟩`. -/
def IsUnbiased {m : ℕ} {d : Fin m → ℕ} (r : Fin m → ℕ)
    (I : Tensor d) (n : ℕ) (σ : ℝ) (g : Sample d n → ℝ) : Prop :=
  ∀ T ∈ tuckerManifold r, expect T σ g = frobInner T I

/-- Local (first-order) unbiasedness at `T₀ ∈ M_r` for the linear functional `g_I(T) = ⟨T, I⟩`,
literally matching the authoritative SolveAll specification:
`d/ds E_{γ(s)}[g]|_{s=0} = ⟨γ'(0), I⟩` along every smooth curve `γ` in `M_r` with `γ(0) = T₀`. -/
def IsLocallyUnbiased {m : ℕ} {d : Fin m → ℕ} (r : Fin m → ℕ)
    (T₀ I : Tensor d) (n : ℕ) (σ : ℝ) (g : Sample d n → ℝ) : Prop :=
  ∀ γ : ℝ → Tensor d, IsSmoothCurveIn r T₀ γ →
    HasDerivAt (fun s => expect (γ s) σ g) (frobInner (deriv γ 0) I) 0


end ObservationModel
end SolveAll.TuckerManifoldIntrinsicCRLB

end

end Papers.tucker_crlb
