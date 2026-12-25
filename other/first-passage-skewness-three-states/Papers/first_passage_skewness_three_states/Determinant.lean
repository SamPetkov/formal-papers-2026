module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "A sharp lower bound for entropy first-passage skewness in a three-state Markov
ring",
Hexagon 2611.00566v1 (2026), https://hexagonmath.org/2611.00566v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/first-passage-skewness-three-states/tree/010e6ca1e68bab62ab75ab7411cd29762554695e
-/

public import Papers.first_passage_skewness_three_states.Model
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Tilted determinants, symmetric Hermitian tilts, and the 7-square discriminant SOS

This module formalizes the exact `3 × 3` matrix determinants from Sections 3–4 of
*A sharp lower bound for entropy first-passage skewness in a three-state Markov ring*
(Samuil Petkov) and the first-step ladder determinant from the independent review:

- Explicit `3 × 3` matrix constructor `mk3` and cofactor determinant formula.
- Arbitrary three-edge fugacity tilted backward generator `tiltedMatrix` and exact
  determinant `det(ξ I - L) = ξ³ + a ξ² + b ξ + C - U (t₀ t₁ t₂) - V / (t₀ t₁ t₂)`.
- Specialization to the entropy-tilted generator `L_z` (paper eq. (31), `eq:det`).
- Independent first-step upward-passage ladder matrix determinant.
- Real symmetric `3 × 3` representatives `symTiltPos` (`θ = 0`) and `symTiltNeg`
  (`θ = π`) of the two Hermitian entropy tilts at `z = -1/2 + i θ / A`, with exact
  characteristic polynomials `ξ³ + a ξ² + b ξ + k D` and `ξ³ + a ξ² + b ξ + D / k`.
- Ilyushechkin's exact 7-square polynomial SOS identity showing that every real
  symmetric `3 × 3` matrix has nonnegative cubic characteristic discriminant,
  yielding nonnegative discriminants for both normalized cubics `y³ + α y² + y + k δ`
  and `y³ + α y² + y + δ / k` (paper eq. (40), `eq:cubics`).
-/

namespace Papers.first_passage_skewness_three_states

@[expose] public section

noncomputable section

namespace FirstPassageSkewness

/-! ### Explicit `3 × 3` matrix helper -/

/-- Explicit `3 × 3` real matrix indexed by `Fin 3`. -/
def mk3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02
    | 1, 0 => a10 | 1, 1 => a11 | 1, 2 => a12
    | 2, 0 => a20 | 2, 1 => a21 | _, _ => a22

private lemma mk3_00 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) :
    mk3 a00 a01 a02 a10 a11 a12 a20 a21 a22 0 0 = a00 := rfl
private lemma mk3_01 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) :
    mk3 a00 a01 a02 a10 a11 a12 a20 a21 a22 0 1 = a01 := rfl
private lemma mk3_02 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) :
    mk3 a00 a01 a02 a10 a11 a12 a20 a21 a22 0 2 = a02 := rfl
private lemma mk3_10 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) :
    mk3 a00 a01 a02 a10 a11 a12 a20 a21 a22 1 0 = a10 := rfl
private lemma mk3_11 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) :
    mk3 a00 a01 a02 a10 a11 a12 a20 a21 a22 1 1 = a11 := rfl
private lemma mk3_12 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) :
    mk3 a00 a01 a02 a10 a11 a12 a20 a21 a22 1 2 = a12 := rfl
private lemma mk3_20 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) :
    mk3 a00 a01 a02 a10 a11 a12 a20 a21 a22 2 0 = a20 := rfl
private lemma mk3_21 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) :
    mk3 a00 a01 a02 a10 a11 a12 a20 a21 a22 2 1 = a21 := rfl
private lemma mk3_22 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) :
    mk3 a00 a01 a02 a10 a11 a12 a20 a21 a22 2 2 = a22 := rfl

lemma det_mk3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) :
    (mk3 a00 a01 a02 a10 a11 a12 a20 a21 a22).det =
      a00 * (a11 * a22 - a12 * a21) -
      a01 * (a10 * a22 - a12 * a20) +
      a02 * (a10 * a21 - a11 * a20) := by
  rw [Matrix.det_fin_three]
  simp only [mk3_00, mk3_01, mk3_02, mk3_10, mk3_11, mk3_12, mk3_20, mk3_21, mk3_22]
  ring

lemma xi_smul_one_sub_mk3 (ξ a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) :
    ξ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - mk3 a00 a01 a02 a10 a11 a12 a20 a21 a22 =
      mk3 (ξ - a00) (-a01) (-a02) (-a10) (ξ - a11) (-a12) (-a20) (-a21) (ξ - a22) := by
  ext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
    simp [mk3]
  | ⟨_ + 3, hi⟩, _ => exact absurd hi (by omega)
  | _, ⟨_ + 3, hj⟩ => exact absurd hj (by omega)

lemma det_xi_sub_mk3 (ξ a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) :
    (ξ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - mk3 a00 a01 a02 a10 a11 a12 a20 a21 a22).det =
      (ξ - a00) * ((ξ - a11) * (ξ - a22) - a12 * a21) +
      a01 * ((-a10) * (ξ - a22) - a12 * a20) -
      a02 * (a10 * a21 + (ξ - a11) * a20) := by
  rw [xi_smul_one_sub_mk3, det_mk3]
  ring

lemma isSymm_mk3 (d0 d1 d2 e0 e1 e2 : ℝ) :
    (mk3 d0 e0 e2 e0 d1 e1 e2 e1 d2).IsSymm := by
  ext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => rfl
  | ⟨_ + 3, hi⟩, _ => exact absurd hi (by omega)
  | _, ⟨_ + 3, hj⟩ => exact absurd hj (by omega)

/-! ### Tilted generator and ladder determinants -/

namespace RingRates

/-- Backward generator with arbitrary nonzero edge fugacities `t₀, t₁, t₂`. -/
def tiltedMatrix (Q : RingRates) (t₀ t₁ t₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  mk3 (-Q.exit0) (Q.u₀ * t₀) (Q.w₂ / t₂)
      (Q.w₀ / t₀) (-Q.exit1) (Q.u₁ * t₁)
      (Q.u₂ * t₂) (Q.w₁ / t₁) (-Q.exit2)

/-- Entropy-tilted backward generator `L_z` (paper eq. (23), `eq:tilt`). -/
def entropyTiltedMatrix (Q : RingRates) (z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Q.tiltedMatrix
    (Real.exp (z * Q.edgeIncrement 0))
    (Real.exp (z * Q.edgeIncrement 1))
    (Real.exp (z * Q.edgeIncrement 2))

/-- First-step upward-passage ladder matrix (independent review Section 3). -/
def ladderMatrix (Q : RingRates) (q f : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  mk3 (q + Q.exit0) (-Q.u₀) (-Q.w₂ * f)
      (-Q.w₀) (q + Q.exit1) (-Q.u₁)
      (-Q.u₂ / f) (-Q.w₁) (q + Q.exit2)

/-- Exact three-edge fugacity determinant:
`det(ξ I - L(t₀, t₁, t₂)) = ξ³ + a ξ² + b ξ + C - U (t₀ t₁ t₂) - V / (t₀ t₁ t₂)`. -/
theorem det_xi_sub_tiltedMatrix (Q : RingRates) (ξ t₀ t₁ t₂ : ℝ)
    (ht₀ : t₀ ≠ 0) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) :
    (ξ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Q.tiltedMatrix t₀ t₁ t₂).det =
      ξ ^ 3 + Q.coeffA * ξ ^ 2 + Q.coeffB * ξ + Q.C -
        Q.U * (t₀ * t₁ * t₂) - Q.V / (t₀ * t₁ * t₂) := by
  unfold tiltedMatrix
  rw [det_xi_sub_mk3]
  have hprod : t₀ * t₁ * t₂ ≠ 0 := mul_ne_zero (mul_ne_zero ht₀ ht₁) ht₂
  have hc0 : Q.u₀ * t₀ * (Q.w₀ / t₀) = Q.u₀ * Q.w₀ := by
    rw [← mul_div_assoc, show Q.u₀ * t₀ * Q.w₀ = Q.u₀ * Q.w₀ * t₀ by ring,
      mul_div_cancel_right₀ _ ht₀]
  have hc1 : Q.u₁ * t₁ * (Q.w₁ / t₁) = Q.u₁ * Q.w₁ := by
    rw [← mul_div_assoc, show Q.u₁ * t₁ * Q.w₁ = Q.u₁ * Q.w₁ * t₁ by ring,
      mul_div_cancel_right₀ _ ht₁]
  have hc2 : Q.u₂ * t₂ * (Q.w₂ / t₂) = Q.u₂ * Q.w₂ := by
    rw [← mul_div_assoc, show Q.u₂ * t₂ * Q.w₂ = Q.u₂ * Q.w₂ * t₂ by ring,
      mul_div_cancel_right₀ _ ht₂]
  have hVdiv : (Q.w₂ / t₂) * (Q.w₀ / t₀) * (Q.w₁ / t₁) = Q.V / (t₀ * t₁ * t₂) := by
    rw [div_mul_div_comm, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero ht₂ ht₀) ht₁) hprod]
    unfold V; ring
  have hexp :
      (ξ - -Q.exit0) * ((ξ - -Q.exit1) * (ξ - -Q.exit2) - Q.u₁ * t₁ * (Q.w₁ / t₁)) +
        Q.u₀ * t₀ * (-(Q.w₀ / t₀) * (ξ - -Q.exit2) - Q.u₁ * t₁ * (Q.u₂ * t₂)) -
        Q.w₂ / t₂ * (Q.w₀ / t₀ * (Q.w₁ / t₁) + (ξ - -Q.exit1) * (Q.u₂ * t₂)) =
      (ξ + Q.exit0) * ((ξ + Q.exit1) * (ξ + Q.exit2) - Q.u₁ * t₁ * (Q.w₁ / t₁)) -
        (Q.u₀ * t₀ * (Q.w₀ / t₀)) * (ξ + Q.exit2) -
        Q.u₀ * Q.u₁ * Q.u₂ * (t₀ * t₁ * t₂) -
        (Q.w₂ / t₂) * (Q.w₀ / t₀) * (Q.w₁ / t₁) -
        (Q.u₂ * t₂ * (Q.w₂ / t₂)) * (ξ + Q.exit1) := by ring
  rw [hexp, hc0, hc1, hc2, hVdiv]
  unfold coeffA coeffB C U exit0 exit1 exit2 V
  ring

/-- Exact entropy-tilted characteristic polynomial (paper eq. (31), `eq:det`):
`det(ξ I - L_z) = ξ³ + a ξ² + b ξ + C - U e^{Az} - V e^{-Az}`. -/
theorem det_xi_sub_entropyTiltedMatrix (Q : RingRates) (ξ z : ℝ) :
    (ξ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Q.entropyTiltedMatrix z).det =
      ξ ^ 3 + Q.coeffA * ξ ^ 2 + Q.coeffB * ξ + Q.C -
        Q.U * Real.exp (Q.affinity * z) - Q.V * Real.exp (-(Q.affinity * z)) := by
  unfold entropyTiltedMatrix
  rw [Q.det_xi_sub_tiltedMatrix ξ _ _ _
    (Real.exp_pos _).ne' (Real.exp_pos _).ne' (Real.exp_pos _).ne']
  have hprod :
      Real.exp (z * Q.edgeIncrement 0) * Real.exp (z * Q.edgeIncrement 1) *
        Real.exp (z * Q.edgeIncrement 2) = Real.exp (Q.affinity * z) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    calc z * Q.edgeIncrement 0 + z * Q.edgeIncrement 1 + z * Q.edgeIncrement 2
        = z * (Q.edgeIncrement 0 + Q.edgeIncrement 1 + Q.edgeIncrement 2) := by ring
      _ = z * Q.affinity := by rw [Q.sum_edgeIncrements]
      _ = Q.affinity * z := by ring
  rw [hprod, div_eq_mul_inv, ← Real.exp_neg]

/-- Exact first-step ladder determinant:
`det M_ladder(q, f) = q³ + a q² + b q + C - U / f - V f`. -/
theorem det_ladderMatrix (Q : RingRates) (q f : ℝ) (hf : f ≠ 0) :
    (Q.ladderMatrix q f).det =
      q ^ 3 + Q.coeffA * q ^ 2 + Q.coeffB * q + Q.C - Q.U / f - Q.V * f := by
  unfold ladderMatrix
  rw [det_mk3]
  have hf_cancel : -Q.w₂ * f * (-Q.u₂ / f) = Q.u₂ * Q.w₂ := by
    rw [← mul_div_assoc, show -Q.w₂ * f * -Q.u₂ = (Q.u₂ * Q.w₂) * f by ring,
      mul_div_cancel_right₀ _ hf]
  have hU_term : -Q.u₀ * (-Q.u₁ * (-Q.u₂ / f)) = -(Q.U / f) := by
    rw [← mul_div_assoc, ← mul_div_assoc,
      show -Q.u₀ * (-Q.u₁ * -Q.u₂) = -Q.U by unfold U; ring, neg_div]
  have hexp :
      (q + Q.exit0) * ((q + Q.exit1) * (q + Q.exit2) - -Q.u₁ * -Q.w₁) -
        -Q.u₀ * (-Q.w₀ * (q + Q.exit2) - -Q.u₁ * (-Q.u₂ / f)) +
        -Q.w₂ * f * (-Q.w₀ * -Q.w₁ - (q + Q.exit1) * (-Q.u₂ / f)) =
      (q + Q.exit0) * ((q + Q.exit1) * (q + Q.exit2) - Q.u₁ * Q.w₁) -
        Q.u₀ * Q.w₀ * (q + Q.exit2) +
        (-Q.u₀ * (-Q.u₁ * (-Q.u₂ / f))) -
        Q.w₀ * Q.w₁ * Q.w₂ * f -
        (-Q.w₂ * f * (-Q.u₂ / f)) * (q + Q.exit1) := by ring
  rw [hexp, hf_cancel, hU_term]
  unfold coeffA coeffB C U V exit0 exit1 exit2
  ring

/-! ### Real symmetric representatives of the two Hermitian tilts (paper Section 4) -/

/-- Real symmetric matrix representing the Hermitian tilt `z = -1/2` (`θ = 0`). -/
def symTiltPos (Q : RingRates) : Matrix (Fin 3) (Fin 3) ℝ :=
  mk3 (-Q.exit0) (Real.sqrt (Q.u₀ * Q.w₀)) (Real.sqrt (Q.u₂ * Q.w₂))
      (Real.sqrt (Q.u₀ * Q.w₀)) (-Q.exit1) (Real.sqrt (Q.u₁ * Q.w₁))
      (Real.sqrt (Q.u₂ * Q.w₂)) (Real.sqrt (Q.u₁ * Q.w₁)) (-Q.exit2)

/-- Real symmetric matrix representing the Hermitian tilt `z = -1/2 + i π / A` (`θ = π`)
after diagonal unitary gauge transformation flipping edge `(0, 2)`. -/
def symTiltNeg (Q : RingRates) : Matrix (Fin 3) (Fin 3) ℝ :=
  mk3 (-Q.exit0) (Real.sqrt (Q.u₀ * Q.w₀)) (-Real.sqrt (Q.u₂ * Q.w₂))
      (Real.sqrt (Q.u₀ * Q.w₀)) (-Q.exit1) (Real.sqrt (Q.u₁ * Q.w₁))
      (-Real.sqrt (Q.u₂ * Q.w₂)) (Real.sqrt (Q.u₁ * Q.w₁)) (-Q.exit2)

lemma symTiltPos_isSymm (Q : RingRates) : Q.symTiltPos.IsSymm :=
  isSymm_mk3 _ _ _ _ _ _

lemma symTiltNeg_isSymm (Q : RingRates) : Q.symTiltNeg.IsSymm :=
  isSymm_mk3 _ _ _ _ _ _

lemma sqrt_edge_triple_prod (Q : RingRates) :
    Real.sqrt (Q.u₀ * Q.w₀) * Real.sqrt (Q.u₁ * Q.w₁) * Real.sqrt (Q.u₂ * Q.w₂) =
      Real.sqrt (Q.U * Q.V) := by
  rw [← Real.sqrt_mul (mul_pos Q.hu₀ Q.hw₀).le,
      ← Real.sqrt_mul (mul_pos (mul_pos Q.hu₀ Q.hw₀) (mul_pos Q.hu₁ Q.hw₁)).le]
  congr 1
  unfold U V; ring

/-- Characteristic polynomial of `symTiltPos` (`θ = 0`): `ξ³ + a ξ² + b ξ + k D`. -/
theorem det_xi_sub_symTiltPos (Q : RingRates) (ξ : ℝ) :
    (ξ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Q.symTiltPos).det =
      ξ ^ 3 + Q.coeffA * ξ ^ 2 + Q.coeffB * ξ + Q.paramK * Q.D := by
  unfold symTiltPos
  rw [det_xi_sub_mk3, Q.paramK_mul_D]
  have hs0 : Real.sqrt (Q.u₀ * Q.w₀) * Real.sqrt (Q.u₀ * Q.w₀) = Q.u₀ * Q.w₀ :=
    Real.mul_self_sqrt (mul_pos Q.hu₀ Q.hw₀).le
  have hs1 : Real.sqrt (Q.u₁ * Q.w₁) * Real.sqrt (Q.u₁ * Q.w₁) = Q.u₁ * Q.w₁ :=
    Real.mul_self_sqrt (mul_pos Q.hu₁ Q.hw₁).le
  have hs2 : Real.sqrt (Q.u₂ * Q.w₂) * Real.sqrt (Q.u₂ * Q.w₂) = Q.u₂ * Q.w₂ :=
    Real.mul_self_sqrt (mul_pos Q.hu₂ Q.hw₂).le
  have hprod := Q.sqrt_edge_triple_prod
  have hexp :
      (ξ - -Q.exit0) * ((ξ - -Q.exit1) * (ξ - -Q.exit2) -
          Real.sqrt (Q.u₁ * Q.w₁) * Real.sqrt (Q.u₁ * Q.w₁)) +
        Real.sqrt (Q.u₀ * Q.w₀) * (-Real.sqrt (Q.u₀ * Q.w₀) * (ξ - -Q.exit2) -
          Real.sqrt (Q.u₁ * Q.w₁) * Real.sqrt (Q.u₂ * Q.w₂)) -
        Real.sqrt (Q.u₂ * Q.w₂) * (Real.sqrt (Q.u₀ * Q.w₀) * Real.sqrt (Q.u₁ * Q.w₁) +
          (ξ - -Q.exit1) * Real.sqrt (Q.u₂ * Q.w₂)) =
      (ξ + Q.exit0) * ((ξ + Q.exit1) * (ξ + Q.exit2) -
          Real.sqrt (Q.u₁ * Q.w₁) * Real.sqrt (Q.u₁ * Q.w₁)) -
        (Real.sqrt (Q.u₀ * Q.w₀) * Real.sqrt (Q.u₀ * Q.w₀)) * (ξ + Q.exit2) -
        (Real.sqrt (Q.u₂ * Q.w₂) * Real.sqrt (Q.u₂ * Q.w₂)) * (ξ + Q.exit1) -
        2 * (Real.sqrt (Q.u₀ * Q.w₀) * Real.sqrt (Q.u₁ * Q.w₁) * Real.sqrt (Q.u₂ * Q.w₂)) := by
    ring
  rw [hexp, hs0, hs1, hs2, hprod]
  unfold coeffA coeffB C U V exit0 exit1 exit2
  ring

/-- Characteristic polynomial of `symTiltNeg` (`θ = π`): `ξ³ + a ξ² + b ξ + D / k`. -/
theorem det_xi_sub_symTiltNeg (Q : RingRates) (ξ : ℝ) :
    (ξ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Q.symTiltNeg).det =
      ξ ^ 3 + Q.coeffA * ξ ^ 2 + Q.coeffB * ξ + Q.D / Q.paramK := by
  unfold symTiltNeg
  rw [det_xi_sub_mk3, Q.D_div_paramK]
  have hs0 : Real.sqrt (Q.u₀ * Q.w₀) * Real.sqrt (Q.u₀ * Q.w₀) = Q.u₀ * Q.w₀ :=
    Real.mul_self_sqrt (mul_pos Q.hu₀ Q.hw₀).le
  have hs1 : Real.sqrt (Q.u₁ * Q.w₁) * Real.sqrt (Q.u₁ * Q.w₁) = Q.u₁ * Q.w₁ :=
    Real.mul_self_sqrt (mul_pos Q.hu₁ Q.hw₁).le
  have hs2 : Real.sqrt (Q.u₂ * Q.w₂) * Real.sqrt (Q.u₂ * Q.w₂) = Q.u₂ * Q.w₂ :=
    Real.mul_self_sqrt (mul_pos Q.hu₂ Q.hw₂).le
  have hprod := Q.sqrt_edge_triple_prod
  have hexp :
      (ξ - -Q.exit0) * ((ξ - -Q.exit1) * (ξ - -Q.exit2) -
          Real.sqrt (Q.u₁ * Q.w₁) * Real.sqrt (Q.u₁ * Q.w₁)) +
        Real.sqrt (Q.u₀ * Q.w₀) * (-Real.sqrt (Q.u₀ * Q.w₀) * (ξ - -Q.exit2) -
          Real.sqrt (Q.u₁ * Q.w₁) * -Real.sqrt (Q.u₂ * Q.w₂)) -
        -Real.sqrt (Q.u₂ * Q.w₂) * (Real.sqrt (Q.u₀ * Q.w₀) * Real.sqrt (Q.u₁ * Q.w₁) +
          (ξ - -Q.exit1) * -Real.sqrt (Q.u₂ * Q.w₂)) =
      (ξ + Q.exit0) * ((ξ + Q.exit1) * (ξ + Q.exit2) -
          Real.sqrt (Q.u₁ * Q.w₁) * Real.sqrt (Q.u₁ * Q.w₁)) -
        (Real.sqrt (Q.u₀ * Q.w₀) * Real.sqrt (Q.u₀ * Q.w₀)) * (ξ + Q.exit2) -
        (Real.sqrt (Q.u₂ * Q.w₂) * Real.sqrt (Q.u₂ * Q.w₂)) * (ξ + Q.exit1) +
        2 * (Real.sqrt (Q.u₀ * Q.w₀) * Real.sqrt (Q.u₁ * Q.w₁) * Real.sqrt (Q.u₂ * Q.w₂)) := by
    ring
  rw [hexp, hs0, hs1, hs2, hprod]
  unfold coeffA coeffB C U V exit0 exit1 exit2
  ring

end RingRates

/-! ### Cubic discriminant and Ilyushechkin's 7-square SOS theorem -/

/-- Discriminant of the monic cubic `ξ³ + c₂ ξ² + c₁ ξ + c₀`. -/
def cubicDisc (c₂ c₁ c₀ : ℝ) : ℝ :=
  c₂ ^ 2 * c₁ ^ 2 - 4 * c₁ ^ 3 - 4 * c₂ ^ 3 * c₀ + 18 * c₂ * c₁ * c₀ - 27 * c₀ ^ 2

/-- Scaling of the cubic discriminant under `ξ = √b · y`. -/
lemma cubicDisc_scale (a b c₀ : ℝ) (hb : 0 < b) :
    cubicDisc a b c₀ = b ^ 3 * cubicDisc (a / Real.sqrt b) 1 (c₀ / (b * Real.sqrt b)) := by
  unfold cubicDisc
  have hsb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  have hsq : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
  have hα2 : (a / Real.sqrt b) ^ 2 = a ^ 2 / b := by
    rw [div_pow, hsq]
  have hα3γ : (a / Real.sqrt b) ^ 3 * (c₀ / (b * Real.sqrt b)) = a ^ 3 * c₀ / b ^ 3 := by
    rw [div_pow, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (pow_ne_zero 3 hsb) (mul_ne_zero hb.ne' hsb))
        (pow_ne_zero 3 hb.ne')]
    calc a ^ 3 * c₀ * b ^ 3
        = a ^ 3 * c₀ * (b * (Real.sqrt b ^ 2) ^ 2) := by rw [hsq]; ring
      _ = a ^ 3 * c₀ * (Real.sqrt b ^ 3 * (b * Real.sqrt b)) := by ring
  have hαγ : (a / Real.sqrt b) * (c₀ / (b * Real.sqrt b)) = a * c₀ / b ^ 2 := by
    rw [div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero hsb (mul_ne_zero hb.ne' hsb)) (pow_ne_zero 2 hb.ne')]
    calc a * c₀ * b ^ 2 = a * c₀ * (b * Real.sqrt b ^ 2) := by rw [hsq]; ring
      _ = a * c₀ * (Real.sqrt b * (b * Real.sqrt b)) := by ring
  have hγ2 : (c₀ / (b * Real.sqrt b)) ^ 2 = c₀ ^ 2 / b ^ 3 := by
    rw [div_pow, mul_pow, hsq]; ring
  rw [one_pow, one_pow, mul_one, mul_one, mul_one, hα2, hγ2,
    mul_assoc 4 ((a / Real.sqrt b) ^ 3), hα3γ, mul_assoc 18 (a / Real.sqrt b), hαγ]
  have hb1 : a ^ 2 / b * b = a ^ 2 := div_mul_cancel₀ _ hb.ne'
  have hb2 : a * c₀ / b ^ 2 * b ^ 2 = a * c₀ := div_mul_cancel₀ _ (pow_ne_zero 2 hb.ne')
  have hb3 : a ^ 3 * c₀ / b ^ 3 * b ^ 3 = a ^ 3 * c₀ := div_mul_cancel₀ _ (pow_ne_zero 3 hb.ne')
  have hb4 : c₀ ^ 2 / b ^ 3 * b ^ 3 = c₀ ^ 2 := div_mul_cancel₀ _ (pow_ne_zero 3 hb.ne')
  calc a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c₀ + 18 * a * b * c₀ - 27 * c₀ ^ 2
      = (a ^ 2 / b * b) * b ^ 2 - 4 * b ^ 3 - 4 * (a ^ 3 * c₀ / b ^ 3 * b ^ 3) +
          18 * (a * c₀ / b ^ 2 * b ^ 2) * b - 27 * (c₀ ^ 2 / b ^ 3 * b ^ 3) := by
        rw [hb1, hb2, hb3, hb4]; ring
    _ = b ^ 3 * (a ^ 2 / b - 4 - 4 * (a ^ 3 * c₀ / b ^ 3) +
          18 * (a * c₀ / b ^ 2) - 27 * (c₀ ^ 2 / b ^ 3)) := by ring

/-- Ilyushechkin's exact 7-square sum-of-squares identity for the characteristic cubic
discriminant of an arbitrary real symmetric `3 × 3` matrix
`M = [[d0, e0, e2], [e0, d1, e1], [e2, e1, d2]]`. -/
theorem symmetric_three_by_three_disc_eq_sos (d0 d1 d2 e0 e1 e2 : ℝ) :
    let c₂ := -(d0 + d1 + d2)
    let c₁ := d0 * d1 + d1 * d2 + d2 * d0 - e0 ^ 2 - e1 ^ 2 - e2 ^ 2
    let c₀ := -(d0 * d1 * d2 + 2 * e0 * e1 * e2 - d0 * e1 ^ 2 - d1 * e2 ^ 2 - d2 * e0 ^ 2)
    let p0 := (d0 - d1) * (d1 - d2) * (d2 - d0) + (d0 - d1) * e0 ^ 2 +
              (d1 - d2) * e1 ^ 2 + (d2 - d0) * e2 ^ 2
    let q1 := (d1 - d0) * e1 * e2 + e0 * (e2 ^ 2 - e1 ^ 2)
    let q2 := (d2 - d0) * e0 * e1 + e2 * (e0 ^ 2 - e1 ^ 2)
    let q3 := (d2 - d1) * e0 * e2 + e1 * (e0 ^ 2 - e2 ^ 2)
    let s1 := 2 * (d0 - d2) * (d2 - d1) * e0 + (2 * d2 - d0 - d1) * e1 * e2 +
              e0 * (2 * e0 ^ 2 - e1 ^ 2 - e2 ^ 2)
    let s2 := 2 * (d0 - d1) * (d1 - d2) * e2 + (2 * d1 - d0 - d2) * e0 * e1 +
              e2 * (2 * e2 ^ 2 - e0 ^ 2 - e1 ^ 2)
    let s3 := 2 * (d1 - d0) * (d0 - d2) * e1 + (2 * d0 - d1 - d2) * e0 * e2 +
              e1 * (2 * e1 ^ 2 - e0 ^ 2 - e2 ^ 2)
    cubicDisc c₂ c₁ c₀ =
      p0 ^ 2 + s1 ^ 2 + s2 ^ 2 + s3 ^ 2 + 15 * (q1 ^ 2 + q2 ^ 2 + q3 ^ 2) := by
  intro c₂ c₁ c₀ p0 q1 q2 q3 s1 s2 s3
  dsimp only [cubicDisc, c₂, c₁, c₀, p0, q1, q2, q3, s1, s2, s3]
  ring

/-- Every real symmetric `3 × 3` matrix has nonnegative characteristic cubic discriminant. -/
theorem symmetric_three_by_three_disc_nonneg (d0 d1 d2 e0 e1 e2 : ℝ) :
    let c₂ := -(d0 + d1 + d2)
    let c₁ := d0 * d1 + d1 * d2 + d2 * d0 - e0 ^ 2 - e1 ^ 2 - e2 ^ 2
    let c₀ := -(d0 * d1 * d2 + 2 * e0 * e1 * e2 - d0 * e1 ^ 2 - d1 * e2 ^ 2 - d2 * e0 ^ 2)
    0 ≤ cubicDisc c₂ c₁ c₀ := by
  intro c₂ c₁ c₀
  rw [symmetric_three_by_three_disc_eq_sos d0 d1 d2 e0 e1 e2]
  positivity

namespace RingRates

/-- Discriminant nonnegativity for the normalized `θ = 0` Hermitian-tilt cubic
`y³ + α y² + y + k δ` (paper eq. (40), `eq:cubics`). -/
theorem disc_pos_tilt_nonneg (Q : RingRates) :
    0 ≤ cubicDisc Q.paramAlpha 1 (Q.paramK * Q.paramDelta) := by
  have hdisc := symmetric_three_by_three_disc_nonneg
    (-Q.exit0) (-Q.exit1) (-Q.exit2)
    (Real.sqrt (Q.u₀ * Q.w₀)) (Real.sqrt (Q.u₁ * Q.w₁)) (Real.sqrt (Q.u₂ * Q.w₂))
  have hs0 : Real.sqrt (Q.u₀ * Q.w₀) ^ 2 = Q.u₀ * Q.w₀ := Real.sq_sqrt (mul_pos Q.hu₀ Q.hw₀).le
  have hs1 : Real.sqrt (Q.u₁ * Q.w₁) ^ 2 = Q.u₁ * Q.w₁ := Real.sq_sqrt (mul_pos Q.hu₁ Q.hw₁).le
  have hs2 : Real.sqrt (Q.u₂ * Q.w₂) ^ 2 = Q.u₂ * Q.w₂ := Real.sq_sqrt (mul_pos Q.hu₂ Q.hw₂).le
  have hc2 : -(-Q.exit0 + -Q.exit1 + -Q.exit2) = Q.coeffA := by
    rw [Q.coeffA_eq_exit_sum]; ring
  have hc1 : (-Q.exit0) * (-Q.exit1) + (-Q.exit1) * (-Q.exit2) + (-Q.exit2) * (-Q.exit0) -
      Real.sqrt (Q.u₀ * Q.w₀) ^ 2 - Real.sqrt (Q.u₁ * Q.w₁) ^ 2 - Real.sqrt (Q.u₂ * Q.w₂) ^ 2 =
      Q.coeffB := by
    rw [hs0, hs1, hs2, Q.coeffB_eq_exit]; ring
  have hc0 : -((-Q.exit0) * (-Q.exit1) * (-Q.exit2) +
      2 * Real.sqrt (Q.u₀ * Q.w₀) * Real.sqrt (Q.u₁ * Q.w₁) * Real.sqrt (Q.u₂ * Q.w₂) -
      (-Q.exit0) * Real.sqrt (Q.u₁ * Q.w₁) ^ 2 -
      (-Q.exit1) * Real.sqrt (Q.u₂ * Q.w₂) ^ 2 -
      (-Q.exit2) * Real.sqrt (Q.u₀ * Q.w₀) ^ 2) = Q.paramK * Q.D := by
    rw [hs0, hs1, hs2,
      show 2 * Real.sqrt (Q.u₀ * Q.w₀) * Real.sqrt (Q.u₁ * Q.w₁) * Real.sqrt (Q.u₂ * Q.w₂) =
        2 * (Real.sqrt (Q.u₀ * Q.w₀) * Real.sqrt (Q.u₁ * Q.w₁) * Real.sqrt (Q.u₂ * Q.w₂)) by ring,
      Q.sqrt_edge_triple_prod, Q.paramK_mul_D]
    unfold C U V exit0 exit1 exit2; ring
  have hraw : 0 ≤ cubicDisc Q.coeffA Q.coeffB (Q.paramK * Q.D) := by
    dsimp only at hdisc
    rw [hc2, hc1, hc0] at hdisc
    exact hdisc
  rw [cubicDisc_scale Q.coeffA Q.coeffB (Q.paramK * Q.D) Q.coeffB_pos] at hraw
  have hkd : Q.paramK * Q.D / (Q.coeffB * Real.sqrt Q.coeffB) = Q.paramK * Q.paramDelta := by
    unfold paramDelta; rw [mul_div_assoc]
  rw [hkd] at hraw
  change 0 ≤ Q.coeffB ^ 3 * cubicDisc Q.paramAlpha 1 (Q.paramK * Q.paramDelta) at hraw
  exact nonneg_of_mul_nonneg_right hraw (pow_pos Q.coeffB_pos 3)

/-- Discriminant nonnegativity for the normalized `θ = π` Hermitian-tilt cubic
`y³ + α y² + y + δ / k` (paper eq. (40), `eq:cubics`). -/
theorem disc_neg_tilt_nonneg (Q : RingRates) :
    0 ≤ cubicDisc Q.paramAlpha 1 (Q.paramDelta / Q.paramK) := by
  have hdisc := symmetric_three_by_three_disc_nonneg
    (-Q.exit0) (-Q.exit1) (-Q.exit2)
    (Real.sqrt (Q.u₀ * Q.w₀)) (Real.sqrt (Q.u₁ * Q.w₁)) (-Real.sqrt (Q.u₂ * Q.w₂))
  have hs0 : Real.sqrt (Q.u₀ * Q.w₀) ^ 2 = Q.u₀ * Q.w₀ := Real.sq_sqrt (mul_pos Q.hu₀ Q.hw₀).le
  have hs1 : Real.sqrt (Q.u₁ * Q.w₁) ^ 2 = Q.u₁ * Q.w₁ := Real.sq_sqrt (mul_pos Q.hu₁ Q.hw₁).le
  have hs2 : (-Real.sqrt (Q.u₂ * Q.w₂)) ^ 2 = Q.u₂ * Q.w₂ := by
    rw [neg_sq]; exact Real.sq_sqrt (mul_pos Q.hu₂ Q.hw₂).le
  have hc2 : -(-Q.exit0 + -Q.exit1 + -Q.exit2) = Q.coeffA := by
    rw [Q.coeffA_eq_exit_sum]; ring
  have hc1 : (-Q.exit0) * (-Q.exit1) + (-Q.exit1) * (-Q.exit2) + (-Q.exit2) * (-Q.exit0) -
      Real.sqrt (Q.u₀ * Q.w₀) ^ 2 - Real.sqrt (Q.u₁ * Q.w₁) ^ 2 - (-Real.sqrt (Q.u₂ * Q.w₂)) ^ 2 =
      Q.coeffB := by
    rw [hs0, hs1, hs2, Q.coeffB_eq_exit]; ring
  have hc0 : -((-Q.exit0) * (-Q.exit1) * (-Q.exit2) +
      2 * Real.sqrt (Q.u₀ * Q.w₀) * Real.sqrt (Q.u₁ * Q.w₁) * (-Real.sqrt (Q.u₂ * Q.w₂)) -
      (-Q.exit0) * Real.sqrt (Q.u₁ * Q.w₁) ^ 2 -
      (-Q.exit1) * (-Real.sqrt (Q.u₂ * Q.w₂)) ^ 2 -
      (-Q.exit2) * Real.sqrt (Q.u₀ * Q.w₀) ^ 2) = Q.D / Q.paramK := by
    rw [hs0, hs1, hs2,
      show 2 * Real.sqrt (Q.u₀ * Q.w₀) * Real.sqrt (Q.u₁ * Q.w₁) * (-Real.sqrt (Q.u₂ * Q.w₂)) =
        -(2 * (Real.sqrt (Q.u₀ * Q.w₀) * Real.sqrt (Q.u₁ * Q.w₁) * Real.sqrt (Q.u₂ * Q.w₂))) by
        ring,
      Q.sqrt_edge_triple_prod, Q.D_div_paramK]
    unfold C U V exit0 exit1 exit2; ring
  have hraw : 0 ≤ cubicDisc Q.coeffA Q.coeffB (Q.D / Q.paramK) := by
    dsimp only at hdisc
    rw [hc2, hc1, hc0] at hdisc
    exact hdisc
  rw [cubicDisc_scale Q.coeffA Q.coeffB (Q.D / Q.paramK) Q.coeffB_pos] at hraw
  have hdk : Q.D / Q.paramK / (Q.coeffB * Real.sqrt Q.coeffB) = Q.paramDelta / Q.paramK := by
    unfold paramDelta
    rw [div_div, div_div, mul_comm Q.paramK]
  rw [hdk] at hraw
  change 0 ≤ Q.coeffB ^ 3 * cubicDisc Q.paramAlpha 1 (Q.paramDelta / Q.paramK) at hraw
  exact nonneg_of_mul_nonneg_right hraw (pow_pos Q.coeffB_pos 3)

end RingRates

end FirstPassageSkewness

end
end

end Papers.first_passage_skewness_three_states
