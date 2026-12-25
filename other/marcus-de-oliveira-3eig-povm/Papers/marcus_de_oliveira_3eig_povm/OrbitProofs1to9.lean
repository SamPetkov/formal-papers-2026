module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "The Complete 3 x 3 Three-Outcome POVM Minor Polytope, All (r_1, r_2, r_3) x (N
- 3, 1, 1, 1)
Complex Normal Marcus-de Oliveira Conjecture, and Universal m-Way Projection-DPP Dominance",
Hexagon 2612.01995v1 (2026), https://hexagonmath.org/2612.01995v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/marcus-de-oliveira-3eig-povm-lean/tree/567b8a38ae443b364d07a65a067eb681b2d32572
Changes: ported to Lean 4 v4.37.0 and PaperLib module layout under
Papers.marcus_de_oliveira_3eig_povm,
removed set_option directives, and split large modules to satisfy the 1,500-line file limit.
-/

public import Papers.marcus_de_oliveira_3eig_povm.OrbitMatrixAlgebra

/-!
# Analytic proofs of facet orbits #1 through #9 on strict `3 × 3` POVMs

Proves nonnegativity of the first nine canonical `S₃ × S₃` facet orbit representatives on every
strictly positive-definite `3 × 3` three-outcome POVM.
-/

namespace Papers.marcus_de_oliveira_3eig_povm

@[expose] public section

open scoped Matrix BigOperators ComplexOrder

noncomputable section

namespace POVM3

/-! ### Section 3: Analytic Proofs of Orbits #1–#9 on Strict `3 × 3` POVMs -/

section Orbits1to9

lemma orbit1_strict {A B C : Matrix (Fin 3) (Fin 3) ℂ} (h : IsStrictPOVM3 A B C) :
    0 ≤ A.det.re := by
  have h00 : 0 < (A 0 0).re := posDef_diag_re_pos h.1 0
  have h00_ne : A 0 0 ≠ 0 := fun h0 => by rw [h0] at h00; simp at h00
  have hS : 0 < (det2 (schur0 A)).re := posDef2_det2_pos (schur0_posDef h.1)
  have heq : A.det.re = (A 0 0).re * (det2 (schur0 A)).re := by
    have hC : (A.det.re : ℂ) = ((A 0 0).re : ℂ) * ((det2 (schur0 A)).re : ℂ) := by
      rw [herm3_det_ofReal h.1.isHermitian, herm_diag_ofReal h.1.isHermitian 0,
          herm2_det2_ofReal (schur0_isHermitian h.1.isHermitian)]
      exact det3_eq_schur0 h.1.isHermitian h00_ne
    exact Complex.ofReal_injective (by push_cast; exact hC)
  rw [heq]; positivity

lemma orbit2_strict {A B C : Matrix (Fin 3) (Fin 3) ℂ} (h : IsStrictPOVM3 A B C) :
    0 ≤ (det2 (sub2 A 0 1) - A.det).re := by
  have hA01 : (sub2 A 0 1).PosDef := sub2_posDef h.1 (by decide)
  have hd : 0 < (det2 (sub2 A 0 1)).re := posDef2_det2_pos hA01
  let u : Fin 2 → ℂ := ![A 0 2, A 1 2]
  have hdet_id : (A.det).re =
      (det2 (sub2 A 0 1)).re * (A 2 2).re - (star u ⬝ᵥ (adj2 (sub2 A 0 1)).mulVec u).re := by
    have hC : (A.det.re : ℂ) =
        ((det2 (sub2 A 0 1)).re : ℂ) * ((A 2 2).re : ℂ) -
          ((star u ⬝ᵥ (adj2 (sub2 A 0 1)).mulVec u).re : ℂ) := by
      rw [herm3_det_ofReal h.1.isHermitian, herm2_det2_ofReal hA01.isHermitian,
          herm_diag_ofReal h.1.isHermitian 2,
          herm_quad_ofReal (adj2_isHermitian hA01.isHermitian) u]
      have h02 : star (A 0 2) = A 2 0 := herm_off_conj h.1.isHermitian 0 2
      have h12 : star (A 1 2) = A 2 1 := herm_off_conj h.1.isHermitian 1 2
      simp only [Matrix.det_fin_three, det2, sub2, adj2, dotProduct, Matrix.mulVec,
        Fin.sum_univ_two, u, Pi.star_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, h02, h12]
      ring
    exact Complex.ofReal_injective (by push_cast; exact hC)
  have hA22_le : (A 2 2).re ≤ 1 := by
    have hs := congrArg Complex.re (congrFun (congrFun h.2.2.2 2) 2)
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Complex.add_re, Complex.one_re] at hs
    linarith [posDef_diag_re_pos h.2.1 2, posDef_diag_re_pos h.2.2.1 2]
  have hq : 0 ≤ (star u ⬝ᵥ (adj2 (sub2 A 0 1)).mulVec u).re :=
    posSemidef_quad_re_nonneg (adj2_posDef hA01).posSemidef u
  rw [Complex.sub_re, hdet_id]
  nlinarith

lemma orbit3_strict {A B C : Matrix (Fin 3) (Fin 3) ℂ} (h : IsStrictPOVM3 A B C) :
    0 ≤ (m21 A B).re :=
  m21_posDef_nonneg h.1 h.2.1

lemma orbit4_strict {A B C : Matrix (Fin 3) (Fin 3) ℂ} (h : IsStrictPOVM3 A B C) :
    0 ≤ (Psi2 C).re := by
  have hc : 0 < (C 2 2).re := posDef_diag_re_pos h.2.2.1 2
  have hc_ne : C 2 2 ≠ 0 := fun h0 => by rw [h0] at hc; simp at hc
  have h1S : (1 - schur2 C).PosSemidef := by
    have heq : 1 - schur2 C =
        sub2 A 0 1 + sub2 B 0 1 + (((C 2 2).re⁻¹ : ℝ) : ℂ) • outer2 ![C 0 2, C 1 2] := by
      have hC22 : ((C 2 2).re : ℂ) = C 2 2 := herm_diag_ofReal h.2.2.1.isHermitian 2
      ext i j
      have hs := congrFun (congrFun h.2.2.2 (![0, 1] i)) (![0, 1] j)
      fin_cases i <;> fin_cases j <;>
        (simp [schur2, sub2, outer2, hC22, Matrix.one_apply] at hs ⊢; linear_combination -hs)
    rw [heq]
    exact psd_add
      (psd_add (sub2_posSemidef h.1.posSemidef 0 1) (sub2_posSemidef h.2.1.posSemidef 0 1))
      (psd_smul_real (outer2_posSemidef _) (inv_nonneg.mpr (le_of_lt hc)))
  have hpsi : (Psi2 C).re = (C 2 2).re * (det2 (1 - schur2 C)).re := by
    have hC : ((Psi2 C).re : ℂ) = ((C 2 2).re : ℂ) * ((det2 (1 - schur2 C)).re : ℂ) := by
      have hPsi_im : (Psi2 C).im = 0 := by
        simp only [Psi2, Complex.add_im, Complex.sub_im, herm_diag_im_zero h.2.2.1.isHermitian 2,
          herm2_det2_im_zero (sub2_posSemidef h.2.2.1.posSemidef 0 2).isHermitian,
          herm2_det2_im_zero (sub2_posSemidef h.2.2.1.posSemidef 1 2).isHermitian,
          herm3_det_im_zero h.2.2.1.isHermitian]
        ring
      have hPsi_r : ((Psi2 C).re : ℂ) = Psi2 C := Complex.ext (by simp) (by simp [hPsi_im])
      rw [hPsi_r, herm_diag_ofReal h.2.2.1.isHermitian 2, herm2_det2_ofReal h1S.isHermitian]
      exact Psi2_eq_schur2 h.2.2.1.isHermitian hc_ne
    exact Complex.ofReal_injective (by push_cast; exact hC)
  rw [hpsi]
  exact mul_nonneg (le_of_lt hc) (posSemidef2_det2_nonneg h1S)

/-- **Orbit #5 (using Critic Identity #1 — ZERO `sqrt`, ZERO `Matrix.inv`!).** -/
lemma orbit5_strict {A B C : Matrix (Fin 3) (Fin 3) ℂ} (h : IsStrictPOVM3 A B C) :
    0 ≤ (det2 (sub2 B 0 2) + m2 (sub2 A 0 2) (sub2 B 0 2) - B.det - m21 B A).re := by
  set B2 := sub2 B 0 2
  set A2 := sub2 A 0 2
  have hB2 : B2.PosDef := sub2_posDef h.2.1 (by decide)
  have hA2 : A2.PosDef := sub2_posDef h.1 (by decide)
  set d : ℝ := (det2 B2).re
  set t : ℝ := (m2 B2 A2).re
  have hd : 0 < d := posDef2_det2_pos hB2
  have ht : 0 < t := by
    have hB2_00 : 0 < (B2 0 0).re := posDef_diag_re_pos hB2 0
    have hA2_00 : 0 < (A2 0 0).re := posDef_diag_re_pos hA2 0
    let u0 : Fin 2 → ℂ := ![-B2 0 1, B2 0 0]
    have hid : (B2 0 0).re * t = d * (A2 0 0).re + (star u0 ⬝ᵥ A2.mulVec u0).re := by
      have hC : ((B2 0 0).re : ℂ) * (t : ℂ) =
          (d : ℂ) * ((A2 0 0).re : ℂ) + ((star u0 ⬝ᵥ A2.mulVec u0).re : ℂ) := by
        rw [herm_diag_ofReal hB2.isHermitian 0, herm2_m2_ofReal hB2.isHermitian hA2.isHermitian,
            herm2_det2_ofReal hB2.isHermitian, herm_diag_ofReal hA2.isHermitian 0,
            herm_quad_ofReal hA2.isHermitian u0]
        simp only [m2, det2, dotProduct, Matrix.mulVec, Fin.sum_univ_two, u0, Pi.star_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, star_neg,
          herm_off_conj hB2.isHermitian]
        ring
      exact Complex.ofReal_injective (by push_cast; exact hC)
    have hq : 0 ≤ (star u0 ⬝ᵥ A2.mulVec u0).re := posSemidef_quad_re_nonneg hA2.posSemidef u0
    nlinarith
  let u : Fin 2 → ℂ := ![B 0 1, B 2 1]
  let z : Fin 2 → ℂ := (adj2 B2).mulVec u
  let zt : Fin 3 → ℂ := ![-z 0, det2 B2, -z 1]
  let vaux : Fin 3 → ℂ := ![z 0, m2 B2 A2, z 1]
  have hJS : d * (det2 B2 + m2 A2 B2 - B.det - m21 B A).re =
      (d + t) * (d * (1 - (B 1 1).re) + (star u ⬝ᵥ (adj2 B2).mulVec u).re) -
        (star zt ⬝ᵥ A.mulVec zt).re := by
    have hC : (d : ℂ) * ((det2 B2 + m2 A2 B2 - B.det - m21 B A).re : ℂ) =
        ((d : ℂ) + (t : ℂ)) * ((d : ℂ) * (1 - ((B 1 1).re : ℂ)) +
          ((star u ⬝ᵥ (adj2 B2).mulVec u).re : ℂ)) -
        ((star zt ⬝ᵥ A.mulVec zt).re : ℂ) := by
      have hre_lhs : ((det2 B2 + m2 A2 B2 - B.det - m21 B A).re : ℂ) =
          det2 B2 + m2 A2 B2 - B.det - m21 B A := by
        apply Complex.ext
        · simp
        · simp [herm2_det2_im_zero hB2.isHermitian,
                herm2_m2_im_zero hA2.isHermitian hB2.isHermitian,
                herm3_det_im_zero h.2.1.isHermitian,
                herm3_m21_im_zero h.2.1.isHermitian h.1.isHermitian]
      rw [hre_lhs, herm2_det2_ofReal hB2.isHermitian,
          herm2_m2_ofReal hB2.isHermitian hA2.isHermitian,
          herm_diag_ofReal h.2.1.isHermitian 1,
          herm_quad_ofReal (adj2_isHermitian hB2.isHermitian) u,
          herm_quad_ofReal h.1.isHermitian zt]
      have hB01 : star (B 0 1) = B 1 0 := herm_off_conj h.2.1.isHermitian 0 1
      have hB21 : star (B 2 1) = B 1 2 := herm_off_conj h.2.1.isHermitian 2 1
      have hB02 : star (B 0 2) = B 2 0 := herm_off_conj h.2.1.isHermitian 0 2
      have hB20 : star (B 2 0) = B 0 2 := herm_off_conj h.2.1.isHermitian 2 0
      have hB00 : star (B 0 0) = B 0 0 := herm_off_conj h.2.1.isHermitian 0 0
      have hB22 : star (B 2 2) = B 2 2 := herm_off_conj h.2.1.isHermitian 2 2
      simp only [B2, A2, zt, z, u, sub2, det2, adj2, m2, m21, Matrix.det_fin_three,
        dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.sum_univ_three, Pi.star_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one,
        star_neg, star_add, star_sub, star_mul',
        hB01, hB21, hB02, hB20, hB00, hB22]
      ring
    exact Complex.ofReal_injective (by push_cast; exact hC)
  have hquad_id : t * (star zt ⬝ᵥ A.mulVec zt).re + d * (star vaux ⬝ᵥ A.mulVec vaux).re =
      (d + t) * (t * d * (A 1 1).re + (star z ⬝ᵥ A2.mulVec z).re) := by
    have hC : (t : ℂ) * ((star zt ⬝ᵥ A.mulVec zt).re : ℂ) +
        (d : ℂ) * ((star vaux ⬝ᵥ A.mulVec vaux).re : ℂ) =
        ((d : ℂ) + (t : ℂ)) * ((t : ℂ) * (d : ℂ) * ((A 1 1).re : ℂ) +
          ((star z ⬝ᵥ A2.mulVec z).re : ℂ)) := by
      rw [herm2_det2_ofReal hB2.isHermitian, herm2_m2_ofReal hB2.isHermitian hA2.isHermitian,
          herm_quad_ofReal h.1.isHermitian zt, herm_quad_ofReal h.1.isHermitian vaux,
          herm_diag_ofReal h.1.isHermitian 1, herm_quad_ofReal hA2.isHermitian z]
      have hd_s : star (det2 B2) = det2 B2 := by rw [← herm2_det2_ofReal hB2.isHermitian]; simp
      have ht_s : star (m2 B2 A2) = m2 B2 A2 := by
        rw [← herm2_m2_ofReal hB2.isHermitian hA2.isHermitian]; simp
      simp only [zt, vaux, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.sum_univ_three,
        Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, star_neg, hd_s, ht_s]
      simp only [A2, sub2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    exact Complex.ofReal_injective (by push_cast; exact hC)
  have hcrit_bound : (star z ⬝ᵥ A2.mulVec z).re ≤ t * (star u ⬝ᵥ (adj2 B2).mulVec u).re := by
    have hnn : 0 ≤ (star (B2.mulVec z) ⬝ᵥ (adj2 A2).mulVec (B2.mulVec z)).re :=
      posSemidef_quad_re_nonneg (adj2_posDef hA2).posSemidef (B2.mulVec z)
    have hgap : d * (t * (star u ⬝ᵥ (adj2 B2).mulVec u).re - (star z ⬝ᵥ A2.mulVec z).re) =
        (star (B2.mulVec z) ⬝ᵥ (adj2 A2).mulVec (B2.mulVec z)).re := by
      have hC : (d : ℂ) * ((t : ℂ) * ((star u ⬝ᵥ (adj2 B2).mulVec u).re : ℂ) -
            ((star z ⬝ᵥ A2.mulVec z).re : ℂ)) =
          ((star (B2.mulVec z) ⬝ᵥ (adj2 A2).mulVec (B2.mulVec z)).re : ℂ) := by
        rw [herm2_det2_ofReal hB2.isHermitian, herm2_m2_ofReal hB2.isHermitian hA2.isHermitian,
            herm_quad_ofReal (adj2_isHermitian hB2.isHermitian) u,
            herm_quad_ofReal hA2.isHermitian z,
            herm_quad_ofReal (adj2_isHermitian hA2.isHermitian) (B2.mulVec z)]
        have h1 := critic_id1 A2 B2
        have hBz : B2 * adj2 B2 = (det2 B2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [adj2, det2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
        have hq1 : star z ⬝ᵥ ((m2 B2 A2) • B2 - (det2 B2) • A2).mulVec z =
            star z ⬝ᵥ (B2 * adj2 A2 * B2).mulVec z := by rw [h1]
        have hqL : star z ⬝ᵥ ((m2 B2 A2) • B2 - (det2 B2) • A2).mulVec z =
            m2 B2 A2 * (det2 B2 * (star u ⬝ᵥ (adj2 B2).mulVec u)) -
            det2 B2 * (star z ⬝ᵥ A2.mulVec z) := by
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_sub,
              dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          congr 1; congr 1
          have hB2z : B2.mulVec z = (det2 B2) • u := by
            dsimp only [z]; rw [Matrix.mulVec_mulVec, hBz, Matrix.smul_mulVec, Matrix.one_mulVec]
          rw [hB2z, dotProduct_smul, smul_eq_mul]
          have hzu : star z ⬝ᵥ u = star u ⬝ᵥ (adj2 B2).mulVec u := by
            simp only [z, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_add,
              star_mul', herm_off_conj (adj2_isHermitian hB2.isHermitian)]
            ring
          rw [hzu]
        have hqR : star z ⬝ᵥ (B2 * adj2 A2 * B2).mulVec z =
            star (B2.mulVec z) ⬝ᵥ (adj2 A2).mulVec (B2.mulVec z) := by
          simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
          simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_add,
            star_mul', herm_off_conj hB2.isHermitian]
          ring
        rw [hqL, hqR] at hq1
        linear_combination hq1
      exact Complex.ofReal_injective (by push_cast; exact hC)
    nlinarith
  have hA11_le : (A 1 1).re ≤ 1 - (B 1 1).re := by
    have hs := congrArg Complex.re (congrFun (congrFun h.2.2.2 1) 1)
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Complex.add_re, Complex.one_re] at hs
    linarith [posDef_diag_re_pos h.2.2.1 1]
  have hvaux_nn : 0 ≤ (star vaux ⬝ᵥ A.mulVec vaux).re :=
    posSemidef_quad_re_nonneg h.1.posSemidef vaux
  have h1 : t * d * (A 1 1).re + (star z ⬝ᵥ A2.mulVec z).re ≤
      t * (d * (1 - (B 1 1).re) + (star u ⬝ᵥ (adj2 B2).mulVec u).re) := by
    nlinarith [mul_pos ht hd]
  have h2 : t * (star zt ⬝ᵥ A.mulVec zt).re ≤
      (d + t) * (t * (d * (1 - (B 1 1).re) + (star u ⬝ᵥ (adj2 B2).mulVec u).re)) := by nlinarith
  have h3 : (star zt ⬝ᵥ A.mulVec zt).re ≤
      (d + t) * (d * (1 - (B 1 1).re) + (star u ⬝ᵥ (adj2 B2).mulVec u).re) := by nlinarith
  nlinarith

/-- **Orbit #6 (Schur-complement superadditivity + `2 × 2` Loewner det monotonicity).** -/
lemma orbit6_strict {A B C : Matrix (Fin 3) (Fin 3) ℂ} (h : IsStrictPOVM3 A B C) :
    0 ≤ (m2 (sub2 B 0 2) (sub2 C 0 2) + m2 (sub2 B 1 2) (sub2 C 1 2) - m21 B C - m21 C B).re := by
  have hBC : (B + C).PosDef := pd_add_psd h.2.1 h.2.2.1.posSemidef
  have hb : 0 < (B 2 2).re := posDef_diag_re_pos h.2.1 2
  have hc : 0 < (C 2 2).re := posDef_diag_re_pos h.2.2.1 2
  have hbc : 0 < ((B + C) 2 2).re := by simpa using add_pos hb hc
  have hb_ne : B 2 2 ≠ 0 := fun h0 => by rw [h0] at hb; simp at hb
  have hc_ne : C 2 2 ≠ 0 := fun h0 => by rw [h0] at hc; simp at hc
  have hbc_ne : (B + C) 2 2 ≠ 0 := fun h0 => by rw [h0] at hbc; simp at hbc
  have hF6_id : m2 (sub2 B 0 2) (sub2 C 0 2) + m2 (sub2 B 1 2) (sub2 C 1 2) - m21 B C - m21 C B =
      Psi2 B + Psi2 C - Psi2 (B + C) := by
    simp only [Psi2, m2, sub2, det2, m21, Matrix.det_fin_three, Matrix.add_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [hF6_id]
  set SB := schur2 B
  set SC := schur2 C
  set SBC := schur2 (B + C)
  have hSB : SB.PosDef := schur2_posDef h.2.1
  have hSC : SC.PosDef := schur2_posDef h.2.2.1
  let u : Fin 2 → ℂ := ![B 0 2, B 1 2]
  let v : Fin 2 → ℂ := ![C 0 2, C 1 2]
  let w : Fin 2 → ℂ := (C 2 2) • u - (B 2 2) • v
  have hsuper : (SBC - (SB + SC)).PosSemidef := by
    have hB22 : ((B 2 2).re : ℂ) = B 2 2 := herm_diag_ofReal h.2.1.isHermitian 2
    have hC22 : ((C 2 2).re : ℂ) = C 2 2 := herm_diag_ofReal h.2.2.1.isHermitian 2
    have hcoeff_pos : 0 ≤ (((B 2 2).re * (C 2 2).re * ((B 2 2).re + (C 2 2).re))⁻¹ : ℝ) := by
      positivity
    have heq : SBC - (SB + SC) =
        ((((B 2 2).re * (C 2 2).re * ((B 2 2).re + (C 2 2).re))⁻¹ : ℝ) : ℂ) • outer2 w := by
      ext i j
      have hB22s : star (B 2 2) = B 2 2 := herm_off_conj h.2.1.isHermitian 2 2
      have hC22s : star (C 2 2) = C 2 2 := herm_off_conj h.2.2.1.isHermitian 2 2
      have hbc_ne' : B 2 2 + C 2 2 ≠ 0 := hbc_ne
      fin_cases i <;> fin_cases j <;>
        (simp [SBC, SB, SC, schur2, sub2, outer2, w, u, v, hB22, hC22, hB22s, hC22s];
         field_simp [hb_ne, hc_ne, hbc_ne']; ring)
    rw [heq]
    exact psd_smul_real (outer2_posSemidef w) hcoeff_pos
  have h1SBC : (1 - SBC).PosSemidef := by
    have hBC22 : (((B + C) 2 2).re : ℂ) = (B + C) 2 2 := herm_diag_ofReal hBC.isHermitian 2
    have heq : 1 - SBC =
        sub2 A 0 1 + (((((B + C) 2 2).re)⁻¹ : ℝ) : ℂ) • outer2 ![(B + C) 0 2, (B + C) 1 2] := by
      ext i j
      have hs := congrFun (congrFun h.2.2.2 (![0, 1] i)) (![0, 1] j)
      fin_cases i <;> fin_cases j <;>
        (simp only [SBC, schur2, sub2, outer2, Matrix.sub_apply, Matrix.add_apply,
           Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply, Fin.zero_eta,
           Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
           Fin.reduceEq, ↓reduceIte] at hs ⊢;
         have h22 : ((B 2 2 + C 2 2).re : ℂ) = B 2 2 + C 2 2 := hBC22;
         rw [Complex.ofReal_inv, h22];
         linear_combination -hs)
    rw [heq]
    exact psd_add (sub2_posSemidef h.1.posSemidef 0 1)
      (psd_smul_real (outer2_posSemidef _) (inv_nonneg.mpr (le_of_lt hbc)))
  set M := 1 - SB - SC
  have hM_sub : M - (1 - SBC) = SBC - (SB + SC) := by ext i j; simp [M]; ring
  have hM_psd : M.PosSemidef := by
    have heq : M = (1 - SBC) + (SBC - (SB + SC)) := by ext i j; simp [M]; ring
    rw [heq]; exact psd_add h1SBC hsuper
  have hd_M_ge : (det2 (1 - SBC)).re ≤ (det2 M).re :=
    det2_le_of_sub_posSemidef h1SBC (by rwa [hM_sub])
  have hd_B_ge : (det2 M).re ≤ (det2 (1 - SB)).re := by
    have heq : 1 - SB = M + SC := by ext i j; simp [M]
    rw [heq]; exact det2_add_ge hM_psd hSC.posSemidef
  have hd_C_ge : (det2 M).re ≤ (det2 (1 - SC)).re := by
    have heq : 1 - SC = M + SB := by ext i j; simp [M]; ring
    rw [heq]; exact det2_add_ge hM_psd hSB.posSemidef
  have hpsi_re : ∀ (X : Matrix (Fin 3) (Fin 3) ℂ), X.PosDef →
      (Psi2 X).re = (X 2 2).re * (det2 (1 - schur2 X)).re := by
    intro X hX
    have hx : 0 < (X 2 2).re := posDef_diag_re_pos hX 2
    have hx_ne : X 2 2 ≠ 0 := fun h0 => by rw [h0] at hx; simp at hx
    have h1SX_h : (1 - schur2 X).IsHermitian :=
      Matrix.isHermitian_one.sub (schur2_isHermitian hX.isHermitian)
    have hPsi_im : (Psi2 X).im = 0 := by
      simp only [Psi2, Complex.add_im, Complex.sub_im, herm_diag_im_zero hX.isHermitian 2,
        herm2_det2_im_zero (sub2_posSemidef hX.posSemidef 0 2).isHermitian,
        herm2_det2_im_zero (sub2_posSemidef hX.posSemidef 1 2).isHermitian,
        herm3_det_im_zero hX.isHermitian]
      ring
    have hC : ((Psi2 X).re : ℂ) = ((X 2 2).re : ℂ) * ((det2 (1 - schur2 X)).re : ℂ) := by
      have hpr : ((Psi2 X).re : ℂ) = Psi2 X := Complex.ext (by simp) (by simp [hPsi_im])
      rw [hpr, herm_diag_ofReal hX.isHermitian 2, herm2_det2_ofReal h1SX_h]
      exact Psi2_eq_schur2 hX.isHermitian hx_ne
    exact Complex.ofReal_injective (by push_cast; exact hC)
  rw [Complex.sub_re, Complex.add_re, hpsi_re B h.2.1, hpsi_re C h.2.2.1, hpsi_re (B + C) hBC]
  have hBC_diag : ((B + C) 2 2).re = (B 2 2).re + (C 2 2).re := rfl
  rw [hBC_diag]
  nlinarith

lemma orbit7_strict {A B C : Matrix (Fin 3) (Fin 3) ℂ} (h : IsStrictPOVM3 A B C) :
    0 ≤ (m2 (sub2 A 0 2) (sub2 B 0 2)).re :=
  m2_nonneg (sub2_posSemidef h.1.posSemidef 0 2) (sub2_posSemidef h.2.1.posSemidef 0 2)

lemma orbit8_strict {A B C : Matrix (Fin 3) (Fin 3) ℂ} (h : IsStrictPOVM3 A B C) :
    0 ≤ (m111 A B C).re :=
  m111_posDef_nonneg h.1 h.2.1 h.2.2.1

/-- Standalone Step-2 identity for Orbit #9 (opaque matrix variables for fast `ring`). -/
lemma orbit9_step2_complex {B C : Matrix (Fin 3) (Fin 3) ℂ}
    (hB : B.IsHermitian) (hC : C.IsHermitian) :
    let B2 := sub2 B 1 2
    let C2 := sub2 C 1 2
    let u : Fin 2 → ℂ := ![B 1 0, B 2 0]
    let v : Fin 2 → ℂ := ![C 1 0, C 2 0]
    det2 C2 * (m2 B2 C2 - m21 C B) =
      det2 C2 * m2 C2 B2 * (1 - C 0 0) - B 0 0 * (det2 C2) ^ 2 +
      det2 C2 * (star u ⬝ᵥ (adj2 C2).mulVec v + star v ⬝ᵥ (adj2 C2).mulVec u) +
      det2 C2 * (star v ⬝ᵥ (adj2 B2).mulVec v) := by
  intro B2 C2 u v
  have hB10 : star (B 1 0) = B 0 1 := herm_off_conj hB 1 0
  have hB20 : star (B 2 0) = B 0 2 := herm_off_conj hB 2 0
  have hC10 : star (C 1 0) = C 0 1 := herm_off_conj hC 1 0
  have hC20 : star (C 2 0) = C 0 2 := herm_off_conj hC 2 0
  simp only [B2, C2, u, v, sub2, det2, adj2, m2, m21, dotProduct, Matrix.mulVec,
    Fin.sum_univ_two, Pi.star_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, hB10, hB20, hC10, hC20]
  ring

/-- Step 1 helper for Orbit #9: lower bound on `(Psi0 B).re`. -/
private lemma orbit9_Psi0_lb {A B C : Matrix (Fin 3) (Fin 3) ℂ} (h : IsStrictPOVM3 A B C) :
    (B 0 0).re * (det2 (sub2 C 1 2)).re +
      (star ![B 1 0, B 2 0] ⬝ᵥ (adj2 (sub2 C 1 2)).mulVec ![B 1 0, B 2 0]).re +
      ((B 0 0).re / (A 0 0).re) *
        (star ![A 1 0, A 2 0] ⬝ᵥ (adj2 (sub2 C 1 2)).mulVec ![A 1 0, A 2 0]).re ≤
    (Psi0 B).re := by
  set a0 : ℝ := (A 0 0).re
  set b0 : ℝ := (B 0 0).re
  have ha0 : 0 < a0 := posDef_diag_re_pos h.1 0
  have hb0 : 0 < b0 := posDef_diag_re_pos h.2.1 0
  have hb0_ne : B 0 0 ≠ 0 := fun h0 => by have : b0 = 0 := (by simp [b0, h0]); linarith
  set C2 := sub2 C 1 2
  have hC2 : C2.PosDef := sub2_posDef h.2.2.1 (by decide)
  set dC : ℝ := (det2 C2).re
  let u : Fin 2 → ℂ := ![B 1 0, B 2 0]
  let w : Fin 2 → ℂ := ![A 1 0, A 2 0]
  have hSA : (schur0 A).PosDef := schur0_posDef h.1
  set Extra : Matrix (Fin 2) (Fin 2) ℂ :=
    ((b0⁻¹ : ℝ) : ℂ) • outer2 u + ((a0⁻¹ : ℝ) : ℂ) • outer2 w
  have hExtra_psd : Extra.PosSemidef :=
    psd_add (psd_smul_real (outer2_posSemidef u) (inv_nonneg.mpr (le_of_lt hb0)))
            (psd_smul_real (outer2_posSemidef w) (inv_nonneg.mpr (le_of_lt ha0)))
  have hdiff_eq : (1 - schur0 B) - (C2 + Extra) = schur0 A := by
    have hA00 : (a0 : ℂ) = A 0 0 := herm_diag_ofReal h.1.isHermitian 0
    have hB00 : (b0 : ℂ) = B 0 0 := herm_diag_ofReal h.2.1.isHermitian 0
    ext i j
    have hs := congrFun (congrFun h.2.2.2 (![1, 2] i)) (![1, 2] j)
    fin_cases i <;> fin_cases j <;>
      (simp [schur0, C2, Extra, sub2, outer2, u, w, hA00, hB00, Matrix.one_apply] at hs ⊢;
       linear_combination -hs)
  have hdet_lb : (det2 (C2 + Extra)).re ≤ (det2 (1 - schur0 B)).re :=
    det2_le_of_sub_posSemidef (psd_add hC2.posSemidef hExtra_psd)
      (by rw [hdiff_eq]; exact hSA.posSemidef)
  have hdet_exp : (det2 (C2 + Extra)).re ≥ dC + (b0⁻¹) * (star u ⬝ᵥ (adj2 C2).mulVec u).re +
      (a0⁻¹) * (star w ⬝ᵥ (adj2 C2).mulVec w).re := by
    rw [det2_add, Complex.add_re, Complex.add_re]
    have hm : (m2 C2 Extra).re =
        b0⁻¹ * (star u ⬝ᵥ (adj2 C2).mulVec u).re +
        a0⁻¹ * (star w ⬝ᵥ (adj2 C2).mulVec w).re := by
      have hC : ((m2 C2 Extra).re : ℂ) =
          ((b0⁻¹ : ℝ) : ℂ) * ((star u ⬝ᵥ (adj2 C2).mulVec u).re : ℂ) +
          ((a0⁻¹ : ℝ) : ℂ) * ((star w ⬝ᵥ (adj2 C2).mulVec w).re : ℂ) := by
        rw [herm2_m2_ofReal hC2.isHermitian hExtra_psd.isHermitian,
            herm_quad_ofReal (adj2_isHermitian hC2.isHermitian) u,
            herm_quad_ofReal (adj2_isHermitian hC2.isHermitian) w]
        simp only [Extra, m2, adj2, outer2, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
          Pi.star_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      exact Complex.ofReal_injective (by simpa [Complex.ofReal_add, Complex.ofReal_mul] using hC)
    linarith [posSemidef2_det2_nonneg hExtra_psd]
  have hPsi_eq : (Psi0 B).re = b0 * (det2 (1 - schur0 B)).re := by
    have h1SB_h : (1 - schur0 B).IsHermitian :=
      Matrix.isHermitian_one.sub (schur0_isHermitian h.2.1.isHermitian)
    have hPsi_im : (Psi0 B).im = 0 := by
      simp only [Psi0, Complex.add_im, Complex.sub_im, herm_diag_im_zero h.2.1.isHermitian 0,
        herm2_det2_im_zero (sub2_posSemidef h.2.1.posSemidef 0 1).isHermitian,
        herm2_det2_im_zero (sub2_posSemidef h.2.1.posSemidef 0 2).isHermitian,
        herm3_det_im_zero h.2.1.isHermitian]
      ring
    have hC : ((Psi0 B).re : ℂ) = (b0 : ℂ) * ((det2 (1 - schur0 B)).re : ℂ) := by
      have hpr : ((Psi0 B).re : ℂ) = Psi0 B := Complex.ext (by simp) (by simp [hPsi_im])
      rw [hpr, herm_diag_ofReal h.2.1.isHermitian 0, herm2_det2_ofReal h1SB_h]
      exact Psi0_eq_schur0 h.2.1.isHermitian hb0_ne
    exact Complex.ofReal_injective (by push_cast; exact hC)
  rw [hPsi_eq]
  have hmul := mul_le_mul_of_nonneg_left (le_trans hdet_exp hdet_lb) (le_of_lt hb0)
  have hsimp : b0 * (dC + b0⁻¹ * (star u ⬝ᵥ (adj2 C2).mulVec u).re +
      a0⁻¹ * (star w ⬝ᵥ (adj2 C2).mulVec w).re) =
      b0 * dC + (star u ⬝ᵥ (adj2 C2).mulVec u).re +
      (b0 / a0) * (star w ⬝ᵥ (adj2 C2).mulVec w).re := by
    field_simp [ne_of_gt hb0, ne_of_gt ha0]
  linarith

/-- Step 3 helper for Orbit #9: `Y ≤ b0 * t` via Critic Identity #1b. -/
private lemma orbit9_bt_ge_Y {A B C : Matrix (Fin 3) (Fin 3) ℂ} (h : IsStrictPOVM3 A B C) :
    (star ![B 1 0, B 2 0] ⬝ᵥ (adj2 (sub2 C 1 2)).mulVec ![B 1 0, B 2 0]).re ≤
    (B 0 0).re * (m2 (sub2 C 1 2) (sub2 B 1 2)).re := by
  set b0 : ℝ := (B 0 0).re
  have hb0 : 0 < b0 := posDef_diag_re_pos h.2.1 0
  have hb0_ne : B 0 0 ≠ 0 := fun h0 => by have : b0 = 0 := (by simp [b0, h0]); linarith
  set B2 := sub2 B 1 2
  set C2 := sub2 C 1 2
  have hB2 : B2.PosDef := sub2_posDef h.2.1 (by decide)
  have hC2 : C2.PosDef := sub2_posDef h.2.2.1 (by decide)
  set dB : ℝ := (det2 B2).re
  set t : ℝ := (m2 C2 B2).re
  have hdB : 0 < dB := posDef2_det2_pos hB2
  have ht_nn : 0 ≤ t := m2_nonneg hC2.posSemidef hB2.posSemidef
  let u : Fin 2 → ℂ := ![B 1 0, B 2 0]
  set Y : ℝ := (star u ⬝ᵥ (adj2 C2).mulVec u).re
  have hB_schur : (star u ⬝ᵥ (adj2 B2).mulVec u).re ≤ b0 * dB := by
    have hdetB_pos : 0 < B.det.re := by
      have heq : B.det.re = b0 * (det2 (schur0 B)).re := by
        have hC : (B.det.re : ℂ) = (b0 : ℂ) * ((det2 (schur0 B)).re : ℂ) := by
          rw [herm3_det_ofReal h.2.1.isHermitian, herm_diag_ofReal h.2.1.isHermitian 0,
              herm2_det2_ofReal (schur0_isHermitian h.2.1.isHermitian)]
          exact det3_eq_schur0 h.2.1.isHermitian hb0_ne
        exact Complex.ofReal_injective (by push_cast; exact hC)
      rw [heq]; exact mul_pos hb0 (posDef2_det2_pos (schur0_posDef h.2.1))
    have hdetB_exp : B.det.re = b0 * dB - (star u ⬝ᵥ (adj2 B2).mulVec u).re := by
      have hC : (B.det.re : ℂ) =
          (b0 : ℂ) * (dB : ℂ) - ((star u ⬝ᵥ (adj2 B2).mulVec u).re : ℂ) := by
        rw [herm3_det_ofReal h.2.1.isHermitian, herm_diag_ofReal h.2.1.isHermitian 0,
            herm2_det2_ofReal hB2.isHermitian,
            herm_quad_ofReal (adj2_isHermitian hB2.isHermitian) u]
        have h10 : star (B 1 0) = B 0 1 := herm_off_conj h.2.1.isHermitian 1 0
        have h20 : star (B 2 0) = B 0 2 := herm_off_conj h.2.1.isHermitian 2 0
        simp only [Matrix.det_fin_three, B2, sub2, det2, adj2, u, dotProduct, Matrix.mulVec,
          Fin.sum_univ_two, Pi.star_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, h10, h20]
        ring
      exact Complex.ofReal_injective (by push_cast; exact hC)
    linarith
  have hcrit_gap : t * (star u ⬝ᵥ (adj2 B2).mulVec u).re - dB * Y =
      (star ((adj2 B2).mulVec u) ⬝ᵥ C2.mulVec ((adj2 B2).mulVec u)).re := by
    have hC : (t : ℂ) * ((star u ⬝ᵥ (adj2 B2).mulVec u).re : ℂ) - (dB : ℂ) * (Y : ℂ) =
        ((star ((adj2 B2).mulVec u) ⬝ᵥ C2.mulVec ((adj2 B2).mulVec u)).re : ℂ) := by
      rw [herm2_m2_ofReal hC2.isHermitian hB2.isHermitian, herm2_det2_ofReal hB2.isHermitian,
          herm_quad_ofReal (adj2_isHermitian hB2.isHermitian) u,
          herm_quad_ofReal (adj2_isHermitian hC2.isHermitian) u,
          herm_quad_ofReal hC2.isHermitian ((adj2 B2).mulVec u)]
      have h1 := critic_id1_adj C2 B2
      have hm_sym : m2 C2 B2 = m2 B2 C2 := by simp [m2]; ring
      rw [hm_sym]
      have hq := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => star u ⬝ᵥ M.mulVec u) h1
      have hqR : star u ⬝ᵥ (adj2 B2 * C2 * adj2 B2).mulVec u =
          star ((adj2 B2).mulVec u) ⬝ᵥ C2.mulVec ((adj2 B2).mulVec u) := by
        simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_add,
          star_mul', herm_off_conj (adj2_isHermitian hB2.isHermitian)]
        ring
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_sub,
          dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hqR] at hq
      linear_combination hq
    exact Complex.ofReal_injective (by push_cast; exact hC)
  have hnn := posSemidef_quad_re_nonneg hC2.posSemidef ((adj2 B2).mulVec u)
  nlinarith

/-- **Orbit #9 (using Critic Identity #1b — ZERO `C₁₂^{-1/2}`, ZERO `K^{-1}`!).** -/
lemma orbit9_strict {A B C : Matrix (Fin 3) (Fin 3) ℂ} (h : IsStrictPOVM3 A B C) :
    0 ≤ (Psi0 B + m2 (sub2 B 1 2) (sub2 C 1 2) - m21 C B).re := by
  set a0 : ℝ := (A 0 0).re
  set b0 : ℝ := (B 0 0).re
  have ha0 : 0 < a0 := posDef_diag_re_pos h.1 0
  have hb0 : 0 < b0 := posDef_diag_re_pos h.2.1 0
  set B2 := sub2 B 1 2
  set C2 := sub2 C 1 2
  have hB2 : B2.PosDef := sub2_posDef h.2.1 (by decide)
  have hC2 : C2.PosDef := sub2_posDef h.2.2.1 (by decide)
  set dC : ℝ := (det2 C2).re
  set t : ℝ := (m2 C2 B2).re
  have hdC : 0 < dC := posDef2_det2_pos hC2
  have ht_nn : 0 ≤ t := m2_nonneg hC2.posSemidef hB2.posSemidef
  let u : Fin 2 → ℂ := ![B 1 0, B 2 0]
  let v : Fin 2 → ℂ := ![C 1 0, C 2 0]
  let w : Fin 2 → ℂ := ![A 1 0, A 2 0]
  have hw_eq : w = -(u + v) := by
    funext i
    have h1 := congrFun (congrFun h.2.2.2 1) 0
    have h2 := congrFun (congrFun h.2.2.2 2) 0
    fin_cases i
    · simp [w, u, v]
      simp only [Matrix.add_apply, Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 0)] at h1
      linear_combination h1
    · simp [w, u, v]
      simp only [Matrix.add_apply, Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 0)] at h2
      linear_combination h2
  -- Step 1: Lower bound on Psi0 B
  have hPsi0_lb : b0 * dC + (star u ⬝ᵥ (adj2 C2).mulVec u).re +
      (b0 / a0) * (star w ⬝ᵥ (adj2 C2).mulVec w).re ≤ (Psi0 B).re :=
    orbit9_Psi0_lb h
  -- Step 2: Apply standalone orbit9_step2_complex
  have hre_cross_uv : (2 : ℂ) * ((star u ⬝ᵥ (adj2 C2).mulVec v).re : ℂ) =
      star u ⬝ᵥ (adj2 C2).mulVec v + star v ⬝ᵥ (adj2 C2).mulVec u := by
    have hsym : star v ⬝ᵥ (adj2 C2).mulVec u = star (star u ⬝ᵥ (adj2 C2).mulVec v) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_add, star_mul',
        star_star, herm_off_conj (adj2_isHermitian hC2.isHermitian)]
      ring
    rw [hsym, Complex.star_def, Complex.add_conj]; push_cast; ring
  have hStep2 : dC * (m2 B2 C2 - m21 C B).re =
      dC * t * (a0 + b0) - b0 * dC ^ 2 +
      dC * (2 * (star u ⬝ᵥ (adj2 C2).mulVec v).re) +
      dC * (star v ⬝ᵥ (adj2 B2).mulVec v).re := by
    have hsumC : A 0 0 + B 0 0 = 1 - C 0 0 := by
      have hs := congrFun (congrFun h.2.2.2 0) 0
      simp only [Matrix.add_apply, Matrix.one_apply_eq] at hs
      linear_combination hs
    have hC : ((dC * (m2 B2 C2 - m21 C B).re : ℝ) : ℂ) =
        ((dC * t * (a0 + b0) - b0 * dC ^ 2 + dC * (2 * (star u ⬝ᵥ (adj2 C2).mulVec v).re) +
          dC * (star v ⬝ᵥ (adj2 B2).mulVec v).re : ℝ) : ℂ) := by
      push_cast
      have hre_l : ((m2 B2 C2 - m21 C B).re : ℂ) = m2 B2 C2 - m21 C B := by
        apply Complex.ext <;> simp [herm2_m2_im_zero hB2.isHermitian hC2.isHermitian,
          herm3_m21_im_zero h.2.2.1.isHermitian h.2.1.isHermitian]
      rw [hre_l, herm2_det2_ofReal hC2.isHermitian, herm2_m2_ofReal hC2.isHermitian hB2.isHermitian,
          herm_diag_ofReal h.1.isHermitian 0, herm_diag_ofReal h.2.1.isHermitian 0,
          herm_quad_ofReal (adj2_isHermitian hB2.isHermitian) v, hsumC, hre_cross_uv]
      exact orbit9_step2_complex h.2.1.isHermitian h.2.2.1.isHermitian
    exact Complex.ofReal_injective hC
  -- Step 3: Bound b0 * t ≥ Y via Critic Identity #1b
  set X : ℝ := (star w ⬝ᵥ (adj2 C2).mulVec w).re
  set Y : ℝ := (star u ⬝ᵥ (adj2 C2).mulVec u).re
  set Z : ℝ := (star v ⬝ᵥ (adj2 C2).mulVec v).re
  have hX_nn : 0 ≤ X := posSemidef_quad_re_nonneg (adj2_posDef hC2).posSemidef w
  have hY_nn : 0 ≤ Y := posSemidef_quad_re_nonneg (adj2_posDef hC2).posSemidef u
  have hbt_ge_Y : Y ≤ b0 * t := orbit9_bt_ge_Y h
  -- Step 4: Combine via triangle inequality and AM-GM
  have hXYZ : Y + 2 * (star u ⬝ᵥ (adj2 C2).mulVec v).re = X - Z := by
    have hC : ((Y + 2 * (star u ⬝ᵥ (adj2 C2).mulVec v).re : ℝ) : ℂ) = ((X - Z : ℝ) : ℂ) := by
      push_cast
      rw [hre_cross_uv, herm_quad_ofReal (adj2_isHermitian hC2.isHermitian) u,
          herm_quad_ofReal (adj2_isHermitian hC2.isHermitian) w,
          herm_quad_ofReal (adj2_isHermitian hC2.isHermitian) v, hw_eq]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.neg_apply, Pi.add_apply,
        Pi.star_apply, star_neg, star_add]
      ring
    exact Complex.ofReal_injective hC
  have htri : Z ≤ (Real.sqrt X + Real.sqrt Y) ^ 2 := by
    have hcs := cauchy_schwarz_herm2 (adj2_posDef hC2).posSemidef w u
    have hre_le : (star w ⬝ᵥ (adj2 C2).mulVec u).re ≤ Real.sqrt (X * Y) := by
      have hsq : Real.sqrt (((star w ⬝ᵥ (adj2 C2).mulVec u).re) ^ 2) ≤ Real.sqrt (X * Y) :=
        Real.sqrt_le_sqrt hcs
      rw [Real.sqrt_sq_eq_abs] at hsq
      exact le_trans (le_abs_self _) hsq
    have hZ_exp : Z = X + Y + 2 * (star w ⬝ᵥ (adj2 C2).mulVec u).re := by
      have hv_eq : v = -(w + u) := by
        rw [hw_eq]; funext i; simp only [Pi.neg_apply, Pi.add_apply]; ring
      have hsym : star u ⬝ᵥ (adj2 C2).mulVec w = star (star w ⬝ᵥ (adj2 C2).mulVec u) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_add, star_mul',
          star_star, herm_off_conj (adj2_isHermitian hC2.isHermitian)]
        ring
      have hC : (Z : ℂ) = ((X + Y + 2 * (star w ⬝ᵥ (adj2 C2).mulVec u).re : ℝ) : ℂ) := by
        push_cast
        have hcross : (2 : ℂ) * ((star w ⬝ᵥ (adj2 C2).mulVec u).re : ℂ) =
            star w ⬝ᵥ (adj2 C2).mulVec u + star u ⬝ᵥ (adj2 C2).mulVec w := by
          rw [hsym, Complex.star_def, Complex.add_conj]; push_cast; ring
        rw [hcross, herm_quad_ofReal (adj2_isHermitian hC2.isHermitian) v,
            herm_quad_ofReal (adj2_isHermitian hC2.isHermitian) w,
            herm_quad_ofReal (adj2_isHermitian hC2.isHermitian) u, hv_eq]
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.neg_apply, Pi.add_apply,
          Pi.star_apply, star_neg, star_add]
        ring
      exact Complex.ofReal_injective hC
    have hsq_exp : (Real.sqrt X + Real.sqrt Y) ^ 2 = X + Y + 2 * Real.sqrt (X * Y) := by
      rw [Real.sqrt_mul hX_nn]
      nlinarith [Real.sq_sqrt hX_nn, Real.sq_sqrt hY_nn]
    linarith
  have hamgm : 2 * Real.sqrt (X * Y) ≤ (b0 / a0) * X + a0 * t := by
    have h1 : 0 ≤ (Real.sqrt ((b0 / a0) * X) - Real.sqrt (a0 * t)) ^ 2 := sq_nonneg _
    have hs1 : Real.sqrt ((b0 / a0) * X) ^ 2 = (b0 / a0) * X :=
      Real.sq_sqrt (mul_nonneg (div_nonneg (le_of_lt hb0) (le_of_lt ha0)) hX_nn)
    have hs2 : Real.sqrt (a0 * t) ^ 2 = a0 * t :=
      Real.sq_sqrt (mul_nonneg (le_of_lt ha0) ht_nn)
    have hprod : Real.sqrt ((b0 / a0) * X) * Real.sqrt (a0 * t) = Real.sqrt (b0 * t * X) := by
      rw [← Real.sqrt_mul (mul_nonneg (div_nonneg (le_of_lt hb0) (le_of_lt ha0)) hX_nn)]
      congr 1; field_simp [ne_of_gt ha0]
    have hle : Real.sqrt (X * Y) ≤ Real.sqrt (b0 * t * X) :=
      Real.sqrt_le_sqrt (by nlinarith)
    nlinarith
  have hvb_nn : 0 ≤ (star v ⬝ᵥ (adj2 B2).mulVec v).re :=
    posSemidef_quad_re_nonneg (adj2_posDef hB2).posSemidef v
  have hsq_xy : (Real.sqrt X + Real.sqrt Y) ^ 2 = X + Y + 2 * Real.sqrt (X * Y) := by
    rw [Real.sqrt_mul hX_nn]
    nlinarith [Real.sq_sqrt hX_nn, Real.sq_sqrt hY_nn]
  have hF9_re : dC * (Psi0 B + m2 B2 C2 - m21 C B).re =
      dC * (Psi0 B).re + dC * (m2 B2 C2 - m21 C B).re := by
    rw [show Psi0 B + m2 B2 C2 - m21 C B = Psi0 B + (m2 B2 C2 - m21 C B) by ring, Complex.add_re]
    ring
  rw [show (Psi0 B + m2 B2 C2 - m21 C B).re =
      (dC * (Psi0 B + m2 B2 C2 - m21 C B).re) / dC by field_simp [ne_of_gt hdC]]
  apply div_nonneg _ (le_of_lt hdC)
  rw [hF9_re, hStep2]
  have h1 := mul_le_mul_of_nonneg_left hPsi0_lb (le_of_lt hdC)
  nlinarith

end Orbits1to9


end POVM3

end
end

end Papers.marcus_de_oliveira_3eig_povm
