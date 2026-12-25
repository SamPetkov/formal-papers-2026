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

public import Papers.marcus_de_oliveira_3eig_povm.OrbitProofs1to9

/-!
# Analytic proof of facet orbit #10 on strict `3 × 3` POVMs

Proves nonnegativity of the tenth canonical `S₃ × S₃` facet orbit representative on every
strictly positive-definite `3 × 3` three-outcome POVM.
-/

namespace Papers.marcus_de_oliveira_3eig_povm

@[expose] public section

open scoped Matrix BigOperators ComplexOrder

noncomputable section

namespace POVM3

/-! ### Section 4: Analytic Proof of Orbit #10 (Zero `sqrt`, Zero `inv_le_inv`) -/

section Orbit10

/-- Block-Schur expansion of `det(B + t C)` at index `0`. -/
lemma det3_add_smul_block0 {B C : Matrix (Fin 3) (Fin 3) ℂ}
    (hB : B.IsHermitian) (hC : C.IsHermitian) (hb : B 0 0 ≠ 0) (hc : C 0 0 ≠ 0) (t : ℂ) :
    let u : Fin 2 → ℂ := ![B 1 0, B 2 0]
    let v : Fin 2 → ℂ := ![C 1 0, C 2 0]
    let d : Fin 2 → ℂ := (C 0 0) • u - (B 0 0) • v
    (B + t • C).det = (B 0 0 + t * C 0 0) * det2 (schur0 B + t • schur0 C) +
      t * (B 0 0 * C 0 0)⁻¹ * (star d ⬝ᵥ (adj2 (schur0 B + t • schur0 C)).mulVec d) := by
  intro u v d
  have hB00s : star (B 0 0) = B 0 0 := herm_off_conj hB 0 0
  have hC00s : star (C 0 0) = C 0 0 := herm_off_conj hC 0 0
  have hB10s : star (B 1 0) = B 0 1 := herm_off_conj hB 1 0
  have hB20s : star (B 2 0) = B 0 2 := herm_off_conj hB 2 0
  have hC10s : star (C 1 0) = C 0 1 := herm_off_conj hC 1 0
  have hC20s : star (C 2 0) = C 0 2 := herm_off_conj hC 2 0
  simp only [Matrix.det_fin_three, det2, adj2, schur0, sub2, outer2, d, u, v,
    dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, Pi.sub_apply, Pi.smul_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    star_sub, star_mul', hB00s, hC00s, hB10s, hB20s, hC10s, hC20s]
  field_simp [hb, hc]
  ring

lemma m21_block0_schur {B C : Matrix (Fin 3) (Fin 3) ℂ}
    (hB : B.IsHermitian) (hC : C.IsHermitian) (hb : B 0 0 ≠ 0) (hc : C 0 0 ≠ 0) :
    let u : Fin 2 → ℂ := ![B 1 0, B 2 0]
    let v : Fin 2 → ℂ := ![C 1 0, C 2 0]
    let d : Fin 2 → ℂ := (C 0 0) • u - (B 0 0) • v
    m21 B C = C 0 0 * det2 (schur0 B) + B 0 0 * m2 (schur0 B) (schur0 C) +
      (B 0 0 * C 0 0)⁻¹ * (star d ⬝ᵥ (adj2 (schur0 B)).mulVec d) := by
  intro u v d
  have h1 := det3_add_smul_block0 hB hC hb hc 1
  have hm1 := det3_add_smul_block0 hB hC hb hc (-1)
  have hdetC := det3_eq_schur0 hC hc
  have hpoly : (B + (1 : ℂ) • C).det - (B + (-1 : ℂ) • C).det - 2 * C.det = 2 * m21 B C := by
    simp only [m21, Matrix.det_fin_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have h2rhs :
      ((B 0 0 + 1 * C 0 0) * det2 (schur0 B + (1 : ℂ) • schur0 C) +
        1 * (B 0 0 * C 0 0)⁻¹ * (star d ⬝ᵥ (adj2 (schur0 B + (1 : ℂ) • schur0 C)).mulVec d)) -
      ((B 0 0 + -1 * C 0 0) * det2 (schur0 B + (-1 : ℂ) • schur0 C) +
        -1 * (B 0 0 * C 0 0)⁻¹ * (star d ⬝ᵥ (adj2 (schur0 B + (-1 : ℂ) • schur0 C)).mulVec d)) -
      2 * (C 0 0 * det2 (schur0 C)) =
      2 * (C 0 0 * det2 (schur0 B) + B 0 0 * m2 (schur0 B) (schur0 C) +
        (B 0 0 * C 0 0)⁻¹ * (star d ⬝ᵥ (adj2 (schur0 B)).mulVec d)) := by
    simp only [det2, m2, adj2, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have h2eq : 2 * m21 B C = 2 * (C 0 0 * det2 (schur0 B) + B 0 0 * m2 (schur0 B) (schur0 C) +
      (B 0 0 * C 0 0)⁻¹ * (star d ⬝ᵥ (adj2 (schur0 B)).mulVec d)) := by
    rw [← hpoly, h1, hm1, hdetC, h2rhs]
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2eq

lemma m21_block0_schur_swap {B C : Matrix (Fin 3) (Fin 3) ℂ}
    (hB : B.IsHermitian) (hC : C.IsHermitian) (hb : B 0 0 ≠ 0) (hc : C 0 0 ≠ 0) :
    let u : Fin 2 → ℂ := ![B 1 0, B 2 0]
    let v : Fin 2 → ℂ := ![C 1 0, C 2 0]
    let d : Fin 2 → ℂ := (C 0 0) • u - (B 0 0) • v
    m21 C B = B 0 0 * det2 (schur0 C) + C 0 0 * m2 (schur0 B) (schur0 C) +
      (B 0 0 * C 0 0)⁻¹ * (star d ⬝ᵥ (adj2 (schur0 C)).mulVec d) := by
  intro u v d
  have h := m21_block0_schur hC hB hc hb
  have hd_neg : (B 0 0) • v - (C 0 0) • u = -d := by
    funext i; simp only [d, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hm_sym : m2 (schur0 C) (schur0 B) = m2 (schur0 B) (schur0 C) := by simp [m2]; ring
  have hquad_neg : star (-d) ⬝ᵥ (adj2 (schur0 C)).mulVec (-d) =
      star d ⬝ᵥ (adj2 (schur0 C)).mulVec d := by
    simp [Matrix.mulVec_neg, dotProduct_neg]
  dsimp only at h
  rw [hd_neg, hm_sym, hquad_neg, mul_comm (C 0 0) (B 0 0)] at h
  exact h

/-- Standalone exact `2 × 2` matrix identity for Orbit #10 Step 5 (`K_num = Klb_num + gap_num`). -/
lemma orbit10_K_identity {M NB : Matrix (Fin 2) (Fin 2) ℂ}
    (hNB : NB.IsHermitian) (p : Fin 2 → ℂ) :
    let SA := NB - M
    let NA := (1 : Matrix (Fin 2) (Fin 2) ℂ) - SA
    let E00 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    let v₁ : Fin 2 → ℂ := (adj2 NB).mulVec ![1, 0]
    let denom := star v₁ ⬝ᵥ M.mulVec v₁
    let dM := det2 M
    let pM := star p ⬝ᵥ (adj2 M).mulVec p
    let αp_sq := (star p ⬝ᵥ v₁) * (star v₁ ⬝ᵥ p)
    let βp_sq := denom * pM - dM * αp_sq
    NB 1 1 * denom *
      ((NA 0 0 - det2 NA) * pM + dM * (star p ⬝ᵥ (adj2 NA - E00 - adj2 M).mulVec p)) +
      NB 1 1 * dM ^ 2 * αp_sq =
    denom * (NB 1 1 - det2 NB) * (SA 1 1 * pM + dM * (p 1 * star (p 1))) +
      (denom - NB 1 1 * dM) * βp_sq := by
  intro SA NA E00 v₁ denom dM pM αp_sq βp_sq
  have hNB11s : star (NB 1 1) = NB 1 1 := herm_off_conj hNB 1 1
  have hNB10s : star (NB 1 0) = NB 0 1 := herm_off_conj hNB 1 0
  simp only [SA, NA, E00, v₁, denom, dM, pM, αp_sq, βp_sq, adj2, det2, dotProduct, Matrix.mulVec,
    Fin.sum_univ_two, Pi.star_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_one, mul_zero, add_zero, star_neg, hNB11s, hNB10s]
  norm_num
  ring

/-- Standalone exact `2 × 2` identity for Orbit #10 Step 4 (`NB₁₁ (X₀₀ - det X)`). -/
lemma orbit10_X_identity {NB : Matrix (Fin 2) (Fin 2) ℂ} (hNB : NB.IsHermitian) (q : Fin 2 → ℂ) :
    let X := (1 : Matrix (Fin 2) (Fin 2) ℂ) - NB + outer2 q
    let v₁ : Fin 2 → ℂ := (adj2 NB).mulVec ![1, 0]
    NB 1 1 * (X 0 0 - det2 X) =
      (NB 1 1 - det2 NB) * (NB 1 1 - q 1 * star (q 1)) + (star q ⬝ᵥ v₁) * (star v₁ ⬝ᵥ q) := by
  intro X v₁
  have hNB11s : star (NB 1 1) = NB 1 1 := herm_off_conj hNB 1 1
  have hNB10s : star (NB 1 0) = NB 0 1 := herm_off_conj hNB 1 0
  simp only [X, v₁, outer2, adj2, det2, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero,
    star_neg, hNB11s, hNB10s]
  norm_num
  ring

/-- Inequality (II) helper for Orbit #10: `dM * |αq|² ≤ denom * (X 0 0 - det2 X).re`. -/
private lemma orbit10_ineqII
    {SA SB SC : Matrix (Fin 2) (Fin 2) ℂ} (hSA : SA.PosDef) (hSB : SB.PosDef) (hSC : SC.PosDef)
    (p q : Fin 2 → ℂ) (h5part : SA + SB + SC + outer2 p + outer2 q = 1) :
    let X := SB + outer2 q
    let M := SC + outer2 p + outer2 q
    let NB := (1 : Matrix (Fin 2) (Fin 2) ℂ) - SB
    let v₁ : Fin 2 → ℂ := (adj2 NB).mulVec ![1, 0]
    (det2 M).re * Complex.normSq (star v₁ ⬝ᵥ q) ≤
      (star v₁ ⬝ᵥ M.mulVec v₁).re * (X 0 0 - det2 X).re := by
  intro X M NB v₁
  have hW_psd : (outer2 p).PosSemidef := outer2_posSemidef p
  have hD_psd : (outer2 q).PosSemidef := outer2_posSemidef q
  have hM_eq : M = 1 - SA - SB := by
    calc M = SC + outer2 p + outer2 q := rfl
      _ = (SA + SB + SC + outer2 p + outer2 q) - SA - SB := by abel
      _ = 1 - SA - SB := by rw [h5part]
  have hM : M.PosDef := pd_add_psd (pd_add_psd hSC hW_psd) hD_psd
  have hNB_eq : NB = M + SA := by simp only [NB, hM_eq]; abel
  have hNB : NB.PosDef := by rw [hNB_eq]; exact pd_add_psd hM hSA.posSemidef
  set dM : ℝ := (det2 M).re
  have hdM : 0 < dM := posDef2_det2_pos hM
  set denom : ℝ := (star v₁ ⬝ᵥ M.mulVec v₁).re
  set NB11 : ℝ := (NB 1 1).re
  have hNB11 : 0 < NB11 := posDef_diag_re_pos hNB 1
  have hdenom_ge : dM * NB11 ≤ denom := by
    let vS : Fin 2 → ℂ := (adj2 SA).mulVec ![1, 0]
    have hC3 : denom - dM * NB11 = dM * (SA 1 1).re + (star vS ⬝ᵥ M.mulVec vS).re := by
      have hEq : (denom : ℂ) - (dM : ℂ) * (NB11 : ℂ) =
          (dM : ℂ) * ((SA 1 1).re : ℂ) + ((star vS ⬝ᵥ M.mulVec vS).re : ℂ) := by
        rw [herm_quad_ofReal hM.isHermitian v₁, herm2_det2_ofReal hM.isHermitian,
            herm_diag_ofReal hNB.isHermitian 1, herm_diag_ofReal hSA.isHermitian 1,
            herm_quad_ofReal hM.isHermitian vS]
        simpa only [← hNB_eq] using critic_id3 hM.isHermitian hSA.isHermitian
      exact Complex.ofReal_injective (by push_cast; exact hEq)
    have hSA11 : 0 < (SA 1 1).re := posDef_diag_re_pos hSA 1
    have hvS_nn : 0 ≤ (star vS ⬝ᵥ M.mulVec vS).re := posSemidef_quad_re_nonneg hM.posSemidef vS
    nlinarith
  have hNB_sub : 0 ≤ NB11 - (det2 NB).re := by
    have hdet_le : (det2 NB).re ≤ (NB 1 1).re * (NB 0 0).re := by
      have hC : ((det2 NB).re : ℂ) = ((NB 0 0).re : ℂ) * ((NB 1 1).re : ℂ) -
          (Complex.normSq (NB 0 1) : ℂ) := by
        rw [herm2_det2_ofReal hNB.isHermitian, herm_diag_ofReal hNB.isHermitian 0,
            herm_diag_ofReal hNB.isHermitian 1, ← Complex.mul_conj]
        simp only [det2, ← herm_off_conj hNB.isHermitian 0 1, Complex.star_def]
      have hr : (det2 NB).re = (NB 0 0).re * (NB 1 1).re - Complex.normSq (NB 0 1) :=
        Complex.ofReal_injective (by push_cast; exact hC)
      linarith [Complex.normSq_nonneg (NB 0 1)]
    have hNB00_le : (NB 0 0).re ≤ 1 := by
      have hSB00 : 0 < (SB 0 0).re := posDef_diag_re_pos hSB 0
      simp only [NB, Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re]
      linarith
    nlinarith
  set αq : ℂ := star v₁ ⬝ᵥ q
  have hX_id : NB11 * (X 0 0 - det2 X).re =
      (NB11 - (det2 NB).re) * (NB11 - Complex.normSq (q 1)) + Complex.normSq αq := by
    have hX_nb : X = 1 - NB + outer2 q := by simp only [X, NB]; abel
    have hX_im : (X 0 0 - det2 X).im = 0 := by
      have hXh : X.IsHermitian := hSB.isHermitian.add hD_psd.isHermitian
      simp [herm_diag_im_zero hXh 0, herm2_det2_im_zero hXh]
    have hXr : ((X 0 0 - det2 X).re : ℂ) = X 0 0 - det2 X :=
      Complex.ext (by simp) (by simp [hX_im])
    have hαq_ns : (Complex.normSq αq : ℂ) = (star q ⬝ᵥ v₁) * (star v₁ ⬝ᵥ q) := by
      rw [← Complex.mul_conj, ← Complex.star_def]
      have hαs : star αq = star q ⬝ᵥ v₁ := by
        simp only [αq, dotProduct, Fin.sum_univ_two, Pi.star_apply,
          star_add, star_mul', star_star]
        ring
      rw [hαs, mul_comm]
    have hq1_ns : (Complex.normSq (q 1) : ℂ) = q 1 * star (q 1) := by
      rw [Complex.star_def, Complex.mul_conj]
    have hC : ((NB11 * (X 0 0 - det2 X).re : ℝ) : ℂ) =
        (((NB11 - (det2 NB).re) * (NB11 - Complex.normSq (q 1)) +
          Complex.normSq αq : ℝ) : ℂ) := by
      push_cast
      rw [hXr, hX_nb, herm_diag_ofReal hNB.isHermitian 1, herm2_det2_ofReal hNB.isHermitian,
          hq1_ns, hαq_ns]
      exact orbit10_X_identity hNB.isHermitian q
    exact Complex.ofReal_injective hC
  have hq1_le : Complex.normSq (q 1) ≤ NB11 := by
    have hdiff : (NB - outer2 q).PosSemidef := by
      have heq : NB - outer2 q = SA + SC + outer2 p := by rw [hNB_eq]; simp only [M]; abel
      rw [heq]; exact psd_add (psd_add hSA.posSemidef hSC.posSemidef) hW_psd
    have h11 := posSemidef_diag_re_nonneg hdiff 1
    have hD11 : (outer2 q 1 1).re = Complex.normSq (q 1) := by
      simp [outer2, Complex.mul_conj]
    rw [Matrix.sub_apply, Complex.sub_re, hD11] at h11
    linarith
  have hX_lb : Complex.normSq αq ≤ NB11 * (X 0 0 - det2 X).re := by nlinarith
  have hX_nn : 0 ≤ (X 0 0 - det2 X).re := by nlinarith [Complex.normSq_nonneg αq]
  nlinarith

/-- Inequality (I) helper for Orbit #10: `|βp|² ≤ denom * (P 1 1 - det2 P).re`. -/
private lemma orbit10_ineqI
    {SA SB SC : Matrix (Fin 2) (Fin 2) ℂ} (hSA : SA.PosDef) (hSB : SB.PosDef) (hSC : SC.PosDef)
    (p q : Fin 2 → ℂ) (h5part : SA + SB + SC + outer2 p + outer2 q = 1) :
    let P := SA + outer2 p
    let M := SC + outer2 p + outer2 q
    let NB := (1 : Matrix (Fin 2) (Fin 2) ℂ) - SB
    let v₁ : Fin 2 → ℂ := (adj2 NB).mulVec ![1, 0]
    Complex.normSq (det2vec (M.mulVec v₁) p) ≤
      (star v₁ ⬝ᵥ M.mulVec v₁).re * (P 1 1 - det2 P).re := by
  intro P M NB v₁
  have hW_psd : (outer2 p).PosSemidef := outer2_posSemidef p
  have hD_psd : (outer2 q).PosSemidef := outer2_posSemidef q
  have hM_eq : M = 1 - SA - SB := by
    calc M = SC + outer2 p + outer2 q := rfl
      _ = (SA + SB + SC + outer2 p + outer2 q) - SA - SB := by abel
      _ = 1 - SA - SB := by rw [h5part]
  have hM : M.PosDef := pd_add_psd (pd_add_psd hSC hW_psd) hD_psd
  set NA := (1 : Matrix (Fin 2) (Fin 2) ℂ) - SA
  have hNA_eq : NA = M + SB := by simp only [NA, hM_eq]; abel
  have hNB_eq : NB = M + SA := by simp only [NB, hM_eq, NA]; abel
  have hNA : NA.PosDef := by rw [hNA_eq]; exact pd_add_psd hM hSB.posSemidef
  have hNB : NB.PosDef := by rw [hNB_eq]; exact pd_add_psd hM hSA.posSemidef
  set dM : ℝ := (det2 M).re
  have hdM : 0 < dM := posDef2_det2_pos hM
  have hv₁_ne : v₁ ≠ 0 := by
    intro h0
    have h1 := congrFun h0 0
    have hNB11_pos : 0 < (NB 1 1).re := posDef_diag_re_pos hNB 1
    simp only [v₁, adj2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero,
      add_zero] at h1
    rw [h1] at hNB11_pos; simp at hNB11_pos
  set denom : ℝ := (star v₁ ⬝ᵥ M.mulVec v₁).re
  have hdenom : 0 < denom := posDef_quad_re_pos hM hv₁_ne
  set NB11 : ℝ := (NB 1 1).re
  have hNB11 : 0 < NB11 := posDef_diag_re_pos hNB 1
  have hdenom_ge : dM * NB11 ≤ denom := by
    let vS : Fin 2 → ℂ := (adj2 SA).mulVec ![1, 0]
    have hC3 : denom - dM * NB11 = dM * (SA 1 1).re + (star vS ⬝ᵥ M.mulVec vS).re := by
      have hEq : (denom : ℂ) - (dM : ℂ) * (NB11 : ℂ) =
          (dM : ℂ) * ((SA 1 1).re : ℂ) + ((star vS ⬝ᵥ M.mulVec vS).re : ℂ) := by
        rw [herm_quad_ofReal hM.isHermitian v₁, herm2_det2_ofReal hM.isHermitian,
            herm_diag_ofReal hNB.isHermitian 1, herm_diag_ofReal hSA.isHermitian 1,
            herm_quad_ofReal hM.isHermitian vS]
        simpa only [← hNB_eq] using critic_id3 hM.isHermitian hSA.isHermitian
      exact Complex.ofReal_injective (by push_cast; exact hEq)
    have hSA11 : 0 < (SA 1 1).re := posDef_diag_re_pos hSA 1
    have hvS_nn : 0 ≤ (star vS ⬝ᵥ M.mulVec vS).re := posSemidef_quad_re_nonneg hM.posSemidef vS
    nlinarith
  have hNB_sub : 0 ≤ NB11 - (det2 NB).re := by
    have hdet_le : (det2 NB).re ≤ (NB 1 1).re * (NB 0 0).re := by
      have hC : ((det2 NB).re : ℂ) = ((NB 0 0).re : ℂ) * ((NB 1 1).re : ℂ) -
          (Complex.normSq (NB 0 1) : ℂ) := by
        rw [herm2_det2_ofReal hNB.isHermitian, herm_diag_ofReal hNB.isHermitian 0,
            herm_diag_ofReal hNB.isHermitian 1, ← Complex.mul_conj]
        simp only [det2, ← herm_off_conj hNB.isHermitian 0 1, Complex.star_def]
      have hr : (det2 NB).re = (NB 0 0).re * (NB 1 1).re - Complex.normSq (NB 0 1) :=
        Complex.ofReal_injective (by push_cast; exact hC)
      linarith [Complex.normSq_nonneg (NB 0 1)]
    have hNB00_le : (NB 0 0).re ≤ 1 := by
      have hSB00 : 0 < (SB 0 0).re := posDef_diag_re_pos hSB 0
      simp only [NB, Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re]
      linarith
    nlinarith
  set αp : ℂ := star v₁ ⬝ᵥ p
  set βp : ℂ := det2vec (M.mulVec v₁) p
  have hpp_id : denom * (star p ⬝ᵥ (adj2 M).mulVec p).re =
      dM * Complex.normSq αp + Complex.normSq βp := by
    have h2 := critic_id2 hM.isHermitian v₁ p p
    have hC : (denom : ℂ) * ((star p ⬝ᵥ (adj2 M).mulVec p).re : ℂ) =
        (dM : ℂ) * (Complex.normSq αp : ℂ) + (Complex.normSq βp : ℂ) := by
      rw [herm_quad_ofReal hM.isHermitian v₁, herm_quad_ofReal (adj2_isHermitian hM.isHermitian) p,
          herm2_det2_ofReal hM.isHermitian, ← Complex.mul_conj, ← Complex.mul_conj]
      have hαs : (starRingEnd ℂ) αp = star p ⬝ᵥ v₁ := by
        simp only [αp, dotProduct, Fin.sum_univ_two, Pi.star_apply, ← Complex.star_def,
          star_add, star_mul', star_star]; ring
      rw [hαs]
      simp only [← Complex.star_def]
      linear_combination h2
    exact Complex.ofReal_injective (by push_cast; exact hC)
  have hpM_le : (star p ⬝ᵥ (adj2 M).mulVec p).re ≤ dM := by
    have hMW : (M - outer2 p).PosSemidef := by
      have heq : M - outer2 p = SC + outer2 q := by simp only [M]; abel
      rw [heq]; exact psd_add hSC.posSemidef hD_psd
    have hd_nn := posSemidef2_det2_nonneg hMW
    rw [det2_sub_outer2, Complex.sub_re] at hd_nn
    linarith
  have hNA_sub : 0 ≤ (NA 0 0 - det2 NA).re := by
    have hdet_le : (det2 NA).re ≤ (NA 0 0).re * (NA 1 1).re := by
      have hC : ((det2 NA).re : ℂ) = ((NA 0 0).re : ℂ) * ((NA 1 1).re : ℂ) -
          (Complex.normSq (NA 0 1) : ℂ) := by
        rw [herm2_det2_ofReal hNA.isHermitian, herm_diag_ofReal hNA.isHermitian 0,
            herm_diag_ofReal hNA.isHermitian 1, ← Complex.mul_conj]
        simp only [det2, ← herm_off_conj hNA.isHermitian 0 1, Complex.star_def]
      have hr : (det2 NA).re = (NA 0 0).re * (NA 1 1).re - Complex.normSq (NA 0 1) :=
        Complex.ofReal_injective (by push_cast; exact hC)
      linarith [Complex.normSq_nonneg (NA 0 1)]
    have hNA11_le : (NA 1 1).re ≤ 1 := by
      have hSA11 : 0 < (SA 1 1).re := posDef_diag_re_pos hSA 1
      simp only [NA, Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re]
      linarith
    have hNA00 : 0 < (NA 0 0).re := posDef_diag_re_pos hNA 0
    rw [Complex.sub_re]; nlinarith
  let E00 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
  have hP_exp : (P 1 1 - det2 P).re =
      (NA 0 0 - det2 NA).re + (star p ⬝ᵥ (adj2 NA - E00).mulVec p).re := by
    have h1P : 1 - P = NA - outer2 p := by simp only [P, NA]; abel
    have hC : P 1 1 - det2 P = (NA 0 0 - det2 NA) + star p ⬝ᵥ (adj2 NA - E00).mulVec p := by
      have h1 : P 1 1 - det2 P = (1 - P) 0 0 - det2 (1 - P) := by
        simp only [det2, Matrix.sub_apply, Matrix.one_apply]; norm_num; ring
      rw [h1, h1P, det2_sub_outer2]
      simp only [outer2, E00, Matrix.sub_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        Pi.star_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    rw [hC, Complex.add_re]
  have hβp_eq : Complex.normSq βp =
      denom * (star p ⬝ᵥ (adj2 M).mulVec p).re - dM * Complex.normSq αp := by linarith
  have hK_id :
      NB11 * denom * ((NA 0 0 - det2 NA).re * (star p ⬝ᵥ (adj2 M).mulVec p).re +
        dM * (star p ⬝ᵥ (adj2 NA - E00 - adj2 M).mulVec p).re) +
        NB11 * dM ^ 2 * Complex.normSq αp =
      denom * (NB11 - (det2 NB).re) *
        ((SA 1 1).re * (star p ⬝ᵥ (adj2 M).mulVec p).re + dM * Complex.normSq (p 1)) +
      (denom - NB11 * dM) * Complex.normSq βp := by
    have hNA_sub_r : ((NA 0 0 - det2 NA).re : ℂ) = NA 0 0 - det2 NA := by
      apply Complex.ext <;>
        simp [herm_diag_im_zero hNA.isHermitian 0, herm2_det2_im_zero hNA.isHermitian]
    have hE00_h : (adj2 NA - E00 - adj2 M).IsHermitian := by
      have hE : E00.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [E00]
      exact ((adj2_isHermitian hNA.isHermitian).sub hE).sub (adj2_isHermitian hM.isHermitian)
    have hα_eq : (Complex.normSq αp : ℂ) = (star p ⬝ᵥ v₁) * (star v₁ ⬝ᵥ p) := by
      rw [← Complex.mul_conj, ← Complex.star_def]
      have hαs : star αp = star p ⬝ᵥ v₁ := by
        simp only [αp, dotProduct, Fin.sum_univ_two, Pi.star_apply,
          star_add, star_mul', star_star]
        ring
      rw [hαs, mul_comm]
    have hβC : (Complex.normSq βp : ℂ) =
        (star v₁ ⬝ᵥ M.mulVec v₁) * (star p ⬝ᵥ (adj2 M).mulVec p) -
          det2 M * ((star p ⬝ᵥ v₁) * (star v₁ ⬝ᵥ p)) := by
      have := congrArg ((↑) : ℝ → ℂ) hβp_eq
      push_cast at this
      rwa [herm_quad_ofReal hM.isHermitian v₁,
           herm_quad_ofReal (adj2_isHermitian hM.isHermitian) p,
           herm2_det2_ofReal hM.isHermitian, hα_eq] at this
    have hp1_ns : (Complex.normSq (p 1) : ℂ) = p 1 * star (p 1) := by
      rw [Complex.star_def, Complex.mul_conj]
    have hSA_sub : SA = NB - M := by rw [hNB_eq]; abel
    have hNA_sub2 : NA = 1 - (NB - M) := by rw [← hSA_sub]
    have hC :
        ((NB11 * denom * ((NA 0 0 - det2 NA).re * (star p ⬝ᵥ (adj2 M).mulVec p).re +
          dM * (star p ⬝ᵥ (adj2 NA - E00 - adj2 M).mulVec p).re) +
          NB11 * dM ^ 2 * Complex.normSq αp : ℝ) : ℂ) =
        ((denom * (NB11 - (det2 NB).re) *
          ((SA 1 1).re * (star p ⬝ᵥ (adj2 M).mulVec p).re + dM * Complex.normSq (p 1)) +
          (denom - NB11 * dM) * Complex.normSq βp : ℝ) : ℂ) := by
      push_cast
      rw [hNA_sub_r, herm_diag_ofReal hNB.isHermitian 1, herm_quad_ofReal hM.isHermitian v₁,
          herm_quad_ofReal (adj2_isHermitian hM.isHermitian) p, herm2_det2_ofReal hM.isHermitian,
          herm_quad_ofReal hE00_h p, herm2_det2_ofReal hNB.isHermitian,
          herm_diag_ofReal hSA.isHermitian 1, hα_eq, hβC, hp1_ns, hNA_sub2, hSA_sub]
      exact orbit10_K_identity hNB.isHermitian p
    exact Complex.ofReal_injective hC
  have hsplit : (star p ⬝ᵥ (adj2 NA - E00).mulVec p).re =
      (star p ⬝ᵥ (adj2 NA - E00 - adj2 M).mulVec p).re + (star p ⬝ᵥ (adj2 M).mulVec p).re := by
    have h : adj2 NA - E00 = (adj2 NA - E00 - adj2 M) + adj2 M := by abel
    conv_lhs => rw [h]
    rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  have hK_nn : 0 ≤ denom * (NB11 - (det2 NB).re) *
        ((SA 1 1).re * (star p ⬝ᵥ (adj2 M).mulVec p).re + dM * Complex.normSq (p 1)) +
      (denom - NB11 * dM) * Complex.normSq βp := by
    have h1 : 0 ≤ (SA 1 1).re := le_of_lt (posDef_diag_re_pos hSA 1)
    have h2 : 0 ≤ (star p ⬝ᵥ (adj2 M).mulVec p).re :=
      posSemidef_quad_re_nonneg (adj2_posDef hM).posSemidef p
    have h3 : 0 ≤ Complex.normSq (p 1) := Complex.normSq_nonneg _
    have h4 : 0 ≤ Complex.normSq βp := Complex.normSq_nonneg _
    exact add_nonneg
      (mul_nonneg (mul_nonneg (le_of_lt hdenom) hNB_sub)
        (add_nonneg (mul_nonneg h1 h2) (mul_nonneg (le_of_lt hdM) h3)))
      (mul_nonneg (by linarith [hdenom_ge]) h4)
  have h_lhs_le :
      NB11 * denom * ((NA 0 0 - det2 NA).re * (star p ⬝ᵥ (adj2 M).mulVec p).re +
        dM * (star p ⬝ᵥ (adj2 NA - E00 - adj2 M).mulVec p).re) +
        NB11 * dM ^ 2 * Complex.normSq αp ≤
      NB11 * dM * (denom * (P 1 1 - det2 P).re - Complex.normSq βp) := by
    have hgap_nn : 0 ≤ NB11 * denom * (NA 0 0 - det2 NA).re *
        (dM - (star p ⬝ᵥ (adj2 M).mulVec p).re) :=
      mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hNB11) (le_of_lt hdenom)) hNA_sub)
        (by linarith [hpM_le])
    rw [hP_exp, hsplit, hβp_eq]
    linarith
  have hNB11_dM : 0 < NB11 * dM := mul_pos hNB11 hdM
  have hprod_nn : 0 ≤ NB11 * dM * (denom * (P 1 1 - det2 P).re - Complex.normSq βp) := by
    linarith [hK_id, hK_nn, h_lhs_le]
  nlinarith [hNB11_dM, hprod_nn]

/-- Standalone core `Rem_core ≥ 0` lemma for Orbit #10 (Steps 3–5 with opaque free matrices!). -/
lemma orbit10_rem_core_nonneg
    {a0 b0 c0 : ℝ} (ha0 : 0 < a0) (hb0 : 0 < b0) (hc0 : 0 < c0) (hsum0 : a0 + b0 + c0 = 1)
    {SA SB SC : Matrix (Fin 2) (Fin 2) ℂ} (hSA : SA.PosDef) (hSB : SB.PosDef) (hSC : SC.PosDef)
    (p q : Fin 2 → ℂ) (h5part : SA + SB + SC + outer2 p + outer2 q = 1) :
    let s := b0 + c0
    let P := SA + outer2 p
    let X := SB + outer2 q
    let M := SC + outer2 p + outer2 q
    0 ≤ b0 * (P 1 1 - det2 P).re + c0 * (X 0 0 - det2 X).re +
        (a0 * b0 / s) * (star p ⬝ᵥ (adj2 M).mulVec p).re +
        (a0 * c0 / s) * (star q ⬝ᵥ (adj2 M).mulVec q).re -
        (2 * Real.sqrt a0 * Real.sqrt b0 * Real.sqrt c0 / s) *
          (star p ⬝ᵥ (adj2 M).mulVec q).re := by
  intro s P X M
  have hs : 0 < s := add_pos hb0 hc0
  set ra := Real.sqrt a0
  set rb := Real.sqrt b0
  set rc := Real.sqrt c0
  have hra2 : ra ^ 2 = a0 := Real.sq_sqrt (le_of_lt ha0)
  have hrb2 : rb ^ 2 = b0 := Real.sq_sqrt (le_of_lt hb0)
  have hrc2 : rc ^ 2 = c0 := Real.sq_sqrt (le_of_lt hc0)
  have hW_psd : (outer2 p).PosSemidef := outer2_posSemidef p
  have hD_psd : (outer2 q).PosSemidef := outer2_posSemidef q
  have hM_eq : M = 1 - SA - SB := by
    calc M = SC + outer2 p + outer2 q := rfl
      _ = (SA + SB + SC + outer2 p + outer2 q) - SA - SB := by abel
      _ = 1 - SA - SB := by rw [h5part]
  have hM : M.PosDef := pd_add_psd (pd_add_psd hSC hW_psd) hD_psd
  set NB := (1 : Matrix (Fin 2) (Fin 2) ℂ) - SB
  have hNB_eq : NB = M + SA := by simp only [NB, hM_eq]; abel
  have hNB : NB.PosDef := by rw [hNB_eq]; exact pd_add_psd hM hSA.posSemidef
  set dM : ℝ := (det2 M).re
  have hdM : 0 < dM := posDef2_det2_pos hM
  let v₁ : Fin 2 → ℂ := (adj2 NB).mulVec ![1, 0]
  have hv₁_ne : v₁ ≠ 0 := by
    intro h0
    have h1 := congrFun h0 0
    have hNB11_pos : 0 < (NB 1 1).re := posDef_diag_re_pos hNB 1
    simp only [v₁, adj2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero,
      add_zero] at h1
    rw [h1] at hNB11_pos; simp at hNB11_pos
  set denom : ℝ := (star v₁ ⬝ᵥ M.mulVec v₁).re
  have hdenom : 0 < denom := posDef_quad_re_pos hM hv₁_ne
  set αp : ℂ := star v₁ ⬝ᵥ p
  set αq : ℂ := star v₁ ⬝ᵥ q
  set βp : ℂ := det2vec (M.mulVec v₁) p
  set βq : ℂ := det2vec (M.mulVec v₁) q
  have hIneqII : dM * Complex.normSq αq ≤ denom * (X 0 0 - det2 X).re :=
    orbit10_ineqII hSA hSB hSC p q h5part
  have hIneqI : Complex.normSq βp ≤ denom * (P 1 1 - det2 P).re :=
    orbit10_ineqI hSA hSB hSC p q h5part
  have hpp_id : denom * (star p ⬝ᵥ (adj2 M).mulVec p).re =
      dM * Complex.normSq αp + Complex.normSq βp := by
    have h2 := critic_id2 hM.isHermitian v₁ p p
    have hC : (denom : ℂ) * ((star p ⬝ᵥ (adj2 M).mulVec p).re : ℂ) =
        (dM : ℂ) * (Complex.normSq αp : ℂ) + (Complex.normSq βp : ℂ) := by
      rw [herm_quad_ofReal hM.isHermitian v₁, herm_quad_ofReal (adj2_isHermitian hM.isHermitian) p,
          herm2_det2_ofReal hM.isHermitian, ← Complex.mul_conj, ← Complex.mul_conj]
      have hαs : (starRingEnd ℂ) αp = star p ⬝ᵥ v₁ := by
        simp only [αp, dotProduct, Fin.sum_univ_two, Pi.star_apply, ← Complex.star_def,
          star_add, star_mul', star_star]; ring
      rw [hαs]
      simp only [← Complex.star_def]
      linear_combination h2
    exact Complex.ofReal_injective (by push_cast; exact hC)
  have hqq_id : denom * (star q ⬝ᵥ (adj2 M).mulVec q).re =
      dM * Complex.normSq αq + Complex.normSq βq := by
    have h2 := critic_id2 hM.isHermitian v₁ q q
    have hC : (denom : ℂ) * ((star q ⬝ᵥ (adj2 M).mulVec q).re : ℂ) =
        (dM : ℂ) * (Complex.normSq αq : ℂ) + (Complex.normSq βq : ℂ) := by
      rw [herm_quad_ofReal hM.isHermitian v₁, herm_quad_ofReal (adj2_isHermitian hM.isHermitian) q,
          herm2_det2_ofReal hM.isHermitian, ← Complex.mul_conj, ← Complex.mul_conj]
      have hαs : (starRingEnd ℂ) αq = star q ⬝ᵥ v₁ := by
        simp only [αq, dotProduct, Fin.sum_univ_two, Pi.star_apply, ← Complex.star_def,
          star_add, star_mul', star_star]; ring
      rw [hαs]
      simp only [← Complex.star_def]
      linear_combination h2
    exact Complex.ofReal_injective (by push_cast; exact hC)
  have hpq_id : denom * (star p ⬝ᵥ (adj2 M).mulVec q).re =
      dM * (star αp * αq).re + (star βp * βq).re := by
    have h2 := critic_id2 hM.isHermitian v₁ p q
    have hαs : star αp = star p ⬝ᵥ v₁ := by
      simp only [αp, dotProduct, Fin.sum_univ_two, Pi.star_apply, star_add, star_mul', star_star]
      ring
    have hre := congrArg Complex.re h2
    rw [← herm_quad_ofReal hM.isHermitian v₁, ← herm2_det2_ofReal hM.isHermitian, ← hαs,
        mul_assoc (dM : ℂ)] at hre
    simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using hre
  -- Step 3 Final 2-Square Assembly
  set Rem_core : ℝ :=
    b0 * (P 1 1 - det2 P).re + c0 * (X 0 0 - det2 X).re +
    (a0 * b0 / s) * (star p ⬝ᵥ (adj2 M).mulVec p).re +
    (a0 * c0 / s) * (star q ⬝ᵥ (adj2 M).mulVec q).re -
    (2 * ra * rb * rc / s) * (star p ⬝ᵥ (adj2 M).mulVec q).re
  have hsq1 : 0 ≤ Complex.normSq (((ra * rb : ℝ) : ℂ) * αp - (rc : ℂ) * αq) :=
    Complex.normSq_nonneg _
  have hsq2 : 0 ≤ Complex.normSq ((rb : ℂ) * βp - ((ra * rc : ℝ) : ℂ) * βq) :=
    Complex.normSq_nonneg _
  have hsq1_exp : Complex.normSq (((ra * rb : ℝ) : ℂ) * αp - (rc : ℂ) * αq) =
      a0 * b0 * Complex.normSq αp + c0 * Complex.normSq αq -
        2 * ra * rb * rc * (star αp * αq).re := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im]
    rw [← hra2, ← hrb2, ← hrc2]
    ring
  have hsq2_exp : Complex.normSq ((rb : ℂ) * βp - ((ra * rc : ℝ) : ℂ) * βq) =
      b0 * Complex.normSq βp + a0 * c0 * Complex.normSq βq -
        2 * ra * rb * rc * (star βp * βq).re := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im]
    rw [← hra2, ← hrb2, ← hrc2]
    ring
  have hscaled : s * denom * Rem_core =
      s * b0 * (denom * (P 1 1 - det2 P).re) + s * c0 * (denom * (X 0 0 - det2 X).re) +
      a0 * b0 * (denom * (star p ⬝ᵥ (adj2 M).mulVec p).re) +
      a0 * c0 * (denom * (star q ⬝ᵥ (adj2 M).mulVec q).re) -
      2 * ra * rb * rc * (denom * (star p ⬝ᵥ (adj2 M).mulVec q).re) := by
    dsimp only [Rem_core]; field_simp [ne_of_gt hs]
  have hRem_lb : dM * Complex.normSq (((ra * rb : ℝ) : ℂ) * αp - (rc : ℂ) * αq) +
      Complex.normSq ((rb : ℂ) * βp - ((ra * rc : ℝ) : ℂ) * βq) ≤ s * denom * Rem_core := by
    have hb_step : s * b0 * Complex.normSq βp ≤ s * b0 * (denom * (P 1 1 - det2 P).re) :=
      mul_le_mul_of_nonneg_left hIneqI (mul_nonneg (le_of_lt hs) (le_of_lt hb0))
    have hc_step : s * c0 * (dM * Complex.normSq αq) ≤ s * c0 * (denom * (X 0 0 - det2 X).re) :=
      mul_le_mul_of_nonneg_left hIneqII (mul_nonneg (le_of_lt hs) (le_of_lt hc0))
    have hsb : s * b0 + a0 * b0 = b0 := by
      have : s + a0 = 1 := by linarith [hsum0]
      calc s * b0 + a0 * b0 = (s + a0) * b0 := by ring
        _ = 1 * b0 := by rw [this]
        _ = b0 := one_mul b0
    have hsc : s * c0 + a0 * c0 = c0 := by
      have : s + a0 = 1 := by linarith [hsum0]
      calc s * c0 + a0 * c0 = (s + a0) * c0 := by ring
        _ = 1 * c0 := by rw [this]
        _ = c0 := one_mul c0
    have hdiff : s * denom * Rem_core -
        (dM * Complex.normSq (((ra * rb : ℝ) : ℂ) * αp - (rc : ℂ) * αq) +
          Complex.normSq ((rb : ℂ) * βp - ((ra * rc : ℝ) : ℂ) * βq)) =
        (s * b0 * (denom * (P 1 1 - det2 P).re) - s * b0 * Complex.normSq βp) +
        (s * c0 * (denom * (X 0 0 - det2 X).re) - s * c0 * (dM * Complex.normSq αq)) := by
      rw [hscaled, hpp_id, hqq_id, hpq_id, hsq1_exp, hsq2_exp]
      linear_combination Complex.normSq βp * hsb + dM * Complex.normSq αq * hsc
    linarith only [hdiff, hb_step, hc_step]
  have hs_denom : 0 < s * denom := mul_pos hs hdenom
  have hprod_nn : 0 ≤ s * denom * Rem_core := by
    have h1 : 0 ≤ dM * Complex.normSq (((ra * rb : ℝ) : ℂ) * αp - (rc : ℂ) * αq) :=
      mul_nonneg (le_of_lt hdM) hsq1
    linarith only [hRem_lb, h1, hsq2]
  exact nonneg_of_mul_nonneg_right hprod_nn hs_denom

/-- Block-Schur expansion of the Orbit #10 expression in terms of `schur0 A, B, C`. -/
private lemma orbit10_block_decomp {A B C : Matrix (Fin 3) (Fin 3) ℂ} (h : IsStrictPOVM3 A B C)
    (p q : Fin 2 → ℂ) (h5part : schur0 A + schur0 B + schur0 C + outer2 p + outer2 q = 1) :
    let b0 : ℝ := (B 0 0).re
    let c0 : ℝ := (C 0 0).re
    let SA := schur0 A
    let SB := schur0 B
    let SC := schur0 C
    let u : Fin 2 → ℂ := ![B 1 0, B 2 0]
    let v : Fin 2 → ℂ := ![C 1 0, C 2 0]
    let d : Fin 2 → ℂ := (c0 : ℂ) • u - (b0 : ℂ) • v
    let W := outer2 p
    let D := outer2 q
    Psi0 C + det2 (sub2 B 0 1) + m2 (sub2 B 0 1) (sub2 C 0 1) + m2 (sub2 B 1 2) (sub2 C 1 2) -
      B.det - 2 * m21 B C - m21 C B =
    (c0 : ℂ) * det2 (SA + SB + W + D) + (b0 : ℂ) * SB 0 0 +
      ((b0 : ℂ) * SC 0 0 + (c0 : ℂ) * SB 0 0 + ((b0 * c0 : ℝ)⁻¹ : ℂ) * (d 0 * star (d 0))) +
      (m2 SB SC + ((b0 : ℂ)⁻¹) * (star u ⬝ᵥ (adj2 SC).mulVec u) +
        ((c0 : ℂ)⁻¹) * (star v ⬝ᵥ (adj2 SB).mulVec v) +
        ((b0 * c0 : ℝ)⁻¹ : ℂ) * (det2vec u v * star (det2vec u v))) -
      (b0 : ℂ) * det2 SB -
      2 * ((c0 : ℂ) * det2 SB + (b0 : ℂ) * m2 SB SC +
        ((b0 * c0 : ℝ)⁻¹ : ℂ) * (star d ⬝ᵥ (adj2 SB).mulVec d)) -
      ((b0 : ℂ) * det2 SC + (c0 : ℂ) * m2 SB SC +
        ((b0 * c0 : ℝ)⁻¹ : ℂ) * (star d ⬝ᵥ (adj2 SC).mulVec d)) := by
  intro b0 c0 SA SB SC u v d W D
  have hb0 : 0 < b0 := posDef_diag_re_pos h.2.1 0
  have hc0 : 0 < c0 := posDef_diag_re_pos h.2.2.1 0
  have hb0_ne : B 0 0 ≠ 0 := fun h0 => by have : b0 = 0 := (by simp [b0, h0]); linarith
  have hc0_ne : C 0 0 ≠ 0 := fun h0 => by have : c0 = 0 := (by simp [c0, h0]); linarith
  have hB00 : (b0 : ℂ) = B 0 0 := herm_diag_ofReal h.2.1.isHermitian 0
  have hC00 : (c0 : ℂ) = C 0 0 := herm_diag_ofReal h.2.2.1.isHermitian 0
  have hb_ne : (b0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hb0)
  have hc_ne : (c0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc0)
  have hPsiC : Psi0 C = (c0 : ℂ) * det2 (SA + SB + W + D) := by
    rw [Psi0_eq_schur0 h.2.2.1.isHermitian hc0_ne, ← hC00]
    congr 2
    calc 1 - SC = (SA + SB + SC + W + D) - SC := by rw [h5part]
      _ = SA + SB + W + D := by abel
  have hdetB01 : det2 (sub2 B 0 1) = (b0 : ℂ) * SB 0 0 := by
    have hB10 : star (B 1 0) = B 0 1 := herm_off_conj h.2.1.isHermitian 1 0
    simp only [SB, schur0, sub2, det2, outer2, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ← hB00, hB10]
    field_simp [hb_ne]
  have hm2_01 : m2 (sub2 B 0 1) (sub2 C 0 1) =
      (b0 : ℂ) * SC 0 0 + (c0 : ℂ) * SB 0 0 + ((b0 * c0 : ℝ)⁻¹ : ℂ) * (d 0 * star (d 0)) := by
    have hB10 : star (B 1 0) = B 0 1 := herm_off_conj h.2.1.isHermitian 1 0
    have hC10 : star (C 1 0) = C 0 1 := herm_off_conj h.2.2.1.isHermitian 1 0
    simp only [SB, SC, schur0, sub2, m2, outer2, d, u, v, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Pi.sub_apply, Pi.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, ← hB00, ← hC00, hB10, hC10, star_sub,
      star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast; field_simp [hb_ne, hc_ne]; ring
  have hm2_12 : m2 (sub2 B 1 2) (sub2 C 1 2) =
      m2 SB SC + ((b0 : ℂ)⁻¹) * (star u ⬝ᵥ (adj2 SC).mulVec u) +
      ((c0 : ℂ)⁻¹) * (star v ⬝ᵥ (adj2 SB).mulVec v) +
      ((b0 * c0 : ℝ)⁻¹ : ℂ) * (det2vec u v * star (det2vec u v)) := by
    have hB12 : sub2 B 1 2 = SB + (b0 : ℂ)⁻¹ • outer2 u := by simp [SB, schur0, hB00, u]
    have hC12 : sub2 C 1 2 = SC + (c0 : ℂ)⁻¹ • outer2 v := by simp [SC, schur0, hC00, v]
    rw [hB12, hC12]
    simp only [m2, adj2, outer2, det2vec, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Pi.star_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, star_sub, star_mul']
    push_cast; ring
  have hdetB : B.det = (b0 : ℂ) * det2 SB := by
    rw [det3_eq_schur0 h.2.1.isHermitian hb0_ne, ← hB00]
  have hm21BC : m21 B C = (c0 : ℂ) * det2 SB + (b0 : ℂ) * m2 SB SC +
      ((b0 * c0 : ℝ)⁻¹ : ℂ) * (star d ⬝ᵥ (adj2 SB).mulVec d) := by
    have h0 := m21_block0_schur h.2.1.isHermitian h.2.2.1.isHermitian hb0_ne hc0_ne
    simpa [SB, SC, d, u, v, hB00, hC00] using h0
  have hm21CB : m21 C B = (b0 : ℂ) * det2 SC + (c0 : ℂ) * m2 SB SC +
      ((b0 * c0 : ℝ)⁻¹ : ℂ) * (star d ⬝ᵥ (adj2 SC).mulVec d) := by
    have h0 := m21_block0_schur_swap h.2.1.isHermitian h.2.2.1.isHermitian hb0_ne hc0_ne
    simpa [SB, SC, d, u, v, hB00, hC00] using h0
  rw [hPsiC, hdetB01, hm2_01, hm2_12, hdetB, hm21BC, hm21CB]

/-- Pure complex algebraic identity decomposing the block-Schur Orbit #10 expression. -/
private lemma orbit10_decomp_algebra
    {a0 b0 c0 : ℝ} (ha0 : 0 < a0) (hb0 : 0 < b0) (hc0 : 0 < c0) (hsum0 : a0 + b0 + c0 = 1)
    (SA SB SC : Matrix (Fin 2) (Fin 2) ℂ) (p q u v w d : Fin 2 → ℂ)
    (hw_pq : w = ((Real.sqrt a0 * Real.sqrt (b0 + c0) : ℝ) : ℂ) • p)
    (hd_pq : d = ((Real.sqrt b0 * Real.sqrt c0 * Real.sqrt (b0 + c0) : ℝ) : ℂ) • q)
    (hu_pq : u = (((-b0 : ℝ) / (b0 + c0) : ℝ) : ℂ) • w + (((b0 + c0)⁻¹ : ℝ) : ℂ) • d)
    (hv_pq : v = (((-c0 : ℝ) / (b0 + c0) : ℝ) : ℂ) • w - (((b0 + c0)⁻¹ : ℝ) : ℂ) • d)
    (h5part : SA + SB + SC + outer2 p + outer2 q = 1) :
    let s := b0 + c0
    let ra := Real.sqrt a0
    let rb := Real.sqrt b0
    let rc := Real.sqrt c0
    let W := outer2 p
    let D := outer2 q
    let P := SA + W
    let X := SB + D
    let M := SC + W + D
    let zB : Fin 2 → ℂ := (rc : ℂ) • p + ((ra * rb : ℝ) : ℂ) • q
    (c0 : ℂ) * det2 (SA + SB + W + D) + (b0 : ℂ) * SB 0 0 +
      ((b0 : ℂ) * SC 0 0 + (c0 : ℂ) * SB 0 0 + ((b0 * c0 : ℝ)⁻¹ : ℂ) * (d 0 * star (d 0))) +
      (m2 SB SC + ((b0 : ℂ)⁻¹) * (star u ⬝ᵥ (adj2 SC).mulVec u) +
        ((c0 : ℂ)⁻¹) * (star v ⬝ᵥ (adj2 SB).mulVec v) +
        ((b0 * c0 : ℝ)⁻¹ : ℂ) * (det2vec u v * star (det2vec u v))) -
      (b0 : ℂ) * det2 SB -
      2 * ((c0 : ℂ) * det2 SB + (b0 : ℂ) * m2 SB SC +
        ((b0 * c0 : ℝ)⁻¹ : ℂ) * (star d ⬝ᵥ (adj2 SB).mulVec d)) -
      ((b0 : ℂ) * det2 SC + (c0 : ℂ) * m2 SB SC +
        ((b0 * c0 : ℝ)⁻¹ : ℂ) * (star d ⬝ᵥ (adj2 SC).mulVec d)) =
    ((s : ℂ)⁻¹ * (star zB ⬝ᵥ (adj2 SB).mulVec zB)) +
    ((c0 : ℂ) * (det2 SA + m2 SA (SB + W + D) + (det2vec p q * star (det2vec p q))) +
      (a0 : ℂ) * m2 SB SC) +
    ((b0 : ℂ) * (P 1 1 - det2 P) + (c0 : ℂ) * (X 0 0 - det2 X) +
      ((a0 * b0 / s : ℝ) : ℂ) * (star p ⬝ᵥ (adj2 M).mulVec p) +
      ((a0 * c0 / s : ℝ) : ℂ) * (star q ⬝ᵥ (adj2 M).mulVec q) -
      ((ra * rb * rc / s : ℝ) : ℂ) *
        (star p ⬝ᵥ (adj2 M).mulVec q + star q ⬝ᵥ (adj2 M).mulVec p)) := by
  intro s ra rb rc W D P X M zB
  have hs : 0 < s := add_pos hb0 hc0
  set rs : ℝ := Real.sqrt s
  change w = ((ra * rs : ℝ) : ℂ) • p at hw_pq
  change d = ((rb * rc * rs : ℝ) : ℂ) • q at hd_pq
  change u = (((-b0 : ℝ) / s : ℝ) : ℂ) • w + ((s⁻¹ : ℝ) : ℂ) • d at hu_pq
  change v = (((-c0 : ℝ) / s : ℝ) : ℂ) • w - ((s⁻¹ : ℝ) : ℂ) • d at hv_pq
  have ha_c : (ra : ℂ) ^ 2 = (a0 : ℂ) := by exact_mod_cast Real.sq_sqrt (le_of_lt ha0)
  have hb_c : (rb : ℂ) ^ 2 = (b0 : ℂ) := by exact_mod_cast Real.sq_sqrt (le_of_lt hb0)
  have hc_c : (rc : ℂ) ^ 2 = (c0 : ℂ) := by exact_mod_cast Real.sq_sqrt (le_of_lt hc0)
  have hs_c : (rs : ℂ) ^ 2 = (s : ℂ) := by exact_mod_cast Real.sq_sqrt (le_of_lt hs)
  have hsc_c : (s : ℂ) = (b0 : ℂ) + (c0 : ℂ) := by exact_mod_cast (rfl : s = b0 + c0)
  have ha0_sub : (a0 : ℂ) = 1 - (b0 : ℂ) - (c0 : ℂ) := by
    exact_mod_cast (by linarith : a0 = 1 - b0 - c0)
  have hb_ne : (b0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hb0)
  have hc_ne : (c0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc0)
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs)
  have hSC_sub : SC = M - W - D := by simp only [M]; abel
  have hSC_pp : star p ⬝ᵥ (adj2 SC).mulVec p =
      star p ⬝ᵥ (adj2 M).mulVec p - det2vec p q * star (det2vec p q) := by
    rw [hSC_sub]
    simp only [adj2, W, D, outer2, det2vec, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Pi.star_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, star_sub, star_mul']
    ring
  have hSC_qq : star q ⬝ᵥ (adj2 SC).mulVec q =
      star q ⬝ᵥ (adj2 M).mulVec q - det2vec p q * star (det2vec p q) := by
    rw [hSC_sub]
    simp only [adj2, W, D, outer2, det2vec, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Pi.star_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, star_sub, star_mul']
    ring
  have hSC_pq : star p ⬝ᵥ (adj2 SC).mulVec q = star p ⬝ᵥ (adj2 M).mulVec q := by
    rw [hSC_sub]
    simp only [adj2, W, D, outer2, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Pi.star_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hSC_qp : star q ⬝ᵥ (adj2 SC).mulVec p = star q ⬝ᵥ (adj2 M).mulVec p := by
    rw [hSC_sub]
    simp only [adj2, W, D, outer2, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Pi.star_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hduv : det2vec u v * star (det2vec u v) =
      (a0 : ℂ) * (b0 : ℂ) * (c0 : ℂ) * (det2vec p q * star (det2vec p q)) := by
    have hduv_lin : det2vec u v = ((ra * rb * rc : ℝ) : ℂ) * det2vec p q := by
      simp only [det2vec, hu_pq, hv_pq, hw_pq, hd_pq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      push_cast; field_simp [hs_ne]
      ring_nf
      simp only [hs_c, hsc_c]
      ring
    rw [hduv_lin, star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast; ring_nf
    simp only [ha_c, hb_c, hc_c]
    ring
  have hd0 : d 0 * star (d 0) = (b0 : ℂ) * (c0 : ℂ) * (s : ℂ) * (q 0 * star (q 0)) := by
    simp only [hd_pq, Pi.smul_apply, smul_eq_mul, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    push_cast; ring_nf; simp only [hb_c, hc_c, hs_c]; ring
  have hd_quad : ∀ K : Matrix (Fin 2) (Fin 2) ℂ,
      star d ⬝ᵥ K.mulVec d = (b0 : ℂ) * (c0 : ℂ) * (s : ℂ) * (star q ⬝ᵥ K.mulVec q) := by
    intro K
    simp only [hd_pq, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.smul_apply, Pi.star_apply,
      smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast; ring_nf; simp only [hb_c, hc_c, hs_c]; ring
  have hu_quad : ∀ K : Matrix (Fin 2) (Fin 2) ℂ,
      (b0 : ℂ)⁻¹ * (star u ⬝ᵥ K.mulVec u) =
        (s : ℂ)⁻¹ * ((a0 : ℂ) * (b0 : ℂ) * (star p ⬝ᵥ K.mulVec p) +
          (c0 : ℂ) * (star q ⬝ᵥ K.mulVec q) -
          ((ra * rb * rc : ℝ) : ℂ) * (star p ⬝ᵥ K.mulVec q + star q ⬝ᵥ K.mulVec p)) := by
    intro K
    simp only [hu_pq, hw_pq, hd_pq, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Pi.add_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_add, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    push_cast; field_simp [hb_ne, hs_ne]
    ring_nf; simp only [ha_c, hb_c, hc_c, hs_c]; ring
  have hv_quad : ∀ K : Matrix (Fin 2) (Fin 2) ℂ,
      (c0 : ℂ)⁻¹ * (star v ⬝ᵥ K.mulVec v) =
        (s : ℂ)⁻¹ * ((a0 : ℂ) * (c0 : ℂ) * (star p ⬝ᵥ K.mulVec p) +
          (b0 : ℂ) * (star q ⬝ᵥ K.mulVec q) +
          ((ra * rb * rc : ℝ) : ℂ) * (star p ⬝ᵥ K.mulVec q + star q ⬝ᵥ K.mulVec p)) := by
    intro K
    simp only [hv_pq, hw_pq, hd_pq, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Pi.sub_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_sub, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    push_cast; field_simp [hc_ne, hs_ne]
    ring_nf; simp only [ha_c, hb_c, hc_c, hs_c]; ring
  have hzB_quad : star zB ⬝ᵥ (adj2 SB).mulVec zB =
      (c0 : ℂ) * (star p ⬝ᵥ (adj2 SB).mulVec p) +
      (a0 : ℂ) * (b0 : ℂ) * (star q ⬝ᵥ (adj2 SB).mulVec q) +
      ((ra * rb * rc : ℝ) : ℂ) *
        (star p ⬝ᵥ (adj2 SB).mulVec q + star q ⬝ᵥ (adj2 SB).mulVec p) := by
    simp only [zB, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply,
      Pi.star_apply, smul_eq_mul, star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast; ring_nf; simp only [ha_c, hb_c, hc_c]; ring
  have hdet_4 : det2 (SA + SB + W + D) =
      det2 SA + m2 SA (SB + W + D) + det2 (SB + D) + m2 SB W +
        det2vec p q * star (det2vec p q) := by
    have hdetW : det2 W = 0 := by simp [W, outer2, det2]; ring
    have hdetD : det2 D = 0 := by simp [D, outer2, det2]; ring
    have hmWD : m2 W D = det2vec p q * star (det2vec p q) := by
      simp only [m2, W, D, outer2, det2vec, star_sub, star_mul']; ring
    have hlin : det2 (SA + (SB + W + D)) = det2 SA + m2 SA (SB + W + D) + det2 (SB + W + D) :=
      det2_add SA (SB + W + D)
    have h3 : det2 (SB + W + D) = det2 (SB + D) + m2 SB W + m2 W D := by
      have : SB + W + D = (SB + D) + W := by abel
      rw [this, det2_add, hdetW, add_zero]
      have hm : m2 (SB + D) W = m2 SB W + m2 W D := by simp [m2]; ring
      rw [hm]; ring
    rw [show SA + SB + W + D = SA + (SB + W + D) by abel, hlin, h3, hmWD]
    ring
  have hP_id : P 1 1 - det2 P =
      SC 0 0 + SB 0 0 + q 0 * star (q 0) - det2 SC - det2 SB - m2 SB SC -
      star q ⬝ᵥ (adj2 SC).mulVec q - star q ⬝ᵥ (adj2 SB).mulVec q := by
    have h1P : 1 - P = SB + SC + D := by
      calc 1 - P = (SA + SB + SC + W + D) - (SA + W) := by rw [h5part]
        _ = SB + SC + D := by abel
    have hP_comp : P 1 1 - det2 P = (1 - P) 0 0 - det2 (1 - P) := by
      simp only [det2, Matrix.sub_apply, Matrix.one_apply]; norm_num; ring
    rw [hP_comp, h1P]
    have hdetD : det2 D = 0 := by simp [D, outer2, det2]; ring
    have h1 : det2 (SB + SC + D) = det2 (SB + SC) + m2 (SB + SC) D + det2 D :=
      det2_add (SB + SC) D
    rw [h1, hdetD, add_zero, det2_add]
    have hmD : m2 (SB + SC) D =
        star q ⬝ᵥ (adj2 SB).mulVec q + star q ⬝ᵥ (adj2 SC).mulVec q := by
      simp only [m2, D, outer2, adj2, dotProduct, Matrix.mulVec,
        Fin.sum_univ_two, Pi.star_apply,
        Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    rw [hmD]
    simp only [D, outer2, Matrix.add_apply]
    ring
  have hX_id : X 0 0 - det2 X =
      SB 0 0 + q 0 * star (q 0) - det2 SB - star q ⬝ᵥ (adj2 SB).mulVec q := by
    have hdetD : det2 D = 0 := by simp [D, outer2, det2]; ring
    rw [show X = SB + D by rfl, det2_add, hdetD, add_zero, m2_outer2]
    simp only [D, outer2, Matrix.add_apply]; ring
  have hdetX : det2 (SB + D) = det2 SB + star q ⬝ᵥ (adj2 SB).mulVec q := by
    have hdetD : det2 D = 0 := by simp [D, outer2, det2]; ring
    rw [det2_add, hdetD, add_zero, m2_outer2]
  have hmSBW : m2 SB W = star p ⬝ᵥ (adj2 SB).mulVec p := m2_outer2 SB p
  rw [hu_quad (adj2 SC), hv_quad (adj2 SB), hd_quad (adj2 SB), hd_quad (adj2 SC),
      hd0, hduv, hzB_quad, hdet_4, hP_id, hX_id, hdetX, hSC_pp, hSC_qq, hSC_pq, hSC_qp, hmSBW]
  push_cast
  field_simp [hb_ne, hc_ne, hs_ne]
  rw [hsc_c, ha0_sub]
  ring

/-- **Crown-Jewel Orbit #10 (size 12)** — complete elementary proof using Critic Identities #2 & #3
(zero `Matrix.PosDef.sqrt`, zero `ONB`, zero `inv_le_inv`!). -/
lemma orbit10_strict {A B C : Matrix (Fin 3) (Fin 3) ℂ} (h : IsStrictPOVM3 A B C) :
    0 ≤ (Psi0 C + det2 (sub2 B 0 1) + m2 (sub2 B 0 1) (sub2 C 0 1) + m2 (sub2 B 1 2) (sub2 C 1 2) -
          B.det - 2 * m21 B C - m21 C B).re := by
  set a0 : ℝ := (A 0 0).re
  set b0 : ℝ := (B 0 0).re
  set c0 : ℝ := (C 0 0).re
  have ha0 : 0 < a0 := posDef_diag_re_pos h.1 0
  have hb0 : 0 < b0 := posDef_diag_re_pos h.2.1 0
  have hc0 : 0 < c0 := posDef_diag_re_pos h.2.2.1 0
  set s : ℝ := b0 + c0
  have hs : 0 < s := add_pos hb0 hc0
  have hsum0 : a0 + b0 + c0 = 1 := by
    have hs0 := congrArg Complex.re (congrFun (congrFun h.2.2.2 0) 0)
    simpa [a0, b0, c0] using hs0
  have hA00 : (a0 : ℂ) = A 0 0 := herm_diag_ofReal h.1.isHermitian 0
  have hB00 : (b0 : ℂ) = B 0 0 := herm_diag_ofReal h.2.1.isHermitian 0
  have hC00 : (c0 : ℂ) = C 0 0 := herm_diag_ofReal h.2.2.1.isHermitian 0
  set ra : ℝ := Real.sqrt a0
  set rb : ℝ := Real.sqrt b0
  set rc : ℝ := Real.sqrt c0
  set rs : ℝ := Real.sqrt s
  have hra : 0 < ra := Real.sqrt_pos.mpr ha0
  have hrb : 0 < rb := Real.sqrt_pos.mpr hb0
  have hrc : 0 < rc := Real.sqrt_pos.mpr hc0
  have hrs : 0 < rs := Real.sqrt_pos.mpr hs
  have ha_c : (ra : ℂ) ^ 2 = (a0 : ℂ) := by exact_mod_cast Real.sq_sqrt (le_of_lt ha0)
  have hb_c : (rb : ℂ) ^ 2 = (b0 : ℂ) := by exact_mod_cast Real.sq_sqrt (le_of_lt hb0)
  have hc_c : (rc : ℂ) ^ 2 = (c0 : ℂ) := by exact_mod_cast Real.sq_sqrt (le_of_lt hc0)
  have hs_c : (rs : ℂ) ^ 2 = (s : ℂ) := by exact_mod_cast Real.sq_sqrt (le_of_lt hs)
  have hsc_c : (s : ℂ) = (b0 : ℂ) + (c0 : ℂ) := by exact_mod_cast (rfl : s = b0 + c0)
  have ha0_sub : (a0 : ℂ) = 1 - (b0 : ℂ) - (c0 : ℂ) := by
    exact_mod_cast (by linarith : a0 = 1 - b0 - c0)
  have ha_ne : (a0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha0)
  have hb_ne : (b0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hb0)
  have hc_ne : (c0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc0)
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs)
  set SA := schur0 A
  set SB := schur0 B
  set SC := schur0 C
  have hSA : SA.PosDef := schur0_posDef h.1
  have hSB : SB.PosDef := schur0_posDef h.2.1
  have hSC : SC.PosDef := schur0_posDef h.2.2.1
  let w : Fin 2 → ℂ := ![A 1 0, A 2 0]
  let u : Fin 2 → ℂ := ![B 1 0, B 2 0]
  let v : Fin 2 → ℂ := ![C 1 0, C 2 0]
  have hw_eq : w + u + v = 0 := by
    funext i
    have h1 := congrFun (congrFun h.2.2.2 1) 0
    have h2 := congrFun (congrFun h.2.2.2 2) 0
    fin_cases i
    · simpa [w, u, v, Matrix.add_apply] using h1
    · simpa [w, u, v, Matrix.add_apply] using h2
  let d : Fin 2 → ℂ := (c0 : ℂ) • u - (b0 : ℂ) • v
  let p : Fin 2 → ℂ := ((ra * rs : ℝ)⁻¹ : ℂ) • w
  let q : Fin 2 → ℂ := ((rb * rc * rs : ℝ)⁻¹ : ℂ) • d
  set W := outer2 p
  set D := outer2 q
  have hW_psd : W.PosSemidef := outer2_posSemidef p
  have hD_psd : D.PosSemidef := outer2_posSemidef q
  have hw_pq : w = ((ra * rs : ℝ) : ℂ) • p := by
    funext i; simp only [p, Pi.smul_apply, smul_eq_mul]
    have hne : ((ra * rs : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (mul_pos hra hrs))
    field_simp [hne]
  have hd_pq : d = ((rb * rc * rs : ℝ) : ℂ) • q := by
    funext i; simp only [q, Pi.smul_apply, smul_eq_mul]
    have hne : ((rb * rc * rs : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (mul_pos (mul_pos hrb hrc) hrs))
    field_simp [hne]
  have hu_pq : u = (((-b0 : ℝ) / s : ℝ) : ℂ) • w + ((s⁻¹ : ℝ) : ℂ) • d := by
    funext i
    have hwi := congrFun hw_eq i
    simp only [Pi.add_apply, Pi.zero_apply] at hwi
    simp only [d, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp [hs_ne]
    rw [hsc_c]
    linear_combination (b0 : ℂ) * hwi
  have hv_pq : v = (((-c0 : ℝ) / s : ℝ) : ℂ) • w - ((s⁻¹ : ℝ) : ℂ) • d := by
    funext i
    have hwi := congrFun hw_eq i
    simp only [Pi.add_apply, Pi.zero_apply] at hwi
    simp only [d, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp [hs_ne]
    rw [hsc_c]
    linear_combination (c0 : ℂ) * hwi
  -- 5-part identity: SA + SB + SC + W + D = 1
  have h5part : SA + SB + SC + W + D = 1 := by
    have h12 : sub2 A 1 2 + sub2 B 1 2 + sub2 C 1 2 = 1 := by
      ext i j
      have hs12 := congrFun (congrFun h.2.2.2 (![1, 2] i)) (![1, 2] j)
      fin_cases i <;> fin_cases j <;> simpa [sub2, Matrix.one_apply] using hs12
    have hsum_out :
        ((a0 : ℂ)⁻¹ • outer2 w) + ((b0 : ℂ)⁻¹ • outer2 u) + ((c0 : ℂ)⁻¹ • outer2 v) = W + D := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, outer2, W, D,
        hu_pq, hv_pq, hw_pq, hd_pq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        star_add, star_sub, star_mul', Complex.star_def, Complex.conj_ofReal]
      push_cast
      field_simp [ha_ne, hb_ne, hc_ne, hs_ne]
      have h1 : (ra : ℂ) * (ra : ℂ) = (a0 : ℂ) := by rw [← sq, ha_c]
      have h2 : (rb : ℂ) * (rb : ℂ) = (b0 : ℂ) := by rw [← sq, hb_c]
      have h3 : (rc : ℂ) * (rc : ℂ) = (c0 : ℂ) := by rw [← sq, hc_c]
      have h4 : (rs : ℂ) * (rs : ℂ) = (s : ℂ) := by rw [← sq, hs_c]
      ring_nf
      simp only [ha_c, hb_c, hc_c, hs_c, hsc_c, ha0_sub]
      ring
    calc SA + SB + SC + W + D
        = (sub2 A 1 2 + sub2 B 1 2 + sub2 C 1 2) -
          (((a0 : ℂ)⁻¹ • outer2 w) + ((b0 : ℂ)⁻¹ • outer2 u) +
            ((c0 : ℂ)⁻¹ • outer2 v)) + (W + D) := by
            simp only [SA, SB, SC, schur0, hA00, hB00, hC00, w, u, v]; abel
      _ = 1 - (W + D) + (W + D) := by rw [h12, hsum_out]
      _ = 1 := sub_add_cancel _ _
  set P := SA + W
  set X := SB + D
  set M := SC + W + D
  have hM : M.PosDef := pd_add_psd (pd_add_psd hSC hW_psd) hD_psd
  let zB : Fin 2 → ℂ := (rc : ℂ) • p + ((ra * rb : ℝ) : ℂ) • q
  set sqB : ℝ := s⁻¹ * (star zB ⬝ᵥ (adj2 SB).mulVec zB).re
  set E6 : ℝ :=
    c0 * ((det2 SA).re + (m2 SA (SB + W + D)).re + Complex.normSq (det2vec p q)) +
    a0 * (m2 SB SC).re
  set Rem_core : ℝ :=
    b0 * (P 1 1 - det2 P).re + c0 * (X 0 0 - det2 X).re +
    (a0 * b0 / s) * (star p ⬝ᵥ (adj2 M).mulVec p).re +
    (a0 * c0 / s) * (star q ⬝ᵥ (adj2 M).mulVec q).re -
    (2 * ra * rb * rc / s) * (star p ⬝ᵥ (adj2 M).mulVec q).re
  have hsqB_nn : 0 ≤ sqB :=
    mul_nonneg (inv_nonneg.mpr (le_of_lt hs))
      (posSemidef_quad_re_nonneg (adj2_posDef hSB).posSemidef zB)
  have hE6_nn : 0 ≤ E6 := by
    have h1 : 0 ≤ (det2 SA).re := posSemidef2_det2_nonneg hSA.posSemidef
    have h2 : 0 ≤ (m2 SA (SB + W + D)).re :=
      m2_nonneg hSA.posSemidef (psd_add (psd_add hSB.posSemidef hW_psd) hD_psd)
    have h3 : 0 ≤ Complex.normSq (det2vec p q) := Complex.normSq_nonneg _
    have h4 : 0 ≤ (m2 SB SC).re := m2_nonneg hSB.posSemidef hSC.posSemidef
    nlinarith
  have hRem_nn : 0 ≤ Rem_core :=
    orbit10_rem_core_nonneg ha0 hb0 hc0 hsum0 hSA hSB hSC p q h5part
  have hC_all :
      (Psi0 C + det2 (sub2 B 0 1) + m2 (sub2 B 0 1) (sub2 C 0 1) + m2 (sub2 B 1 2) (sub2 C 1 2) -
        B.det - 2 * m21 B C - m21 C B) =
      ((s : ℂ)⁻¹ * (star zB ⬝ᵥ (adj2 SB).mulVec zB)) +
      ((c0 : ℂ) * (det2 SA + m2 SA (SB + W + D) + (det2vec p q * star (det2vec p q))) +
        (a0 : ℂ) * m2 SB SC) +
      ((b0 : ℂ) * (P 1 1 - det2 P) + (c0 : ℂ) * (X 0 0 - det2 X) +
        ((a0 * b0 / s : ℝ) : ℂ) * (star p ⬝ᵥ (adj2 M).mulVec p) +
        ((a0 * c0 / s : ℝ) : ℂ) * (star q ⬝ᵥ (adj2 M).mulVec q) -
        ((ra * rb * rc / s : ℝ) : ℂ) *
          (star p ⬝ᵥ (adj2 M).mulVec q + star q ⬝ᵥ (adj2 M).mulVec p)) :=
    (orbit10_block_decomp h p q h5part).trans
      (orbit10_decomp_algebra ha0 hb0 hc0 hsum0 SA SB SC p q u v w d
        hw_pq hd_pq hu_pq hv_pq h5part)
  have hF10_decomp :
      (Psi0 C + det2 (sub2 B 0 1) + m2 (sub2 B 0 1) (sub2 C 0 1) + m2 (sub2 B 1 2) (sub2 C 1 2) -
        B.det - 2 * m21 B C - m21 C B).re = sqB + E6 + Rem_core := by
    have hre := congrArg Complex.re hC_all
    have hsym_pq : (star p ⬝ᵥ (adj2 M).mulVec q + star q ⬝ᵥ (adj2 M).mulVec p).re =
        2 * (star p ⬝ᵥ (adj2 M).mulVec q).re := by
      have hsym : star q ⬝ᵥ (adj2 M).mulVec p = star (star p ⬝ᵥ (adj2 M).mulVec q) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_add, star_mul',
          star_star, herm_off_conj (adj2_isHermitian hM.isHermitian)]
        ring
      rw [hsym, Complex.add_re, Complex.star_def, Complex.conj_re]; ring
    have hns_pq : (det2vec p q * star (det2vec p q)).re = Complex.normSq (det2vec p q) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    rw [hre]
    simp only [sqB, E6, Rem_core, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.inv_re, Complex.inv_im, Complex.normSq_ofReal,
      neg_zero, zero_div, zero_mul, sub_zero, hsym_pq, hns_pq]
    have hinv_s : s / (s * s) = s⁻¹ := by field_simp [ne_of_gt hs]
    rw [hinv_s]
    ring
  rw [hF10_decomp]
  linarith

end Orbit10


end POVM3

end
end

end Papers.marcus_de_oliveira_3eig_povm
