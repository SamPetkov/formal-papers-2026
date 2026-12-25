module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Minimal Quadratic-Momentum Counterexamples to the Two-Dimensional Dixmier Conjecture, Four-Variable Jacobian Conjecture, and Poisson Conjecture with Full Lean 4 Kernel Verification",
Hexagon 2612.01605v1 (2026), https://hexagonmath.org/2612.01605v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/dc2-minimal-quadratic-lean/tree/229390567419b8235d1faf576741d85e2b8f08cc
-/

public import Papers.dc2_minimal_quadratic.TildeTauBridge1

/-!
# Localized Involution `tildeTau` Kronecker Soundness Certificates

Second half of Section 5 of `KroneckerBridge`: involutivity and `FormalQuadOp` invariance via Kronecker evaluation.
-/

namespace Papers.dc2_minimal_quadratic

@[expose] public section

namespace DC2Minimal.PBW

noncomputable section TildeTauBridge

namespace TildeTauData

noncomputable section

private lemma tau_norm_bound_lt_KRON_M :
    100 * (pow2_180 * pow2_180) * (3 ^ 22 * (3 * pow2_477)) < KRON_M := by
  rw [pow2_180_eq, pow2_477_eq, KRON_M_eq]
  have h3_22 : 3 ^ 22 < 2 ^ 35 := by decide
  have h300 : 300 < 2 ^ 9 := by decide
  have hsplit : (2 : ℕ) ^ 1000 = 2 ^ 119 * (2 ^ 9 * 2 ^ 35 * (2 ^ 180 * 2 ^ 180 * 2 ^ 477)) := by
    simp only [← pow_add]
  have hring : ∀ a c : ℕ, 100 * (a * a) * (3 ^ 22 * (3 * c)) = (300 * 3 ^ 22) * (a * a * c) :=
    fun a c => by ring
  rw [hsplit]
  have hpos1 : 0 < 2 ^ 180 * 2 ^ 180 * 2 ^ 477 := by positivity
  calc 100 * (2 ^ 180 * 2 ^ 180) * (3 ^ 22 * (3 * 2 ^ 477))
      = (300 * 3 ^ 22) * (2 ^ 180 * 2 ^ 180 * 2 ^ 477) := hring (2 ^ 180) (2 ^ 477)
    _ < (2 ^ 9 * 2 ^ 35) * (2 ^ 180 * 2 ^ 180 * 2 ^ 477) :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul'' h300 h3_22) hpos1
    _ ≤ 2 ^ 119 * (2 ^ 9 * 2 ^ 35 * (2 ^ 180 * 2 ^ 180 * 2 ^ 477)) :=
        Nat.le_mul_of_pos_left _ (by positivity)

private lemma fixes_slots_zero_of_kron {td : TildeTauData} {op : FormalQuadOp}
    (hb : td.boundOk = true) (hop : op.boundOk = true)
    (hfix : td.checkFixesOp KRON_BX KRON_BQ op = true) :
    let a20 : MvPolynomial (Fin 2) ℤ := bpolyToMv op.c20
    let a11 : MvPolynomial (Fin 2) ℤ := bpolyToMv op.c11
    let a02 : MvPolynomial (Fin 2) ℤ := bpolyToMv op.c02
    let a10 : MvPolynomial (Fin 2) ℤ := bpolyToMv op.c10_0 + bpolyToMv op.c10_1
    let a01 : MvPolynomial (Fin 2) ℤ := bpolyToMv op.c01_0 + bpolyToMv op.c01_1
    let a00 : MvPolynomial (Fin 2) ℤ := bpolyToMv op.c00_0 + bpolyToMv op.c00_1 + bpolyToMv op.c00_2
    let ta20 : MvPolynomial (Fin 2) ℤ := tauShiftBpoly 22 op.c20
    let ta11 : MvPolynomial (Fin 2) ℤ := tauShiftBpoly 22 op.c11
    let ta02 : MvPolynomial (Fin 2) ℤ := tauShiftBpoly 22 op.c02
    let ta10 : MvPolynomial (Fin 2) ℤ := tauShiftBpoly 22 op.c10_0 + tauShiftBpoly 22 op.c10_1
    let ta01 : MvPolynomial (Fin 2) ℤ := tauShiftBpoly 22 op.c01_0 + tauShiftBpoly 22 op.c01_1
    let ta00 : MvPolynomial (Fin 2) ℤ :=
      tauShiftBpoly 22 op.c00_0 + tauShiftBpoly 22 op.c00_1 + tauShiftBpoly 22 op.c00_2
    (ta20 - MvPolynomial.X 0 ^ 22 * a20 = 0) ∧
    (MvPolynomial.C 4 * ta20 - MvPolynomial.X 0 ^ 2 * ta11 - MvPolynomial.X 0 ^ 24 * a11 = 0) ∧
    (MvPolynomial.C 4 * ta20 - MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * ta11) +
      MvPolynomial.X 0 ^ 4 * ta02 - MvPolynomial.X 0 ^ 26 * a02 = 0) ∧
    (-MvPolynomial.C 2 * (td.Ap_mv * ta20) - MvPolynomial.X 0 ^ 2 * (td.Az_mv * ta11) -
      MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 8 * ta10) -
      MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 30 * a10) = 0) ∧
    ((-MvPolynomial.C (4 * td.D_tau) * MvPolynomial.X 0 ^ 7 - MvPolynomial.C 4 * td.Ap_mv) * ta20 +
      (MvPolynomial.X 0 ^ 2 * td.Ap_mv - MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * td.Az_mv)) * ta11 +
      MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 4 * (td.Az_mv * ta02)) -
      MvPolynomial.C (2 * td.D_tau) * (MvPolynomial.X 0 ^ 8 * ta10) +
      MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * ta01) -
      MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 32 * a01) = 0) ∧
    (td.c_tp2_1 * ta20 + td.c_tptz_1 * ta11 + td.c_tz2_1 * ta02 +
      MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 8 * (td.Ap_mv * ta10)) +
      MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * (td.Az_mv * ta01)) +
      MvPolynomial.C (td.D_tau * td.D_tau) * (MvPolynomial.X 0 ^ 16 * ta00) -
      MvPolynomial.C (td.D_tau * td.D_tau) * (MvPolynomial.X 0 ^ 38 * a00) = 0) := by
  -- Extract bounds from hb and hop
  have hb' := hb
  unfold boundOk at hb'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb'
  rcases hb' with ⟨⟨⟨_, hD_le⟩, hAp_b⟩, hAz_b⟩
  have bAp := bpolySlotBoundOk_sound hAp_b
  have bAz := bpolySlotBoundOk_sound hAz_b
  have hop' := hop
  unfold FormalQuadOp.boundOk at hop'
  simp only [Bool.and_eq_true] at hop'
  rcases hop' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h20, h11⟩, h02⟩, h10_0⟩, h01_0⟩, h00_0⟩, h10_1⟩, h01_1⟩, h00_1⟩, h00_2⟩
  have extract_deg_l1 : ∀ {p : BPoly}, bpolySlotBoundOk p 23 pow2_477 = true →
      bpolyMaxQDeg p ≤ 23 ∧ bpolyL1 p ≤ pow2_477 := fun h => by
    unfold bpolySlotBoundOk at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2⟩
  have d20 := extract_deg_l1 h20; have d11 := extract_deg_l1 h11; have d02 := extract_deg_l1 h02
  have d10_0 := extract_deg_l1 h10_0; have d01_0 := extract_deg_l1 h01_0; have d00_0 := extract_deg_l1 h00_0
  have d10_1 := extract_deg_l1 h10_1; have d01_1 := extract_deg_l1 h01_1; have d00_1 := extract_deg_l1 h00_1
  have d00_2 := extract_deg_l1 h00_2
  -- Define the 6 `h=1` slot polynomials and their `T_22` shifts
  dsimp only
  set a20 : MvPolynomial (Fin 2) ℤ := bpolyToMv op.c20
  set a11 : MvPolynomial (Fin 2) ℤ := bpolyToMv op.c11
  set a02 : MvPolynomial (Fin 2) ℤ := bpolyToMv op.c02
  set a10 : MvPolynomial (Fin 2) ℤ := bpolyToMv op.c10_0 + bpolyToMv op.c10_1
  set a01 : MvPolynomial (Fin 2) ℤ := bpolyToMv op.c01_0 + bpolyToMv op.c01_1
  set a00 : MvPolynomial (Fin 2) ℤ := bpolyToMv op.c00_0 + bpolyToMv op.c00_1 + bpolyToMv op.c00_2
  set ta20 : MvPolynomial (Fin 2) ℤ := tauShiftBpoly 22 op.c20
  set ta11 : MvPolynomial (Fin 2) ℤ := tauShiftBpoly 22 op.c11
  set ta02 : MvPolynomial (Fin 2) ℤ := tauShiftBpoly 22 op.c02
  set ta10 : MvPolynomial (Fin 2) ℤ := tauShiftBpoly 22 op.c10_0 + tauShiftBpoly 22 op.c10_1
  set ta01 : MvPolynomial (Fin 2) ℤ := tauShiftBpoly 22 op.c01_0 + tauShiftBpoly 22 op.c01_1
  set ta00 : MvPolynomial (Fin 2) ℤ :=
    tauShiftBpoly 22 op.c00_0 + tauShiftBpoly 22 op.c00_1 + tauShiftBpoly 22 op.c00_2
  -- Uniform `degQ ≤ 22` and `l1 ≤ 3^22 * (3 * pow2_477)` bounds on `a_ij` and `ta_ij`
  set L : ℕ := 3 ^ 22 * (3 * pow2_477)
  have hdeg_bpoly : ∀ {p : BPoly}, bpolyMaxQDeg p ≤ 23 → ∀ m ∈ (bpolyToMv p).support, m 1 ≤ 22 :=
    fun {p} hd => degQ_mono (D₂ := 22) (degQ_bpolyToMv_le_sub_one p) (by omega)
  have hda20 : ∀ m ∈ a20.support, m 1 ≤ 22 := hdeg_bpoly d20.1
  have hda11 : ∀ m ∈ a11.support, m 1 ≤ 22 := hdeg_bpoly d11.1
  have hda02 : ∀ m ∈ a02.support, m 1 ≤ 22 := hdeg_bpoly d02.1
  have hda10 : ∀ m ∈ a10.support, m 1 ≤ 22 := degQ_add_le (hdeg_bpoly d10_0.1) (hdeg_bpoly d10_1.1)
  have hda01 : ∀ m ∈ a01.support, m 1 ≤ 22 := degQ_add_le (hdeg_bpoly d01_0.1) (hdeg_bpoly d01_1.1)
  have hda00 : ∀ m ∈ a00.support, m 1 ≤ 22 :=
    degQ_add_le (degQ_add_le (hdeg_bpoly d00_0.1) (hdeg_bpoly d00_1.1)) (hdeg_bpoly d00_2.1)
  have hdta20 : ∀ m ∈ ta20.support, m 1 ≤ 22 := degQ_tauShiftBpoly_le 22 op.c20
  have hdta11 : ∀ m ∈ ta11.support, m 1 ≤ 22 := degQ_tauShiftBpoly_le 22 op.c11
  have hdta02 : ∀ m ∈ ta02.support, m 1 ≤ 22 := degQ_tauShiftBpoly_le 22 op.c02
  have hdta10 : ∀ m ∈ ta10.support, m 1 ≤ 22 :=
    degQ_add_le (degQ_tauShiftBpoly_le 22 _) (degQ_tauShiftBpoly_le 22 _)
  have hdta01 : ∀ m ∈ ta01.support, m 1 ≤ 22 :=
    degQ_add_le (degQ_tauShiftBpoly_le 22 _) (degQ_tauShiftBpoly_le 22 _)
  have hdta00 : ∀ m ∈ ta00.support, m 1 ≤ 22 :=
    degQ_add_le (degQ_add_le (degQ_tauShiftBpoly_le 22 _) (degQ_tauShiftBpoly_le 22 _))
      (degQ_tauShiftBpoly_le 22 _)
  have hla_bpoly : ∀ {p : BPoly}, bpolyL1 p ≤ pow2_477 → l1Norm (bpolyToMv p) ≤ pow2_477 :=
    fun {p} hl => (l1Norm_bpolyToMv_le p).trans hl
  have hlta_bpoly : ∀ {p : BPoly}, bpolyL1 p ≤ pow2_477 → l1Norm (tauShiftBpoly 22 p) ≤ 3 ^ 22 * pow2_477 :=
    fun {p} hl => (l1Norm_tauShiftBpoly_le 22 p).trans (Nat.mul_le_mul_left _ hl)
  have hL_eq : L = 3 * (3 ^ 22 * pow2_477) := by dsimp only [L]; ring
  have hP_le_tP : pow2_477 ≤ 3 ^ 22 * pow2_477 := Nat.le_mul_of_pos_left _ (by decide : 0 < 3 ^ 22)
  have hla20 : l1Norm a20 ≤ L := by have := hla_bpoly d20.2; dsimp only [a20]; omega
  have hla11 : l1Norm a11 ≤ L := by have := hla_bpoly d11.2; dsimp only [a11]; omega
  have hla02 : l1Norm a02 ≤ L := by have := hla_bpoly d02.2; dsimp only [a02]; omega
  have hla10 : l1Norm a10 ≤ L := by
    have := (l1Norm_add_le _ _).trans (Nat.add_le_add (hla_bpoly d10_0.2) (hla_bpoly d10_1.2))
    dsimp only [a10]; omega
  have hla01 : l1Norm a01 ≤ L := by
    have := (l1Norm_add_le _ _).trans (Nat.add_le_add (hla_bpoly d01_0.2) (hla_bpoly d01_1.2))
    dsimp only [a01]; omega
  have hla00 : l1Norm a00 ≤ L := by
    have h1 := (l1Norm_add_le _ _).trans (Nat.add_le_add (hla_bpoly d00_0.2) (hla_bpoly d00_1.2))
    have h2 := (l1Norm_add_le _ _).trans (Nat.add_le_add h1 (hla_bpoly d00_2.2))
    dsimp only [a00]; omega
  have hlta20 : l1Norm ta20 ≤ L := by have := hlta_bpoly d20.2; dsimp only [ta20]; omega
  have hlta11 : l1Norm ta11 ≤ L := by have := hlta_bpoly d11.2; dsimp only [ta11]; omega
  have hlta02 : l1Norm ta02 ≤ L := by have := hlta_bpoly d02.2; dsimp only [ta02]; omega
  have hlta10 : l1Norm ta10 ≤ L := by
    have := (l1Norm_add_le _ _).trans (Nat.add_le_add (hlta_bpoly d10_0.2) (hlta_bpoly d10_1.2))
    dsimp only [ta10]; omega
  have hlta01 : l1Norm ta01 ≤ L := by
    have := (l1Norm_add_le _ _).trans (Nat.add_le_add (hlta_bpoly d01_0.2) (hlta_bpoly d01_1.2))
    dsimp only [ta01]; omega
  have hlta00 : l1Norm ta00 ≤ L := by
    have h1 := (l1Norm_add_le _ _).trans (Nat.add_le_add (hlta_bpoly d00_0.2) (hlta_bpoly d00_1.2))
    have h2 := (l1Norm_add_le _ _).trans (Nat.add_le_add h1 (hlta_bpoly d00_2.2))
    dsimp only [ta00]; omega
  -- Bounds on `c_tp2_1`, `c_tptz_1`, `c_tz2_1`
  set M1 := pow2_180
  set M2 := pow2_180 * pow2_180
  have h1_le_M1 : 1 ≤ M1 := by dsimp only [M1]; rw [pow2_180_eq]; exact Nat.one_le_pow 180 2 (by decide)
  have h1_le_M2 : 1 ≤ M2 := Nat.mul_le_mul h1_le_M1 h1_le_M1
  have hM1_le_M2 : M1 ≤ M2 := Nat.le_mul_of_pos_left M1 h1_le_M1
  have hL_le_M2L : L ≤ M2 * L := Nat.le_mul_of_pos_left L h1_le_M2
  have hM1L_le_M2L : M1 * L ≤ M2 * L := Nat.mul_le_mul_right L hM1_le_M2
  have hdeg_ctp2 : ∀ m ∈ td.c_tp2_1.support, m 1 ≤ 14 := by
    unfold c_tp2_1
    refine degQ_add_le (degQ_sub_le ?_ ?_) (degQ_mul_le bAp.1 bAp.1)
    · rw [neg_mul]; exact degQ_neg_le (degQ_C_mul_le _ (degQ_sub_le
        (degQ_X0_pow_mul_le 8 (degQ_mono (D₂ := 14) (degQ_mvDeriv_le 0 bAp.1) (by decide)))
        (degQ_C_mul_le _ (degQ_X0_pow_mul_le 7 (degQ_mono (D₂ := 14) bAp.1 (by decide))))))
    · exact degQ_C_mul_le _ (degQ_X0_pow_mul_le 6 (degQ_mono (D₂ := 14) (degQ_mvDeriv_le 1 bAp.1) (by decide)))
  have hdeg_ctptz : ∀ m ∈ td.c_tptz_1.support, m 1 ≤ 14 := by
    unfold c_tptz_1
    refine degQ_add_le (degQ_sub_le ?_ ?_) (degQ_X0_pow_mul_le 2 (degQ_mono (D₂ := 14) (degQ_mul_le bAp.1 bAz.1) (by decide)))
    · rw [neg_mul]; exact degQ_neg_le (degQ_C_mul_le _ (degQ_sub_le
        (degQ_X0_pow_mul_le 10 (degQ_mono (D₂ := 14) (degQ_mvDeriv_le 0 bAz.1) (by decide)))
        (degQ_C_mul_le _ (degQ_X0_pow_mul_le 9 (degQ_mono (D₂ := 14) bAz.1 (by decide))))))
    · exact degQ_C_mul_le _ (degQ_X0_pow_mul_le 8 (degQ_mono (D₂ := 14) (degQ_mvDeriv_le 1 bAz.1) (by decide)))
  have hdeg_ctz2 : ∀ m ∈ td.c_tz2_1.support, m 1 ≤ 14 := by
    unfold c_tz2_1
    refine degQ_add_le (degQ_C_mul_le _ (degQ_X0_pow_mul_le 10 (degQ_mono (D₂ := 14) (degQ_mvDeriv_le 1 bAz.1) (by decide))))
      (degQ_X0_pow_mul_le 4 (degQ_mono (D₂ := 14) (degQ_mul_le bAz.1 bAz.1) (by decide)))
  have hl_ctp2 : l1Norm td.c_tp2_1 ≤ 12 * M2 := by
    unfold c_tp2_1
    have t1 : l1Norm (-MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 8 * mvDeriv 0 td.Ap_mv -
        MvPolynomial.C 8 * (MvPolynomial.X 0 ^ 7 * td.Ap_mv))) ≤ 9 * M2 := by
      rw [neg_mul, l1Norm_neg, l1Norm_C_mul]
      have hs := l1Norm_sub_le (MvPolynomial.X 0 ^ 8 * mvDeriv 0 td.Ap_mv)
        (MvPolynomial.C 8 * (MvPolynomial.X 0 ^ 7 * td.Ap_mv))
      have ha : l1Norm (MvPolynomial.X 0 ^ 8 * mvDeriv 0 td.Ap_mv) ≤ M1 :=
        (l1Norm_X0_pow_mul_le 8 _).trans bAp.2.2.1
      have hb1 : l1Norm (MvPolynomial.C 8 * (MvPolynomial.X 0 ^ 7 * td.Ap_mv)) ≤ 8 * M1 := by
        rw [l1Norm_C_mul]; exact Nat.mul_le_mul_left 8 ((l1Norm_X0_pow_mul_le 7 _).trans bAp.2.1)
      have hsub : l1Norm (MvPolynomial.X 0 ^ 8 * mvDeriv 0 td.Ap_mv -
          MvPolynomial.C 8 * (MvPolynomial.X 0 ^ 7 * td.Ap_mv)) ≤ 9 * M1 := by omega
      calc td.D_tau.natAbs * l1Norm _ ≤ M1 * (9 * M1) := Nat.mul_le_mul hD_le hsub
        _ = 9 * M2 := by dsimp only [M2]; ring
    have t2 : l1Norm (MvPolynomial.C (2 * td.D_tau) * (MvPolynomial.X 0 ^ 6 * mvDeriv 1 td.Ap_mv)) ≤ 2 * M2 := by
      rw [l1Norm_C_mul, Int.natAbs_mul]
      have h2D : (2 : ℤ).natAbs * td.D_tau.natAbs ≤ 2 * M1 := Nat.mul_le_mul_left 2 hD_le
      have hq := (l1Norm_X0_pow_mul_le 6 _).trans bAp.2.2.2.1
      calc (2 : ℤ).natAbs * td.D_tau.natAbs * l1Norm _ ≤ (2 * M1) * M1 := Nat.mul_le_mul h2D hq
        _ = 2 * M2 := by dsimp only [M2]; ring
    have t3 : l1Norm (td.Ap_mv * td.Ap_mv) ≤ M2 := (l1Norm_mul_le _ _).trans (Nat.mul_le_mul bAp.2.1 bAp.2.1)
    have h1 := l1Norm_sub_le (-MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 8 * mvDeriv 0 td.Ap_mv -
      MvPolynomial.C 8 * (MvPolynomial.X 0 ^ 7 * td.Ap_mv)))
      (MvPolynomial.C (2 * td.D_tau) * (MvPolynomial.X 0 ^ 6 * mvDeriv 1 td.Ap_mv))
    have h2 := l1Norm_add_le (-MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 8 * mvDeriv 0 td.Ap_mv -
      MvPolynomial.C 8 * (MvPolynomial.X 0 ^ 7 * td.Ap_mv)) -
      MvPolynomial.C (2 * td.D_tau) * (MvPolynomial.X 0 ^ 6 * mvDeriv 1 td.Ap_mv)) (td.Ap_mv * td.Ap_mv)
    omega
  have hl_ctptz : l1Norm td.c_tptz_1 ≤ 10 * M2 := by
    unfold c_tptz_1
    have t1 : l1Norm (-MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * mvDeriv 0 td.Az_mv -
        MvPolynomial.C 6 * (MvPolynomial.X 0 ^ 9 * td.Az_mv))) ≤ 7 * M2 := by
      rw [neg_mul, l1Norm_neg, l1Norm_C_mul]
      have hs := l1Norm_sub_le (MvPolynomial.X 0 ^ 10 * mvDeriv 0 td.Az_mv)
        (MvPolynomial.C 6 * (MvPolynomial.X 0 ^ 9 * td.Az_mv))
      have ha : l1Norm (MvPolynomial.X 0 ^ 10 * mvDeriv 0 td.Az_mv) ≤ M1 :=
        (l1Norm_X0_pow_mul_le 10 _).trans bAz.2.2.1
      have hb1 : l1Norm (MvPolynomial.C 6 * (MvPolynomial.X 0 ^ 9 * td.Az_mv)) ≤ 6 * M1 := by
        rw [l1Norm_C_mul]; exact Nat.mul_le_mul_left 6 ((l1Norm_X0_pow_mul_le 9 _).trans bAz.2.1)
      have hsub : l1Norm (MvPolynomial.X 0 ^ 10 * mvDeriv 0 td.Az_mv -
          MvPolynomial.C 6 * (MvPolynomial.X 0 ^ 9 * td.Az_mv)) ≤ 7 * M1 := by omega
      calc td.D_tau.natAbs * l1Norm _ ≤ M1 * (7 * M1) := Nat.mul_le_mul hD_le hsub
        _ = 7 * M2 := by dsimp only [M2]; ring
    have t2 : l1Norm (MvPolynomial.C (2 * td.D_tau) * (MvPolynomial.X 0 ^ 8 * mvDeriv 1 td.Az_mv)) ≤ 2 * M2 := by
      rw [l1Norm_C_mul, Int.natAbs_mul]
      have h2D : (2 : ℤ).natAbs * td.D_tau.natAbs ≤ 2 * M1 := Nat.mul_le_mul_left 2 hD_le
      have hq := (l1Norm_X0_pow_mul_le 8 _).trans bAz.2.2.2.1
      calc (2 : ℤ).natAbs * td.D_tau.natAbs * l1Norm _ ≤ (2 * M1) * M1 := Nat.mul_le_mul h2D hq
        _ = 2 * M2 := by dsimp only [M2]; ring
    have t3 : l1Norm (MvPolynomial.X 0 ^ 2 * (td.Ap_mv * td.Az_mv)) ≤ M2 :=
      (l1Norm_X0_pow_mul_le 2 _).trans ((l1Norm_mul_le _ _).trans (Nat.mul_le_mul bAp.2.1 bAz.2.1))
    have h1 := l1Norm_sub_le (-MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * mvDeriv 0 td.Az_mv -
      MvPolynomial.C 6 * (MvPolynomial.X 0 ^ 9 * td.Az_mv)))
      (MvPolynomial.C (2 * td.D_tau) * (MvPolynomial.X 0 ^ 8 * mvDeriv 1 td.Az_mv))
    have h2 := l1Norm_add_le (-MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * mvDeriv 0 td.Az_mv -
      MvPolynomial.C 6 * (MvPolynomial.X 0 ^ 9 * td.Az_mv)) -
      MvPolynomial.C (2 * td.D_tau) * (MvPolynomial.X 0 ^ 8 * mvDeriv 1 td.Az_mv))
      (MvPolynomial.X 0 ^ 2 * (td.Ap_mv * td.Az_mv))
    omega
  have hl_ctz2 : l1Norm td.c_tz2_1 ≤ 2 * M2 := by
    unfold c_tz2_1
    have t1 : l1Norm (MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * mvDeriv 1 td.Az_mv)) ≤ M2 := by
      rw [l1Norm_C_mul]; exact Nat.mul_le_mul hD_le ((l1Norm_X0_pow_mul_le 10 _).trans bAz.2.2.2.1)
    have t2 : l1Norm (MvPolynomial.X 0 ^ 4 * (td.Az_mv * td.Az_mv)) ≤ M2 :=
      (l1Norm_X0_pow_mul_le 4 _).trans ((l1Norm_mul_le _ _).trans (Nat.mul_le_mul bAz.2.1 bAz.2.1))
    have h1 := l1Norm_add_le (MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * mvDeriv 1 td.Az_mv))
      (MvPolynomial.X 0 ^ 4 * (td.Az_mv * td.Az_mv))
    omega
  -- Define the 6 cleared invariance slot polynomials in `MvPolynomial (Fin 2) ℤ`
  set s20 : MvPolynomial (Fin 2) ℤ := ta20 - MvPolynomial.X 0 ^ 22 * a20
  set s11 : MvPolynomial (Fin 2) ℤ :=
    MvPolynomial.C 4 * ta20 - MvPolynomial.X 0 ^ 2 * ta11 - MvPolynomial.X 0 ^ 24 * a11
  set s02 : MvPolynomial (Fin 2) ℤ :=
    MvPolynomial.C 4 * ta20 - MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * ta11) +
    MvPolynomial.X 0 ^ 4 * ta02 - MvPolynomial.X 0 ^ 26 * a02
  set s10 : MvPolynomial (Fin 2) ℤ :=
    -MvPolynomial.C 2 * (td.Ap_mv * ta20) - MvPolynomial.X 0 ^ 2 * (td.Az_mv * ta11) -
    MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 8 * ta10) -
    MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 30 * a10)
  set s01 : MvPolynomial (Fin 2) ℤ :=
    (-MvPolynomial.C (4 * td.D_tau) * MvPolynomial.X 0 ^ 7 - MvPolynomial.C 4 * td.Ap_mv) * ta20 +
    (MvPolynomial.X 0 ^ 2 * td.Ap_mv - MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * td.Az_mv)) * ta11 +
    MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 4 * (td.Az_mv * ta02)) -
    MvPolynomial.C (2 * td.D_tau) * (MvPolynomial.X 0 ^ 8 * ta10) +
    MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * ta01) -
    MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 32 * a01)
  set s00 : MvPolynomial (Fin 2) ℤ :=
    td.c_tp2_1 * ta20 + td.c_tptz_1 * ta11 + td.c_tz2_1 * ta02 +
    MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 8 * (td.Ap_mv * ta10)) +
    MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * (td.Az_mv * ta01)) +
    MvPolynomial.C (td.D_tau * td.D_tau) * (MvPolynomial.X 0 ^ 16 * ta00) -
    MvPolynomial.C (td.D_tau * td.D_tau) * (MvPolynomial.X 0 ^ 38 * a00)
  -- Unpack computable Kronecker checks `hfix`
  unfold checkFixesOp at hfix
  simp only [Bool.and_eq_true, beq_iff_eq] at hfix
  rcases hfix with ⟨⟨⟨⟨⟨e20, e11⟩, e02⟩, e10⟩, e01⟩, e00⟩
  have hM2L : 100 * (M2 * L) < KRON_M := by
    rw [← Nat.mul_assoc]; exact tau_norm_bound_lt_KRON_M
  -- Helper: evaluate `a_ij` and `ta_ij` at `(KRON_BX, KRON_BQ)`
  have hev_a20 : MvPolynomial.eval ![KRON_BX, KRON_BQ] a20 = bpolyEval KRON_BX KRON_BQ op.c20 :=
    (bpolyEval_eq_eval _ _ _).symm
  have hev_a11 : MvPolynomial.eval ![KRON_BX, KRON_BQ] a11 = bpolyEval KRON_BX KRON_BQ op.c11 :=
    (bpolyEval_eq_eval _ _ _).symm
  have hev_a02 : MvPolynomial.eval ![KRON_BX, KRON_BQ] a02 = bpolyEval KRON_BX KRON_BQ op.c02 :=
    (bpolyEval_eq_eval _ _ _).symm
  have hev_a10 : MvPolynomial.eval ![KRON_BX, KRON_BQ] a10 =
      bpolyEval KRON_BX KRON_BQ op.c10_0 + bpolyEval KRON_BX KRON_BQ op.c10_1 := by
    simp only [a10, map_add, bpolyEval_eq_eval]
  have hev_a01 : MvPolynomial.eval ![KRON_BX, KRON_BQ] a01 =
      bpolyEval KRON_BX KRON_BQ op.c01_0 + bpolyEval KRON_BX KRON_BQ op.c01_1 := by
    simp only [a01, map_add, bpolyEval_eq_eval]
  have hev_a00 : MvPolynomial.eval ![KRON_BX, KRON_BQ] a00 =
      bpolyEval KRON_BX KRON_BQ op.c00_0 + bpolyEval KRON_BX KRON_BQ op.c00_1 +
      bpolyEval KRON_BX KRON_BQ op.c00_2 := by
    simp only [a00, map_add, bpolyEval_eq_eval]
  have hev_ta20 : MvPolynomial.eval ![KRON_BX, KRON_BQ] ta20 = bpolyEvalT 22 KRON_BX KRON_BQ op.c20 :=
    (bpolyEvalT_eq_eval 22 _ _ _ d20.1).symm
  have hev_ta11 : MvPolynomial.eval ![KRON_BX, KRON_BQ] ta11 = bpolyEvalT 22 KRON_BX KRON_BQ op.c11 :=
    (bpolyEvalT_eq_eval 22 _ _ _ d11.1).symm
  have hev_ta02 : MvPolynomial.eval ![KRON_BX, KRON_BQ] ta02 = bpolyEvalT 22 KRON_BX KRON_BQ op.c02 :=
    (bpolyEvalT_eq_eval 22 _ _ _ d02.1).symm
  have hev_ta10 : MvPolynomial.eval ![KRON_BX, KRON_BQ] ta10 =
      bpolyEvalT 22 KRON_BX KRON_BQ op.c10_0 + bpolyEvalT 22 KRON_BX KRON_BQ op.c10_1 := by
    simp only [ta10, map_add, bpolyEvalT_eq_eval 22 _ _ _ d10_0.1, bpolyEvalT_eq_eval 22 _ _ _ d10_1.1]
  have hev_ta01 : MvPolynomial.eval ![KRON_BX, KRON_BQ] ta01 =
      bpolyEvalT 22 KRON_BX KRON_BQ op.c01_0 + bpolyEvalT 22 KRON_BX KRON_BQ op.c01_1 := by
    simp only [ta01, map_add, bpolyEvalT_eq_eval 22 _ _ _ d01_0.1, bpolyEvalT_eq_eval 22 _ _ _ d01_1.1]
  have hev_ta00 : MvPolynomial.eval ![KRON_BX, KRON_BQ] ta00 =
      bpolyEvalT 22 KRON_BX KRON_BQ op.c00_0 + bpolyEvalT 22 KRON_BX KRON_BQ op.c00_1 +
      bpolyEvalT 22 KRON_BX KRON_BQ op.c00_2 := by
    simp only [ta00, map_add, bpolyEvalT_eq_eval 22 _ _ _ d00_0.1,
               bpolyEvalT_eq_eval 22 _ _ _ d00_1.1, bpolyEvalT_eq_eval 22 _ _ _ d00_2.1]
  have hev_Ap : MvPolynomial.eval ![KRON_BX, KRON_BQ] td.Ap_mv = bpolyEval KRON_BX KRON_BQ td.Ap_bp :=
    (bpolyEval_eq_eval _ _ _).symm
  have hev_Az : MvPolynomial.eval ![KRON_BX, KRON_BQ] td.Az_mv = bpolyEval KRON_BX KRON_BQ td.Az_bp :=
    (bpolyEval_eq_eval _ _ _).symm
  have hev_Apx : MvPolynomial.eval ![KRON_BX, KRON_BQ] (mvDeriv 0 td.Ap_mv) =
      bpolyEval KRON_BX KRON_BQ (bpolyDx td.Ap_bp) := by
    rw [bpolyEval_eq_eval, bpolyToMv_dx]; rfl
  have hev_Apq : MvPolynomial.eval ![KRON_BX, KRON_BQ] (mvDeriv 1 td.Ap_mv) =
      bpolyEval KRON_BX KRON_BQ (bpolyDq td.Ap_bp) := by
    rw [bpolyEval_eq_eval, bpolyToMv_dq]; rfl
  have hev_Azx : MvPolynomial.eval ![KRON_BX, KRON_BQ] (mvDeriv 0 td.Az_mv) =
      bpolyEval KRON_BX KRON_BQ (bpolyDx td.Az_bp) := by
    rw [bpolyEval_eq_eval, bpolyToMv_dx]; rfl
  have hev_Azq : MvPolynomial.eval ![KRON_BX, KRON_BQ] (mvDeriv 1 td.Az_mv) =
      bpolyEval KRON_BX KRON_BQ (bpolyDq td.Az_bp) := by
    rw [bpolyEval_eq_eval, bpolyToMv_dq]; rfl
  -- Prove all 6 slot polynomials vanish identically in `MvPolynomial (Fin 2) ℤ`!
  have hs20 : s20 = 0 := by
    apply mvPoly2_eq_zero_of_kron s20
    · exact degQ_sub_le (degQ_mono (D₂ := KRON_DQ) hdta20 (by decide))
        (degQ_X0_pow_mul_le 22 (degQ_mono (D₂ := KRON_DQ) hda20 (by decide)))
    · have := l1Norm_sub_le ta20 (MvPolynomial.X 0 ^ 22 * a20)
      have := (l1Norm_X0_pow_mul_le 22 a20).trans hla20
      dsimp only [s20]; omega
    · simp only [s20, map_sub, map_mul, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero,
                 hev_ta20, hev_a20]
      rw [← e20]; ring
  have hs11 : s11 = 0 := by
    apply mvPoly2_eq_zero_of_kron s11
    · exact degQ_sub_le (degQ_sub_le (degQ_C_mul_le _ (degQ_mono (D₂ := KRON_DQ) hdta20 (by decide)))
        (degQ_X0_pow_mul_le 2 (degQ_mono (D₂ := KRON_DQ) hdta11 (by decide))))
        (degQ_X0_pow_mul_le 24 (degQ_mono (D₂ := KRON_DQ) hda11 (by decide)))
    · have t1 : l1Norm (MvPolynomial.C 4 * ta20) ≤ 4 * L := by
        rw [l1Norm_C_mul]; exact Nat.mul_le_mul_left 4 hlta20
      have t2 := (l1Norm_X0_pow_mul_le 2 ta11).trans hlta11
      have t3 := (l1Norm_X0_pow_mul_le 24 a11).trans hla11
      have h1 := l1Norm_sub_le (MvPolynomial.C 4 * ta20) (MvPolynomial.X 0 ^ 2 * ta11)
      have h2 := l1Norm_sub_le (MvPolynomial.C 4 * ta20 - MvPolynomial.X 0 ^ 2 * ta11)
        (MvPolynomial.X 0 ^ 24 * a11)
      dsimp only [s11]; omega
    · simp only [s11, map_sub, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
                 Matrix.cons_val_zero, hev_ta20, hev_ta11, hev_a11]
      rw [← e11]; ring
  have hs02 : s02 = 0 := by
    apply mvPoly2_eq_zero_of_kron s02
    · exact degQ_sub_le (degQ_add_le (degQ_sub_le (degQ_C_mul_le _ (degQ_mono (D₂ := KRON_DQ) hdta20 (by decide)))
        (degQ_C_mul_le _ (degQ_X0_pow_mul_le 2 (degQ_mono (D₂ := KRON_DQ) hdta11 (by decide)))))
        (degQ_X0_pow_mul_le 4 (degQ_mono (D₂ := KRON_DQ) hdta02 (by decide))))
        (degQ_X0_pow_mul_le 26 (degQ_mono (D₂ := KRON_DQ) hda02 (by decide)))
    · have t1 : l1Norm (MvPolynomial.C 4 * ta20) ≤ 4 * L := by
        rw [l1Norm_C_mul]; exact Nat.mul_le_mul_left 4 hlta20
      have t2 : l1Norm (MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * ta11)) ≤ 2 * L := by
        rw [l1Norm_C_mul]; exact Nat.mul_le_mul_left 2 ((l1Norm_X0_pow_mul_le 2 _).trans hlta11)
      have t3 := (l1Norm_X0_pow_mul_le 4 ta02).trans hlta02
      have t4 := (l1Norm_X0_pow_mul_le 26 a02).trans hla02
      have h1 := l1Norm_sub_le (MvPolynomial.C 4 * ta20) (MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * ta11))
      have h2 := l1Norm_add_le (MvPolynomial.C 4 * ta20 - MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * ta11))
        (MvPolynomial.X 0 ^ 4 * ta02)
      have h3 := l1Norm_sub_le (MvPolynomial.C 4 * ta20 - MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * ta11) +
        MvPolynomial.X 0 ^ 4 * ta02) (MvPolynomial.X 0 ^ 26 * a02)
      dsimp only [s02]; omega
    · simp only [s02, map_sub, map_add, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
                 Matrix.cons_val_zero, hev_ta20, hev_ta11, hev_ta02, hev_a02]
      rw [← e02]; ring
  have hs10 : s10 = 0 := by
    apply mvPoly2_eq_zero_of_kron s10
    · refine degQ_sub_le (degQ_sub_le (degQ_sub_le ?_ ?_) ?_) ?_
      · rw [neg_mul]; exact degQ_neg_le (degQ_C_mul_le _ (degQ_mono (D₂ := KRON_DQ) (degQ_mul_le bAp.1 hdta20) (by decide)))
      · exact degQ_X0_pow_mul_le 2 (degQ_mono (D₂ := KRON_DQ) (degQ_mul_le bAz.1 hdta11) (by decide))
      · exact degQ_C_mul_le _ (degQ_X0_pow_mul_le 8 (degQ_mono (D₂ := KRON_DQ) hdta10 (by decide)))
      · exact degQ_C_mul_le _ (degQ_X0_pow_mul_le 30 (degQ_mono (D₂ := KRON_DQ) hda10 (by decide)))
    · have t1 : l1Norm (-MvPolynomial.C 2 * (td.Ap_mv * ta20)) ≤ 2 * (M1 * L) := by
        rw [neg_mul, l1Norm_neg, l1Norm_C_mul]
        exact Nat.mul_le_mul_left 2 ((l1Norm_mul_le _ _).trans (Nat.mul_le_mul bAp.2.1 hlta20))
      have t2 : l1Norm (MvPolynomial.X 0 ^ 2 * (td.Az_mv * ta11)) ≤ M1 * L :=
        (l1Norm_X0_pow_mul_le 2 _).trans ((l1Norm_mul_le _ _).trans (Nat.mul_le_mul bAz.2.1 hlta11))
      have t3 : l1Norm (MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 8 * ta10)) ≤ M1 * L := by
        rw [l1Norm_C_mul]; exact Nat.mul_le_mul hD_le ((l1Norm_X0_pow_mul_le 8 _).trans hlta10)
      have t4 : l1Norm (MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 30 * a10)) ≤ M1 * L := by
        rw [l1Norm_C_mul]; exact Nat.mul_le_mul hD_le ((l1Norm_X0_pow_mul_le 30 _).trans hla10)
      have h1 := l1Norm_sub_le (-MvPolynomial.C 2 * (td.Ap_mv * ta20)) (MvPolynomial.X 0 ^ 2 * (td.Az_mv * ta11))
      have h2 := l1Norm_sub_le (-MvPolynomial.C 2 * (td.Ap_mv * ta20) - MvPolynomial.X 0 ^ 2 * (td.Az_mv * ta11))
        (MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 8 * ta10))
      have h3 := l1Norm_sub_le (-MvPolynomial.C 2 * (td.Ap_mv * ta20) - MvPolynomial.X 0 ^ 2 * (td.Az_mv * ta11) -
        MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 8 * ta10))
        (MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 30 * a10))
      have hML : 5 * (M1 * L) ≤ 100 * (M2 * L) := by omega
      dsimp only [s10]; omega
    · simp only [s10, map_sub, map_mul, map_neg, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
                 Matrix.cons_val_zero, hev_Ap, hev_Az, hev_ta20, hev_ta11, hev_ta10, hev_a10]
      rw [← e10]; ring
  have hs01 : s01 = 0 := by
    apply mvPoly2_eq_zero_of_kron s01
    · refine degQ_sub_le (degQ_add_le (degQ_sub_le (degQ_add_le (degQ_add_le ?_ ?_) ?_) ?_) ?_) ?_
      · refine degQ_mono (D₂ := KRON_DQ) (degQ_mul_le (degQ_sub_le ?_ (degQ_C_mul_le _ bAp.1)) hdta20) (by decide)
        rw [neg_mul]; exact degQ_neg_le (degQ_C_mul_le _ (by
          have h1 : ∀ m ∈ (MvPolynomial.X (0 : Fin 2) ^ 7 * (1 : MvPolynomial (Fin 2) ℤ)).support, m 1 ≤ 7 :=
            degQ_X0_pow_mul_le 7 (by simp)
          simpa using h1))
      · refine degQ_mono (D₂ := KRON_DQ) (degQ_mul_le (degQ_sub_le (degQ_X0_pow_mul_le 2 bAp.1)
          (degQ_C_mul_le _ (degQ_X0_pow_mul_le 2 (degQ_mono (D₂ := 7) bAz.1 (by decide))))) hdta11) (by decide)
      · exact degQ_C_mul_le _ (degQ_X0_pow_mul_le 4 (degQ_mono (D₂ := KRON_DQ) (degQ_mul_le bAz.1 hdta02) (by decide)))
      · exact degQ_C_mul_le _ (degQ_X0_pow_mul_le 8 (degQ_mono (D₂ := KRON_DQ) hdta10 (by decide)))
      · exact degQ_C_mul_le _ (degQ_X0_pow_mul_le 10 (degQ_mono (D₂ := KRON_DQ) hdta01 (by decide)))
      · exact degQ_C_mul_le _ (degQ_X0_pow_mul_le 32 (degQ_mono (D₂ := KRON_DQ) hda01 (by decide)))
    · have t1 : l1Norm ((-MvPolynomial.C (4 * td.D_tau) * MvPolynomial.X 0 ^ 7 -
          MvPolynomial.C 4 * td.Ap_mv) * ta20) ≤ 8 * (M1 * L) := by
        have hX7 : l1Norm (MvPolynomial.X (0 : Fin 2) ^ 7) ≤ 1 := by
          have h1 : l1Norm (1 : MvPolynomial (Fin 2) ℤ) = 1 := by
            change l1Norm (MvPolynomial.C 1) = 1; rw [l1Norm_C]; rfl
          have := l1Norm_X0_pow_mul_le 7 (1 : MvPolynomial (Fin 2) ℤ)
          rw [mul_one, h1] at this; exact this
        have ha1 : l1Norm (-MvPolynomial.C (4 * td.D_tau) * MvPolynomial.X 0 ^ 7) ≤ 4 * M1 := by
          rw [neg_mul, l1Norm_neg, l1Norm_C_mul, Int.natAbs_mul]
          have : (4 : ℤ).natAbs * td.D_tau.natAbs ≤ 4 * M1 := Nat.mul_le_mul_left 4 hD_le
          exact (Nat.mul_le_mul this hX7).trans (by omega)
        have ha2 : l1Norm (MvPolynomial.C 4 * td.Ap_mv) ≤ 4 * M1 := by
          rw [l1Norm_C_mul]; exact Nat.mul_le_mul_left 4 bAp.2.1
        have hsub : l1Norm (-MvPolynomial.C (4 * td.D_tau) * MvPolynomial.X 0 ^ 7 -
            MvPolynomial.C 4 * td.Ap_mv) ≤ 8 * M1 := by
          have := l1Norm_sub_le (-MvPolynomial.C (4 * td.D_tau) * MvPolynomial.X 0 ^ 7)
            (MvPolynomial.C 4 * td.Ap_mv)
          omega
        calc l1Norm _ ≤ (8 * M1) * L := (l1Norm_mul_le _ _).trans (Nat.mul_le_mul hsub hlta20)
          _ = 8 * (M1 * L) := by ring
      have t2 : l1Norm ((MvPolynomial.X 0 ^ 2 * td.Ap_mv -
          MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * td.Az_mv)) * ta11) ≤ 3 * (M1 * L) := by
        have ha1 := (l1Norm_X0_pow_mul_le 2 td.Ap_mv).trans bAp.2.1
        have ha2 : l1Norm (MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * td.Az_mv)) ≤ 2 * M1 := by
          rw [l1Norm_C_mul]; exact Nat.mul_le_mul_left 2 ((l1Norm_X0_pow_mul_le 2 _).trans bAz.2.1)
        have hsub : l1Norm (MvPolynomial.X 0 ^ 2 * td.Ap_mv -
            MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * td.Az_mv)) ≤ 3 * M1 := by
          have := l1Norm_sub_le (MvPolynomial.X 0 ^ 2 * td.Ap_mv)
            (MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * td.Az_mv))
          omega
        calc l1Norm _ ≤ (3 * M1) * L := (l1Norm_mul_le _ _).trans (Nat.mul_le_mul hsub hlta11)
          _ = 3 * (M1 * L) := by ring
      have t3 : l1Norm (MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 4 * (td.Az_mv * ta02))) ≤ 2 * (M1 * L) := by
        rw [l1Norm_C_mul]
        exact Nat.mul_le_mul_left 2 ((l1Norm_X0_pow_mul_le 4 _).trans
          ((l1Norm_mul_le _ _).trans (Nat.mul_le_mul bAz.2.1 hlta02)))
      have t4 : l1Norm (MvPolynomial.C (2 * td.D_tau) * (MvPolynomial.X 0 ^ 8 * ta10)) ≤ 2 * (M1 * L) := by
        rw [l1Norm_C_mul, Int.natAbs_mul]
        have h2D : (2 : ℤ).natAbs * td.D_tau.natAbs ≤ 2 * M1 := Nat.mul_le_mul_left 2 hD_le
        calc _ ≤ (2 * M1) * L := Nat.mul_le_mul h2D ((l1Norm_X0_pow_mul_le 8 _).trans hlta10)
          _ = 2 * (M1 * L) := by ring
      have t5 : l1Norm (MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * ta01)) ≤ M1 * L := by
        rw [l1Norm_C_mul]; exact Nat.mul_le_mul hD_le ((l1Norm_X0_pow_mul_le 10 _).trans hlta01)
      have t6 : l1Norm (MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 32 * a01)) ≤ M1 * L := by
        rw [l1Norm_C_mul]; exact Nat.mul_le_mul hD_le ((l1Norm_X0_pow_mul_le 32 _).trans hla01)
      have h1 := l1Norm_add_le ((-MvPolynomial.C (4 * td.D_tau) * MvPolynomial.X 0 ^ 7 - MvPolynomial.C 4 * td.Ap_mv) * ta20)
        ((MvPolynomial.X 0 ^ 2 * td.Ap_mv - MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * td.Az_mv)) * ta11)
      have h2 := l1Norm_add_le (((-MvPolynomial.C (4 * td.D_tau) * MvPolynomial.X 0 ^ 7 - MvPolynomial.C 4 * td.Ap_mv) * ta20) +
        ((MvPolynomial.X 0 ^ 2 * td.Ap_mv - MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * td.Az_mv)) * ta11))
        (MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 4 * (td.Az_mv * ta02)))
      have h3 := l1Norm_sub_le (((-MvPolynomial.C (4 * td.D_tau) * MvPolynomial.X 0 ^ 7 - MvPolynomial.C 4 * td.Ap_mv) * ta20) +
        ((MvPolynomial.X 0 ^ 2 * td.Ap_mv - MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * td.Az_mv)) * ta11) +
        MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 4 * (td.Az_mv * ta02)))
        (MvPolynomial.C (2 * td.D_tau) * (MvPolynomial.X 0 ^ 8 * ta10))
      have h4 := l1Norm_add_le (((-MvPolynomial.C (4 * td.D_tau) * MvPolynomial.X 0 ^ 7 - MvPolynomial.C 4 * td.Ap_mv) * ta20) +
        ((MvPolynomial.X 0 ^ 2 * td.Ap_mv - MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * td.Az_mv)) * ta11) +
        MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 4 * (td.Az_mv * ta02)) -
        MvPolynomial.C (2 * td.D_tau) * (MvPolynomial.X 0 ^ 8 * ta10))
        (MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * ta01))
      have h5 := l1Norm_sub_le (((-MvPolynomial.C (4 * td.D_tau) * MvPolynomial.X 0 ^ 7 - MvPolynomial.C 4 * td.Ap_mv) * ta20) +
        ((MvPolynomial.X 0 ^ 2 * td.Ap_mv - MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * td.Az_mv)) * ta11) +
        MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 4 * (td.Az_mv * ta02)) -
        MvPolynomial.C (2 * td.D_tau) * (MvPolynomial.X 0 ^ 8 * ta10) +
        MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * ta01))
        (MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 32 * a01))
      have hML : 17 * (M1 * L) ≤ 100 * (M2 * L) := by omega
      dsimp only [s01]; omega
    · simp only [s01, map_sub, map_add, map_mul, map_neg, map_pow, MvPolynomial.eval_X,
                 MvPolynomial.eval_C, Matrix.cons_val_zero, hev_Ap, hev_Az,
                 hev_ta20, hev_ta11, hev_ta02, hev_ta10, hev_ta01, hev_a01]
      rw [← e01]; ring
  have hs00 : s00 = 0 := by
    apply mvPoly2_eq_zero_of_kron s00
    · refine degQ_sub_le (degQ_add_le (degQ_add_le (degQ_add_le (degQ_add_le (degQ_add_le ?_ ?_) ?_) ?_) ?_) ?_) ?_
      · exact degQ_mono (D₂ := KRON_DQ) (degQ_mul_le hdeg_ctp2 hdta20) (by decide)
      · exact degQ_mono (D₂ := KRON_DQ) (degQ_mul_le hdeg_ctptz hdta11) (by decide)
      · exact degQ_mono (D₂ := KRON_DQ) (degQ_mul_le hdeg_ctz2 hdta02) (by decide)
      · exact degQ_C_mul_le _ (degQ_X0_pow_mul_le 8 (degQ_mono (D₂ := KRON_DQ) (degQ_mul_le bAp.1 hdta10) (by decide)))
      · exact degQ_C_mul_le _ (degQ_X0_pow_mul_le 10 (degQ_mono (D₂ := KRON_DQ) (degQ_mul_le bAz.1 hdta01) (by decide)))
      · exact degQ_C_mul_le _ (degQ_X0_pow_mul_le 16 (degQ_mono (D₂ := KRON_DQ) hdta00 (by decide)))
      · exact degQ_C_mul_le _ (degQ_X0_pow_mul_le 38 (degQ_mono (D₂ := KRON_DQ) hda00 (by decide)))
    · have t1 : l1Norm (td.c_tp2_1 * ta20) ≤ 12 * (M2 * L) := by
        rw [← Nat.mul_assoc]; exact (l1Norm_mul_le _ _).trans (Nat.mul_le_mul hl_ctp2 hlta20)
      have t2 : l1Norm (td.c_tptz_1 * ta11) ≤ 10 * (M2 * L) := by
        rw [← Nat.mul_assoc]; exact (l1Norm_mul_le _ _).trans (Nat.mul_le_mul hl_ctptz hlta11)
      have t3 : l1Norm (td.c_tz2_1 * ta02) ≤ 2 * (M2 * L) := by
        rw [← Nat.mul_assoc]; exact (l1Norm_mul_le _ _).trans (Nat.mul_le_mul hl_ctz2 hlta02)
      have t4 : l1Norm (MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 8 * (td.Ap_mv * ta10))) ≤ M2 * L := by
        rw [l1Norm_C_mul]
        calc td.D_tau.natAbs * l1Norm _ ≤ M1 * (M1 * L) :=
              Nat.mul_le_mul hD_le ((l1Norm_X0_pow_mul_le 8 _).trans
                ((l1Norm_mul_le _ _).trans (Nat.mul_le_mul bAp.2.1 hlta10)))
          _ = M2 * L := by dsimp only [M2]; ring
      have t5 : l1Norm (MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * (td.Az_mv * ta01))) ≤ M2 * L := by
        rw [l1Norm_C_mul]
        calc td.D_tau.natAbs * l1Norm _ ≤ M1 * (M1 * L) :=
              Nat.mul_le_mul hD_le ((l1Norm_X0_pow_mul_le 10 _).trans
                ((l1Norm_mul_le _ _).trans (Nat.mul_le_mul bAz.2.1 hlta01)))
          _ = M2 * L := by dsimp only [M2]; ring
      have hD2 : (td.D_tau * td.D_tau).natAbs ≤ M2 := by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul hD_le hD_le
      have t6 : l1Norm (MvPolynomial.C (td.D_tau * td.D_tau) * (MvPolynomial.X 0 ^ 16 * ta00)) ≤ M2 * L := by
        rw [l1Norm_C_mul]; exact Nat.mul_le_mul hD2 ((l1Norm_X0_pow_mul_le 16 _).trans hlta00)
      have t7 : l1Norm (MvPolynomial.C (td.D_tau * td.D_tau) * (MvPolynomial.X 0 ^ 38 * a00)) ≤ M2 * L := by
        rw [l1Norm_C_mul]; exact Nat.mul_le_mul hD2 ((l1Norm_X0_pow_mul_le 38 _).trans hla00)
      have h1 := l1Norm_add_le (td.c_tp2_1 * ta20) (td.c_tptz_1 * ta11)
      have h2 := l1Norm_add_le (td.c_tp2_1 * ta20 + td.c_tptz_1 * ta11) (td.c_tz2_1 * ta02)
      have h3 := l1Norm_add_le (td.c_tp2_1 * ta20 + td.c_tptz_1 * ta11 + td.c_tz2_1 * ta02)
        (MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 8 * (td.Ap_mv * ta10)))
      have h4 := l1Norm_add_le (td.c_tp2_1 * ta20 + td.c_tptz_1 * ta11 + td.c_tz2_1 * ta02 +
        MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 8 * (td.Ap_mv * ta10)))
        (MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * (td.Az_mv * ta01)))
      have h5 := l1Norm_add_le (td.c_tp2_1 * ta20 + td.c_tptz_1 * ta11 + td.c_tz2_1 * ta02 +
        MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 8 * (td.Ap_mv * ta10)) +
        MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * (td.Az_mv * ta01)))
        (MvPolynomial.C (td.D_tau * td.D_tau) * (MvPolynomial.X 0 ^ 16 * ta00))
      have h6 := l1Norm_sub_le (td.c_tp2_1 * ta20 + td.c_tptz_1 * ta11 + td.c_tz2_1 * ta02 +
        MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 8 * (td.Ap_mv * ta10)) +
        MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * (td.Az_mv * ta01)) +
        MvPolynomial.C (td.D_tau * td.D_tau) * (MvPolynomial.X 0 ^ 16 * ta00))
        (MvPolynomial.C (td.D_tau * td.D_tau) * (MvPolynomial.X 0 ^ 38 * a00))
      dsimp only [s00]; omega
    · simp only [s00, c_tp2_1, c_tptz_1, c_tz2_1, map_sub, map_add, map_mul, map_neg, map_pow,
                 MvPolynomial.eval_X, MvPolynomial.eval_C, Matrix.cons_val_zero,
                 hev_Ap, hev_Az, hev_Apx, hev_Apq, hev_Azx, hev_Azq,
                 hev_ta20, hev_ta11, hev_ta02, hev_ta10, hev_ta01, hev_ta00, hev_a00]
      rw [← e00]; ring
  exact ⟨hs20, hs11, hs02, hs10, hs01, hs00⟩

/-- **Exact Invariance Soundness Theorem:**
    If `td.boundOk = true`, `op.boundOk = true`, `td.checkWeyl = true`, and `td.checkFixesOp = true`,
    then `tildeTau (embedInvX (op.toWeyl_Q D)) = embedInvX (op.toWeyl_Q D)` in `WeylA2InvX ℚ`! -/
theorem fixes_formalQuadOp_of_kron {td : TildeTauData} {op : FormalQuadOp} {D : ℤ}
    (hb : td.boundOk = true) (hop : op.boundOk = true)
    (hw : td.checkWeyl KRON_BX KRON_BQ = true)
    (hfix : td.checkFixesOp KRON_BX KRON_BQ op = true) :
    td.toAlgHom hb hw (WeylA2Param.embedInvX (op.toWeyl_Q D)) =
    WeylA2Param.embedInvX (op.toWeyl_Q D) := by
  have hb' := hb
  unfold boundOk at hb'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb'
  have hD : (td.D_tau : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb'.1.1.1
  have hop' := hop
  unfold FormalQuadOp.boundOk at hop'
  simp only [Bool.and_eq_true] at hop'
  rcases hop' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h20, h11⟩, h02⟩, h10_0⟩, h01_0⟩, h00_0⟩, h10_1⟩, h01_1⟩, h00_1⟩, h00_2⟩
  have extract_deg : ∀ {p : BPoly}, bpolySlotBoundOk p 23 pow2_477 = true → bpolyMaxQDeg p ≤ 23 :=
    fun h => by unfold bpolySlotBoundOk at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1.1.1
  have d20 := extract_deg h20; have d11 := extract_deg h11; have d02 := extract_deg h02
  have d10_0 := extract_deg h10_0; have d01_0 := extract_deg h01_0; have d00_0 := extract_deg h00_0
  have d10_1 := extract_deg h10_1; have d01_1 := extract_deg h01_1; have d00_1 := extract_deg h00_1
  have d00_2 := extract_deg h00_2
  set a20 : MvPolynomial (Fin 2) ℤ := bpolyToMv op.c20
  set a11 : MvPolynomial (Fin 2) ℤ := bpolyToMv op.c11
  set a02 : MvPolynomial (Fin 2) ℤ := bpolyToMv op.c02
  set a10 : MvPolynomial (Fin 2) ℤ := bpolyToMv op.c10_0 + bpolyToMv op.c10_1
  set a01 : MvPolynomial (Fin 2) ℤ := bpolyToMv op.c01_0 + bpolyToMv op.c01_1
  set a00 : MvPolynomial (Fin 2) ℤ := bpolyToMv op.c00_0 + bpolyToMv op.c00_1 + bpolyToMv op.c00_2
  set ta20 : MvPolynomial (Fin 2) ℤ := tauShiftBpoly 22 op.c20
  set ta11 : MvPolynomial (Fin 2) ℤ := tauShiftBpoly 22 op.c11
  set ta02 : MvPolynomial (Fin 2) ℤ := tauShiftBpoly 22 op.c02
  set ta10 : MvPolynomial (Fin 2) ℤ := tauShiftBpoly 22 op.c10_0 + tauShiftBpoly 22 op.c10_1
  set ta01 : MvPolynomial (Fin 2) ℤ := tauShiftBpoly 22 op.c01_0 + tauShiftBpoly 22 op.c01_1
  set ta00 : MvPolynomial (Fin 2) ℤ :=
    tauShiftBpoly 22 op.c00_0 + tauShiftBpoly 22 op.c00_1 + tauShiftBpoly 22 op.c00_2
  set s20 : MvPolynomial (Fin 2) ℤ := ta20 - MvPolynomial.X 0 ^ 22 * a20
  set s11 : MvPolynomial (Fin 2) ℤ :=
    MvPolynomial.C 4 * ta20 - MvPolynomial.X 0 ^ 2 * ta11 - MvPolynomial.X 0 ^ 24 * a11
  set s02 : MvPolynomial (Fin 2) ℤ :=
    MvPolynomial.C 4 * ta20 - MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * ta11) +
    MvPolynomial.X 0 ^ 4 * ta02 - MvPolynomial.X 0 ^ 26 * a02
  set s10 : MvPolynomial (Fin 2) ℤ :=
    -MvPolynomial.C 2 * (td.Ap_mv * ta20) - MvPolynomial.X 0 ^ 2 * (td.Az_mv * ta11) -
    MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 8 * ta10) -
    MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 30 * a10)
  set s01 : MvPolynomial (Fin 2) ℤ :=
    (-MvPolynomial.C (4 * td.D_tau) * MvPolynomial.X 0 ^ 7 - MvPolynomial.C 4 * td.Ap_mv) * ta20 +
    (MvPolynomial.X 0 ^ 2 * td.Ap_mv - MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * td.Az_mv)) * ta11 +
    MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 4 * (td.Az_mv * ta02)) -
    MvPolynomial.C (2 * td.D_tau) * (MvPolynomial.X 0 ^ 8 * ta10) +
    MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * ta01) -
    MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 32 * a01)
  set s00 : MvPolynomial (Fin 2) ℤ :=
    td.c_tp2_1 * ta20 + td.c_tptz_1 * ta11 + td.c_tz2_1 * ta02 +
    MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 8 * (td.Ap_mv * ta10)) +
    MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * (td.Az_mv * ta01)) +
    MvPolynomial.C (td.D_tau * td.D_tau) * (MvPolynomial.X 0 ^ 16 * ta00) -
    MvPolynomial.C (td.D_tau * td.D_tau) * (MvPolynomial.X 0 ^ 38 * a00)
  rcases fixes_slots_zero_of_kron hb hop hfix with ⟨hs20, hs11, hs02, hs10, hs01, hs00⟩
  change s20 = 0 at hs20; change s11 = 0 at hs11; change s02 = 0 at hs02
  change s10 = 0 at hs10; change s01 = 0 at hs01; change s00 = 0 at hs00
  -- Now translate `s20 = s11 = s02 = s10 = s01 = s00 = 0` directly into `τ(embedInvX (op.toWeyl_Q D)) = embedInvX (op.toWeyl_Q D)`!
  set τ := td.toAlgHom hb hw
  -- Express `embedInvX (op.toWeyl_Q D)` cleanly in `WeylA2InvX ℚ`
  have hOp_eq : WeylA2Param.embedInvX (op.toWeyl_Q D) =
      algebraMap ℚ (WeylA2InvX ℚ) ((1 : ℚ) / (D : ℚ)) * (
        mvToWeylInvX_Q a20 * (WeylA2InvXParam.P * WeylA2InvXParam.P) +
        mvToWeylInvX_Q a11 * (WeylA2InvXParam.P * WeylA2InvXParam.Z) +
        mvToWeylInvX_Q a02 * (WeylA2InvXParam.Z * WeylA2InvXParam.Z) +
        mvToWeylInvX_Q a10 * WeylA2InvXParam.P +
        mvToWeylInvX_Q a01 * WeylA2InvXParam.Z +
        mvToWeylInvX_Q a00) := by
    unfold FormalQuadOp.toWeyl_Q
    have hev1 : evalFormalAt (1 : ℚ) (op.toWeylFormal_Q D) =
        algebraMap ℚ (WeylA2 ℚ) ((1 : ℚ) / (D : ℚ)) * castWeylIntToQ 1 ((op.toMv 1).toWeyl 1) :=
      FormalQuadOp.evalFormalAt_toWeylFormal_Q D 1 op
    rw [hev1]
    unfold MvQuadOp.toWeyl FormalQuadOp.toMv
    have hP : (WeylA2Param.embedInvX : WeylA2 ℚ →ₐ[ℚ] WeylA2InvX ℚ) (castWeylIntToQ 1 WeylA2Param.P) =
        WeylA2InvXParam.P := by simp [castWeylIntToQ, WeylA2Param.P, WeylA2InvXParam.P, PolyMonom4.toMonom4]
    have hZ : (WeylA2Param.embedInvX : WeylA2 ℚ →ₐ[ℚ] WeylA2InvX ℚ) (castWeylIntToQ 1 WeylA2Param.Z) =
        WeylA2InvXParam.Z := by simp [castWeylIntToQ, WeylA2Param.Z, WeylA2InvXParam.Z, PolyMonom4.toMonom4]
    have hmv : ∀ f : MvPolynomial (Fin 2) ℤ,
        (WeylA2Param.embedInvX : WeylA2 ℚ →ₐ[ℚ] WeylA2InvX ℚ) (castWeylIntToQ 1 (mvToWeyl 1 f)) =
        mvToWeylInvX_Q f := fun _ => rfl
    rw [map_mul, AlgHom.commutes]
    apply congrArg (algebraMap ℚ (WeylA2InvX ℚ) ((1 : ℚ) / (D : ℚ)) * ·)
    simp only [a20, a11, a02, a10, a01, a00, map_add, map_mul, hP, hZ, hmv, map_one, one_mul]
  rw [hOp_eq, map_mul, AlgHom.commutes]
  apply congrArg (algebraMap ℚ (WeylA2InvX ℚ) ((1 : ℚ) / (D : ℚ)) * ·)
  -- Apply τ to the 6 terms using `toAlgHom_bpolyToMv_inv 22` and `tp_sq_normal`, `tp_mul_tz_normal`, `tz_sq_normal`
  have ht20 : τ (mvToWeylInvX_Q a20) = WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta20 :=
    td.toAlgHom_bpolyToMv_inv hb hw 22 op.c20 d20
  have ht11 : τ (mvToWeylInvX_Q a11) = WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta11 :=
    td.toAlgHom_bpolyToMv_inv hb hw 22 op.c11 d11
  have ht02 : τ (mvToWeylInvX_Q a02) = WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta02 :=
    td.toAlgHom_bpolyToMv_inv hb hw 22 op.c02 d02
  have ht10 : τ (mvToWeylInvX_Q a10) = WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta10 := by
    simp only [a10, ta10, map_add, mul_add]
    rw [td.toAlgHom_bpolyToMv_inv hb hw 22 op.c10_0 d10_0,
        td.toAlgHom_bpolyToMv_inv hb hw 22 op.c10_1 d10_1]
  have ht01 : τ (mvToWeylInvX_Q a01) = WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta01 := by
    simp only [a01, ta01, map_add, mul_add]
    rw [td.toAlgHom_bpolyToMv_inv hb hw 22 op.c01_0 d01_0,
        td.toAlgHom_bpolyToMv_inv hb hw 22 op.c01_1 d01_1]
  have ht00 : τ (mvToWeylInvX_Q a00) = WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta00 := by
    simp only [a00, ta00, map_add, mul_add]
    rw [td.toAlgHom_bpolyToMv_inv hb hw 22 op.c00_0 d00_0,
        td.toAlgHom_bpolyToMv_inv hb hw 22 op.c00_1 d00_1,
        td.toAlgHom_bpolyToMv_inv hb hw 22 op.c00_2 d00_2]
  -- Helper: collect powers of `Xinv` and `mvToWeylInvX_Q` cleanly!
  have hmv_Xinv : ∀ (m n : ℕ) (f g : MvPolynomial (Fin 2) ℤ),
      (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ m * mvToWeylInvX_Q f *
        (WeylA2InvXParam.Xinv ^ n * mvToWeylInvX_Q g) =
      WeylA2InvXParam.Xinv ^ (m + n) * mvToWeylInvX_Q (f * g) := fun m n f g => by
    rw [map_mul, mul_assoc, ← mul_assoc (mvToWeylInvX_Q f), ← Xinv_pow_comm_mvToWeylInvX,
        ← mul_assoc (WeylA2InvXParam.Xinv ^ m), ← mul_assoc (WeylA2InvXParam.Xinv ^ m),
        ← pow_add, mul_assoc]
  have hmv_Xinv_alg : ∀ (m n : ℕ) (c : ℚ) (f g : MvPolynomial (Fin 2) ℤ),
      (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ m * mvToWeylInvX_Q f *
        (algebraMap ℚ _ c * (WeylA2InvXParam.Xinv ^ n * mvToWeylInvX_Q g)) =
      algebraMap ℚ _ c * (WeylA2InvXParam.Xinv ^ (m + n) * mvToWeylInvX_Q (f * g)) := fun m n c f g => by
    rw [mul_alg_mul, hmv_Xinv]
  have hXinv_pow_alg : ∀ (m n : ℕ) (c : ℚ) (f : MvPolynomial (Fin 2) ℤ),
      (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ m * mvToWeylInvX_Q f *
        (algebraMap ℚ _ c * WeylA2InvXParam.Xinv ^ n) =
      algebraMap ℚ _ c * (WeylA2InvXParam.Xinv ^ (m + n) * mvToWeylInvX_Q f) := fun m n c f => by
    have := hmv_Xinv_alg m n c f 1
    simpa using this
  -- Prove each of the 6 PBW slot differences vanishes from `hs20..hs00`!
  have hslot20 : WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta20 = mvToWeylInvX_Q a20 := by
    apply sub_eq_zero.mp
    have h0 : WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q s20 = 0 := by rw [hs20, map_zero, mul_zero]
    rw [← h0]
    simp only [s20, map_sub, map_mul, map_pow, mvToWeylInvX_Q_X0, mul_sub]
    rw [← mul_assoc, Xinv_pow_mul_X_pow, one_mul]
  have hslot11 :
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta20 * (algebraMap ℚ _ 4 * WeylA2InvXParam.Xinv ^ 2) +
      (-(WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta11)) = mvToWeylInvX_Q a11 := by
    apply sub_eq_zero.mp
    have h0 : WeylA2InvXParam.Xinv ^ 24 * mvToWeylInvX_Q s11 = 0 := by rw [hs11, map_zero, mul_zero]
    rw [← h0, hXinv_pow_alg]
    conv_rhs =>
      simp only [s11, map_sub, map_mul, map_pow, mvToWeylInvX_Q_C, mvToWeylInvX_Q_X0, Int.cast_ofNat,
                 mul_sub]
      rw [mul_alg_mul,
          ← mul_assoc (WeylA2InvXParam.Xinv ^ 24), Xinv_pow_mul_X_pow_cancel (by decide),
          ← mul_assoc (WeylA2InvXParam.Xinv ^ 24), Xinv_pow_mul_X_pow, one_mul]
    set u1 := algebraMap ℚ (WeylA2InvX ℚ) 4 * (WeylA2InvXParam.Xinv ^ 24 * mvToWeylInvX_Q ta20)
    set u2 := WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta11
    set u3 := mvToWeylInvX_Q a11
    abel
  have hslot02 :
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta20 * (algebraMap ℚ _ 4 * WeylA2InvXParam.Xinv ^ 4) +
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta11 * (-(algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv ^ 2)) +
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta02 = mvToWeylInvX_Q a02 := by
    apply sub_eq_zero.mp
    have h0 : WeylA2InvXParam.Xinv ^ 26 * mvToWeylInvX_Q s02 = 0 := by rw [hs02, map_zero, mul_zero]
    rw [← h0, mul_neg, hXinv_pow_alg, hXinv_pow_alg]
    conv_rhs =>
      simp only [s02, map_sub, map_add, map_mul, map_pow, mvToWeylInvX_Q_C, mvToWeylInvX_Q_X0,
                 Int.cast_ofNat, mul_sub, mul_add]
      rw [mul_alg_mul,
          Xinv_pow_mul_alg_X_pow 26 2 (by decide),
          ← mul_assoc (WeylA2InvXParam.Xinv ^ 26), Xinv_pow_mul_X_pow_cancel (by decide),
          ← mul_assoc (WeylA2InvXParam.Xinv ^ 26), Xinv_pow_mul_X_pow, one_mul]
    set u1 := algebraMap ℚ (WeylA2InvX ℚ) 4 * (WeylA2InvXParam.Xinv ^ 26 * mvToWeylInvX_Q ta20)
    set u2 := algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 24 * mvToWeylInvX_Q ta11)
    set u3 := WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta02
    set u4 := mvToWeylInvX_Q a02
    abel
  have hslot10 :
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta20 * (-(algebraMap ℚ _ 2 * td.Ap_el)) +
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta11 * (-td.Az_el) +
      (-(WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta10)) = mvToWeylInvX_Q a10 := by
    apply sub_eq_zero.mp
    have h0 : td.invD * (WeylA2InvXParam.Xinv ^ 30 * mvToWeylInvX_Q s10) = 0 := by
      rw [hs10, map_zero, mul_zero, mul_zero]
    rw [← h0]
    have h1 : WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta20 * (-(algebraMap ℚ _ 2 * td.Ap_el)) =
        -(td.invD * (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 30 * (mvToWeylInvX_Q td.Ap_mv * mvToWeylInvX_Q ta20)))) := by
      unfold Ap_el
      rw [mul_neg, mul_invD_mul, mul_invD_mul, hmv_Xinv_alg, mul_comm ta20, map_mul]
    have h2 : WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta11 * (-td.Az_el) =
        -(td.invD * (WeylA2InvXParam.Xinv ^ 28 * (mvToWeylInvX_Q td.Az_mv * mvToWeylInvX_Q ta11))) := by
      unfold Az_el
      rw [mul_neg, mul_invD_mul, hmv_Xinv, mul_comm ta11, map_mul]
    rw [h1, h2]
    have hD_l : ∀ u : WeylA2InvX ℚ,
        td.invD * (algebraMap ℚ (WeylA2InvX ℚ) (td.D_tau : ℚ) * u) = u := fun u => by
      rw [← mul_assoc, invD_mul_D td hD, one_mul]
    conv_rhs =>
      simp only [s10, map_sub, map_mul, map_neg, map_pow, mvToWeylInvX_Q_C, mvToWeylInvX_Q_X0,
                 Int.cast_ofNat, neg_mul, mul_sub, mul_neg]
      rw [mul_alg_mul (c := 2),
          ← mul_assoc (WeylA2InvXParam.Xinv ^ 30) (WeylA2InvXParam.X ^ 2), Xinv_pow_mul_X_pow_cancel (by decide),
          Xinv_pow_mul_alg_X_pow 30 8 (by decide), Xinv_pow_mul_alg_X_pow 30 30 (by decide),
          pow_zero, one_mul]
      simp only [hD_l]
    set u1 := td.invD * (algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 30 * (mvToWeylInvX_Q td.Ap_mv * mvToWeylInvX_Q ta20)))
    set u2 := td.invD * (WeylA2InvXParam.Xinv ^ 28 * (mvToWeylInvX_Q td.Az_mv * mvToWeylInvX_Q ta11))
    set u3 := WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta10
    set u4 := mvToWeylInvX_Q a10
    abel
  have hslot01 :
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta20 *
        (-(algebraMap ℚ _ 4 * WeylA2InvXParam.Xinv ^ 3) -
          algebraMap ℚ _ 4 * (WeylA2InvXParam.Xinv ^ 2 * td.Ap_el)) +
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta11 *
        (td.Ap_el - algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * td.Az_el)) +
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta02 * (algebraMap ℚ _ 2 * td.Az_el) +
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta10 * (-(algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv ^ 2)) +
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta01 = mvToWeylInvX_Q a01 := by
    apply sub_eq_zero.mp
    have h0 : td.invD * (WeylA2InvXParam.Xinv ^ 32 * mvToWeylInvX_Q s01) = 0 := by
      rw [hs01, map_zero, mul_zero, mul_zero]
    rw [← h0]
    have hp1 : WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta20 *
        (algebraMap ℚ _ 4 * (WeylA2InvXParam.Xinv ^ 2 * td.Ap_el)) =
        td.invD * (algebraMap ℚ _ 4 * (WeylA2InvXParam.Xinv ^ 32 * (mvToWeylInvX_Q td.Ap_mv * mvToWeylInvX_Q ta20))) := by
      unfold Ap_el
      rw [mul_invD_mul, mul_invD_mul, mul_invD_mul]
      apply congrArg (td.invD * ·)
      rw [← mul_assoc (WeylA2InvXParam.Xinv ^ 2), ← pow_add, hmv_Xinv_alg, mul_comm ta20, map_mul]
    have hp2 : WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta11 * td.Ap_el =
        td.invD * (WeylA2InvXParam.Xinv ^ 30 * (mvToWeylInvX_Q td.Ap_mv * mvToWeylInvX_Q ta11)) := by
      unfold Ap_el
      rw [mul_invD_mul, hmv_Xinv, mul_comm ta11, map_mul]
    have hp3 : WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta11 *
        (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * td.Az_el)) =
        td.invD * (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 30 * (mvToWeylInvX_Q td.Az_mv * mvToWeylInvX_Q ta11))) := by
      unfold Az_el
      rw [mul_invD_mul, mul_invD_mul, mul_invD_mul]
      apply congrArg (td.invD * ·)
      rw [← mul_assoc (WeylA2InvXParam.Xinv ^ 2), ← pow_add, hmv_Xinv_alg, mul_comm ta11, map_mul]
    have hp4 : WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta02 * (algebraMap ℚ _ 2 * td.Az_el) =
        td.invD * (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 28 * (mvToWeylInvX_Q td.Az_mv * mvToWeylInvX_Q ta02))) := by
      unfold Az_el
      rw [mul_invD_mul, mul_invD_mul, hmv_Xinv_alg, mul_comm ta02, map_mul]
    simp only [mul_sub, mul_neg]
    rw [hXinv_pow_alg, hp1, hp2, hp3, hp4, hXinv_pow_alg]
    -- Expand `s01` cleanly using commutativity in `MvPolynomial (Fin 2) ℤ`
    have hs01_exp : s01 =
        -MvPolynomial.C (4 * td.D_tau) * (MvPolynomial.X 0 ^ 7 * ta20) -
        MvPolynomial.C 4 * (td.Ap_mv * ta20) +
        MvPolynomial.X 0 ^ 2 * (td.Ap_mv * ta11) -
        MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * (td.Az_mv * ta11)) +
        MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 4 * (td.Az_mv * ta02)) -
        MvPolynomial.C (2 * td.D_tau) * (MvPolynomial.X 0 ^ 8 * ta10) +
        MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 10 * ta01) -
        MvPolynomial.C td.D_tau * (MvPolynomial.X 0 ^ 32 * a01) := by
      dsimp only [s01]; ring
    have h4D : td.invD * ((algebraMap ℚ (WeylA2InvX ℚ) 4 * algebraMap ℚ (WeylA2InvX ℚ) (td.D_tau : ℚ)) *
        (WeylA2InvXParam.Xinv ^ 25 * mvToWeylInvX_Q ta20)) =
        algebraMap ℚ _ 4 * (WeylA2InvXParam.Xinv ^ 25 * mvToWeylInvX_Q ta20) := by
      rw [← map_mul, mul_comm (4 : ℚ), map_mul, ← mul_assoc td.invD, ← mul_assoc td.invD, invD_mul_D td hD, one_mul]
    have h2D : td.invD * ((algebraMap ℚ (WeylA2InvX ℚ) 2 * algebraMap ℚ (WeylA2InvX ℚ) (td.D_tau : ℚ)) *
        (WeylA2InvXParam.Xinv ^ 24 * mvToWeylInvX_Q ta10)) =
        algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 24 * mvToWeylInvX_Q ta10) := by
      rw [← map_mul, mul_comm (2 : ℚ), map_mul, ← mul_assoc td.invD, ← mul_assoc td.invD, invD_mul_D td hD, one_mul]
    have hD_l : ∀ u : WeylA2InvX ℚ,
        td.invD * (algebraMap ℚ (WeylA2InvX ℚ) (td.D_tau : ℚ) * u) = u := fun u => by
      rw [← mul_assoc, invD_mul_D td hD, one_mul]
    conv_rhs =>
      rw [hs01_exp]
      simp only [map_sub, map_add, map_mul, map_neg, map_pow, mvToWeylInvX_Q_C, mvToWeylInvX_Q_X0,
                 Int.cast_ofNat, neg_mul, mul_sub, mul_add, mul_neg]
      rw [Xinv_pow_mul_alg2_X_pow 32 7 (by decide),
          mul_alg_mul (c := 4),
          ← mul_assoc (WeylA2InvXParam.Xinv ^ 32) (WeylA2InvXParam.X ^ 2), Xinv_pow_mul_X_pow_cancel (by decide),
          Xinv_pow_mul_alg_X_pow 32 2 (by decide), Xinv_pow_mul_alg_X_pow 32 4 (by decide),
          Xinv_pow_mul_alg2_X_pow 32 8 (by decide), Xinv_pow_mul_alg_X_pow 32 10 (by decide),
          Xinv_pow_mul_alg_X_pow 32 32 (by decide), pow_zero, one_mul, h4D, h2D]
      simp only [hD_l]
    set u1 := algebraMap ℚ (WeylA2InvX ℚ) 4 * (WeylA2InvXParam.Xinv ^ 25 * mvToWeylInvX_Q ta20)
    set u2 := td.invD * (algebraMap ℚ (WeylA2InvX ℚ) 4 * (WeylA2InvXParam.Xinv ^ 32 * (mvToWeylInvX_Q td.Ap_mv * mvToWeylInvX_Q ta20)))
    set u3 := td.invD * (WeylA2InvXParam.Xinv ^ 30 * (mvToWeylInvX_Q td.Ap_mv * mvToWeylInvX_Q ta11))
    set u4 := td.invD * (algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 30 * (mvToWeylInvX_Q td.Az_mv * mvToWeylInvX_Q ta11)))
    set u5 := td.invD * (algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 28 * (mvToWeylInvX_Q td.Az_mv * mvToWeylInvX_Q ta02)))
    set u6 := algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 24 * mvToWeylInvX_Q ta10)
    set u7 := WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta01
    set u8 := mvToWeylInvX_Q a01
    abel
  have hslot00 :
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta20 *
        ((td.invD * td.invD) * (WeylA2InvXParam.Xinv ^ 16 * mvToWeylInvX_Q td.c_tp2_1)) +
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta11 *
        ((td.invD * td.invD) * (WeylA2InvXParam.Xinv ^ 16 * mvToWeylInvX_Q td.c_tptz_1)) +
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta02 *
        ((td.invD * td.invD) * (WeylA2InvXParam.Xinv ^ 16 * mvToWeylInvX_Q td.c_tz2_1)) +
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta10 * td.Ap_el +
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta01 * td.Az_el +
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta00 = mvToWeylInvX_Q a00 := by
    apply sub_eq_zero.mp
    have h0 : (td.invD * td.invD) * (WeylA2InvXParam.Xinv ^ 38 * mvToWeylInvX_Q s00) = 0 := by
      rw [hs00, map_zero, mul_zero, mul_zero]
    rw [← h0]
    have pull_invD2 : ∀ (f g : MvPolynomial (Fin 2) ℤ),
        WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q f *
          ((td.invD * td.invD) * (WeylA2InvXParam.Xinv ^ 16 * mvToWeylInvX_Q g)) =
        (td.invD * td.invD) * (WeylA2InvXParam.Xinv ^ 38 * (mvToWeylInvX_Q g * mvToWeylInvX_Q f)) := fun f g => by
      rw [mul_assoc td.invD td.invD, mul_invD_mul, mul_invD_mul, ← mul_assoc td.invD td.invD,
          hmv_Xinv, mul_comm f g, map_mul]
    have hp4 : WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta10 * td.Ap_el =
        td.invD * (WeylA2InvXParam.Xinv ^ 30 * (mvToWeylInvX_Q td.Ap_mv * mvToWeylInvX_Q ta10)) := by
      unfold Ap_el
      rw [mul_invD_mul, hmv_Xinv, mul_comm ta10, map_mul]
    have hp5 : WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvX_Q ta01 * td.Az_el =
        td.invD * (WeylA2InvXParam.Xinv ^ 28 * (mvToWeylInvX_Q td.Az_mv * mvToWeylInvX_Q ta01)) := by
      unfold Az_el
      rw [mul_invD_mul, hmv_Xinv, mul_comm ta01, map_mul]
    rw [pull_invD2, pull_invD2, pull_invD2, hp4, hp5]
    have hD2_cancel : (td.invD * td.invD) *
        (algebraMap ℚ (WeylA2InvX ℚ) (td.D_tau : ℚ) * algebraMap ℚ (WeylA2InvX ℚ) (td.D_tau : ℚ)) = 1 := by
      rw [← mul_assoc, invD_sq_mul_D td hD, invD_mul_D td hD]
    have hD2_l : ∀ u : WeylA2InvX ℚ,
        (td.invD * td.invD) * (algebraMap ℚ (WeylA2InvX ℚ) (td.D_tau : ℚ) * u) = td.invD * u := fun u => by
      rw [← mul_assoc, invD_sq_mul_D td hD]
    have hD2_c : ∀ u : WeylA2InvX ℚ,
        (td.invD * td.invD) *
          ((algebraMap ℚ (WeylA2InvX ℚ) (td.D_tau : ℚ) * algebraMap ℚ (WeylA2InvX ℚ) (td.D_tau : ℚ)) * u) = u :=
      fun u => by rw [← mul_assoc, hD2_cancel, one_mul]
    conv_rhs =>
      simp only [s00, map_sub, map_add, map_mul, map_pow, mvToWeylInvX_Q_C, mvToWeylInvX_Q_X0,
                 mul_sub, mul_add]
      rw [Xinv_pow_mul_alg_X_pow 38 8 (by decide), Xinv_pow_mul_alg_X_pow 38 10 (by decide),
          Xinv_pow_mul_alg2_X_pow 38 16 (by decide), Xinv_pow_mul_alg2_X_pow 38 38 (by decide),
          pow_zero, one_mul]
      simp only [hD2_l, hD2_c]
  -- Assemble all 6 terms of `τ(...)` using `tp_sq_normal`, `tp_mul_tz_normal`, `tz_sq_normal`, `tp`, `tz`!
  simp only [map_add, map_mul, ht20, ht11, ht02, ht10, ht01, ht00,
             τ, td.toAlgHom_P hb hw, td.toAlgHom_Z hb hw]
  rw [td.tp_sq_normal hD, td.tp_mul_tz_normal hD, td.tz_sq_normal hD]
  have htp_rw : td.tp = -WeylA2InvXParam.P +
      (-(algebraMap ℚ (WeylA2InvX ℚ) 2 * WeylA2InvXParam.Xinv ^ 2)) * WeylA2InvXParam.Z + td.Ap_el := by
    unfold tp
    rw [sub_eq_add_neg, neg_mul, ← mul_assoc]
  rw [htp_rw]
  unfold tz
  rw [← hslot20, ← hslot11, ← hslot02, ← hslot10, ← hslot01, ← hslot00]
  have hassemble : ∀ {R : Type} [Ring R]
      (T20 T11 T02 T10 T01 T00 mPP mPZ mZZ mP mZ k4X2 k4X4 k2X2 k2Ap k2Az kZ20 kZ11 c20 c11 c02 ap az : R),
      T20 * (mPP + k4X2 * mPZ + k4X4 * mZZ + (-k2Ap) * mP + kZ20 * mZ + c20) +
      T11 * (-mPZ + (-k2X2) * mZZ + (-az) * mP + kZ11 * mZ + c11) +
      T02 * (mZZ + k2Az * mZ + c02) +
      T10 * (-mP + (-k2X2) * mZ + ap) +
      T01 * (mZ + az) +
      T00 =
      T20 * mPP +
      (T20 * k4X2 + -T11) * mPZ +
      (T20 * k4X4 + T11 * (-k2X2) + T02) * mZZ +
      (T20 * (-k2Ap) + T11 * (-az) + -T10) * mP +
      (T20 * kZ20 + T11 * kZ11 + T02 * k2Az + T10 * (-k2X2) + T01) * mZ +
      (T20 * c20 + T11 * c11 + T02 * c02 + T10 * ap + T01 * az + T00) := by
    intro R _ T20 T11 T02 T10 T01 T00 mPP mPZ mZZ mP mZ k4X2 k4X4 k2X2 k2Ap k2Az kZ20 kZ11 c20 c11 c02 ap az
    simp only [mul_add, mul_neg, add_mul, neg_mul, mul_assoc]
    abel
  exact hassemble (R := WeylA2InvX ℚ) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end

end TildeTauData

end TildeTauBridge

end DC2Minimal.PBW

end Papers.dc2_minimal_quadratic
