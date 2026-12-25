module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Minimal Quadratic-Momentum Counterexamples to the Two-Dimensional Dixmier
Conjecture, Four-Variable Jacobian Conjecture, and Poisson Conjecture with Full Lean 4 Kernel
Verification",
Hexagon 2612.01605v1 (2026), https://hexagonmath.org/2612.01605v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/dc2-minimal-quadratic-lean/tree/229390567419b8235d1faf576741d85e2b8f08cc
-/

public import Papers.dc2_minimal_quadratic.TildeTauBridge1

/-!
# Localized Involution `tildeTau` Kronecker Soundness Certificates

Second half of Section 5 of `KroneckerBridge`: involutivity and `FormalQuadOp` invariance via
Kronecker evaluation.
-/

namespace Papers.dc2_minimal_quadratic

@[expose] public section

namespace DC2Minimal.PBW

noncomputable section TildeTauBridge

namespace TildeTauData

noncomputable section

private lemma tau_norm_bound_lt_KRON_M :
    100 * (pow2E180 * pow2E180) * (3 ^ 22 * (3 * pow2E477)) < kronM := by
  rw [pow2_180_eq, pow2_477_eq, KRON_M_eq]
  have h3_22 : 3 ^ 22 < 2 ^ 35 := by decide
  have h300 : 300 < 2 ^ 9 := by decide
  have hsplit :
      (2 : ℕ) ^ 1000 = 2 ^ 119 * (2 ^ 9 * 2 ^ 35 * (2 ^ 180 * 2 ^ 180 * 2 ^ 477)) := by
    simp only [← pow_add]
  have hring :
      ∀ a c : ℕ, 100 * (a * a) * (3 ^ 22 * (3 * c)) = (300 * 3 ^ 22) * (a * a * c) :=
    fun a c => by ring
  rw [hsplit]
  have hpos1 : 0 < 2 ^ 180 * 2 ^ 180 * 2 ^ 477 := by positivity
  calc 100 * (2 ^ 180 * 2 ^ 180) * (3 ^ 22 * (3 * 2 ^ 477))
      = (300 * 3 ^ 22) * (2 ^ 180 * 2 ^ 180 * 2 ^ 477) := hring (2 ^ 180) (2 ^ 477)
    _ < (2 ^ 9 * 2 ^ 35) * (2 ^ 180 * 2 ^ 180 * 2 ^ 477) :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul'' h300 h3_22) hpos1
    _ ≤ 2 ^ 119 * (2 ^ 9 * 2 ^ 35 * (2 ^ 180 * 2 ^ 180 * 2 ^ 477)) :=
        Nat.le_mul_of_pos_left _ (by positivity)

private def opA20 (op : FormalQuadOp) : MvPolynomial (Fin 2) ℤ := bpolyToMv op.c20
private def opA11 (op : FormalQuadOp) : MvPolynomial (Fin 2) ℤ := bpolyToMv op.c11
private def opA02 (op : FormalQuadOp) : MvPolynomial (Fin 2) ℤ := bpolyToMv op.c02
private def opA10 (op : FormalQuadOp) : MvPolynomial (Fin 2) ℤ :=
  bpolyToMv op.c10h0 + bpolyToMv op.c10_1
private def opA01 (op : FormalQuadOp) : MvPolynomial (Fin 2) ℤ :=
  bpolyToMv op.c01h0 + bpolyToMv op.c01_1
private def opA00 (op : FormalQuadOp) : MvPolynomial (Fin 2) ℤ :=
  bpolyToMv op.c00h0 + bpolyToMv op.c00_1 + bpolyToMv op.c00_2

private def opTA20 (op : FormalQuadOp) : MvPolynomial (Fin 2) ℤ := tauShiftBpoly 22 op.c20
private def opTA11 (op : FormalQuadOp) : MvPolynomial (Fin 2) ℤ := tauShiftBpoly 22 op.c11
private def opTA02 (op : FormalQuadOp) : MvPolynomial (Fin 2) ℤ := tauShiftBpoly 22 op.c02
private def opTA10 (op : FormalQuadOp) : MvPolynomial (Fin 2) ℤ :=
  tauShiftBpoly 22 op.c10h0 + tauShiftBpoly 22 op.c10_1
private def opTA01 (op : FormalQuadOp) : MvPolynomial (Fin 2) ℤ :=
  tauShiftBpoly 22 op.c01h0 + tauShiftBpoly 22 op.c01_1
private def opTA00 (op : FormalQuadOp) : MvPolynomial (Fin 2) ℤ :=
  tauShiftBpoly 22 op.c00h0 + tauShiftBpoly 22 op.c00_1 + tauShiftBpoly 22 op.c00_2

private def slotS20 (op : FormalQuadOp) : MvPolynomial (Fin 2) ℤ :=
  opTA20 op - MvPolynomial.X 0 ^ 22 * opA20 op

private def slotS11 (op : FormalQuadOp) : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.C 4 * opTA20 op - MvPolynomial.X 0 ^ 2 * opTA11 op -
  MvPolynomial.X 0 ^ 24 * opA11 op

private def slotS02 (op : FormalQuadOp) : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.C 4 * opTA20 op - MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * opTA11 op) +
  MvPolynomial.X 0 ^ 4 * opTA02 op - MvPolynomial.X 0 ^ 26 * opA02 op

private def slotS10 (td : TildeTauData) (op : FormalQuadOp) : MvPolynomial (Fin 2) ℤ :=
  -MvPolynomial.C 2 * (td.apMv * opTA20 op) - MvPolynomial.X 0 ^ 2 * (td.azMv * opTA11 op) -
  MvPolynomial.C td.denomTau * (MvPolynomial.X 0 ^ 8 * opTA10 op) -
  MvPolynomial.C td.denomTau * (MvPolynomial.X 0 ^ 30 * opA10 op)

private def slotS01 (td : TildeTauData) (op : FormalQuadOp) : MvPolynomial (Fin 2) ℤ :=
  (-MvPolynomial.C (4 * td.denomTau) * MvPolynomial.X 0 ^ 7 - MvPolynomial.C 4 * td.apMv) *
    opTA20 op +
  (MvPolynomial.X 0 ^ 2 * td.apMv - MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * td.azMv)) *
    opTA11 op +
  MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 4 * (td.azMv * opTA02 op)) -
  MvPolynomial.C (2 * td.denomTau) * (MvPolynomial.X 0 ^ 8 * opTA10 op) +
  MvPolynomial.C td.denomTau * (MvPolynomial.X 0 ^ 10 * opTA01 op) -
  MvPolynomial.C td.denomTau * (MvPolynomial.X 0 ^ 32 * opA01 op)

private def slotS00 (td : TildeTauData) (op : FormalQuadOp) : MvPolynomial (Fin 2) ℤ :=
  td.c_tp2_1 * opTA20 op + td.c_tptz_1 * opTA11 op + td.c_tz2_1 * opTA02 op +
  MvPolynomial.C td.denomTau * (MvPolynomial.X 0 ^ 8 * (td.apMv * opTA10 op)) +
  MvPolynomial.C td.denomTau * (MvPolynomial.X 0 ^ 10 * (td.azMv * opTA01 op)) +
  MvPolynomial.C (td.denomTau * td.denomTau) * (MvPolynomial.X 0 ^ 16 * opTA00 op) -
  MvPolynomial.C (td.denomTau * td.denomTau) * (MvPolynomial.X 0 ^ 38 * opA00 op)

private lemma tau_c_bounds {td : TildeTauData} (hb : td.boundOk = true) :
    (∀ m ∈ td.c_tp2_1.support, m 1 ≤ 14) ∧
    (∀ m ∈ td.c_tptz_1.support, m 1 ≤ 14) ∧
    (∀ m ∈ td.c_tz2_1.support, m 1 ≤ 14) ∧
    l1Norm td.c_tp2_1 ≤ 12 * (pow2E180 * pow2E180) ∧
    l1Norm td.c_tptz_1 ≤ 10 * (pow2E180 * pow2E180) ∧
    l1Norm td.c_tz2_1 ≤ 2 * (pow2E180 * pow2E180) := by
  unfold boundOk at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  rcases hb with ⟨⟨⟨_, hD_le⟩, hAp_b⟩, hAz_b⟩
  have bAp := bpolySlotBoundOk_sound hAp_b
  have bAz := bpolySlotBoundOk_sound hAz_b
  set M1 := pow2E180
  set M2 := pow2E180 * pow2E180
  have hdeg_ctp2 : ∀ m ∈ td.c_tp2_1.support, m 1 ≤ 14 := by
    unfold c_tp2_1
    refine degQ_add_le (degQ_sub_le ?_ ?_) (degQ_mul_le bAp.1 bAp.1)
    · rw [neg_mul]; exact degQ_neg_le (degQ_C_mul_le _ (degQ_sub_le
        (degQ_X0_pow_mul_le 8 (degQ_mono (D₂ := 14) (degQ_mvDeriv_le 0 bAp.1) (by decide)))
        (degQ_C_mul_le _ (degQ_X0_pow_mul_le 7 (degQ_mono (D₂ := 14) bAp.1 (by decide))))))
    · exact degQ_C_mul_le _
        (degQ_X0_pow_mul_le 6 (degQ_mono (D₂ := 14) (degQ_mvDeriv_le 1 bAp.1) (by decide)))
  have hdeg_ctptz : ∀ m ∈ td.c_tptz_1.support, m 1 ≤ 14 := by
    unfold c_tptz_1
    refine degQ_add_le (degQ_sub_le ?_ ?_)
      (degQ_X0_pow_mul_le 2 (degQ_mono (D₂ := 14) (degQ_mul_le bAp.1 bAz.1) (by decide)))
    · rw [neg_mul]; exact degQ_neg_le (degQ_C_mul_le _ (degQ_sub_le
        (degQ_X0_pow_mul_le 10 (degQ_mono (D₂ := 14) (degQ_mvDeriv_le 0 bAz.1) (by decide)))
        (degQ_C_mul_le _ (degQ_X0_pow_mul_le 9 (degQ_mono (D₂ := 14) bAz.1 (by decide))))))
    · exact degQ_C_mul_le _
        (degQ_X0_pow_mul_le 8 (degQ_mono (D₂ := 14) (degQ_mvDeriv_le 1 bAz.1) (by decide)))
  have hdeg_ctz2 : ∀ m ∈ td.c_tz2_1.support, m 1 ≤ 14 := by
    unfold c_tz2_1
    refine degQ_add_le
      (degQ_C_mul_le _
        (degQ_X0_pow_mul_le 10 (degQ_mono (D₂ := 14) (degQ_mvDeriv_le 1 bAz.1) (by decide))))
      (degQ_X0_pow_mul_le 4 (degQ_mono (D₂ := 14) (degQ_mul_le bAz.1 bAz.1) (by decide)))
  have hl_ctp2 : l1Norm td.c_tp2_1 ≤ 12 * M2 := by
    unfold c_tp2_1
    have t1 : l1Norm (-MvPolynomial.C td.denomTau * (MvPolynomial.X 0 ^ 8 * mvDeriv 0 td.apMv -
        MvPolynomial.C 8 * (MvPolynomial.X 0 ^ 7 * td.apMv))) ≤ 9 * M2 := by
      rw [neg_mul, l1Norm_neg, l1Norm_C_mul]
      have hs := l1Norm_sub_le (MvPolynomial.X 0 ^ 8 * mvDeriv 0 td.apMv)
        (MvPolynomial.C 8 * (MvPolynomial.X 0 ^ 7 * td.apMv))
      have ha : l1Norm (MvPolynomial.X 0 ^ 8 * mvDeriv 0 td.apMv) ≤ M1 :=
        (l1Norm_X0_pow_mul_le 8 _).trans bAp.2.2.1
      have hb1 : l1Norm (MvPolynomial.C 8 * (MvPolynomial.X 0 ^ 7 * td.apMv)) ≤ 8 * M1 := by
        rw [l1Norm_C_mul]; exact Nat.mul_le_mul_left 8 ((l1Norm_X0_pow_mul_le 7 _).trans bAp.2.1)
      have hsub : l1Norm (MvPolynomial.X 0 ^ 8 * mvDeriv 0 td.apMv -
          MvPolynomial.C 8 * (MvPolynomial.X 0 ^ 7 * td.apMv)) ≤ 9 * M1 := by omega
      calc td.denomTau.natAbs * l1Norm _ ≤ M1 * (9 * M1) := Nat.mul_le_mul hD_le hsub
        _ = 9 * M2 := by dsimp only [M2]; ring
    have t2 : l1Norm (MvPolynomial.C (2 * td.denomTau) *
        (MvPolynomial.X 0 ^ 6 * mvDeriv 1 td.apMv)) ≤ 2 * M2 := by
      rw [l1Norm_C_mul, Int.natAbs_mul]
      have h2D : (2 : ℤ).natAbs * td.denomTau.natAbs ≤ 2 * M1 := Nat.mul_le_mul_left 2 hD_le
      have hq := (l1Norm_X0_pow_mul_le 6 _).trans bAp.2.2.2.1
      calc (2 : ℤ).natAbs * td.denomTau.natAbs * l1Norm _ ≤ (2 * M1) * M1 := Nat.mul_le_mul h2D hq
        _ = 2 * M2 := by dsimp only [M2]; ring
    have t3 : l1Norm (td.apMv * td.apMv) ≤ M2 :=
      (l1Norm_mul_le _ _).trans (Nat.mul_le_mul bAp.2.1 bAp.2.1)
    have h1 := l1Norm_sub_le (-MvPolynomial.C td.denomTau *
      (MvPolynomial.X 0 ^ 8 * mvDeriv 0 td.apMv -
        MvPolynomial.C 8 * (MvPolynomial.X 0 ^ 7 * td.apMv)))
      (MvPolynomial.C (2 * td.denomTau) * (MvPolynomial.X 0 ^ 6 * mvDeriv 1 td.apMv))
    have h2 := l1Norm_add_le (-MvPolynomial.C td.denomTau *
      (MvPolynomial.X 0 ^ 8 * mvDeriv 0 td.apMv -
        MvPolynomial.C 8 * (MvPolynomial.X 0 ^ 7 * td.apMv)) -
      MvPolynomial.C (2 * td.denomTau) * (MvPolynomial.X 0 ^ 6 * mvDeriv 1 td.apMv))
      (td.apMv * td.apMv)
    omega
  have hl_ctptz : l1Norm td.c_tptz_1 ≤ 10 * M2 := by
    unfold c_tptz_1
    have t1 : l1Norm (-MvPolynomial.C td.denomTau * (MvPolynomial.X 0 ^ 10 * mvDeriv 0 td.azMv -
        MvPolynomial.C 6 * (MvPolynomial.X 0 ^ 9 * td.azMv))) ≤ 7 * M2 := by
      rw [neg_mul, l1Norm_neg, l1Norm_C_mul]
      have hs := l1Norm_sub_le (MvPolynomial.X 0 ^ 10 * mvDeriv 0 td.azMv)
        (MvPolynomial.C 6 * (MvPolynomial.X 0 ^ 9 * td.azMv))
      have ha : l1Norm (MvPolynomial.X 0 ^ 10 * mvDeriv 0 td.azMv) ≤ M1 :=
        (l1Norm_X0_pow_mul_le 10 _).trans bAz.2.2.1
      have hb1 : l1Norm (MvPolynomial.C 6 * (MvPolynomial.X 0 ^ 9 * td.azMv)) ≤ 6 * M1 := by
        rw [l1Norm_C_mul]; exact Nat.mul_le_mul_left 6 ((l1Norm_X0_pow_mul_le 9 _).trans bAz.2.1)
      have hsub : l1Norm (MvPolynomial.X 0 ^ 10 * mvDeriv 0 td.azMv -
          MvPolynomial.C 6 * (MvPolynomial.X 0 ^ 9 * td.azMv)) ≤ 7 * M1 := by omega
      calc td.denomTau.natAbs * l1Norm _ ≤ M1 * (7 * M1) := Nat.mul_le_mul hD_le hsub
        _ = 7 * M2 := by dsimp only [M2]; ring
    have t2 : l1Norm (MvPolynomial.C (2 * td.denomTau) *
        (MvPolynomial.X 0 ^ 8 * mvDeriv 1 td.azMv)) ≤ 2 * M2 := by
      rw [l1Norm_C_mul, Int.natAbs_mul]
      have h2D : (2 : ℤ).natAbs * td.denomTau.natAbs ≤ 2 * M1 := Nat.mul_le_mul_left 2 hD_le
      have hq := (l1Norm_X0_pow_mul_le 8 _).trans bAz.2.2.2.1
      calc (2 : ℤ).natAbs * td.denomTau.natAbs * l1Norm _ ≤ (2 * M1) * M1 := Nat.mul_le_mul h2D hq
        _ = 2 * M2 := by dsimp only [M2]; ring
    have t3 : l1Norm (MvPolynomial.X 0 ^ 2 * (td.apMv * td.azMv)) ≤ M2 :=
      (l1Norm_X0_pow_mul_le 2 _).trans ((l1Norm_mul_le _ _).trans (Nat.mul_le_mul bAp.2.1 bAz.2.1))
    have h1 := l1Norm_sub_le (-MvPolynomial.C td.denomTau *
      (MvPolynomial.X 0 ^ 10 * mvDeriv 0 td.azMv -
        MvPolynomial.C 6 * (MvPolynomial.X 0 ^ 9 * td.azMv)))
      (MvPolynomial.C (2 * td.denomTau) * (MvPolynomial.X 0 ^ 8 * mvDeriv 1 td.azMv))
    have h2 := l1Norm_add_le (-MvPolynomial.C td.denomTau *
      (MvPolynomial.X 0 ^ 10 * mvDeriv 0 td.azMv -
        MvPolynomial.C 6 * (MvPolynomial.X 0 ^ 9 * td.azMv)) -
      MvPolynomial.C (2 * td.denomTau) * (MvPolynomial.X 0 ^ 8 * mvDeriv 1 td.azMv))
      (MvPolynomial.X 0 ^ 2 * (td.apMv * td.azMv))
    omega
  have hl_ctz2 : l1Norm td.c_tz2_1 ≤ 2 * M2 := by
    unfold c_tz2_1
    have t1 : l1Norm (MvPolynomial.C td.denomTau *
        (MvPolynomial.X 0 ^ 10 * mvDeriv 1 td.azMv)) ≤ M2 := by
      rw [l1Norm_C_mul]; exact Nat.mul_le_mul hD_le ((l1Norm_X0_pow_mul_le 10 _).trans bAz.2.2.2.1)
    have t2 : l1Norm (MvPolynomial.X 0 ^ 4 * (td.azMv * td.azMv)) ≤ M2 :=
      (l1Norm_X0_pow_mul_le 4 _).trans ((l1Norm_mul_le _ _).trans (Nat.mul_le_mul bAz.2.1 bAz.2.1))
    have h1 := l1Norm_add_le (MvPolynomial.C td.denomTau *
      (MvPolynomial.X 0 ^ 10 * mvDeriv 1 td.azMv))
      (MvPolynomial.X 0 ^ 4 * (td.azMv * td.azMv))
    omega
  exact ⟨hdeg_ctp2, hdeg_ctptz, hdeg_ctz2, hl_ctp2, hl_ctptz, hl_ctz2⟩

private lemma op_slot_bounds {op : FormalQuadOp} (hop : op.boundOk = true) :
    let L := 3 ^ 22 * (3 * pow2E477)
    ((∀ m ∈ (opA20 op).support, m 1 ≤ 22) ∧ (∀ m ∈ (opA11 op).support, m 1 ≤ 22) ∧
     (∀ m ∈ (opA02 op).support, m 1 ≤ 22) ∧ (∀ m ∈ (opA10 op).support, m 1 ≤ 22) ∧
     (∀ m ∈ (opA01 op).support, m 1 ≤ 22) ∧ (∀ m ∈ (opA00 op).support, m 1 ≤ 22)) ∧
    ((∀ m ∈ (opTA20 op).support, m 1 ≤ 22) ∧ (∀ m ∈ (opTA11 op).support, m 1 ≤ 22) ∧
     (∀ m ∈ (opTA02 op).support, m 1 ≤ 22) ∧ (∀ m ∈ (opTA10 op).support, m 1 ≤ 22) ∧
     (∀ m ∈ (opTA01 op).support, m 1 ≤ 22) ∧ (∀ m ∈ (opTA00 op).support, m 1 ≤ 22)) ∧
    (l1Norm (opA20 op) ≤ L ∧ l1Norm (opA11 op) ≤ L ∧ l1Norm (opA02 op) ≤ L ∧
     l1Norm (opA10 op) ≤ L ∧ l1Norm (opA01 op) ≤ L ∧ l1Norm (opA00 op) ≤ L) ∧
    (l1Norm (opTA20 op) ≤ L ∧ l1Norm (opTA11 op) ≤ L ∧ l1Norm (opTA02 op) ≤ L ∧
     l1Norm (opTA10 op) ≤ L ∧ l1Norm (opTA01 op) ≤ L ∧ l1Norm (opTA00 op) ≤ L) := by
  unfold FormalQuadOp.boundOk at hop
  simp only [Bool.and_eq_true] at hop
  rcases hop with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h20, h11⟩, h02⟩, h10_0⟩, h01_0⟩, h00_0⟩, h10_1⟩, h01_1⟩, h00_1⟩, h00_2⟩
  have extract_deg_l1 : ∀ {p : BPoly}, bpolySlotBoundOk p 23 pow2E477 = true →
      bpolyMaxQDeg p ≤ 23 ∧ bpolyL1 p ≤ pow2E477 := fun h => by
    unfold bpolySlotBoundOk at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2⟩
  have d20 := extract_deg_l1 h20; have d11 := extract_deg_l1 h11; have d02 := extract_deg_l1 h02
  have d10_0 := extract_deg_l1 h10_0; have d01_0 := extract_deg_l1 h01_0
  have d00_0 := extract_deg_l1 h00_0; have d10_1 := extract_deg_l1 h10_1
  have d01_1 := extract_deg_l1 h01_1; have d00_1 := extract_deg_l1 h00_1
  have d00_2 := extract_deg_l1 h00_2
  dsimp only
  set L : ℕ := 3 ^ 22 * (3 * pow2E477)
  have hdeg_bpoly : ∀ {p : BPoly}, bpolyMaxQDeg p ≤ 23 → ∀ m ∈ (bpolyToMv p).support, m 1 ≤ 22 :=
    fun {p} hd => degQ_mono (D₂ := 22) (degQ_bpolyToMv_le_sub_one p) (by omega)
  have hla_bpoly : ∀ {p : BPoly}, bpolyL1 p ≤ pow2E477 → l1Norm (bpolyToMv p) ≤ pow2E477 :=
    fun {p} hl => (l1Norm_bpolyToMv_le p).trans hl
  have hlta_bpoly : ∀ {p : BPoly}, bpolyL1 p ≤ pow2E477 →
      l1Norm (tauShiftBpoly 22 p) ≤ 3 ^ 22 * pow2E477 :=
    fun {p} hl => (l1Norm_tauShiftBpoly_le 22 p).trans (Nat.mul_le_mul_left _ hl)
  have hL_eq : L = 3 * (3 ^ 22 * pow2E477) := by dsimp only [L]; ring
  have hP_le_tP : pow2E477 ≤ 3 ^ 22 * pow2E477 :=
    Nat.le_mul_of_pos_left _ (by decide : 0 < 3 ^ 22)
  refine ⟨⟨hdeg_bpoly d20.1, hdeg_bpoly d11.1, hdeg_bpoly d02.1,
           degQ_add_le (hdeg_bpoly d10_0.1) (hdeg_bpoly d10_1.1),
           degQ_add_le (hdeg_bpoly d01_0.1) (hdeg_bpoly d01_1.1),
           degQ_add_le (degQ_add_le (hdeg_bpoly d00_0.1) (hdeg_bpoly d00_1.1))
             (hdeg_bpoly d00_2.1)⟩,
          ⟨degQ_tauShiftBpoly_le 22 op.c20, degQ_tauShiftBpoly_le 22 op.c11,
           degQ_tauShiftBpoly_le 22 op.c02,
           degQ_add_le (degQ_tauShiftBpoly_le 22 _) (degQ_tauShiftBpoly_le 22 _),
           degQ_add_le (degQ_tauShiftBpoly_le 22 _) (degQ_tauShiftBpoly_le 22 _),
           degQ_add_le (degQ_add_le (degQ_tauShiftBpoly_le 22 _) (degQ_tauShiftBpoly_le 22 _))
             (degQ_tauShiftBpoly_le 22 _)⟩,
          ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have := hla_bpoly d20.2; dsimp only [opA20]; omega
  · have := hla_bpoly d11.2; dsimp only [opA11]; omega
  · have := hla_bpoly d02.2; dsimp only [opA02]; omega
  · have := (l1Norm_add_le _ _).trans (Nat.add_le_add (hla_bpoly d10_0.2) (hla_bpoly d10_1.2))
    dsimp only [opA10]; omega
  · have := (l1Norm_add_le _ _).trans (Nat.add_le_add (hla_bpoly d01_0.2) (hla_bpoly d01_1.2))
    dsimp only [opA01]; omega
  · have h1 := (l1Norm_add_le _ _).trans (Nat.add_le_add (hla_bpoly d00_0.2) (hla_bpoly d00_1.2))
    have h2 := (l1Norm_add_le _ _).trans (Nat.add_le_add h1 (hla_bpoly d00_2.2))
    dsimp only [opA00]; omega
  · have := hlta_bpoly d20.2; dsimp only [opTA20]; omega
  · have := hlta_bpoly d11.2; dsimp only [opTA11]; omega
  · have := hlta_bpoly d02.2; dsimp only [opTA02]; omega
  · have := (l1Norm_add_le _ _).trans (Nat.add_le_add (hlta_bpoly d10_0.2) (hlta_bpoly d10_1.2))
    dsimp only [opTA10]; omega
  · have := (l1Norm_add_le _ _).trans (Nat.add_le_add (hlta_bpoly d01_0.2) (hlta_bpoly d01_1.2))
    dsimp only [opTA01]; omega
  · have h1 := (l1Norm_add_le _ _).trans (Nat.add_le_add (hlta_bpoly d00_0.2) (hlta_bpoly d00_1.2))
    have h2 := (l1Norm_add_le _ _).trans (Nat.add_le_add h1 (hlta_bpoly d00_2.2))
    dsimp only [opTA00]; omega

private lemma op_slot_evals {op : FormalQuadOp} (hop : op.boundOk = true) :
    MvPolynomial.eval ![kronBX, kronBQ] (opA20 op) = bpolyEval kronBX kronBQ op.c20 ∧
    MvPolynomial.eval ![kronBX, kronBQ] (opA11 op) = bpolyEval kronBX kronBQ op.c11 ∧
    MvPolynomial.eval ![kronBX, kronBQ] (opA02 op) = bpolyEval kronBX kronBQ op.c02 ∧
    MvPolynomial.eval ![kronBX, kronBQ] (opA10 op) =
      bpolyEval kronBX kronBQ op.c10h0 + bpolyEval kronBX kronBQ op.c10_1 ∧
    MvPolynomial.eval ![kronBX, kronBQ] (opA01 op) =
      bpolyEval kronBX kronBQ op.c01h0 + bpolyEval kronBX kronBQ op.c01_1 ∧
    MvPolynomial.eval ![kronBX, kronBQ] (opA00 op) =
      bpolyEval kronBX kronBQ op.c00h0 + bpolyEval kronBX kronBQ op.c00_1 +
      bpolyEval kronBX kronBQ op.c00_2 ∧
    MvPolynomial.eval ![kronBX, kronBQ] (opTA20 op) = bpolyEvalT 22 kronBX kronBQ op.c20 ∧
    MvPolynomial.eval ![kronBX, kronBQ] (opTA11 op) = bpolyEvalT 22 kronBX kronBQ op.c11 ∧
    MvPolynomial.eval ![kronBX, kronBQ] (opTA02 op) = bpolyEvalT 22 kronBX kronBQ op.c02 ∧
    MvPolynomial.eval ![kronBX, kronBQ] (opTA10 op) =
      bpolyEvalT 22 kronBX kronBQ op.c10h0 + bpolyEvalT 22 kronBX kronBQ op.c10_1 ∧
    MvPolynomial.eval ![kronBX, kronBQ] (opTA01 op) =
      bpolyEvalT 22 kronBX kronBQ op.c01h0 + bpolyEvalT 22 kronBX kronBQ op.c01_1 ∧
    MvPolynomial.eval ![kronBX, kronBQ] (opTA00 op) =
      bpolyEvalT 22 kronBX kronBQ op.c00h0 + bpolyEvalT 22 kronBX kronBQ op.c00_1 +
      bpolyEvalT 22 kronBX kronBQ op.c00_2 := by
  unfold FormalQuadOp.boundOk at hop
  simp only [Bool.and_eq_true] at hop
  rcases hop with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h20, h11⟩, h02⟩, h10_0⟩, h01_0⟩, h00_0⟩, h10_1⟩, h01_1⟩, h00_1⟩, h00_2⟩
  have extract_deg : ∀ {p : BPoly}, bpolySlotBoundOk p 23 pow2E477 = true → bpolyMaxQDeg p ≤ 23 :=
    fun h => by
      unfold bpolySlotBoundOk at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.1.1.1.1.1
  refine ⟨(bpolyEval_eq_eval _ _ _).symm, (bpolyEval_eq_eval _ _ _).symm,
    (bpolyEval_eq_eval _ _ _).symm, ?_, ?_, ?_,
    (bpolyEvalT_eq_eval 22 _ _ _ (extract_deg h20)).symm,
    (bpolyEvalT_eq_eval 22 _ _ _ (extract_deg h11)).symm,
    (bpolyEvalT_eq_eval 22 _ _ _ (extract_deg h02)).symm, ?_, ?_, ?_⟩
  · simp only [opA10, map_add, bpolyEval_eq_eval]
  · simp only [opA01, map_add, bpolyEval_eq_eval]
  · simp only [opA00, map_add, bpolyEval_eq_eval]
  · simp only [opTA10, map_add, bpolyEvalT_eq_eval 22 _ _ _ (extract_deg h10_0),
               bpolyEvalT_eq_eval 22 _ _ _ (extract_deg h10_1)]
  · simp only [opTA01, map_add, bpolyEvalT_eq_eval 22 _ _ _ (extract_deg h01_0),
               bpolyEvalT_eq_eval 22 _ _ _ (extract_deg h01_1)]
  · simp only [opTA00, map_add, bpolyEvalT_eq_eval 22 _ _ _ (extract_deg h00_0),
               bpolyEvalT_eq_eval 22 _ _ _ (extract_deg h00_1),
               bpolyEvalT_eq_eval 22 _ _ _ (extract_deg h00_2)]

private lemma fixes_slots_top_zero {td : TildeTauData} {op : FormalQuadOp}
    (hb : td.boundOk = true) (hop : op.boundOk = true)
    (hfix : td.checkFixesOp kronBX kronBQ op = true) :
    slotS20 op = 0 ∧ slotS11 op = 0 ∧ slotS02 op = 0 ∧ slotS10 td op = 0 := by
  unfold boundOk at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  rcases hb with ⟨⟨⟨_, hD_le⟩, hAp_b⟩, hAz_b⟩
  have bAp := bpolySlotBoundOk_sound hAp_b
  have bAz := bpolySlotBoundOk_sound hAz_b
  rcases op_slot_bounds hop with
    ⟨⟨hda20, hda11, hda02, hda10, _, _⟩, ⟨hdta20, hdta11, hdta02, hdta10, _, _⟩,
     ⟨hla20, hla11, hla02, hla10, _, _⟩, ⟨hlta20, hlta11, hlta02, hlta10, _, _⟩⟩
  rcases op_slot_evals hop with
    ⟨hev_a20, hev_a11, hev_a02, hev_a10, _, _, hev_ta20, hev_ta11, hev_ta02, hev_ta10, _, _⟩
  set L : ℕ := 3 ^ 22 * (3 * pow2E477)
  set M1 := pow2E180
  set M2 := pow2E180 * pow2E180
  have h1_le_M1 : 1 ≤ M1 := by
    dsimp only [M1]; rw [pow2_180_eq]; exact Nat.one_le_pow 180 2 (by decide)
  have h1_le_M2 : 1 ≤ M2 := Nat.mul_le_mul h1_le_M1 h1_le_M1
  have hM1_le_M2 : M1 ≤ M2 := Nat.le_mul_of_pos_left M1 h1_le_M1
  have hL_le_M2L : L ≤ M2 * L := Nat.le_mul_of_pos_left L h1_le_M2
  have hM1L_le_M2L : M1 * L ≤ M2 * L := Nat.mul_le_mul_right L hM1_le_M2
  have hM2L : 100 * (M2 * L) < kronM := by
    rw [← Nat.mul_assoc]; exact tau_norm_bound_lt_KRON_M
  unfold checkFixesOp at hfix
  simp only [Bool.and_eq_true, beq_iff_eq] at hfix
  rcases hfix with ⟨⟨⟨⟨⟨e20, e11⟩, e02⟩, e10⟩, _⟩, _⟩
  have hev_Ap : MvPolynomial.eval ![kronBX, kronBQ] td.apMv =
      bpolyEval kronBX kronBQ td.apBp := (bpolyEval_eq_eval _ _ _).symm
  have hev_Az : MvPolynomial.eval ![kronBX, kronBQ] td.azMv =
      bpolyEval kronBX kronBQ td.azBp := (bpolyEval_eq_eval _ _ _).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply mvPoly2_eq_zero_of_kron (slotS20 op)
    · exact degQ_sub_le (degQ_mono (D₂ := kronDQ) hdta20 (by decide))
        (degQ_X0_pow_mul_le 22 (degQ_mono (D₂ := kronDQ) hda20 (by decide)))
    · have := l1Norm_sub_le (opTA20 op) (MvPolynomial.X 0 ^ 22 * opA20 op)
      have := (l1Norm_X0_pow_mul_le 22 (opA20 op)).trans hla20
      dsimp only [slotS20]; omega
    · simp only [slotS20, map_sub, map_mul, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero,
                 hev_ta20, hev_a20]
      rw [← e20]; ring
  · apply mvPoly2_eq_zero_of_kron (slotS11 op)
    · exact degQ_sub_le (degQ_sub_le
        (degQ_C_mul_le _ (degQ_mono (D₂ := kronDQ) hdta20 (by decide)))
        (degQ_X0_pow_mul_le 2 (degQ_mono (D₂ := kronDQ) hdta11 (by decide))))
        (degQ_X0_pow_mul_le 24 (degQ_mono (D₂ := kronDQ) hda11 (by decide)))
    · have t1 : l1Norm (MvPolynomial.C 4 * opTA20 op) ≤ 4 * L := by
        rw [l1Norm_C_mul]; exact Nat.mul_le_mul_left 4 hlta20
      have t2 := (l1Norm_X0_pow_mul_le 2 (opTA11 op)).trans hlta11
      have t3 := (l1Norm_X0_pow_mul_le 24 (opA11 op)).trans hla11
      have h1 := l1Norm_sub_le (MvPolynomial.C 4 * opTA20 op) (MvPolynomial.X 0 ^ 2 * opTA11 op)
      have h2 := l1Norm_sub_le
        (MvPolynomial.C 4 * opTA20 op - MvPolynomial.X 0 ^ 2 * opTA11 op)
        (MvPolynomial.X 0 ^ 24 * opA11 op)
      dsimp only [slotS11]; omega
    · simp only [slotS11, map_sub, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
                 Matrix.cons_val_zero, hev_ta20, hev_ta11, hev_a11]
      rw [← e11]; ring
  · apply mvPoly2_eq_zero_of_kron (slotS02 op)
    · exact degQ_sub_le (degQ_add_le (degQ_sub_le
        (degQ_C_mul_le _ (degQ_mono (D₂ := kronDQ) hdta20 (by decide)))
        (degQ_C_mul_le _ (degQ_X0_pow_mul_le 2 (degQ_mono (D₂ := kronDQ) hdta11 (by decide)))))
        (degQ_X0_pow_mul_le 4 (degQ_mono (D₂ := kronDQ) hdta02 (by decide))))
        (degQ_X0_pow_mul_le 26 (degQ_mono (D₂ := kronDQ) hda02 (by decide)))
    · have t1 : l1Norm (MvPolynomial.C 4 * opTA20 op) ≤ 4 * L := by
        rw [l1Norm_C_mul]; exact Nat.mul_le_mul_left 4 hlta20
      have t2 : l1Norm (MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * opTA11 op)) ≤ 2 * L := by
        rw [l1Norm_C_mul]; exact Nat.mul_le_mul_left 2 ((l1Norm_X0_pow_mul_le 2 _).trans hlta11)
      have t3 := (l1Norm_X0_pow_mul_le 4 (opTA02 op)).trans hlta02
      have t4 := (l1Norm_X0_pow_mul_le 26 (opA02 op)).trans hla02
      have h1 := l1Norm_sub_le (MvPolynomial.C 4 * opTA20 op)
        (MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * opTA11 op))
      have h2 := l1Norm_add_le
        (MvPolynomial.C 4 * opTA20 op - MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * opTA11 op))
        (MvPolynomial.X 0 ^ 4 * opTA02 op)
      have h3 := l1Norm_sub_le
        (MvPolynomial.C 4 * opTA20 op - MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * opTA11 op) +
          MvPolynomial.X 0 ^ 4 * opTA02 op)
        (MvPolynomial.X 0 ^ 26 * opA02 op)
      dsimp only [slotS02]; omega
    · simp only [slotS02, map_sub, map_add, map_mul, map_pow, MvPolynomial.eval_X,
                 MvPolynomial.eval_C, Matrix.cons_val_zero, hev_ta20, hev_ta11, hev_ta02, hev_a02]
      rw [← e02]; ring
  · apply mvPoly2_eq_zero_of_kron (slotS10 td op)
    · refine degQ_sub_le (degQ_sub_le (degQ_sub_le ?_ ?_) ?_) ?_
      · rw [neg_mul]
        exact degQ_neg_le
          (degQ_C_mul_le _ (degQ_mono (D₂ := kronDQ) (degQ_mul_le bAp.1 hdta20) (by decide)))
      · exact degQ_X0_pow_mul_le 2
          (degQ_mono (D₂ := kronDQ) (degQ_mul_le bAz.1 hdta11) (by decide))
      · exact degQ_C_mul_le _ (degQ_X0_pow_mul_le 8 (degQ_mono (D₂ := kronDQ) hdta10 (by decide)))
      · exact degQ_C_mul_le _ (degQ_X0_pow_mul_le 30 (degQ_mono (D₂ := kronDQ) hda10 (by decide)))
    · have t1 : l1Norm (-MvPolynomial.C 2 * (td.apMv * opTA20 op)) ≤ 2 * (M1 * L) := by
        rw [neg_mul, l1Norm_neg, l1Norm_C_mul]
        exact Nat.mul_le_mul_left 2 ((l1Norm_mul_le _ _).trans (Nat.mul_le_mul bAp.2.1 hlta20))
      have t2 : l1Norm (MvPolynomial.X 0 ^ 2 * (td.azMv * opTA11 op)) ≤ M1 * L :=
        (l1Norm_X0_pow_mul_le 2 _).trans ((l1Norm_mul_le _ _).trans (Nat.mul_le_mul bAz.2.1 hlta11))
      have t3 :
          l1Norm (MvPolynomial.C td.denomTau * (MvPolynomial.X 0 ^ 8 * opTA10 op)) ≤ M1 * L := by
        rw [l1Norm_C_mul]; exact Nat.mul_le_mul hD_le ((l1Norm_X0_pow_mul_le 8 _).trans hlta10)
      have t4 :
          l1Norm (MvPolynomial.C td.denomTau * (MvPolynomial.X 0 ^ 30 * opA10 op)) ≤ M1 * L := by
        rw [l1Norm_C_mul]; exact Nat.mul_le_mul hD_le ((l1Norm_X0_pow_mul_le 30 _).trans hla10)
      have h1 := l1Norm_sub_le (-MvPolynomial.C 2 * (td.apMv * opTA20 op))
        (MvPolynomial.X 0 ^ 2 * (td.azMv * opTA11 op))
      have h2 := l1Norm_sub_le
        (-MvPolynomial.C 2 * (td.apMv * opTA20 op) - MvPolynomial.X 0 ^ 2 * (td.azMv * opTA11 op))
        (MvPolynomial.C td.denomTau * (MvPolynomial.X 0 ^ 8 * opTA10 op))
      have h3 := l1Norm_sub_le
        (-MvPolynomial.C 2 * (td.apMv * opTA20 op) -
          MvPolynomial.X 0 ^ 2 * (td.azMv * opTA11 op) -
          MvPolynomial.C td.denomTau * (MvPolynomial.X 0 ^ 8 * opTA10 op))
        (MvPolynomial.C td.denomTau * (MvPolynomial.X 0 ^ 30 * opA10 op))
      have hML : 5 * (M1 * L) ≤ 100 * (M2 * L) := by omega
      dsimp only [slotS10]; omega
    · simp only [slotS10, map_sub, map_mul, map_neg, map_pow, MvPolynomial.eval_X,
                 MvPolynomial.eval_C, Matrix.cons_val_zero, hev_Ap, hev_Az,
                 hev_ta20, hev_ta11, hev_ta10, hev_a10]
      rw [← e10]; ring

private lemma fixes_slot_01_zero {td : TildeTauData} {op : FormalQuadOp}
    (hb : td.boundOk = true) (hop : op.boundOk = true)
    (hfix : td.checkFixesOp kronBX kronBQ op = true) :
    slotS01 td op = 0 := by
  unfold boundOk at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  rcases hb with ⟨⟨⟨_, hD_le⟩, hAp_b⟩, hAz_b⟩
  have bAp := bpolySlotBoundOk_sound hAp_b
  have bAz := bpolySlotBoundOk_sound hAz_b
  rcases op_slot_bounds hop with
    ⟨⟨_, _, _, _, hda01, _⟩, ⟨hdta20, hdta11, hdta02, hdta10, hdta01, _⟩,
     ⟨_, _, _, _, hla01, _⟩, ⟨hlta20, hlta11, hlta02, hlta10, hlta01, _⟩⟩
  rcases op_slot_evals hop with
    ⟨_, _, _, _, hev_a01, _, hev_ta20, hev_ta11, hev_ta02, hev_ta10, hev_ta01, _⟩
  set L : ℕ := 3 ^ 22 * (3 * pow2E477)
  set M1 := pow2E180
  set M2 := pow2E180 * pow2E180
  have h1_le_M1 : 1 ≤ M1 := by
    dsimp only [M1]; rw [pow2_180_eq]; exact Nat.one_le_pow 180 2 (by decide)
  have hM1_le_M2 : M1 ≤ M2 := Nat.le_mul_of_pos_left M1 h1_le_M1
  have hM1L_le_M2L : M1 * L ≤ M2 * L := Nat.mul_le_mul_right L hM1_le_M2
  have hM2L : 100 * (M2 * L) < kronM := by
    rw [← Nat.mul_assoc]; exact tau_norm_bound_lt_KRON_M
  unfold checkFixesOp at hfix
  simp only [Bool.and_eq_true, beq_iff_eq] at hfix
  rcases hfix with ⟨⟨_, e01⟩, _⟩
  have hev_Ap : MvPolynomial.eval ![kronBX, kronBQ] td.apMv =
      bpolyEval kronBX kronBQ td.apBp := (bpolyEval_eq_eval _ _ _).symm
  have hev_Az : MvPolynomial.eval ![kronBX, kronBQ] td.azMv =
      bpolyEval kronBX kronBQ td.azBp := (bpolyEval_eq_eval _ _ _).symm
  apply mvPoly2_eq_zero_of_kron (slotS01 td op)
  · refine degQ_sub_le (degQ_add_le (degQ_sub_le (degQ_add_le (degQ_add_le ?_ ?_) ?_) ?_) ?_) ?_
    · refine degQ_mono (D₂ := kronDQ)
        (degQ_mul_le (degQ_sub_le ?_ (degQ_C_mul_le _ bAp.1)) hdta20) (by decide)
      rw [neg_mul]; exact degQ_neg_le (degQ_C_mul_le _ (by
        have h1 : ∀ m ∈ (MvPolynomial.X (0 : Fin 2) ^ 7 *
            (1 : MvPolynomial (Fin 2) ℤ)).support, m 1 ≤ 7 :=
          degQ_X0_pow_mul_le 7 (by simp)
        simpa using h1))
    · refine degQ_mono (D₂ := kronDQ) (degQ_mul_le (degQ_sub_le (degQ_X0_pow_mul_le 2 bAp.1)
        (degQ_C_mul_le _ (degQ_X0_pow_mul_le 2 (degQ_mono (D₂ := 7) bAz.1 (by decide)))))
        hdta11) (by decide)
    · exact degQ_C_mul_le _ (degQ_X0_pow_mul_le 4
        (degQ_mono (D₂ := kronDQ) (degQ_mul_le bAz.1 hdta02) (by decide)))
    · exact degQ_C_mul_le _ (degQ_X0_pow_mul_le 8 (degQ_mono (D₂ := kronDQ) hdta10 (by decide)))
    · exact degQ_C_mul_le _ (degQ_X0_pow_mul_le 10 (degQ_mono (D₂ := kronDQ) hdta01 (by decide)))
    · exact degQ_C_mul_le _ (degQ_X0_pow_mul_le 32 (degQ_mono (D₂ := kronDQ) hda01 (by decide)))
  · set p1 := (-MvPolynomial.C (4 * td.denomTau) * MvPolynomial.X 0 ^ 7 -
      MvPolynomial.C 4 * td.apMv) * opTA20 op
    set p2 := (MvPolynomial.X 0 ^ 2 * td.apMv -
      MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * td.azMv)) * opTA11 op
    set p3 := MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 4 * (td.azMv * opTA02 op))
    set p4 := MvPolynomial.C (2 * td.denomTau) * (MvPolynomial.X 0 ^ 8 * opTA10 op)
    set p5 := MvPolynomial.C td.denomTau * (MvPolynomial.X 0 ^ 10 * opTA01 op)
    set p6 := MvPolynomial.C td.denomTau * (MvPolynomial.X 0 ^ 32 * opA01 op)
    have t1 : l1Norm p1 ≤ 8 * (M1 * L) := by
      have hX7 : l1Norm (MvPolynomial.X (0 : Fin 2) ^ 7) ≤ 1 := by
        have h1 : l1Norm (1 : MvPolynomial (Fin 2) ℤ) = 1 := by
          change l1Norm (MvPolynomial.C 1) = 1; rw [l1Norm_C]; rfl
        have := l1Norm_X0_pow_mul_le 7 (1 : MvPolynomial (Fin 2) ℤ)
        rw [mul_one, h1] at this; exact this
      have ha1 : l1Norm (-MvPolynomial.C (4 * td.denomTau) * MvPolynomial.X 0 ^ 7) ≤ 4 * M1 := by
        rw [neg_mul, l1Norm_neg, l1Norm_C_mul, Int.natAbs_mul]
        have : (4 : ℤ).natAbs * td.denomTau.natAbs ≤ 4 * M1 := Nat.mul_le_mul_left 4 hD_le
        exact (Nat.mul_le_mul this hX7).trans (by omega)
      have ha2 : l1Norm (MvPolynomial.C 4 * td.apMv) ≤ 4 * M1 := by
        rw [l1Norm_C_mul]; exact Nat.mul_le_mul_left 4 bAp.2.1
      have hsub : l1Norm (-MvPolynomial.C (4 * td.denomTau) * MvPolynomial.X 0 ^ 7 -
          MvPolynomial.C 4 * td.apMv) ≤ 8 * M1 := by
        have := l1Norm_sub_le (-MvPolynomial.C (4 * td.denomTau) * MvPolynomial.X 0 ^ 7)
          (MvPolynomial.C 4 * td.apMv)
        omega
      calc l1Norm p1 ≤ (8 * M1) * L := (l1Norm_mul_le _ _).trans (Nat.mul_le_mul hsub hlta20)
        _ = 8 * (M1 * L) := by ring
    have t2 : l1Norm p2 ≤ 3 * (M1 * L) := by
      have ha1 := (l1Norm_X0_pow_mul_le 2 td.apMv).trans bAp.2.1
      have ha2 : l1Norm (MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * td.azMv)) ≤ 2 * M1 := by
        rw [l1Norm_C_mul]; exact Nat.mul_le_mul_left 2 ((l1Norm_X0_pow_mul_le 2 _).trans bAz.2.1)
      have hsub : l1Norm (MvPolynomial.X 0 ^ 2 * td.apMv -
          MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * td.azMv)) ≤ 3 * M1 := by
        have := l1Norm_sub_le (MvPolynomial.X 0 ^ 2 * td.apMv)
          (MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * td.azMv))
        omega
      calc l1Norm p2 ≤ (3 * M1) * L := (l1Norm_mul_le _ _).trans (Nat.mul_le_mul hsub hlta11)
        _ = 3 * (M1 * L) := by ring
    have t3 : l1Norm p3 ≤ 2 * (M1 * L) := by
      dsimp only [p3]; rw [l1Norm_C_mul]
      exact Nat.mul_le_mul_left 2 ((l1Norm_X0_pow_mul_le 4 _).trans
        ((l1Norm_mul_le _ _).trans (Nat.mul_le_mul bAz.2.1 hlta02)))
    have t4 : l1Norm p4 ≤ 2 * (M1 * L) := by
      dsimp only [p4]; rw [l1Norm_C_mul, Int.natAbs_mul]
      have h2D : (2 : ℤ).natAbs * td.denomTau.natAbs ≤ 2 * M1 := Nat.mul_le_mul_left 2 hD_le
      calc _ ≤ (2 * M1) * L := Nat.mul_le_mul h2D ((l1Norm_X0_pow_mul_le 8 _).trans hlta10)
        _ = 2 * (M1 * L) := by ring
    have t5 : l1Norm p5 ≤ M1 * L := by
      dsimp only [p5]; rw [l1Norm_C_mul]
      exact Nat.mul_le_mul hD_le ((l1Norm_X0_pow_mul_le 10 _).trans hlta01)
    have t6 : l1Norm p6 ≤ M1 * L := by
      dsimp only [p6]; rw [l1Norm_C_mul]
      exact Nat.mul_le_mul hD_le ((l1Norm_X0_pow_mul_le 32 _).trans hla01)
    have h1 := l1Norm_add_le p1 p2
    have h2 := l1Norm_add_le (p1 + p2) p3
    have h3 := l1Norm_sub_le (p1 + p2 + p3) p4
    have h4 := l1Norm_add_le (p1 + p2 + p3 - p4) p5
    have h5 := l1Norm_sub_le (p1 + p2 + p3 - p4 + p5) p6
    have hML : 17 * (M1 * L) ≤ 100 * (M2 * L) := by omega
    have hseq : slotS01 td op = p1 + p2 + p3 - p4 + p5 - p6 := rfl
    rw [hseq]; omega
  · simp only [slotS01, map_sub, map_add, map_mul, map_neg, map_pow, MvPolynomial.eval_X,
               MvPolynomial.eval_C, Matrix.cons_val_zero, hev_Ap, hev_Az,
               hev_ta20, hev_ta11, hev_ta02, hev_ta10, hev_ta01, hev_a01]
    rw [← e01]; ring

private lemma fixes_slot_00_zero {td : TildeTauData} {op : FormalQuadOp}
    (hb : td.boundOk = true) (hop : op.boundOk = true)
    (hfix : td.checkFixesOp kronBX kronBQ op = true) :
    slotS00 td op = 0 := by
  have hb' := hb
  unfold boundOk at hb'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb'
  rcases hb' with ⟨⟨⟨_, hD_le⟩, hAp_b⟩, hAz_b⟩
  have bAp := bpolySlotBoundOk_sound hAp_b
  have bAz := bpolySlotBoundOk_sound hAz_b
  rcases tau_c_bounds hb with ⟨hdeg_ctp2, hdeg_ctptz, hdeg_ctz2, hl_ctp2, hl_ctptz, hl_ctz2⟩
  rcases op_slot_bounds hop with
    ⟨⟨_, _, _, _, _, hda00⟩, ⟨hdta20, hdta11, hdta02, hdta10, hdta01, hdta00⟩,
     ⟨_, _, _, _, _, hla00⟩, ⟨hlta20, hlta11, hlta02, hlta10, hlta01, hlta00⟩⟩
  rcases op_slot_evals hop with
    ⟨_, _, _, _, _, hev_a00, hev_ta20, hev_ta11, hev_ta02, hev_ta10, hev_ta01, hev_ta00⟩
  set L : ℕ := 3 ^ 22 * (3 * pow2E477)
  set M1 := pow2E180
  set M2 := pow2E180 * pow2E180
  have hM2L : 100 * (M2 * L) < kronM := by
    rw [← Nat.mul_assoc]; exact tau_norm_bound_lt_KRON_M
  unfold checkFixesOp at hfix
  simp only [Bool.and_eq_true, beq_iff_eq] at hfix
  rcases hfix with ⟨_, e00⟩
  have hev_Ap : MvPolynomial.eval ![kronBX, kronBQ] td.apMv =
      bpolyEval kronBX kronBQ td.apBp := (bpolyEval_eq_eval _ _ _).symm
  have hev_Az : MvPolynomial.eval ![kronBX, kronBQ] td.azMv =
      bpolyEval kronBX kronBQ td.azBp := (bpolyEval_eq_eval _ _ _).symm
  have hev_Apx : MvPolynomial.eval ![kronBX, kronBQ] (mvDeriv 0 td.apMv) =
      bpolyEval kronBX kronBQ (bpolyDx td.apBp) := by
    rw [bpolyEval_eq_eval, bpolyToMv_dx]; rfl
  have hev_Apq : MvPolynomial.eval ![kronBX, kronBQ] (mvDeriv 1 td.apMv) =
      bpolyEval kronBX kronBQ (bpolyDq td.apBp) := by
    rw [bpolyEval_eq_eval, bpolyToMv_dq]; rfl
  have hev_Azx : MvPolynomial.eval ![kronBX, kronBQ] (mvDeriv 0 td.azMv) =
      bpolyEval kronBX kronBQ (bpolyDx td.azBp) := by
    rw [bpolyEval_eq_eval, bpolyToMv_dx]; rfl
  have hev_Azq : MvPolynomial.eval ![kronBX, kronBQ] (mvDeriv 1 td.azMv) =
      bpolyEval kronBX kronBQ (bpolyDq td.azBp) := by
    rw [bpolyEval_eq_eval, bpolyToMv_dq]; rfl
  apply mvPoly2_eq_zero_of_kron (slotS00 td op)
  · refine degQ_sub_le
      (degQ_add_le (degQ_add_le (degQ_add_le (degQ_add_le (degQ_add_le ?_ ?_) ?_) ?_) ?_) ?_) ?_
    · exact degQ_mono (D₂ := kronDQ) (degQ_mul_le hdeg_ctp2 hdta20) (by decide)
    · exact degQ_mono (D₂ := kronDQ) (degQ_mul_le hdeg_ctptz hdta11) (by decide)
    · exact degQ_mono (D₂ := kronDQ) (degQ_mul_le hdeg_ctz2 hdta02) (by decide)
    · exact degQ_C_mul_le _ (degQ_X0_pow_mul_le 8
        (degQ_mono (D₂ := kronDQ) (degQ_mul_le bAp.1 hdta10) (by decide)))
    · exact degQ_C_mul_le _ (degQ_X0_pow_mul_le 10
        (degQ_mono (D₂ := kronDQ) (degQ_mul_le bAz.1 hdta01) (by decide)))
    · exact degQ_C_mul_le _ (degQ_X0_pow_mul_le 16 (degQ_mono (D₂ := kronDQ) hdta00 (by decide)))
    · exact degQ_C_mul_le _ (degQ_X0_pow_mul_le 38 (degQ_mono (D₂ := kronDQ) hda00 (by decide)))
  · set q1 := td.c_tp2_1 * opTA20 op
    set q2 := td.c_tptz_1 * opTA11 op
    set q3 := td.c_tz2_1 * opTA02 op
    set q4 := MvPolynomial.C td.denomTau * (MvPolynomial.X 0 ^ 8 * (td.apMv * opTA10 op))
    set q5 := MvPolynomial.C td.denomTau * (MvPolynomial.X 0 ^ 10 * (td.azMv * opTA01 op))
    set q6 := MvPolynomial.C (td.denomTau * td.denomTau) * (MvPolynomial.X 0 ^ 16 * opTA00 op)
    set q7 := MvPolynomial.C (td.denomTau * td.denomTau) * (MvPolynomial.X 0 ^ 38 * opA00 op)
    have t1 : l1Norm q1 ≤ 12 * (M2 * L) := by
      rw [← Nat.mul_assoc]; exact (l1Norm_mul_le _ _).trans (Nat.mul_le_mul hl_ctp2 hlta20)
    have t2 : l1Norm q2 ≤ 10 * (M2 * L) := by
      rw [← Nat.mul_assoc]; exact (l1Norm_mul_le _ _).trans (Nat.mul_le_mul hl_ctptz hlta11)
    have t3 : l1Norm q3 ≤ 2 * (M2 * L) := by
      rw [← Nat.mul_assoc]; exact (l1Norm_mul_le _ _).trans (Nat.mul_le_mul hl_ctz2 hlta02)
    have t4 : l1Norm q4 ≤ M2 * L := by
      dsimp only [q4]; rw [l1Norm_C_mul]
      calc td.denomTau.natAbs * l1Norm _ ≤ M1 * (M1 * L) :=
            Nat.mul_le_mul hD_le ((l1Norm_X0_pow_mul_le 8 _).trans
              ((l1Norm_mul_le _ _).trans (Nat.mul_le_mul bAp.2.1 hlta10)))
        _ = M2 * L := by dsimp only [M2]; ring
    have t5 : l1Norm q5 ≤ M2 * L := by
      dsimp only [q5]; rw [l1Norm_C_mul]
      calc td.denomTau.natAbs * l1Norm _ ≤ M1 * (M1 * L) :=
            Nat.mul_le_mul hD_le ((l1Norm_X0_pow_mul_le 10 _).trans
              ((l1Norm_mul_le _ _).trans (Nat.mul_le_mul bAz.2.1 hlta01)))
        _ = M2 * L := by dsimp only [M2]; ring
    have hD2 : (td.denomTau * td.denomTau).natAbs ≤ M2 := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul hD_le hD_le
    have t6 : l1Norm q6 ≤ M2 * L := by
      dsimp only [q6]; rw [l1Norm_C_mul]
      exact Nat.mul_le_mul hD2 ((l1Norm_X0_pow_mul_le 16 _).trans hlta00)
    have t7 : l1Norm q7 ≤ M2 * L := by
      dsimp only [q7]; rw [l1Norm_C_mul]
      exact Nat.mul_le_mul hD2 ((l1Norm_X0_pow_mul_le 38 _).trans hla00)
    have h1 := l1Norm_add_le q1 q2
    have h2 := l1Norm_add_le (q1 + q2) q3
    have h3 := l1Norm_add_le (q1 + q2 + q3) q4
    have h4 := l1Norm_add_le (q1 + q2 + q3 + q4) q5
    have h5 := l1Norm_add_le (q1 + q2 + q3 + q4 + q5) q6
    have h6 := l1Norm_sub_le (q1 + q2 + q3 + q4 + q5 + q6) q7
    have hseq : slotS00 td op = q1 + q2 + q3 + q4 + q5 + q6 - q7 := rfl
    rw [hseq]; omega
  · simp only [slotS00, c_tp2_1, c_tptz_1, c_tz2_1, map_sub, map_add, map_mul, map_neg, map_pow,
               MvPolynomial.eval_X, MvPolynomial.eval_C, Matrix.cons_val_zero,
               hev_Ap, hev_Az, hev_Apx, hev_Apq, hev_Azx, hev_Azq,
               hev_ta20, hev_ta11, hev_ta02, hev_ta10, hev_ta01, hev_ta00, hev_a00]
    rw [← e00]; ring

private lemma hmv_Xinv_mul (m n : ℕ) (f g : MvPolynomial (Fin 2) ℤ) :
    (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ m * mvToWeylInvXQ f *
      (WeylA2InvXParam.Xinv ^ n * mvToWeylInvXQ g) =
    WeylA2InvXParam.Xinv ^ (m + n) * mvToWeylInvXQ (f * g) := by
  rw [map_mul, mul_assoc, ← mul_assoc (mvToWeylInvXQ f), ← Xinv_pow_comm_mvToWeylInvX,
      ← mul_assoc (WeylA2InvXParam.Xinv ^ m), ← mul_assoc (WeylA2InvXParam.Xinv ^ m),
      ← pow_add, mul_assoc]

private lemma hmv_Xinv_alg_mul (m n : ℕ) (c : ℚ) (f g : MvPolynomial (Fin 2) ℤ) :
    (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ m * mvToWeylInvXQ f *
      (algebraMap ℚ _ c * (WeylA2InvXParam.Xinv ^ n * mvToWeylInvXQ g)) =
    algebraMap ℚ _ c * (WeylA2InvXParam.Xinv ^ (m + n) * mvToWeylInvXQ (f * g)) := by
  rw [mul_alg_mul, hmv_Xinv_mul]

private lemma hXinv_pow_alg_mul (m n : ℕ) (c : ℚ) (f : MvPolynomial (Fin 2) ℤ) :
    (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ m * mvToWeylInvXQ f *
      (algebraMap ℚ _ c * WeylA2InvXParam.Xinv ^ n) =
    algebraMap ℚ _ c * (WeylA2InvXParam.Xinv ^ (m + n) * mvToWeylInvXQ f) := by
  have := hmv_Xinv_alg_mul m n c f 1
  simpa using this

private lemma invX_slots_top_eq {td : TildeTauData} {op : FormalQuadOp}
    (hD : (td.denomTau : ℚ) ≠ 0)
    (hs20 : slotS20 op = 0) (hs11 : slotS11 op = 0)
    (hs02 : slotS02 op = 0) (hs10 : slotS10 td op = 0) :
    (WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ (opTA20 op) = mvToWeylInvXQ (opA20 op)) ∧
    (WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ (opTA20 op) *
        (algebraMap ℚ _ 4 * WeylA2InvXParam.Xinv ^ 2) +
      (-(WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ (opTA11 op))) = mvToWeylInvXQ (opA11 op)) ∧
    (WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ (opTA20 op) *
        (algebraMap ℚ _ 4 * WeylA2InvXParam.Xinv ^ 4) +
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ (opTA11 op) *
        (-(algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv ^ 2)) +
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ (opTA02 op) = mvToWeylInvXQ (opA02 op)) ∧
    (WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ (opTA20 op) *
        (-(algebraMap ℚ _ 2 * td.apEl)) +
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ (opTA11 op) * (-td.azEl) +
      (-(WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ (opTA10 op))) = mvToWeylInvXQ (opA10 op)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply sub_eq_zero.mp
    have h0 : WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ (slotS20 op) = 0 := by
      rw [hs20, map_zero, mul_zero]
    rw [← h0]
    simp only [slotS20, map_sub, map_mul, map_pow, mvToWeylInvX_Q_X0, mul_sub]
    rw [← mul_assoc, Xinv_pow_mul_X_pow, one_mul]
  · apply sub_eq_zero.mp
    have h0 : WeylA2InvXParam.Xinv ^ 24 * mvToWeylInvXQ (slotS11 op) = 0 := by
      rw [hs11, map_zero, mul_zero]
    rw [← h0, hXinv_pow_alg_mul]
    conv_rhs =>
      simp only [slotS11, map_sub, map_mul, map_pow, mvToWeylInvX_Q_C, mvToWeylInvX_Q_X0,
                 Int.cast_ofNat, mul_sub]
      rw [mul_alg_mul,
          ← mul_assoc (WeylA2InvXParam.Xinv ^ 24), Xinv_pow_mul_X_pow_cancel (by decide),
          ← mul_assoc (WeylA2InvXParam.Xinv ^ 24), Xinv_pow_mul_X_pow, one_mul]
    set u1 := algebraMap ℚ (WeylA2InvX ℚ) 4 *
      (WeylA2InvXParam.Xinv ^ 24 * mvToWeylInvXQ (opTA20 op))
    set u2 := WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ (opTA11 op)
    set u3 := mvToWeylInvXQ (opA11 op)
    abel
  · apply sub_eq_zero.mp
    have h0 : WeylA2InvXParam.Xinv ^ 26 * mvToWeylInvXQ (slotS02 op) = 0 := by
      rw [hs02, map_zero, mul_zero]
    rw [← h0, mul_neg, hXinv_pow_alg_mul, hXinv_pow_alg_mul]
    conv_rhs =>
      simp only [slotS02, map_sub, map_add, map_mul, map_pow, mvToWeylInvX_Q_C, mvToWeylInvX_Q_X0,
                 Int.cast_ofNat, mul_sub, mul_add]
      rw [mul_alg_mul,
          Xinv_pow_mul_alg_X_pow 26 2 (by decide),
          ← mul_assoc (WeylA2InvXParam.Xinv ^ 26), Xinv_pow_mul_X_pow_cancel (by decide),
          ← mul_assoc (WeylA2InvXParam.Xinv ^ 26), Xinv_pow_mul_X_pow, one_mul]
    set u1 := algebraMap ℚ (WeylA2InvX ℚ) 4 *
      (WeylA2InvXParam.Xinv ^ 26 * mvToWeylInvXQ (opTA20 op))
    set u2 := algebraMap ℚ (WeylA2InvX ℚ) 2 *
      (WeylA2InvXParam.Xinv ^ 24 * mvToWeylInvXQ (opTA11 op))
    set u3 := WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ (opTA02 op)
    set u4 := mvToWeylInvXQ (opA02 op)
    abel
  · apply sub_eq_zero.mp
    have h0 : td.invD * (WeylA2InvXParam.Xinv ^ 30 * mvToWeylInvXQ (slotS10 td op)) = 0 := by
      rw [hs10, map_zero, mul_zero, mul_zero]
    rw [← h0]
    have h1 : WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ (opTA20 op) *
        (-(algebraMap ℚ _ 2 * td.apEl)) =
        -(td.invD * (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 30 *
          (mvToWeylInvXQ td.apMv * mvToWeylInvXQ (opTA20 op))))) := by
      unfold apEl
      rw [mul_neg, mul_invD_mul, mul_invD_mul, hmv_Xinv_alg_mul, mul_comm (opTA20 op), map_mul]
    have h2 : WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ (opTA11 op) * (-td.azEl) =
        -(td.invD * (WeylA2InvXParam.Xinv ^ 28 *
          (mvToWeylInvXQ td.azMv * mvToWeylInvXQ (opTA11 op)))) := by
      unfold azEl
      rw [mul_neg, mul_invD_mul, hmv_Xinv_mul, mul_comm (opTA11 op), map_mul]
    rw [h1, h2]
    have hD_l : ∀ u : WeylA2InvX ℚ,
        td.invD * (algebraMap ℚ (WeylA2InvX ℚ) (td.denomTau : ℚ) * u) = u := fun u => by
      rw [← mul_assoc, invD_mul_D td hD, one_mul]
    conv_rhs =>
      simp only [slotS10, map_sub, map_mul, map_neg, map_pow, mvToWeylInvX_Q_C, mvToWeylInvX_Q_X0,
                 Int.cast_ofNat, neg_mul, mul_sub, mul_neg]
      rw [mul_alg_mul (c := 2),
          ← mul_assoc (WeylA2InvXParam.Xinv ^ 30) (WeylA2InvXParam.X ^ 2),
          Xinv_pow_mul_X_pow_cancel (by decide),
          Xinv_pow_mul_alg_X_pow 30 8 (by decide), Xinv_pow_mul_alg_X_pow 30 30 (by decide),
          pow_zero, one_mul]
      simp only [hD_l]
    set u1 := td.invD * (algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 30 *
      (mvToWeylInvXQ td.apMv * mvToWeylInvXQ (opTA20 op))))
    set u2 := td.invD * (WeylA2InvXParam.Xinv ^ 28 *
      (mvToWeylInvXQ td.azMv * mvToWeylInvXQ (opTA11 op)))
    set u3 := WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ (opTA10 op)
    set u4 := mvToWeylInvXQ (opA10 op)
    abel

private lemma invX_slot_01_eq {td : TildeTauData} {op : FormalQuadOp}
    (hD : (td.denomTau : ℚ) ≠ 0) (hs01 : slotS01 td op = 0) :
    WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ (opTA20 op) *
      (-(algebraMap ℚ _ 4 * WeylA2InvXParam.Xinv ^ 3) -
        algebraMap ℚ _ 4 * (WeylA2InvXParam.Xinv ^ 2 * td.apEl)) +
    WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ (opTA11 op) *
      (td.apEl - algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * td.azEl)) +
    WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ (opTA02 op) * (algebraMap ℚ _ 2 * td.azEl) +
    WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ (opTA10 op) *
      (-(algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv ^ 2)) +
    WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ (opTA01 op) = mvToWeylInvXQ (opA01 op) := by
  apply sub_eq_zero.mp
  have h0 : td.invD * (WeylA2InvXParam.Xinv ^ 32 * mvToWeylInvXQ (slotS01 td op)) = 0 := by
    rw [hs01, map_zero, mul_zero, mul_zero]
  rw [← h0]
  have hp1 : WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ (opTA20 op) *
      (algebraMap ℚ _ 4 * (WeylA2InvXParam.Xinv ^ 2 * td.apEl)) =
      td.invD * (algebraMap ℚ _ 4 * (WeylA2InvXParam.Xinv ^ 32 *
        (mvToWeylInvXQ td.apMv * mvToWeylInvXQ (opTA20 op)))) := by
    unfold apEl
    rw [mul_invD_mul, mul_invD_mul, mul_invD_mul]
    apply congrArg (td.invD * ·)
    rw [← mul_assoc (WeylA2InvXParam.Xinv ^ 2), ← pow_add, hmv_Xinv_alg_mul,
        mul_comm (opTA20 op), map_mul]
  have hp2 : WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ (opTA11 op) * td.apEl =
      td.invD * (WeylA2InvXParam.Xinv ^ 30 *
        (mvToWeylInvXQ td.apMv * mvToWeylInvXQ (opTA11 op))) := by
    unfold apEl
    rw [mul_invD_mul, hmv_Xinv_mul, mul_comm (opTA11 op), map_mul]
  have hp3 : WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ (opTA11 op) *
      (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * td.azEl)) =
      td.invD * (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 30 *
        (mvToWeylInvXQ td.azMv * mvToWeylInvXQ (opTA11 op)))) := by
    unfold azEl
    rw [mul_invD_mul, mul_invD_mul, mul_invD_mul]
    apply congrArg (td.invD * ·)
    rw [← mul_assoc (WeylA2InvXParam.Xinv ^ 2), ← pow_add, hmv_Xinv_alg_mul,
        mul_comm (opTA11 op), map_mul]
  have hp4 : WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ (opTA02 op) *
      (algebraMap ℚ _ 2 * td.azEl) =
      td.invD * (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 28 *
        (mvToWeylInvXQ td.azMv * mvToWeylInvXQ (opTA02 op)))) := by
    unfold azEl
    rw [mul_invD_mul, mul_invD_mul, hmv_Xinv_alg_mul, mul_comm (opTA02 op), map_mul]
  simp only [mul_sub, mul_neg]
  rw [hXinv_pow_alg_mul, hp1, hp2, hp3, hp4, hXinv_pow_alg_mul]
  have hs01_exp : slotS01 td op =
      -MvPolynomial.C (4 * td.denomTau) * (MvPolynomial.X 0 ^ 7 * opTA20 op) -
      MvPolynomial.C 4 * (td.apMv * opTA20 op) +
      MvPolynomial.X 0 ^ 2 * (td.apMv * opTA11 op) -
      MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 2 * (td.azMv * opTA11 op)) +
      MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 4 * (td.azMv * opTA02 op)) -
      MvPolynomial.C (2 * td.denomTau) * (MvPolynomial.X 0 ^ 8 * opTA10 op) +
      MvPolynomial.C td.denomTau * (MvPolynomial.X 0 ^ 10 * opTA01 op) -
      MvPolynomial.C td.denomTau * (MvPolynomial.X 0 ^ 32 * opA01 op) := by
    dsimp only [slotS01]; ring
  have h4D : td.invD *
      ((algebraMap ℚ (WeylA2InvX ℚ) 4 * algebraMap ℚ (WeylA2InvX ℚ) (td.denomTau : ℚ)) *
        (WeylA2InvXParam.Xinv ^ 25 * mvToWeylInvXQ (opTA20 op))) =
      algebraMap ℚ _ 4 * (WeylA2InvXParam.Xinv ^ 25 * mvToWeylInvXQ (opTA20 op)) := by
    rw [← map_mul, mul_comm (4 : ℚ), map_mul, ← mul_assoc td.invD, ← mul_assoc td.invD,
        invD_mul_D td hD, one_mul]
  have h2D : td.invD *
      ((algebraMap ℚ (WeylA2InvX ℚ) 2 * algebraMap ℚ (WeylA2InvX ℚ) (td.denomTau : ℚ)) *
        (WeylA2InvXParam.Xinv ^ 24 * mvToWeylInvXQ (opTA10 op))) =
      algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 24 * mvToWeylInvXQ (opTA10 op)) := by
    rw [← map_mul, mul_comm (2 : ℚ), map_mul, ← mul_assoc td.invD, ← mul_assoc td.invD,
        invD_mul_D td hD, one_mul]
  have hD_l : ∀ u : WeylA2InvX ℚ,
      td.invD * (algebraMap ℚ (WeylA2InvX ℚ) (td.denomTau : ℚ) * u) = u := fun u => by
    rw [← mul_assoc, invD_mul_D td hD, one_mul]
  conv_rhs =>
    rw [hs01_exp]
    simp only [map_sub, map_add, map_mul, map_neg, map_pow, mvToWeylInvX_Q_C, mvToWeylInvX_Q_X0,
               Int.cast_ofNat, neg_mul, mul_sub, mul_add, mul_neg]
    rw [Xinv_pow_mul_alg2_X_pow 32 7 (by decide),
        mul_alg_mul (c := 4),
        ← mul_assoc (WeylA2InvXParam.Xinv ^ 32) (WeylA2InvXParam.X ^ 2),
        Xinv_pow_mul_X_pow_cancel (by decide),
        Xinv_pow_mul_alg_X_pow 32 2 (by decide), Xinv_pow_mul_alg_X_pow 32 4 (by decide),
        Xinv_pow_mul_alg2_X_pow 32 8 (by decide), Xinv_pow_mul_alg_X_pow 32 10 (by decide),
        Xinv_pow_mul_alg_X_pow 32 32 (by decide), pow_zero, one_mul, h4D, h2D]
    simp only [hD_l]
  set u1 := algebraMap ℚ (WeylA2InvX ℚ) 4 *
    (WeylA2InvXParam.Xinv ^ 25 * mvToWeylInvXQ (opTA20 op))
  set u2 := td.invD * (algebraMap ℚ (WeylA2InvX ℚ) 4 * (WeylA2InvXParam.Xinv ^ 32 *
    (mvToWeylInvXQ td.apMv * mvToWeylInvXQ (opTA20 op))))
  set u3 := td.invD * (WeylA2InvXParam.Xinv ^ 30 *
    (mvToWeylInvXQ td.apMv * mvToWeylInvXQ (opTA11 op)))
  set u4 := td.invD * (algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 30 *
    (mvToWeylInvXQ td.azMv * mvToWeylInvXQ (opTA11 op))))
  set u5 := td.invD * (algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 28 *
    (mvToWeylInvXQ td.azMv * mvToWeylInvXQ (opTA02 op))))
  set u6 := algebraMap ℚ (WeylA2InvX ℚ) 2 *
    (WeylA2InvXParam.Xinv ^ 24 * mvToWeylInvXQ (opTA10 op))
  set u7 := WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ (opTA01 op)
  set u8 := mvToWeylInvXQ (opA01 op)
  abel

private lemma invX_slot_00_eq {td : TildeTauData} {op : FormalQuadOp}
    (hD : (td.denomTau : ℚ) ≠ 0) (hs00 : slotS00 td op = 0) :
    WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ (opTA20 op) *
      ((td.invD * td.invD) * (WeylA2InvXParam.Xinv ^ 16 * mvToWeylInvXQ td.c_tp2_1)) +
    WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ (opTA11 op) *
      ((td.invD * td.invD) * (WeylA2InvXParam.Xinv ^ 16 * mvToWeylInvXQ td.c_tptz_1)) +
    WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ (opTA02 op) *
      ((td.invD * td.invD) * (WeylA2InvXParam.Xinv ^ 16 * mvToWeylInvXQ td.c_tz2_1)) +
    WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ (opTA10 op) * td.apEl +
    WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ (opTA01 op) * td.azEl +
    WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ (opTA00 op) = mvToWeylInvXQ (opA00 op) := by
  apply sub_eq_zero.mp
  have h0 :
      (td.invD * td.invD) * (WeylA2InvXParam.Xinv ^ 38 * mvToWeylInvXQ (slotS00 td op)) = 0 := by
    rw [hs00, map_zero, mul_zero, mul_zero]
  rw [← h0]
  have pull_invD2 : ∀ (f g : MvPolynomial (Fin 2) ℤ),
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ f *
        ((td.invD * td.invD) * (WeylA2InvXParam.Xinv ^ 16 * mvToWeylInvXQ g)) =
      (td.invD * td.invD) *
        (WeylA2InvXParam.Xinv ^ 38 * (mvToWeylInvXQ g * mvToWeylInvXQ f)) := fun f g => by
    rw [mul_assoc td.invD td.invD, mul_invD_mul, mul_invD_mul, ← mul_assoc td.invD td.invD,
        hmv_Xinv_mul, mul_comm f g, map_mul]
  have hp4 : WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ (opTA10 op) * td.apEl =
      td.invD * (WeylA2InvXParam.Xinv ^ 30 *
        (mvToWeylInvXQ td.apMv * mvToWeylInvXQ (opTA10 op))) := by
    unfold apEl
    rw [mul_invD_mul, hmv_Xinv_mul, mul_comm (opTA10 op), map_mul]
  have hp5 : WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ (opTA01 op) * td.azEl =
      td.invD * (WeylA2InvXParam.Xinv ^ 28 *
        (mvToWeylInvXQ td.azMv * mvToWeylInvXQ (opTA01 op))) := by
    unfold azEl
    rw [mul_invD_mul, hmv_Xinv_mul, mul_comm (opTA01 op), map_mul]
  rw [pull_invD2, pull_invD2, pull_invD2, hp4, hp5]
  have hD2_cancel : (td.invD * td.invD) *
      (algebraMap ℚ (WeylA2InvX ℚ) (td.denomTau : ℚ) *
        algebraMap ℚ (WeylA2InvX ℚ) (td.denomTau : ℚ)) = 1 := by
    rw [← mul_assoc, invD_sq_mul_D td hD, invD_mul_D td hD]
  have hD2_l : ∀ u : WeylA2InvX ℚ,
      (td.invD * td.invD) * (algebraMap ℚ (WeylA2InvX ℚ) (td.denomTau : ℚ) * u) = td.invD * u :=
    fun u => by rw [← mul_assoc, invD_sq_mul_D td hD]
  have hD2_c : ∀ u : WeylA2InvX ℚ,
      (td.invD * td.invD) *
        ((algebraMap ℚ (WeylA2InvX ℚ) (td.denomTau : ℚ) *
          algebraMap ℚ (WeylA2InvX ℚ) (td.denomTau : ℚ)) * u) = u :=
    fun u => by rw [← mul_assoc, hD2_cancel, one_mul]
  conv_rhs =>
    simp only [slotS00, map_sub, map_add, map_mul, map_pow, mvToWeylInvX_Q_C, mvToWeylInvX_Q_X0,
               mul_sub, mul_add]
    rw [Xinv_pow_mul_alg_X_pow 38 8 (by decide), Xinv_pow_mul_alg_X_pow 38 10 (by decide),
        Xinv_pow_mul_alg2_X_pow 38 16 (by decide), Xinv_pow_mul_alg2_X_pow 38 38 (by decide),
        pow_zero, one_mul]
    simp only [hD2_l, hD2_c]

/-- **Exact Invariance Soundness Theorem:**
    If `td.boundOk = true`, `op.boundOk = true`, `td.checkWeyl = true`, and
    `td.checkFixesOp = true`, then
    `tildeTau (embedInvX (op.toWeylQ D)) = embedInvX (op.toWeylQ D)` in `WeylA2InvX ℚ`! -/
theorem fixes_formalQuadOp_of_kron {td : TildeTauData} {op : FormalQuadOp} {D : ℤ}
    (hb : td.boundOk = true) (hop : op.boundOk = true)
    (hw : td.checkWeyl kronBX kronBQ = true)
    (hfix : td.checkFixesOp kronBX kronBQ op = true) :
    td.toAlgHom hb hw (WeylA2Param.embedInvX (op.toWeylQ D)) =
    WeylA2Param.embedInvX (op.toWeylQ D) := by
  have hb' := hb
  unfold boundOk at hb'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb'
  have hD : (td.denomTau : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb'.1.1.1
  have hop' := hop
  unfold FormalQuadOp.boundOk at hop'
  simp only [Bool.and_eq_true] at hop'
  rcases hop' with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨h20, h11⟩, h02⟩, h10_0⟩, h01_0⟩, h00_0⟩, h10_1⟩, h01_1⟩, h00_1⟩, h00_2⟩
  have extract_deg : ∀ {p : BPoly}, bpolySlotBoundOk p 23 pow2E477 = true → bpolyMaxQDeg p ≤ 23 :=
    fun h => by
      unfold bpolySlotBoundOk at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.1.1.1.1.1
  have d20 := extract_deg h20; have d11 := extract_deg h11; have d02 := extract_deg h02
  have d10_0 := extract_deg h10_0; have d01_0 := extract_deg h01_0
  have d00_0 := extract_deg h00_0; have d10_1 := extract_deg h10_1
  have d01_1 := extract_deg h01_1; have d00_1 := extract_deg h00_1
  have d00_2 := extract_deg h00_2
  rcases fixes_slots_top_zero hb hop hfix with ⟨hs20, hs11, hs02, hs10⟩
  have hs01 := fixes_slot_01_zero hb hop hfix
  have hs00 := fixes_slot_00_zero hb hop hfix
  rcases invX_slots_top_eq hD hs20 hs11 hs02 hs10 with ⟨hslot20, hslot11, hslot02, hslot10⟩
  have hslot01 := invX_slot_01_eq hD hs01
  have hslot00 := invX_slot_00_eq hD hs00
  set τ := td.toAlgHom hb hw
  have hOp_eq : WeylA2Param.embedInvX (op.toWeylQ D) =
      algebraMap ℚ (WeylA2InvX ℚ) ((1 : ℚ) / (D : ℚ)) * (
        mvToWeylInvXQ (opA20 op) * (WeylA2InvXParam.P * WeylA2InvXParam.P) +
        mvToWeylInvXQ (opA11 op) * (WeylA2InvXParam.P * WeylA2InvXParam.Z) +
        mvToWeylInvXQ (opA02 op) * (WeylA2InvXParam.Z * WeylA2InvXParam.Z) +
        mvToWeylInvXQ (opA10 op) * WeylA2InvXParam.P +
        mvToWeylInvXQ (opA01 op) * WeylA2InvXParam.Z +
        mvToWeylInvXQ (opA00 op)) := by
    unfold FormalQuadOp.toWeylQ
    have hev1 : evalFormalAt (1 : ℚ) (op.toWeylFormalQ D) =
        algebraMap ℚ (WeylA2 ℚ) ((1 : ℚ) / (D : ℚ)) *
          castWeylIntToQ 1 ((op.toMv 1).toWeyl 1) :=
      FormalQuadOp.evalFormalAt_toWeylFormal_Q D 1 op
    rw [hev1]
    unfold MvQuadOp.toWeyl FormalQuadOp.toMv
    have hP : (WeylA2Param.embedInvX : WeylA2 ℚ →ₐ[ℚ] WeylA2InvX ℚ)
        (castWeylIntToQ 1 WeylA2Param.P) = WeylA2InvXParam.P := by
      simp [castWeylIntToQ, WeylA2Param.P, WeylA2InvXParam.P, PolyMonom4.toMonom4]
    have hZ : (WeylA2Param.embedInvX : WeylA2 ℚ →ₐ[ℚ] WeylA2InvX ℚ)
        (castWeylIntToQ 1 WeylA2Param.Z) = WeylA2InvXParam.Z := by
      simp [castWeylIntToQ, WeylA2Param.Z, WeylA2InvXParam.Z, PolyMonom4.toMonom4]
    have hmv : ∀ f : MvPolynomial (Fin 2) ℤ,
        (WeylA2Param.embedInvX : WeylA2 ℚ →ₐ[ℚ] WeylA2InvX ℚ) (castWeylIntToQ 1 (mvToWeyl 1 f)) =
        mvToWeylInvXQ f := fun _ => rfl
    rw [map_mul, AlgHom.commutes]
    apply congrArg (algebraMap ℚ (WeylA2InvX ℚ) ((1 : ℚ) / (D : ℚ)) * ·)
    simp only [opA20, opA11, opA02, opA10, opA01, opA00,
               map_add, map_mul, hP, hZ, hmv, map_one, one_mul]
  rw [hOp_eq, map_mul, AlgHom.commutes]
  apply congrArg (algebraMap ℚ (WeylA2InvX ℚ) ((1 : ℚ) / (D : ℚ)) * ·)
  have ht20 : τ (mvToWeylInvXQ (opA20 op)) =
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ (opTA20 op) :=
    td.toAlgHom_bpolyToMv_inv hb hw 22 op.c20 d20
  have ht11 : τ (mvToWeylInvXQ (opA11 op)) =
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ (opTA11 op) :=
    td.toAlgHom_bpolyToMv_inv hb hw 22 op.c11 d11
  have ht02 : τ (mvToWeylInvXQ (opA02 op)) =
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ (opTA02 op) :=
    td.toAlgHom_bpolyToMv_inv hb hw 22 op.c02 d02
  have ht10 : τ (mvToWeylInvXQ (opA10 op)) =
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ (opTA10 op) := by
    simp only [opA10, opTA10, map_add, mul_add]
    rw [td.toAlgHom_bpolyToMv_inv hb hw 22 op.c10h0 d10_0,
        td.toAlgHom_bpolyToMv_inv hb hw 22 op.c10_1 d10_1]
  have ht01 : τ (mvToWeylInvXQ (opA01 op)) =
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ (opTA01 op) := by
    simp only [opA01, opTA01, map_add, mul_add]
    rw [td.toAlgHom_bpolyToMv_inv hb hw 22 op.c01h0 d01_0,
        td.toAlgHom_bpolyToMv_inv hb hw 22 op.c01_1 d01_1]
  have ht00 : τ (mvToWeylInvXQ (opA00 op)) =
      WeylA2InvXParam.Xinv ^ 22 * mvToWeylInvXQ (opTA00 op) := by
    simp only [opA00, opTA00, map_add, mul_add]
    rw [td.toAlgHom_bpolyToMv_inv hb hw 22 op.c00h0 d00_0,
        td.toAlgHom_bpolyToMv_inv hb hw 22 op.c00_1 d00_1,
        td.toAlgHom_bpolyToMv_inv hb hw 22 op.c00_2 d00_2]
  simp only [map_add, map_mul, ht20, ht11, ht02, ht10, ht01, ht00,
             τ, td.toAlgHom_P hb hw, td.toAlgHom_Z hb hw]
  rw [td.tp_sq_normal hD, td.tp_mul_tz_normal hD, td.tz_sq_normal hD]
  have htp_rw : td.tp = -WeylA2InvXParam.P +
      (-(algebraMap ℚ (WeylA2InvX ℚ) 2 * WeylA2InvXParam.Xinv ^ 2)) *
        WeylA2InvXParam.Z + td.apEl := by
    unfold tp
    rw [sub_eq_add_neg, neg_mul, ← mul_assoc]
  rw [htp_rw]
  unfold tz
  rw [← hslot20, ← hslot11, ← hslot02, ← hslot10, ← hslot01, ← hslot00]
  have hassemble : ∀ {R : Type} [Ring R]
      (T20 T11 T02 T10 T01 T00 mPP mPZ mZZ mP mZ k4X2 k4X4 k2X2 k2Ap k2Az
        kZ20 kZ11 c20 c11 c02 ap az : R),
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
    intro R _ T20 T11 T02 T10 T01 T00 mPP mPZ mZZ mP mZ k4X2 k4X4 k2X2 k2Ap k2Az
      kZ20 kZ11 c20 c11 c02 ap az
    simp only [mul_add, mul_neg, add_mul, neg_mul, mul_assoc]
    abel
  exact hassemble (R := WeylA2InvX ℚ) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end

end TildeTauData

end TildeTauBridge

end DC2Minimal.PBW

end

end Papers.dc2_minimal_quadratic
