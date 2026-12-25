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

public import Papers.dc2_minimal_quadratic.MvQuadOpCore

/-!
# Computable `FormalQuadOp`, Jet Evaluation, and 4-Point Interpolation

Section 4 of `KroneckerBridge`: formal-`hbar` embeddings and Kronecker commutator bridges.
-/

namespace Papers.dc2_minimal_quadratic

@[expose] public section

namespace DC2Minimal.PBW

/-! ### Section 4: Computable `FormalQuadOp`, Jet Evaluation & 4-Point `ħ`-Interpolation -/

/-- Computable cleared-integer formal-`ħ` quadratic-momentum operator
    `A(ħ) = (c20 P² + c11 PZ + c02 Z² + c10h0 P + c01h0 Z + c00h0)
          + ħ (c10_1 P + c01_1 Z + c00_1) + ħ² c00_2`. -/
structure FormalQuadOp where
  /-- Definition `c20` in the DC₂ minimal-quadratic construction. -/
  c20 : BPoly
  /-- Definition `c11` in the DC₂ minimal-quadratic construction. -/
  c11 : BPoly
  /-- Definition `c02` in the DC₂ minimal-quadratic construction. -/
  c02 : BPoly
  /-- Definition `c10h0` in the DC₂ minimal-quadratic construction. -/
  c10h0 : BPoly
  /-- Definition `c01h0` in the DC₂ minimal-quadratic construction. -/
  c01h0 : BPoly
  /-- Definition `c00h0` in the DC₂ minimal-quadratic construction. -/
  c00h0 : BPoly
  /-- Definition `c10_1` in the DC₂ minimal-quadratic construction. -/
  c10_1 : BPoly
  /-- Definition `c01_1` in the DC₂ minimal-quadratic construction. -/
  c01_1 : BPoly
  /-- Definition `c00_1` in the DC₂ minimal-quadratic construction. -/
  c00_1 : BPoly
  /-- Definition `c00_2` in the DC₂ minimal-quadratic construction. -/
  c00_2 : BPoly

/-- Computable 2-jet of a single `BPoly` evaluated at `(Bx, Bq)`. -/
structure SlotJet where
  /-- Definition `v` in the DC₂ minimal-quadratic construction. -/
  v : ℤ
  /-- Definition `dx` in the DC₂ minimal-quadratic construction. -/
  dx : ℤ
  /-- Definition `dq` in the DC₂ minimal-quadratic construction. -/
  dq : ℤ
  /-- Definition `dxx` in the DC₂ minimal-quadratic construction. -/
  dxx : ℤ
  /-- Definition `dxq` in the DC₂ minimal-quadratic construction. -/
  dxq : ℤ
  /-- Definition `dqq` in the DC₂ minimal-quadratic construction. -/
  dqq : ℤ

/-- Definition `bpolyJet` in the DC₂ minimal-quadratic construction. -/
def bpolyJet (Bx Bq : ℤ) (p : BPoly) : SlotJet :=
  let px := bpolyDx p
  let pq := bpolyDq p
  { v   := bpolyEval Bx Bq p
    dx  := bpolyEval Bx Bq px
    dq  := bpolyEval Bx Bq pq
    dxx := bpolyEval Bx Bq (bpolyDx px)
    dxq := bpolyEval Bx Bq (bpolyDx pq)
    dqq := bpolyEval Bx Bq (bpolyDq pq) }

/-- Definition `addLin` in the DC₂ minimal-quadratic construction. -/
def SlotJet.addLin (a b : SlotJet) (h : ℤ) : SlotJet :=
  { v   := a.v + h * b.v
    dx  := a.dx + h * b.dx
    dq  := a.dq + h * b.dq
    dxx := a.dxx + h * b.dxx
    dxq := a.dxq + h * b.dxq
    dqq := a.dqq + h * b.dqq }

/-- Definition `addQuad` in the DC₂ minimal-quadratic construction. -/
def SlotJet.addQuad (a b c : SlotJet) (h : ℤ) : SlotJet :=
  let h2 := h * h
  { v   := a.v + h * b.v + h2 * c.v
    dx  := a.dx + h * b.dx + h2 * c.dx
    dq  := a.dq + h * b.dq + h2 * c.dq
    dxx := a.dxx + h * b.dxx + h2 * c.dxx
    dxq := a.dxq + h * b.dxq + h2 * c.dxq
    dqq := a.dqq + h * b.dqq + h2 * c.dqq }

/-- Definition `QuadJet` in the DC₂ minimal-quadratic construction. -/
structure QuadJet where
  /-- Definition `s20` in the DC₂ minimal-quadratic construction. -/
  s20 : SlotJet
  /-- Definition `s11` in the DC₂ minimal-quadratic construction. -/
  s11 : SlotJet
  /-- Definition `s02` in the DC₂ minimal-quadratic construction. -/
  s02 : SlotJet
  /-- Definition `s10` in the DC₂ minimal-quadratic construction. -/
  s10 : SlotJet
  /-- Definition `s01` in the DC₂ minimal-quadratic construction. -/
  s01 : SlotJet
  /-- Definition `s00` in the DC₂ minimal-quadratic construction. -/
  s00 : SlotJet

/-- Definition `FormalJet` in the DC₂ minimal-quadratic construction. -/
structure FormalJet where
  /-- Definition `j20` in the DC₂ minimal-quadratic construction. -/
  j20 : SlotJet
  /-- Definition `j11` in the DC₂ minimal-quadratic construction. -/
  j11 : SlotJet
  /-- Definition `j02` in the DC₂ minimal-quadratic construction. -/
  j02 : SlotJet
  /-- Definition `j10h0` in the DC₂ minimal-quadratic construction. -/
  j10h0 : SlotJet
  /-- Definition `j01h0` in the DC₂ minimal-quadratic construction. -/
  j01h0 : SlotJet
  /-- Definition `j00h0` in the DC₂ minimal-quadratic construction. -/
  j00h0 : SlotJet
  /-- Definition `j10_1` in the DC₂ minimal-quadratic construction. -/
  j10_1 : SlotJet
  /-- Definition `j01_1` in the DC₂ minimal-quadratic construction. -/
  j01_1 : SlotJet
  /-- Definition `j00_1` in the DC₂ minimal-quadratic construction. -/
  j00_1 : SlotJet
  /-- Definition `j00_2` in the DC₂ minimal-quadratic construction. -/
  j00_2 : SlotJet

/-- Definition `evalJet` in the DC₂ minimal-quadratic construction. -/
def FormalQuadOp.evalJet (Bx Bq : ℤ) (op : FormalQuadOp) : FormalJet :=
  { j20   := bpolyJet Bx Bq op.c20
    j11   := bpolyJet Bx Bq op.c11
    j02   := bpolyJet Bx Bq op.c02
    j10h0 := bpolyJet Bx Bq op.c10h0
    j01h0 := bpolyJet Bx Bq op.c01h0
    j00h0 := bpolyJet Bx Bq op.c00h0
    j10_1 := bpolyJet Bx Bq op.c10_1
    j01_1 := bpolyJet Bx Bq op.c01_1
    j00_1 := bpolyJet Bx Bq op.c00_1
    j00_2 := bpolyJet Bx Bq op.c00_2 }

/-- Definition `spec` in the DC₂ minimal-quadratic construction. -/
def FormalJet.spec (h : ℤ) (J : FormalJet) : QuadJet :=
  { s20 := J.j20
    s11 := J.j11
    s02 := J.j02
    s10 := J.j10h0.addLin J.j10_1 h
    s01 := J.j01h0.addLin J.j01_1 h
    s00 := J.j00h0.addQuad J.j00_1 J.j00_2 h }

-- Computable evaluation of all 10 product slots on `QuadJet` (exact mirror of `MvQuadOp.p30..p00`):
/-- Definition `jp30` in the DC₂ minimal-quadratic construction. -/
def QuadJet.jp30 (ħ : ℤ) (A B : QuadJet) : ℤ :=
  A.s20.v * B.s10.v + A.s10.v * B.s20.v +
  2 * ħ * (A.s20.v * B.s20.dx) + ħ * (A.s11.v * B.s20.dq)

/-- Definition `jp21` in the DC₂ minimal-quadratic construction. -/
def QuadJet.jp21 (ħ : ℤ) (A B : QuadJet) : ℤ :=
  A.s20.v * B.s01.v + A.s11.v * B.s10.v + A.s10.v * B.s11.v + A.s01.v * B.s20.v +
  2 * ħ * (A.s20.v * B.s11.dx) +
  ħ * (A.s11.v * B.s11.dq + A.s11.v * B.s20.dx) +
  2 * ħ * (A.s02.v * B.s20.dq)

/-- Definition `jp12` in the DC₂ minimal-quadratic construction. -/
def QuadJet.jp12 (ħ : ℤ) (A B : QuadJet) : ℤ :=
  A.s11.v * B.s01.v + A.s02.v * B.s10.v + A.s10.v * B.s02.v + A.s01.v * B.s11.v +
  2 * ħ * (A.s20.v * B.s02.dx) +
  ħ * (A.s11.v * B.s02.dq + A.s11.v * B.s11.dx) +
  2 * ħ * (A.s02.v * B.s11.dq)

/-- Definition `jp03` in the DC₂ minimal-quadratic construction. -/
def QuadJet.jp03 (ħ : ℤ) (A B : QuadJet) : ℤ :=
  A.s02.v * B.s01.v + A.s01.v * B.s02.v +
  ħ * (A.s11.v * B.s02.dx) + 2 * ħ * (A.s02.v * B.s02.dq)

/-- Definition `jp20` in the DC₂ minimal-quadratic construction. -/
def QuadJet.jp20 (ħ : ℤ) (A B : QuadJet) : ℤ :=
  A.s20.v * B.s00.v + A.s10.v * B.s10.v + A.s00.v * B.s20.v +
  2 * ħ * (A.s20.v * B.s10.dx) +
  ħ * (A.s11.v * B.s10.dq + A.s10.v * B.s20.dx + A.s01.v * B.s20.dq) +
  (ħ * ħ) * (A.s20.v * B.s20.dxx + A.s11.v * B.s20.dxq + A.s02.v * B.s20.dqq)

/-- Definition `jp11` in the DC₂ minimal-quadratic construction. -/
def QuadJet.jp11 (ħ : ℤ) (A B : QuadJet) : ℤ :=
  A.s11.v * B.s00.v + A.s10.v * B.s01.v + A.s01.v * B.s10.v + A.s00.v * B.s11.v +
  2 * ħ * (A.s20.v * B.s01.dx + A.s02.v * B.s10.dq) +
  ħ * (A.s11.v * B.s01.dq + A.s11.v * B.s10.dx + A.s10.v * B.s11.dx + A.s01.v * B.s11.dq) +
  (ħ * ħ) * (A.s20.v * B.s11.dxx + A.s11.v * B.s11.dxq + A.s02.v * B.s11.dqq)

/-- Definition `jp02` in the DC₂ minimal-quadratic construction. -/
def QuadJet.jp02 (ħ : ℤ) (A B : QuadJet) : ℤ :=
  A.s02.v * B.s00.v + A.s01.v * B.s01.v + A.s00.v * B.s02.v +
  2 * ħ * (A.s02.v * B.s01.dq) +
  ħ * (A.s11.v * B.s01.dx + A.s10.v * B.s02.dx + A.s01.v * B.s02.dq) +
  (ħ * ħ) * (A.s20.v * B.s02.dxx + A.s11.v * B.s02.dxq + A.s02.v * B.s02.dqq)

/-- Definition `jp10` in the DC₂ minimal-quadratic construction. -/
def QuadJet.jp10 (ħ : ℤ) (A B : QuadJet) : ℤ :=
  A.s10.v * B.s00.v + A.s00.v * B.s10.v +
  2 * ħ * (A.s20.v * B.s00.dx) +
  ħ * (A.s11.v * B.s00.dq + A.s10.v * B.s10.dx + A.s01.v * B.s10.dq) +
  (ħ * ħ) * (A.s20.v * B.s10.dxx + A.s11.v * B.s10.dxq + A.s02.v * B.s10.dqq)

/-- Definition `jp01` in the DC₂ minimal-quadratic construction. -/
def QuadJet.jp01 (ħ : ℤ) (A B : QuadJet) : ℤ :=
  A.s01.v * B.s00.v + A.s00.v * B.s01.v +
  2 * ħ * (A.s02.v * B.s00.dq) +
  ħ * (A.s11.v * B.s00.dx + A.s10.v * B.s01.dx + A.s01.v * B.s01.dq) +
  (ħ * ħ) * (A.s20.v * B.s01.dxx + A.s11.v * B.s01.dxq + A.s02.v * B.s01.dqq)

/-- Definition `jp00` in the DC₂ minimal-quadratic construction. -/
def QuadJet.jp00 (ħ : ℤ) (A B : QuadJet) : ℤ :=
  A.s00.v * B.s00.v +
  ħ * (A.s10.v * B.s00.dx + A.s01.v * B.s00.dq) +
  (ħ * ħ) * (A.s20.v * B.s00.dxx + A.s11.v * B.s00.dxq + A.s02.v * B.s00.dqq)

/-- Definition `checkCommJet` in the DC₂ minimal-quadratic construction. -/
def checkCommJet (ħ : ℤ) (A B : QuadJet) (target : ℤ) : Bool :=
  (A.jp30 ħ B - B.jp30 ħ A == 0) &&
  (A.jp21 ħ B - B.jp21 ħ A == 0) &&
  (A.jp12 ħ B - B.jp12 ħ A == 0) &&
  (A.jp03 ħ B - B.jp03 ħ A == 0) &&
  (A.jp20 ħ B - B.jp20 ħ A == 0) &&
  (A.jp11 ħ B - B.jp11 ħ A == 0) &&
  (A.jp02 ħ B - B.jp02 ħ A == 0) &&
  (A.jp10 ħ B - B.jp10 ħ A == 0) &&
  (A.jp01 ħ B - B.jp01 ħ A == 0) &&
  (A.jp00 ħ B - B.jp00 ħ A - target == 0)

/-- Definition `bpolySlotBoundOk` in the DC₂ minimal-quadratic construction. -/
def bpolySlotBoundOk (p : BPoly) (degLim normLim : ℕ) : Bool :=
  let px := bpolyDx p
  let pq := bpolyDq p
  (bpolyMaxQDeg p ≤ degLim) &&
  (bpolyL1 p ≤ normLim) &&
  (bpolyL1 px ≤ normLim) &&
  (bpolyL1 pq ≤ normLim) &&
  (bpolyL1 (bpolyDx px) ≤ normLim) &&
  (bpolyL1 (bpolyDx pq) ≤ normLim) &&
  (bpolyL1 (bpolyDq pq) ≤ normLim)

/-- Definition `boundOk` in the DC₂ minimal-quadratic construction. -/
def FormalQuadOp.boundOk (op : FormalQuadOp) : Bool :=
  bpolySlotBoundOk op.c20 23 pow2E477 &&
  bpolySlotBoundOk op.c11 23 pow2E477 &&
  bpolySlotBoundOk op.c02 23 pow2E477 &&
  bpolySlotBoundOk op.c10h0 23 pow2E477 &&
  bpolySlotBoundOk op.c01h0 23 pow2E477 &&
  bpolySlotBoundOk op.c00h0 23 pow2E477 &&
  bpolySlotBoundOk op.c10_1 23 pow2E477 &&
  bpolySlotBoundOk op.c01_1 23 pow2E477 &&
  bpolySlotBoundOk op.c00_1 23 pow2E477 &&
  bpolySlotBoundOk op.c00_2 23 pow2E477

/-- Definition `toMv` in the DC₂ minimal-quadratic construction. -/
noncomputable def FormalQuadOp.toMv (h : ℤ) (op : FormalQuadOp) : MvQuadOp :=
  { a20 := bpolyToMv op.c20
    a11 := bpolyToMv op.c11
    a02 := bpolyToMv op.c02
    a10 := bpolyToMv op.c10h0 + MvPolynomial.C h * bpolyToMv op.c10_1
    a01 := bpolyToMv op.c01h0 + MvPolynomial.C h * bpolyToMv op.c01_1
    a00 := bpolyToMv op.c00h0 + MvPolynomial.C h * bpolyToMv op.c00_1 +
           MvPolynomial.C (h * h) * bpolyToMv op.c00_2 }

lemma bpolySlotBoundOk_sound {p : BPoly} {degLim normLim : ℕ}
    (h : bpolySlotBoundOk p degLim normLim = true) :
    (∀ m ∈ (bpolyToMv p).support, m 1 ≤ degLim) ∧
    l1Norm (bpolyToMv p) ≤ normLim ∧
    l1Norm (mvDeriv 0 (bpolyToMv p)) ≤ normLim ∧
    l1Norm (mvDeriv 1 (bpolyToMv p)) ≤ normLim ∧
    l1Norm (mvDeriv 0 (mvDeriv 0 (bpolyToMv p))) ≤ normLim ∧
    l1Norm (mvDeriv 0 (mvDeriv 1 (bpolyToMv p))) ≤ normLim ∧
    l1Norm (mvDeriv 1 (mvDeriv 1 (bpolyToMv p))) ≤ normLim := by
  unfold bpolySlotBoundOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hd, h0⟩, hx⟩, hq⟩, hxx⟩, hxq⟩, hqq⟩
  refine ⟨degQ_mono (degQ_bpolyToMv_le p) hd,
          (l1Norm_bpolyToMv_le p).trans h0,
          by rw [← bpolyToMv_dx]; exact (l1Norm_bpolyToMv_le _).trans hx,
          by rw [← bpolyToMv_dq]; exact (l1Norm_bpolyToMv_le _).trans hq,
          by rw [← bpolyToMv_dx, ← bpolyToMv_dx]; exact (l1Norm_bpolyToMv_le _).trans hxx,
          by rw [← bpolyToMv_dq, ← bpolyToMv_dx]; exact (l1Norm_bpolyToMv_le _).trans hxq,
          by rw [← bpolyToMv_dq, ← bpolyToMv_dq]; exact (l1Norm_bpolyToMv_le _).trans hqq⟩

private lemma bpolyJet_spec (Bx Bq : ℤ) (p : BPoly) :
    let J := bpolyJet Bx Bq p
    let f := bpolyToMv p
    J.v = MvPolynomial.eval ![Bx, Bq] f ∧
    J.dx = MvPolynomial.eval ![Bx, Bq] (mvDeriv 0 f) ∧
    J.dq = MvPolynomial.eval ![Bx, Bq] (mvDeriv 1 f) ∧
    J.dxx = MvPolynomial.eval ![Bx, Bq] (mvDeriv 0 (mvDeriv 0 f)) ∧
    J.dxq = MvPolynomial.eval ![Bx, Bq] (mvDeriv 0 (mvDeriv 1 f)) ∧
    J.dqq = MvPolynomial.eval ![Bx, Bq] (mvDeriv 1 (mvDeriv 1 f)) := by
  dsimp only [bpolyJet]
  refine ⟨bpolyEval_eq_eval Bx Bq p, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bpolyEval_eq_eval, bpolyToMv_dx]
  · rw [bpolyEval_eq_eval, bpolyToMv_dq]
  · rw [bpolyEval_eq_eval, bpolyToMv_dx, bpolyToMv_dx]
  · rw [bpolyEval_eq_eval, bpolyToMv_dx, bpolyToMv_dq]
  · rw [bpolyEval_eq_eval, bpolyToMv_dq, bpolyToMv_dq]

private lemma slotJet_eq_eval_lin (Bx Bq h : ℤ) (p0 p1 : BPoly) :
    let J := (bpolyJet Bx Bq p0).addLin (bpolyJet Bx Bq p1) h
    let f := bpolyToMv p0 + MvPolynomial.C h * bpolyToMv p1
    J.v = MvPolynomial.eval ![Bx, Bq] f ∧
    J.dx = MvPolynomial.eval ![Bx, Bq] (mvDeriv 0 f) ∧
    J.dq = MvPolynomial.eval ![Bx, Bq] (mvDeriv 1 f) ∧
    J.dxx = MvPolynomial.eval ![Bx, Bq] (mvDeriv 0 (mvDeriv 0 f)) ∧
    J.dxq = MvPolynomial.eval ![Bx, Bq] (mvDeriv 0 (mvDeriv 1 f)) ∧
    J.dqq = MvPolynomial.eval ![Bx, Bq] (mvDeriv 1 (mvDeriv 1 f)) := by
  have h0 := bpolyJet_spec Bx Bq p0
  have h1 := bpolyJet_spec Bx Bq p1
  dsimp only at h0 h1
  dsimp only [SlotJet.addLin]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [map_add, map_mul, MvPolynomial.eval_C, h0.1, h1.1]
  · rw [mvDeriv_add, mvDeriv_C_mul, map_add, map_mul, MvPolynomial.eval_C, h0.2.1, h1.2.1]
  · rw [mvDeriv_add, mvDeriv_C_mul, map_add, map_mul, MvPolynomial.eval_C, h0.2.2.1, h1.2.2.1]
  · rw [mvDeriv_add, mvDeriv_C_mul, mvDeriv_add, mvDeriv_C_mul, map_add, map_mul,
      MvPolynomial.eval_C, h0.2.2.2.1, h1.2.2.2.1]
  · rw [mvDeriv_add, mvDeriv_C_mul, mvDeriv_add, mvDeriv_C_mul, map_add, map_mul,
      MvPolynomial.eval_C, h0.2.2.2.2.1, h1.2.2.2.2.1]
  · rw [mvDeriv_add, mvDeriv_C_mul, mvDeriv_add, mvDeriv_C_mul, map_add, map_mul,
      MvPolynomial.eval_C, h0.2.2.2.2.2, h1.2.2.2.2.2]

private lemma slotJet_eq_eval_quad (Bx Bq h : ℤ) (p0 p1 p2 : BPoly) :
    let J := (bpolyJet Bx Bq p0).addQuad (bpolyJet Bx Bq p1) (bpolyJet Bx Bq p2) h
    let f := bpolyToMv p0 + MvPolynomial.C h * bpolyToMv p1 + MvPolynomial.C (h * h) * bpolyToMv p2
    J.v = MvPolynomial.eval ![Bx, Bq] f ∧
    J.dx = MvPolynomial.eval ![Bx, Bq] (mvDeriv 0 f) ∧
    J.dq = MvPolynomial.eval ![Bx, Bq] (mvDeriv 1 f) ∧
    J.dxx = MvPolynomial.eval ![Bx, Bq] (mvDeriv 0 (mvDeriv 0 f)) ∧
    J.dxq = MvPolynomial.eval ![Bx, Bq] (mvDeriv 0 (mvDeriv 1 f)) ∧
    J.dqq = MvPolynomial.eval ![Bx, Bq] (mvDeriv 1 (mvDeriv 1 f)) := by
  have h0 := bpolyJet_spec Bx Bq p0
  have h1 := bpolyJet_spec Bx Bq p1
  have h2 := bpolyJet_spec Bx Bq p2
  dsimp only at h0 h1 h2
  dsimp only [SlotJet.addQuad]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [map_add, map_mul, MvPolynomial.eval_C, h0.1, h1.1, h2.1]
  · rw [mvDeriv_add, mvDeriv_add, mvDeriv_C_mul, mvDeriv_C_mul]
    simp only [map_add, map_mul, MvPolynomial.eval_C, h0.2.1, h1.2.1, h2.2.1]
  · rw [mvDeriv_add, mvDeriv_add, mvDeriv_C_mul, mvDeriv_C_mul]
    simp only [map_add, map_mul, MvPolynomial.eval_C, h0.2.2.1, h1.2.2.1, h2.2.2.1]
  · rw [mvDeriv_add, mvDeriv_add, mvDeriv_C_mul, mvDeriv_C_mul,
        mvDeriv_add, mvDeriv_add, mvDeriv_C_mul, mvDeriv_C_mul]
    simp only [map_add, map_mul, MvPolynomial.eval_C, h0.2.2.2.1, h1.2.2.2.1, h2.2.2.2.1]
  · rw [mvDeriv_add, mvDeriv_add, mvDeriv_C_mul, mvDeriv_C_mul,
        mvDeriv_add, mvDeriv_add, mvDeriv_C_mul, mvDeriv_C_mul]
    simp only [map_add, map_mul, MvPolynomial.eval_C, h0.2.2.2.2.1, h1.2.2.2.2.1, h2.2.2.2.2.1]
  · rw [mvDeriv_add, mvDeriv_add, mvDeriv_C_mul, mvDeriv_C_mul,
        mvDeriv_add, mvDeriv_add, mvDeriv_C_mul, mvDeriv_C_mul]
    simp only [map_add, map_mul, MvPolynomial.eval_C, h0.2.2.2.2.2, h1.2.2.2.2.2, h2.2.2.2.2.2]

lemma FormalQuadOp.toMv_bounded {op : FormalQuadOp} {h : ℤ}
    (hok : op.boundOk = true) (hh : h.natAbs ≤ 2) :
    (op.toMv h).Bounded pow2E480 := by
  unfold FormalQuadOp.boundOk at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h20, h11⟩, h02⟩, h10_0⟩, h01_0⟩, h00_0⟩, h10_1⟩, h01_1⟩, h00_1⟩, h00_2⟩
  have b20 := bpolySlotBoundOk_sound h20
  have b11 := bpolySlotBoundOk_sound h11
  have b02 := bpolySlotBoundOk_sound h02
  have b10_0 := bpolySlotBoundOk_sound h10_0
  have b01_0 := bpolySlotBoundOk_sound h01_0
  have b00_0 := bpolySlotBoundOk_sound h00_0
  have b10_1 := bpolySlotBoundOk_sound h10_1
  have b01_1 := bpolySlotBoundOk_sound h01_1
  have b00_1 := bpolySlotBoundOk_sound h00_1
  have b00_2 := bpolySlotBoundOk_sound h00_2
  have hle8 : pow2E477 ≤ pow2E480 := by unfold pow2E480; omega
  have hlin : ∀ {u v : MvPolynomial (Fin 2) ℤ}, l1Norm u ≤ pow2E477 → l1Norm v ≤ pow2E477 →
      l1Norm (u + MvPolynomial.C h * v) ≤ pow2E480 := by
    intro u v hu hv
    have h1 := l1Norm_add_le u (MvPolynomial.C h * v)
    rw [l1Norm_C_mul] at h1
    have h2 : h.natAbs * l1Norm v ≤ 2 * pow2E477 := Nat.mul_le_mul hh hv
    unfold pow2E480; omega
  have hquad : ∀ {u v w : MvPolynomial (Fin 2) ℤ},
      l1Norm u ≤ pow2E477 → l1Norm v ≤ pow2E477 → l1Norm w ≤ pow2E477 →
      l1Norm (u + MvPolynomial.C h * v + MvPolynomial.C (h * h) * w) ≤ pow2E480 := by
    intro u v w hu hv hw
    have h1 := l1Norm_add_le (u + MvPolynomial.C h * v) (MvPolynomial.C (h * h) * w)
    have h2 := l1Norm_add_le u (MvPolynomial.C h * v)
    rw [l1Norm_C_mul] at h1 h2
    have h3 : h.natAbs * l1Norm v ≤ 2 * pow2E477 := Nat.mul_le_mul hh hv
    have h4 : (h * h).natAbs * l1Norm w ≤ 4 * pow2E477 := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul (Nat.mul_le_mul hh hh) hw
    unfold pow2E480; omega
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false, FormalQuadOp.toMv] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨b20.1, b20.2.1.trans hle8, b20.2.2.1.trans hle8, b20.2.2.2.1.trans hle8,
           b20.2.2.2.2.1.trans hle8, b20.2.2.2.2.2.1.trans hle8, b20.2.2.2.2.2.2.trans hle8⟩
  · exact ⟨b11.1, b11.2.1.trans hle8, b11.2.2.1.trans hle8, b11.2.2.2.1.trans hle8,
           b11.2.2.2.2.1.trans hle8, b11.2.2.2.2.2.1.trans hle8, b11.2.2.2.2.2.2.trans hle8⟩
  · exact ⟨b02.1, b02.2.1.trans hle8, b02.2.2.1.trans hle8, b02.2.2.2.1.trans hle8,
           b02.2.2.2.2.1.trans hle8, b02.2.2.2.2.2.1.trans hle8, b02.2.2.2.2.2.2.trans hle8⟩
  · refine ⟨degQ_add_le b10_0.1 (degQ_C_mul_le h b10_1.1),
            hlin b10_0.2.1 b10_1.2.1, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [MvQuadOp.dx, MvQuadOp.dq, MvQuadOp.dxx, MvQuadOp.dxq, MvQuadOp.dqq,
                 mvDeriv_add, mvDeriv_C_mul]
    · exact hlin b10_0.2.2.1 b10_1.2.2.1
    · exact hlin b10_0.2.2.2.1 b10_1.2.2.2.1
    · exact hlin b10_0.2.2.2.2.1 b10_1.2.2.2.2.1
    · exact hlin b10_0.2.2.2.2.2.1 b10_1.2.2.2.2.2.1
    · exact hlin b10_0.2.2.2.2.2.2 b10_1.2.2.2.2.2.2
  · refine ⟨degQ_add_le b01_0.1 (degQ_C_mul_le h b01_1.1),
            hlin b01_0.2.1 b01_1.2.1, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [MvQuadOp.dx, MvQuadOp.dq, MvQuadOp.dxx, MvQuadOp.dxq, MvQuadOp.dqq,
                 mvDeriv_add, mvDeriv_C_mul]
    · exact hlin b01_0.2.2.1 b01_1.2.2.1
    · exact hlin b01_0.2.2.2.1 b01_1.2.2.2.1
    · exact hlin b01_0.2.2.2.2.1 b01_1.2.2.2.2.1
    · exact hlin b01_0.2.2.2.2.2.1 b01_1.2.2.2.2.2.1
    · exact hlin b01_0.2.2.2.2.2.2 b01_1.2.2.2.2.2.2
  · refine ⟨degQ_add_le (degQ_add_le b00_0.1 (degQ_C_mul_le h b00_1.1))
              (degQ_C_mul_le (h * h) b00_2.1),
            hquad b00_0.2.1 b00_1.2.1 b00_2.2.1, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [MvQuadOp.dx, MvQuadOp.dq, MvQuadOp.dxx, MvQuadOp.dxq, MvQuadOp.dqq,
                 mvDeriv_add, mvDeriv_C_mul]
    · exact hquad b00_0.2.2.1 b00_1.2.2.1 b00_2.2.2.1
    · exact hquad b00_0.2.2.2.1 b00_1.2.2.2.1 b00_2.2.2.2.1
    · exact hquad b00_0.2.2.2.2.1 b00_1.2.2.2.2.1 b00_2.2.2.2.2.1
    · exact hquad b00_0.2.2.2.2.2.1 b00_1.2.2.2.2.2.1 b00_2.2.2.2.2.2.1
    · exact hquad b00_0.2.2.2.2.2.2 b00_1.2.2.2.2.2.2 b00_2.2.2.2.2.2.2

/-- Soundness theorem connecting computable `checkCommJet` on `FormalQuadOp` to exact
    commutator equality in `WeylA2Param ℤ h`. -/
theorem formalQuadOp_comm_of_kron {A B : FormalQuadOp} {h target : ℤ}
    (hA : A.boundOk = true) (hB : B.boundOk = true)
    (hh : h.natAbs ≤ 2) (ht : target.natAbs < pow2E480Sq)
    (hcheck : checkCommJet h ((A.evalJet kronBX kronBQ).spec h)
                             ((B.evalJet kronBX kronBQ).spec h) target = true) :
    (A.toMv h).toWeyl h * (B.toMv h).toWeyl h - (B.toMv h).toWeyl h * (A.toMv h).toWeyl h =
    algebraMap ℤ _ target := by
  have hJ_A20 := bpolyJet_spec kronBX kronBQ A.c20
  have hJ_A11 := bpolyJet_spec kronBX kronBQ A.c11
  have hJ_A02 := bpolyJet_spec kronBX kronBQ A.c02
  have hJ_A10 := slotJet_eq_eval_lin kronBX kronBQ h A.c10h0 A.c10_1
  have hJ_A01 := slotJet_eq_eval_lin kronBX kronBQ h A.c01h0 A.c01_1
  have hJ_A00 := slotJet_eq_eval_quad kronBX kronBQ h A.c00h0 A.c00_1 A.c00_2
  have hJ_B20 := bpolyJet_spec kronBX kronBQ B.c20
  have hJ_B11 := bpolyJet_spec kronBX kronBQ B.c11
  have hJ_B02 := bpolyJet_spec kronBX kronBQ B.c02
  have hJ_B10 := slotJet_eq_eval_lin kronBX kronBQ h B.c10h0 B.c10_1
  have hJ_B01 := slotJet_eq_eval_lin kronBX kronBQ h B.c01h0 B.c01_1
  have hJ_B00 := slotJet_eq_eval_quad kronBX kronBQ h B.c00h0 B.c00_1 B.c00_2
  unfold checkCommJet at hcheck
  simp only [Bool.and_eq_true, beq_iff_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨⟨⟨e30, e21⟩, e12⟩, e03⟩, e20⟩, e11⟩, e02⟩, e10⟩, e01⟩, e00⟩
  apply MvQuadOp.comm_eq_of_kron hh (A.toMv_bounded hA hh) (B.toMv_bounded hB hh) ht
  · simpa only [MvQuadOp.c30, MvQuadOp.p30, FormalQuadOp.toMv, FormalQuadOp.evalJet,
      FormalJet.spec, QuadJet.jp30, map_sub, map_add, map_mul, MvPolynomial.eval_C,
      hJ_A20, hJ_A11, hJ_A02, hJ_A10, hJ_A01, hJ_A00,
      hJ_B20, hJ_B11, hJ_B02, hJ_B10, hJ_B01, hJ_B00] using e30
  · simpa only [MvQuadOp.c21, MvQuadOp.p21, FormalQuadOp.toMv, FormalQuadOp.evalJet,
      FormalJet.spec, QuadJet.jp21, map_sub, map_add, map_mul, MvPolynomial.eval_C,
      hJ_A20, hJ_A11, hJ_A02, hJ_A10, hJ_A01, hJ_A00,
      hJ_B20, hJ_B11, hJ_B02, hJ_B10, hJ_B01, hJ_B00] using e21
  · simpa only [MvQuadOp.c12, MvQuadOp.p12, FormalQuadOp.toMv, FormalQuadOp.evalJet,
      FormalJet.spec, QuadJet.jp12, map_sub, map_add, map_mul, MvPolynomial.eval_C,
      hJ_A20, hJ_A11, hJ_A02, hJ_A10, hJ_A01, hJ_A00,
      hJ_B20, hJ_B11, hJ_B02, hJ_B10, hJ_B01, hJ_B00] using e12
  · simpa only [MvQuadOp.c03, MvQuadOp.p03, FormalQuadOp.toMv, FormalQuadOp.evalJet,
      FormalJet.spec, QuadJet.jp03, map_sub, map_add, map_mul, MvPolynomial.eval_C,
      hJ_A20, hJ_A11, hJ_A02, hJ_A10, hJ_A01, hJ_A00,
      hJ_B20, hJ_B11, hJ_B02, hJ_B10, hJ_B01, hJ_B00] using e03
  · simpa only [MvQuadOp.c20, MvQuadOp.p20, FormalQuadOp.toMv, FormalQuadOp.evalJet,
      FormalJet.spec, QuadJet.jp20, map_sub, map_add, map_mul, MvPolynomial.eval_C,
      hJ_A20, hJ_A11, hJ_A02, hJ_A10, hJ_A01, hJ_A00,
      hJ_B20, hJ_B11, hJ_B02, hJ_B10, hJ_B01, hJ_B00] using e20
  · simpa only [MvQuadOp.c11, MvQuadOp.p11, FormalQuadOp.toMv, FormalQuadOp.evalJet,
      FormalJet.spec, QuadJet.jp11, map_sub, map_add, map_mul, MvPolynomial.eval_C,
      hJ_A20, hJ_A11, hJ_A02, hJ_A10, hJ_A01, hJ_A00,
      hJ_B20, hJ_B11, hJ_B02, hJ_B10, hJ_B01, hJ_B00] using e11
  · simpa only [MvQuadOp.c02, MvQuadOp.p02, FormalQuadOp.toMv, FormalQuadOp.evalJet,
      FormalJet.spec, QuadJet.jp02, map_sub, map_add, map_mul, MvPolynomial.eval_C,
      hJ_A20, hJ_A11, hJ_A02, hJ_A10, hJ_A01, hJ_A00,
      hJ_B20, hJ_B11, hJ_B02, hJ_B10, hJ_B01, hJ_B00] using e02
  · simpa only [MvQuadOp.c10, MvQuadOp.p10, FormalQuadOp.toMv, FormalQuadOp.evalJet,
      FormalJet.spec, QuadJet.jp10, map_sub, map_add, map_mul, MvPolynomial.eval_C,
      hJ_A20, hJ_A11, hJ_A02, hJ_A10, hJ_A01, hJ_A00,
      hJ_B20, hJ_B11, hJ_B02, hJ_B10, hJ_B01, hJ_B00] using e10
  · simpa only [MvQuadOp.c01, MvQuadOp.p01, FormalQuadOp.toMv, FormalQuadOp.evalJet,
      FormalJet.spec, QuadJet.jp01, map_sub, map_add, map_mul, MvPolynomial.eval_C,
      hJ_A20, hJ_A11, hJ_A02, hJ_A10, hJ_A01, hJ_A00,
      hJ_B20, hJ_B11, hJ_B02, hJ_B10, hJ_B01, hJ_B00] using e01
  · simpa only [MvQuadOp.c00, MvQuadOp.p00, FormalQuadOp.toMv, FormalQuadOp.evalJet,
      FormalJet.spec, QuadJet.jp00, map_sub, map_add, map_mul, MvPolynomial.eval_C,
      hJ_A20, hJ_A11, hJ_A02, hJ_A10, hJ_A01, hJ_A00,
      hJ_B20, hJ_B11, hJ_B02, hJ_B10, hJ_B01, hJ_B00] using e00

/-! #### Formal-`ħ` Embedding (`WeylA2Formal ℚ`) & 4-Point Interpolation -/

noncomputable section FormalEmbedding

/-- Embed `MvPolynomial (Fin 2) ℤ` into `WeylA2Formal ℚ = A₂(ℚ[ħ])` in the `(x, q)` subalgebra. -/
def mvToWeylFormalQ : MvPolynomial (Fin 2) ℤ →+* WeylA2Formal ℚ where
  toFun P := P.coeff.sum fun m c => WeylA2Param.single ⟨m 0, m 1, 0, 0⟩ (Polynomial.C (c : ℚ))
  map_zero' := by simp [AddMonoidAlgebra.coeff_zero]
  map_one' := by
    have : (1 : MvPolynomial (Fin 2) ℤ) = MvPolynomial.monomial 0 1 := rfl
    rw [this, MvPolynomial.sum_monomial_eq (by simp)]; rfl
  map_add' P Q := by
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (fun _ => by simp)
      (fun m a b => by rw [Int.cast_add, map_add, WeylA2Param.single_add])
  map_mul' P Q := by
    have hmon : ∀ (m₁ m₂ : Fin 2 →₀ ℕ) (c₁ c₂ : ℤ),
        (MvPolynomial.monomial m₁ c₁ * MvPolynomial.monomial m₂ c₂).coeff.sum
          (fun m c => WeylA2Param.single (ħ := Polynomial.X) ⟨m 0, m 1, 0, 0⟩
            (Polynomial.C (c : ℚ))) =
        WeylA2Param.single ⟨m₁ 0, m₁ 1, 0, 0⟩ (Polynomial.C (c₁ : ℚ)) *
        WeylA2Param.single ⟨m₂ 0, m₂ 1, 0, 0⟩ (Polynomial.C (c₂ : ℚ)) := by
      intro m₁ m₂ c₁ c₂
      rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.sum_monomial_eq (by simp)]
      apply WeylA2Param.embedInvX_injective
      rw [map_mul, WeylA2Param.embedInvX_single, WeylA2Param.embedInvX_single,
          WeylA2Param.embedInvX_single, WeylA2InvXParam.single_mul_single]
      unfold WeylA2InvXParam.mulMonom WeylA2InvXParam.pbwCoeff Monom4.shift PolyMonom4.toMonom4
      simp [WeylA2InvXParam.smul_single]
    have hsum : ∀ {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℤ),
        (∑ i ∈ s, f i).coeff.sum
          (fun m c => WeylA2Param.single (ħ := Polynomial.X) ⟨m 0, m 1, 0, 0⟩
            (Polynomial.C (c : ℚ))) =
        ∑ i ∈ s, (f i).coeff.sum
          (fun m c => WeylA2Param.single (ħ := Polynomial.X) ⟨m 0, m 1, 0, 0⟩
            (Polynomial.C (c : ℚ))) := by
      intro ι s f; classical
      induction s using Finset.induction_on with
      | empty => simp [AddMonoidAlgebra.coeff_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, AddMonoidAlgebra.coeff_add]
        exact Finsupp.sum_add_index' (fun _ => by simp)
          (fun m u v => by rw [Int.cast_add, map_add, WeylA2Param.single_add])
    conv_lhs => rw [MvPolynomial.as_sum P, MvPolynomial.as_sum Q]
    conv_rhs => rw [MvPolynomial.as_sum P, MvPolynomial.as_sum Q]
    rw [Finset.sum_mul, hsum, hsum, hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.mul_sum, hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    rw [hmon, MvPolynomial.sum_monomial_eq (by simp), MvPolynomial.sum_monomial_eq (by simp)]

/-- Specialization ring homomorphism `WeylA2Formal ℚ →+* WeylA2Param ℚ h` sending `ħ ↦ h`. -/
def evalFormalAt (h : ℚ) : WeylA2Formal ℚ →+* WeylA2Param ℚ h :=
  WeylA2Param.mapBaseHom (Polynomial.evalRingHom h) (by simp)

/-- Canonical `ℚ`-embedding `WeylA2Param ℤ h →+* WeylA2Param ℚ (h : ℚ)`. -/
def castWeylIntToQ (h : ℤ) : WeylA2Param ℤ h →+* WeylA2Param ℚ (h : ℚ) :=
  WeylA2Param.mapBaseHom (Int.castRingHom ℚ) (by simp)

lemma evalFormalAt_mvToWeylFormal (h : ℤ) (P : MvPolynomial (Fin 2) ℤ) :
    evalFormalAt (h : ℚ) (mvToWeylFormalQ P) = castWeylIntToQ h (mvToWeyl h P) := by
  change evalFormalAt (h : ℚ)
    (P.coeff.sum fun m c => WeylA2Param.single ⟨m 0, m 1, 0, 0⟩ (Polynomial.C (c : ℚ))) =
    castWeylIntToQ h (P.coeff.sum fun m c => WeylA2Param.single ⟨m 0, m 1, 0, 0⟩ c)
  unfold Finsupp.sum
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [evalFormalAt, castWeylIntToQ]

/-- Exact cleared-integer formal-`ħ` operator in `WeylA2Formal ℚ`, divided by `D : ℤ`. -/
def FormalQuadOp.toWeylFormalQ (D : ℤ) (op : FormalQuadOp) : WeylA2Formal ℚ :=
  let s : Polynomial ℚ := Polynomial.C ((1 : ℚ) / (D : ℚ))
  let hX : WeylA2Formal ℚ := algebraMap (Polynomial ℚ) (WeylA2Formal ℚ) Polynomial.X
  let hX2 : WeylA2Formal ℚ := algebraMap (Polynomial ℚ) (WeylA2Formal ℚ) (Polynomial.X ^ 2)
  algebraMap (Polynomial ℚ) (WeylA2Formal ℚ) s * (
    mvToWeylFormalQ (bpolyToMv op.c20) * (WeylA2Param.P * WeylA2Param.P) +
    mvToWeylFormalQ (bpolyToMv op.c11) * (WeylA2Param.P * WeylA2Param.Z) +
    mvToWeylFormalQ (bpolyToMv op.c02) * (WeylA2Param.Z * WeylA2Param.Z) +
    (mvToWeylFormalQ (bpolyToMv op.c10h0) + hX * mvToWeylFormalQ (bpolyToMv op.c10_1)) *
      WeylA2Param.P +
    (mvToWeylFormalQ (bpolyToMv op.c01h0) + hX * mvToWeylFormalQ (bpolyToMv op.c01_1)) *
      WeylA2Param.Z +
    (mvToWeylFormalQ (bpolyToMv op.c00h0) + hX * mvToWeylFormalQ (bpolyToMv op.c00_1) +
      hX2 * mvToWeylFormalQ (bpolyToMv op.c00_2)))

/-- Canonical `ħ = 1` operator in `WeylA2 ℚ` obtained by specializing `toWeylFormalQ` at `1`. -/
def FormalQuadOp.toWeylQ (D : ℤ) (op : FormalQuadOp) : WeylA2 ℚ :=
  evalFormalAt 1 (op.toWeylFormalQ D)

lemma FormalQuadOp.evalFormalAt_toWeylFormal_Q (D h : ℤ) (op : FormalQuadOp) :
    evalFormalAt (h : ℚ) (op.toWeylFormalQ D) =
    algebraMap ℚ (WeylA2Param ℚ (h : ℚ)) ((1 : ℚ) / (D : ℚ)) *
      castWeylIntToQ h ((op.toMv h).toWeyl h) := by
  have hev_P : evalFormalAt (h : ℚ) WeylA2Param.P = WeylA2Param.P := by
    simp [evalFormalAt, WeylA2Param.P]
  have hev_Z : evalFormalAt (h : ℚ) WeylA2Param.Z = WeylA2Param.Z := by
    simp [evalFormalAt, WeylA2Param.Z]
  have hc_P : castWeylIntToQ h WeylA2Param.P = WeylA2Param.P := by
    simp [castWeylIntToQ, WeylA2Param.P]
  have hc_Z : castWeylIntToQ h WeylA2Param.Z = WeylA2Param.Z := by
    simp [castWeylIntToQ, WeylA2Param.Z]
  have hev_alg : ∀ p : Polynomial ℚ,
      evalFormalAt (h : ℚ) (algebraMap (Polynomial ℚ) (WeylA2Formal ℚ) p) =
      algebraMap ℚ (WeylA2Param ℚ (h : ℚ)) (p.eval (h : ℚ)) := fun p => by
    change WeylA2Param.mapBaseHom (Polynomial.evalRingHom (h : ℚ)) _
      (WeylA2Param.single PolyMonom4.one p) =
      WeylA2Param.single PolyMonom4.one (p.eval (h : ℚ))
    simp
  have hc_alg : ∀ c : ℤ,
      castWeylIntToQ h (algebraMap ℤ (WeylA2Param ℤ h) c) =
      algebraMap ℚ (WeylA2Param ℚ (h : ℚ)) (c : ℚ) := fun c => by
    change WeylA2Param.mapBaseHom (Int.castRingHom ℚ) _ (WeylA2Param.single PolyMonom4.one c) =
      WeylA2Param.single PolyMonom4.one (c : ℚ)
    simp
  unfold FormalQuadOp.toWeylFormalQ MvQuadOp.toWeyl FormalQuadOp.toMv
  simp only [map_mul, map_add, hev_P, hev_Z, hc_P, hc_Z, hev_alg, evalFormalAt_mvToWeylFormal,
             mvToWeyl_C, hc_alg, Polynomial.eval_C, Polynomial.eval_X, sq]

/-- A formal-`ħ` polynomial of degree `≤ 4` with zero constant term that vanishes at
    `1, -1, 2, -2` is identically zero. -/
lemma poly_eq_zero_of_eval_four (p : Polynomial ℚ)
    (hdeg : ∀ k > 4, p.coeff k = 0) (h0 : p.coeff 0 = 0)
    (h1 : p.eval 1 = 0) (hm1 : p.eval (-1) = 0) (h2 : p.eval 2 = 0) (hm2 : p.eval (-2) = 0) :
    p = 0 := by
  have heval : ∀ x : ℚ, p.eval x =
      p.coeff 1 * x + p.coeff 2 * x ^ 2 + p.coeff 3 * x ^ 3 + p.coeff 4 * x ^ 4 := by
    intro x
    rw [Polynomial.eval_eq_sum_range' (n := 5)]
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, h0,
                 zero_mul, pow_one]
    · by_cases hp : p = 0
      · subst hp; simp
      · rw [Polynomial.natDegree_lt_iff_degree_lt hp, Polynomial.degree_lt_iff_coeff_zero]
        intro k hk; exact hdeg k (by omega)
  have e1 := heval 1; rw [h1] at e1
  have em1 := heval (-1); rw [hm1] at em1
  have e2 := heval 2; rw [h2] at e2
  have em2 := heval (-2); rw [hm2] at em2
  have c1 : p.coeff 1 = 0 := by linarith
  have c2 : p.coeff 2 = 0 := by linarith
  have c3 : p.coeff 3 = 0 := by linarith
  have c4 : p.coeff 4 = 0 := by linarith
  ext k
  rw [Polynomial.coeff_zero]
  match k with
  | 0 => exact h0
  | 1 => exact c1
  | 2 => exact c2
  | 3 => exact c3
  | 4 => exact c4
  | k + 5 => exact hdeg (k + 5) (by omega)

/-- Weighted degree predicate: every monomial `(m, p(ħ))` of `A : WeylA2Formal ℚ` satisfies
    `m.cp + m.dz + deg(p) ≤ W` (i.e. `p.coeff k = 0` whenever `m.cp + m.dz + k > W`). -/
def WeightedDegLe (W : ℕ) (A : WeylA2Formal ℚ) : Prop :=
  ∀ (m : PolyMonom4) (k : ℕ), m.cp + m.dz + k > W → (A.coeff m).coeff k = 0

private lemma weightedDegLe_zero (W : ℕ) : WeightedDegLe W 0 := by
  intro m k _; simp [WeylA2Param.coeff_zero]

private lemma weightedDegLe_add {W : ℕ} {A B : WeylA2Formal ℚ}
    (hA : WeightedDegLe W A) (hB : WeightedDegLe W B) : WeightedDegLe W (A + B) := by
  intro m k hk
  rw [WeylA2Param.coeff_add, Polynomial.coeff_add, hA m k hk, hB m k hk, add_zero]

private lemma weightedDegLe_sub {W : ℕ} {A B : WeylA2Formal ℚ}
    (hA : WeightedDegLe W A) (hB : WeightedDegLe W B) : WeightedDegLe W (A - B) := by
  intro m k hk
  rw [WeylA2Param.coeff_sub, Polynomial.coeff_sub, hA m k hk, hB m k hk, sub_zero]

private lemma weightedDegLe_single {W : ℕ} (m : PolyMonom4) (p : Polynomial ℚ)
    (hp : ∀ k, m.cp + m.dz + k > W → p.coeff k = 0) :
    WeightedDegLe W (WeylA2Param.single m p) := by
  intro m' k hk
  rw [WeylA2Param.coeff_single]
  split_ifs with h
  · subst h; exact hp k hk
  · simp

private lemma weightedDegLe_mul {W₁ W₂ : ℕ} {A B : WeylA2Formal ℚ}
    (hA : WeightedDegLe W₁ A) (hB : WeightedDegLe W₂ B) :
    WeightedDegLe (W₁ + W₂) (A * B) := by
  have hsingle : ∀ (m₁ m₂ : PolyMonom4) (p₁ p₂ : Polynomial ℚ),
      (∀ k, m₁.cp + m₁.dz + k > W₁ → p₁.coeff k = 0) →
      (∀ k, m₂.cp + m₂.dz + k > W₂ → p₂.coeff k = 0) →
      WeightedDegLe (W₁ + W₂) (WeylA2Param.single (ħ := Polynomial.X) m₁ p₁ *
        WeylA2Param.single m₂ p₂) := by
    intro m₁ m₂ p₁ p₂ hp₁ hp₂ m k hk
    have hmul : WeylA2Param.single (ħ := Polynomial.X) m₁ p₁ * WeylA2Param.single m₂ p₂ =
        (p₁ * p₂) • WeylA2Param.mulMonom Polynomial.X m₁ m₂ := by
      apply WeylA2Param.embedInvX_injective
      rw [map_mul, map_smul, WeylA2Param.embedInvX_single, WeylA2Param.embedInvX_single,
          WeylA2InvXParam.single_mul_single]
      congr 1
      -- Use embedInvX on mulMonom
      unfold WeylA2Param.mulMonom WeylA2InvXParam.mulMonom
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hle : j ≤ m₂.ax ∧ l ≤ m₂.bq
      · rw [WeylA2Param.embedInvX_single]
        congr 1
        unfold PolyMonom4.toMonom4 PolyMonom4.shift Monom4.shift
        simp only [Monom4.mk.injEq, and_true]
        omega
      · push Not at hle
        have hzero : WeylA2InvXParam.pbwCoeff m₁.toMonom4 m₂.toMonom4 j l = 0 := by
          unfold WeylA2InvXParam.pbwCoeff PolyMonom4.toMonom4
          by_cases hj : j ≤ m₂.ax
          · have hl : m₂.bq < l := hle hj
            rw [fallingFact_nat_eq_zero_of_lt m₂.bq l hl]; simp
          · rw [fallingFact_nat_eq_zero_of_lt m₂.ax j (by omega)]; simp
        have hzero' : WeylA2Param.pbwCoeff m₁ m₂ j l = 0 := hzero
        simp [hzero, hzero']
    rw [hmul]
    unfold WeylA2Param.mulMonom
    rw [Finset.smul_sum, WeylA2Param.coeff_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.smul_sum, WeylA2Param.coeff_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun l hl => ?_
    have hj_le : j ≤ m₁.cp := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hl_le : l ≤ m₁.dz := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [WeylA2Param.smul_single, WeylA2Param.coeff_single]
    split_ifs with heq
    · subst heq
      have hcd : (PolyMonom4.shift m₁ m₂ j l).cp + (PolyMonom4.shift m₁ m₂ j l).dz =
          (m₁.cp - j + m₂.cp) + (m₁.dz - l + m₂.dz) := rfl
      rw [hcd] at hk
      rw [mul_comm ((WeylA2Param.pbwCoeff m₁ m₂ j l : ℤ) : Polynomial ℚ), ← mul_assoc,
          Polynomial.coeff_mul_intCast, Polynomial.coeff_mul_X_pow']
      split_ifs with hkl
      · rw [Polynomial.coeff_mul]
        have hsum0 : ∑ x ∈ Finset.antidiagonal (k - (j + l)), p₁.coeff x.1 * p₂.coeff x.2 = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          rw [Finset.mem_antidiagonal] at hx
          by_cases h1 : m₁.cp + m₁.dz + x.1 > W₁
          · rw [hp₁ x.1 h1, zero_mul]
          · have h2 : m₂.cp + m₂.dz + x.2 > W₂ := by omega
            rw [hp₂ x.2 h2, mul_zero]
        rw [hsum0, zero_mul]
      · simp
    · simp
  intro m k hk
  rw [WeylA2Param.eq_sum_single A, WeylA2Param.eq_sum_single B]
  unfold Finsupp.sum
  rw [Finset.sum_mul, WeylA2Param.coeff_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun m₁ _ => ?_
  rw [Finset.mul_sum, WeylA2Param.coeff_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun m₂ _ => ?_
  exact hsingle m₁ m₂ (A.toFinsupp m₁) (B.toFinsupp m₂)
    (fun r hr => hA m₁ r hr) (fun r hr => hB m₂ r hr) m k hk

private lemma weightedDegLe_mvToWeylFormal (P : MvPolynomial (Fin 2) ℤ) :
    WeightedDegLe 0 (mvToWeylFormalQ P) := by
  change WeightedDegLe 0
    (P.coeff.sum fun m c => WeylA2Param.single ⟨m 0, m 1, 0, 0⟩ (Polynomial.C (c : ℚ)))
  unfold Finsupp.sum
  intro m k hk
  rw [WeylA2Param.coeff_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun u _ => ?_
  exact weightedDegLe_single ⟨u 0, u 1, 0, 0⟩ (Polynomial.C ((P.coeff u : ℤ) : ℚ))
    (fun r hr => by
      have hr0 : r ≠ 0 := by dsimp at hr; omega
      rw [Polynomial.coeff_C, ite_eq_right hr0]) m k hk

private lemma weightedDegLe_FormalQuadOp (D : ℤ) (op : FormalQuadOp) :
    WeightedDegLe 2 (op.toWeylFormalQ D) := by
  have hP : WeightedDegLe 1 (WeylA2Param.P : WeylA2Formal ℚ) :=
    weightedDegLe_single ⟨0, 0, 1, 0⟩ 1 (fun k hk => by
      have hk0 : k ≠ 0 := by dsimp at hk; omega
      simp [Polynomial.coeff_one, hk0])
  have hZ : WeightedDegLe 1 (WeylA2Param.Z : WeylA2Formal ℚ) :=
    weightedDegLe_single ⟨0, 0, 0, 1⟩ 1 (fun k hk => by
      have hk0 : k ≠ 0 := by dsimp at hk; omega
      simp [Polynomial.coeff_one, hk0])
  have hC : ∀ c : ℚ,
      WeightedDegLe 0 (algebraMap (Polynomial ℚ) (WeylA2Formal ℚ) (Polynomial.C c)) :=
    fun c => weightedDegLe_single PolyMonom4.one (Polynomial.C c) (fun k hk => by
      have hk0 : k ≠ 0 := by dsimp [PolyMonom4.one] at hk; omega
      simp [Polynomial.coeff_C, hk0])
  have hX : WeightedDegLe 1 (algebraMap (Polynomial ℚ) (WeylA2Formal ℚ) Polynomial.X) :=
    weightedDegLe_single PolyMonom4.one Polynomial.X (fun k hk => by
      have hk1 : k ≠ 1 := by dsimp [PolyMonom4.one] at hk; omega
      rw [Polynomial.coeff_X, ite_eq_right hk1])
  have hX2 : WeightedDegLe 2 (algebraMap (Polynomial ℚ) (WeylA2Formal ℚ) (Polynomial.X ^ 2)) :=
    weightedDegLe_single PolyMonom4.one (Polynomial.X ^ 2) (fun k hk => by
      have hk2 : k ≠ 2 := by dsimp [PolyMonom4.one] at hk; omega
      simp [Polynomial.coeff_X_pow, hk2])
  have hmono : ∀ {W₁ W₂ : ℕ} {A : WeylA2Formal ℚ},
      W₁ ≤ W₂ → WeightedDegLe W₁ A → WeightedDegLe W₂ A :=
    fun hle hA m k hk => hA m k (by omega)
  unfold FormalQuadOp.toWeylFormalQ
  refine hmono (W₁ := 0 + 2) (W₂ := 2) (by decide) (weightedDegLe_mul (hC _) ?_)
  refine weightedDegLe_add (weightedDegLe_add (weightedDegLe_add
    (weightedDegLe_add (weightedDegLe_add ?_ ?_) ?_) ?_) ?_) ?_
  · exact hmono (W₁ := 0 + (1 + 1)) (W₂ := 2) (by decide)
      (weightedDegLe_mul (weightedDegLe_mvToWeylFormal _) (weightedDegLe_mul hP hP))
  · exact hmono (W₁ := 0 + (1 + 1)) (W₂ := 2) (by decide)
      (weightedDegLe_mul (weightedDegLe_mvToWeylFormal _) (weightedDegLe_mul hP hZ))
  · exact hmono (W₁ := 0 + (1 + 1)) (W₂ := 2) (by decide)
      (weightedDegLe_mul (weightedDegLe_mvToWeylFormal _) (weightedDegLe_mul hZ hZ))
  · exact hmono (W₁ := 1 + 1) (W₂ := 2) (by decide) (weightedDegLe_mul
      (weightedDegLe_add (hmono (W₁ := 0) (W₂ := 1) (by decide) (weightedDegLe_mvToWeylFormal _))
        (hmono (W₁ := 1 + 0) (W₂ := 1) (by decide)
          (weightedDegLe_mul hX (weightedDegLe_mvToWeylFormal _)))) hP)
  · exact hmono (W₁ := 1 + 1) (W₂ := 2) (by decide) (weightedDegLe_mul
      (weightedDegLe_add (hmono (W₁ := 0) (W₂ := 1) (by decide) (weightedDegLe_mvToWeylFormal _))
        (hmono (W₁ := 1 + 0) (W₂ := 1) (by decide)
          (weightedDegLe_mul hX (weightedDegLe_mvToWeylFormal _)))) hZ)
  · exact weightedDegLe_add (weightedDegLe_add
      (hmono (W₁ := 0) (W₂ := 2) (by decide) (weightedDegLe_mvToWeylFormal _))
      (hmono (W₁ := 1 + 0) (W₂ := 2) (by decide)
        (weightedDegLe_mul hX (weightedDegLe_mvToWeylFormal _))))
      (hmono (W₁ := 2 + 0) (W₂ := 2) (by decide)
        (weightedDegLe_mul hX2 (weightedDegLe_mvToWeylFormal _)))

/-- `WeylA2Param R 0` is commutative! -/
lemma weylA2Param_zero_comm {R : Type*} [CommRing R] (A B : WeylA2Param R 0) :
    A * B = B * A := by
  have hsingle : ∀ (m₁ m₂ : PolyMonom4) (r₁ r₂ : R),
      WeylA2Param.single (ħ := (0 : R)) m₁ r₁ * WeylA2Param.single m₂ r₂ =
      WeylA2Param.single ⟨m₁.ax + m₂.ax, m₁.bq + m₂.bq, m₁.cp + m₂.cp, m₁.dz + m₂.dz⟩
        (r₁ * r₂) := by
    intro m₁ m₂ r₁ r₂
    apply WeylA2Param.embedInvX_injective
    rw [map_mul, WeylA2Param.embedInvX_single, WeylA2Param.embedInvX_single,
        WeylA2Param.embedInvX_single, WeylA2InvXParam.single_mul_single]
    unfold WeylA2InvXParam.mulMonom
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · unfold WeylA2InvXParam.pbwCoeff Monom4.shift PolyMonom4.toMonom4
        simp [WeylA2InvXParam.smul_single]
      · intro l _ hl
        have h0 : (0 : R) ^ (0 + l) = 0 := zero_pow (by omega)
        rw [h0, mul_zero, WeylA2InvXParam.single_zero]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
    · intro k _ hk
      refine Finset.sum_eq_zero fun l _ => ?_
      have h0 : (0 : R) ^ (k + l) = 0 := zero_pow (by omega)
      rw [h0, mul_zero, WeylA2InvXParam.single_zero]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
  conv_lhs => rw [WeylA2Param.eq_sum_single A, WeylA2Param.eq_sum_single B]
  conv_rhs => rw [WeylA2Param.eq_sum_single A, WeylA2Param.eq_sum_single B]
  unfold Finsupp.sum
  rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
  rw [hsingle, hsingle, mul_comm (A.toFinsupp m₁)]
  congr 1
  exact PolyMonom4.ext (Nat.add_comm _ _) (Nat.add_comm _ _) (Nat.add_comm _ _) (Nat.add_comm _ _)

/-- **4-Point Formal-`ħ` Commutator Theorem:**
    If `A, B : FormalQuadOp` satisfy `[A(h), B(h)] = ω * h * DA * DB` in `WeylA2Param ℤ h`
    at `h ∈ {1, -1, 2, -2}` (with `DA ≠ 0, DB ≠ 0`), then in `WeylA2Formal ℚ = A₂(ℚ[ħ])`:
    `[A.toWeylFormalQ DA, B.toWeylFormalQ DB] = algebraMap (Polynomial ℚ) _ (C ω * X)`. -/
theorem formalQuadOp_comm_formal_Q {A B : FormalQuadOp} {DA DB ω : ℤ}
    (hDA : (DA : ℚ) ≠ 0) (hDB : (DB : ℚ) ≠ 0)
    (h_eval : ∀ h : ℤ, h = 1 ∨ h = -1 ∨ h = 2 ∨ h = -2 →
      (A.toMv h).toWeyl h * (B.toMv h).toWeyl h - (B.toMv h).toWeyl h * (A.toMv h).toWeyl h =
      algebraMap ℤ _ (ω * h * DA * DB)) :
    A.toWeylFormalQ DA * B.toWeylFormalQ DB - B.toWeylFormalQ DB * A.toWeylFormalQ DA =
    algebraMap (Polynomial ℚ) (WeylA2Formal ℚ) (Polynomial.C (ω : ℚ) * Polynomial.X) := by
  set F : WeylA2Formal ℚ :=
    A.toWeylFormalQ DA * B.toWeylFormalQ DB - B.toWeylFormalQ DB * A.toWeylFormalQ DA -
    algebraMap (Polynomial ℚ) (WeylA2Formal ℚ) (Polynomial.C (ω : ℚ) * Polynomial.X)
  suffices hF : F = 0 from sub_eq_zero.mp hF
  -- Weighted degree of F is ≤ 4
  have hW : WeightedDegLe 4 F := by
    have hAB :=
      weightedDegLe_mul (weightedDegLe_FormalQuadOp DA A) (weightedDegLe_FormalQuadOp DB B)
    have hBA :=
      weightedDegLe_mul (weightedDegLe_FormalQuadOp DB B) (weightedDegLe_FormalQuadOp DA A)
    have hT : WeightedDegLe 4 (algebraMap (Polynomial ℚ) (WeylA2Formal ℚ)
        (Polynomial.C (ω : ℚ) * Polynomial.X)) :=
      weightedDegLe_single PolyMonom4.one (Polynomial.C (ω : ℚ) * Polynomial.X) (fun k hk => by
        have hk1 : k ≠ 1 := by dsimp [PolyMonom4.one] at hk; omega
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X, ite_eq_right hk1, mul_zero])
    exact weightedDegLe_sub (weightedDegLe_sub hAB hBA) hT
  have hev_alg : ∀ (r : ℚ) (p : Polynomial ℚ),
      evalFormalAt r (algebraMap (Polynomial ℚ) (WeylA2Formal ℚ) p) =
      algebraMap ℚ (WeylA2Param ℚ r) (p.eval r) := fun r p => by
    change WeylA2Param.mapBaseHom (Polynomial.evalRingHom r) _
      (WeylA2Param.single PolyMonom4.one p) =
      WeylA2Param.single PolyMonom4.one (p.eval r)
    rw [WeylA2Param.mapBaseHom_single]; rfl
  -- F evaluates to 0 at ħ = 0 (since WeylA2Param ℚ 0 is commutative)
  have hev0 : evalFormalAt 0 F = 0 := by
    simp only [F, map_sub, map_mul, hev_alg]
    have hcomm := weylA2Param_zero_comm
      (evalFormalAt 0 (A.toWeylFormalQ DA)) (evalFormalAt 0 (B.toWeylFormalQ DB))
    rw [hcomm, sub_self, zero_sub, neg_eq_zero]
    simp
  -- F evaluates to 0 at h ∈ {1, -1, 2, -2}
  have hev_h : ∀ h : ℤ, h = 1 ∨ h = -1 ∨ h = 2 ∨ h = -2 → evalFormalAt (h : ℚ) F = 0 := by
    intro h hh
    simp only [F, map_sub, map_mul, FormalQuadOp.evalFormalAt_toWeylFormal_Q, hev_alg]
    set sA := algebraMap ℚ (WeylA2Param ℚ (h : ℚ)) ((1 : ℚ) / (DA : ℚ))
    set sB := algebraMap ℚ (WeylA2Param ℚ (h : ℚ)) ((1 : ℚ) / (DB : ℚ))
    set a := castWeylIntToQ h ((A.toMv h).toWeyl h)
    set b := castWeylIntToQ h ((B.toMv h).toWeyl h)
    have hcomm_ab :
        a * b - b * a = algebraMap ℚ (WeylA2Param ℚ (h : ℚ)) ((ω * h * DA * DB : ℤ) : ℚ) := by
      have hc := congrArg (castWeylIntToQ h) (h_eval h hh)
      rw [map_sub, map_mul, map_mul] at hc
      rw [hc]
      change WeylA2Param.mapBaseHom (Int.castRingHom ℚ) _ (WeylA2Param.single PolyMonom4.one _) =
        WeylA2Param.single PolyMonom4.one _
      rw [WeylA2Param.mapBaseHom_single]; rfl
    have hpull : sA * a * (sB * b) - sB * b * (sA * a) = (sA * sB) * (a * b - b * a) := by
      have c1 : a * sB = sB * a := (Algebra.commutes _ _).symm
      have c2 : b * sA = sA * b := (Algebra.commutes _ _).symm
      have c3 : sB * sA = sA * sB := by
        simp only [sA, sB, ← map_mul]; congr 1; ring
      calc sA * a * (sB * b) - sB * b * (sA * a)
          = sA * (a * sB) * b - sB * (b * sA) * a := by simp only [mul_assoc]
        _ = (sA * sB) * (a * b) - (sB * sA) * (b * a) := by rw [c1, c2]; simp only [mul_assoc]
        _ = (sA * sB) * (a * b - b * a) := by rw [c3, mul_sub]
    rw [hpull, hcomm_ab]
    simp only [sA, sB, Polynomial.eval_C, Polynomial.eval_X, ← map_mul, ← map_sub]
    have hval :
        (1 / (DA : ℚ) * (1 / (DB : ℚ)) * ((ω * h * DA * DB : ℤ) : ℚ) - (ω : ℚ) * (h : ℚ)) = 0 := by
      push_cast
      have h1 : (1 / (DA : ℚ)) * (DA : ℚ) = 1 := one_div_mul_cancel hDA
      have h2 : (1 / (DB : ℚ)) * (DB : ℚ) = 1 := one_div_mul_cancel hDB
      calc 1 / (DA : ℚ) * (1 / (DB : ℚ)) * ((ω : ℚ) * (h : ℚ) * (DA : ℚ) * (DB : ℚ)) -
            (ω : ℚ) * (h : ℚ)
          = ((1 / (DA : ℚ)) * (DA : ℚ)) * ((1 / (DB : ℚ)) * (DB : ℚ)) *
              ((ω : ℚ) * (h : ℚ)) - (ω : ℚ) * (h : ℚ) := by ring
        _ = 0 := by rw [h1, h2]; ring
    rw [hval, map_zero]
  -- Now apply 4-point Vandermonde uniqueness coefficient-wise on every monomial m
  apply WeylA2Param.ext
  intro m
  change F.coeff m = 0
  have hcoeff_eval : ∀ r : ℚ, (evalFormalAt r F).coeff m = (F.coeff m).eval r := by
    intro r
    change (F.toFinsupp.mapRange (Polynomial.evalRingHom r) (map_zero _) m) = (F.toFinsupp m).eval r
    rw [Finsupp.mapRange_apply]; rfl
  apply poly_eq_zero_of_eval_four (F.coeff m)
  · intro k hk; exact hW m k (by omega)
  · have := hcoeff_eval 0
    rw [hev0, WeylA2Param.coeff_zero, ← Polynomial.coeff_zero_eq_eval_zero] at this
    exact this.symm
  · have := hcoeff_eval 1; rw [show (1 : ℚ) = ((1 : ℤ) : ℚ) by norm_num,
      hev_h 1 (Or.inl rfl), WeylA2Param.coeff_zero] at this; exact this.symm
  · have := hcoeff_eval (-1); rw [show (-1 : ℚ) = ((-1 : ℤ) : ℚ) by norm_num,
      hev_h (-1) (Or.inr (Or.inl rfl)), WeylA2Param.coeff_zero] at this; exact this.symm
  · have := hcoeff_eval 2; rw [show (2 : ℚ) = ((2 : ℤ) : ℚ) by norm_num,
      hev_h 2 (Or.inr (Or.inr (Or.inl rfl))), WeylA2Param.coeff_zero] at this; exact this.symm
  · have := hcoeff_eval (-2); rw [show (-2 : ℚ) = ((-2 : ℤ) : ℚ) by norm_num,
      hev_h (-2) (Or.inr (Or.inr (Or.inr rfl))), WeylA2Param.coeff_zero] at this; exact this.symm

/-- Direct specialization of a formal-`ħ` commutator to canonical `WeylA2 ℚ` (`ħ = 1`). -/
theorem formalQuadOp_comm_canonical_Q {A B : FormalQuadOp} {DA DB ω : ℤ}
    (hform : A.toWeylFormalQ DA * B.toWeylFormalQ DB - B.toWeylFormalQ DB * A.toWeylFormalQ DA =
      algebraMap (Polynomial ℚ) (WeylA2Formal ℚ) (Polynomial.C (ω : ℚ) * Polynomial.X)) :
    A.toWeylQ DA * B.toWeylQ DB - B.toWeylQ DB * A.toWeylQ DA =
      algebraMap ℚ (WeylA2 ℚ) (ω : ℚ) := by
  have h := congrArg (evalFormalAt 1) hform
  rw [map_sub, map_mul, map_mul] at h
  change A.toWeylQ DA * B.toWeylQ DB - B.toWeylQ DB * A.toWeylQ DA = _ at h
  rw [h]
  change WeylA2Param.mapBaseHom (Polynomial.evalRingHom (1 : ℚ)) _
    (WeylA2Param.single PolyMonom4.one (Polynomial.C (ω : ℚ) * Polynomial.X)) =
    WeylA2Param.single PolyMonom4.one (ω : ℚ)
  rw [WeylA2Param.mapBaseHom_single]
  simp

end FormalEmbedding

end DC2Minimal.PBW

end

end Papers.dc2_minimal_quadratic
