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

public import Papers.dc2_minimal_quadratic.FormalQuadOp

/-!
# Localized Involution `tildeTau` Algebraic Normal Forms

First half of Section 5 of `KroneckerBridge`: `TildeTauData` Weyl relations and quadratic normal
forms.
-/

namespace Papers.dc2_minimal_quadratic

@[expose] public section

namespace DC2Minimal.PBW

/-! ### Section 5: Localized Involution `tildeTau` & `QuadOp` Invariance in `WeylA2InvX ℚ` -/

noncomputable section TildeTauBridge

/-- Embed `MvPolynomial (Fin 2) ℤ` into `WeylA2InvX ℚ = A₂(ℚ)[x⁻¹]`. -/
def mvToWeylInvXQ : MvPolynomial (Fin 2) ℤ →+* WeylA2InvX ℚ :=
  (WeylA2Param.embedInvX.toRingHom.comp (castWeylIntToQ 1)).comp (mvToWeyl 1)

lemma mvToWeylInvX_Q_C (c : ℤ) :
    mvToWeylInvXQ (MvPolynomial.C c) = algebraMap ℚ (WeylA2InvX ℚ) (c : ℚ) := by
  change WeylA2Param.embedInvX (castWeylIntToQ 1 (mvToWeyl 1 (MvPolynomial.C c))) = _
  rw [mvToWeyl_C]
  change WeylA2Param.embedInvX (WeylA2Param.mapBaseHom (Int.castRingHom ℚ) _
    (WeylA2Param.single PolyMonom4.one c)) = WeylA2InvXParam.single Monom4.one (c : ℚ)
  rw [WeylA2Param.mapBaseHom_single, WeylA2Param.embedInvX_single]
  rfl

@[simp] lemma mvToWeylInvX_Q_X0 :
    mvToWeylInvXQ (MvPolynomial.X 0) = WeylA2InvXParam.X := by
  simp [mvToWeylInvXQ, castWeylIntToQ, WeylA2Param.X, WeylA2InvXParam.X, PolyMonom4.toMonom4]

@[simp] lemma mvToWeylInvX_Q_X1 :
    mvToWeylInvXQ (MvPolynomial.X 1) = WeylA2InvXParam.Q := by
  simp [mvToWeylInvXQ, castWeylIntToQ, WeylA2Param.Q, WeylA2InvXParam.Q, PolyMonom4.toMonom4]

lemma P_mul_mvToWeylInvX (f : MvPolynomial (Fin 2) ℤ) :
    (WeylA2InvXParam.P : WeylA2InvX ℚ) * mvToWeylInvXQ f =
    mvToWeylInvXQ f * WeylA2InvXParam.P + mvToWeylInvXQ (mvDeriv 0 f) := by
  have h := congrArg (WeylA2Param.embedInvX.toRingHom.comp (castWeylIntToQ 1)) (P_mul_mvToWeyl 1 f)
  have hP : (WeylA2Param.embedInvX.toRingHom.comp (castWeylIntToQ 1)) WeylA2Param.P =
      (WeylA2InvXParam.P : WeylA2InvX ℚ) := by
    simp [castWeylIntToQ, WeylA2Param.P, WeylA2InvXParam.P, PolyMonom4.toMonom4]
  simp only [map_mul, map_add, hP, map_one, one_mul] at h
  exact h

lemma Z_mul_mvToWeylInvX (f : MvPolynomial (Fin 2) ℤ) :
    (WeylA2InvXParam.Z : WeylA2InvX ℚ) * mvToWeylInvXQ f =
    mvToWeylInvXQ f * WeylA2InvXParam.Z + mvToWeylInvXQ (mvDeriv 1 f) := by
  have h := congrArg (WeylA2Param.embedInvX.toRingHom.comp (castWeylIntToQ 1)) (Z_mul_mvToWeyl 1 f)
  have hZ : (WeylA2Param.embedInvX.toRingHom.comp (castWeylIntToQ 1)) WeylA2Param.Z =
      (WeylA2InvXParam.Z : WeylA2InvX ℚ) := by
    simp [castWeylIntToQ, WeylA2Param.Z, WeylA2InvXParam.Z, PolyMonom4.toMonom4]
  simp only [map_mul, map_add, hZ, map_one, one_mul] at h
  exact h

lemma X_comm_mvToWeylInvX (f : MvPolynomial (Fin 2) ℤ) :
    (WeylA2InvXParam.X : WeylA2InvX ℚ) * mvToWeylInvXQ f =
    mvToWeylInvXQ f * WeylA2InvXParam.X := by
  rw [← mvToWeylInvX_Q_X0, ← map_mul, ← map_mul, mul_comm]

lemma Xinv_comm_mvToWeylInvX (f : MvPolynomial (Fin 2) ℤ) :
    (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) * mvToWeylInvXQ f =
    mvToWeylInvXQ f * WeylA2InvXParam.Xinv := by
  have hX := X_comm_mvToWeylInvX f
  calc WeylA2InvXParam.Xinv * mvToWeylInvXQ f
      = WeylA2InvXParam.Xinv * mvToWeylInvXQ f * (WeylA2InvXParam.X * WeylA2InvXParam.Xinv) := by
          rw [WeylA2InvXParam.X_mul_Xinv, mul_one]
    _ = WeylA2InvXParam.Xinv * (mvToWeylInvXQ f * WeylA2InvXParam.X) * WeylA2InvXParam.Xinv := by
          simp only [mul_assoc]
    _ = (WeylA2InvXParam.Xinv * WeylA2InvXParam.X) * mvToWeylInvXQ f * WeylA2InvXParam.Xinv := by
          rw [← hX]; simp only [mul_assoc]
    _ = mvToWeylInvXQ f * WeylA2InvXParam.Xinv := by rw [WeylA2InvXParam.Xinv_mul_X, one_mul]

lemma Q_comm_mvToWeylInvX (f : MvPolynomial (Fin 2) ℤ) :
    (WeylA2InvXParam.Q : WeylA2InvX ℚ) * mvToWeylInvXQ f =
    mvToWeylInvXQ f * WeylA2InvXParam.Q := by
  rw [← mvToWeylInvX_Q_X1, ← map_mul, ← map_mul, mul_comm]

lemma X_mul_Xinv_comm :
    (WeylA2InvXParam.X : WeylA2InvX ℚ) * WeylA2InvXParam.Xinv = 1 ∧
    (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) * WeylA2InvXParam.X = 1 :=
  ⟨WeylA2InvXParam.X_mul_Xinv, WeylA2InvXParam.Xinv_mul_X⟩

lemma X_pow_mul_Xinv_pow (n : ℕ) :
    (WeylA2InvXParam.X : WeylA2InvX ℚ) ^ n * WeylA2InvXParam.Xinv ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc WeylA2InvXParam.X,
          WeylA2InvXParam.X_mul_Xinv, one_mul, ih]

lemma Xinv_pow_mul_X_pow (n : ℕ) :
    (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ n * WeylA2InvXParam.X ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc WeylA2InvXParam.Xinv,
          WeylA2InvXParam.Xinv_mul_X, one_mul, ih]

lemma P_mul_Xinv :
    (WeylA2InvXParam.P : WeylA2InvX ℚ) * WeylA2InvXParam.Xinv =
    WeylA2InvXParam.Xinv * WeylA2InvXParam.P - WeylA2InvXParam.Xinv * WeylA2InvXParam.Xinv := by
  have hPX : (WeylA2InvXParam.P : WeylA2InvX ℚ) * WeylA2InvXParam.X =
      WeylA2InvXParam.X * WeylA2InvXParam.P + 1 := by
    have := WeylA2InvXParam.bracket_P_X (R := ℚ) (ħ := (1 : ℚ))
    rw [map_one] at this; exact sub_eq_iff_eq_add'.mp this
  have hXP : (WeylA2InvXParam.X : WeylA2InvX ℚ) * WeylA2InvXParam.P =
      WeylA2InvXParam.P * WeylA2InvXParam.X - 1 := eq_sub_of_add_eq hPX.symm
  calc (WeylA2InvXParam.P : WeylA2InvX ℚ) * WeylA2InvXParam.Xinv
      = (WeylA2InvXParam.Xinv * WeylA2InvXParam.X) * WeylA2InvXParam.P * WeylA2InvXParam.Xinv := by
          rw [WeylA2InvXParam.Xinv_mul_X, one_mul]
    _ = WeylA2InvXParam.Xinv * (WeylA2InvXParam.X * WeylA2InvXParam.P) * WeylA2InvXParam.Xinv := by
          simp only [mul_assoc]
    _ = WeylA2InvXParam.Xinv * (WeylA2InvXParam.P * WeylA2InvXParam.X -
          1) * WeylA2InvXParam.Xinv := by
          rw [hXP]
    _ = WeylA2InvXParam.Xinv * WeylA2InvXParam.P * (WeylA2InvXParam.X * WeylA2InvXParam.Xinv) -
          WeylA2InvXParam.Xinv * WeylA2InvXParam.Xinv := by
          simp only [mul_sub, sub_mul, mul_one, mul_assoc]
    _ = WeylA2InvXParam.Xinv * WeylA2InvXParam.P - WeylA2InvXParam.Xinv * WeylA2InvXParam.Xinv := by
          rw [WeylA2InvXParam.X_mul_Xinv, mul_one]

lemma P_mul_Xinv_pow (n : ℕ) :
    (WeylA2InvXParam.P : WeylA2InvX ℚ) * WeylA2InvXParam.Xinv ^ n =
    WeylA2InvXParam.Xinv ^ n * WeylA2InvXParam.P -
      algebraMap ℚ (WeylA2InvX ℚ) (n : ℚ) * WeylA2InvXParam.Xinv ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ← mul_assoc, ih, sub_mul, mul_assoc, P_mul_Xinv, mul_sub]
      simp only [← mul_assoc, ← pow_succ, Nat.cast_add, Nat.cast_one, map_add, map_one,
                 add_mul, one_mul]
      have hc : (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ (n + 1) * WeylA2InvXParam.Xinv =
          WeylA2InvXParam.Xinv ^ (n + 2) := (pow_succ _ _).symm
      rw [mul_assoc (algebraMap ℚ (WeylA2InvX ℚ) (n : ℚ)), hc]
      abel

lemma Z_comm_Xinv :
    (WeylA2InvXParam.Z : WeylA2InvX ℚ) * WeylA2InvXParam.Xinv =
    WeylA2InvXParam.Xinv * WeylA2InvXParam.Z := by
  calc WeylA2InvXParam.Z * WeylA2InvXParam.Xinv
      = (WeylA2InvXParam.Xinv * WeylA2InvXParam.X) * WeylA2InvXParam.Z * WeylA2InvXParam.Xinv := by
          rw [WeylA2InvXParam.Xinv_mul_X, one_mul]
    _ = WeylA2InvXParam.Xinv * (WeylA2InvXParam.X * WeylA2InvXParam.Z) * WeylA2InvXParam.Xinv := by
          simp only [mul_assoc]
    _ = WeylA2InvXParam.Xinv * (WeylA2InvXParam.Z * WeylA2InvXParam.X) * WeylA2InvXParam.Xinv := by
          rw [WeylA2InvXParam.comm_Z_X]
    _ = WeylA2InvXParam.Xinv * WeylA2InvXParam.Z * (WeylA2InvXParam.X * WeylA2InvXParam.Xinv) := by
          simp only [mul_assoc]
    _ = WeylA2InvXParam.Xinv * WeylA2InvXParam.Z := by rw [WeylA2InvXParam.X_mul_Xinv, mul_one]

lemma Z_comm_Xinv_pow (n : ℕ) :
    (WeylA2InvXParam.Z : WeylA2InvX ℚ) * WeylA2InvXParam.Xinv ^ n =
    WeylA2InvXParam.Xinv ^ n * WeylA2InvXParam.Z := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, Z_comm_Xinv, ← mul_assoc]

lemma Q_comm_Xinv :
    (WeylA2InvXParam.Q : WeylA2InvX ℚ) * WeylA2InvXParam.Xinv =
    WeylA2InvXParam.Xinv * WeylA2InvXParam.Q := by
  calc WeylA2InvXParam.Q * WeylA2InvXParam.Xinv
      = (WeylA2InvXParam.Xinv * WeylA2InvXParam.X) * WeylA2InvXParam.Q * WeylA2InvXParam.Xinv := by
          rw [WeylA2InvXParam.Xinv_mul_X, one_mul]
    _ = WeylA2InvXParam.Xinv * (WeylA2InvXParam.X * WeylA2InvXParam.Q) * WeylA2InvXParam.Xinv := by
          simp only [mul_assoc]
    _ = WeylA2InvXParam.Xinv * (WeylA2InvXParam.Q * WeylA2InvXParam.X) * WeylA2InvXParam.Xinv := by
          rw [WeylA2InvXParam.comm_X_Q]
    _ = WeylA2InvXParam.Xinv * WeylA2InvXParam.Q * (WeylA2InvXParam.X * WeylA2InvXParam.Xinv) := by
          simp only [mul_assoc]
    _ = WeylA2InvXParam.Xinv * WeylA2InvXParam.Q := by rw [WeylA2InvXParam.X_mul_Xinv, mul_one]

lemma Q_comm_Xinv_pow (n : ℕ) :
    (WeylA2InvXParam.Q : WeylA2InvX ℚ) * WeylA2InvXParam.Xinv ^ n =
    WeylA2InvXParam.Xinv ^ n * WeylA2InvXParam.Q := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, Q_comm_Xinv, ← mul_assoc]

lemma Xinv_pow_comm_mvToWeylInvX (n : ℕ) (f : MvPolynomial (Fin 2) ℤ) :
    (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ n * mvToWeylInvXQ f =
    mvToWeylInvXQ f * WeylA2InvXParam.Xinv ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, mul_assoc, Xinv_comm_mvToWeylInvX, ← mul_assoc, ih, mul_assoc]

lemma P_mul_Xinv_pow_mv (n : ℕ) (f : MvPolynomial (Fin 2) ℤ) :
    (WeylA2InvXParam.P : WeylA2InvX ℚ) * (WeylA2InvXParam.Xinv ^ n * mvToWeylInvXQ f) =
    (WeylA2InvXParam.Xinv ^ n * mvToWeylInvXQ f) * WeylA2InvXParam.P +
      WeylA2InvXParam.Xinv ^ n * mvToWeylInvXQ (mvDeriv 0 f) -
      algebraMap ℚ (WeylA2InvX ℚ) (n : ℚ) *
        (WeylA2InvXParam.Xinv ^ (n + 1) * mvToWeylInvXQ f) := by
  rw [← mul_assoc, P_mul_Xinv_pow, sub_mul, mul_assoc, P_mul_mvToWeylInvX, mul_add]
  simp only [mul_assoc]

lemma Z_mul_Xinv_pow_mv (n : ℕ) (f : MvPolynomial (Fin 2) ℤ) :
    (WeylA2InvXParam.Z : WeylA2InvX ℚ) * (WeylA2InvXParam.Xinv ^ n * mvToWeylInvXQ f) =
    (WeylA2InvXParam.Xinv ^ n * mvToWeylInvXQ f) * WeylA2InvXParam.Z +
      WeylA2InvXParam.Xinv ^ n * mvToWeylInvXQ (mvDeriv 1 f) := by
  rw [← mul_assoc, Z_comm_Xinv_pow, mul_assoc, Z_mul_mvToWeylInvX, mul_add, ← mul_assoc]

lemma Xinv_pow_mul_X_pow_cancel {n k : ℕ} (hk : k ≤ n) :
    (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ n * WeylA2InvXParam.X ^ k =
    WeylA2InvXParam.Xinv ^ (n - k) := by
  have hn : n = (n - k) + k := (Nat.sub_add_cancel hk).symm
  conv_lhs => rw [hn, pow_add, mul_assoc, Xinv_pow_mul_X_pow, mul_one]

/-- Specification of the localized involution `tildeTau` on `A₂(ℚ)[x⁻¹]` via cleared
    polynomials `apBp` (`denomTau * x^8 * Ap`) and `azBp` (`denomTau * x^6 * Az`). -/
structure TildeTauData where
  /-- Definition `denomTau` in the DC₂ minimal-quadratic construction. -/
  denomTau : ℤ
  /-- Definition `apBp` in the DC₂ minimal-quadratic construction. -/
  apBp : BPoly
  /-- Definition `azBp` in the DC₂ minimal-quadratic construction. -/
  azBp : BPoly

namespace TildeTauData

/-- Definition `boundOk` in the DC₂ minimal-quadratic construction. -/
def boundOk (td : TildeTauData) : Bool :=
  (td.denomTau ≠ 0) &&
  (td.denomTau.natAbs ≤ pow2E180) &&
  bpolySlotBoundOk td.apBp 7 pow2E180 &&
  bpolySlotBoundOk td.azBp 6 pow2E180

/-- Definition `checkWeyl` in the DC₂ minimal-quadratic construction. -/
def checkWeyl (Bx Bq : ℤ) (td : TildeTauData) : Bool :=
  let az  := bpolyEval Bx Bq td.azBp
  let azx := bpolyEval Bx Bq (bpolyDx td.azBp)
  let azq := bpolyEval Bx Bq (bpolyDq td.azBp)
  let apq := bpolyEval Bx Bq (bpolyDq td.apBp)
  (Bx * Bx * azx - 6 * Bx * az + 2 * azq + apq == 0)

/-- Definition `checkInvol` in the DC₂ minimal-quadratic construction. -/
def checkInvol (Bx Bq : ℤ) (td : TildeTauData) : Bool :=
  let bx5 := intPowNat Bx 5
  let bx6 := Bx * bx5
  let az  := bpolyEval Bx Bq td.azBp
  let ap  := bpolyEval Bx Bq td.apBp
  let t5_az := bpolyEvalT 5 Bx Bq td.azBp
  let t6_ap := bpolyEvalT 6 Bx Bq td.apBp
  (bx5 * az + t5_az == 0) && (t6_ap - bx6 * ap - 2 * bx6 * az == 0)

/-- Computable 6-slot invariance check `tildeTau(op(ħ=1)) = op(ħ=1)` evaluated at `(Bx, Bq)`. -/
def checkFixesOp (Bx Bq : ℤ) (td : TildeTauData) (op : FormalQuadOp) : Bool :=
  let D  := td.denomTau
  let D2 := D * D
  let ap   := bpolyEval Bx Bq td.apBp
  let apx  := bpolyEval Bx Bq (bpolyDx td.apBp)
  let apq  := bpolyEval Bx Bq (bpolyDq td.apBp)
  let az   := bpolyEval Bx Bq td.azBp
  let azx  := bpolyEval Bx Bq (bpolyDx td.azBp)
  let azq  := bpolyEval Bx Bq (bpolyDq td.azBp)
  let bx2  := Bx * Bx
  let bx4  := bx2 * bx2
  let bx6  := bx4 * bx2
  let bx7  := bx6 * Bx
  let bx8  := bx4 * bx4
  let bx9  := bx8 * Bx
  let bx10 := bx8 * bx2
  let bx16 := bx8 * bx8
  let bx22 := bx16 * bx6
  let bx24 := bx22 * bx2
  let bx26 := bx24 * bx2
  let bx30 := bx26 * bx4
  let bx32 := bx30 * bx2
  let bx38 := bx32 * bx6
  let a20 := bpolyEval Bx Bq op.c20
  let a11 := bpolyEval Bx Bq op.c11
  let a02 := bpolyEval Bx Bq op.c02
  let a10 := bpolyEval Bx Bq op.c10h0 + bpolyEval Bx Bq op.c10_1
  let a01 := bpolyEval Bx Bq op.c01h0 + bpolyEval Bx Bq op.c01_1
  let a00 := bpolyEval Bx Bq op.c00h0 + bpolyEval Bx Bq op.c00_1 + bpolyEval Bx Bq op.c00_2
  let ta20 := bpolyEvalT 22 Bx Bq op.c20
  let ta11 := bpolyEvalT 22 Bx Bq op.c11
  let ta02 := bpolyEvalT 22 Bx Bq op.c02
  let ta10 := bpolyEvalT 22 Bx Bq op.c10h0 + bpolyEvalT 22 Bx Bq op.c10_1
  let ta01 := bpolyEvalT 22 Bx Bq op.c01h0 + bpolyEvalT 22 Bx Bq op.c01_1
  let ta00 :=
      bpolyEvalT 22 Bx Bq op.c00h0 + bpolyEvalT 22 Bx Bq op.c00_1 + bpolyEvalT 22 Bx Bq op.c00_2
  let c_tp2_1  := -D * (bx8 * apx - 8 * bx7 * ap) - 2 * D * bx6 * apq + ap * ap
  let c_tptz_1 := -D * (bx10 * azx - 6 * bx9 * az) - 2 * D * bx8 * azq + bx2 * ap * az
  let c_tz2_1  := D * bx10 * azq + bx4 * az * az
  let s20 := ta20 - bx22 * a20
  let s11 := 4 * ta20 - bx2 * ta11 - bx24 * a11
  let s02 := 4 * ta20 - 2 * bx2 * ta11 + bx4 * ta02 - bx26 * a02
  let s10 := -2 * ap * ta20 - bx2 * az * ta11 - D * bx8 * ta10 - D * bx30 * a10
  let s01 := (-4 * D * bx7 - 4 * ap) * ta20 + (bx2 * ap - 2 * bx2 * az) * ta11 +
             2 * bx4 * az * ta02 - 2 * D * bx8 * ta10 + D * bx10 * ta01 - D * bx32 * a01
  let s00 := c_tp2_1 * ta20 + c_tptz_1 * ta11 + c_tz2_1 * ta02 +
             D * bx8 * ap * ta10 + D * bx10 * az * ta01 + D2 * bx16 * ta00 - D2 * bx38 * a00
  (s20 == 0) && (s11 == 0) && (s02 == 0) && (s10 == 0) && (s01 == 0) && (s00 == 0)

noncomputable section

/-- Definition `apMv` in the DC₂ minimal-quadratic construction. -/
def apMv (td : TildeTauData) : MvPolynomial (Fin 2) ℤ := bpolyToMv td.apBp
/-- Definition `azMv` in the DC₂ minimal-quadratic construction. -/
def azMv (td : TildeTauData) : MvPolynomial (Fin 2) ℤ := bpolyToMv td.azBp

/-- Definition `invD` in the DC₂ minimal-quadratic construction. -/
def invD (td : TildeTauData) : WeylA2InvX ℚ :=
  algebraMap ℚ (WeylA2InvX ℚ) ((1 : ℚ) / (td.denomTau : ℚ))

/-- Definition `apEl` in the DC₂ minimal-quadratic construction. -/
def apEl (td : TildeTauData) : WeylA2InvX ℚ :=
  td.invD * (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvXQ td.apMv)

/-- Definition `azEl` in the DC₂ minimal-quadratic construction. -/
def azEl (td : TildeTauData) : WeylA2InvX ℚ :=
  td.invD * (WeylA2InvXParam.Xinv ^ 6 * mvToWeylInvXQ td.azMv)

/-- Definition `tx` in the DC₂ minimal-quadratic construction. -/
def tx : WeylA2InvX ℚ := -WeylA2InvXParam.X
/-- Definition `txinv` in the DC₂ minimal-quadratic construction. -/
def txinv : WeylA2InvX ℚ := -WeylA2InvXParam.Xinv
/-- Definition `tq` in the DC₂ minimal-quadratic construction. -/
def tq : WeylA2InvX ℚ := WeylA2InvXParam.Q + algebraMap ℚ (WeylA2InvX ℚ) 2 * WeylA2InvXParam.Xinv
/-- Definition `tp` in the DC₂ minimal-quadratic construction. -/
def tp (td : TildeTauData) : WeylA2InvX ℚ :=
  -WeylA2InvXParam.P -
      algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z) + td.apEl
/-- Definition `tz` in the DC₂ minimal-quadratic construction. -/
def tz (td : TildeTauData) : WeylA2InvX ℚ := WeylA2InvXParam.Z + td.azEl

-- Commutation helpers for apEl and azEl
private lemma invD_comm (td : TildeTauData) (a : WeylA2InvX ℚ) :
    a * td.invD = td.invD * a := (Algebra.commutes _ _).symm

lemma mul_invD_mul (td : TildeTauData) (a b : WeylA2InvX ℚ) :
    a * (td.invD * b) = td.invD * (a * b) := by
  rw [← mul_assoc, invD_comm, mul_assoc]

lemma mul_alg_mul (c : ℚ) (a b : WeylA2InvX ℚ) :
    a * (algebraMap ℚ (WeylA2InvX ℚ) c * b) = algebraMap ℚ (WeylA2InvX ℚ) c * (a * b) := by
  rw [← mul_assoc, ← Algebra.commutes c a, mul_assoc]

private lemma invD_mul_invD_pull (td : TildeTauData) (a b : WeylA2InvX ℚ) :
    (td.invD * a) * (td.invD * b) = (td.invD * td.invD) * (a * b) := by
  calc (td.invD * a) * (td.invD * b)
      = td.invD * (a * td.invD) * b := by simp only [mul_assoc]
    _ = td.invD * (td.invD * a) * b := by rw [invD_comm]
    _ = (td.invD * td.invD) * (a * b) := by simp only [mul_assoc]

private lemma invX_term_comm (td : TildeTauData) (n : ℕ) (f : MvPolynomial (Fin 2) ℤ)
    (u : WeylA2InvX ℚ)
    (hXi : (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) * u = u * WeylA2InvXParam.Xinv)
    (hf : mvToWeylInvXQ f * u = u * mvToWeylInvXQ f) :
    (td.invD * (WeylA2InvXParam.Xinv ^ n * mvToWeylInvXQ f)) * u =
    u * (td.invD * (WeylA2InvXParam.Xinv ^ n * mvToWeylInvXQ f)) := by
  have hpow : (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ n * u = u * WeylA2InvXParam.Xinv ^ n := by
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, hXi, ← mul_assoc, ih, mul_assoc]
  calc td.invD * (WeylA2InvXParam.Xinv ^ n * mvToWeylInvXQ f) * u
      = td.invD * (WeylA2InvXParam.Xinv ^ n * (mvToWeylInvXQ f * u)) := by simp only [mul_assoc]
    _ = td.invD * ((WeylA2InvXParam.Xinv ^ n * u) * mvToWeylInvXQ f) := by
      rw [hf]; simp only [mul_assoc]
    _ = (td.invD * u) * (WeylA2InvXParam.Xinv ^ n * mvToWeylInvXQ f) := by
      rw [hpow]; simp only [mul_assoc]
    _ = u * (td.invD * (WeylA2InvXParam.Xinv ^ n * mvToWeylInvXQ f)) := by
      rw [← invD_comm]; simp only [mul_assoc]

private lemma Xinv_comm_X :
    (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) * WeylA2InvXParam.X =
    WeylA2InvXParam.X * WeylA2InvXParam.Xinv := by
  rw [WeylA2InvXParam.Xinv_mul_X, WeylA2InvXParam.X_mul_Xinv]

private lemma Ap_el_comm_X (td : TildeTauData) :
    td.apEl * WeylA2InvXParam.X = WeylA2InvXParam.X * td.apEl :=
  invX_term_comm td 8 td.apMv WeylA2InvXParam.X Xinv_comm_X (X_comm_mvToWeylInvX td.apMv).symm

private lemma Az_el_comm_X (td : TildeTauData) :
    td.azEl * WeylA2InvXParam.X = WeylA2InvXParam.X * td.azEl :=
  invX_term_comm td 6 td.azMv WeylA2InvXParam.X Xinv_comm_X (X_comm_mvToWeylInvX td.azMv).symm

private lemma Ap_el_comm_Xinv (td : TildeTauData) :
    td.apEl * WeylA2InvXParam.Xinv = WeylA2InvXParam.Xinv * td.apEl :=
  invX_term_comm td 8 td.apMv WeylA2InvXParam.Xinv rfl (Xinv_comm_mvToWeylInvX td.apMv).symm

private lemma Az_el_comm_Xinv (td : TildeTauData) :
    td.azEl * WeylA2InvXParam.Xinv = WeylA2InvXParam.Xinv * td.azEl :=
  invX_term_comm td 6 td.azMv WeylA2InvXParam.Xinv rfl (Xinv_comm_mvToWeylInvX td.azMv).symm

private lemma Ap_el_comm_Q (td : TildeTauData) :
    td.apEl * WeylA2InvXParam.Q = WeylA2InvXParam.Q * td.apEl :=
  invX_term_comm td 8 td.apMv WeylA2InvXParam.Q Q_comm_Xinv.symm (Q_comm_mvToWeylInvX
      td.apMv).symm

private lemma Az_el_comm_Q (td : TildeTauData) :
    td.azEl * WeylA2InvXParam.Q = WeylA2InvXParam.Q * td.azEl :=
  invX_term_comm td 6 td.azMv WeylA2InvXParam.Q Q_comm_Xinv.symm (Q_comm_mvToWeylInvX
      td.azMv).symm

private lemma Ap_el_comm_Az_el (td : TildeTauData) : td.apEl * td.azEl = td.azEl * td.apEl := by
  unfold apEl azEl
  have hpow : (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ 8 * WeylA2InvXParam.Xinv ^ 6 =
      WeylA2InvXParam.Xinv ^ 6 * WeylA2InvXParam.Xinv ^ 8 := by
        rw [← pow_add, ← pow_add, Nat.add_comm]
  have hmv : mvToWeylInvXQ td.apMv * mvToWeylInvXQ td.azMv =
      mvToWeylInvXQ td.azMv * mvToWeylInvXQ td.apMv := by
    rw [← map_mul, ← map_mul, mul_comm]
  rw [invD_mul_invD_pull, invD_mul_invD_pull]
  apply congrArg ((td.invD * td.invD) * ·)
  calc WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvXQ td.apMv * (WeylA2InvXParam.Xinv ^ 6 *
        mvToWeylInvXQ td.azMv)
      = (WeylA2InvXParam.Xinv ^ 8 * WeylA2InvXParam.Xinv ^ 6) * (mvToWeylInvXQ td.apMv *
          mvToWeylInvXQ td.azMv) := by
          simp only [mul_assoc]
          rw [← mul_assoc (mvToWeylInvXQ td.apMv), ← Xinv_pow_comm_mvToWeylInvX]
          simp only [mul_assoc]
    _ = (WeylA2InvXParam.Xinv ^ 6 * WeylA2InvXParam.Xinv ^ 8) * (mvToWeylInvXQ td.azMv *
          mvToWeylInvXQ td.apMv) := by
          rw [hpow, hmv]
    _ = WeylA2InvXParam.Xinv ^ 6 * mvToWeylInvXQ td.azMv * (WeylA2InvXParam.Xinv ^ 8 *
          mvToWeylInvXQ td.apMv) := by
          simp only [mul_assoc]
          rw [← mul_assoc (mvToWeylInvXQ td.azMv), ← Xinv_pow_comm_mvToWeylInvX]
          simp only [mul_assoc]

private lemma weylRelations_comm_tp_tz {td : TildeTauData}
    (hWp : MvPolynomial.X 0 ^ 2 * mvDeriv 0 td.azMv -
      MvPolynomial.C 6 * (MvPolynomial.X 0 * td.azMv) +
      MvPolynomial.C 2 * mvDeriv 1 td.azMv + mvDeriv 1 td.apMv = 0) :
    td.tp * td.tz = td.tz * td.tp := by
  set Wp : MvPolynomial (Fin 2) ℤ :=
    MvPolynomial.X 0 ^ 2 * mvDeriv 0 td.azMv -
    MvPolynomial.C 6 * (MvPolynomial.X 0 * td.azMv) +
    MvPolynomial.C 2 * mvDeriv 1 td.azMv +
    mvDeriv 1 td.apMv
  unfold tp tz
  apply sub_eq_zero.mp
  have hP_Az : WeylA2InvXParam.P * td.azEl - td.azEl * WeylA2InvXParam.P =
      td.invD * (WeylA2InvXParam.Xinv ^ 6 * mvToWeylInvXQ (mvDeriv 0 td.azMv) -
        algebraMap ℚ _ 6 * (WeylA2InvXParam.Xinv ^ 7 * mvToWeylInvXQ td.azMv)) := by
    unfold azEl
    rw [mul_invD_mul, P_mul_Xinv_pow_mv 6 td.azMv, show ((6 : ℕ) : ℚ) = 6 by norm_num]
    simp only [mul_sub, mul_add, mul_assoc]
    abel
  have hZ_Az : WeylA2InvXParam.Z * td.azEl - td.azEl * WeylA2InvXParam.Z =
      td.invD * (WeylA2InvXParam.Xinv ^ 6 * mvToWeylInvXQ (mvDeriv 1 td.azMv)) := by
    unfold azEl
    rw [mul_invD_mul, Z_mul_Xinv_pow_mv 6 td.azMv, mul_add]
    simp only [mul_assoc]; abel
  have hZ_Ap : WeylA2InvXParam.Z * td.apEl - td.apEl * WeylA2InvXParam.Z =
      td.invD * (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvXQ (mvDeriv 1 td.apMv)) := by
    unfold apEl
    rw [mul_invD_mul, Z_mul_Xinv_pow_mv 8 td.apMv, mul_add]
    simp only [mul_assoc]; abel
  have h2Z : (algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) *
      WeylA2InvXParam.Z =
      WeylA2InvXParam.Z * (algebraMap ℚ (WeylA2InvX ℚ) 2 *
        (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) := by
    rw [mul_alg_mul, ← mul_assoc WeylA2InvXParam.Z, Z_comm_Xinv_pow 2]
    simp only [mul_assoc]
  have h2Z_Az : (algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) *
      td.azEl - td.azEl * (algebraMap ℚ (WeylA2InvX ℚ) 2 *
        (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) =
      td.invD * (algebraMap ℚ _ 2 *
        (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvXQ (mvDeriv 1 td.azMv))) := by
    have hAz_X2 :
        td.azEl * (WeylA2InvXParam.Xinv ^ 2) = WeylA2InvXParam.Xinv ^ 2 * td.azEl := by
      rw [sq, ← mul_assoc, td.Az_el_comm_Xinv, mul_assoc, td.Az_el_comm_Xinv, ← mul_assoc]
    calc (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) * td.azEl -
          td.azEl * (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z))
        = algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv ^ 2 *
            (WeylA2InvXParam.Z * td.azEl - td.azEl * WeylA2InvXParam.Z) := by
            rw [mul_sub]
            have hr : td.azEl *
                (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) =
                algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv ^ 2 *
                  (td.azEl * WeylA2InvXParam.Z) := by
              rw [mul_alg_mul, ← mul_assoc td.azEl, hAz_X2]; simp only [mul_assoc]
            rw [hr]; simp only [mul_assoc]
      _ = algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv ^ 2 *
            (td.invD * (WeylA2InvXParam.Xinv ^ 6 * mvToWeylInvXQ (mvDeriv 1 td.azMv))) := by
            rw [hZ_Az]
      _ = td.invD * (algebraMap ℚ _ 2 *
            (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvXQ (mvDeriv 1 td.azMv))) := by
            rw [mul_invD_mul]
            apply congrArg (td.invD * ·)
            rw [mul_assoc, ← mul_assoc (WeylA2InvXParam.Xinv ^ 2), ← pow_add]
  have hsplit : (-WeylA2InvXParam.P -
        algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z) + td.apEl) *
        (WeylA2InvXParam.Z + td.azEl) -
      (WeylA2InvXParam.Z + td.azEl) *
        (-WeylA2InvXParam.P -
          algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z) + td.apEl) =
      -(WeylA2InvXParam.P * td.azEl - td.azEl * WeylA2InvXParam.P) -
      ((algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) * td.azEl -
        td.azEl * (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z))) -
      (WeylA2InvXParam.Z * td.apEl - td.apEl * WeylA2InvXParam.Z) := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg]
    rw [WeylA2InvXParam.comm_P_Z, h2Z, td.Ap_el_comm_Az_el]
    abel
  rw [hsplit, hP_Az, h2Z_Az, hZ_Ap]
  have hmv0 : mvToWeylInvXQ Wp = 0 := by rw [hWp, map_zero]
  have hexpand : td.invD * (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvXQ Wp) =
      td.invD * (WeylA2InvXParam.Xinv ^ 6 * mvToWeylInvXQ (mvDeriv 0 td.azMv) -
        algebraMap ℚ _ 6 * (WeylA2InvXParam.Xinv ^ 7 * mvToWeylInvXQ td.azMv)) +
      td.invD * (algebraMap ℚ _ 2 *
        (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvXQ (mvDeriv 1 td.azMv))) +
      td.invD * (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvXQ (mvDeriv 1 td.apMv)) := by
    simp only [Wp, map_add, map_sub, map_mul, map_pow, mvToWeylInvX_Q_X0, mvToWeylInvX_Q_C,
               Int.cast_ofNat]
    simp only [mul_add, mul_sub]
    have h82 : (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ 8 * WeylA2InvXParam.X ^ 2 =
        WeylA2InvXParam.Xinv ^ 6 := Xinv_pow_mul_X_pow_cancel (by decide)
    have h81 : (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ 8 * WeylA2InvXParam.X =
        WeylA2InvXParam.Xinv ^ 7 := by
      simpa using Xinv_pow_mul_X_pow_cancel (n := 8) (k := 1) (by decide)
    have h6c : (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ 8 *
        (algebraMap ℚ _ 6 * (WeylA2InvXParam.X * mvToWeylInvXQ td.azMv)) =
        algebraMap ℚ _ 6 * (WeylA2InvXParam.Xinv ^ 7 * mvToWeylInvXQ td.azMv) := by
      rw [mul_alg_mul, ← mul_assoc (WeylA2InvXParam.Xinv ^ 8), h81]
    have h2c : (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ 8 *
        (algebraMap ℚ _ 2 * mvToWeylInvXQ (mvDeriv 1 td.azMv)) =
        algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvXQ (mvDeriv 1 td.azMv)) :=
      mul_alg_mul 2 _ _
    rw [← mul_assoc (WeylA2InvXParam.Xinv ^ 8), h82, h6c, h2c]
  have hzero : td.invD * (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvXQ Wp) = 0 := by
    rw [hmv0, mul_zero, mul_zero]
  rw [hexpand] at hzero
  set tA := td.invD * (WeylA2InvXParam.Xinv ^ 6 * mvToWeylInvXQ (mvDeriv 0 td.azMv) -
    algebraMap ℚ _ 6 * (WeylA2InvXParam.Xinv ^ 7 * mvToWeylInvXQ td.azMv))
  set tB := td.invD * (algebraMap ℚ _ 2 *
    (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvXQ (mvDeriv 1 td.azMv)))
  set tC := td.invD * (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvXQ (mvDeriv 1 td.apMv))
  calc -tA - tB - tC = -(tA + tB + tC) := by abel
    _ = 0 := by rw [hzero, neg_zero]

private lemma weylRelations_comm_tp_tq (td : TildeTauData) : td.tp * tq = tq * td.tp := by
  have hZQ : (WeylA2InvXParam.Z : WeylA2InvX ℚ) * WeylA2InvXParam.Q -
      WeylA2InvXParam.Q * WeylA2InvXParam.Z = 1 := by
    simpa using WeylA2InvXParam.bracket_Z_Q (R := ℚ) (ħ := (1 : ℚ))
  unfold tp tq
  apply sub_eq_zero.mp
  have hP_2Xi : WeylA2InvXParam.P * (algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv) -
      (algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv) * WeylA2InvXParam.P =
      -(algebraMap ℚ (WeylA2InvX ℚ) 2 * WeylA2InvXParam.Xinv ^ 2) := by
    rw [mul_alg_mul, P_mul_Xinv, mul_sub, sq]
    simp only [mul_assoc]; abel
  have h2Z_Q : (algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) *
      WeylA2InvXParam.Q -
      WeylA2InvXParam.Q * (algebraMap ℚ (WeylA2InvX ℚ) 2 *
        (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) =
      algebraMap ℚ (WeylA2InvX ℚ) 2 * WeylA2InvXParam.Xinv ^ 2 := by
    have hr : WeylA2InvXParam.Q * (algebraMap ℚ (WeylA2InvX ℚ) 2 *
        (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) =
        algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv ^ 2 *
          (WeylA2InvXParam.Q * WeylA2InvXParam.Z) := by
      rw [mul_alg_mul, ← mul_assoc WeylA2InvXParam.Q, Q_comm_Xinv_pow 2]; simp only [mul_assoc]
    rw [hr]
    calc algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z) * WeylA2InvXParam.Q -
          algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv ^ 2 * (WeylA2InvXParam.Q * WeylA2InvXParam.Z)
        = algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv ^ 2 *
            (WeylA2InvXParam.Z * WeylA2InvXParam.Q - WeylA2InvXParam.Q * WeylA2InvXParam.Z) := by
            rw [mul_sub]; simp only [mul_assoc]
      _ = algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv ^ 2 := by rw [hZQ, mul_one]
  have h2Z_2Xi : (algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) *
      (algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv) =
      (algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv) *
        (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) := by
    have hpow : (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ 2 * WeylA2InvXParam.Xinv =
        WeylA2InvXParam.Xinv * WeylA2InvXParam.Xinv ^ 2 := by rw [sq, mul_assoc]
    rw [mul_alg_mul, mul_alg_mul]
    apply congrArg (algebraMap ℚ (WeylA2InvX ℚ) 2 * ·)
    rw [mul_assoc (algebraMap ℚ (WeylA2InvX ℚ) 2), mul_assoc (algebraMap ℚ (WeylA2InvX ℚ) 2)]
    apply congrArg (algebraMap ℚ (WeylA2InvX ℚ) 2 * ·)
    rw [mul_assoc, Z_comm_Xinv, ← mul_assoc, hpow, mul_assoc]
  have hAp_2Xi : td.apEl * (algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv) =
      (algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv) * td.apEl := by
    rw [mul_alg_mul, td.Ap_el_comm_Xinv, ← mul_assoc]
  set aP := (WeylA2InvXParam.P : WeylA2InvX ℚ)
  set aQ := (WeylA2InvXParam.Q : WeylA2InvX ℚ)
  set a2Xi := algebraMap ℚ (WeylA2InvX ℚ) 2 * WeylA2InvXParam.Xinv
  set a2Z := algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)
  set aAp := td.apEl
  have hPQ : aP * aQ = aQ * aP := WeylA2InvXParam.comm_P_Q
  have hApQ : aAp * aQ = aQ * aAp := td.Ap_el_comm_Q
  calc (-aP - a2Z + aAp) * (aQ + a2Xi) - (aQ + a2Xi) * (-aP - a2Z + aAp)
      = -(aP * a2Xi - a2Xi * aP) - (a2Z * aQ - aQ * a2Z) := by
          simp only [add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg]
          rw [hPQ, h2Z_2Xi, hApQ, hAp_2Xi]; abel
    _ = 0 := by rw [hP_2Xi, h2Z_Q]; abel

/-- The 6 canonical Weyl relations for `(tx, tq, tp, tz)` follow from `boundOk` + `checkWeyl`. -/
theorem weylRelations_of_kron {td : TildeTauData}
    (hb : td.boundOk = true) (hw : td.checkWeyl kronBX kronBQ = true) :
    WeylA2InvXParam.WeylRelationsParam (1 : ℚ) tx tq td.tp td.tz := by
  unfold boundOk at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  rcases hb with ⟨⟨⟨_, _⟩, hAp_b⟩, hAz_b⟩
  have bAp := bpolySlotBoundOk_sound hAp_b
  have bAz := bpolySlotBoundOk_sound hAz_b
  -- Deduce the cleared polynomial identity `x^2 dx(Az) - 6 x Az + 2 dq(Az) + dq(Ap) = 0`
  set Wp : MvPolynomial (Fin 2) ℤ :=
    MvPolynomial.X 0 ^ 2 * mvDeriv 0 td.azMv -
    MvPolynomial.C 6 * (MvPolynomial.X 0 * td.azMv) +
    MvPolynomial.C 2 * mvDeriv 1 td.azMv +
    mvDeriv 1 td.apMv
  have hWp : Wp = 0 := by
    apply mvPoly2_eq_zero_of_kron Wp
    · refine degQ_add_le (degQ_add_le (degQ_sub_le
        (degQ_X0_pow_mul_le 2 (degQ_mono (D₂ := kronDQ) (degQ_mvDeriv_le 0 bAz.1) (by decide)))
        (degQ_C_mul_le 6 (by
          have h1 := degQ_X0_pow_mul_le 1 (degQ_mono (D₂ := kronDQ) bAz.1 (by decide))
          simpa [azMv] using h1)))
        (degQ_C_mul_le 2 (degQ_mono (D₂ := kronDQ) (degQ_mvDeriv_le 1 bAz.1) (by decide))))
        (degQ_mono (D₂ := kronDQ) (degQ_mvDeriv_le 1 bAp.1) (by decide))
    · have l1 : l1Norm (MvPolynomial.X 0 ^ 2 * mvDeriv 0 td.azMv) ≤ pow2E180 :=
        (l1Norm_X0_pow_mul_le 2 _).trans bAz.2.2.1
      have l2 : l1Norm (MvPolynomial.C 6 * (MvPolynomial.X 0 * td.azMv)) ≤ 6 * pow2E180 := by
        rw [l1Norm_C_mul]
        have hx : l1Norm (MvPolynomial.X 0 * td.azMv) ≤ pow2E180 := by
          have := l1Norm_X0_pow_mul_le 1 td.azMv; simpa using this.trans bAz.2.1
        exact Nat.mul_le_mul_left 6 hx
      have l3 : l1Norm (MvPolynomial.C 2 * mvDeriv 1 td.azMv) ≤ 2 * pow2E180 := by
        rw [l1Norm_C_mul]; exact Nat.mul_le_mul_left 2 bAz.2.2.2.1
      have l4 : l1Norm (mvDeriv 1 td.apMv) ≤ pow2E180 := bAp.2.2.2.1
      have hsub := l1Norm_sub_le (MvPolynomial.X 0 ^ 2 * mvDeriv 0 td.azMv)
        (MvPolynomial.C 6 * (MvPolynomial.X 0 * td.azMv))
      have ha1 := l1Norm_add_le (MvPolynomial.X 0 ^ 2 * mvDeriv 0 td.azMv -
        MvPolynomial.C 6 * (MvPolynomial.X 0 * td.azMv)) (MvPolynomial.C 2 * mvDeriv 1 td.azMv)
      have ha2 := l1Norm_add_le (MvPolynomial.X 0 ^ 2 * mvDeriv 0 td.azMv -
        MvPolynomial.C 6 * (MvPolynomial.X 0 * td.azMv) +
        MvPolynomial.C 2 * mvDeriv 1 td.azMv) (mvDeriv 1 td.apMv)
      have h10 : 10 * pow2E180 < kronM := pow2_180_mul_lt_KRON_M (by decide)
      dsimp only [Wp]; omega
    · unfold checkWeyl at hw
      rw [beq_iff_eq] at hw
      simp only [Wp, apMv, azMv, map_add, map_sub, map_mul, MvPolynomial.eval_X,
                 MvPolynomial.eval_C, Matrix.cons_val_zero, sq]
      rw [← bpolyToMv_dx, ← bpolyToMv_dq, ← bpolyToMv_dq,
          ← bpolyEval_eq_eval, ← bpolyEval_eq_eval, ← bpolyEval_eq_eval, ← bpolyEval_eq_eval]
      linarith
  have hPX : (WeylA2InvXParam.P : WeylA2InvX ℚ) * WeylA2InvXParam.X -
      WeylA2InvXParam.X * WeylA2InvXParam.P = 1 := by
    simpa using WeylA2InvXParam.bracket_P_X (R := ℚ) (ħ := (1 : ℚ))
  have hZQ : (WeylA2InvXParam.Z : WeylA2InvX ℚ) * WeylA2InvXParam.Q -
      WeylA2InvXParam.Q * WeylA2InvXParam.Z = 1 := by
    simpa using WeylA2InvXParam.bracket_Z_Q (R := ℚ) (ħ := (1 : ℚ))
  refine
    { bracket_P_X := ?_
      bracket_Z_Q := ?_
      comm_X_Q := ?_
      comm_P_Z := weylRelations_comm_tp_tz hWp
      comm_P_Q := weylRelations_comm_tp_tq td
      comm_Z_X := ?_ }
  · -- [tp, tx] = 1
    unfold tp tx
    have hZ_X : (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ 2 * WeylA2InvXParam.Z * WeylA2InvXParam.X =
        WeylA2InvXParam.X * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z) := by
      have hX2 : (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ 2 * WeylA2InvXParam.X =
          WeylA2InvXParam.X * WeylA2InvXParam.Xinv ^ 2 := by
        rw [sq, mul_assoc, Xinv_comm_X, ← mul_assoc, Xinv_comm_X, mul_assoc]
      calc WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z * WeylA2InvXParam.X
          = WeylA2InvXParam.Xinv ^ 2 * (WeylA2InvXParam.Z * WeylA2InvXParam.X) := mul_assoc _ _ _
        _ = (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.X) * WeylA2InvXParam.Z := by
            rw [WeylA2InvXParam.comm_Z_X]; simp only [mul_assoc]
        _ = WeylA2InvXParam.X * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z) := by
            rw [hX2, mul_assoc]
    have hc2 : (algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) *
        WeylA2InvXParam.X =
        WeylA2InvXParam.X * (algebraMap ℚ (WeylA2InvX ℚ) 2 *
          (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) := by
      rw [mul_assoc, hZ_X, ← mul_assoc, Algebra.commutes 2 WeylA2InvXParam.X, mul_assoc]
    simp only [map_one, mul_neg, neg_mul, sub_neg_eq_add, add_mul, mul_add, sub_mul, mul_sub,
               neg_neg]
    rw [hc2, td.Ap_el_comm_X, ← hPX]
    abel
  · -- [tz, tq] = 1
    unfold tz tq
    have hZ_2Xi : (WeylA2InvXParam.Z : WeylA2InvX ℚ) * (algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv) =
        (algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv) * WeylA2InvXParam.Z := by
      rw [← mul_assoc, ← Algebra.commutes 2 WeylA2InvXParam.Z, mul_assoc, Z_comm_Xinv, ← mul_assoc]
    have hAz_2Xi : td.azEl * (algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv) =
        (algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv) * td.azEl := by
      rw [← mul_assoc, ← Algebra.commutes 2 td.azEl, mul_assoc, td.Az_el_comm_Xinv, ← mul_assoc]
    simp only [map_one, add_mul, mul_add]
    rw [hZ_2Xi, hAz_2Xi, td.Az_el_comm_Q, ← hZQ]
    abel
  · -- tx * tq = tq * tx
    unfold tx tq
    rw [neg_mul, mul_neg]
    apply congrArg Neg.neg
    rw [mul_add, add_mul, WeylA2InvXParam.comm_X_Q, mul_alg_mul, Xinv_comm_X.symm, mul_assoc]
  · -- tz * tx = tx * tz
    unfold tz tx
    simp only [mul_neg, neg_mul, add_mul, mul_add]
    rw [WeylA2InvXParam.comm_Z_X, td.Az_el_comm_X]
    abel

/-- Induced `ℚ`-algebra endomorphism `tildeTau : A₂(ℚ)[x⁻¹] →ₐ[ℚ] A₂(ℚ)[x⁻¹]`. -/
def toAlgHom {td : TildeTauData}
    (hb : td.boundOk = true) (hw : td.checkWeyl kronBX kronBQ = true) :
    WeylA2InvX ℚ →ₐ[ℚ] WeylA2InvX ℚ :=
  WeylA2InvXParam.liftWeylA2InvXParam tx txinv tq td.tp td.tz
    (by simp [tx, txinv, WeylA2InvXParam.X_mul_Xinv])
    (by simp [tx, txinv, WeylA2InvXParam.Xinv_mul_X])
    (weylRelations_of_kron hb hw)

lemma toAlgHom_X {td : TildeTauData} (hb hw) : td.toAlgHom hb hw WeylA2InvXParam.X = tx :=
  WeylA2InvXParam.liftWeylA2InvXParam_X _ _ _ _ _ _ _ _

lemma toAlgHom_Xinv {td : TildeTauData} (hb hw) : td.toAlgHom hb hw WeylA2InvXParam.Xinv = txinv :=
  WeylA2InvXParam.liftWeylA2InvXParam_Xinv _ _ _ _ _ _ _ _

lemma toAlgHom_Q {td : TildeTauData} (hb hw) : td.toAlgHom hb hw WeylA2InvXParam.Q = tq :=
  WeylA2InvXParam.liftWeylA2InvXParam_Q _ _ _ _ _ _ _ _

lemma toAlgHom_P {td : TildeTauData} (hb hw) : td.toAlgHom hb hw WeylA2InvXParam.P = td.tp :=
  WeylA2InvXParam.liftWeylA2InvXParam_P _ _ _ _ _ _ _ _

lemma toAlgHom_Z {td : TildeTauData} (hb hw) : td.toAlgHom hb hw WeylA2InvXParam.Z = td.tz :=
  WeylA2InvXParam.liftWeylA2InvXParam_Z _ _ _ _ _ _ _ _

/-- Action of `toAlgHom` on `upolyToMv`: cleared by `X^N` to `tauShiftUpoly N u`. -/
lemma toAlgHom_upolyToMv {td : TildeTauData} (hb hw) :
    ∀ (N : ℕ) (u : UPoly), u.length ≤ N + 1 →
      WeylA2InvXParam.X ^ N * td.toAlgHom hb hw (mvToWeylInvXQ (upolyToMv u)) =
      mvToWeylInvXQ (tauShiftUpoly N u)
  | _, [], _ => by simp [upolyToMv, tauShiftUpoly]
  | 0, [a], _ => by
      simp [upolyToMv, tauShiftUpoly]
  | 0, _ :: _ :: _, hlen => by simp at hlen
  | n + 1, a :: as, hlen => by
      have hlen' : as.length ≤ n + 1 := by simp at hlen; omega
      simp only [upolyToMv, tauShiftUpoly, map_add, map_mul, map_pow, mvToWeylInvX_Q_C,
                 mvToWeylInvX_Q_X0, mvToWeylInvX_Q_X1, AlgHom.commutes, td.toAlgHom_Q hb hw]
      rw [mul_add]
      refine congrArg₂ (· + ·) (Algebra.commutes _ _).symm ?_
      have hX_tq : (WeylA2InvXParam.X : WeylA2InvX ℚ) ^ (n + 1) * tq =
          (WeylA2InvXParam.X * WeylA2InvXParam.Q + algebraMap ℚ _ 2) * WeylA2InvXParam.X ^ n := by
        unfold tq
        rw [pow_succ', mul_add, add_mul]
        have h1 : (WeylA2InvXParam.X : WeylA2InvX ℚ) * WeylA2InvXParam.X ^ n * WeylA2InvXParam.Q =
            WeylA2InvXParam.X * WeylA2InvXParam.Q * WeylA2InvXParam.X ^ n := by
          have hcomm : ∀ k : ℕ, (WeylA2InvXParam.X : WeylA2InvX ℚ) ^ k * WeylA2InvXParam.Q =
              WeylA2InvXParam.Q * WeylA2InvXParam.X ^ k := fun k => by
            induction k with
            | zero => simp
            | succ j ih => rw [pow_succ, mul_assoc, WeylA2InvXParam.comm_X_Q, ← mul_assoc, ih,
                mul_assoc]
          rw [mul_assoc, hcomm n, ← mul_assoc]
        have h2 : (WeylA2InvXParam.X : WeylA2InvX ℚ) * WeylA2InvXParam.X ^ n *
            (algebraMap ℚ (WeylA2InvX ℚ) 2 * WeylA2InvXParam.Xinv) =
            algebraMap ℚ (WeylA2InvX ℚ) 2 * WeylA2InvXParam.X ^ n := by
          rw [mul_alg_mul, mul_assoc]
          have hX_Xi : ∀ k : ℕ, (WeylA2InvXParam.X : WeylA2InvX ℚ) ^ k * WeylA2InvXParam.Xinv =
              WeylA2InvXParam.Xinv * WeylA2InvXParam.X ^ k := fun k => by
            induction k with
            | zero => simp
            | succ j ih => rw [pow_succ, mul_assoc, Xinv_comm_X.symm, ← mul_assoc, ih, mul_assoc]
          rw [hX_Xi n, ← mul_assoc WeylA2InvXParam.X, WeylA2InvXParam.X_mul_Xinv, one_mul]
        rw [h1, h2]
      rw [← mul_assoc, hX_tq, mul_assoc, toAlgHom_upolyToMv hb hw n as hlen']
      simp only [Int.cast_ofNat]

/-- Action of `toAlgHom` on `bpolyToMv`: cleared by `X^N` to `tauShiftBpoly N p`. -/
lemma toAlgHom_bpolyToMv {td : TildeTauData} (hb hw) (N : ℕ) :
    ∀ p : BPoly, bpolyMaxQDeg p ≤ N + 1 →
      WeylA2InvXParam.X ^ N * td.toAlgHom hb hw (mvToWeylInvXQ (bpolyToMv p)) =
      mvToWeylInvXQ (tauShiftBpoly N p)
  | [], _ => by simp [bpolyToMv, tauShiftBpoly]
  | row :: rows, hdeg => by
      simp only [bpolyMaxQDeg, max_le_iff] at hdeg
      simp only [bpolyToMv, tauShiftBpoly, map_add, map_mul, map_neg, mvToWeylInvX_Q_X0,
                 td.toAlgHom_X hb hw, tx]
      rw [mul_add, toAlgHom_upolyToMv hb hw N row hdeg.1]
      apply congrArg (mvToWeylInvXQ (tauShiftUpoly N row) + ·)
      have hcomm : (WeylA2InvXParam.X : WeylA2InvX ℚ) ^ N * (-WeylA2InvXParam.X) =
          (-WeylA2InvXParam.X) * WeylA2InvXParam.X ^ N := by
        rw [mul_neg, neg_mul, ← pow_succ, ← pow_succ']
      rw [← mul_assoc, hcomm, mul_assoc, toAlgHom_bpolyToMv hb hw N rows hdeg.2]

lemma toAlgHom_bpolyToMv_inv {td : TildeTauData} (hb hw) (N : ℕ) (p : BPoly)
    (hdeg : bpolyMaxQDeg p ≤ N + 1) :
    td.toAlgHom hb hw (mvToWeylInvXQ (bpolyToMv p)) =
    WeylA2InvXParam.Xinv ^ N * mvToWeylInvXQ (tauShiftBpoly N p) := by
  rw [← toAlgHom_bpolyToMv hb hw N p hdeg, ← mul_assoc, Xinv_pow_mul_X_pow, one_mul]

/-- Involutivity theorem: `tildeTau ∘ tildeTau = id` on `A₂(ℚ)[x⁻¹]`. -/
theorem involutive_of_kron {td : TildeTauData}
    (hb : td.boundOk = true) (hw : td.checkWeyl kronBX kronBQ = true)
    (hi : td.checkInvol kronBX kronBQ = true) :
    (td.toAlgHom hb hw).comp (td.toAlgHom hb hw) = AlgHom.id ℚ (WeylA2InvX ℚ) := by
  have hb' := hb
  unfold boundOk at hb'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb'
  rcases hb' with ⟨⟨⟨_, _⟩, hAp_b⟩, hAz_b⟩
  have hAp_deg : bpolyMaxQDeg td.apBp ≤ 7 := by
    unfold bpolySlotBoundOk at hAp_b
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hAp_b; exact hAp_b.1.1.1.1.1.1
  have hAz_deg : bpolyMaxQDeg td.azBp ≤ 6 := by
    unfold bpolySlotBoundOk at hAz_b
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hAz_b; exact hAz_b.1.1.1.1.1.1
  have bAp := bpolySlotBoundOk_sound hAp_b
  have bAz := bpolySlotBoundOk_sound hAz_b
  have hAp_l1 : bpolyL1 td.apBp ≤ pow2E180 := by
    unfold bpolySlotBoundOk at hAp_b
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hAp_b; exact hAp_b.1.1.1.1.1.2
  have hAz_l1 : bpolyL1 td.azBp ≤ pow2E180 := by
    unfold bpolySlotBoundOk at hAz_b
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hAz_b; exact hAz_b.1.1.1.1.1.2
  unfold checkInvol at hi
  simp only [Bool.and_eq_true, beq_iff_eq] at hi
  rcases hi with ⟨hi_z, hi_p⟩
  -- Deduce `x^5 Az + T_5(Az) = 0`
  set Iz : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0 ^ 5 * td.azMv + tauShiftBpoly 5 td.azBp
  have hIz : Iz = 0 := by
    apply mvPoly2_eq_zero_of_kron Iz
    · exact degQ_add_le (degQ_X0_pow_mul_le 5 (degQ_mono (D₂ := kronDQ) bAz.1 (by decide)))
        (degQ_mono (D₂ := kronDQ) (degQ_tauShiftBpoly_le 5 td.azBp) (by decide))
    · have l1 := (l1Norm_X0_pow_mul_le 5 td.azMv).trans bAz.2.1
      have l2 := (l1Norm_tauShiftBpoly_le 5 td.azBp).trans (Nat.mul_le_mul_left (3 ^ 5) hAz_l1)
      have ha := l1Norm_add_le (MvPolynomial.X 0 ^ 5 * td.azMv) (tauShiftBpoly 5 td.azBp)
      have hbig : (1 + 3 ^ 5) * pow2E180 < kronM := pow2_180_mul_lt_KRON_M (by decide)
      dsimp only [Iz]; omega
    · simp only [Iz, azMv, map_add, map_mul, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero]
      rw [← bpolyEval_eq_eval, ← bpolyEvalT_eq_eval 5 kronBX kronBQ td.azBp hAz_deg,
          ← intPowNat_eq_pow]
      exact hi_z
  -- Deduce `T_6(Ap) - x^6 Ap - 2 x^6 Az = 0`
  set Ip : MvPolynomial (Fin 2) ℤ :=
    tauShiftBpoly 6 td.apBp - MvPolynomial.X 0 ^ 6 * td.apMv -
    MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 6 * td.azMv)
  have hIp : Ip = 0 := by
    apply mvPoly2_eq_zero_of_kron Ip
    · exact degQ_sub_le (degQ_sub_le (degQ_mono (D₂ :=
        kronDQ) (degQ_tauShiftBpoly_le 6 td.apBp) (by decide))
        (degQ_X0_pow_mul_le 6 (degQ_mono (D₂ := kronDQ) bAp.1 (by decide))))
        (degQ_C_mul_le 2 (degQ_X0_pow_mul_le 6 (degQ_mono (D₂ := kronDQ) bAz.1 (by decide))))
    · have l1 := (l1Norm_tauShiftBpoly_le 6 td.apBp).trans (Nat.mul_le_mul_left (3 ^ 6) hAp_l1)
      have l2 := (l1Norm_X0_pow_mul_le 6 td.apMv).trans bAp.2.1
      have l3 : l1Norm (MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 6 * td.azMv)) ≤ 2 * pow2E180 := by
        rw [l1Norm_C_mul]; exact Nat.mul_le_mul_left 2 ((l1Norm_X0_pow_mul_le 6 _).trans bAz.2.1)
      have hs1 := l1Norm_sub_le (tauShiftBpoly 6 td.apBp) (MvPolynomial.X 0 ^ 6 * td.apMv)
      have hs2 := l1Norm_sub_le (tauShiftBpoly 6 td.apBp - MvPolynomial.X 0 ^ 6 * td.apMv)
        (MvPolynomial.C 2 * (MvPolynomial.X 0 ^ 6 * td.azMv))
      have hbig : (3 ^ 6 + 3) * pow2E180 < kronM := pow2_180_mul_lt_KRON_M (by decide)
      dsimp only [Ip]; omega
    · simp only [Ip, apMv, azMv, map_sub, map_mul, map_pow, MvPolynomial.eval_X,
                 MvPolynomial.eval_C, Matrix.cons_val_zero]
      rw [← bpolyEval_eq_eval, ← bpolyEval_eq_eval,
          ← bpolyEvalT_eq_eval 6 kronBX kronBQ td.apBp hAp_deg]
      have h6 : kronBX ^ 6 = kronBX * intPowNat kronBX 5 := by
        rw [intPowNat_eq_pow, ← pow_succ']
      rw [h6]; linarith
  -- Check agreement on all 4 generators X, Q, P, Z via `algHom_ext_gens`
  set τ := td.toAlgHom hb hw
  apply WeylA2InvXParam.algHom_ext_gens
  · -- X
    simp only [AlgHom.comp_apply, AlgHom.id_apply, τ, td.toAlgHom_X hb hw, tx, map_neg, neg_neg]
  · -- Q
    simp only [AlgHom.comp_apply, AlgHom.id_apply, τ, td.toAlgHom_Q hb hw, tq, map_add, map_mul,
               AlgHom.commutes, td.toAlgHom_Xinv hb hw, txinv, mul_neg]
    abel
  · -- P
    simp only [AlgHom.comp_apply, AlgHom.id_apply, τ, td.toAlgHom_P hb hw, tp, map_add, map_sub,
               map_neg, map_mul, map_pow, AlgHom.commutes, td.toAlgHom_Xinv hb hw,
               td.toAlgHom_Z hb hw, txinv, tz, even_two.neg_pow]
    have htau_Ap : τ td.apEl =
        td.invD * (WeylA2InvXParam.Xinv ^ 14 * mvToWeylInvXQ (tauShiftBpoly 6 td.apBp)) := by
      unfold apEl apMv
      simp only [map_mul, map_pow, τ, invD, AlgHom.commutes, td.toAlgHom_Xinv hb hw, txinv,
                 (by decide : Even 8).neg_pow]
      rw [td.toAlgHom_bpolyToMv_inv hb hw 6 td.apBp hAp_deg]
      apply congrArg (td.invD * ·)
      rw [← mul_assoc, ← pow_add]
    rw [htau_Ap]
    have hmv0 : mvToWeylInvXQ Ip = 0 := by rw [hIp, map_zero]
    have hAp_id : td.invD * (WeylA2InvXParam.Xinv ^ 14 *
        mvToWeylInvXQ (tauShiftBpoly 6 td.apBp)) -
        td.apEl - algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * td.azEl) = 0 := by
      have hexp : td.invD * (WeylA2InvXParam.Xinv ^ 14 * mvToWeylInvXQ Ip) =
          td.invD * (WeylA2InvXParam.Xinv ^ 14 * mvToWeylInvXQ (tauShiftBpoly 6 td.apBp)) -
          td.apEl - algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * td.azEl) := by
        simp only [Ip, map_sub, map_mul, map_pow, mvToWeylInvX_Q_X0, mvToWeylInvX_Q_C,
            Int.cast_ofNat,
                   mul_sub, apEl, azEl]
        have h146 : (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ 14 * WeylA2InvXParam.X ^ 6 =
            WeylA2InvXParam.Xinv ^ 8 := Xinv_pow_mul_X_pow_cancel (by decide)
        have h2c : (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ 14 *
            (algebraMap ℚ _ 2 * (WeylA2InvXParam.X ^ 6 * mvToWeylInvXQ td.azMv)) =
            algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvXQ td.azMv) := by
          rw [mul_alg_mul, ← mul_assoc (WeylA2InvXParam.Xinv ^ 14), h146]
        have hAz2 : algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 *
            (td.invD * (WeylA2InvXParam.Xinv ^ 6 * mvToWeylInvXQ td.azMv))) =
            td.invD * (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 8 *
                mvToWeylInvXQ td.azMv)) := by
          rw [mul_invD_mul, mul_invD_mul]
          apply congrArg (td.invD * ·)
          apply congrArg (algebraMap ℚ (WeylA2InvX ℚ) 2 * ·)
          rw [← mul_assoc (WeylA2InvXParam.Xinv ^ 2), ← pow_add]
        rw [← mul_assoc (WeylA2InvXParam.Xinv ^ 14), h146, h2c, hAz2]
      rw [← hexp, hmv0, mul_zero, mul_zero]
    calc -(-WeylA2InvXParam.P -
            algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z) + td.apEl) -
          algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * (WeylA2InvXParam.Z + td.azEl)) +
          td.invD * (WeylA2InvXParam.Xinv ^ 14 * mvToWeylInvXQ (tauShiftBpoly 6 td.apBp))
        = WeylA2InvXParam.P +
          (td.invD * (WeylA2InvXParam.Xinv ^ 14 * mvToWeylInvXQ (tauShiftBpoly 6 td.apBp)) -
            td.apEl - algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * td.azEl)) := by
            simp only [mul_add]
            set p0 := (WeylA2InvXParam.P : WeylA2InvX ℚ)
            set p1 := algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)
            set p2 := td.apEl
            set p3 := algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 2 * td.azEl)
            set p4 :=
                td.invD * (WeylA2InvXParam.Xinv ^ 14 * mvToWeylInvXQ (tauShiftBpoly 6 td.apBp))
            abel
      _ = WeylA2InvXParam.P := by rw [hAp_id, add_zero]
  · -- Z
    simp only [AlgHom.comp_apply, AlgHom.id_apply, τ, td.toAlgHom_Z hb hw, tz, map_add]
    have htau_Az : τ td.azEl =
        td.invD * (WeylA2InvXParam.Xinv ^ 11 * mvToWeylInvXQ (tauShiftBpoly 5 td.azBp)) := by
      unfold azEl azMv
      simp only [map_mul, map_pow, τ, invD, AlgHom.commutes, td.toAlgHom_Xinv hb hw, txinv,
                 (by decide : Even 6).neg_pow]
      rw [td.toAlgHom_bpolyToMv_inv hb hw 5 td.azBp hAz_deg]
      apply congrArg (td.invD * ·)
      rw [← mul_assoc, ← pow_add]
    rw [htau_Az]
    have hmv0 : mvToWeylInvXQ Iz = 0 := by rw [hIz, map_zero]
    have hAz_id : td.azEl +
        td.invD * (WeylA2InvXParam.Xinv ^ 11 * mvToWeylInvXQ (tauShiftBpoly 5 td.azBp)) = 0 := by
      have hexp : td.invD * (WeylA2InvXParam.Xinv ^ 11 * mvToWeylInvXQ Iz) =
          td.azEl +
          td.invD * (WeylA2InvXParam.Xinv ^ 11 * mvToWeylInvXQ (tauShiftBpoly 5 td.azBp)) := by
        simp only [Iz, map_add, map_mul, map_pow, mvToWeylInvX_Q_X0, mul_add, azEl]
        have h115 : (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ 11 * WeylA2InvXParam.X ^ 5 =
            WeylA2InvXParam.Xinv ^ 6 := Xinv_pow_mul_X_pow_cancel (by decide)
        rw [← mul_assoc (WeylA2InvXParam.Xinv ^ 11), h115]
      rw [← hexp, hmv0, mul_zero, mul_zero]
    rw [add_assoc, hAz_id, add_zero]

-- Cleared constant-slot polynomials for `tp^2`, `tp*tz`, `tz^2` (cleared by `denomTau^2 * x^16`)
/-- Definition `c_tp2_1` in the DC₂ minimal-quadratic construction. -/
def c_tp2_1 (td : TildeTauData) : MvPolynomial (Fin 2) ℤ :=
  -MvPolynomial.C td.denomTau * (MvPolynomial.X 0 ^ 8 * mvDeriv 0 td.apMv -
    MvPolynomial.C 8 * (MvPolynomial.X 0 ^ 7 * td.apMv)) -
  MvPolynomial.C (2 * td.denomTau) * (MvPolynomial.X 0 ^ 6 * mvDeriv 1 td.apMv) +
  td.apMv * td.apMv

/-- Definition `c_tptz_1` in the DC₂ minimal-quadratic construction. -/
def c_tptz_1 (td : TildeTauData) : MvPolynomial (Fin 2) ℤ :=
  -MvPolynomial.C td.denomTau * (MvPolynomial.X 0 ^ 10 * mvDeriv 0 td.azMv -
    MvPolynomial.C 6 * (MvPolynomial.X 0 ^ 9 * td.azMv)) -
  MvPolynomial.C (2 * td.denomTau) * (MvPolynomial.X 0 ^ 8 * mvDeriv 1 td.azMv) +
  MvPolynomial.X 0 ^ 2 * (td.apMv * td.azMv)

/-- Definition `c_tz2_1` in the DC₂ minimal-quadratic construction. -/
def c_tz2_1 (td : TildeTauData) : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.C td.denomTau * (MvPolynomial.X 0 ^ 10 * mvDeriv 1 td.azMv) +
  MvPolynomial.X 0 ^ 4 * (td.azMv * td.azMv)

lemma invD_mul_D (td : TildeTauData) (hD : (td.denomTau : ℚ) ≠ 0) :
    td.invD * algebraMap ℚ (WeylA2InvX ℚ) (td.denomTau : ℚ) = 1 := by
  unfold invD
  rw [← map_mul, one_div_mul_cancel hD, map_one]

lemma invD_sq_mul_D (td : TildeTauData) (hD : (td.denomTau : ℚ) ≠ 0) :
    (td.invD * td.invD) * algebraMap ℚ (WeylA2InvX ℚ) (td.denomTau : ℚ) = td.invD := by
  rw [mul_assoc, invD_mul_D td hD, mul_one]

lemma Xinv_pow_mul_alg_X_pow (n k : ℕ) (hk : k ≤ n) (c : ℚ) (u : WeylA2InvX ℚ) :
    (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ n *
      (algebraMap ℚ (WeylA2InvX ℚ) c * (WeylA2InvXParam.X ^ k * u)) =
    algebraMap ℚ (WeylA2InvX ℚ) c * (WeylA2InvXParam.Xinv ^ (n - k) * u) := by
  rw [mul_alg_mul, ← mul_assoc (WeylA2InvXParam.Xinv ^ n), Xinv_pow_mul_X_pow_cancel hk]

lemma Xinv_pow_mul_alg2_X_pow (n k : ℕ) (hk : k ≤ n) (c₁ c₂ : ℚ) (u : WeylA2InvX ℚ) :
    (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ n *
      ((algebraMap ℚ (WeylA2InvX ℚ) c₁ * algebraMap ℚ (WeylA2InvX ℚ) c₂) *
          (WeylA2InvXParam.X ^ k * u)) =
    (algebraMap ℚ (WeylA2InvX ℚ) c₁ * algebraMap ℚ (WeylA2InvX ℚ) c₂) *
      (WeylA2InvXParam.Xinv ^ (n - k) * u) := by
  rw [← map_mul, Xinv_pow_mul_alg_X_pow n k hk, map_mul]

private lemma invD_sq_Xinv16_mul_mv (td : TildeTauData) (k : ℕ) (hk : k ≤ 16)
    (c : ℚ) (f : MvPolynomial (Fin 2) ℤ) :
    (td.invD * td.invD) * (WeylA2InvXParam.Xinv ^ 16 *
      (algebraMap ℚ (WeylA2InvX ℚ) c * (WeylA2InvXParam.X ^ k * mvToWeylInvXQ f))) =
    (td.invD * td.invD * algebraMap ℚ (WeylA2InvX ℚ) c) *
      (WeylA2InvXParam.Xinv ^ (16 - k) * mvToWeylInvXQ f) := by
  rw [Xinv_pow_mul_alg_X_pow 16 k hk, ← mul_assoc]

private lemma Az_el_sq (td : TildeTauData) :
    td.azEl * td.azEl =
    (td.invD * td.invD) * (WeylA2InvXParam.Xinv ^ 12 * mvToWeylInvXQ (td.azMv * td.azMv)) := by
  unfold azEl
  rw [invD_mul_invD_pull, map_mul]
  apply congrArg ((td.invD * td.invD) * ·)
  calc WeylA2InvXParam.Xinv ^ 6 * mvToWeylInvXQ td.azMv * (WeylA2InvXParam.Xinv ^ 6 *
        mvToWeylInvXQ td.azMv)
      = (WeylA2InvXParam.Xinv ^ 6 * WeylA2InvXParam.Xinv ^ 6) * (mvToWeylInvXQ td.azMv *
          mvToWeylInvXQ td.azMv) := by
          simp only [mul_assoc]
          rw [← mul_assoc (mvToWeylInvXQ td.azMv), ← Xinv_pow_comm_mvToWeylInvX]
          simp only [mul_assoc]
    _ = _ := by rw [← pow_add]

private lemma Ap_el_mul_Az_el (td : TildeTauData) :
    td.apEl * td.azEl =
    (td.invD * td.invD) * (WeylA2InvXParam.Xinv ^ 14 * mvToWeylInvXQ (td.apMv * td.azMv)) := by
  unfold apEl azEl
  rw [invD_mul_invD_pull, map_mul]
  apply congrArg ((td.invD * td.invD) * ·)
  calc WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvXQ td.apMv * (WeylA2InvXParam.Xinv ^ 6 *
        mvToWeylInvXQ td.azMv)
      = (WeylA2InvXParam.Xinv ^ 8 * WeylA2InvXParam.Xinv ^ 6) * (mvToWeylInvXQ td.apMv *
          mvToWeylInvXQ td.azMv) := by
          simp only [mul_assoc]
          rw [← mul_assoc (mvToWeylInvXQ td.apMv), ← Xinv_pow_comm_mvToWeylInvX]
          simp only [mul_assoc]
    _ = _ := by rw [← pow_add]

private lemma Ap_el_sq (td : TildeTauData) :
    td.apEl * td.apEl =
    (td.invD * td.invD) * (WeylA2InvXParam.Xinv ^ 16 * mvToWeylInvXQ (td.apMv * td.apMv)) := by
  unfold apEl
  rw [invD_mul_invD_pull, map_mul]
  apply congrArg ((td.invD * td.invD) * ·)
  calc WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvXQ td.apMv * (WeylA2InvXParam.Xinv ^ 8 *
        mvToWeylInvXQ td.apMv)
      = (WeylA2InvXParam.Xinv ^ 8 * WeylA2InvXParam.Xinv ^ 8) * (mvToWeylInvXQ td.apMv *
          mvToWeylInvXQ td.apMv) := by
          simp only [mul_assoc]
          rw [← mul_assoc (mvToWeylInvXQ td.apMv), ← Xinv_pow_comm_mvToWeylInvX]
          simp only [mul_assoc]
    _ = _ := by rw [← pow_add]

lemma tz_sq_normal (td : TildeTauData) (hD : (td.denomTau : ℚ) ≠ 0) :
    td.tz * td.tz =
    WeylA2InvXParam.Z * WeylA2InvXParam.Z +
    (algebraMap ℚ _ 2 * td.azEl) * WeylA2InvXParam.Z +
    (td.invD * td.invD) * (WeylA2InvXParam.Xinv ^ 16 * mvToWeylInvXQ td.c_tz2_1) := by
  have hZ_Az : WeylA2InvXParam.Z * td.azEl =
      td.azEl * WeylA2InvXParam.Z +
        td.invD * (WeylA2InvXParam.Xinv ^ 6 * mvToWeylInvXQ (mvDeriv 1 td.azMv)) := by
    unfold azEl
    rw [mul_invD_mul, Z_mul_Xinv_pow_mv 6 td.azMv, mul_add]
    simp only [mul_assoc]
  have hc : (td.invD * td.invD) * (WeylA2InvXParam.Xinv ^ 16 * mvToWeylInvXQ td.c_tz2_1) =
      td.invD * (WeylA2InvXParam.Xinv ^ 6 * mvToWeylInvXQ (mvDeriv 1 td.azMv)) +
          td.azEl * td.azEl := by
    rw [td.Az_el_sq]
    simp only [c_tz2_1, map_add, map_mul, map_pow, mvToWeylInvX_Q_C, mvToWeylInvX_Q_X0, mul_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [invD_sq_Xinv16_mul_mv td 10 (by decide), invD_sq_mul_D td hD]
    · apply congrArg ((td.invD * td.invD) * ·)
      rw [← mul_assoc (WeylA2InvXParam.Xinv ^ 16), Xinv_pow_mul_X_pow_cancel (by decide)]
  unfold tz
  rw [hc]
  simp only [add_mul, mul_add, hZ_Az]
  have h2 : (algebraMap ℚ (WeylA2InvX ℚ) 2 * td.azEl) * WeylA2InvXParam.Z =
      td.azEl * WeylA2InvXParam.Z + td.azEl * WeylA2InvXParam.Z := by
    have : (2 : ℚ) = 1 + 1 := by norm_num
    rw [this, map_add, map_one, add_mul, one_mul, add_mul]
  rw [h2]
  set z2 := (WeylA2InvXParam.Z : WeylA2InvX ℚ) * WeylA2InvXParam.Z
  set azZ := td.azEl * WeylA2InvXParam.Z
  set dAz := td.invD * (WeylA2InvXParam.Xinv ^ 6 * mvToWeylInvXQ (mvDeriv 1 td.azMv))
  set az2 := td.azEl * td.azEl
  abel

lemma tp_mul_tz_normal (td : TildeTauData) (hD : (td.denomTau : ℚ) ≠ 0) :
    td.tp * td.tz =
    -(WeylA2InvXParam.P * WeylA2InvXParam.Z) +
    (-(algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv ^ 2)) * (WeylA2InvXParam.Z * WeylA2InvXParam.Z) +
    (-td.azEl) * WeylA2InvXParam.P +
    (td.apEl - algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * td.azEl)) * WeylA2InvXParam.Z +
    (td.invD * td.invD) * (WeylA2InvXParam.Xinv ^ 16 * mvToWeylInvXQ td.c_tptz_1) := by
  have hP_Az : WeylA2InvXParam.P * td.azEl =
      td.azEl * WeylA2InvXParam.P +
        (td.invD * (WeylA2InvXParam.Xinv ^ 6 * mvToWeylInvXQ (mvDeriv 0 td.azMv)) -
          td.invD * (algebraMap ℚ _ 6 * (WeylA2InvXParam.Xinv ^ 7 * mvToWeylInvXQ td.azMv))) := by
    unfold azEl
    rw [mul_invD_mul, P_mul_Xinv_pow_mv 6 td.azMv]
    simp only [mul_sub, mul_add, mul_assoc]
    have hc6 : ((6 : ℕ) : ℚ) = 6 := by norm_num
    rw [hc6]
    set t1 := td.invD * (WeylA2InvXParam.Xinv ^ 6 * (mvToWeylInvXQ td.azMv * WeylA2InvXParam.P))
    set t2 := td.invD * (WeylA2InvXParam.Xinv ^ 6 * mvToWeylInvXQ (mvDeriv 0 td.azMv))
    set t3 :=
        td.invD * (algebraMap ℚ (WeylA2InvX ℚ) 6 * (WeylA2InvXParam.Xinv ^ 7 *
            mvToWeylInvXQ td.azMv))
    abel
  have hZ_Az : WeylA2InvXParam.Z * td.azEl =
      td.azEl * WeylA2InvXParam.Z +
        td.invD * (WeylA2InvXParam.Xinv ^ 6 * mvToWeylInvXQ (mvDeriv 1 td.azMv)) := by
    unfold azEl
    rw [mul_invD_mul, Z_mul_Xinv_pow_mv 6 td.azMv, mul_add]
    simp only [mul_assoc]
  have h2Z_Az : (algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 2 *
      WeylA2InvXParam.Z)) * td.azEl =
      (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * td.azEl)) * WeylA2InvXParam.Z +
      td.invD * (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 8 *
          mvToWeylInvXQ (mvDeriv 1 td.azMv))) := by
    calc algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z) * td.azEl
        = algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * (WeylA2InvXParam.Z * td.azEl)) := by
            simp only [mul_assoc]
      _ = algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * td.azEl) * WeylA2InvXParam.Z +
          algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 *
            (td.invD * (WeylA2InvXParam.Xinv ^ 6 * mvToWeylInvXQ (mvDeriv 1 td.azMv)))) := by
            rw [hZ_Az, mul_add, mul_add]; simp only [mul_assoc]
      _ = _ := by
            refine congrArg₂ (· + ·) rfl ?_
            rw [mul_invD_mul, mul_invD_mul]
            apply congrArg (td.invD * ·)
            apply congrArg (algebraMap ℚ (WeylA2InvX ℚ) 2 * ·)
            rw [← mul_assoc (WeylA2InvXParam.Xinv ^ 2), ← pow_add]
  have hc : (td.invD * td.invD) * (WeylA2InvXParam.Xinv ^ 16 * mvToWeylInvXQ td.c_tptz_1) =
      -(td.invD * (WeylA2InvXParam.Xinv ^ 6 * mvToWeylInvXQ (mvDeriv 0 td.azMv)) -
        td.invD * (algebraMap ℚ _ 6 * (WeylA2InvXParam.Xinv ^ 7 * mvToWeylInvXQ td.azMv))) -
      td.invD * (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 8 *
          mvToWeylInvXQ (mvDeriv 1 td.azMv))) +
      td.apEl * td.azEl := by
    rw [td.Ap_el_mul_Az_el]
    simp only [c_tptz_1, map_add, map_sub, map_mul, map_neg, map_pow, mvToWeylInvX_Q_C,
               mvToWeylInvX_Q_X0, Int.cast_ofNat, mul_add, mul_sub, mul_neg, neg_mul]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine congrArg₂ (· - ·) ?_ ?_
      · have hneg_sub : ∀ x y : WeylA2InvX ℚ, -x - -y = -(x - y) := fun x y => by abel
        rw [hneg_sub]
        apply congrArg Neg.neg
        refine congrArg₂ (· - ·) ?_ ?_
        · rw [invD_sq_Xinv16_mul_mv td 10 (by decide), invD_sq_mul_D td hD]
        · have h16_9 : (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ 16 *
              (algebraMap ℚ _ (td.denomTau : ℚ) * (algebraMap ℚ _ 6 *
                (WeylA2InvXParam.X ^ 9 * mvToWeylInvXQ td.azMv))) =
              algebraMap ℚ _ (td.denomTau : ℚ) * (algebraMap ℚ _ 6 *
                (WeylA2InvXParam.Xinv ^ 7 * mvToWeylInvXQ td.azMv)) := by
            rw [mul_alg_mul, mul_alg_mul, ← mul_assoc (WeylA2InvXParam.Xinv ^ 16),
                Xinv_pow_mul_X_pow_cancel (by decide)]
          rw [h16_9, ← mul_assoc (td.invD * td.invD), invD_sq_mul_D td hD]
      · rw [← map_mul, invD_sq_Xinv16_mul_mv td 8 (by decide), mul_comm (2 : ℚ), map_mul,
            ← mul_assoc (td.invD * td.invD), invD_sq_mul_D td hD, mul_assoc]
    · apply congrArg ((td.invD * td.invD) * ·)
      rw [← mul_assoc (WeylA2InvXParam.Xinv ^ 16), Xinv_pow_mul_X_pow_cancel (by decide)]
  unfold tp tz
  rw [hc]
  simp only [add_mul, mul_add, sub_mul, neg_mul]
  rw [hP_Az, h2Z_Az]
  simp only [mul_assoc]
  set tPZ := (WeylA2InvXParam.P : WeylA2InvX ℚ) * WeylA2InvXParam.Z
  set t2ZZ :=
      algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 2 * (WeylA2InvXParam.Z *
          WeylA2InvXParam.Z))
  set tAzP := td.azEl * WeylA2InvXParam.P
  set tApZ := td.apEl * WeylA2InvXParam.Z
  set t2AzZ :=
      algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 2 * (td.azEl * WeylA2InvXParam.Z))
  set tD0a := td.invD * (WeylA2InvXParam.Xinv ^ 6 * mvToWeylInvXQ (mvDeriv 0 td.azMv))
  set tD0b :=
      td.invD * (algebraMap ℚ (WeylA2InvX ℚ) 6 * (WeylA2InvXParam.Xinv ^ 7 *
          mvToWeylInvXQ td.azMv))
  set tD1 :=
      td.invD * (algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 8 *
          mvToWeylInvXQ (mvDeriv 1 td.azMv)))
  set tApAz := td.apEl * td.azEl
  abel

lemma tp_sq_normal (td : TildeTauData) (hD : (td.denomTau : ℚ) ≠ 0) :
    td.tp * td.tp =
    WeylA2InvXParam.P * WeylA2InvXParam.P +
    (algebraMap ℚ _ 4 * WeylA2InvXParam.Xinv ^ 2) * (WeylA2InvXParam.P * WeylA2InvXParam.Z) +
    (algebraMap ℚ _ 4 * WeylA2InvXParam.Xinv ^ 4) * (WeylA2InvXParam.Z * WeylA2InvXParam.Z) +
    (-(algebraMap ℚ _ 2 * td.apEl)) * WeylA2InvXParam.P +
    (-(algebraMap ℚ _ 4 * WeylA2InvXParam.Xinv ^ 3) -
      algebraMap ℚ _ 4 * (WeylA2InvXParam.Xinv ^ 2 * td.apEl)) * WeylA2InvXParam.Z +
    (td.invD * td.invD) * (WeylA2InvXParam.Xinv ^ 16 * mvToWeylInvXQ td.c_tp2_1) := by
  have hP_Ap : WeylA2InvXParam.P * td.apEl =
      td.apEl * WeylA2InvXParam.P +
        (td.invD * (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvXQ (mvDeriv 0 td.apMv)) -
          td.invD * (algebraMap ℚ _ 8 * (WeylA2InvXParam.Xinv ^ 9 * mvToWeylInvXQ td.apMv))) := by
    unfold apEl
    rw [mul_invD_mul, P_mul_Xinv_pow_mv 8 td.apMv]
    simp only [mul_sub, mul_add, mul_assoc]
    have hc8 : ((8 : ℕ) : ℚ) = 8 := by norm_num
    rw [hc8]
    set t1 := td.invD * (WeylA2InvXParam.Xinv ^ 8 * (mvToWeylInvXQ td.apMv * WeylA2InvXParam.P))
    set t2 := td.invD * (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvXQ (mvDeriv 0 td.apMv))
    set t3 :=
        td.invD * (algebraMap ℚ (WeylA2InvX ℚ) 8 * (WeylA2InvXParam.Xinv ^ 9 *
            mvToWeylInvXQ td.apMv))
    abel
  have hZ_Ap : WeylA2InvXParam.Z * td.apEl =
      td.apEl * WeylA2InvXParam.Z +
        td.invD * (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvXQ (mvDeriv 1 td.apMv)) := by
    unfold apEl
    rw [mul_invD_mul, Z_mul_Xinv_pow_mv 8 td.apMv, mul_add]
    simp only [mul_assoc]
  have h2Z_Ap : (algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 2 *
      WeylA2InvXParam.Z)) * td.apEl =
      (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * td.apEl)) * WeylA2InvXParam.Z +
      td.invD * (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 10 *
          mvToWeylInvXQ (mvDeriv 1 td.apMv))) := by
    calc algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z) * td.apEl
        = algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * (WeylA2InvXParam.Z * td.apEl)) := by
            simp only [mul_assoc]
      _ = algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * td.apEl) * WeylA2InvXParam.Z +
          algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 *
            (td.invD * (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvXQ (mvDeriv 1 td.apMv)))) := by
            rw [hZ_Ap, mul_add, mul_add]; simp only [mul_assoc]
      _ = _ := by
            refine congrArg₂ (· + ·) rfl ?_
            rw [mul_invD_mul, mul_invD_mul]
            apply congrArg (td.invD * ·)
            apply congrArg (algebraMap ℚ (WeylA2InvX ℚ) 2 * ·)
            rw [← mul_assoc (WeylA2InvXParam.Xinv ^ 2), ← pow_add]
  have hP_2Z : WeylA2InvXParam.P * (algebraMap ℚ (WeylA2InvX ℚ) 2 *
      (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) =
      (algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv ^ 2) * (WeylA2InvXParam.P * WeylA2InvXParam.Z) -
      (algebraMap ℚ _ 4 * WeylA2InvXParam.Xinv ^ 3) * WeylA2InvXParam.Z := by
    rw [mul_alg_mul, ← mul_assoc WeylA2InvXParam.P, P_mul_Xinv_pow 2, sub_mul, mul_sub]
    have hc2 : ((2 : ℕ) : ℚ) = 2 := by norm_num
    rw [hc2]
    have h4 : algebraMap ℚ (WeylA2InvX ℚ) 2 *
        (algebraMap ℚ (WeylA2InvX ℚ) 2 * WeylA2InvXParam.Xinv ^ 3 * WeylA2InvXParam.Z) =
        algebraMap ℚ (WeylA2InvX ℚ) 4 * WeylA2InvXParam.Xinv ^ 3 * WeylA2InvXParam.Z := by
      simp only [← mul_assoc, ← map_mul]
      rw [show (2 : ℚ) * 2 = 4 by norm_num]
    rw [h4]; simp only [mul_assoc]
  have h2Z_P : (algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) *
      WeylA2InvXParam.P =
      (algebraMap ℚ _ 2 * WeylA2InvXParam.Xinv ^ 2) * (WeylA2InvXParam.P * WeylA2InvXParam.Z) := by
    simp only [mul_assoc]; rw [← WeylA2InvXParam.comm_P_Z]
  have h2Z_2Z : (algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) *
      (algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) =
      (algebraMap ℚ _ 4 * WeylA2InvXParam.Xinv ^ 4) * (WeylA2InvXParam.Z * WeylA2InvXParam.Z) := by
    have hZ_X2 : WeylA2InvXParam.Z * WeylA2InvXParam.Xinv ^ 2 =
        WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z :=
      Z_comm_Xinv_pow 2
    calc algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z) *
            (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z))
        = (algebraMap ℚ _ 2 * algebraMap ℚ _ 2) *
            (WeylA2InvXParam.Xinv ^ 2 * ((WeylA2InvXParam.Z * WeylA2InvXParam.Xinv ^ 2) *
                WeylA2InvXParam.Z)) := by
            rw [mul_alg_mul]; simp only [mul_assoc]
      _ = (algebraMap ℚ _ 2 * algebraMap ℚ _ 2) *
            ((WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Xinv ^ 2) * (WeylA2InvXParam.Z *
                WeylA2InvXParam.Z)) := by
            rw [hZ_X2]; simp only [mul_assoc]
      _ = _ := by rw [← map_mul, show (2 : ℚ) * 2 = 4 by norm_num, ← pow_add, ← mul_assoc]
  have hAp_2Z : td.apEl * (algebraMap ℚ (WeylA2InvX ℚ) 2 *
      (WeylA2InvXParam.Xinv ^ 2 * WeylA2InvXParam.Z)) =
      (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 2 * td.apEl)) * WeylA2InvXParam.Z := by
    have hX2 : td.apEl * WeylA2InvXParam.Xinv ^ 2 = WeylA2InvXParam.Xinv ^ 2 * td.apEl :=
      Commute.pow_right td.Ap_el_comm_Xinv 2
    rw [mul_alg_mul, ← mul_assoc td.apEl, hX2]
    simp only [mul_assoc]
  have hc : (td.invD * td.invD) * (WeylA2InvXParam.Xinv ^ 16 * mvToWeylInvXQ td.c_tp2_1) =
      -(td.invD * (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvXQ (mvDeriv 0 td.apMv)) -
        td.invD * (algebraMap ℚ _ 8 * (WeylA2InvXParam.Xinv ^ 9 * mvToWeylInvXQ td.apMv))) -
      td.invD * (algebraMap ℚ _ 2 * (WeylA2InvXParam.Xinv ^ 10 *
          mvToWeylInvXQ (mvDeriv 1 td.apMv))) +
      td.apEl * td.apEl := by
    rw [td.Ap_el_sq]
    simp only [c_tp2_1, map_add, map_sub, map_mul, map_neg, map_pow, mvToWeylInvX_Q_C,
               mvToWeylInvX_Q_X0, Int.cast_ofNat, mul_add, mul_sub, mul_neg, neg_mul]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine congrArg₂ (· - ·) ?_ ?_
      · have hneg_sub : ∀ x y : WeylA2InvX ℚ, -x - -y = -(x - y) := fun x y => by abel
        rw [hneg_sub]
        apply congrArg Neg.neg
        refine congrArg₂ (· - ·) ?_ ?_
        · rw [invD_sq_Xinv16_mul_mv td 8 (by decide), invD_sq_mul_D td hD]
        · have h16_7 : (WeylA2InvXParam.Xinv : WeylA2InvX ℚ) ^ 16 *
              (algebraMap ℚ _ (td.denomTau : ℚ) * (algebraMap ℚ _ 8 *
                (WeylA2InvXParam.X ^ 7 * mvToWeylInvXQ td.apMv))) =
              algebraMap ℚ _ (td.denomTau : ℚ) * (algebraMap ℚ _ 8 *
                (WeylA2InvXParam.Xinv ^ 9 * mvToWeylInvXQ td.apMv)) := by
            rw [mul_alg_mul, mul_alg_mul, ← mul_assoc (WeylA2InvXParam.Xinv ^ 16),
                Xinv_pow_mul_X_pow_cancel (by decide)]
          rw [h16_7, ← mul_assoc (td.invD * td.invD), invD_sq_mul_D td hD]
      · rw [← map_mul, invD_sq_Xinv16_mul_mv td 6 (by decide), mul_comm (2 : ℚ), map_mul,
            ← mul_assoc (td.invD * td.invD), invD_sq_mul_D td hD, mul_assoc]
    · rfl
  unfold tp
  rw [hc]
  simp only [add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg]
  rw [hP_2Z, h2Z_P, h2Z_2Z, hP_Ap, h2Z_Ap, hAp_2Z]
  have h2plus2 : ∀ a : WeylA2InvX ℚ,
      algebraMap ℚ (WeylA2InvX ℚ) 2 * a + algebraMap ℚ (WeylA2InvX ℚ) 2 * a =
      algebraMap ℚ (WeylA2InvX ℚ) 4 * a := fun a => by
    rw [← add_mul, ← map_add, show (2 : ℚ) + 2 = 4 by norm_num]
  have h1plus1 : ∀ a : WeylA2InvX ℚ, a + a = algebraMap ℚ (WeylA2InvX ℚ) 2 * a := fun a => by
    have : (2 : ℚ) = 1 + 1 := by norm_num
    rw [this, map_add, map_one, add_mul, one_mul]
  have h4PZ : (algebraMap ℚ (WeylA2InvX ℚ) 4 * WeylA2InvXParam.Xinv ^ 2) *
        (WeylA2InvXParam.P * WeylA2InvXParam.Z) =
      (algebraMap ℚ (WeylA2InvX ℚ) 2 * WeylA2InvXParam.Xinv ^ 2) * (WeylA2InvXParam.P *
          WeylA2InvXParam.Z) +
      (algebraMap ℚ (WeylA2InvX ℚ) 2 * WeylA2InvXParam.Xinv ^ 2) * (WeylA2InvXParam.P *
          WeylA2InvXParam.Z) := by
    rw [← add_mul, h2plus2]
  have h2Ap : (algebraMap ℚ (WeylA2InvX ℚ) 2 * td.apEl) * WeylA2InvXParam.P =
      td.apEl * WeylA2InvXParam.P + td.apEl * WeylA2InvXParam.P := by
    rw [← h1plus1, add_mul]
  have h4Ap : (algebraMap ℚ (WeylA2InvX ℚ) 4 * (WeylA2InvXParam.Xinv ^ 2 * td.apEl)) *
      WeylA2InvXParam.Z =
      (algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 2 * td.apEl)) * WeylA2InvXParam.Z +
      (algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 2 * td.apEl)) *
          WeylA2InvXParam.Z := by
    rw [← add_mul, h2plus2]
  rw [h4PZ, h2Ap, h4Ap]
  set tPP := (WeylA2InvXParam.P : WeylA2InvX ℚ) * WeylA2InvXParam.P
  set t2PZ :=
      (algebraMap ℚ (WeylA2InvX ℚ) 2 * WeylA2InvXParam.Xinv ^ 2) * (WeylA2InvXParam.P *
          WeylA2InvXParam.Z)
  set t4Z := (algebraMap ℚ (WeylA2InvX ℚ) 4 * WeylA2InvXParam.Xinv ^ 3) * WeylA2InvXParam.Z
  set t4ZZ :=
      (algebraMap ℚ (WeylA2InvX ℚ) 4 * WeylA2InvXParam.Xinv ^ 4) * (WeylA2InvXParam.Z *
          WeylA2InvXParam.Z)
  set tApP := td.apEl * WeylA2InvXParam.P
  set t2ApZ :=
      (algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 2 * td.apEl)) * WeylA2InvXParam.Z
  set tD0a := td.invD * (WeylA2InvXParam.Xinv ^ 8 * mvToWeylInvXQ (mvDeriv 0 td.apMv))
  set tD0b :=
      td.invD * (algebraMap ℚ (WeylA2InvX ℚ) 8 * (WeylA2InvXParam.Xinv ^ 9 *
          mvToWeylInvXQ td.apMv))
  set tD1 :=
      td.invD * (algebraMap ℚ (WeylA2InvX ℚ) 2 * (WeylA2InvXParam.Xinv ^ 10 *
          mvToWeylInvXQ (mvDeriv 1 td.apMv)))
  set tAp2 := td.apEl * td.apEl
  abel

end

end TildeTauData

end TildeTauBridge

end DC2Minimal.PBW

end

end Papers.dc2_minimal_quadratic
