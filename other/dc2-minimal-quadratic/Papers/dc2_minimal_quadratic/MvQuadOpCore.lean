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

public import Papers.dc2_minimal_quadratic.KroneckerSetup

/-!
# Quadratic-Momentum Operator Algebra (`MvQuadOp`)

Section 3 of `KroneckerBridge`: commutator normal forms and uniform degree/norm bounds for
`MvQuadOp`.
-/

namespace Papers.dc2_minimal_quadratic

@[expose] public section

namespace DC2Minimal.PBW

namespace MvQuadOp

noncomputable section

/-- Definition `dx` in the DC₂ minimal-quadratic construction. -/
abbrev dx (f : MvPolynomial (Fin 2) ℤ) := mvDeriv 0 f
/-- Definition `dq` in the DC₂ minimal-quadratic construction. -/
abbrev dq (f : MvPolynomial (Fin 2) ℤ) := mvDeriv 1 f
/-- Definition `dxx` in the DC₂ minimal-quadratic construction. -/
abbrev dxx (f : MvPolynomial (Fin 2) ℤ) := mvDeriv 0 (mvDeriv 0 f)
/-- Definition `dxq` in the DC₂ minimal-quadratic construction. -/
abbrev dxq (f : MvPolynomial (Fin 2) ℤ) := mvDeriv 0 (mvDeriv 1 f)
/-- Definition `dqq` in the DC₂ minimal-quadratic construction. -/
abbrev dqq (f : MvPolynomial (Fin 2) ℤ) := mvDeriv 1 (mvDeriv 1 f)

/-- PBW normal-ordered element of `WeylA2Param ℤ ħ` represented by an `MvQuadOp`. -/
def toWeyl (ħ : ℤ) (A : MvQuadOp) : WeylA2Param ℤ ħ :=
  mvToWeyl ħ A.a20 * (WeylA2Param.P * WeylA2Param.P) +
  mvToWeyl ħ A.a11 * (WeylA2Param.P * WeylA2Param.Z) +
  mvToWeyl ħ A.a02 * (WeylA2Param.Z * WeylA2Param.Z) +
  mvToWeyl ħ A.a10 * WeylA2Param.P +
  mvToWeyl ħ A.a01 * WeylA2Param.Z +
  mvToWeyl ħ A.a00

-- The 15 normal-ordered PBW product slots of `A.toWeyl ħ * B.toWeyl ħ`:
/-- Definition `p40` in the DC₂ minimal-quadratic construction. -/
def p40 (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ := A.a20 * B.a20
/-- Definition `p31` in the DC₂ minimal-quadratic construction. -/
def p31 (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ := A.a20 * B.a11 + A.a11 * B.a20
/-- Definition `p22` in the DC₂ minimal-quadratic construction. -/
def p22 (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ := A.a20 * B.a02 + A.a11 * B.a11 + A.a02 * B.a20
/-- Definition `p13` in the DC₂ minimal-quadratic construction. -/
def p13 (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ := A.a11 * B.a02 + A.a02 * B.a11
/-- Definition `p04` in the DC₂ minimal-quadratic construction. -/
def p04 (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ := A.a02 * B.a02

/-- Definition `p30` in the DC₂ minimal-quadratic construction. -/
def p30 (ħ : ℤ) (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ :=
  A.a20 * B.a10 + A.a10 * B.a20 +
  MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a20) + MvPolynomial.C ħ * (A.a11 * dq B.a20)

/-- Definition `p21` in the DC₂ minimal-quadratic construction. -/
def p21 (ħ : ℤ) (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ :=
  A.a20 * B.a01 + A.a11 * B.a10 + A.a10 * B.a11 + A.a01 * B.a20 +
  MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a11) +
  MvPolynomial.C ħ * (A.a11 * dq B.a11 + A.a11 * dx B.a20) +
  MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a20)

/-- Definition `p12` in the DC₂ minimal-quadratic construction. -/
def p12 (ħ : ℤ) (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ :=
  A.a11 * B.a01 + A.a02 * B.a10 + A.a10 * B.a02 + A.a01 * B.a11 +
  MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a02) +
  MvPolynomial.C ħ * (A.a11 * dq B.a02 + A.a11 * dx B.a11) +
  MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a11)

/-- Definition `p03` in the DC₂ minimal-quadratic construction. -/
def p03 (ħ : ℤ) (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ :=
  A.a02 * B.a01 + A.a01 * B.a02 +
  MvPolynomial.C ħ * (A.a11 * dx B.a02) + MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a02)

/-- Definition `p20` in the DC₂ minimal-quadratic construction. -/
def p20 (ħ : ℤ) (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ :=
  A.a20 * B.a00 + A.a10 * B.a10 + A.a00 * B.a20 +
  MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a10) +
  MvPolynomial.C ħ * (A.a11 * dq B.a10 + A.a10 * dx B.a20 + A.a01 * dq B.a20) +
  MvPolynomial.C (ħ * ħ) * (A.a20 * dxx B.a20 + A.a11 * dxq B.a20 + A.a02 * dqq B.a20)

/-- Definition `p11` in the DC₂ minimal-quadratic construction. -/
def p11 (ħ : ℤ) (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ :=
  A.a11 * B.a00 + A.a10 * B.a01 + A.a01 * B.a10 + A.a00 * B.a11 +
  MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a01 + A.a02 * dq B.a10) +
  MvPolynomial.C ħ * (A.a11 * dq B.a01 + A.a11 * dx B.a10 + A.a10 * dx B.a11 + A.a01 * dq B.a11) +
  MvPolynomial.C (ħ * ħ) * (A.a20 * dxx B.a11 + A.a11 * dxq B.a11 + A.a02 * dqq B.a11)

/-- Definition `p02` in the DC₂ minimal-quadratic construction. -/
def p02 (ħ : ℤ) (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ :=
  A.a02 * B.a00 + A.a01 * B.a01 + A.a00 * B.a02 +
  MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a01) +
  MvPolynomial.C ħ * (A.a11 * dx B.a01 + A.a10 * dx B.a02 + A.a01 * dq B.a02) +
  MvPolynomial.C (ħ * ħ) * (A.a20 * dxx B.a02 + A.a11 * dxq B.a02 + A.a02 * dqq B.a02)

/-- Definition `p10` in the DC₂ minimal-quadratic construction. -/
def p10 (ħ : ℤ) (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ :=
  A.a10 * B.a00 + A.a00 * B.a10 +
  MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a00) +
  MvPolynomial.C ħ * (A.a11 * dq B.a00 + A.a10 * dx B.a10 + A.a01 * dq B.a10) +
  MvPolynomial.C (ħ * ħ) * (A.a20 * dxx B.a10 + A.a11 * dxq B.a10 + A.a02 * dqq B.a10)

/-- Definition `p01` in the DC₂ minimal-quadratic construction. -/
def p01 (ħ : ℤ) (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ :=
  A.a01 * B.a00 + A.a00 * B.a01 +
  MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a00) +
  MvPolynomial.C ħ * (A.a11 * dx B.a00 + A.a10 * dx B.a01 + A.a01 * dq B.a01) +
  MvPolynomial.C (ħ * ħ) * (A.a20 * dxx B.a01 + A.a11 * dxq B.a01 + A.a02 * dqq B.a01)

/-- Definition `p00` in the DC₂ minimal-quadratic construction. -/
def p00 (ħ : ℤ) (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ :=
  A.a00 * B.a00 +
  MvPolynomial.C ħ * (A.a10 * dx B.a00 + A.a01 * dq B.a00) +
  MvPolynomial.C (ħ * ħ) * (A.a20 * dxx B.a00 + A.a11 * dxq B.a00 + A.a02 * dqq B.a00)

-- Commutator monomials `P^c * Z^d` abbreviations for clean reassociation
/-- Definition `mP` in the DC₂ minimal-quadratic construction. -/
abbrev mP (ħ : ℤ) : WeylA2Param ℤ ħ := WeylA2Param.P
/-- Definition `mZ` in the DC₂ minimal-quadratic construction. -/
abbrev mZ (ħ : ℤ) : WeylA2Param ℤ ħ := WeylA2Param.Z

private lemma comm_PZ (ħ : ℤ) : mP ħ * mZ ħ = mZ ħ * mP ħ := WeylA2Param.comm_P_Z

-- Helper: pull scalar algebraMap ℤ _ c past mvToWeyl ħ a
private lemma mv_mul_alg (ħ c : ℤ) (a b : MvPolynomial (Fin 2) ℤ) :
    mvToWeyl ħ a * algebraMap ℤ (WeylA2Param ℤ ħ) c * mvToWeyl ħ b =
    mvToWeyl ħ (MvPolynomial.C c * (a * b)) := by
  rw [← Algebra.commutes c (mvToWeyl ħ a), mul_assoc, ← map_mul, ← mvToWeyl_C, ← map_mul]

private lemma mv_mul_mv (ħ : ℤ) (a b : MvPolynomial (Fin 2) ℤ) :
    mvToWeyl ħ a * mvToWeyl ħ b = mvToWeyl ħ (a * b) := (map_mul _ _ _).symm

-- Normalize each of the 6 left basis monomials times a single right term `mvToWeyl ħ b * M`:
private lemma norm_P2_term (ħ : ℤ) (a b : MvPolynomial (Fin 2) ℤ) (M : WeylA2Param ℤ ħ) :
    (mvToWeyl ħ a * (mP ħ * mP ħ)) * (mvToWeyl ħ b * M) =
    mvToWeyl ħ (a * b) * (mP ħ * mP ħ * M) +
    mvToWeyl ħ (MvPolynomial.C (2 * ħ) * (a * dx b)) * (mP ħ * M) +
    mvToWeyl ħ (MvPolynomial.C (ħ * ħ) * (a * dxx b)) * M := by
  have h := P2_mul_mvToWeyl ħ b
  calc (mvToWeyl ħ a * (mP ħ * mP ħ)) * (mvToWeyl ħ b * M)
      = mvToWeyl ħ a * ((mP ħ * mP ħ) * mvToWeyl ħ b) * M := by simp only [mul_assoc]
    _ = mvToWeyl ħ a * (mvToWeyl ħ b * (mP ħ * mP ħ) +
          algebraMap ℤ _ (2 * ħ) * mvToWeyl ħ (dx b) * mP ħ +
          algebraMap ℤ _ (ħ * ħ) * mvToWeyl ħ (dxx b)) * M := by rw [h]
    _ = _ := by
          simp only [mul_add, add_mul]
          congr 1
          · congr 1
            · simp only [← mul_assoc, mv_mul_mv]
            · simp only [← mul_assoc, mv_mul_alg]
          · simp only [← mul_assoc, mv_mul_alg]

private lemma norm_PZ_term (ħ : ℤ) (a b : MvPolynomial (Fin 2) ℤ) (M : WeylA2Param ℤ ħ) :
    (mvToWeyl ħ a * (mP ħ * mZ ħ)) * (mvToWeyl ħ b * M) =
    mvToWeyl ħ (a * b) * (mP ħ * mZ ħ * M) +
    mvToWeyl ħ (MvPolynomial.C ħ * (a * dx b)) * (mZ ħ * M) +
    mvToWeyl ħ (MvPolynomial.C ħ * (a * dq b)) * (mP ħ * M) +
    mvToWeyl ħ (MvPolynomial.C (ħ * ħ) * (a * dxq b)) * M := by
  have h := PZ_mul_mvToWeyl ħ b
  calc (mvToWeyl ħ a * (mP ħ * mZ ħ)) * (mvToWeyl ħ b * M)
      = mvToWeyl ħ a * ((mP ħ * mZ ħ) * mvToWeyl ħ b) * M := by simp only [mul_assoc]
    _ = mvToWeyl ħ a * (mvToWeyl ħ b * (mP ħ * mZ ħ) +
          algebraMap ℤ _ ħ * mvToWeyl ħ (dx b) * mZ ħ +
          algebraMap ℤ _ ħ * mvToWeyl ħ (dq b) * mP ħ +
          algebraMap ℤ _ (ħ * ħ) * mvToWeyl ħ (dxq b)) * M := by rw [h]
    _ = _ := by
          simp only [mul_add, add_mul]
          congr 1
          · congr 1
            · congr 1
              · simp only [← mul_assoc, mv_mul_mv]
              · simp only [← mul_assoc, mv_mul_alg]
            · simp only [← mul_assoc, mv_mul_alg]
          · simp only [← mul_assoc, mv_mul_alg]

private lemma norm_Z2_term (ħ : ℤ) (a b : MvPolynomial (Fin 2) ℤ) (M : WeylA2Param ℤ ħ) :
    (mvToWeyl ħ a * (mZ ħ * mZ ħ)) * (mvToWeyl ħ b * M) =
    mvToWeyl ħ (a * b) * (mZ ħ * mZ ħ * M) +
    mvToWeyl ħ (MvPolynomial.C (2 * ħ) * (a * dq b)) * (mZ ħ * M) +
    mvToWeyl ħ (MvPolynomial.C (ħ * ħ) * (a * dqq b)) * M := by
  have h := Z2_mul_mvToWeyl ħ b
  calc (mvToWeyl ħ a * (mZ ħ * mZ ħ)) * (mvToWeyl ħ b * M)
      = mvToWeyl ħ a * ((mZ ħ * mZ ħ) * mvToWeyl ħ b) * M := by simp only [mul_assoc]
    _ = mvToWeyl ħ a * (mvToWeyl ħ b * (mZ ħ * mZ ħ) +
          algebraMap ℤ _ (2 * ħ) * mvToWeyl ħ (dq b) * mZ ħ +
          algebraMap ℤ _ (ħ * ħ) * mvToWeyl ħ (dqq b)) * M := by rw [h]
    _ = _ := by
          simp only [mul_add, add_mul]
          congr 1
          · congr 1
            · simp only [← mul_assoc, mv_mul_mv]
            · simp only [← mul_assoc, mv_mul_alg]
          · simp only [← mul_assoc, mv_mul_alg]

private lemma norm_P_term (ħ : ℤ) (a b : MvPolynomial (Fin 2) ℤ) (M : WeylA2Param ℤ ħ) :
    (mvToWeyl ħ a * mP ħ) * (mvToWeyl ħ b * M) =
    mvToWeyl ħ (a * b) * (mP ħ * M) +
    mvToWeyl ħ (MvPolynomial.C ħ * (a * dx b)) * M := by
  have h := P_mul_mvToWeyl ħ b
  calc (mvToWeyl ħ a * mP ħ) * (mvToWeyl ħ b * M)
      = mvToWeyl ħ a * (mP ħ * mvToWeyl ħ b) * M := by simp only [mul_assoc]
    _ = mvToWeyl ħ a * (mvToWeyl ħ b * mP ħ +
          algebraMap ℤ _ ħ * mvToWeyl ħ (dx b)) * M := by rw [h]
    _ = _ := by
          simp only [mul_add, add_mul]
          congr 1
          · simp only [← mul_assoc, mv_mul_mv]
          · simp only [← mul_assoc, mv_mul_alg]

private lemma norm_Z_term (ħ : ℤ) (a b : MvPolynomial (Fin 2) ℤ) (M : WeylA2Param ℤ ħ) :
    (mvToWeyl ħ a * mZ ħ) * (mvToWeyl ħ b * M) =
    mvToWeyl ħ (a * b) * (mZ ħ * M) +
    mvToWeyl ħ (MvPolynomial.C ħ * (a * dq b)) * M := by
  have h := Z_mul_mvToWeyl ħ b
  calc (mvToWeyl ħ a * mZ ħ) * (mvToWeyl ħ b * M)
      = mvToWeyl ħ a * (mZ ħ * mvToWeyl ħ b) * M := by simp only [mul_assoc]
    _ = mvToWeyl ħ a * (mvToWeyl ħ b * mZ ħ +
          algebraMap ℤ _ ħ * mvToWeyl ħ (dq b)) * M := by rw [h]
    _ = _ := by
          simp only [mul_add, add_mul]
          congr 1
          · simp only [← mul_assoc, mv_mul_mv]
          · simp only [← mul_assoc, mv_mul_alg]

-- Canonical `P^c * Z^d` monomial abbreviations up to degree 4
private lemma pz_norm_1 (ħ : ℤ) : mZ ħ * (mP ħ * mP ħ) = mP ħ * mP ħ * mZ ħ := by
  calc mZ ħ * (mP ħ * mP ħ) = (mZ ħ * mP ħ) * mP ħ := (mul_assoc _ _ _).symm
    _ = (mP ħ * mZ ħ) * mP ħ := by rw [comm_PZ]
    _ = mP ħ * (mZ ħ * mP ħ) := mul_assoc _ _ _
    _ = mP ħ * (mP ħ * mZ ħ) := by rw [comm_PZ]
    _ = mP ħ * mP ħ * mZ ħ := (mul_assoc _ _ _).symm

private lemma pz_norm_2 (ħ : ℤ) : mZ ħ * (mP ħ * mZ ħ) = mP ħ * (mZ ħ * mZ ħ) := by
  calc mZ ħ * (mP ħ * mZ ħ) = (mZ ħ * mP ħ) * mZ ħ := (mul_assoc _ _ _).symm
    _ = (mP ħ * mZ ħ) * mZ ħ := by rw [comm_PZ]
    _ = mP ħ * (mZ ħ * mZ ħ) := mul_assoc _ _ _

private lemma pz_norm_3 (ħ : ℤ) : (mP ħ * mZ ħ) * (mP ħ * mP ħ) = mP ħ * mP ħ * mP ħ * mZ ħ := by
  calc (mP ħ * mZ ħ) * (mP ħ * mP ħ) = mP ħ * (mZ ħ * (mP ħ * mP ħ)) := mul_assoc _ _ _
    _ = mP ħ * (mP ħ * mP ħ * mZ ħ) := by rw [pz_norm_1]
    _ = mP ħ * mP ħ * mP ħ * mZ ħ := by simp only [mul_assoc]

private lemma pz_norm_4 (ħ : ℤ) : (mP ħ * mZ ħ) * (mP ħ * mZ ħ) = mP ħ * mP ħ * (mZ ħ * mZ ħ) := by
  calc (mP ħ * mZ ħ) * (mP ħ * mZ ħ) = mP ħ * (mZ ħ * (mP ħ * mZ ħ)) := mul_assoc _ _ _
    _ = mP ħ * (mP ħ * (mZ ħ * mZ ħ)) := by rw [pz_norm_2]
    _ = mP ħ * mP ħ * (mZ ħ * mZ ħ) := (mul_assoc _ _ _).symm

private lemma pz_norm_5 (ħ : ℤ) : (mZ ħ * mZ ħ) * (mP ħ * mP ħ) = mP ħ * mP ħ * (mZ ħ * mZ ħ) := by
  calc (mZ ħ * mZ ħ) * (mP ħ * mP ħ) = mZ ħ * (mZ ħ * (mP ħ * mP ħ)) := mul_assoc _ _ _
    _ = mZ ħ * (mP ħ * mP ħ * mZ ħ) := by rw [pz_norm_1]
    _ = (mZ ħ * (mP ħ * mP ħ)) * mZ ħ := (mul_assoc _ _ _).symm
    _ = (mP ħ * mP ħ * mZ ħ) * mZ ħ := by rw [pz_norm_1]
    _ = mP ħ * mP ħ * (mZ ħ * mZ ħ) := mul_assoc _ _ _

private lemma pz_norm_6 (ħ : ℤ) : (mZ ħ * mZ ħ) * (mP ħ * mZ ħ) = mP ħ * (mZ ħ * mZ ħ * mZ ħ) := by
  calc (mZ ħ * mZ ħ) * (mP ħ * mZ ħ) = mZ ħ * (mZ ħ * (mP ħ * mZ ħ)) := mul_assoc _ _ _
    _ = mZ ħ * (mP ħ * (mZ ħ * mZ ħ)) := by rw [pz_norm_2]
    _ = (mZ ħ * mP ħ) * (mZ ħ * mZ ħ) := (mul_assoc _ _ _).symm
    _ = (mP ħ * mZ ħ) * (mZ ħ * mZ ħ) := by rw [comm_PZ]
    _ = mP ħ * (mZ ħ * mZ ħ * mZ ħ) := by simp only [mul_assoc]

private lemma pz_norm_7 (ħ : ℤ) : (mP ħ * mZ ħ) * mP ħ = mP ħ * mP ħ * mZ ħ := by
  calc (mP ħ * mZ ħ) * mP ħ = mP ħ * (mZ ħ * mP ħ) := mul_assoc _ _ _
    _ = mP ħ * (mP ħ * mZ ħ) := by rw [comm_PZ]
    _ = mP ħ * mP ħ * mZ ħ := (mul_assoc _ _ _).symm

private lemma pz_norm_8 (ħ : ℤ) : (mZ ħ * mZ ħ) * mP ħ = mP ħ * (mZ ħ * mZ ħ) := by
  calc (mZ ħ * mZ ħ) * mP ħ = mZ ħ * (mZ ħ * mP ħ) := mul_assoc _ _ _
    _ = mZ ħ * (mP ħ * mZ ħ) := by rw [comm_PZ]
    _ = mP ħ * (mZ ħ * mZ ħ) := pz_norm_2 ħ

-- Clean 15-slot collector so `toWeyl_mul` splits by row and stays far under 200k heartbeats
private lemma sum15_add (ħ : ℤ)
    (M40 M31 M22 M13 M04 M30 M21 M12 M03 M20 M11 M02 M10 M01 : WeylA2Param ℤ ħ)
    (a40 a31 a22 a13 a04 a30 a21 a12 a03 a20 a11 a02 a10 a01 a00
     b40 b31 b22 b13 b04 b30 b21 b12 b03 b20 b11 b02 b10 b01 b00 : MvPolynomial (Fin 2) ℤ) :
    (mvToWeyl ħ a40 * M40 + mvToWeyl ħ a31 * M31 + mvToWeyl ħ a22 * M22 +
     mvToWeyl ħ a13 * M13 + mvToWeyl ħ a04 * M04 + mvToWeyl ħ a30 * M30 +
     mvToWeyl ħ a21 * M21 + mvToWeyl ħ a12 * M12 + mvToWeyl ħ a03 * M03 +
     mvToWeyl ħ a20 * M20 + mvToWeyl ħ a11 * M11 + mvToWeyl ħ a02 * M02 +
     mvToWeyl ħ a10 * M10 + mvToWeyl ħ a01 * M01 + mvToWeyl ħ a00) +
    (mvToWeyl ħ b40 * M40 + mvToWeyl ħ b31 * M31 + mvToWeyl ħ b22 * M22 +
     mvToWeyl ħ b13 * M13 + mvToWeyl ħ b04 * M04 + mvToWeyl ħ b30 * M30 +
     mvToWeyl ħ b21 * M21 + mvToWeyl ħ b12 * M12 + mvToWeyl ħ b03 * M03 +
     mvToWeyl ħ b20 * M20 + mvToWeyl ħ b11 * M11 + mvToWeyl ħ b02 * M02 +
     mvToWeyl ħ b10 * M10 + mvToWeyl ħ b01 * M01 + mvToWeyl ħ b00) =
    mvToWeyl ħ (a40 + b40) * M40 + mvToWeyl ħ (a31 + b31) * M31 + mvToWeyl ħ (a22 + b22) * M22 +
    mvToWeyl ħ (a13 + b13) * M13 + mvToWeyl ħ (a04 + b04) * M04 + mvToWeyl ħ (a30 + b30) * M30 +
    mvToWeyl ħ (a21 + b21) * M21 + mvToWeyl ħ (a12 + b12) * M12 + mvToWeyl ħ (a03 + b03) * M03 +
    mvToWeyl ħ (a20 + b20) * M20 + mvToWeyl ħ (a11 + b11) * M11 + mvToWeyl ħ (a02 + b02) * M02 +
    mvToWeyl ħ (a10 + b10) * M10 + mvToWeyl ħ (a01 + b01) * M01 + mvToWeyl ħ (a00 + b00) := by
  simp only [map_add, add_mul]
  set x40 := mvToWeyl ħ a40 * M40; set y40 := mvToWeyl ħ b40 * M40
  set x31 := mvToWeyl ħ a31 * M31; set y31 := mvToWeyl ħ b31 * M31
  set x22 := mvToWeyl ħ a22 * M22; set y22 := mvToWeyl ħ b22 * M22
  set x13 := mvToWeyl ħ a13 * M13; set y13 := mvToWeyl ħ b13 * M13
  set x04 := mvToWeyl ħ a04 * M04; set y04 := mvToWeyl ħ b04 * M04
  set x30 := mvToWeyl ħ a30 * M30; set y30 := mvToWeyl ħ b30 * M30
  set x21 := mvToWeyl ħ a21 * M21; set y21 := mvToWeyl ħ b21 * M21
  set x12 := mvToWeyl ħ a12 * M12; set y12 := mvToWeyl ħ b12 * M12
  set x03 := mvToWeyl ħ a03 * M03; set y03 := mvToWeyl ħ b03 * M03
  set x20 := mvToWeyl ħ a20 * M20; set y20 := mvToWeyl ħ b20 * M20
  set x11 := mvToWeyl ħ a11 * M11; set y11 := mvToWeyl ħ b11 * M11
  set x02 := mvToWeyl ħ a02 * M02; set y02 := mvToWeyl ħ b02 * M02
  set x10 := mvToWeyl ħ a10 * M10; set y10 := mvToWeyl ħ b10 * M10
  set x01 := mvToWeyl ħ a01 * M01; set y01 := mvToWeyl ħ b01 * M01
  set x00 := mvToWeyl ħ a00; set y00 := mvToWeyl ħ b00
  abel

private lemma toWeyl_mul_row20 (ħ : ℤ) (a : MvPolynomial (Fin 2) ℤ) (B : MvQuadOp) :
    (mvToWeyl ħ a * (mP ħ * mP ħ)) * B.toWeyl ħ =
    mvToWeyl ħ (a * B.a20) * (mP ħ * mP ħ * (mP ħ * mP ħ)) +
    mvToWeyl ħ (a * B.a11) * (mP ħ * mP ħ * mP ħ * mZ ħ) +
    mvToWeyl ħ (a * B.a02) * (mP ħ * mP ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ 0 * (mP ħ * (mZ ħ * mZ ħ * mZ ħ)) +
    mvToWeyl ħ 0 * (mZ ħ * mZ ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ (a * B.a10 + MvPolynomial.C (2 * ħ) * (a * dx B.a20)) * (mP ħ * mP ħ * mP ħ) +
    mvToWeyl ħ (a * B.a01 + MvPolynomial.C (2 * ħ) * (a * dx B.a11)) * (mP ħ * mP ħ * mZ ħ) +
    mvToWeyl ħ (MvPolynomial.C (2 * ħ) * (a * dx B.a02)) * (mP ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ 0 * (mZ ħ * mZ ħ * mZ ħ) +
    mvToWeyl ħ (a * B.a00 + MvPolynomial.C (2 * ħ) * (a * dx B.a10) +
      MvPolynomial.C (ħ * ħ) * (a * dxx B.a20)) * (mP ħ * mP ħ) +
    mvToWeyl ħ (MvPolynomial.C (2 * ħ) * (a * dx B.a01) +
      MvPolynomial.C (ħ * ħ) * (a * dxx B.a11)) * (mP ħ * mZ ħ) +
    mvToWeyl ħ (MvPolynomial.C (ħ * ħ) * (a * dxx B.a02)) * (mZ ħ * mZ ħ) +
    mvToWeyl ħ (MvPolynomial.C (2 * ħ) * (a * dx B.a00) +
      MvPolynomial.C (ħ * ħ) * (a * dxx B.a10)) * mP ħ +
    mvToWeyl ħ (MvPolynomial.C (ħ * ħ) * (a * dxx B.a01)) * mZ ħ +
    mvToWeyl ħ (MvPolynomial.C (ħ * ħ) * (a * dxx B.a00)) := by
  unfold toWeyl
  simp only [mul_add]
  have h00 := norm_P2_term ħ a B.a00 1; simp only [mul_one] at h00
  rw [norm_P2_term, norm_P2_term, norm_P2_term, norm_P2_term, norm_P2_term, h00]
  have hP2_PZ : mP ħ * mP ħ * (mP ħ * mZ ħ) = mP ħ * mP ħ * mP ħ * mZ ħ := by simp only [mul_assoc]
  have hP_P2 : mP ħ * (mP ħ * mP ħ) = mP ħ * mP ħ * mP ħ := by simp only [mul_assoc]
  have hP_PZ : mP ħ * (mP ħ * mZ ħ) = mP ħ * mP ħ * mZ ħ := by simp only [mul_assoc]
  simp only [hP2_PZ, hP_P2, hP_PZ, map_zero, zero_mul, add_zero, map_add, add_mul]
  abel

private lemma toWeyl_mul_row11 (ħ : ℤ) (a : MvPolynomial (Fin 2) ℤ) (B : MvQuadOp) :
    (mvToWeyl ħ a * (mP ħ * mZ ħ)) * B.toWeyl ħ =
    mvToWeyl ħ 0 * (mP ħ * mP ħ * (mP ħ * mP ħ)) +
    mvToWeyl ħ (a * B.a20) * (mP ħ * mP ħ * mP ħ * mZ ħ) +
    mvToWeyl ħ (a * B.a11) * (mP ħ * mP ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ (a * B.a02) * (mP ħ * (mZ ħ * mZ ħ * mZ ħ)) +
    mvToWeyl ħ 0 * (mZ ħ * mZ ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ (MvPolynomial.C ħ * (a * dq B.a20)) * (mP ħ * mP ħ * mP ħ) +
    mvToWeyl ħ (a * B.a10 + MvPolynomial.C ħ * (a * dx B.a20) +
      MvPolynomial.C ħ * (a * dq B.a11)) * (mP ħ * mP ħ * mZ ħ) +
    mvToWeyl ħ (a * B.a01 + MvPolynomial.C ħ * (a * dx B.a11) +
      MvPolynomial.C ħ * (a * dq B.a02)) * (mP ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ (MvPolynomial.C ħ * (a * dx B.a02)) * (mZ ħ * mZ ħ * mZ ħ) +
    mvToWeyl ħ (MvPolynomial.C ħ * (a * dq B.a10) +
      MvPolynomial.C (ħ * ħ) * (a * dxq B.a20)) * (mP ħ * mP ħ) +
    mvToWeyl ħ (a * B.a00 + MvPolynomial.C ħ * (a * dx B.a10) + MvPolynomial.C ħ * (a * dq B.a01) +
      MvPolynomial.C (ħ * ħ) * (a * dxq B.a11)) * (mP ħ * mZ ħ) +
    mvToWeyl ħ (MvPolynomial.C ħ * (a * dx B.a01) +
      MvPolynomial.C (ħ * ħ) * (a * dxq B.a02)) * (mZ ħ * mZ ħ) +
    mvToWeyl ħ (MvPolynomial.C ħ * (a * dq B.a00) +
      MvPolynomial.C (ħ * ħ) * (a * dxq B.a10)) * mP ħ +
    mvToWeyl ħ (MvPolynomial.C ħ * (a * dx B.a00) +
      MvPolynomial.C (ħ * ħ) * (a * dxq B.a01)) * mZ ħ +
    mvToWeyl ħ (MvPolynomial.C (ħ * ħ) * (a * dxq B.a00)) := by
  unfold toWeyl
  simp only [mul_add]
  have h00 := norm_PZ_term ħ a B.a00 1; simp only [mul_one] at h00
  rw [norm_PZ_term, norm_PZ_term, norm_PZ_term, norm_PZ_term, norm_PZ_term, h00]
  have hP_P2 : mP ħ * (mP ħ * mP ħ) = mP ħ * mP ħ * mP ħ := by simp only [mul_assoc]
  have hP_PZ : mP ħ * (mP ħ * mZ ħ) = mP ħ * mP ħ * mZ ħ := by simp only [mul_assoc]
  have hZ_Z2 : mZ ħ * (mZ ħ * mZ ħ) = mZ ħ * mZ ħ * mZ ħ := by simp only [mul_assoc]
  have hPZ_Z2 : (mP ħ * mZ ħ) * (mZ ħ * mZ ħ) = mP ħ * (mZ ħ * mZ ħ * mZ ħ) := by
    simp only [mul_assoc]
  have hPZ_Z : (mP ħ * mZ ħ) * mZ ħ = mP ħ * (mZ ħ * mZ ħ) := by simp only [mul_assoc]
  have hZ_P : mZ ħ * mP ħ = mP ħ * mZ ħ := (comm_PZ ħ).symm
  simp only [hP_P2, hP_PZ, hZ_Z2, hPZ_Z2, hPZ_Z, hZ_P,
             pz_norm_1, pz_norm_2, pz_norm_3, pz_norm_4, pz_norm_7,
             map_zero, zero_mul, zero_add, add_zero, map_add, add_mul]
  abel

private lemma toWeyl_mul_row02 (ħ : ℤ) (a : MvPolynomial (Fin 2) ℤ) (B : MvQuadOp) :
    (mvToWeyl ħ a * (mZ ħ * mZ ħ)) * B.toWeyl ħ =
    mvToWeyl ħ 0 * (mP ħ * mP ħ * (mP ħ * mP ħ)) +
    mvToWeyl ħ 0 * (mP ħ * mP ħ * mP ħ * mZ ħ) +
    mvToWeyl ħ (a * B.a20) * (mP ħ * mP ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ (a * B.a11) * (mP ħ * (mZ ħ * mZ ħ * mZ ħ)) +
    mvToWeyl ħ (a * B.a02) * (mZ ħ * mZ ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ 0 * (mP ħ * mP ħ * mP ħ) +
    mvToWeyl ħ (MvPolynomial.C (2 * ħ) * (a * dq B.a20)) * (mP ħ * mP ħ * mZ ħ) +
    mvToWeyl ħ (a * B.a10 + MvPolynomial.C (2 * ħ) * (a * dq B.a11)) * (mP ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ (a * B.a01 + MvPolynomial.C (2 * ħ) * (a * dq B.a02)) * (mZ ħ * mZ ħ * mZ ħ) +
    mvToWeyl ħ (MvPolynomial.C (ħ * ħ) * (a * dqq B.a20)) * (mP ħ * mP ħ) +
    mvToWeyl ħ (MvPolynomial.C (2 * ħ) * (a * dq B.a10) +
      MvPolynomial.C (ħ * ħ) * (a * dqq B.a11)) * (mP ħ * mZ ħ) +
    mvToWeyl ħ (a * B.a00 + MvPolynomial.C (2 * ħ) * (a * dq B.a01) +
      MvPolynomial.C (ħ * ħ) * (a * dqq B.a02)) * (mZ ħ * mZ ħ) +
    mvToWeyl ħ (MvPolynomial.C (ħ * ħ) * (a * dqq B.a10)) * mP ħ +
    mvToWeyl ħ (MvPolynomial.C (2 * ħ) * (a * dq B.a00) +
      MvPolynomial.C (ħ * ħ) * (a * dqq B.a01)) * mZ ħ +
    mvToWeyl ħ (MvPolynomial.C (ħ * ħ) * (a * dqq B.a00)) := by
  unfold toWeyl
  simp only [mul_add]
  have h00 := norm_Z2_term ħ a B.a00 1; simp only [mul_one] at h00
  rw [norm_Z2_term, norm_Z2_term, norm_Z2_term, norm_Z2_term, norm_Z2_term, h00]
  have hZ_Z2 : mZ ħ * (mZ ħ * mZ ħ) = mZ ħ * mZ ħ * mZ ħ := by simp only [mul_assoc]
  have hZ_P : mZ ħ * mP ħ = mP ħ * mZ ħ := (comm_PZ ħ).symm
  simp only [hZ_Z2, hZ_P, pz_norm_1, pz_norm_2, pz_norm_5, pz_norm_6, pz_norm_8,
             map_zero, zero_mul, zero_add, add_zero, map_add, add_mul]
  abel

private lemma toWeyl_mul_row10 (ħ : ℤ) (a : MvPolynomial (Fin 2) ℤ) (B : MvQuadOp) :
    (mvToWeyl ħ a * mP ħ) * B.toWeyl ħ =
    mvToWeyl ħ 0 * (mP ħ * mP ħ * (mP ħ * mP ħ)) +
    mvToWeyl ħ 0 * (mP ħ * mP ħ * mP ħ * mZ ħ) +
    mvToWeyl ħ 0 * (mP ħ * mP ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ 0 * (mP ħ * (mZ ħ * mZ ħ * mZ ħ)) +
    mvToWeyl ħ 0 * (mZ ħ * mZ ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ (a * B.a20) * (mP ħ * mP ħ * mP ħ) +
    mvToWeyl ħ (a * B.a11) * (mP ħ * mP ħ * mZ ħ) +
    mvToWeyl ħ (a * B.a02) * (mP ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ 0 * (mZ ħ * mZ ħ * mZ ħ) +
    mvToWeyl ħ (a * B.a10 + MvPolynomial.C ħ * (a * dx B.a20)) * (mP ħ * mP ħ) +
    mvToWeyl ħ (a * B.a01 + MvPolynomial.C ħ * (a * dx B.a11)) * (mP ħ * mZ ħ) +
    mvToWeyl ħ (MvPolynomial.C ħ * (a * dx B.a02)) * (mZ ħ * mZ ħ) +
    mvToWeyl ħ (a * B.a00 + MvPolynomial.C ħ * (a * dx B.a10)) * mP ħ +
    mvToWeyl ħ (MvPolynomial.C ħ * (a * dx B.a01)) * mZ ħ +
    mvToWeyl ħ (MvPolynomial.C ħ * (a * dx B.a00)) := by
  unfold toWeyl
  simp only [mul_add]
  have h00 := norm_P_term ħ a B.a00 1; simp only [mul_one] at h00
  rw [norm_P_term, norm_P_term, norm_P_term, norm_P_term, norm_P_term, h00]
  have hP_P2 : mP ħ * (mP ħ * mP ħ) = mP ħ * mP ħ * mP ħ := by simp only [mul_assoc]
  have hP_PZ : mP ħ * (mP ħ * mZ ħ) = mP ħ * mP ħ * mZ ħ := by simp only [mul_assoc]
  simp only [hP_P2, hP_PZ, map_zero, zero_mul, zero_add, add_zero, map_add, add_mul]
  abel

private lemma toWeyl_mul_row01 (ħ : ℤ) (a : MvPolynomial (Fin 2) ℤ) (B : MvQuadOp) :
    (mvToWeyl ħ a * mZ ħ) * B.toWeyl ħ =
    mvToWeyl ħ 0 * (mP ħ * mP ħ * (mP ħ * mP ħ)) +
    mvToWeyl ħ 0 * (mP ħ * mP ħ * mP ħ * mZ ħ) +
    mvToWeyl ħ 0 * (mP ħ * mP ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ 0 * (mP ħ * (mZ ħ * mZ ħ * mZ ħ)) +
    mvToWeyl ħ 0 * (mZ ħ * mZ ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ 0 * (mP ħ * mP ħ * mP ħ) +
    mvToWeyl ħ (a * B.a20) * (mP ħ * mP ħ * mZ ħ) +
    mvToWeyl ħ (a * B.a11) * (mP ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ (a * B.a02) * (mZ ħ * mZ ħ * mZ ħ) +
    mvToWeyl ħ (MvPolynomial.C ħ * (a * dq B.a20)) * (mP ħ * mP ħ) +
    mvToWeyl ħ (a * B.a10 + MvPolynomial.C ħ * (a * dq B.a11)) * (mP ħ * mZ ħ) +
    mvToWeyl ħ (a * B.a01 + MvPolynomial.C ħ * (a * dq B.a02)) * (mZ ħ * mZ ħ) +
    mvToWeyl ħ (MvPolynomial.C ħ * (a * dq B.a10)) * mP ħ +
    mvToWeyl ħ (a * B.a00 + MvPolynomial.C ħ * (a * dq B.a01)) * mZ ħ +
    mvToWeyl ħ (MvPolynomial.C ħ * (a * dq B.a00)) := by
  unfold toWeyl
  simp only [mul_add]
  have h00 := norm_Z_term ħ a B.a00 1; simp only [mul_one] at h00
  rw [norm_Z_term, norm_Z_term, norm_Z_term, norm_Z_term, norm_Z_term, h00]
  have hZ_Z2 : mZ ħ * (mZ ħ * mZ ħ) = mZ ħ * mZ ħ * mZ ħ := by simp only [mul_assoc]
  have hZ_P : mZ ħ * mP ħ = mP ħ * mZ ħ := (comm_PZ ħ).symm
  simp only [hZ_Z2, hZ_P, pz_norm_1, pz_norm_2, map_zero, zero_mul, zero_add, add_zero,
    map_add, add_mul]
  abel

private lemma toWeyl_mul_row00 (ħ : ℤ) (a : MvPolynomial (Fin 2) ℤ) (B : MvQuadOp) :
    mvToWeyl ħ a * B.toWeyl ħ =
    mvToWeyl ħ 0 * (mP ħ * mP ħ * (mP ħ * mP ħ)) +
    mvToWeyl ħ 0 * (mP ħ * mP ħ * mP ħ * mZ ħ) +
    mvToWeyl ħ 0 * (mP ħ * mP ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ 0 * (mP ħ * (mZ ħ * mZ ħ * mZ ħ)) +
    mvToWeyl ħ 0 * (mZ ħ * mZ ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ 0 * (mP ħ * mP ħ * mP ħ) +
    mvToWeyl ħ 0 * (mP ħ * mP ħ * mZ ħ) +
    mvToWeyl ħ 0 * (mP ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ 0 * (mZ ħ * mZ ħ * mZ ħ) +
    mvToWeyl ħ (a * B.a20) * (mP ħ * mP ħ) +
    mvToWeyl ħ (a * B.a11) * (mP ħ * mZ ħ) +
    mvToWeyl ħ (a * B.a02) * (mZ ħ * mZ ħ) +
    mvToWeyl ħ (a * B.a10) * mP ħ +
    mvToWeyl ħ (a * B.a01) * mZ ħ +
    mvToWeyl ħ (a * B.a00) := by
  unfold toWeyl
  simp only [mul_add, ← mul_assoc, mv_mul_mv, map_zero, zero_mul, zero_add]

/-- Exact 15-slot PBW normal-ordered expansion of `A.toWeyl ħ * B.toWeyl ħ`. -/
theorem toWeyl_mul (ħ : ℤ) (A B : MvQuadOp) :
    A.toWeyl ħ * B.toWeyl ħ =
    mvToWeyl ħ (p40 A B) * (mP ħ * mP ħ * (mP ħ * mP ħ)) +
    mvToWeyl ħ (p31 A B) * (mP ħ * mP ħ * mP ħ * mZ ħ) +
    mvToWeyl ħ (p22 A B) * (mP ħ * mP ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ (p13 A B) * (mP ħ * (mZ ħ * mZ ħ * mZ ħ)) +
    mvToWeyl ħ (p04 A B) * (mZ ħ * mZ ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ (p30 ħ A B) * (mP ħ * mP ħ * mP ħ) +
    mvToWeyl ħ (p21 ħ A B) * (mP ħ * mP ħ * mZ ħ) +
    mvToWeyl ħ (p12 ħ A B) * (mP ħ * (mZ ħ * mZ ħ)) +
    mvToWeyl ħ (p03 ħ A B) * (mZ ħ * mZ ħ * mZ ħ) +
    mvToWeyl ħ (p20 ħ A B) * (mP ħ * mP ħ) +
    mvToWeyl ħ (p11 ħ A B) * (mP ħ * mZ ħ) +
    mvToWeyl ħ (p02 ħ A B) * (mZ ħ * mZ ħ) +
    mvToWeyl ħ (p10 ħ A B) * mP ħ +
    mvToWeyl ħ (p01 ħ A B) * mZ ħ +
    mvToWeyl ħ (p00 ħ A B) := by
  change (mvToWeyl ħ A.a20 * (mP ħ * mP ħ) + mvToWeyl ħ A.a11 * (mP ħ * mZ ħ) +
    mvToWeyl ħ A.a02 * (mZ ħ * mZ ħ) + mvToWeyl ħ A.a10 * mP ħ +
    mvToWeyl ħ A.a01 * mZ ħ + mvToWeyl ħ A.a00) * B.toWeyl ħ = _
  simp only [add_mul]
  rw [toWeyl_mul_row20, toWeyl_mul_row11, toWeyl_mul_row02,
      toWeyl_mul_row10, toWeyl_mul_row01, toWeyl_mul_row00]
  rw [sum15_add, sum15_add, sum15_add, sum15_add, sum15_add]
  have eq40 : A.a20 * B.a20 + 0 + 0 + 0 + 0 + 0 = p40 A B := by unfold p40; ring
  have eq31 : A.a20 * B.a11 + A.a11 * B.a20 + 0 + 0 + 0 + 0 = p31 A B := by unfold p31; ring
  have eq22 : A.a20 * B.a02 + A.a11 * B.a11 + A.a02 * B.a20 + 0 + 0 + 0 = p22 A B := by
    unfold p22; ring
  have eq13 : 0 + A.a11 * B.a02 + A.a02 * B.a11 + 0 + 0 + 0 = p13 A B := by unfold p13; ring
  have eq04 : 0 + 0 + A.a02 * B.a02 + 0 + 0 + 0 = p04 A B := by unfold p04; ring
  have eq30 : (A.a20 * B.a10 + MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a20)) +
      MvPolynomial.C ħ * (A.a11 * dq B.a20) + 0 + A.a10 * B.a20 + 0 + 0 = p30 ħ A B := by
    unfold p30; ring
  have eq21 : (A.a20 * B.a01 + MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a11)) +
      (A.a11 * B.a10 + MvPolynomial.C ħ * (A.a11 * dx B.a20) +
        MvPolynomial.C ħ * (A.a11 * dq B.a11)) +
      MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a20) + A.a10 * B.a11 + A.a01 * B.a20 + 0 =
        p21 ħ A B := by
    unfold p21; ring
  have eq12 : MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a02) +
      (A.a11 * B.a01 + MvPolynomial.C ħ * (A.a11 * dx B.a11) +
        MvPolynomial.C ħ * (A.a11 * dq B.a02)) +
      (A.a02 * B.a10 + MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a11)) +
      A.a10 * B.a02 + A.a01 * B.a11 + 0 = p12 ħ A B := by
    unfold p12; ring
  have eq03 : 0 + MvPolynomial.C ħ * (A.a11 * dx B.a02) +
      (A.a02 * B.a01 + MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a02)) + 0 + A.a01 * B.a02 + 0 =
        p03 ħ A B := by
    unfold p03; ring
  have eq20 : (A.a20 * B.a00 + MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a10) +
        MvPolynomial.C (ħ * ħ) * (A.a20 * dxx B.a20)) +
      (MvPolynomial.C ħ * (A.a11 * dq B.a10) + MvPolynomial.C (ħ * ħ) * (A.a11 * dxq B.a20)) +
      MvPolynomial.C (ħ * ħ) * (A.a02 * dqq B.a20) +
      (A.a10 * B.a10 + MvPolynomial.C ħ * (A.a10 * dx B.a20)) +
      MvPolynomial.C ħ * (A.a01 * dq B.a20) + A.a00 * B.a20 = p20 ħ A B := by
    unfold p20; ring
  have eq11 : (MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a01) +
        MvPolynomial.C (ħ * ħ) * (A.a20 * dxx B.a11)) +
      (A.a11 * B.a00 + MvPolynomial.C ħ * (A.a11 * dx B.a10) +
        MvPolynomial.C ħ * (A.a11 * dq B.a01) +
        MvPolynomial.C (ħ * ħ) * (A.a11 * dxq B.a11)) +
      (MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a10) + MvPolynomial.C (ħ * ħ) * (A.a02 * dqq B.a11)) +
      (A.a10 * B.a01 + MvPolynomial.C ħ * (A.a10 * dx B.a11)) +
      (A.a01 * B.a10 + MvPolynomial.C ħ * (A.a01 * dq B.a11)) + A.a00 * B.a11 = p11 ħ A B := by
    unfold p11; ring
  have eq02 : MvPolynomial.C (ħ * ħ) * (A.a20 * dxx B.a02) +
      (MvPolynomial.C ħ * (A.a11 * dx B.a01) + MvPolynomial.C (ħ * ħ) * (A.a11 * dxq B.a02)) +
      (A.a02 * B.a00 + MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a01) +
        MvPolynomial.C (ħ * ħ) * (A.a02 * dqq B.a02)) +
      MvPolynomial.C ħ * (A.a10 * dx B.a02) +
      (A.a01 * B.a01 + MvPolynomial.C ħ * (A.a01 * dq B.a02)) + A.a00 * B.a02 = p02 ħ A B := by
    unfold p02; ring
  have eq10 : (MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a00) +
        MvPolynomial.C (ħ * ħ) * (A.a20 * dxx B.a10)) +
      (MvPolynomial.C ħ * (A.a11 * dq B.a00) + MvPolynomial.C (ħ * ħ) * (A.a11 * dxq B.a10)) +
      MvPolynomial.C (ħ * ħ) * (A.a02 * dqq B.a10) +
      (A.a10 * B.a00 + MvPolynomial.C ħ * (A.a10 * dx B.a10)) +
      MvPolynomial.C ħ * (A.a01 * dq B.a10) + A.a00 * B.a10 = p10 ħ A B := by
    unfold p10; ring
  have eq01 : MvPolynomial.C (ħ * ħ) * (A.a20 * dxx B.a01) +
      (MvPolynomial.C ħ * (A.a11 * dx B.a00) + MvPolynomial.C (ħ * ħ) * (A.a11 * dxq B.a01)) +
      (MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a00) + MvPolynomial.C (ħ * ħ) * (A.a02 * dqq B.a01)) +
      MvPolynomial.C ħ * (A.a10 * dx B.a01) +
      (A.a01 * B.a00 + MvPolynomial.C ħ * (A.a01 * dq B.a01)) + A.a00 * B.a01 = p01 ħ A B := by
    unfold p01; ring
  have eq00 : MvPolynomial.C (ħ * ħ) * (A.a20 * dxx B.a00) +
      MvPolynomial.C (ħ * ħ) * (A.a11 * dxq B.a00) +
      MvPolynomial.C (ħ * ħ) * (A.a02 * dqq B.a00) +
      MvPolynomial.C ħ * (A.a10 * dx B.a00) +
      MvPolynomial.C ħ * (A.a01 * dq B.a00) + A.a00 * B.a00 = p00 ħ A B := by
    unfold p00; ring
  rw [eq40, eq31, eq22, eq13, eq04, eq30, eq21, eq12, eq03, eq20, eq11, eq02, eq10, eq01, eq00]

-- The 10 commutator slots of `[A, B] - target` (`deg 4` slots cancel identically!)
/-- Definition `c30` in the DC₂ minimal-quadratic construction. -/
def c30 (ħ : ℤ) (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ := p30 ħ A B - p30 ħ B A
/-- Definition `c21` in the DC₂ minimal-quadratic construction. -/
def c21 (ħ : ℤ) (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ := p21 ħ A B - p21 ħ B A
/-- Definition `c12` in the DC₂ minimal-quadratic construction. -/
def c12 (ħ : ℤ) (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ := p12 ħ A B - p12 ħ B A
/-- Definition `c03` in the DC₂ minimal-quadratic construction. -/
def c03 (ħ : ℤ) (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ := p03 ħ A B - p03 ħ B A
/-- Definition `c20` in the DC₂ minimal-quadratic construction. -/
def c20 (ħ : ℤ) (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ := p20 ħ A B - p20 ħ B A
/-- Definition `c11` in the DC₂ minimal-quadratic construction. -/
def c11 (ħ : ℤ) (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ := p11 ħ A B - p11 ħ B A
/-- Definition `c02` in the DC₂ minimal-quadratic construction. -/
def c02 (ħ : ℤ) (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ := p02 ħ A B - p02 ħ B A
/-- Definition `c10` in the DC₂ minimal-quadratic construction. -/
def c10 (ħ : ℤ) (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ := p10 ħ A B - p10 ħ B A
/-- Definition `c01` in the DC₂ minimal-quadratic construction. -/
def c01 (ħ : ℤ) (A B : MvQuadOp) : MvPolynomial (Fin 2) ℤ := p01 ħ A B - p01 ħ B A
/-- Definition `c00` in the DC₂ minimal-quadratic construction. -/
def c00 (ħ : ℤ) (A B : MvQuadOp) (target : ℤ) : MvPolynomial (Fin 2) ℤ :=
  p00 ħ A B - p00 ħ B A - MvPolynomial.C target

theorem comm_eq_of_slots_zero (ħ : ℤ) (A B : MvQuadOp) (target : ℤ)
    (h30 : c30 ħ A B = 0) (h21 : c21 ħ A B = 0) (h12 : c12 ħ A B = 0) (h03 : c03 ħ A B = 0)
    (h20 : c20 ħ A B = 0) (h11 : c11 ħ A B = 0) (h02 : c02 ħ A B = 0)
    (h10 : c10 ħ A B = 0) (h01 : c01 ħ A B = 0) (h00 : c00 ħ A B target = 0) :
    A.toWeyl ħ * B.toWeyl ħ - B.toWeyl ħ * A.toWeyl ħ = algebraMap ℤ _ target := by
  have hp40 : p40 A B = p40 B A := by unfold p40; ring
  have hp31 : p31 A B = p31 B A := by unfold p31; ring
  have hp22 : p22 A B = p22 B A := by unfold p22; ring
  have hp13 : p13 A B = p13 B A := by unfold p13; ring
  have hp04 : p04 A B = p04 B A := by unfold p04; ring
  have hp30 : p30 ħ A B = p30 ħ B A := sub_eq_zero.mp h30
  have hp21 : p21 ħ A B = p21 ħ B A := sub_eq_zero.mp h21
  have hp12 : p12 ħ A B = p12 ħ B A := sub_eq_zero.mp h12
  have hp03 : p03 ħ A B = p03 ħ B A := sub_eq_zero.mp h03
  have hp20 : p20 ħ A B = p20 ħ B A := sub_eq_zero.mp h20
  have hp11 : p11 ħ A B = p11 ħ B A := sub_eq_zero.mp h11
  have hp02 : p02 ħ A B = p02 ħ B A := sub_eq_zero.mp h02
  have hp10 : p10 ħ A B = p10 ħ B A := sub_eq_zero.mp h10
  have hp01 : p01 ħ A B = p01 ħ B A := sub_eq_zero.mp h01
  have hp00 : p00 ħ A B = p00 ħ B A + MvPolynomial.C target := by
    unfold c00 at h00
    rw [sub_eq_zero] at h00
    exact (eq_add_of_sub_eq h00).trans (add_comm _ _)
  rw [toWeyl_mul, toWeyl_mul, hp40, hp31, hp22, hp13, hp04,
      hp30, hp21, hp12, hp03, hp20, hp11, hp02, hp10, hp01, hp00, map_add, mvToWeyl_C]
  abel

/-! #### Uniform `degQ` and `l1Norm` Bounds for `MvQuadOp` -/

/-- Uniform degree-`≤ 23` and `l1Norm ≤ B` predicate on all 6 slots and 1st/2nd derivatives. -/
def Bounded (A : MvQuadOp) (B : ℕ) : Prop :=
  (∀ f ∈ ([A.a20, A.a11, A.a02, A.a10, A.a01, A.a00] : List (MvPolynomial (Fin 2) ℤ)),
    (∀ m ∈ f.support, m 1 ≤ 23) ∧
    l1Norm f ≤ B ∧ l1Norm (dx f) ≤ B ∧ l1Norm (dq f) ≤ B ∧
    l1Norm (dxx f) ≤ B ∧ l1Norm (dxq f) ≤ B ∧ l1Norm (dqq f) ≤ B)

private lemma degQ_p_bound {A B : MvQuadOp} {N : ℕ} (hA : A.Bounded N) (hB : B.Bounded N) :
    ∀ f ∈ ([A.a20, A.a11, A.a02, A.a10, A.a01, A.a00] : List _),
    ∀ g ∈ ([B.a20, B.a11, B.a02, B.a10, B.a01, B.a00] : List _),
      (∀ m ∈ (f * g).support, m 1 ≤ kronDQ) ∧
      (∀ m ∈ (f * dx g).support, m 1 ≤ kronDQ) ∧
      (∀ m ∈ (f * dq g).support, m 1 ≤ kronDQ) ∧
      (∀ m ∈ (f * dxx g).support, m 1 ≤ kronDQ) ∧
      (∀ m ∈ (f * dxq g).support, m 1 ≤ kronDQ) ∧
      (∀ m ∈ (f * dqq g).support, m 1 ≤ kronDQ) := by
  intro f hf g hg
  have df := (hA f hf).1
  have dg := (hB g hg).1
  refine ⟨degQ_mul_le df dg, degQ_mul_le df (degQ_mvDeriv_le 0 dg),
          degQ_mul_le df (degQ_mvDeriv_le 1 dg),
          degQ_mul_le df (degQ_mvDeriv_le 0 (degQ_mvDeriv_le 0 dg)),
          degQ_mul_le df (degQ_mvDeriv_le 0 (degQ_mvDeriv_le 1 dg)),
          degQ_mul_le df (degQ_mvDeriv_le 1 (degQ_mvDeriv_le 1 dg))⟩

private lemma l1_pair_bound {f g : MvPolynomial (Fin 2) ℤ} {N : ℕ}
    (hf : l1Norm f ≤ N) (hg : l1Norm g ≤ N) : l1Norm (f * g) ≤ N * N :=
  (l1Norm_mul_le f g).trans (Nat.mul_le_mul hf hg)

private lemma l1_C_pair_bound {c : ℤ} {k : ℕ} (hc : c.natAbs ≤ k)
    {P : MvPolynomial (Fin 2) ℤ} {M : ℕ} (hP : l1Norm P ≤ M) :
    l1Norm (MvPolynomial.C c * P) ≤ k * M := by
  rw [l1Norm_C_mul]; exact Nat.mul_le_mul hc hP

-- Helper lemmas bounding every `p_ij` when `|ħ| ≤ 2` and `A.Bounded N, B.Bounded N`:
private lemma l1_p30_le {ħ : ℤ} (hħ : ħ.natAbs ≤ 2) {A B : MvQuadOp} {N : ℕ}
    (hA : A.Bounded N) (hB : B.Bounded N) : l1Norm (p30 ħ A B) ≤ 8 * (N * N) := by
  have ha20 := hA A.a20 (by simp); have ha11 := hA A.a11 (by simp); have ha10 := hA A.a10 (by simp)
  have hb20 := hB B.a20 (by simp); have hb10 := hB B.a10 (by simp)
  have h2ħ : (2 * ħ).natAbs ≤ 4 := by rw [Int.natAbs_mul]; change 2 * ħ.natAbs ≤ 4; omega
  unfold p30
  have t1 := l1_pair_bound ha20.2.1 hb10.2.1
  have t2 := l1_pair_bound ha10.2.1 hb20.2.1
  have t3 := l1_C_pair_bound h2ħ (l1_pair_bound ha20.2.1 hb20.2.2.1)
  have t4 := l1_C_pair_bound hħ (l1_pair_bound ha11.2.1 hb20.2.2.2.1)
  have := l1Norm_add_le
    (A.a20 * B.a10 + A.a10 * B.a20 + MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a20))
    (MvPolynomial.C ħ * (A.a11 * dq B.a20))
  have := l1Norm_add_le (A.a20 * B.a10 + A.a10 * B.a20)
    (MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a20))
  have := l1Norm_add_le (A.a20 * B.a10) (A.a10 * B.a20)
  omega

private lemma l1_p21_le {ħ : ℤ} (hħ : ħ.natAbs ≤ 2) {A B : MvQuadOp} {N : ℕ}
    (hA : A.Bounded N) (hB : B.Bounded N) : l1Norm (p21 ħ A B) ≤ 16 * (N * N) := by
  have ha20 := hA A.a20 (by simp); have ha11 := hA A.a11 (by simp); have ha02 := hA A.a02 (by simp)
  have ha10 := hA A.a10 (by simp); have ha01 := hA A.a01 (by simp)
  have hb20 := hB B.a20 (by simp); have hb11 := hB B.a11 (by simp)
  have hb10 := hB B.a10 (by simp); have hb01 := hB B.a01 (by simp)
  have h2ħ : (2 * ħ).natAbs ≤ 4 := by rw [Int.natAbs_mul]; change 2 * ħ.natAbs ≤ 4; omega
  unfold p21
  have t1 := l1_pair_bound ha20.2.1 hb01.2.1
  have t2 := l1_pair_bound ha11.2.1 hb10.2.1
  have t3 := l1_pair_bound ha10.2.1 hb11.2.1
  have t4 := l1_pair_bound ha01.2.1 hb20.2.1
  have t5 := l1_C_pair_bound h2ħ (l1_pair_bound ha20.2.1 hb11.2.2.1)
  have t6a := l1_pair_bound ha11.2.1 hb11.2.2.2.1
  have t6b := l1_pair_bound ha11.2.1 hb20.2.2.1
  have t6 := l1_C_pair_bound hħ ((l1Norm_add_le _ _).trans (Nat.add_le_add t6a t6b))
  have t7 := l1_C_pair_bound h2ħ (l1_pair_bound ha02.2.1 hb20.2.2.2.1)
  have h1 := l1Norm_add_le (A.a20 * B.a01) (A.a11 * B.a10)
  have h2 := l1Norm_add_le (A.a20 * B.a01 + A.a11 * B.a10) (A.a10 * B.a11)
  have h3 := l1Norm_add_le (A.a20 * B.a01 + A.a11 * B.a10 + A.a10 * B.a11) (A.a01 * B.a20)
  have h4 := l1Norm_add_le (A.a20 * B.a01 + A.a11 * B.a10 + A.a10 * B.a11 + A.a01 * B.a20)
    (MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a11))
  have h5 := l1Norm_add_le (A.a20 * B.a01 + A.a11 * B.a10 + A.a10 * B.a11 + A.a01 * B.a20 +
    MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a11))
    (MvPolynomial.C ħ * (A.a11 * dq B.a11 + A.a11 * dx B.a20))
  have h6 := l1Norm_add_le (A.a20 * B.a01 + A.a11 * B.a10 + A.a10 * B.a11 + A.a01 * B.a20 +
    MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a11) +
    MvPolynomial.C ħ * (A.a11 * dq B.a11 + A.a11 * dx B.a20))
    (MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a20))
  omega

private lemma l1_p12_le {ħ : ℤ} (hħ : ħ.natAbs ≤ 2) {A B : MvQuadOp} {N : ℕ}
    (hA : A.Bounded N) (hB : B.Bounded N) : l1Norm (p12 ħ A B) ≤ 16 * (N * N) := by
  have ha20 := hA A.a20 (by simp); have ha11 := hA A.a11 (by simp); have ha02 := hA A.a02 (by simp)
  have ha10 := hA A.a10 (by simp); have ha01 := hA A.a01 (by simp)
  have hb11 := hB B.a11 (by simp); have hb02 := hB B.a02 (by simp)
  have hb10 := hB B.a10 (by simp); have hb01 := hB B.a01 (by simp)
  have h2ħ : (2 * ħ).natAbs ≤ 4 := by rw [Int.natAbs_mul]; change 2 * ħ.natAbs ≤ 4; omega
  unfold p12
  have t1 := l1_pair_bound ha11.2.1 hb01.2.1
  have t2 := l1_pair_bound ha02.2.1 hb10.2.1
  have t3 := l1_pair_bound ha10.2.1 hb02.2.1
  have t4 := l1_pair_bound ha01.2.1 hb11.2.1
  have t5 := l1_C_pair_bound h2ħ (l1_pair_bound ha20.2.1 hb02.2.2.1)
  have t6a := l1_pair_bound ha11.2.1 hb02.2.2.2.1
  have t6b := l1_pair_bound ha11.2.1 hb11.2.2.1
  have t6 := l1_C_pair_bound hħ ((l1Norm_add_le _ _).trans (Nat.add_le_add t6a t6b))
  have t7 := l1_C_pair_bound h2ħ (l1_pair_bound ha02.2.1 hb11.2.2.2.1)
  have h1 := l1Norm_add_le (A.a11 * B.a01) (A.a02 * B.a10)
  have h2 := l1Norm_add_le (A.a11 * B.a01 + A.a02 * B.a10) (A.a10 * B.a02)
  have h3 := l1Norm_add_le (A.a11 * B.a01 + A.a02 * B.a10 + A.a10 * B.a02) (A.a01 * B.a11)
  have h4 := l1Norm_add_le (A.a11 * B.a01 + A.a02 * B.a10 + A.a10 * B.a02 + A.a01 * B.a11)
    (MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a02))
  have h5 := l1Norm_add_le (A.a11 * B.a01 + A.a02 * B.a10 + A.a10 * B.a02 + A.a01 * B.a11 +
    MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a02))
    (MvPolynomial.C ħ * (A.a11 * dq B.a02 + A.a11 * dx B.a11))
  have h6 := l1Norm_add_le (A.a11 * B.a01 + A.a02 * B.a10 + A.a10 * B.a02 + A.a01 * B.a11 +
    MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a02) +
    MvPolynomial.C ħ * (A.a11 * dq B.a02 + A.a11 * dx B.a11))
    (MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a11))
  omega

private lemma l1_p03_le {ħ : ℤ} (hħ : ħ.natAbs ≤ 2) {A B : MvQuadOp} {N : ℕ}
    (hA : A.Bounded N) (hB : B.Bounded N) : l1Norm (p03 ħ A B) ≤ 8 * (N * N) := by
  have ha11 := hA A.a11 (by simp); have ha02 := hA A.a02 (by simp); have ha01 := hA A.a01 (by simp)
  have hb02 := hB B.a02 (by simp); have hb01 := hB B.a01 (by simp)
  have h2ħ : (2 * ħ).natAbs ≤ 4 := by rw [Int.natAbs_mul]; change 2 * ħ.natAbs ≤ 4; omega
  unfold p03
  have t1 := l1_pair_bound ha02.2.1 hb01.2.1
  have t2 := l1_pair_bound ha01.2.1 hb02.2.1
  have t3 := l1_C_pair_bound hħ (l1_pair_bound ha11.2.1 hb02.2.2.1)
  have t4 := l1_C_pair_bound h2ħ (l1_pair_bound ha02.2.1 hb02.2.2.2.1)
  have h1 := l1Norm_add_le (A.a02 * B.a01) (A.a01 * B.a02)
  have h2 := l1Norm_add_le (A.a02 * B.a01 + A.a01 * B.a02) (MvPolynomial.C ħ * (A.a11 * dx B.a02))
  have h3 := l1Norm_add_le (A.a02 * B.a01 + A.a01 * B.a02 + MvPolynomial.C ħ * (A.a11 * dx B.a02))
    (MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a02))
  omega

private lemma l1_add3_le (u v w : MvPolynomial (Fin 2) ℤ) {M : ℕ}
    (hu : l1Norm u ≤ M) (hv : l1Norm v ≤ M) (hw : l1Norm w ≤ M) :
    l1Norm (u + v + w) ≤ 3 * M := by
  have h1 := l1Norm_add_le u v
  have h2 := l1Norm_add_le (u + v) w
  omega

private lemma l1_add4_le (u v w z : MvPolynomial (Fin 2) ℤ) {M : ℕ}
    (hu : l1Norm u ≤ M) (hv : l1Norm v ≤ M) (hw : l1Norm w ≤ M) (hz : l1Norm z ≤ M) :
    l1Norm (u + v + w + z) ≤ 4 * M := by
  have h1 := l1_add3_le u v w hu hv hw
  have h2 := l1Norm_add_le (u + v + w) z
  omega

private lemma l1_p20_le {ħ : ℤ} (hħ : ħ.natAbs ≤ 2) {A B : MvQuadOp} {N : ℕ}
    (hA : A.Bounded N) (hB : B.Bounded N) : l1Norm (p20 ħ A B) ≤ 25 * (N * N) := by
  have ha20 := hA A.a20 (by simp); have ha11 := hA A.a11 (by simp); have ha02 := hA A.a02 (by simp)
  have ha10 := hA A.a10 (by simp); have ha01 := hA A.a01 (by simp); have ha00 := hA A.a00 (by simp)
  have hb20 := hB B.a20 (by simp); have hb10 := hB B.a10 (by simp); have hb00 := hB B.a00 (by simp)
  have h2ħ : (2 * ħ).natAbs ≤ 4 := by rw [Int.natAbs_mul]; change 2 * ħ.natAbs ≤ 4; omega
  have hħ2 : (ħ * ħ).natAbs ≤ 4 := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul hħ hħ
  unfold p20
  have s1 := l1_add3_le _ _ _ (l1_pair_bound ha20.2.1 hb00.2.1) (l1_pair_bound ha10.2.1 hb10.2.1)
    (l1_pair_bound ha00.2.1 hb20.2.1)
  have s2 := l1_C_pair_bound h2ħ (l1_pair_bound ha20.2.1 hb10.2.2.1)
  have s3 := l1_C_pair_bound hħ (l1_add3_le _ _ _ (l1_pair_bound ha11.2.1 hb10.2.2.2.1)
    (l1_pair_bound ha10.2.1 hb20.2.2.1) (l1_pair_bound ha01.2.1 hb20.2.2.2.1))
  have s4 := l1_C_pair_bound hħ2 (l1_add3_le _ _ _ (l1_pair_bound ha20.2.1 hb20.2.2.2.2.1)
    (l1_pair_bound ha11.2.1 hb20.2.2.2.2.2.1) (l1_pair_bound ha02.2.1 hb20.2.2.2.2.2.2))
  have h1 := l1Norm_add_le (A.a20 * B.a00 + A.a10 * B.a10 + A.a00 * B.a20)
    (MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a10))
  have h2 := l1Norm_add_le (A.a20 * B.a00 + A.a10 * B.a10 + A.a00 * B.a20 +
    MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a10))
    (MvPolynomial.C ħ * (A.a11 * dq B.a10 + A.a10 * dx B.a20 + A.a01 * dq B.a20))
  have h3 := l1Norm_add_le (A.a20 * B.a00 + A.a10 * B.a10 + A.a00 * B.a20 +
    MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a10) +
    MvPolynomial.C ħ * (A.a11 * dq B.a10 + A.a10 * dx B.a20 + A.a01 * dq B.a20))
    (MvPolynomial.C (ħ * ħ) * (A.a20 * dxx B.a20 + A.a11 * dxq B.a20 + A.a02 * dqq B.a20))
  omega

private lemma l1_p11_le {ħ : ℤ} (hħ : ħ.natAbs ≤ 2) {A B : MvQuadOp} {N : ℕ}
    (hA : A.Bounded N) (hB : B.Bounded N) : l1Norm (p11 ħ A B) ≤ 32 * (N * N) := by
  have ha20 := hA A.a20 (by simp); have ha11 := hA A.a11 (by simp); have ha02 := hA A.a02 (by simp)
  have ha10 := hA A.a10 (by simp); have ha01 := hA A.a01 (by simp); have ha00 := hA A.a00 (by simp)
  have hb11 := hB B.a11 (by simp); have hb10 := hB B.a10 (by simp); have hb01 := hB B.a01 (by simp)
  have hb00 := hB B.a00 (by simp)
  have h2ħ : (2 * ħ).natAbs ≤ 4 := by rw [Int.natAbs_mul]; change 2 * ħ.natAbs ≤ 4; omega
  have hħ2 : (ħ * ħ).natAbs ≤ 4 := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul hħ hħ
  unfold p11
  have s1 := l1_add4_le _ _ _ _ (l1_pair_bound ha11.2.1 hb00.2.1) (l1_pair_bound ha10.2.1 hb01.2.1)
    (l1_pair_bound ha01.2.1 hb10.2.1) (l1_pair_bound ha00.2.1 hb11.2.1)
  have s2 := l1_C_pair_bound h2ħ ((l1Norm_add_le _ _).trans
    (Nat.add_le_add (l1_pair_bound ha20.2.1 hb01.2.2.1) (l1_pair_bound ha02.2.1 hb10.2.2.2.1)))
  have s3 := l1_C_pair_bound hħ (l1_add4_le _ _ _ _ (l1_pair_bound ha11.2.1 hb01.2.2.2.1)
    (l1_pair_bound ha11.2.1 hb10.2.2.1) (l1_pair_bound ha10.2.1 hb11.2.2.1)
    (l1_pair_bound ha01.2.1 hb11.2.2.2.1))
  have s4 := l1_C_pair_bound hħ2 (l1_add3_le _ _ _ (l1_pair_bound ha20.2.1 hb11.2.2.2.2.1)
    (l1_pair_bound ha11.2.1 hb11.2.2.2.2.2.1) (l1_pair_bound ha02.2.1 hb11.2.2.2.2.2.2))
  have h1 := l1Norm_add_le (A.a11 * B.a00 + A.a10 * B.a01 + A.a01 * B.a10 + A.a00 * B.a11)
    (MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a01 + A.a02 * dq B.a10))
  have h2 := l1Norm_add_le (A.a11 * B.a00 + A.a10 * B.a01 + A.a01 * B.a10 + A.a00 * B.a11 +
    MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a01 + A.a02 * dq B.a10))
    (MvPolynomial.C ħ * (A.a11 * dq B.a01 + A.a11 * dx B.a10 + A.a10 * dx B.a11 + A.a01 * dq B.a11))
  have h3 := l1Norm_add_le (A.a11 * B.a00 + A.a10 * B.a01 + A.a01 * B.a10 + A.a00 * B.a11 +
    MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a01 + A.a02 * dq B.a10) +
    MvPolynomial.C ħ * (A.a11 * dq B.a01 + A.a11 * dx B.a10 + A.a10 * dx B.a11 + A.a01 * dq B.a11))
    (MvPolynomial.C (ħ * ħ) * (A.a20 * dxx B.a11 + A.a11 * dxq B.a11 + A.a02 * dqq B.a11))
  omega

private lemma l1_p02_le {ħ : ℤ} (hħ : ħ.natAbs ≤ 2) {A B : MvQuadOp} {N : ℕ}
    (hA : A.Bounded N) (hB : B.Bounded N) : l1Norm (p02 ħ A B) ≤ 25 * (N * N) := by
  have ha20 := hA A.a20 (by simp); have ha11 := hA A.a11 (by simp); have ha02 := hA A.a02 (by simp)
  have ha10 := hA A.a10 (by simp); have ha01 := hA A.a01 (by simp); have ha00 := hA A.a00 (by simp)
  have hb02 := hB B.a02 (by simp); have hb01 := hB B.a01 (by simp); have hb00 := hB B.a00 (by simp)
  have h2ħ : (2 * ħ).natAbs ≤ 4 := by rw [Int.natAbs_mul]; change 2 * ħ.natAbs ≤ 4; omega
  have hħ2 : (ħ * ħ).natAbs ≤ 4 := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul hħ hħ
  unfold p02
  have s1 := l1_add3_le _ _ _ (l1_pair_bound ha02.2.1 hb00.2.1) (l1_pair_bound ha01.2.1 hb01.2.1)
    (l1_pair_bound ha00.2.1 hb02.2.1)
  have s2 := l1_C_pair_bound h2ħ (l1_pair_bound ha02.2.1 hb01.2.2.2.1)
  have s3 := l1_C_pair_bound hħ (l1_add3_le _ _ _ (l1_pair_bound ha11.2.1 hb01.2.2.1)
    (l1_pair_bound ha10.2.1 hb02.2.2.1) (l1_pair_bound ha01.2.1 hb02.2.2.2.1))
  have s4 := l1_C_pair_bound hħ2 (l1_add3_le _ _ _ (l1_pair_bound ha20.2.1 hb02.2.2.2.2.1)
    (l1_pair_bound ha11.2.1 hb02.2.2.2.2.2.1) (l1_pair_bound ha02.2.1 hb02.2.2.2.2.2.2))
  have h1 := l1Norm_add_le (A.a02 * B.a00 + A.a01 * B.a01 + A.a00 * B.a02)
    (MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a01))
  have h2 := l1Norm_add_le (A.a02 * B.a00 + A.a01 * B.a01 + A.a00 * B.a02 +
    MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a01))
    (MvPolynomial.C ħ * (A.a11 * dx B.a01 + A.a10 * dx B.a02 + A.a01 * dq B.a02))
  have h3 := l1Norm_add_le (A.a02 * B.a00 + A.a01 * B.a01 + A.a00 * B.a02 +
    MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a01) +
    MvPolynomial.C ħ * (A.a11 * dx B.a01 + A.a10 * dx B.a02 + A.a01 * dq B.a02))
    (MvPolynomial.C (ħ * ħ) * (A.a20 * dxx B.a02 + A.a11 * dxq B.a02 + A.a02 * dqq B.a02))
  omega

private lemma l1_p10_le {ħ : ℤ} (hħ : ħ.natAbs ≤ 2) {A B : MvQuadOp} {N : ℕ}
    (hA : A.Bounded N) (hB : B.Bounded N) : l1Norm (p10 ħ A B) ≤ 24 * (N * N) := by
  have ha20 := hA A.a20 (by simp); have ha11 := hA A.a11 (by simp); have ha02 := hA A.a02 (by simp)
  have ha10 := hA A.a10 (by simp); have ha01 := hA A.a01 (by simp); have ha00 := hA A.a00 (by simp)
  have hb10 := hB B.a10 (by simp); have hb00 := hB B.a00 (by simp)
  have h2ħ : (2 * ħ).natAbs ≤ 4 := by rw [Int.natAbs_mul]; change 2 * ħ.natAbs ≤ 4; omega
  have hħ2 : (ħ * ħ).natAbs ≤ 4 := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul hħ hħ
  unfold p10
  have s1 := (l1Norm_add_le _ _).trans (Nat.add_le_add (l1_pair_bound ha10.2.1 hb00.2.1)
    (l1_pair_bound ha00.2.1 hb10.2.1))
  have s2 := l1_C_pair_bound h2ħ (l1_pair_bound ha20.2.1 hb00.2.2.1)
  have s3 := l1_C_pair_bound hħ (l1_add3_le _ _ _ (l1_pair_bound ha11.2.1 hb00.2.2.2.1)
    (l1_pair_bound ha10.2.1 hb10.2.2.1) (l1_pair_bound ha01.2.1 hb10.2.2.2.1))
  have s4 := l1_C_pair_bound hħ2 (l1_add3_le _ _ _ (l1_pair_bound ha20.2.1 hb10.2.2.2.2.1)
    (l1_pair_bound ha11.2.1 hb10.2.2.2.2.2.1) (l1_pair_bound ha02.2.1 hb10.2.2.2.2.2.2))
  have h1 := l1Norm_add_le (A.a10 * B.a00 + A.a00 * B.a10)
    (MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a00))
  have h2 := l1Norm_add_le
    (A.a10 * B.a00 + A.a00 * B.a10 + MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a00))
    (MvPolynomial.C ħ * (A.a11 * dq B.a00 + A.a10 * dx B.a10 + A.a01 * dq B.a10))
  have h3 := l1Norm_add_le
    (A.a10 * B.a00 + A.a00 * B.a10 + MvPolynomial.C (2 * ħ) * (A.a20 * dx B.a00) +
    MvPolynomial.C ħ * (A.a11 * dq B.a00 + A.a10 * dx B.a10 + A.a01 * dq B.a10))
    (MvPolynomial.C (ħ * ħ) * (A.a20 * dxx B.a10 + A.a11 * dxq B.a10 + A.a02 * dqq B.a10))
  omega

private lemma l1_p01_le {ħ : ℤ} (hħ : ħ.natAbs ≤ 2) {A B : MvQuadOp} {N : ℕ}
    (hA : A.Bounded N) (hB : B.Bounded N) : l1Norm (p01 ħ A B) ≤ 24 * (N * N) := by
  have ha20 := hA A.a20 (by simp); have ha11 := hA A.a11 (by simp); have ha02 := hA A.a02 (by simp)
  have ha10 := hA A.a10 (by simp); have ha01 := hA A.a01 (by simp); have ha00 := hA A.a00 (by simp)
  have hb01 := hB B.a01 (by simp); have hb00 := hB B.a00 (by simp)
  have h2ħ : (2 * ħ).natAbs ≤ 4 := by rw [Int.natAbs_mul]; change 2 * ħ.natAbs ≤ 4; omega
  have hħ2 : (ħ * ħ).natAbs ≤ 4 := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul hħ hħ
  unfold p01
  have s1 := (l1Norm_add_le _ _).trans (Nat.add_le_add (l1_pair_bound ha01.2.1 hb00.2.1)
    (l1_pair_bound ha00.2.1 hb01.2.1))
  have s2 := l1_C_pair_bound h2ħ (l1_pair_bound ha02.2.1 hb00.2.2.2.1)
  have s3 := l1_C_pair_bound hħ (l1_add3_le _ _ _ (l1_pair_bound ha11.2.1 hb00.2.2.1)
    (l1_pair_bound ha10.2.1 hb01.2.2.1) (l1_pair_bound ha01.2.1 hb01.2.2.2.1))
  have s4 := l1_C_pair_bound hħ2 (l1_add3_le _ _ _ (l1_pair_bound ha20.2.1 hb01.2.2.2.2.1)
    (l1_pair_bound ha11.2.1 hb01.2.2.2.2.2.1) (l1_pair_bound ha02.2.1 hb01.2.2.2.2.2.2))
  have h1 := l1Norm_add_le (A.a01 * B.a00 + A.a00 * B.a01)
    (MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a00))
  have h2 := l1Norm_add_le
    (A.a01 * B.a00 + A.a00 * B.a01 + MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a00))
    (MvPolynomial.C ħ * (A.a11 * dx B.a00 + A.a10 * dx B.a01 + A.a01 * dq B.a01))
  have h3 := l1Norm_add_le
    (A.a01 * B.a00 + A.a00 * B.a01 + MvPolynomial.C (2 * ħ) * (A.a02 * dq B.a00) +
    MvPolynomial.C ħ * (A.a11 * dx B.a00 + A.a10 * dx B.a01 + A.a01 * dq B.a01))
    (MvPolynomial.C (ħ * ħ) * (A.a20 * dxx B.a01 + A.a11 * dxq B.a01 + A.a02 * dqq B.a01))
  omega

private lemma l1_p00_le {ħ : ℤ} (hħ : ħ.natAbs ≤ 2) {A B : MvQuadOp} {N : ℕ}
    (hA : A.Bounded N) (hB : B.Bounded N) : l1Norm (p00 ħ A B) ≤ 17 * (N * N) := by
  have ha20 := hA A.a20 (by simp); have ha11 := hA A.a11 (by simp); have ha02 := hA A.a02 (by simp)
  have ha10 := hA A.a10 (by simp); have ha01 := hA A.a01 (by simp); have ha00 := hA A.a00 (by simp)
  have hb00 := hB B.a00 (by simp)
  have hħ2 : (ħ * ħ).natAbs ≤ 4 := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul hħ hħ
  unfold p00
  have s1 := l1_pair_bound ha00.2.1 hb00.2.1
  have s2 := l1_C_pair_bound hħ ((l1Norm_add_le _ _).trans
    (Nat.add_le_add (l1_pair_bound ha10.2.1 hb00.2.2.1) (l1_pair_bound ha01.2.1 hb00.2.2.2.1)))
  have s3 := l1_C_pair_bound hħ2 (l1_add3_le _ _ _ (l1_pair_bound ha20.2.1 hb00.2.2.2.2.1)
    (l1_pair_bound ha11.2.1 hb00.2.2.2.2.2.1) (l1_pair_bound ha02.2.1 hb00.2.2.2.2.2.2))
  have h1 := l1Norm_add_le (A.a00 * B.a00)
    (MvPolynomial.C ħ * (A.a10 * dx B.a00 + A.a01 * dq B.a00))
  have h2 := l1Norm_add_le
    (A.a00 * B.a00 + MvPolynomial.C ħ * (A.a10 * dx B.a00 + A.a01 * dq B.a00))
    (MvPolynomial.C (ħ * ħ) * (A.a20 * dxx B.a00 + A.a11 * dxq B.a00 + A.a02 * dqq B.a00))
  omega

-- `degQ ≤ kronDQ` for all 10 `p_ij` slots:
private lemma degQ_p30 {ħ : ℤ} {A B : MvQuadOp} {N : ℕ} (hA : A.Bounded N) (hB : B.Bounded N) :
    ∀ m ∈ (p30 ħ A B).support, m 1 ≤ kronDQ := by
  have h := degQ_p_bound hA hB
  unfold p30
  refine degQ_add_le (degQ_add_le (degQ_add_le ?_ ?_) (degQ_C_mul_le _ ?_)) (degQ_C_mul_le _ ?_)
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).2.1
  · exact (h _ (by simp) _ (by simp)).2.2.1

private lemma degQ_p21 {ħ : ℤ} {A B : MvQuadOp} {N : ℕ} (hA : A.Bounded N) (hB : B.Bounded N) :
    ∀ m ∈ (p21 ħ A B).support, m 1 ≤ kronDQ := by
  have h := degQ_p_bound hA hB
  unfold p21
  refine degQ_add_le (degQ_add_le (degQ_add_le (degQ_add_le (degQ_add_le (degQ_add_le ?_ ?_) ?_) ?_)
    (degQ_C_mul_le _ ?_)) (degQ_C_mul_le _ (degQ_add_le ?_ ?_))) (degQ_C_mul_le _ ?_)
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).2.1
  · exact (h _ (by simp) _ (by simp)).2.2.1
  · exact (h _ (by simp) _ (by simp)).2.1
  · exact (h _ (by simp) _ (by simp)).2.2.1

private lemma degQ_p12 {ħ : ℤ} {A B : MvQuadOp} {N : ℕ} (hA : A.Bounded N) (hB : B.Bounded N) :
    ∀ m ∈ (p12 ħ A B).support, m 1 ≤ kronDQ := by
  have h := degQ_p_bound hA hB
  unfold p12
  refine degQ_add_le (degQ_add_le (degQ_add_le (degQ_add_le (degQ_add_le (degQ_add_le ?_ ?_) ?_) ?_)
    (degQ_C_mul_le _ ?_)) (degQ_C_mul_le _ (degQ_add_le ?_ ?_))) (degQ_C_mul_le _ ?_)
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).2.1
  · exact (h _ (by simp) _ (by simp)).2.2.1
  · exact (h _ (by simp) _ (by simp)).2.1
  · exact (h _ (by simp) _ (by simp)).2.2.1

private lemma degQ_p03 {ħ : ℤ} {A B : MvQuadOp} {N : ℕ} (hA : A.Bounded N) (hB : B.Bounded N) :
    ∀ m ∈ (p03 ħ A B).support, m 1 ≤ kronDQ := by
  have h := degQ_p_bound hA hB
  unfold p03
  refine degQ_add_le (degQ_add_le (degQ_add_le ?_ ?_) (degQ_C_mul_le _ ?_)) (degQ_C_mul_le _ ?_)
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).2.1
  · exact (h _ (by simp) _ (by simp)).2.2.1

private lemma degQ_p20 {ħ : ℤ} {A B : MvQuadOp} {N : ℕ} (hA : A.Bounded N) (hB : B.Bounded N) :
    ∀ m ∈ (p20 ħ A B).support, m 1 ≤ kronDQ := by
  have h := degQ_p_bound hA hB
  unfold p20
  refine degQ_add_le (degQ_add_le (degQ_add_le (degQ_add_le (degQ_add_le ?_ ?_) ?_)
    (degQ_C_mul_le _ ?_)) (degQ_C_mul_le _ (degQ_add_le (degQ_add_le ?_ ?_) ?_)))
    (degQ_C_mul_le _ (degQ_add_le (degQ_add_le ?_ ?_) ?_))
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).2.1
  · exact (h _ (by simp) _ (by simp)).2.2.1
  · exact (h _ (by simp) _ (by simp)).2.1
  · exact (h _ (by simp) _ (by simp)).2.2.1
  · exact (h _ (by simp) _ (by simp)).2.2.2.1
  · exact (h _ (by simp) _ (by simp)).2.2.2.2.1
  · exact (h _ (by simp) _ (by simp)).2.2.2.2.2

private lemma degQ_p11 {ħ : ℤ} {A B : MvQuadOp} {N : ℕ} (hA : A.Bounded N) (hB : B.Bounded N) :
    ∀ m ∈ (p11 ħ A B).support, m 1 ≤ kronDQ := by
  have h := degQ_p_bound hA hB
  unfold p11
  refine degQ_add_le (degQ_add_le (degQ_add_le (degQ_add_le (degQ_add_le (degQ_add_le ?_ ?_) ?_) ?_)
    (degQ_C_mul_le _ (degQ_add_le ?_ ?_)))
    (degQ_C_mul_le _ (degQ_add_le (degQ_add_le (degQ_add_le ?_ ?_) ?_) ?_)))
    (degQ_C_mul_le _ (degQ_add_le (degQ_add_le ?_ ?_) ?_))
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).2.1
  · exact (h _ (by simp) _ (by simp)).2.2.1
  · exact (h _ (by simp) _ (by simp)).2.2.1
  · exact (h _ (by simp) _ (by simp)).2.1
  · exact (h _ (by simp) _ (by simp)).2.1
  · exact (h _ (by simp) _ (by simp)).2.2.1
  · exact (h _ (by simp) _ (by simp)).2.2.2.1
  · exact (h _ (by simp) _ (by simp)).2.2.2.2.1
  · exact (h _ (by simp) _ (by simp)).2.2.2.2.2

private lemma degQ_p02 {ħ : ℤ} {A B : MvQuadOp} {N : ℕ} (hA : A.Bounded N) (hB : B.Bounded N) :
    ∀ m ∈ (p02 ħ A B).support, m 1 ≤ kronDQ := by
  have h := degQ_p_bound hA hB
  unfold p02
  refine degQ_add_le (degQ_add_le (degQ_add_le (degQ_add_le (degQ_add_le ?_ ?_) ?_)
    (degQ_C_mul_le _ ?_)) (degQ_C_mul_le _ (degQ_add_le (degQ_add_le ?_ ?_) ?_)))
    (degQ_C_mul_le _ (degQ_add_le (degQ_add_le ?_ ?_) ?_))
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).2.2.1
  · exact (h _ (by simp) _ (by simp)).2.1
  · exact (h _ (by simp) _ (by simp)).2.1
  · exact (h _ (by simp) _ (by simp)).2.2.1
  · exact (h _ (by simp) _ (by simp)).2.2.2.1
  · exact (h _ (by simp) _ (by simp)).2.2.2.2.1
  · exact (h _ (by simp) _ (by simp)).2.2.2.2.2

private lemma degQ_p10 {ħ : ℤ} {A B : MvQuadOp} {N : ℕ} (hA : A.Bounded N) (hB : B.Bounded N) :
    ∀ m ∈ (p10 ħ A B).support, m 1 ≤ kronDQ := by
  have h := degQ_p_bound hA hB
  unfold p10
  refine degQ_add_le (degQ_add_le (degQ_add_le (degQ_add_le ?_ ?_)
    (degQ_C_mul_le _ ?_)) (degQ_C_mul_le _ (degQ_add_le (degQ_add_le ?_ ?_) ?_)))
    (degQ_C_mul_le _ (degQ_add_le (degQ_add_le ?_ ?_) ?_))
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).2.1
  · exact (h _ (by simp) _ (by simp)).2.2.1
  · exact (h _ (by simp) _ (by simp)).2.1
  · exact (h _ (by simp) _ (by simp)).2.2.1
  · exact (h _ (by simp) _ (by simp)).2.2.2.1
  · exact (h _ (by simp) _ (by simp)).2.2.2.2.1
  · exact (h _ (by simp) _ (by simp)).2.2.2.2.2

private lemma degQ_p01 {ħ : ℤ} {A B : MvQuadOp} {N : ℕ} (hA : A.Bounded N) (hB : B.Bounded N) :
    ∀ m ∈ (p01 ħ A B).support, m 1 ≤ kronDQ := by
  have h := degQ_p_bound hA hB
  unfold p01
  refine degQ_add_le (degQ_add_le (degQ_add_le (degQ_add_le ?_ ?_)
    (degQ_C_mul_le _ ?_)) (degQ_C_mul_le _ (degQ_add_le (degQ_add_le ?_ ?_) ?_)))
    (degQ_C_mul_le _ (degQ_add_le (degQ_add_le ?_ ?_) ?_))
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).2.2.1
  · exact (h _ (by simp) _ (by simp)).2.1
  · exact (h _ (by simp) _ (by simp)).2.1
  · exact (h _ (by simp) _ (by simp)).2.2.1
  · exact (h _ (by simp) _ (by simp)).2.2.2.1
  · exact (h _ (by simp) _ (by simp)).2.2.2.2.1
  · exact (h _ (by simp) _ (by simp)).2.2.2.2.2

private lemma degQ_p00 {ħ : ℤ} {A B : MvQuadOp} {N : ℕ} (hA : A.Bounded N) (hB : B.Bounded N) :
    ∀ m ∈ (p00 ħ A B).support, m 1 ≤ kronDQ := by
  have h := degQ_p_bound hA hB
  unfold p00
  refine degQ_add_le (degQ_add_le ?_ (degQ_C_mul_le _ (degQ_add_le ?_ ?_)))
    (degQ_C_mul_le _ (degQ_add_le (degQ_add_le ?_ ?_) ?_))
  · exact (h _ (by simp) _ (by simp)).1
  · exact (h _ (by simp) _ (by simp)).2.1
  · exact (h _ (by simp) _ (by simp)).2.2.1
  · exact (h _ (by simp) _ (by simp)).2.2.2.1
  · exact (h _ (by simp) _ (by simp)).2.2.2.2.1
  · exact (h _ (by simp) _ (by simp)).2.2.2.2.2

/-- Soundness theorem on `MvQuadOp`: if `A, B` are bounded by `pow2E480`, `|ħ| ≤ 2`,
    `|target| < pow2E480Sq`, and all 10 commutator slots evaluate to `0` at `(kronBX, kronBQ)`,
    then `[A.toWeyl ħ, B.toWeyl ħ] = algebraMap ℤ _ target`. -/
theorem comm_eq_of_kron {ħ : ℤ} (hħ : ħ.natAbs ≤ 2) {A B : MvQuadOp} {target : ℤ}
    (hA : A.Bounded pow2E480) (hB : B.Bounded pow2E480) (ht : target.natAbs < pow2E480Sq)
    (e30 : MvPolynomial.eval ![kronBX, kronBQ] (c30 ħ A B) = 0)
    (e21 : MvPolynomial.eval ![kronBX, kronBQ] (c21 ħ A B) = 0)
    (e12 : MvPolynomial.eval ![kronBX, kronBQ] (c12 ħ A B) = 0)
    (e03 : MvPolynomial.eval ![kronBX, kronBQ] (c03 ħ A B) = 0)
    (e20 : MvPolynomial.eval ![kronBX, kronBQ] (c20 ħ A B) = 0)
    (e11 : MvPolynomial.eval ![kronBX, kronBQ] (c11 ħ A B) = 0)
    (e02 : MvPolynomial.eval ![kronBX, kronBQ] (c02 ħ A B) = 0)
    (e10 : MvPolynomial.eval ![kronBX, kronBQ] (c10 ħ A B) = 0)
    (e01 : MvPolynomial.eval ![kronBX, kronBQ] (c01 ħ A B) = 0)
    (e00 : MvPolynomial.eval ![kronBX, kronBQ] (c00 ħ A B target) = 0) :
    A.toWeyl ħ * B.toWeyl ħ - B.toWeyl ħ * A.toWeyl ħ = algebraMap ℤ _ target := by
  have hsub0 : ∀ {P Q : MvPolynomial (Fin 2) ℤ} {k : ℕ}, k ≤ 100 →
      l1Norm P ≤ k * pow2E480Sq → l1Norm Q ≤ k * pow2E480Sq →
      l1Norm (P - Q) < kronM := by
    intro P Q k hk hP hQ
    have h1 : l1Norm (P - Q) ≤ 200 * pow2E480Sq := by
      have := l1Norm_sub_le P Q; nlinarith
    have h0 : (0 : ℕ) < pow2E480Sq := by rw [pow2_480_sq_eq]; positivity
    exact by simpa using comm_slot_bound_lt_KRON_M h1 h0
  apply comm_eq_of_slots_zero ħ A B target
  · exact mvPoly2_eq_zero_of_kron _ (degQ_sub_le (degQ_p30 hA hB) (degQ_p30 hB hA))
      (hsub0 (by decide) (l1_p30_le hħ hA hB) (l1_p30_le hħ hB hA)) e30
  · exact mvPoly2_eq_zero_of_kron _ (degQ_sub_le (degQ_p21 hA hB) (degQ_p21 hB hA))
      (hsub0 (by decide) (l1_p21_le hħ hA hB) (l1_p21_le hħ hB hA)) e21
  · exact mvPoly2_eq_zero_of_kron _ (degQ_sub_le (degQ_p12 hA hB) (degQ_p12 hB hA))
      (hsub0 (by decide) (l1_p12_le hħ hA hB) (l1_p12_le hħ hB hA)) e12
  · exact mvPoly2_eq_zero_of_kron _ (degQ_sub_le (degQ_p03 hA hB) (degQ_p03 hB hA))
      (hsub0 (by decide) (l1_p03_le hħ hA hB) (l1_p03_le hħ hB hA)) e03
  · exact mvPoly2_eq_zero_of_kron _ (degQ_sub_le (degQ_p20 hA hB) (degQ_p20 hB hA))
      (hsub0 (by decide) (l1_p20_le hħ hA hB) (l1_p20_le hħ hB hA)) e20
  · exact mvPoly2_eq_zero_of_kron _ (degQ_sub_le (degQ_p11 hA hB) (degQ_p11 hB hA))
      (hsub0 (by decide) (l1_p11_le hħ hA hB) (l1_p11_le hħ hB hA)) e11
  · exact mvPoly2_eq_zero_of_kron _ (degQ_sub_le (degQ_p02 hA hB) (degQ_p02 hB hA))
      (hsub0 (by decide) (l1_p02_le hħ hA hB) (l1_p02_le hħ hB hA)) e02
  · exact mvPoly2_eq_zero_of_kron _ (degQ_sub_le (degQ_p10 hA hB) (degQ_p10 hB hA))
      (hsub0 (by decide) (l1_p10_le hħ hA hB) (l1_p10_le hħ hB hA)) e10
  · exact mvPoly2_eq_zero_of_kron _ (degQ_sub_le (degQ_p01 hA hB) (degQ_p01 hB hA))
      (hsub0 (by decide) (l1_p01_le hħ hA hB) (l1_p01_le hħ hB hA)) e01
  · refine mvPoly2_eq_zero_of_kron _
      (degQ_sub_le (degQ_sub_le (degQ_p00 hA hB) (degQ_p00 hB hA))
        (degQ_C_le target kronDQ)) ?_ e00
    have h1 := l1Norm_sub_le (p00 ħ A B - p00 ħ B A) (MvPolynomial.C target)
    have h2 := l1Norm_sub_le (p00 ħ A B) (p00 ħ B A)
    have h3 := l1_p00_le hħ hA hB
    have h4 := l1_p00_le hħ hB hA
    rw [l1Norm_C] at h1
    have hle : l1Norm (p00 ħ A B - p00 ħ B A) ≤ 200 * pow2E480Sq := by
      change l1Norm (p00 ħ A B - p00 ħ B A) ≤ 200 * (pow2E480 * pow2E480)
      omega
    exact lt_of_le_of_lt h1 (comm_slot_bound_lt_KRON_M hle ht)

end

end MvQuadOp

end DC2Minimal.PBW

end

end Papers.dc2_minimal_quadratic
