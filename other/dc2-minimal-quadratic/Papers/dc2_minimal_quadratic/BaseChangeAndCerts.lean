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

public import Papers.dc2_minimal_quadratic.PureQCounterexample
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Base Change to Characteristic-Zero Fields and Exact PBW Support Certificates

Sections 1-2 of `MainDisproofAndClassical`: `DC_2(K)` counterexample over every char-0 field `K`
and exact PBW term/degree certificates.
-/

namespace Papers.dc2_minimal_quadratic

@[expose] public section

namespace DC2Minimal.PBW

/-! ### Section 1: Base Change to Every Characteristic-Zero Field `K` & Unconditional `¬ DC₂(K)` -/

section BaseChangeAndDC2

variable (K : Type*) [Field K] [CharZero K]

noncomputable section

/-- Canonical base-change ring homomorphism `A₂(ℚ) →+* A₂(K)`. -/
def ratCastToWeyl : WeylA2 ℚ →+* WeylA2 K :=
  WeylA2Param.mapBaseHom (Rat.castHom K) (by simp)

/-- Canonical base-change ring homomorphism `A₂(ℚ)[x⁻¹] →+* A₂(K)[x⁻¹]`. -/
def ratCastToWeylInvX : WeylA2InvX ℚ →+* WeylA2InvX K :=
  WeylA2InvXParam.mapBaseInvXHom (Rat.castHom K) (by simp)

/-- Canonical base-change ring homomorphism `A₂(ℚ[ħ]) →+* A₂(K[ħ])`. -/
def ratCastToWeylFormal : WeylA2Formal ℚ →+* WeylA2Formal K :=
  WeylA2Param.mapBaseHom (Polynomial.mapRingHom (Rat.castHom K)) (by simp)

/-- Evaluation `A₂(K[ħ]) →+* A₂(K)` sending `ħ ↦ 1`. -/
def evalFormalAtOneK : WeylA2Formal K →+* WeylA2 K :=
  WeylA2Param.mapBaseHom (Polynomial.evalRingHom (1 : K)) (by simp)

lemma ratCastToWeyl_X : ratCastToWeyl K WeylA2Param.X = WeylA2Param.X := by
  simp [ratCastToWeyl, WeylA2Param.X]

lemma ratCastToWeyl_Q : ratCastToWeyl K WeylA2Param.Q = WeylA2Param.Q := by
  simp [ratCastToWeyl, WeylA2Param.Q]

lemma ratCastToWeyl_P : ratCastToWeyl K WeylA2Param.P = WeylA2Param.P := by
  simp [ratCastToWeyl, WeylA2Param.P]

lemma ratCastToWeyl_Z : ratCastToWeyl K WeylA2Param.Z = WeylA2Param.Z := by
  simp [ratCastToWeyl, WeylA2Param.Z]

lemma ratCastToWeylInvX_X : ratCastToWeylInvX K WeylA2InvXParam.X = WeylA2InvXParam.X := by
  simp [ratCastToWeylInvX, WeylA2InvXParam.X]

lemma ratCastToWeylInvX_Xinv : ratCastToWeylInvX K WeylA2InvXParam.Xinv = WeylA2InvXParam.Xinv := by
  simp [ratCastToWeylInvX, WeylA2InvXParam.Xinv]

lemma ratCastToWeylInvX_Q : ratCastToWeylInvX K WeylA2InvXParam.Q = WeylA2InvXParam.Q := by
  simp [ratCastToWeylInvX, WeylA2InvXParam.Q]

lemma ratCastToWeylInvX_P : ratCastToWeylInvX K WeylA2InvXParam.P = WeylA2InvXParam.P := by
  simp [ratCastToWeylInvX, WeylA2InvXParam.P]

lemma ratCastToWeylInvX_Z : ratCastToWeylInvX K WeylA2InvXParam.Z = WeylA2InvXParam.Z := by
  simp [ratCastToWeylInvX, WeylA2InvXParam.Z]

lemma embedInvX_ratCastToWeyl (A : WeylA2 ℚ) :
    WeylA2Param.embedInvX (ratCastToWeyl K A) = ratCastToWeylInvX K (WeylA2Param.embedInvX A) := by
  rw [WeylA2Param.eq_sum_single A]
  unfold Finsupp.sum
  simp only [map_sum, ratCastToWeyl, ratCastToWeylInvX, WeylA2Param.mapBaseHom_single,
             WeylA2Param.embedInvX_single, WeylA2InvXParam.mapBaseInvXHom_single]

/-- The four minimal quadratic-momentum generators over any characteristic-zero field `K`. -/
def Xhat : WeylA2 K := ratCastToWeyl K xhatQ
/-- Definition `Qhat` in the DC₂ minimal-quadratic construction. -/
def Qhat : WeylA2 K := ratCastToWeyl K qhatQ
/-- Definition `Phat` in the DC₂ minimal-quadratic construction. -/
def Phat : WeylA2 K := ratCastToWeyl K phatQ
/-- Definition `Zhat` in the DC₂ minimal-quadratic construction. -/
def Zhat : WeylA2 K := ratCastToWeyl K zhatQ

/-- The four all-orders formal-`ħ` generators over any characteristic-zero field `K`. -/
def XhatFormal : WeylA2Formal K := ratCastToWeylFormal K xhatHbar
/-- Definition `QhatFormal` in the DC₂ minimal-quadratic construction. -/
def QhatFormal : WeylA2Formal K := ratCastToWeylFormal K qhatHbar
/-- Definition `PhatFormal` in the DC₂ minimal-quadratic construction. -/
def PhatFormal : WeylA2Formal K := ratCastToWeylFormal K phatHbar
/-- Definition `ZhatFormal` in the DC₂ minimal-quadratic construction. -/
def ZhatFormal : WeylA2Formal K := ratCastToWeylFormal K zhatHbar

lemma evalFormalAtOneK_ratCast (A : WeylA2Formal ℚ) :
    evalFormalAtOneK K (ratCastToWeylFormal K A) = ratCastToWeyl K (evalFormalAt 1 A) := by
  rw [WeylA2Param.eq_sum_single A]
  unfold Finsupp.sum
  simp only [map_sum, evalFormalAtOneK, ratCastToWeylFormal, ratCastToWeyl, evalFormalAt,
             WeylA2Param.mapBaseHom_single]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  change (Polynomial.map (Rat.castHom K) (A.toFinsupp m)).eval (1 : K) =
    (Rat.castHom K) ((A.toFinsupp m).eval (1 : ℚ))
  rw [Polynomial.eval_map, ← map_one (Rat.castHom K), Polynomial.eval₂_at_apply]

theorem weylRelations_K :
    WeylA2InvXParam.WeylRelationsParam (1 : K) (Xhat K) (Qhat K) (Phat K) (Zhat K) := by
  refine
    { bracket_P_X := ?_
      bracket_Z_Q := ?_
      comm_X_Q := ?_
      comm_P_Z := ?_
      comm_P_Q := ?_
      comm_Z_X := ?_ }
  · have h := congrArg (ratCastToWeyl K) bracket_Phat_Xhat_Q
    simpa only [Xhat, Phat, map_sub, map_mul, map_one] using h
  · have h := congrArg (ratCastToWeyl K) bracket_Zhat_Qhat_Q
    simpa only [Qhat, Zhat, map_sub, map_mul, map_one] using h
  · have h := congrArg (ratCastToWeyl K) comm_Xhat_Qhat_Q
    simpa only [Xhat, Qhat, map_mul] using h
  · have h := congrArg (ratCastToWeyl K) comm_Phat_Zhat_Q
    simpa only [Phat, Zhat, map_mul] using h
  · have h := congrArg (ratCastToWeyl K) comm_Phat_Qhat_Q
    simpa only [Phat, Qhat, map_mul] using h
  · have h := congrArg (ratCastToWeyl K) comm_Zhat_Xhat_Q
    simpa only [Zhat, Xhat, map_mul] using h

theorem weylRelations_formal_K :
    WeylA2InvXParam.WeylRelationsParam (Polynomial.X : Polynomial K)
      (XhatFormal K) (QhatFormal K) (PhatFormal K) (ZhatFormal K) := by
  have halgX : ratCastToWeylFormal K (algebraMap (Polynomial ℚ) (WeylA2Formal ℚ) Polynomial.X) =
      algebraMap (Polynomial K) (WeylA2Formal K) Polynomial.X := by
    change WeylA2Param.mapBaseHom (Polynomial.mapRingHom (Rat.castHom K)) _
      (WeylA2Param.single PolyMonom4.one Polynomial.X) =
      WeylA2Param.single PolyMonom4.one Polynomial.X
    rw [WeylA2Param.mapBaseHom_single]
    simp
  refine
    { bracket_P_X := ?_
      bracket_Z_Q := ?_
      comm_X_Q := ?_
      comm_P_Z := ?_
      comm_P_Q := ?_
      comm_Z_X := ?_ }
  · have h := congrArg (ratCastToWeylFormal K) bracket_Phat_Xhat_hbar
    simpa only [XhatFormal, PhatFormal, map_sub, map_mul, halgX] using h
  · have h := congrArg (ratCastToWeylFormal K) bracket_Zhat_Qhat_hbar
    simpa only [QhatFormal, ZhatFormal, map_sub, map_mul, halgX] using h
  · have h := congrArg (ratCastToWeylFormal K) comm_Xhat_Qhat_hbar
    simpa only [XhatFormal, QhatFormal, map_mul] using h
  · have h := congrArg (ratCastToWeylFormal K) comm_Phat_Zhat_hbar
    simpa only [PhatFormal, ZhatFormal, map_mul] using h
  · have h := congrArg (ratCastToWeylFormal K) comm_Phat_Qhat_hbar
    simpa only [PhatFormal, QhatFormal, map_mul] using h
  · have h := congrArg (ratCastToWeylFormal K) comm_Zhat_Xhat_hbar
    simpa only [ZhatFormal, XhatFormal, map_mul] using h

/-- The minimal quadratic-momentum `DC₂(K)` counterexample endomorphism `φ_K : A₂(K) →ₐ[K] A₂(K)`.
-/
def dc2CounterexampleEnd : WeylA2 K →ₐ[K] WeylA2 K :=
  WeylA2Param.liftWeylA2Param (Xhat K) (Qhat K) (Phat K) (Zhat K) (weylRelations_K K)

/-- The all-orders formal-`ħ` polynomial counterexample endomorphism `φ_{K,ħ} : A₂(K[ħ]) →ₐ[K[ħ]]
A₂(K[ħ])`. -/
def dc2CounterexampleEndFormal : WeylA2Formal K →ₐ[Polynomial K] WeylA2Formal K :=
  WeylA2Param.liftWeylA2Param (XhatFormal K) (QhatFormal K) (PhatFormal K) (ZhatFormal K)
    (weylRelations_formal_K K)

/-- Base-changed localized order-2 involution `tildeTau K : A₂(K)[x⁻¹] →ₐ[K] A₂(K)[x⁻¹]`. -/
def tildeTau : WeylA2InvX K →ₐ[K] WeylA2InvX K :=
  WeylA2InvXParam.liftWeylA2InvXParam
    (ratCastToWeylInvX K (tildeTauQ WeylA2InvXParam.X))
    (ratCastToWeylInvX K (tildeTauQ WeylA2InvXParam.Xinv))
    (ratCastToWeylInvX K (tildeTauQ WeylA2InvXParam.Q))
    (ratCastToWeylInvX K (tildeTauQ WeylA2InvXParam.P))
    (ratCastToWeylInvX K (tildeTauQ WeylA2InvXParam.Z))
    (by rw [← map_mul, ← map_mul, WeylA2InvXParam.X_mul_Xinv, map_one, map_one])
    (by rw [← map_mul, ← map_mul, WeylA2InvXParam.Xinv_mul_X, map_one, map_one])
    { bracket_P_X := by
        rw [← map_mul (ratCastToWeylInvX K), ← map_mul (ratCastToWeylInvX K),
            ← map_sub (ratCastToWeylInvX K), ← map_mul tildeTauQ, ← map_mul tildeTauQ,
            ← map_sub tildeTauQ, WeylA2InvXParam.bracket_P_X, map_one, map_one, map_one]
        exact (map_one (algebraMap K (WeylA2InvX K))).symm
      bracket_Z_Q := by
        rw [← map_mul (ratCastToWeylInvX K), ← map_mul (ratCastToWeylInvX K),
            ← map_sub (ratCastToWeylInvX K), ← map_mul tildeTauQ, ← map_mul tildeTauQ,
            ← map_sub tildeTauQ, WeylA2InvXParam.bracket_Z_Q, map_one, map_one, map_one]
        exact (map_one (algebraMap K (WeylA2InvX K))).symm
      comm_X_Q := by
        rw [← map_mul (ratCastToWeylInvX K), ← map_mul (ratCastToWeylInvX K),
            ← map_mul tildeTauQ, ← map_mul tildeTauQ, WeylA2InvXParam.comm_X_Q]
      comm_P_Z := by
        rw [← map_mul (ratCastToWeylInvX K), ← map_mul (ratCastToWeylInvX K),
            ← map_mul tildeTauQ, ← map_mul tildeTauQ, WeylA2InvXParam.comm_P_Z]
      comm_P_Q := by
        rw [← map_mul (ratCastToWeylInvX K), ← map_mul (ratCastToWeylInvX K),
            ← map_mul tildeTauQ, ← map_mul tildeTauQ, WeylA2InvXParam.comm_P_Q]
      comm_Z_X := by
        rw [← map_mul (ratCastToWeylInvX K), ← map_mul (ratCastToWeylInvX K),
            ← map_mul tildeTauQ, ← map_mul tildeTauQ, WeylA2InvXParam.comm_Z_X] }

lemma tildeTau_comm_ratCast (u : WeylA2InvX ℚ) :
    tildeTau K (ratCastToWeylInvX K u) = ratCastToWeylInvX K (tildeTauQ u) := by
  have hX : tildeTau K (ratCastToWeylInvX K WeylA2InvXParam.X) =
      ratCastToWeylInvX K (tildeTauQ WeylA2InvXParam.X) := by
    rw [ratCastToWeylInvX_X]; exact WeylA2InvXParam.liftWeylA2InvXParam_X _ _ _ _ _ _ _ _
  have hXi : tildeTau K (ratCastToWeylInvX K WeylA2InvXParam.Xinv) =
      ratCastToWeylInvX K (tildeTauQ WeylA2InvXParam.Xinv) := by
    rw [ratCastToWeylInvX_Xinv]; exact WeylA2InvXParam.liftWeylA2InvXParam_Xinv _ _ _ _ _ _ _ _
  have hQ : tildeTau K (ratCastToWeylInvX K WeylA2InvXParam.Q) =
      ratCastToWeylInvX K (tildeTauQ WeylA2InvXParam.Q) := by
    rw [ratCastToWeylInvX_Q]; exact WeylA2InvXParam.liftWeylA2InvXParam_Q _ _ _ _ _ _ _ _
  have hP : tildeTau K (ratCastToWeylInvX K WeylA2InvXParam.P) =
      ratCastToWeylInvX K (tildeTauQ WeylA2InvXParam.P) := by
    rw [ratCastToWeylInvX_P]; exact WeylA2InvXParam.liftWeylA2InvXParam_P _ _ _ _ _ _ _ _
  have hZ : tildeTau K (ratCastToWeylInvX K WeylA2InvXParam.Z) =
      ratCastToWeylInvX K (tildeTauQ WeylA2InvXParam.Z) := by
    rw [ratCastToWeylInvX_Z]; exact WeylA2InvXParam.liftWeylA2InvXParam_Z _ _ _ _ _ _ _ _
  have hscal : ∀ r : ℚ, tildeTau K (ratCastToWeylInvX K (algebraMap ℚ (WeylA2InvX ℚ) r)) =
      ratCastToWeylInvX K (tildeTauQ (algebraMap ℚ (WeylA2InvX ℚ) r)) := fun r => by
    rw [AlgHom.commutes]
    have h1 : ratCastToWeylInvX K (algebraMap ℚ (WeylA2InvX ℚ) r) =
        algebraMap K (WeylA2InvX K) (Rat.castHom K r) := by
      change WeylA2InvXParam.mapBaseInvXHom (Rat.castHom K) _ (WeylA2InvXParam.single Monom4.one
          r) =
        WeylA2InvXParam.single Monom4.one (Rat.castHom K r)
      exact WeylA2InvXParam.mapBaseInvXHom_single _ _ _ _
    rw [h1, AlgHom.commutes]
  have hXpow : ∀ a : ℤ,
      tildeTau K (ratCastToWeylInvX K (WeylA2InvXParam.zpowWithInv WeylA2InvXParam.X
          WeylA2InvXParam.Xinv a)) =
      ratCastToWeylInvX K (tildeTauQ (WeylA2InvXParam.zpowWithInv WeylA2InvXParam.X
          WeylA2InvXParam.Xinv a)) := fun a => by
    cases a with
    | ofNat n =>
      change tildeTau K (ratCastToWeylInvX K (WeylA2InvXParam.X ^ n)) =
        ratCastToWeylInvX K (tildeTauQ (WeylA2InvXParam.X ^ n))
      simp only [map_pow, hX]
    | negSucc n =>
      change tildeTau K (ratCastToWeylInvX K (WeylA2InvXParam.Xinv ^ (n + 1))) =
        ratCastToWeylInvX K (tildeTauQ (WeylA2InvXParam.Xinv ^ (n + 1)))
      simp only [map_pow, hXi]
  rw [WeylA2InvXParam.eq_sum_single u]
  unfold Finsupp.sum
  simp only [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [WeylA2InvXParam.single_eq_gen_prod]
  simp only [map_mul, map_pow, hscal, hXpow, hQ, hP, hZ]

theorem tildeTau_X : tildeTau K WeylA2InvXParam.X = -WeylA2InvXParam.X := by
  rw [← ratCastToWeylInvX_X K, tildeTau_comm_ratCast, tildeTau_Q_X, map_neg, ratCastToWeylInvX_X]

theorem tildeTau_involutive : (tildeTau K).comp (tildeTau K) = AlgHom.id K (WeylA2InvX K) := by
  apply WeylA2InvXParam.algHom_ext_gens
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, ← ratCastToWeylInvX_X K,
               tildeTau_comm_ratCast]
    have h := congrArg (fun f => f WeylA2InvXParam.X) tildeTau_Q_involutive
    simpa [AlgHom.comp_apply] using congrArg (ratCastToWeylInvX K) h
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, ← ratCastToWeylInvX_Q K,
               tildeTau_comm_ratCast]
    have h := congrArg (fun f => f WeylA2InvXParam.Q) tildeTau_Q_involutive
    simpa [AlgHom.comp_apply] using congrArg (ratCastToWeylInvX K) h
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, ← ratCastToWeylInvX_P K,
               tildeTau_comm_ratCast]
    have h := congrArg (fun f => f WeylA2InvXParam.P) tildeTau_Q_involutive
    simpa [AlgHom.comp_apply] using congrArg (ratCastToWeylInvX K) h
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, ← ratCastToWeylInvX_Z K,
               tildeTau_comm_ratCast]
    have h := congrArg (fun f => f WeylA2InvXParam.Z) tildeTau_Q_involutive
    simpa [AlgHom.comp_apply] using congrArg (ratCastToWeylInvX K) h

theorem tildeTau_fixes_Xhat :
    tildeTau K (WeylA2Param.embedInvX (dc2CounterexampleEnd K WeylA2Param.X)) =
    WeylA2Param.embedInvX (dc2CounterexampleEnd K WeylA2Param.X) := by
  simp only [dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_X, Xhat,
             embedInvX_ratCastToWeyl, tildeTau_comm_ratCast, tildeTau_Q_fixes_Xhat]

theorem tildeTau_fixes_Qhat :
    tildeTau K (WeylA2Param.embedInvX (dc2CounterexampleEnd K WeylA2Param.Q)) =
    WeylA2Param.embedInvX (dc2CounterexampleEnd K WeylA2Param.Q) := by
  simp only [dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_Q, Qhat,
             embedInvX_ratCastToWeyl, tildeTau_comm_ratCast, tildeTau_Q_fixes_Qhat]

theorem tildeTau_fixes_Phat :
    tildeTau K (WeylA2Param.embedInvX (dc2CounterexampleEnd K WeylA2Param.P)) =
    WeylA2Param.embedInvX (dc2CounterexampleEnd K WeylA2Param.P) := by
  simp only [dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_P, Phat,
             embedInvX_ratCastToWeyl, tildeTau_comm_ratCast, tildeTau_Q_fixes_Phat]

theorem tildeTau_fixes_Zhat :
    tildeTau K (WeylA2Param.embedInvX (dc2CounterexampleEnd K WeylA2Param.Z)) =
    WeylA2Param.embedInvX (dc2CounterexampleEnd K WeylA2Param.Z) := by
  simp only [dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_Z, Zhat,
             embedInvX_ratCastToWeyl, tildeTau_comm_ratCast, tildeTau_Q_fixes_Zhat]

/-- **Automatic Injectivity:** `dc2CounterexampleEnd K` is injective over every char-0 field `K`. -/
theorem dc2CounterexampleEnd_injective : Function.Injective (dc2CounterexampleEnd K) :=
  WeylA2Param.weylA2_hom_injective (dc2CounterexampleEnd K)

/-- **Non-Surjectivity:** `X` is outside the image of `dc2CounterexampleEnd K` over every char-0
field `K`. -/
theorem dc2CounterexampleEnd_not_surjective :
    (∀ a : WeylA2 K, dc2CounterexampleEnd K a ≠ WeylA2Param.X) ∧
    ¬ Function.Surjective (dc2CounterexampleEnd K) :=
  not_surjective_of_localized_involution (dc2CounterexampleEnd K) (tildeTau K)
    (tildeTau_fixes_Xhat K) (tildeTau_fixes_Qhat K) (tildeTau_fixes_Phat K) (tildeTau_fixes_Zhat K)
    (tildeTau_X K)

/-- **UNCONDITIONAL DISPROOF OF THE SECOND WEYL ALGEBRA DIXMIER CONJECTURE `DC₂(K)`:**
    For EVERY field `K` of characteristic `0`, there exists a `K`-algebra endomorphism
    `φ : A₂(K) →ₐ[K] A₂(K)` that is NOT surjective (and hence NOT an automorphism). -/
theorem not_dixmier_conjecture_2 : ¬ DixmierConjecture2 K := by
  intro hdc2
  exact (dc2CounterexampleEnd_not_surjective K).2 (hdc2 (dc2CounterexampleEnd K))

/-- **Non-Birationality in Every Ore Skew-Field Extension `Frac(A₂(K))`:**
    In any division ring `D` over `K` containing `A₂(K)[x⁻¹]` via `j` (`j X ≠ 0`) with an
    extension `τD` of `tildeTau K` (`τD (j u) = j (tildeTau K u)`), the image of
    `dc2CounterexampleEnd K` generates a proper division subring strictly excluding `j X`. -/
theorem dc2CounterexampleEnd_not_skewField_surjective
    {D : Type*} [DivisionRing D] [Algebra K D]
    (j : WeylA2InvX K →ₐ[K] D) (τD : D →ₐ[K] D)
    (hjX : j WeylA2InvXParam.X ≠ 0)
    (hext : ∀ u : WeylA2InvX K, τD (j u) = j (tildeTau K u)) :
    (∀ u ∈ RingHom.eqLocus τD.toRingHom (RingHom.id D),
      u⁻¹ ∈ RingHom.eqLocus τD.toRingHom (RingHom.id D)) ∧
    (∀ a : WeylA2 K,
      j (WeylA2Param.embedInvX (dc2CounterexampleEnd K a)) ∈ RingHom.eqLocus τD.toRingHom
          (RingHom.id D)) ∧
    j WeylA2InvXParam.X ∉ RingHom.eqLocus τD.toRingHom (RingHom.id D) := by
  apply skewField_not_surjective_of_involution (dc2CounterexampleEnd K) j τD hjX
  · rw [hext, tildeTau_X, map_neg]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hext, tildeTau_fixes_Xhat]
    · rw [hext, tildeTau_fixes_Qhat]
    · rw [hext, tildeTau_fixes_Phat]
    · rw [hext, tildeTau_fixes_Zhat]

/-- **All-Orders Formal-`ħ` Non-Surjectivity:**
    `dc2CounterexampleEndFormal K : A₂(K[ħ]) →ₐ[K[ħ]] A₂(K[ħ])` is NOT surjective either,
    because its `ħ = 1` specialization is `dc2CounterexampleEnd K`. -/
theorem dc2CounterexampleEndFormal_not_surjective :
    ¬ Function.Surjective (dc2CounterexampleEndFormal K) := by
  have hcomm : ∀ A : WeylA2Formal K,
      evalFormalAtOneK K (dc2CounterexampleEndFormal K A) =
      dc2CounterexampleEnd K (evalFormalAtOneK K A) := by
    intro A
    have hX : evalFormalAtOneK K (dc2CounterexampleEndFormal K WeylA2Param.X) =
        dc2CounterexampleEnd K (evalFormalAtOneK K WeylA2Param.X) := by
      have h1 : evalFormalAtOneK K (WeylA2Param.X : WeylA2Formal K) = WeylA2Param.X := by
        simp [evalFormalAtOneK, WeylA2Param.X]
      rw [h1, dc2CounterexampleEndFormal, WeylA2Param.liftWeylA2Param_X,
          dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_X,
          XhatFormal, evalFormalAtOneK_ratCast, Xhat, xhatQ, xhatHbar, FormalQuadOp.toWeylQ]
    have hQ : evalFormalAtOneK K (dc2CounterexampleEndFormal K WeylA2Param.Q) =
        dc2CounterexampleEnd K (evalFormalAtOneK K WeylA2Param.Q) := by
      have h1 : evalFormalAtOneK K (WeylA2Param.Q : WeylA2Formal K) = WeylA2Param.Q := by
        simp [evalFormalAtOneK, WeylA2Param.Q]
      rw [h1, dc2CounterexampleEndFormal, WeylA2Param.liftWeylA2Param_Q,
          dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_Q,
          QhatFormal, evalFormalAtOneK_ratCast, Qhat, qhatQ, qhatHbar, FormalQuadOp.toWeylQ]
    have hP : evalFormalAtOneK K (dc2CounterexampleEndFormal K WeylA2Param.P) =
        dc2CounterexampleEnd K (evalFormalAtOneK K WeylA2Param.P) := by
      have h1 : evalFormalAtOneK K (WeylA2Param.P : WeylA2Formal K) = WeylA2Param.P := by
        simp [evalFormalAtOneK, WeylA2Param.P]
      rw [h1, dc2CounterexampleEndFormal, WeylA2Param.liftWeylA2Param_P,
          dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_P,
          PhatFormal, evalFormalAtOneK_ratCast, Phat, phatQ, phatHbar, FormalQuadOp.toWeylQ]
    have hZ : evalFormalAtOneK K (dc2CounterexampleEndFormal K WeylA2Param.Z) =
        dc2CounterexampleEnd K (evalFormalAtOneK K WeylA2Param.Z) := by
      have h1 : evalFormalAtOneK K (WeylA2Param.Z : WeylA2Formal K) = WeylA2Param.Z := by
        simp [evalFormalAtOneK, WeylA2Param.Z]
      rw [h1, dc2CounterexampleEndFormal, WeylA2Param.liftWeylA2Param_Z,
          dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_Z,
          ZhatFormal, evalFormalAtOneK_ratCast, Zhat, zhatQ, zhatHbar, FormalQuadOp.toWeylQ]
    have hscal : ∀ p : Polynomial K,
        evalFormalAtOneK K (dc2CounterexampleEndFormal K (algebraMap (Polynomial K) (WeylA2Formal
            K) p)) =
        dc2CounterexampleEnd K (evalFormalAtOneK K (algebraMap (Polynomial K) (WeylA2Formal K)
            p)) := fun p => by
      rw [AlgHom.commutes]
      have h1 : evalFormalAtOneK K (algebraMap (Polynomial K) (WeylA2Formal K) p) =
          algebraMap K (WeylA2 K) (p.eval (1 : K)) := by
        change WeylA2Param.mapBaseHom (Polynomial.evalRingHom (1 : K)) _
          (WeylA2Param.single PolyMonom4.one p) = WeylA2Param.single PolyMonom4.one (p.eval (1 : K))
        exact WeylA2Param.mapBaseHom_single _ _ _ _
      rw [h1, AlgHom.commutes]
    rw [WeylA2Param.eq_sum_single A]
    unfold Finsupp.sum
    simp only [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [WeylA2Param.single_eq_gen_prod]
    simp only [map_mul, map_pow, hscal, hX, hQ, hP, hZ]
  intro hsurj
  rcases hsurj WeylA2Param.X with ⟨A, hA⟩
  have h1 := congrArg (evalFormalAtOneK K) hA
  rw [hcomm] at h1
  have hX1 : evalFormalAtOneK K (WeylA2Param.X : WeylA2Formal K) = WeylA2Param.X := by
    simp [evalFormalAtOneK, WeylA2Param.X]
  rw [hX1] at h1
  exact (dc2CounterexampleEnd_not_surjective K).1 (evalFormalAtOneK K A) h1

end

end BaseChangeAndDC2

/-! ### Section 2: Exact Structural Support Certificates `(324, 463, 707, 538)`, `deg_{p,z} =
(2,2,2,2)`, `deg_tot = (27,29,32,30)` -/

section StructuralCertificates

/-- Exact pointwise addition of univariate integer coefficient lists. -/
def upolyAdd : UPoly → UPoly → UPoly
  | [], v => v
  | u, [] => u
  | a :: as, b :: bs => (a + b) :: upolyAdd as bs

/-- Exact pointwise addition of bivariate integer coefficient tables. -/
def bpolyAdd : BPoly → BPoly → BPoly
  | [], q => q
  | p, [] => p
  | r :: rs, s :: ss => upolyAdd r s :: bpolyAdd rs ss

/-- Coefficient lookup in a `UPoly`. -/
def upolyCoeff : UPoly → ℕ → ℤ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: as, b + 1 => upolyCoeff as b

/-- Coefficient lookup in a `BPoly`. -/
def bpolyCoeff : BPoly → ℕ → ℕ → ℤ
  | [], _, _ => 0
  | r :: _, 0, b => upolyCoeff r b
  | _ :: rs, a + 1, b => bpolyCoeff rs a b

/-- Enumerate nonzero `(a, b)` indices of a `BPoly` in strictly ascending lexicographic order. -/
def upolySupportAux (a b : ℕ) : UPoly → List (ℕ × ℕ)
  | [] => []
  | c :: cs =>
      let rest := upolySupportAux a (b + 1) cs
      if c == 0 then rest else (a, b) :: rest

/-- Definition `bpolySupportAux` in the DC₂ minimal-quadratic construction. -/
def bpolySupportAux (a : ℕ) : BPoly → List (ℕ × ℕ)
  | [] => []
  | r :: rs => upolySupportAux a 0 r ++ bpolySupportAux (a + 1) rs

/-- Definition `bpolySupportList` in the DC₂ minimal-quadratic construction. -/
def bpolySupportList (p : BPoly) : List (ℕ × ℕ) := bpolySupportAux 0 p

/-- Exact PBW support list of a `FormalQuadOp` at `ħ = 1` (assuming `D ≠ 0`). -/
def FormalQuadOp.supportList (op : FormalQuadOp) : List PolyMonom4 :=
  let s20 := (bpolySupportList op.c20).map fun p => ⟨p.1, p.2, 2, 0⟩
  let s11 := (bpolySupportList op.c11).map fun p => ⟨p.1, p.2, 1, 1⟩
  let s02 := (bpolySupportList op.c02).map fun p => ⟨p.1, p.2, 0, 2⟩
  let s10 := (bpolySupportList (bpolyAdd op.c10h0 op.c10_1)).map fun p => ⟨p.1, p.2, 1, 0⟩
  let s01 := (bpolySupportList (bpolyAdd op.c01h0 op.c01_1)).map fun p => ⟨p.1, p.2, 0, 1⟩
  let s00 :=
      (bpolySupportList (bpolyAdd (bpolyAdd op.c00h0 op.c00_1) op.c00_2)).map fun p => ⟨p.1, p.2,
          0, 0⟩
  s20 ++ s11 ++ s02 ++ s10 ++ s01 ++ s00

/-- Fast row-by-row nonzero count on `UPoly`/`BPoly` (recursion depth ≤ 30). -/
def upolyCount : UPoly → ℕ
  | [] => 0
  | c :: cs => (if c == 0 then 0 else 1) + upolyCount cs

/-- Definition `bpolyCount` in the DC₂ minimal-quadratic construction. -/
def bpolyCount : BPoly → ℕ
  | [] => 0
  | r :: rs => upolyCount r + bpolyCount rs

/-- Fast row-by-row maximum `a + b` over nonzero entries `(a, b)` of `UPoly`/`BPoly` (depth ≤ 30).
-/
def upolyMaxSum (a b : ℕ) : UPoly → ℕ
  | [] => 0
  | c :: cs => max (if c == 0 then 0 else a + b) (upolyMaxSum a (b + 1) cs)

/-- Definition `bpolyMaxSum` in the DC₂ minimal-quadratic construction. -/
def bpolyMaxSum (a : ℕ) : BPoly → ℕ
  | [] => 0
  | r :: rs => max (upolyMaxSum a 0 r) (bpolyMaxSum (a + 1) rs)

/-- Definition `termCount` in the DC₂ minimal-quadratic construction. -/
def FormalQuadOp.termCount (op : FormalQuadOp) : ℕ :=
  bpolyCount op.c20 + bpolyCount op.c11 + bpolyCount op.c02 +
  bpolyCount (bpolyAdd op.c10h0 op.c10_1) + bpolyCount (bpolyAdd op.c01h0 op.c01_1) +
  bpolyCount (bpolyAdd (bpolyAdd op.c00h0 op.c00_1) op.c00_2)

/-- Definition `maxMomDeg` in the DC₂ minimal-quadratic construction. -/
def FormalQuadOp.maxMomDeg (op : FormalQuadOp) : ℕ :=
  max (if bpolyCount op.c20 == 0 then 0 else 2)
  (max (if bpolyCount op.c11 == 0 then 0 else 2)
  (max (if bpolyCount op.c02 == 0 then 0 else 2)
  (max (if bpolyCount (bpolyAdd op.c10h0 op.c10_1) == 0 then 0 else 1)
       (if bpolyCount (bpolyAdd op.c01h0 op.c01_1) == 0 then 0 else 1))))

/-- Definition `maxTotalDeg` in the DC₂ minimal-quadratic construction. -/
def FormalQuadOp.maxTotalDeg (op : FormalQuadOp) : ℕ :=
  let s10 := bpolyAdd op.c10h0 op.c10_1
  let s01 := bpolyAdd op.c01h0 op.c01_1
  let s00 := bpolyAdd (bpolyAdd op.c00h0 op.c00_1) op.c00_2
  max (if bpolyCount op.c20 == 0 then 0 else bpolyMaxSum 0 op.c20 + 2)
  (max (if bpolyCount op.c11 == 0 then 0 else bpolyMaxSum 0 op.c11 + 2)
  (max (if bpolyCount op.c02 == 0 then 0 else bpolyMaxSum 0 op.c02 + 2)
  (max (if bpolyCount s10 == 0 then 0 else bpolyMaxSum 0 s10 + 1)
  (max (if bpolyCount s01 == 0 then 0 else bpolyMaxSum 0 s01 + 1)
       (if bpolyCount s00 == 0 then 0 else bpolyMaxSum 0 s00)))))

lemma upolyToMv_add : ∀ u v : UPoly, upolyToMv (upolyAdd u v) = upolyToMv u + upolyToMv v
  | [], v => by simp [upolyAdd, upolyToMv]
  | a :: as, [] => by simp [upolyAdd, upolyToMv]
  | a :: as, b :: bs => by
      simp only [upolyAdd, upolyToMv, map_add, upolyToMv_add as bs]
      ring

lemma bpolyToMv_add : ∀ p q : BPoly, bpolyToMv (bpolyAdd p q) = bpolyToMv p + bpolyToMv q
  | [], q => by simp [bpolyAdd, bpolyToMv]
  | r :: rs, [] => by simp [bpolyAdd, bpolyToMv]
  | r :: rs, s :: ss => by
      simp only [bpolyAdd, bpolyToMv, upolyToMv_add, bpolyToMv_add rs ss]
      ring

lemma coeff_upolyToMv : ∀ (u : UPoly) (m : Fin 2 →₀ ℕ),
    (upolyToMv u).coeff m = if m 0 = 0 then upolyCoeff u (m 1) else 0
  | [], m => by simp [upolyToMv, upolyCoeff, AddMonoidAlgebra.coeff_zero]
  | a :: as, m => by
      simp only [upolyToMv, AddMonoidAlgebra.coeff_add, add_apply, MvPolynomial.coeff_C]
      have hX1 : (MvPolynomial.X 1 * upolyToMv as).coeff m =
          if m 1 = 0 then 0 else (upolyToMv as).coeff (m - Finsupp.single (1 : Fin 2) (1 : ℕ)) := by
        rw [mul_comm, MvPolynomial.coeff_mul_X']
        by_cases h1 : m 1 = 0
        · rw [ite_eq_left h1, ite_eq_right (by simp [Finsupp.mem_support_iff, h1])]
        · rw [ite_eq_right h1, ite_eq_left (Finsupp.mem_support_iff.mpr h1)]
      rw [hX1]
      by_cases hm0 : m 0 = 0
      · rw [ite_eq_left hm0]
        by_cases hm1 : m 1 = 0
        · have hmzero : m = 0 := by ext i; fin_cases i <;> simp [hm0, hm1]
          simp [hmzero, upolyCoeff]
        · have hmne : m ≠ 0 := by intro h; rw [h] at hm1; simp at hm1
          rw [ite_eq_right hmne, zero_add, ite_eq_right hm1, coeff_upolyToMv as]
          have hsub0 : (m - Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 = 0 := by simp [hm0]
          have hsub1 : (m - Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 = m 1 - 1 := by simp
          rw [ite_eq_left hsub0, hsub1]
          cases h : m 1 with
          | zero => exact absurd h hm1
          | succ k => simp [upolyCoeff]
      · rw [ite_eq_right hm0]
        have hmne : m ≠ 0 := by intro h; rw [h] at hm0; simp at hm0
        rw [ite_eq_right hmne, zero_add]
        split_ifs with hm1
        · rfl
        · rw [coeff_upolyToMv as]
          have hsub0 : (m - Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 ≠ 0 := by simp [hm0]
          rw [ite_eq_right hsub0]

lemma coeff_bpolyToMv : ∀ (p : BPoly) (m : Fin 2 →₀ ℕ),
    (bpolyToMv p).coeff m = bpolyCoeff p (m 0) (m 1)
  | [], m => by simp [bpolyToMv, bpolyCoeff, AddMonoidAlgebra.coeff_zero]
  | r :: rs, m => by
      simp only [bpolyToMv, AddMonoidAlgebra.coeff_add, add_apply, coeff_upolyToMv]
      have hX0 : (MvPolynomial.X 0 * bpolyToMv rs).coeff m =
          if m 0 = 0 then 0 else (bpolyToMv rs).coeff (m - Finsupp.single (0 : Fin 2) (1 : ℕ)) := by
        rw [mul_comm, MvPolynomial.coeff_mul_X']
        by_cases h0 : m 0 = 0
        · rw [ite_eq_left h0, ite_eq_right (by simp [Finsupp.mem_support_iff, h0])]
        · rw [ite_eq_right h0, ite_eq_left (Finsupp.mem_support_iff.mpr h0)]
      rw [hX0]
      cases h : m 0 with
      | zero => simp [bpolyCoeff]
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, bpolyCoeff, coeff_bpolyToMv rs]
        have hsub0 : (m - Finsupp.single (0 : Fin 2) (1 : ℕ)) 0 = k := by simp [h]
        have hsub1 : (m - Finsupp.single (0 : Fin 2) (1 : ℕ)) 1 = m 1 := by simp
        rw [hsub0, hsub1]

lemma mem_upolySupportAux : ∀ (a b : ℕ) (u : UPoly) (x : ℕ × ℕ),
    x ∈ upolySupportAux a b u ↔ x.1 = a ∧ b ≤ x.2 ∧ upolyCoeff u (x.2 - b) ≠ 0
  | a, b, [], x => by simp [upolySupportAux, upolyCoeff]
  | a, b, c :: cs, x => by
      unfold upolySupportAux
      dsimp only
      by_cases hc : c = 0
      · simp only [hc, beq_self_eq_true, ↓reduceIte, mem_upolySupportAux a (b + 1) cs]
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨h1, by omega, ?_⟩
          have hsub : x.2 - b = (x.2 - (b + 1)) + 1 := by omega
          rw [hsub]; exact h3
        · rintro ⟨h1, h2, h3⟩
          have hne : x.2 ≠ b := by intro heq; subst heq; simp [upolyCoeff] at h3
          refine ⟨h1, by omega, ?_⟩
          have hsub : x.2 - b = (x.2 - (b + 1)) + 1 := by omega
          rw [hsub] at h3; exact h3
      · simp only [beq_eq_false_iff_ne.mpr hc, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
                   mem_upolySupportAux a (b + 1) cs]
        constructor
        · rintro (rfl | ⟨h1, h2, h3⟩)
          · simp [upolyCoeff, hc]
          · refine ⟨h1, by omega, ?_⟩
            have hsub : x.2 - b = (x.2 - (b + 1)) + 1 := by omega
            rw [hsub]; exact h3
        · rintro ⟨h1, h2, h3⟩
          by_cases heq : x.2 = b
          · left; exact Prod.ext h1 heq
          · right; refine ⟨h1, by omega, ?_⟩
            have hsub : x.2 - b = (x.2 - (b + 1)) + 1 := by omega
            rw [hsub] at h3; exact h3

lemma nodup_upolySupportAux : ∀ (a b : ℕ) (u : UPoly), (upolySupportAux a b u).Nodup
  | _, _, [] => List.nodup_nil
  | a, b, c :: cs => by
      unfold upolySupportAux
      dsimp only
      split_ifs
      · exact nodup_upolySupportAux a (b + 1) cs
      · rw [List.nodup_cons]
        refine ⟨fun hmem => ?_, nodup_upolySupportAux a (b + 1) cs⟩
        have := (mem_upolySupportAux a (b + 1) cs (a, b)).mp hmem
        omega

lemma mem_bpolySupportAux : ∀ (a : ℕ) (p : BPoly) (x : ℕ × ℕ),
    x ∈ bpolySupportAux a p ↔ a ≤ x.1 ∧ bpolyCoeff p (x.1 - a) x.2 ≠ 0
  | a, [], x => by simp [bpolySupportAux, bpolyCoeff]
  | a, r :: rs, x => by
      simp only [bpolySupportAux, List.mem_append, mem_upolySupportAux, mem_bpolySupportAux (a +
          1) rs]
      constructor
      · rintro (⟨h1, _, h3⟩ | ⟨h1, h2⟩)
        · subst h1; simpa [bpolyCoeff] using h3
        · refine ⟨by omega, ?_⟩
          have hsub : x.1 - a = (x.1 - (a + 1)) + 1 := by omega
          rw [hsub]; exact h2
      · rintro ⟨h1, h2⟩
        by_cases heq : x.1 = a
        · left; subst heq
          simp only [Nat.sub_self, bpolyCoeff] at h2
          exact ⟨rfl, Nat.zero_le _, by simpa [Nat.sub_zero] using h2⟩
        · right; refine ⟨by omega, ?_⟩
          have hsub : x.1 - a = (x.1 - (a + 1)) + 1 := by omega
          rw [hsub] at h2; exact h2

lemma nodup_bpolySupportAux : ∀ (a : ℕ) (p : BPoly), (bpolySupportAux a p).Nodup
  | _, [] => List.nodup_nil
  | a, r :: rs => by
      unfold bpolySupportAux
      rw [List.nodup_append]
      refine ⟨nodup_upolySupportAux a 0 r, nodup_bpolySupportAux (a + 1) rs, ?_⟩
      intro x hx1 y hy2 hxy
      subst hxy
      have h1 := ((mem_upolySupportAux a 0 r x).mp hx1).1
      have h2 := ((mem_bpolySupportAux (a + 1) rs x).mp hy2).1
      omega

lemma mem_bpolySupportList (p : BPoly) (x : ℕ × ℕ) :
    x ∈ bpolySupportList p ↔ bpolyCoeff p x.1 x.2 ≠ 0 := by
  simpa [bpolySupportList] using mem_bpolySupportAux 0 p x

lemma nodup_bpolySupportList (p : BPoly) : (bpolySupportList p).Nodup :=
  nodup_bpolySupportAux 0 p

lemma nodup_FormalQuadOp_supportList (op : FormalQuadOp) : op.supportList.Nodup := by
  unfold FormalQuadOp.supportList
  have hmap : ∀ (p : BPoly) (c d : ℕ),
      ((bpolySupportList p).map fun x : ℕ × ℕ => (⟨x.1, x.2, c, d⟩ : PolyMonom4)).Nodup :=
          fun p c d => by
    apply List.Nodup.map _ (nodup_bpolySupportList p)
    intro x y h; simp only [PolyMonom4.mk.injEq] at h; exact Prod.ext h.1 h.2.1
  have hdisj : ∀ (l₁ l₂ : List PolyMonom4),
      (∀ m ∈ l₁, ∀ n ∈ l₂, m ≠ n) → l₁.Nodup → l₂.Nodup → (l₁ ++ l₂).Nodup := fun l₁ l₂ hd h1 h2 =>
    List.nodup_append.mpr ⟨h1, h2, fun a ha b hb hab => hd a ha b hb hab⟩
  refine hdisj _ _ ?_ (hdisj _ _ ?_ (hdisj _ _ ?_ (hdisj _ _ ?_ (hdisj _ _ ?_
    (hmap _ 2 0) (hmap _ 1 1)) (hmap _ 0 2)) (hmap _ 1 0)) (hmap _ 0 1)) (hmap _ 0 0)
  · intro m hm n hn h; subst h; simp only [List.mem_append, List.mem_map] at hm hn
    rcases hn with ⟨_, _, rfl⟩
    rcases hm with ((((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩) <;>
      simp [PolyMonom4.mk.injEq] at h
  · intro m hm n hn h; subst h; simp only [List.mem_append, List.mem_map] at hm hn
    rcases hn with ⟨_, _, rfl⟩
    rcases hm with (((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩) <;>
      simp [PolyMonom4.mk.injEq] at h
  · intro m hm n hn h; subst h; simp only [List.mem_append, List.mem_map] at hm hn
    rcases hn with ⟨_, _, rfl⟩
    rcases hm with ((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩) <;>
      simp [PolyMonom4.mk.injEq] at h
  · intro m hm n hn h; subst h; simp only [List.mem_append, List.mem_map] at hm hn
    rcases hn with ⟨_, _, rfl⟩
    rcases hm with (⟨_, _, h⟩ | ⟨_, _, h⟩) <;>
      simp [PolyMonom4.mk.injEq] at h
  · intro m hm n hn h; subst h; simp only [List.mem_map] at hm hn
    rcases hn with ⟨_, _, rfl⟩; rcases hm with ⟨_, _, h⟩; simp [PolyMonom4.mk.injEq] at h

noncomputable section

private lemma coeff_mvToWeyl_mul_monom_Q (f : MvPolynomial (Fin 2) ℤ) (c d : ℕ) (m : PolyMonom4) :
    (castWeylIntToQ 1 (mvToWeyl 1 f) *
      WeylA2Param.single ⟨0, 0, c, d⟩ (1 : ℚ)).coeff m =
    if m.cp = c ∧ m.dz = d then
      ((f.coeff (Finsupp.single 0 m.ax + Finsupp.single 1 m.bq) : ℤ) : ℚ)
    else 0 := by
  have hsingle_mul : ∀ (u : Fin 2 →₀ ℕ) (r : ℤ),
      WeylA2Param.single (ħ := (1 : ℚ)) ⟨u 0, u 1, 0, 0⟩ (r : ℚ) *
        WeylA2Param.single ⟨0, 0, c, d⟩ (1 : ℚ) =
      WeylA2Param.single ⟨u 0, u 1, c, d⟩ (r : ℚ) := fun u r => by
    apply WeylA2Param.embedInvX_injective
    rw [map_mul, WeylA2Param.embedInvX_single, WeylA2Param.embedInvX_single,
        WeylA2Param.embedInvX_single, WeylA2InvXParam.single_mul_single]
    unfold WeylA2InvXParam.mulMonom
    simp [PolyMonom4.toMonom4, WeylA2InvXParam.pbwCoeff, Monom4.shift, fallingFact,
          WeylA2InvXParam.smul_single]
  have hcast_mv : castWeylIntToQ 1 (mvToWeyl 1 f) =
      ∑ u ∈ f.support, WeylA2Param.single (ħ :=
          (1 : ℚ)) ⟨u 0, u 1, 0, 0⟩ ((f.coeff u : ℤ) : ℚ) := by
    conv_lhs => rw [MvPolynomial.as_sum f]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    change WeylA2Param.mapBaseHom (Int.castRingHom ℚ) _
      ((MvPolynomial.monomial u (f.coeff u)).coeff.sum fun v r => WeylA2Param.single ⟨v 0, v 1,
          0, 0⟩ r) = _
    rw [MvPolynomial.sum_monomial_eq (by simp), WeylA2Param.mapBaseHom_single]
    rfl
  rw [hcast_mv, Finset.sum_mul, WeylA2Param.coeff_sum]
  have hterm : ∀ u ∈ f.support,
      (WeylA2Param.single (ħ := (1 : ℚ)) ⟨u 0, u 1, 0, 0⟩ ((f.coeff u : ℤ) : ℚ) *
        WeylA2Param.single ⟨0, 0, c, d⟩ 1).coeff m =
      if ⟨u 0, u 1, c, d⟩ = m then ((f.coeff u : ℤ) : ℚ) else 0 := fun u _ => by
    rw [hsingle_mul, WeylA2Param.coeff_single]
  rw [Finset.sum_congr rfl hterm]
  set u0 : Fin 2 →₀ ℕ := Finsupp.single 0 m.ax + Finsupp.single 1 m.bq
  by_cases hcd : m.cp = c ∧ m.dz = d
  · rw [ite_eq_left hcd]
    by_cases hu0 : u0 ∈ f.support
    · rw [Finset.sum_eq_single u0]
      · have heq : (⟨u0 0, u0 1, c, d⟩ : PolyMonom4) = m := by
          ext <;> simp [u0, hcd.1, hcd.2]
        rw [ite_eq_left heq]
      · intro u _ hne
        rw [ite_eq_right]
        intro heq; apply hne
        have hax : u 0 = m.ax := congrArg PolyMonom4.ax heq
        have hbq : u 1 = m.bq := congrArg PolyMonom4.bq heq
        ext i; fin_cases i <;> simp [u0, hax, hbq]
      · intro h; exact absurd hu0 h
    · have h0 : f.coeff u0 = 0 := MvPolynomial.notMem_support_iff.mp hu0
      rw [h0, Int.cast_zero]
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [ite_eq_right]
      intro heq; apply hu0
      have hueq : u = u0 := by
        have hax : u 0 = m.ax := congrArg PolyMonom4.ax heq
        have hbq : u 1 = m.bq := congrArg PolyMonom4.bq heq
        ext i; fin_cases i <;> simp [u0, hax, hbq]
      rwa [← hueq]
  · rw [ite_eq_right hcd]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [ite_eq_right]
    intro heq; apply hcd
    exact ⟨(congrArg PolyMonom4.cp heq).symm, (congrArg PolyMonom4.dz heq).symm⟩

private lemma P_mul_P_eq : (WeylA2Param.P : WeylA2 ℚ) * WeylA2Param.P =
    WeylA2Param.single ⟨0, 0, 2, 0⟩ 1 := by
  apply WeylA2Param.embedInvX_injective
  rw [map_mul, WeylA2Param.embedInvX_P, WeylA2Param.embedInvX_single,
      WeylA2InvXParam.P, WeylA2InvXParam.single_mul_single]
  unfold WeylA2InvXParam.mulMonom
  simp [PolyMonom4.toMonom4, WeylA2InvXParam.pbwCoeff, Monom4.shift, fallingFact,
        Finset.sum_range_succ]

private lemma P_mul_Z_eq : (WeylA2Param.P : WeylA2 ℚ) * WeylA2Param.Z =
    WeylA2Param.single ⟨0, 0, 1, 1⟩ 1 := by
  apply WeylA2Param.embedInvX_injective
  rw [map_mul, WeylA2Param.embedInvX_P, WeylA2Param.embedInvX_Z, WeylA2Param.embedInvX_single,
      WeylA2InvXParam.P, WeylA2InvXParam.Z, WeylA2InvXParam.single_mul_single]
  unfold WeylA2InvXParam.mulMonom
  simp [PolyMonom4.toMonom4, WeylA2InvXParam.pbwCoeff, Monom4.shift, fallingFact,
        Finset.sum_range_succ]

private lemma Z_mul_Z_eq : (WeylA2Param.Z : WeylA2 ℚ) * WeylA2Param.Z =
    WeylA2Param.single ⟨0, 0, 0, 2⟩ 1 := by
  apply WeylA2Param.embedInvX_injective
  rw [map_mul, WeylA2Param.embedInvX_Z, WeylA2Param.embedInvX_single,
      WeylA2InvXParam.Z, WeylA2InvXParam.single_mul_single]
  unfold WeylA2InvXParam.mulMonom
  simp [PolyMonom4.toMonom4, WeylA2InvXParam.pbwCoeff, Monom4.shift, fallingFact,
        Finset.sum_range_succ]

private lemma alg_mul_eq_smul_Q (c : ℚ) (A : WeylA2 ℚ) :
    algebraMap ℚ (WeylA2 ℚ) c * A = c • A := (Algebra.smul_def c A).symm

/-- Exact PBW coefficient formula for `FormalQuadOp.toWeylQ D op`. -/
lemma coeff_toWeyl_Q (D : ℤ) (op : FormalQuadOp) (m : PolyMonom4) :
    (op.toWeylQ D).coeff m =
    ((1 : ℚ) / (D : ℚ)) * (
      (if m.cp = 2 ∧ m.dz = 0 then (bpolyCoeff op.c20 m.ax m.bq : ℚ) else 0) +
      (if m.cp = 1 ∧ m.dz = 1 then (bpolyCoeff op.c11 m.ax m.bq : ℚ) else 0) +
      (if m.cp = 0 ∧ m.dz = 2 then (bpolyCoeff op.c02 m.ax m.bq : ℚ) else 0) +
      (if m.cp = 1 ∧ m.dz = 0 then (bpolyCoeff (bpolyAdd op.c10h0 op.c10_1) m.ax m.bq : ℚ) else 0) +
      (if m.cp = 0 ∧ m.dz = 1 then (bpolyCoeff (bpolyAdd op.c01h0 op.c01_1) m.ax m.bq : ℚ) else 0) +
      (if m.cp = 0 ∧ m.dz = 0 then
        (bpolyCoeff (bpolyAdd (bpolyAdd op.c00h0 op.c00_1) op.c00_2) m.ax m.bq : ℚ) else 0)) := by
  unfold FormalQuadOp.toWeylQ
  have hev1 : evalFormalAt (1 : ℚ) (op.toWeylFormalQ D) =
      algebraMap ℚ (WeylA2 ℚ) ((1 : ℚ) / (D : ℚ)) * castWeylIntToQ 1 ((op.toMv 1).toWeyl 1) :=
    FormalQuadOp.evalFormalAt_toWeylFormal_Q D 1 op
  rw [hev1, alg_mul_eq_smul_Q, WeylA2Param.coeff_smul]
  apply congrArg (((1 : ℚ) / (D : ℚ)) * ·)
  unfold MvQuadOp.toWeyl FormalQuadOp.toMv
  have hP : castWeylIntToQ 1 WeylA2Param.P = WeylA2Param.single ⟨0, 0, 1, 0⟩ (1 : ℚ) := by
    simp [castWeylIntToQ, WeylA2Param.P]
  have hZ : castWeylIntToQ 1 WeylA2Param.Z = WeylA2Param.single ⟨0, 0, 0, 1⟩ (1 : ℚ) := by
    simp [castWeylIntToQ, WeylA2Param.Z]
  have hP2 : castWeylIntToQ 1 (WeylA2Param.P * WeylA2Param.P) =
      WeylA2Param.single ⟨0, 0, 2, 0⟩ (1 : ℚ) := by
    rw [map_mul, hP]; exact P_mul_P_eq
  have hPZ : castWeylIntToQ 1 (WeylA2Param.P * WeylA2Param.Z) =
      WeylA2Param.single ⟨0, 0, 1, 1⟩ (1 : ℚ) := by
    rw [map_mul, hP, hZ]; exact P_mul_Z_eq
  have hZ2 : castWeylIntToQ 1 (WeylA2Param.Z * WeylA2Param.Z) =
      WeylA2Param.single ⟨0, 0, 0, 2⟩ (1 : ℚ) := by
    rw [map_mul, hZ]; exact Z_mul_Z_eq
  have h10 : bpolyToMv op.c10h0 + MvPolynomial.C (1 : ℤ) * bpolyToMv op.c10_1 =
      bpolyToMv (bpolyAdd op.c10h0 op.c10_1) := by simp [bpolyToMv_add]
  have h01 : bpolyToMv op.c01h0 + MvPolynomial.C (1 : ℤ) * bpolyToMv op.c01_1 =
      bpolyToMv (bpolyAdd op.c01h0 op.c01_1) := by simp [bpolyToMv_add]
  have h00 : bpolyToMv op.c00h0 + MvPolynomial.C (1 : ℤ) * bpolyToMv op.c00_1 +
      MvPolynomial.C ((1 : ℤ) * 1) * bpolyToMv op.c00_2 =
      bpolyToMv (bpolyAdd (bpolyAdd op.c00h0 op.c00_1) op.c00_2) := by simp [bpolyToMv_add]
  rw [h10, h01, h00]
  have hm00 : castWeylIntToQ 1 (mvToWeyl 1 (bpolyToMv (bpolyAdd (bpolyAdd op.c00h0 op.c00_1)
      op.c00_2))) =
      castWeylIntToQ 1 (mvToWeyl 1 (bpolyToMv (bpolyAdd (bpolyAdd op.c00h0 op.c00_1) op.c00_2))) *
      WeylA2Param.single ⟨0, 0, 0, 0⟩ (1 : ℚ) := (mul_one _).symm
  simp only [map_add, map_mul, hP2, hPZ, hZ2, hP, hZ, WeylA2Param.coeff_add]
  rw [hm00]
  simp only [coeff_mvToWeyl_mul_monom_Q, coeff_bpolyToMv]
  simp

/-- The PBW support of `op.toWeylQ D` equals `op.supportList.toFinset` for any `D ≠ 0`. -/
theorem support_toWeyl_Q_eq {D : ℤ} (hD : (D : ℚ) ≠ 0) (op : FormalQuadOp) :
    (op.toWeylQ D).toFinsupp.support = op.supportList.toFinset := by
  ext m
  rw [Finsupp.mem_support_iff, List.mem_toFinset]
  change (op.toWeylQ D).coeff m ≠ 0 ↔ m ∈ op.supportList
  rw [coeff_toWeyl_Q]
  have hinvD : (1 : ℚ) / (D : ℚ) ≠ 0 := one_div_ne_zero hD
  rw [mul_ne_zero_iff, and_iff_right hinvD]
  unfold FormalQuadOp.supportList
  simp only [List.mem_append, List.mem_map, mem_bpolySupportList]
  rcases m with ⟨a, b, c, d⟩
  -- Case split on `(c, d)`!
  by_cases h20 : c = 2 ∧ d = 0
  · rcases h20 with ⟨rfl, rfl⟩
    constructor
    · intro h; left; left; left; left; left; exact ⟨(a, b), by simpa using h, rfl⟩
    · rintro (((((⟨⟨a', b'⟩, h, heq⟩ | ⟨_, _, heq⟩) | ⟨_, _, heq⟩) | ⟨_, _, heq⟩) | ⟨_, _,
        heq⟩) | ⟨_, _, heq⟩)
      · simp only [PolyMonom4.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _, _⟩; simpa using h
      all_goals simp [PolyMonom4.mk.injEq] at heq
  · by_cases h11 : c = 1 ∧ d = 1
    · rcases h11 with ⟨rfl, rfl⟩
      constructor
      · intro h; left; left; left; left; right; exact ⟨(a, b), by simpa using h, rfl⟩
      · rintro (((((⟨_, _, heq⟩ | ⟨⟨a', b'⟩, h, heq⟩) | ⟨_, _, heq⟩) | ⟨_, _, heq⟩) | ⟨_, _,
          heq⟩) | ⟨_, _, heq⟩)
        · simp [PolyMonom4.mk.injEq] at heq
        · simp only [PolyMonom4.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _, _⟩; simpa using h
        all_goals simp [PolyMonom4.mk.injEq] at heq
    · by_cases h02 : c = 0 ∧ d = 2
      · rcases h02 with ⟨rfl, rfl⟩
        constructor
        · intro h; left; left; left; right; exact ⟨(a, b), by simpa using h, rfl⟩
        · rintro (((((⟨_, _, heq⟩ | ⟨_, _, heq⟩) | ⟨⟨a', b'⟩, h, heq⟩) | ⟨_, _, heq⟩) | ⟨_, _,
            heq⟩) | ⟨_, _, heq⟩)
          · simp [PolyMonom4.mk.injEq] at heq
          · simp [PolyMonom4.mk.injEq] at heq
          · simp only [PolyMonom4.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _, _⟩; simpa using h
          all_goals simp [PolyMonom4.mk.injEq] at heq
      · by_cases h10 : c = 1 ∧ d = 0
        · rcases h10 with ⟨rfl, rfl⟩
          constructor
          · intro h; left; left; right; exact ⟨(a, b), by simpa using h, rfl⟩
          · rintro (((((⟨_, _, heq⟩ | ⟨_, _, heq⟩) | ⟨_, _, heq⟩) | ⟨⟨a', b'⟩, h, heq⟩) | ⟨_, _,
              heq⟩) | ⟨_, _, heq⟩)
            · simp [PolyMonom4.mk.injEq] at heq
            · simp [PolyMonom4.mk.injEq] at heq
            · simp [PolyMonom4.mk.injEq] at heq
            · simp only [PolyMonom4.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _, _⟩
              simpa using h
            all_goals simp [PolyMonom4.mk.injEq] at heq
        · by_cases h01 : c = 0 ∧ d = 1
          · rcases h01 with ⟨rfl, rfl⟩
            constructor
            · intro h; left; right; exact ⟨(a, b), by simpa using h, rfl⟩
            · rintro (((((⟨_, _, heq⟩ | ⟨_, _, heq⟩) | ⟨_, _, heq⟩) | ⟨_, _, heq⟩) | ⟨⟨a', b'⟩,
                h, heq⟩) | ⟨_, _, heq⟩)
              · simp [PolyMonom4.mk.injEq] at heq
              · simp [PolyMonom4.mk.injEq] at heq
              · simp [PolyMonom4.mk.injEq] at heq
              · simp [PolyMonom4.mk.injEq] at heq
              · simp only [PolyMonom4.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _, _⟩
                simpa using h
              · simp [PolyMonom4.mk.injEq] at heq
          · by_cases h00 : c = 0 ∧ d = 0
            · rcases h00 with ⟨rfl, rfl⟩
              constructor
              · intro h; right; exact ⟨(a, b), by simpa using h, rfl⟩
              · rintro (((((⟨_, _, heq⟩ | ⟨_, _, heq⟩) | ⟨_, _, heq⟩) | ⟨_, _, heq⟩) | ⟨_, _,
                  heq⟩) | ⟨⟨a', b'⟩, h, heq⟩)
                · simp [PolyMonom4.mk.injEq] at heq
                · simp [PolyMonom4.mk.injEq] at heq
                · simp [PolyMonom4.mk.injEq] at heq
                · simp [PolyMonom4.mk.injEq] at heq
                · simp [PolyMonom4.mk.injEq] at heq
                · simp only [PolyMonom4.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _, _⟩
                  simpa using h
            · simp only [ite_eq_right h20, ite_eq_right h11, ite_eq_right h02, ite_eq_right h10,
                ite_eq_right h01, ite_eq_right h00,
                         add_zero, ne_eq, not_true_eq_false, false_iff]
              rintro (((((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _,
                  h⟩) <;>
                simp only [PolyMonom4.mk.injEq] at h
              · exact h20 ⟨h.2.2.1.symm, h.2.2.2.symm⟩
              · exact h11 ⟨h.2.2.1.symm, h.2.2.2.symm⟩
              · exact h02 ⟨h.2.2.1.symm, h.2.2.2.symm⟩
              · exact h10 ⟨h.2.2.1.symm, h.2.2.2.symm⟩
              · exact h01 ⟨h.2.2.1.symm, h.2.2.2.symm⟩
              · exact h00 ⟨h.2.2.1.symm, h.2.2.2.symm⟩

lemma support_ratCastToWeyl_eq (K : Type*) [Field K] [CharZero K] (A : WeylA2 ℚ) :
    (ratCastToWeyl K A).toFinsupp.support = A.toFinsupp.support := by
  ext m
  simp only [Finsupp.mem_support_iff]
  change (Rat.castHom K) (A.toFinsupp m) ≠ 0 ↔ A.toFinsupp m ≠ 0
  rw [map_ne_zero_iff _ (RingHom.injective (Rat.castHom K))]

private lemma upolySupportAux_length : ∀ (a b : ℕ) (u : UPoly),
    (upolySupportAux a b u).length = upolyCount u
  | _, _, [] => rfl
  | a, b, c :: cs => by
      unfold upolySupportAux upolyCount
      dsimp only
      split_ifs <;> simp [upolySupportAux_length a (b + 1) cs, add_comm]

private lemma bpolySupportAux_length : ∀ (a : ℕ) (p : BPoly),
    (bpolySupportAux a p).length = bpolyCount p
  | _, [] => rfl
  | a, r :: rs => by
      simp [bpolySupportAux, bpolyCount, upolySupportAux_length, bpolySupportAux_length (a + 1) rs]

private lemma upolySupportAux_sup_sum : ∀ (a b : ℕ) (u : UPoly),
    (upolySupportAux a b u).toFinset.sup (fun x => x.1 + x.2) = upolyMaxSum a b u
  | _, _, [] => by simp [upolySupportAux, upolyMaxSum]
  | a, b, c :: cs => by
      unfold upolySupportAux upolyMaxSum
      dsimp only
      split_ifs
      · simp [upolySupportAux_sup_sum a (b + 1) cs]
      · simp [List.toFinset_cons, Finset.sup_insert, upolySupportAux_sup_sum a (b + 1) cs]

private lemma bpolySupportAux_sup_sum : ∀ (a : ℕ) (p : BPoly),
    (bpolySupportAux a p).toFinset.sup (fun x => x.1 + x.2) = bpolyMaxSum a p
  | _, [] => by simp [bpolySupportAux, bpolyMaxSum]
  | a, r :: rs => by
      simp [bpolySupportAux, bpolyMaxSum, List.toFinset_append, Finset.sup_union,
            upolySupportAux_sup_sum, bpolySupportAux_sup_sum (a + 1) rs]

private lemma sup_momDeg_map_bpoly (p : BPoly) (c d : ℕ) :
    (((bpolySupportList p).map fun x : ℕ × ℕ => (⟨x.1, x.2, c, d⟩ : PolyMonom4)).toFinset).sup
      PolyMonom4.momDeg = if bpolyCount p == 0 then 0 else c + d := by
  have hlen : (bpolySupportList p).length = bpolyCount p := bpolySupportAux_length 0 p
  cases h : bpolyCount p with
  | zero =>
    have hnil : bpolySupportList p = [] := List.eq_nil_of_length_eq_zero (hlen.trans h)
    simp [hnil]
  | succ k =>
    have hne : (bpolySupportList p).toFinset.Nonempty := by
      cases hl : bpolySupportList p with
      | nil => rw [hl] at hlen; simp [h] at hlen
      | cons x xs => exact ⟨x, by simp⟩
    have hsup : (((bpolySupportList p).map fun x : ℕ × ℕ => (⟨x.1, x.2, c,
        d⟩ : PolyMonom4)).toFinset).sup
        PolyMonom4.momDeg = c + d := by
      apply le_antisymm
      · refine Finset.sup_le fun m hm => ?_
        rw [List.mem_toFinset, List.mem_map] at hm
        rcases hm with ⟨_, _, rfl⟩
        exact le_rfl
      · rcases hne with ⟨x, hx⟩
        rw [List.mem_toFinset] at hx
        have hmem : (⟨x.1, x.2, c, d⟩ : PolyMonom4) ∈
            ((bpolySupportList p).map fun x : ℕ × ℕ => (⟨x.1, x.2, c,
                d⟩ : PolyMonom4)).toFinset := by
          rw [List.mem_toFinset, List.mem_map]; exact ⟨x, hx, rfl⟩
        exact Finset.le_sup (f := PolyMonom4.momDeg) hmem
    simpa [Nat.succ_ne_zero] using hsup

private lemma sup_totalDeg_map_bpoly (p : BPoly) (c d : ℕ) :
    (((bpolySupportList p).map fun x : ℕ × ℕ => (⟨x.1, x.2, c, d⟩ : PolyMonom4)).toFinset).sup
      PolyMonom4.totalDeg = if bpolyCount p == 0 then 0 else bpolyMaxSum 0 p + (c + d) := by
  have hlen : (bpolySupportList p).length = bpolyCount p := bpolySupportAux_length 0 p
  have hbase : (bpolySupportList p).toFinset.sup (fun x => x.1 + x.2) = bpolyMaxSum 0 p :=
    bpolySupportAux_sup_sum 0 p
  cases h : bpolyCount p with
  | zero =>
    have hnil : bpolySupportList p = [] := List.eq_nil_of_length_eq_zero (hlen.trans h)
    simp [hnil]
  | succ k =>
    have hne : (bpolySupportList p).toFinset.Nonempty := by
      cases hl : bpolySupportList p with
      | nil => rw [hl] at hlen; simp [h] at hlen
      | cons x xs => exact ⟨x, by simp⟩
    have hsup : (((bpolySupportList p).map fun x : ℕ × ℕ => (⟨x.1, x.2, c,
        d⟩ : PolyMonom4)).toFinset).sup
        PolyMonom4.totalDeg = bpolyMaxSum 0 p + (c + d) := by
      apply le_antisymm
      · refine Finset.sup_le fun m hm => ?_
        rw [List.mem_toFinset, List.mem_map] at hm
        rcases hm with ⟨x, hx, rfl⟩
        have hle : x.1 + x.2 ≤ bpolyMaxSum 0 p := by
          rw [← hbase]
          exact Finset.le_sup (f := fun y : ℕ × ℕ => y.1 + y.2) (List.mem_toFinset.mpr hx)
        dsimp only [PolyMonom4.totalDeg]; omega
      · rw [← hbase]
        have hle2 : ∀ x ∈ (bpolySupportList p).toFinset,
            x.1 + x.2 + (c + d) ≤
              (((bpolySupportList p).map fun x : ℕ × ℕ => (⟨x.1, x.2, c,
                  d⟩ : PolyMonom4)).toFinset).sup
                PolyMonom4.totalDeg := fun x hx => by
          have hmem : (⟨x.1, x.2, c, d⟩ : PolyMonom4) ∈
              ((bpolySupportList p).map fun x : ℕ × ℕ => (⟨x.1, x.2, c,
                  d⟩ : PolyMonom4)).toFinset := by
            rw [List.mem_toFinset, List.mem_map]; exact ⟨x, List.mem_toFinset.mp hx, rfl⟩
          have h1 := Finset.le_sup (f := PolyMonom4.totalDeg) hmem
          dsimp only [PolyMonom4.totalDeg] at h1; omega
        have hsup_le : (bpolySupportList p).toFinset.sup (fun x => x.1 + x.2) ≤
            (((bpolySupportList p).map fun x : ℕ × ℕ => (⟨x.1, x.2, c,
                d⟩ : PolyMonom4)).toFinset).sup
              PolyMonom4.totalDeg - (c + d) := by
          refine Finset.sup_le fun x hx => ?_
          have := hle2 x hx; omega
        rcases hne with ⟨x, hx⟩
        have hx0 := hle2 x hx
        omega
    simpa [Nat.succ_ne_zero] using hsup

lemma card_support_toWeyl_Q {D : ℤ} (hD : (D : ℚ) ≠ 0) (op : FormalQuadOp) :
    (op.toWeylQ D).toFinsupp.support.card = op.termCount := by
  rw [support_toWeyl_Q_eq hD op, List.toFinset_card_of_nodup (nodup_FormalQuadOp_supportList op)]
  unfold FormalQuadOp.supportList FormalQuadOp.termCount
  simp only [List.length_append, List.length_map, bpolySupportList, bpolySupportAux_length]

lemma sup_momDeg_toWeyl_Q {D : ℤ} (hD : (D : ℚ) ≠ 0) (op : FormalQuadOp) :
    (op.toWeylQ D).toFinsupp.support.sup PolyMonom4.momDeg = op.maxMomDeg := by
  rw [support_toWeyl_Q_eq hD op]
  unfold FormalQuadOp.supportList FormalQuadOp.maxMomDeg
  simp only [List.toFinset_append, Finset.sup_union, sup_momDeg_map_bpoly]
  have h00 : (if bpolyCount (bpolyAdd (bpolyAdd op.c00h0 op.c00_1) op.c00_2) == 0 then 0 else 0 +
      0) = 0 := by
    split_ifs <;> rfl
  rw [h00]
  simp only [Nat.max_zero, Nat.add_zero, Nat.zero_add, max_assoc]

lemma sup_totalDeg_toWeyl_Q {D : ℤ} (hD : (D : ℚ) ≠ 0) (op : FormalQuadOp) :
    (op.toWeylQ D).toFinsupp.support.sup PolyMonom4.totalDeg = op.maxTotalDeg := by
  rw [support_toWeyl_Q_eq hD op]
  unfold FormalQuadOp.supportList FormalQuadOp.maxTotalDeg
  dsimp only
  simp only [List.toFinset_append, Finset.sup_union, sup_totalDeg_map_bpoly]
  simp only [Nat.add_zero, Nat.zero_add, max_assoc]

private lemma Xhat_termCount_eq : xhatFop.termCount = 324 := by rfl
private lemma Qhat_termCount_eq : qhatFop.termCount = 463 := by rfl
private lemma Phat_termCount_eq : phatFop.termCount = 707 := by rfl
private lemma Zhat_termCount_eq : zhatFop.termCount = 538 := by rfl

private lemma Xhat_maxMomDeg_eq : xhatFop.maxMomDeg = 2 := by rfl
private lemma Qhat_maxMomDeg_eq : qhatFop.maxMomDeg = 2 := by rfl
private lemma Phat_maxMomDeg_eq : phatFop.maxMomDeg = 2 := by rfl
private lemma Zhat_maxMomDeg_eq : zhatFop.maxMomDeg = 2 := by rfl

private lemma Xhat_maxTotalDeg_eq : xhatFop.maxTotalDeg = 27 := by rfl
private lemma Qhat_maxTotalDeg_eq : qhatFop.maxTotalDeg = 29 := by rfl
private lemma Phat_maxTotalDeg_eq : phatFop.maxTotalDeg = 32 := by rfl
private lemma Zhat_maxTotalDeg_eq : zhatFop.maxTotalDeg = 30 := by rfl

lemma D_X_ne_zero' : (denomX : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by decide)
lemma D_Q_ne_zero' : (denomQ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by decide)
lemma D_P_ne_zero' : (denomP : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by decide)
lemma D_Z_ne_zero' : (denomZ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by decide)

/-- **Exact PBW Term Counts over Every Char-0 Field `K`:** `(324, 463, 707, 538)`, sum `= 2,032`. -/
theorem dc2CounterexampleEnd_termCounts (K : Type*) [Field K] [CharZero K] :
    (dc2CounterexampleEnd K WeylA2Param.X).toFinsupp.support.card = 324 ∧
    (dc2CounterexampleEnd K WeylA2Param.Q).toFinsupp.support.card = 463 ∧
    (dc2CounterexampleEnd K WeylA2Param.P).toFinsupp.support.card = 707 ∧
    (dc2CounterexampleEnd K WeylA2Param.Z).toFinsupp.support.card = 538 ∧
    (dc2CounterexampleEnd K WeylA2Param.X).toFinsupp.support.card +
      (dc2CounterexampleEnd K WeylA2Param.Q).toFinsupp.support.card +
      (dc2CounterexampleEnd K WeylA2Param.P).toFinsupp.support.card +
      (dc2CounterexampleEnd K WeylA2Param.Z).toFinsupp.support.card = 2032 := by
  have hX : (dc2CounterexampleEnd K WeylA2Param.X).toFinsupp.support.card = 324 := by
    simp only [dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_X, Xhat,
               support_ratCastToWeyl_eq, xhatQ, card_support_toWeyl_Q D_X_ne_zero',
                   Xhat_termCount_eq]
  have hQ : (dc2CounterexampleEnd K WeylA2Param.Q).toFinsupp.support.card = 463 := by
    simp only [dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_Q, Qhat,
               support_ratCastToWeyl_eq, qhatQ, card_support_toWeyl_Q D_Q_ne_zero',
                   Qhat_termCount_eq]
  have hP : (dc2CounterexampleEnd K WeylA2Param.P).toFinsupp.support.card = 707 := by
    simp only [dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_P, Phat,
               support_ratCastToWeyl_eq, phatQ, card_support_toWeyl_Q D_P_ne_zero',
                   Phat_termCount_eq]
  have hZ : (dc2CounterexampleEnd K WeylA2Param.Z).toFinsupp.support.card = 538 := by
    simp only [dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_Z, Zhat,
               support_ratCastToWeyl_eq, zhatQ, card_support_toWeyl_Q D_Z_ne_zero',
                   Zhat_termCount_eq]
  exact ⟨hX, hQ, hP, hZ, by omega⟩

/-- **Exact Minimal Quadratic Momentum Degrees over Every Char-0 Field `K`:** `deg_{p,z} = (2, 2,
2, 2)`. -/
theorem dc2CounterexampleEnd_momentumDegrees (K : Type*) [Field K] [CharZero K] :
    (dc2CounterexampleEnd K WeylA2Param.X).toFinsupp.support.sup PolyMonom4.momDeg = 2 ∧
    (dc2CounterexampleEnd K WeylA2Param.Q).toFinsupp.support.sup PolyMonom4.momDeg = 2 ∧
    (dc2CounterexampleEnd K WeylA2Param.P).toFinsupp.support.sup PolyMonom4.momDeg = 2 ∧
    (dc2CounterexampleEnd K WeylA2Param.Z).toFinsupp.support.sup PolyMonom4.momDeg = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_X, Xhat,
               support_ratCastToWeyl_eq, xhatQ, sup_momDeg_toWeyl_Q D_X_ne_zero',
                   Xhat_maxMomDeg_eq]
  · simp only [dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_Q, Qhat,
               support_ratCastToWeyl_eq, qhatQ, sup_momDeg_toWeyl_Q D_Q_ne_zero',
                   Qhat_maxMomDeg_eq]
  · simp only [dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_P, Phat,
               support_ratCastToWeyl_eq, phatQ, sup_momDeg_toWeyl_Q D_P_ne_zero',
                   Phat_maxMomDeg_eq]
  · simp only [dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_Z, Zhat,
               support_ratCastToWeyl_eq, zhatQ, sup_momDeg_toWeyl_Q D_Z_ne_zero',
                   Zhat_maxMomDeg_eq]

/-- **Exact Total PBW Degrees over Every Char-0 Field `K`:** `(27, 29, 32, 30)` (max `32`). -/
theorem dc2CounterexampleEnd_totalDegrees (K : Type*) [Field K] [CharZero K] :
    (dc2CounterexampleEnd K WeylA2Param.X).toFinsupp.support.sup PolyMonom4.totalDeg = 27 ∧
    (dc2CounterexampleEnd K WeylA2Param.Q).toFinsupp.support.sup PolyMonom4.totalDeg = 29 ∧
    (dc2CounterexampleEnd K WeylA2Param.P).toFinsupp.support.sup PolyMonom4.totalDeg = 32 ∧
    (dc2CounterexampleEnd K WeylA2Param.Z).toFinsupp.support.sup PolyMonom4.totalDeg = 30 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_X, Xhat,
               support_ratCastToWeyl_eq, xhatQ, sup_totalDeg_toWeyl_Q D_X_ne_zero',
                   Xhat_maxTotalDeg_eq]
  · simp only [dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_Q, Qhat,
               support_ratCastToWeyl_eq, qhatQ, sup_totalDeg_toWeyl_Q D_Q_ne_zero',
                   Qhat_maxTotalDeg_eq]
  · simp only [dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_P, Phat,
               support_ratCastToWeyl_eq, phatQ, sup_totalDeg_toWeyl_Q D_P_ne_zero',
                   Phat_maxTotalDeg_eq]
  · simp only [dc2CounterexampleEnd, WeylA2Param.liftWeylA2Param_Z, Zhat,
               support_ratCastToWeyl_eq, zhatQ, sup_totalDeg_toWeyl_Q D_Z_ne_zero',
                   Zhat_maxTotalDeg_eq]

end

end StructuralCertificates

end DC2Minimal.PBW

end

end Papers.dc2_minimal_quadratic
