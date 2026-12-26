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

public import Papers.tucker_crlb.Part03

/-!
# General-Rank Intrinsic Cramér–Rao Lower Bounds and Curvature Geometry on Tucker Manifolds (Part
4)

Part 4 of 13 of the Lean 4 formalization of Hexagon `2612.01057v1`.
-/

namespace Papers.tucker_crlb

@[expose] public section

open scoped BigOperators Matrix ENNReal
open Finset Filter Topology
namespace SolveAll.TuckerManifoldIntrinsicCRLB
section TuckerGeometry
variable {m : ℕ} {d : Fin m → ℕ}

/-- Normal projection of the second derivative of `polyCurve td g` at `0` equals
`secondFundFormGauge td g g`. -/
lemma polyCurve_normal_second_deriv {r : Fin m → ℕ} (hm : 0 < m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r) (td : TuckerDecomp r T₀)
    (g : TangentGauge td) :
    projNormal r T₀ (deriv (deriv (polyCurve td g)) 0) = secondFundFormGauge td g g := by
  -- Compute deriv (deriv (polyCurve td g)) 0 explicitly
  let accel : Tensor d :=
    (2 : ℝ) • (∑ j : Fin m, tuckerProd g.dCore (Function.update td.factor j (g.dFactor j))) +
    ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.erase j, secondFundFormFactorPart td g g j ℓ
  have haccel : deriv (deriv (polyCurve td g)) 0 = accel := by
    -- Compute deriv (polyCurve td g) s at every s, then differentiate at s = 0
    have hderiv_s : ∀ s : ℝ, deriv (polyCurve td g) s = fun idx =>
        ∑ α : TensorIdx r,
          (g.dCore α * (∏ j : Fin m, (td.factor j (idx j) (α j) + s * g.dFactor j (idx j) (α j))) +
           (td.core α + s * g.dCore α) *
             ∑ j : Fin m, g.dFactor j (idx j) (α j) *
               ∏ k ∈ Finset.univ.erase j,
                 (td.factor k (idx k) (α k) + s * g.dFactor k (idx k) (α k))) := by
      intro s
      have hd : HasDerivAt (polyCurve td g) (fun idx =>
          ∑ α : TensorIdx r,
            (g.dCore α *
              (∏ j : Fin m, (td.factor j (idx j) (α j) + s * g.dFactor j (idx j) (α j))) +
             (td.core α + s * g.dCore α) *
               ∑ j : Fin m, g.dFactor j (idx j) (α j) *
                 ∏ k ∈ Finset.univ.erase j,
                   (td.factor k (idx k) (α k) + s * g.dFactor k (idx k) (α k)))) s := by
        rw [hasDerivAt_pi']
        intro idx
        simp only [polyCurve, tuckerProd]
        refine hasDerivAt_finset_sum' Finset.univ fun α _ => ?_
        have h1 : HasDerivAt (fun t : ℝ => td.core α + t * g.dCore α) (g.dCore α) s := by
          simpa using hasDerivAt_add' (hasDerivAt_const s (td.core α))
            (by simpa [mul_comm] using hasDerivAt_const_mul' (g.dCore α) (hasDerivAt_id s))
        have h2 :
          HasDerivAt (fun t : ℝ =>
          ∏ j : Fin m, (td.factor j (idx j) (α j) + t * g.dFactor j (idx j) (α j)))
            (∑ j : Fin m, g.dFactor j (idx j) (α j) *
              ∏ k ∈ Finset.univ.erase j,
                (td.factor k (idx k) (α k) + s * g.dFactor k (idx k) (α k))) s :=
          hasDerivAt_finset_prod' Finset.univ fun j _ => by
            simpa using hasDerivAt_add' (hasDerivAt_const s (td.factor j (idx j) (α j)))
              (by
                simpa [mul_comm] using
                  hasDerivAt_const_mul' (g.dFactor j (idx j) (α j)) (hasDerivAt_id s))
        exact hasDerivAt_mul' h1 h2
      exact hd.deriv
    have hderiv_fun : deriv (polyCurve td g) = fun s idx =>
        ∑ α : TensorIdx r,
          (g.dCore α * (∏ j : Fin m, (td.factor j (idx j) (α j) + s * g.dFactor j (idx j) (α j))) +
           (td.core α + s * g.dCore α) *
             ∑ j : Fin m, g.dFactor j (idx j) (α j) *
               ∏ k ∈ Finset.univ.erase j,
                 (td.factor k (idx k) (α k) + s * g.dFactor k (idx k) (α k))) :=
      funext hderiv_s
    rw [hderiv_fun]
    have hd2 : HasDerivAt (fun s idx =>
        ∑ α : TensorIdx r,
          (g.dCore α * (∏ j : Fin m, (td.factor j (idx j) (α j) + s * g.dFactor j (idx j) (α j))) +
           (td.core α + s * g.dCore α) *
             ∑ j : Fin m, g.dFactor j (idx j) (α j) *
               ∏ k ∈ Finset.univ.erase j,
                 (td.factor k (idx k) (α k) + s * g.dFactor k (idx k) (α k))))
        accel 0 := by
      rw [hasDerivAt_pi']
      intro idx
      have hterm : ∀ α : TensorIdx r,
          HasDerivAt (fun s : ℝ =>
            g.dCore α * (∏ j : Fin m, (td.factor j (idx j) (α j) + s * g.dFactor j (idx j) (α j))) +
            (td.core α + s * g.dCore α) *
              ∑ j : Fin m, g.dFactor j (idx j) (α j) *
                ∏ k ∈ Finset.univ.erase j,
                  (td.factor k (idx k) (α k) + s * g.dFactor k (idx k) (α k)))
            (2 * (g.dCore α * ∑ j : Fin m, g.dFactor j (idx j) (α j) *
              ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k)) +
             td.core α * ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.erase j,
               g.dFactor j (idx j) (α j) * g.dFactor ℓ (idx ℓ) (α ℓ) *
               ∏ k ∈ (Finset.univ.erase j).erase ℓ, td.factor k (idx k) (α k)) 0 := by
        intro α
        have ha1 : HasDerivAt (fun s : ℝ => g.dCore α *
            ∏ j : Fin m, (td.factor j (idx j) (α j) + s * g.dFactor j (idx j) (α j)))
            (g.dCore α * ∑ j : Fin m, g.dFactor j (idx j) (α j) *
              ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k)) 0 := by
          refine hasDerivAt_const_mul' (g.dCore α) ?_
          simpa using hasDerivAt_finset_prod' Finset.univ (x := (0 : ℝ))
            (f := fun j s => td.factor j (idx j) (α j) + s * g.dFactor j (idx j) (α j))
            (f' := fun j => g.dFactor j (idx j) (α j))
            fun j _ => by
              simpa using hasDerivAt_add' (hasDerivAt_const (0 : ℝ) (td.factor j (idx j) (α j)))
                (by
                  simpa [mul_comm] using
                    hasDerivAt_const_mul' (g.dFactor j (idx j) (α j)) (hasDerivAt_id (0 : ℝ)))
        have hb1 : HasDerivAt (fun s : ℝ => td.core α + s * g.dCore α) (g.dCore α) 0 := by
          simpa using hasDerivAt_add' (hasDerivAt_const (0 : ℝ) (td.core α))
            (by simpa [mul_comm] using hasDerivAt_const_mul' (g.dCore α) (hasDerivAt_id (0 : ℝ)))
        have hb2 : HasDerivAt (fun s : ℝ => ∑ j : Fin m, g.dFactor j (idx j) (α j) *
            ∏ k ∈ Finset.univ.erase j, (td.factor k (idx k) (α k) + s * g.dFactor k (idx k) (α k)))
            (∑ j : Fin m, g.dFactor j (idx j) (α j) *
              ∑ ℓ ∈ Finset.univ.erase j, g.dFactor ℓ (idx ℓ) (α ℓ) *
                ∏ k ∈ (Finset.univ.erase j).erase ℓ, td.factor k (idx k) (α k)) 0 := by
          refine hasDerivAt_finset_sum' Finset.univ fun j _ => hasDerivAt_const_mul' _ ?_
          simpa using hasDerivAt_finset_prod' (Finset.univ.erase j) (x := (0 : ℝ))
            (f := fun k s => td.factor k (idx k) (α k) + s * g.dFactor k (idx k) (α k))
            (f' := fun k => g.dFactor k (idx k) (α k))
            fun k _ => by
              simpa using hasDerivAt_add' (hasDerivAt_const (0 : ℝ) (td.factor k (idx k) (α k)))
                (by simpa [mul_comm] using hasDerivAt_const_mul' (g.dFactor k (idx k) (α k))
                      (hasDerivAt_id (0 : ℝ)))
        have hsum := hasDerivAt_add' ha1 (hasDerivAt_mul' hb1 hb2)
        convert hsum using 1
        simp only [zero_mul, add_zero]
        have h2t : 2 * (g.dCore α * ∑ j : Fin m, g.dFactor j (idx j) (α j) *
            ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k)) =
            g.dCore α * ∑ j : Fin m, g.dFactor j (idx j) (α j) *
              ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k) +
            g.dCore α * ∑ j : Fin m, g.dFactor j (idx j) (α j) *
              ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k) := by ring
        have hfac : td.core α * ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.erase j,
              g.dFactor j (idx j) (α j) * g.dFactor ℓ (idx ℓ) (α ℓ) *
              ∏ k ∈ (Finset.univ.erase j).erase ℓ, td.factor k (idx k) (α k) =
            td.core α * ∑ j : Fin m, g.dFactor j (idx j) (α j) *
              ∑ ℓ ∈ Finset.univ.erase j, g.dFactor ℓ (idx ℓ) (α ℓ) *
              ∏ k ∈ (Finset.univ.erase j).erase ℓ, td.factor k (idx k) (α k) := by
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ _ => by ring
        rw [h2t, hfac, add_assoc]
      have htot := hasDerivAt_finset_sum' Finset.univ fun α _ => hterm α
      convert htot using 1
      simp only [accel, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, tuckerProd,
        secondFundFormFactorPart]
      rw [Finset.sum_add_distrib]
      congr 1
      · simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
        have hsp : ∏ k : Fin m, Function.update td.factor j (g.dFactor j) k (idx k) (α k) =
            g.dFactor j (idx j) (α j) * ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
          congr 1
          exact Finset.prod_congr rfl fun k hk =>
            by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
        rw [hsp]
      · trans (∑ j : Fin m, ∑ α : TensorIdx r, ∑ ℓ ∈ Finset.univ.erase j,
          td.core α * ∏ k : Fin m,
            Function.update (Function.update td.factor j (g.dFactor j)) ℓ (g.dFactor ℓ) k (idx k)
              (α k))
        · exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => ?_
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ℓ hℓ => ?_
        have hℓj : ℓ ≠ j := (Finset.mem_erase.mp hℓ).1
        have hsp : ∏ k : Fin m,
            Function.update (Function.update td.factor j (g.dFactor j)) ℓ (g.dFactor ℓ) k (idx k)
              (α k) =
            g.dFactor j (idx j) (α j) * g.dFactor ℓ (idx ℓ) (α ℓ) *
            ∏ k ∈ (Finset.univ.erase j).erase ℓ, td.factor k (idx k) (α k) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase (Finset.univ.erase j) _ hℓ,
            Function.update_of_ne hℓj.symm, Function.update_self, Function.update_self, ← mul_assoc]
          congr 1
          refine Finset.prod_congr rfl fun k hk => ?_
          have hkℓ : k ≠ ℓ := (Finset.mem_erase.mp hk).1
          have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          rw [Function.update_of_ne hkℓ, Function.update_of_ne hkj]
        rw [hsp]
    exact hd2.deriv
  rw [haccel, projNormal, projTangent, tangentSpace_eq_tuckerTangentSubspace hm hr hT₀ td]
  -- Show accel - secondFundFormGauge td g g ∈ tuckerTangentSubspace td and secondFundFormGauge td
  -- g g ⊥ T
  have htang_diff : accel - secondFundFormGauge td g g ∈ tuckerTangentSubspace td := by
    -- The factor-factor parts cancel identically!
    -- The remaining term is ∑ j, (2 • (dC ×_j dU_j) - secondFundFormCorePart td g g j)
    -- For each j, its rows lie in (ker C_{(j)})⊥ = range C_{(j)}ᵀ, so it equals C ×_j ddU_j with
    -- U_jᵀ ddU_j = 0!
    have hdiff_eq : accel - secondFundFormGauge td g g =
        ∑ j : Fin m, ((2 : ℝ) • tuckerProd g.dCore (Function.update td.factor j (g.dFactor j)) -
          secondFundFormCorePart td g g j) := by
      simp only [accel, secondFundFormGauge, Finset.smul_sum]
      rw [Finset.sum_sub_distrib]; abel
    rw [hdiff_eq]
    refine Submodule.sum_mem _ fun j _ => ?_
    -- Show each j-term lies in tuckerTangentSubspace td via
    -- mem_tuckerTangentSubspace_of_normal_orth!
    let M : Matrix (Fin (d j)) (ModeComplIdx r j) ℝ :=
      (2 : ℝ) • (g.dFactor j * modeUnfold j g.dCore) -
        projRowsKer td j (g.dFactor j * modeUnfold j g.dCore + g.dFactor j * modeUnfold j g.dCore)
    have hterm_eq : (2 : ℝ) • tuckerProd g.dCore (Function.update td.factor j (g.dFactor j)) -
        secondFundFormCorePart td g g j = modeFold j (M * (kronCompl j td.factor)ᵀ) := by
      rw [← modeFold_modeUnfold j ((2 :
        ℝ) • tuckerProd g.dCore (Function.update td.factor j (g.dFactor j)) -
        secondFundFormCorePart td g g j)]
      congr 1
      have h1 :
        modeUnfold j ((2 : ℝ) • tuckerProd g.dCore (Function.update td.factor j (g.dFactor j)) -
          secondFundFormCorePart td g g j) =
          (2 : ℝ) • modeUnfold j (tuckerProd g.dCore (Function.update td.factor j (g.dFactor j))) -
          modeUnfold j (secondFundFormCorePart td g g j) := rfl
      rw [h1, modeUnfold_tuckerProd, Function.update_self, secondFundFormCorePart,
        modeUnfold_modeFold]
      have hk : kronCompl j (Function.update td.factor j (g.dFactor j)) = kronCompl j td.factor :=
        by
        ext b β; simp only [kronCompl]
        exact Finset.prod_congr rfl fun k _ => by rw [Function.update_of_ne k.property]
      rw [hk, Matrix.sub_mul, Matrix.smul_mul]
    rw [hterm_eq]
    -- Show modeFold j (M * (kronCompl j U)ᵀ) annihilates all normal test pairs (u, w)!
    refine mem_tuckerTangentSubspace_of_normal_orth td _ fun k u hu w hw => ?_
    by_cases hkj : k = j
    · subst hkj
      rw [modeUnfold_modeFold]
      have hUnfold : modeUnfold k T₀ =
        td.factor k * modeUnfold k td.core * (kronCompl k td.factor)ᵀ := by
        have h :=
          congrArg (modeUnfold k) td.reconstruct; rw [modeUnfold_tuckerProd] at h; exact h.symm
      set q := (kronCompl k td.factor)ᵀ.mulVec w
      have hq_ker : (modeUnfold k td.core).mulVec q = 0 := by
        have h := congrArg (td.factor k)ᵀ.mulVec hw
        rw [Matrix.mulVec_zero, hUnfold, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
          ← Matrix.mul_assoc, td.orthonormal k, Matrix.one_mul, ← Matrix.mulVec_mulVec] at h
        exact h
      have hMq : M.mulVec q = 0 := by
        ext a
        have h2eq : (2 : ℝ) • (g.dFactor k * modeUnfold k g.dCore) =
            g.dFactor k * modeUnfold k g.dCore + g.dFactor k * modeUnfold k g.dCore := by
          ext i β; simp [two_mul]
        have horth := projRowsKer_sub_orth td k (g.dFactor k * modeUnfold k g.dCore +
          g.dFactor k * modeUnfold k g.dCore) a q hq_ker
        have hrow_eq : (fun β => M a β) =
            (fun β =>
              (g.dFactor k * modeUnfold k g.dCore + g.dFactor k * modeUnfold k g.dCore) a β) -
            projRowsKer td k (g.dFactor k * modeUnfold k g.dCore +
              g.dFactor k * modeUnfold k g.dCore) a := by
          ext β; simp [M, h2eq]
        change dotProduct (fun β => M a β) q = 0
        rw [hrow_eq]
        exact horth
      rw [← Matrix.mulVec_mulVec, hMq, dotProduct_zero]
    -- For k ≠ j, mode k of modeFold j (M * (kronCompl j U)ᵀ) has factor td.factor k, so U_kᵀ u =
    -- 0 kills it!
    · simp only [dotProduct, Matrix.mulVec, modeUnfold, modeFold, Matrix.mul_apply,
        Matrix.transpose_apply, kronCompl]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun β _ => ?_
      have hpull : ∀ a : Fin (d k),
          u a * (M (joinIdx k a b j) β *
            (∏ l : {l : Fin m // l ≠ j}, td.factor l.val (joinIdx k a b l.val) (β l)) * w b) =
          (u a * td.factor k a (β ⟨k, hkj⟩)) *
            (w b * M (b ⟨j, Ne.symm hkj⟩) β *
              ∏ l ∈ (Finset.univ.erase (⟨k, hkj⟩ : {l : Fin m // l ≠ j})).attach,
                td.factor l.val.val (b ⟨l.val.val, fun h =>
                  (Finset.mem_erase.mp l.property).1 (Subtype.ext h)⟩) (β l.val)) := by
        intro a
        rw [joinIdx_ne k a b (Ne.symm hkj)]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨k, hkj⟩ :
          {l : Fin m // l ≠ j}))]
        simp only [joinIdx_self]
        have hprod_eq : ∏ l ∈ Finset.univ.erase (⟨k, hkj⟩ : {l : Fin m // l ≠ j}),
            td.factor l.val (joinIdx k a b l.val) (β l) =
            ∏ l ∈ (Finset.univ.erase (⟨k, hkj⟩ : {l : Fin m // l ≠ j})).attach,
              td.factor l.val.val (b ⟨l.val.val, fun h =>
                (Finset.mem_erase.mp l.property).1 (Subtype.ext h)⟩) (β l.val) := by
          rw [← Finset.prod_attach]
          exact Finset.prod_congr rfl fun l _ => by
            rw [joinIdx_ne k a b (fun h => (Finset.mem_erase.mp l.property).1 (Subtype.ext h))]
        rw [hprod_eq]; ring
      simp_rw [hpull, ← Finset.sum_mul]
      have hu0 : ∑ a : Fin (d k), u a * td.factor k a (β ⟨k, hkj⟩) = 0 := by
        have := congrFun hu (β ⟨k, hkj⟩)
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using this
      rw [hu0, zero_mul]
  -- Conclude using projSubspace_eq_iff!
  have hproj : projSubspace (tuckerTangentSubspace td) accel =
    accel - secondFundFormGauge td g g := by
    rw [projSubspace_eq_iff]
    refine ⟨htang_diff, fun Z hZ => ?_⟩
    have hsub : accel - (accel - secondFundFormGauge td g g) = secondFundFormGauge td g g := by abel
    rw [hsub]
    exact secondFundFormGauge_orth_tangent td g g hZ
  rw [hproj]; abel

/-! ### Canonical Curve-Independent Second Fundamental Form, Minimality, Ricci, and Curvature
Bounds -/

/-- Curve-independent geometric characterization: for EVERY smooth curve `γ` in `M_r` with
`γ 0 = T₀` and `γ'(0) = gaugeToTangent td g`, the normal projection of its acceleration equals
`secondFundFormGauge td g g`. -/
theorem smoothCurve_normal_second_deriv {r : Fin m → ℕ} (hm : 0 < m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r) (td : TuckerDecomp r T₀)
    {γ : ℝ → Tensor d} (hγ : IsSmoothCurveIn r T₀ γ)
    {g : TangentGauge td} (hg : gaugeToTangent td g = deriv γ 0) :
    projNormal r T₀ (deriv (deriv γ) 0) = secondFundFormGauge td g g := by
  have hpoly := polyCurve_isSmoothCurveIn hm hr hT₀ td g
  have hpoly_d : deriv (polyCurve td g) 0 = deriv γ 0 := by
    rw [(polyCurve_hasDerivAt td g).deriv, hg]
  have hdiff_tang : deriv (deriv γ) 0 -
    deriv (deriv (polyCurve td g)) 0 ∈ tuckerTangentSubspace td := by
    refine mem_tuckerTangentSubspace_of_normal_orth td _ fun j u hu w hw => ?_
    have hsub : modeUnfold j (deriv (deriv γ) 0 - deriv (deriv (polyCurve td g)) 0) =
        modeUnfold j (deriv (deriv γ) 0) - modeUnfold j (deriv (deriv (polyCurve td g)) 0) := rfl
    rw [hsub, Matrix.sub_mulVec, dotProduct_sub]
    have hEq := (smoothCurve_normal_factorization td hγ j u hu w hw).choose_spec.choose_spec.2.2
      (polyCurve td g) hpoly hpoly_d
    linarith
  have htang_eq := tangentSpace_eq_tuckerTangentSubspace hm hr hT₀ td
  have hproj_diff : projTangent r T₀ (deriv (deriv γ) 0 - deriv (deriv (polyCurve td g)) 0) =
      deriv (deriv γ) 0 - deriv (deriv (polyCurve td g)) 0 := by
    rw [projTangent, htang_eq]
    exact projSubspace_self _ hdiff_tang
  have hproj_sub : projNormal r T₀ (deriv (deriv γ) 0) -
      projNormal r T₀ (deriv (deriv (polyCurve td g)) 0) = 0 := by
    have hlin : projTangent r T₀ (deriv (deriv γ) 0) -
        projTangent r T₀ (deriv (deriv (polyCurve td g)) 0) =
        projTangent r T₀ (deriv (deriv γ) 0 - deriv (deriv (polyCurve td g)) 0) := by
      rw [projTangent, projTangent, projTangent, sub_eq_add_neg (deriv (deriv γ) 0),
        ← neg_one_smul ℝ (deriv (deriv (polyCurve td g)) 0), projSubspace_add, projSubspace_smul,
        neg_one_smul, ← sub_eq_add_neg]
    simp only [projNormal]
    have h1 : (deriv (deriv γ) 0 - projTangent r T₀ (deriv (deriv γ) 0)) -
        (deriv (deriv (polyCurve td g)) 0 - projTangent r T₀ (deriv (deriv (polyCurve td g)) 0)) =
        (deriv (deriv γ) 0 - deriv (deriv (polyCurve td g)) 0) -
        (projTangent r T₀ (deriv (deriv γ) 0) -
          projTangent r T₀ (deriv (deriv (polyCurve td g)) 0)) := by
      abel
    rw [h1, hlin, hproj_diff, sub_self]
  rw [sub_eq_zero.mp hproj_sub]
  exact polyCurve_normal_second_deriv hm hr hT₀ td g

/-- Canonical geometric second fundamental form `II_{T₀} : Tensor d → Tensor d → Tensor d`
defined intrinsically by polarizing the normal acceleration of smooth curves in `M_r`
(evaluated on the tangent projections `P_{T₀}(V), P_{T₀}(W)`). -/
noncomputable def secondFundForm (r : Fin m → ℕ) (T₀ : Tensor d) (V W : Tensor d) : Tensor d :=
  open Classical in
  if hT₀ : T₀ ∈ tuckerManifold r then
    let td := Classical.choice (exists_tuckerDecomp hT₀)
    let gv := Classical.choose (projSubspace_mem (tuckerTangentSubspace td) V)
    let gw := Classical.choose (projSubspace_mem (tuckerTangentSubspace td) W)
    secondFundFormGauge td gv gw
  else 0

lemma secondFundFormGauge_add_left {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (g₁ g₂ g₃ : TangentGauge td) :
    secondFundFormGauge td (g₁.add g₂) g₃ =
      secondFundFormGauge td g₁ g₃ + secondFundFormGauge td g₂ g₃ := by
  simp only [secondFundFormGauge]
  have h1 : ∑ j : Fin m, secondFundFormCorePart td (g₁.add g₂) g₃ j =
      (∑ j : Fin m, secondFundFormCorePart td g₁ g₃ j) +
      (∑ j : Fin m, secondFundFormCorePart td g₂ g₃ j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [secondFundFormCorePart, TangentGauge.add, modeUnfold_add, Matrix.mul_add,
      Matrix.add_mul]
    have hrearr : g₃.dFactor j * modeUnfold j g₁.dCore + g₃.dFactor j * modeUnfold j g₂.dCore +
        (g₁.dFactor j * modeUnfold j g₃.dCore + g₂.dFactor j * modeUnfold j g₃.dCore) =
        (g₃.dFactor j * modeUnfold j g₁.dCore + g₁.dFactor j * modeUnfold j g₃.dCore) +
        (g₃.dFactor j * modeUnfold j g₂.dCore + g₂.dFactor j * modeUnfold j g₃.dCore) := by abel
    rw [hrearr, projRowsKer_add, Matrix.add_mul]
    ext idx; simp [modeFold]
  have h2 : ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.erase j, secondFundFormFactorPart td (g₁.add g₂) g₃ j ℓ =
      (∑ j : Fin m, ∑ ℓ ∈ Finset.univ.erase j, secondFundFormFactorPart td g₁ g₃ j ℓ) +
      (∑ j : Fin m, ∑ ℓ ∈ Finset.univ.erase j, secondFundFormFactorPart td g₂ g₃ j ℓ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hℓj : ℓ ≠ j := (Finset.mem_erase.mp hℓ).1
    simp only [secondFundFormFactorPart, TangentGauge.add]
    rw [Function.update_comm hℓj.symm (g₁.dFactor j + g₂.dFactor j) (g₃.dFactor ℓ) td.factor,
      Function.update_comm hℓj.symm (g₁.dFactor j) (g₃.dFactor ℓ) td.factor,
      Function.update_comm hℓj.symm (g₂.dFactor j) (g₃.dFactor ℓ) td.factor]
    exact tuckerProd_update_add td.core (Function.update td.factor ℓ (g₃.dFactor ℓ)) j
      (g₁.dFactor j) (g₂.dFactor j)
  rw [h1, h2]; abel

lemma secondFundFormGauge_smul_left {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (c : ℝ) (g₁ g₂ : TangentGauge td) :
    secondFundFormGauge td (g₁.smul c) g₂ = c • secondFundFormGauge td g₁ g₂ := by
  simp only [secondFundFormGauge, smul_add, Finset.smul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [secondFundFormCorePart, TangentGauge.smul, modeUnfold_smul, Matrix.mul_smul,
      Matrix.smul_mul, ← smul_add, projRowsKer_smul]
    ext idx; simp [modeFold]
  · refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hℓj : ℓ ≠ j := (Finset.mem_erase.mp hℓ).1
    simp only [secondFundFormFactorPart, TangentGauge.smul]
    rw [Function.update_comm hℓj.symm (c • g₁.dFactor j) (g₂.dFactor ℓ) td.factor,
      Function.update_comm hℓj.symm (g₁.dFactor j) (g₂.dFactor ℓ) td.factor]
    exact tuckerProd_update_smul td.core (Function.update td.factor ℓ (g₂.dFactor ℓ)) j c
      (g₁.dFactor j)

/-- Gauge-independence of `secondFundForm`: for ANY Tucker decomposition `td` of `T₀ ∈ M_r` and
any gauges `g₁, g₂`, `secondFundForm r T₀ (gaugeToTangent td g₁) (gaugeToTangent td g₂)` equals
`secondFundFormGauge td g₁ g₂`. -/
theorem secondFundForm_eq_gauge {r : Fin m → ℕ} (hm : 0 < m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r) (td : TuckerDecomp r T₀)
    (g₁ g₂ : TangentGauge td) :
    secondFundForm r T₀ (gaugeToTangent td g₁) (gaugeToTangent td g₂) =
      secondFundFormGauge td g₁ g₂ := by
  -- First prove the diagonal case g₁ = g₂ using curve-independence!
  have hdiag : ∀ g : TangentGauge td,
      secondFundForm r T₀ (gaugeToTangent td g) (gaugeToTangent td g) =
        secondFundFormGauge td g g := by
    intro g
    simp only [secondFundForm, dite_eq_left hT₀]
    set td₀ := Classical.choice (exists_tuckerDecomp hT₀)
    have hmem_td : gaugeToTangent td g ∈ tuckerTangentSubspace td := ⟨g, rfl⟩
    have hmem_td₀ : gaugeToTangent td g ∈ tuckerTangentSubspace td₀ := by
      rw [← tangentSpace_eq_tuckerTangentSubspace hm hr hT₀ td₀,
          tangentSpace_eq_tuckerTangentSubspace hm hr hT₀ td]
      exact hmem_td
    have hproj_eq : projSubspace (tuckerTangentSubspace td₀) (gaugeToTangent td g) =
        gaugeToTangent td g := projSubspace_self _ hmem_td₀
    set g₀ := Classical.choose (projSubspace_mem (tuckerTangentSubspace td₀) (gaugeToTangent td g))
    have hg₀ : gaugeToTangent td₀ g₀ = gaugeToTangent td g := by
      have h :=
        Classical.choose_spec (projSubspace_mem (tuckerTangentSubspace td₀) (gaugeToTangent td g))
      exact h.trans hproj_eq
    have hpoly := polyCurve_isSmoothCurveIn hm hr hT₀ td g
    have hderiv : deriv (polyCurve td g) 0 = gaugeToTangent td g :=
      (polyCurve_hasDerivAt td g).deriv
    have h1 := smoothCurve_normal_second_deriv hm hr hT₀ td₀ hpoly (hg₀.trans hderiv.symm)
    have h2 := polyCurve_normal_second_deriv hm hr hT₀ td g
    exact h1.symm.trans h2
  -- Now polarize using symmetry and bilinearity of secondFundFormGauge!
  have hpol_gauge : ∀ {td' : TuckerDecomp r T₀} (a b : TangentGauge td'),
      (4 : ℝ) • secondFundFormGauge td' a b =
        secondFundFormGauge td' (a.add b) (a.add b) -
        secondFundFormGauge td' (a.sub b) (a.sub b) := by
    intro td' a b
    have hsub_eq : a.sub b = a.add (b.smul (-1)) := by
      cases a; cases b
      simp [TangentGauge.sub, TangentGauge.add, TangentGauge.smul, sub_eq_add_neg]
    rw [hsub_eq]
    have hadd_right : ∀ u v w : TangentGauge td',
        secondFundFormGauge td' u (v.add w) =
          secondFundFormGauge td' u v + secondFundFormGauge td' u w := fun u v w => by
      rw [secondFundFormGauge_symm, secondFundFormGauge_add_left,
        secondFundFormGauge_symm td' v u, secondFundFormGauge_symm td' w u]
    have hsmul_right : ∀ (c : ℝ) (u v : TangentGauge td'),
        secondFundFormGauge td' u (v.smul c) = c • secondFundFormGauge td' u v := fun c u v => by
      rw [secondFundFormGauge_symm, secondFundFormGauge_smul_left, secondFundFormGauge_symm]
    rw [secondFundFormGauge_add_left, hadd_right, hadd_right,
      secondFundFormGauge_add_left, hadd_right, hadd_right,
      secondFundFormGauge_smul_left, hsmul_right, hsmul_right, secondFundFormGauge_smul_left,
      secondFundFormGauge_symm td' b a]
    ext idx; simp; ring
  have hpol_rhs := hpol_gauge g₁ g₂
  have hpol_lhs : (4 : ℝ) • secondFundForm r T₀ (gaugeToTangent td g₁) (gaugeToTangent td g₂) =
      secondFundForm r T₀ (gaugeToTangent td (g₁.add g₂)) (gaugeToTangent td (g₁.add g₂)) -
      secondFundForm r T₀ (gaugeToTangent td (g₁.sub g₂)) (gaugeToTangent td (g₁.sub g₂)) := by
    simp only [secondFundForm, dite_eq_left hT₀]
    set td₀ := Classical.choice (exists_tuckerDecomp hT₀)
    have hmem : ∀ g : TangentGauge td, gaugeToTangent td g ∈ tuckerTangentSubspace td₀ :=
      fun g => by
      rw [← tangentSpace_eq_tuckerTangentSubspace hm hr hT₀ td₀,
          tangentSpace_eq_tuckerTangentSubspace hm hr hT₀ td]
      exact ⟨g, rfl⟩
    let chooseG (g : TangentGauge td) : TangentGauge td₀ :=
      Classical.choose (projSubspace_mem (tuckerTangentSubspace td₀) (gaugeToTangent td g))
    have hchooseG : ∀ g : TangentGauge td, gaugeToTangent td₀ (chooseG g) = gaugeToTangent td g :=
      fun g =>
      (Classical.choose_spec
        (projSubspace_mem (tuckerTangentSubspace td₀) (gaugeToTangent td g))).trans
        (projSubspace_self _ (hmem g))
    have hgauge_ext : ∀ {a b : TangentGauge td₀},
        a.dCore = b.dCore → (∀ j, a.dFactor j = b.dFactor j) → a = b := by
      rintro ⟨c₁, f₁, _⟩ ⟨c₂, f₂, _⟩ hc hf
      simp only [TangentGauge.mk.injEq]
      exact ⟨hc, funext hf⟩
    have hadd_g : chooseG (g₁.add g₂) = (chooseG g₁).add (chooseG g₂) := by
      have heq : gaugeToTangent td₀ (chooseG (g₁.add g₂)) =
          gaugeToTangent td₀ ((chooseG g₁).add (chooseG g₂)) := by
        rw [hchooseG (g₁.add g₂), gaugeToTangent_add td₀, gaugeToTangent_add td,
          hchooseG g₁, hchooseG g₂]
      have hinj := gaugeToTangent_injective hm hr hT₀ td₀ heq
      exact hgauge_ext hinj.1 hinj.2
    have hsub_g : chooseG (g₁.sub g₂) = (chooseG g₁).sub (chooseG g₂) := by
      have heq : gaugeToTangent td₀ (chooseG (g₁.sub g₂)) =
          gaugeToTangent td₀ ((chooseG g₁).sub (chooseG g₂)) := by
        rw [hchooseG (g₁.sub g₂), gaugeToTangent_sub td₀, gaugeToTangent_sub td,
          hchooseG g₁, hchooseG g₂]
      have hinj := gaugeToTangent_injective hm hr hT₀ td₀ heq
      exact hgauge_ext hinj.1 hinj.2
    change (4 : ℝ) • secondFundFormGauge td₀ (chooseG g₁) (chooseG g₂) =
      secondFundFormGauge td₀ (chooseG (g₁.add g₂)) (chooseG (g₁.add g₂)) -
      secondFundFormGauge td₀ (chooseG (g₁.sub g₂)) (chooseG (g₁.sub g₂))
    rw [hadd_g, hsub_g]
    exact hpol_gauge (chooseG g₁) (chooseG g₂)
  rw [hdiag (g₁.add g₂), hdiag (g₁.sub g₂), ← hpol_rhs] at hpol_lhs
  ext idx
  have hpt := congrFun hpol_lhs idx
  simp only [Pi.smul_apply, smul_eq_mul] at hpt
  linarith

theorem secondFundForm_symm {r : Fin m → ℕ} (T₀ : Tensor d) (V W : Tensor d) :
    secondFundForm r T₀ V W = secondFundForm r T₀ W V := by
  by_cases hT₀ : T₀ ∈ tuckerManifold r
  · simp only [secondFundForm, dite_eq_left hT₀]
    exact secondFundFormGauge_symm _ _ _
  · simp [secondFundForm, dite_eq_right hT₀]

theorem secondFundForm_orth_tangent {r : Fin m → ℕ} (hm : 0 < m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r) (V W : Tensor d)
    {Z : Tensor d} (hZ : Z ∈ tangentSpace r T₀) :
    frobInner (secondFundForm r T₀ V W) Z = 0 := by
  simp only [secondFundForm, dite_eq_left hT₀]
  set td₀ := Classical.choice (exists_tuckerDecomp hT₀)
  rw [tangentSpace_eq_tuckerTangentSubspace hm hr hT₀ td₀] at hZ
  exact secondFundFormGauge_orth_tangent td₀ _ _ hZ

theorem secondFundForm_eq_normal_accel {r : Fin m → ℕ} (hm : 0 < m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r)
    {γ : ℝ → Tensor d} (hγ : IsSmoothCurveIn r T₀ γ) :
    projNormal r T₀ (deriv (deriv γ) 0) = secondFundForm r T₀ (deriv γ 0) (deriv γ 0) := by
  obtain ⟨td⟩ := exists_tuckerDecomp hT₀
  have hv_mem : deriv γ 0 ∈ tuckerTangentSubspace td := by
    rw [← tangentSpace_eq_tuckerTangentSubspace hm hr hT₀ td,
      mem_tangentSpace_iff_geometric hm hr hT₀]
    exact ⟨γ, hγ, (hγ.1.differentiable (by simp) 0).hasDerivAt⟩
  rcases hv_mem with ⟨g, hg⟩
  rw [smoothCurve_normal_second_deriv hm hr hT₀ td hγ hg, ← hg,
    secondFundForm_eq_gauge hm hr hT₀ td g g]

lemma secondFundForm_add_left {r : Fin m → ℕ} (hm : 0 < m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r)
    {V₁ V₂ W : Tensor d} (hV₁ : V₁ ∈ tangentSpace r T₀) (hV₂ : V₂ ∈ tangentSpace r T₀)
    (hW : W ∈ tangentSpace r T₀) :
    secondFundForm r T₀ (V₁ + V₂) W = secondFundForm r T₀ V₁ W + secondFundForm r T₀ V₂ W := by
  obtain ⟨td⟩ := exists_tuckerDecomp hT₀
  rw [tangentSpace_eq_tuckerTangentSubspace hm hr hT₀ td] at hV₁ hV₂ hW
  rcases hV₁ with ⟨g₁, rfl⟩; rcases hV₂ with ⟨g₂, rfl⟩; rcases hW with ⟨gW, rfl⟩
  rw [← gaugeToTangent_add, secondFundForm_eq_gauge hm hr hT₀ td,
    secondFundForm_eq_gauge hm hr hT₀ td, secondFundForm_eq_gauge hm hr hT₀ td,
    secondFundFormGauge_add_left]

lemma secondFundForm_smul_left {r : Fin m → ℕ} (hm : 0 < m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r) (c : ℝ)
    {V W : Tensor d} (hV : V ∈ tangentSpace r T₀) (hW : W ∈ tangentSpace r T₀) :
    secondFundForm r T₀ (c • V) W = c • secondFundForm r T₀ V W := by
  obtain ⟨td⟩ := exists_tuckerDecomp hT₀
  rw [tangentSpace_eq_tuckerTangentSubspace hm hr hT₀ td] at hV hW
  rcases hV with ⟨gV, rfl⟩; rcases hW with ⟨gW, rfl⟩
  rw [← gaugeToTangent_smul, secondFundForm_eq_gauge hm hr hT₀ td,
    secondFundForm_eq_gauge hm hr hT₀ td, secondFundFormGauge_smul_left]

lemma secondFundForm_add_right {r : Fin m → ℕ} (hm : 0 < m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r)
    {V W₁ W₂ : Tensor d} (hV : V ∈ tangentSpace r T₀) (hW₁ : W₁ ∈ tangentSpace r T₀)
    (hW₂ : W₂ ∈ tangentSpace r T₀) :
    secondFundForm r T₀ V (W₁ + W₂) = secondFundForm r T₀ V W₁ + secondFundForm r T₀ V W₂ := by
  rw [secondFundForm_symm, secondFundForm_add_left hm hr hT₀ hW₁ hW₂ hV,
    secondFundForm_symm T₀ W₁ V, secondFundForm_symm T₀ W₂ V]

lemma secondFundForm_smul_right {r : Fin m → ℕ} (hm : 0 < m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r) (c : ℝ)
    {V W : Tensor d} (hV : V ∈ tangentSpace r T₀) (hW : W ∈ tangentSpace r T₀) :
    secondFundForm r T₀ V (c • W) = c • secondFundForm r T₀ V W := by
  rw [secondFundForm_symm, secondFundForm_smul_left hm hr hT₀ c hW hV, secondFundForm_symm]

lemma secondFundForm_sum_left {r : Fin m → ℕ} (hm : 0 < m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r) {ι : Type*} (s : Finset ι)
    (f : ι → Tensor d) (hf : ∀ i ∈ s, f i ∈ tangentSpace r T₀)
    {W : Tensor d} (hW : W ∈ tangentSpace r T₀) :
    secondFundForm r T₀ (∑ i ∈ s, f i) W = ∑ i ∈ s, secondFundForm r T₀ (f i) W := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      have h0 : secondFundForm r T₀ ((0 : ℝ) • W) W = (0 : ℝ) • secondFundForm r T₀ W W :=
        secondFundForm_smul_left hm hr hT₀ 0 hW hW
      simpa using h0
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        secondFundForm_add_left hm hr hT₀ (hf a (Finset.mem_insert_self a s))
          (Submodule.sum_mem _ fun i hi => hf i (Finset.mem_insert_of_mem hi)) hW,
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma secondFundForm_sum_right {r : Fin m → ℕ} (hm : 0 < m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r) {ι : Type*} (s : Finset ι)
    {V : Tensor d} (hV : V ∈ tangentSpace r T₀)
    (f : ι → Tensor d) (hf : ∀ i ∈ s, f i ∈ tangentSpace r T₀) :
    secondFundForm r T₀ V (∑ i ∈ s, f i) = ∑ i ∈ s, secondFundForm r T₀ V (f i) := by
  rw [secondFundForm_symm, secondFundForm_sum_left hm hr hT₀ s f hf hV]
  exact Finset.sum_congr rfl fun i _ => secondFundForm_symm T₀ (f i) V

/-- **Universal Minimality of Fixed-Rank Tucker Manifolds `M_r`:**
For every orthonormal basis `{e_a}` of `T_{T₀} M_r`, the mean curvature vector vanishes:
`H_{T₀} := ∑_a II_{T₀}(e_a, e_a) = 0`. -/
theorem tuckerManifold_minimal {r : Fin m → ℕ} (hm : 0 < m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r) {k : ℕ}
    (e : Fin k → Tensor d) (he_mem : ∀ a, e a ∈ tangentSpace r T₀)
    (he_orth : ∀ a b, frobInner (e a) (e b) = if a = b then 1 else 0)
    (he_span : Submodule.span ℝ (Set.range e) = tangentSpace r T₀) :
    ∑ a : Fin k, secondFundForm r T₀ (e a) (e a) = 0 := by
  obtain ⟨td⟩ := exists_tuckerDecomp hT₀
  -- Build an adapted orthonormal basis on the orthogonal blocks E_∅ and T^(j) (j : Fin m)
  let S0 : Submodule ℝ (Tensor d) :=
    { carrier := { V | ∃ dC : Tensor r, tuckerProd dC td.factor = V }
      add_mem' := by rintro _ _ ⟨C₁, rfl⟩ ⟨C₂, rfl⟩; exact ⟨C₁ + C₂, tuckerProd_add_core _ _ _⟩
      zero_mem' := ⟨0, tuckerProd_zero_core _⟩
      smul_mem' := by rintro c _ ⟨C₁, rfl⟩; exact ⟨c • C₁, tuckerProd_smul_core _ _ _⟩ }
  let Sj (j : Fin m) : Submodule ℝ (Tensor d) :=
    { carrier := { V | ∃ dUj : Matrix (Fin (d j)) (Fin (r j)) ℝ,
        (td.factor j)ᵀ * dUj = 0 ∧ tuckerProd td.core (Function.update td.factor j dUj) = V }
      add_mem' := by
        rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
        exact ⟨A + B, by rw [Matrix.mul_add, hA, hB, add_zero], tuckerProd_update_add _ _ _ _ _⟩
      zero_mem' := ⟨0, by simp, tuckerProd_update_zero _ _ _⟩
      smul_mem' := by
        rintro c _ ⟨A, hA, rfl⟩
        exact ⟨c • A, by rw [Matrix.mul_smul, hA, smul_zero], tuckerProd_update_smul _ _ _ _ _⟩ }
  obtain ⟨f0, hf0_mem, hf0_orth, hf0_span⟩ := exists_orthonormalBasis_submodule S0
  have hSj_basis : ∀ j : Fin m, ∃ fj : Fin (Module.finrank ℝ (Sj j)) → Tensor d,
      (∀ i, fj i ∈ Sj j) ∧ (∀ i₁ i₂, frobInner (fj i₁) (fj i₂) = if i₁ = i₂ then 1 else 0) ∧
      Submodule.span ℝ (Set.range fj) = Sj j :=
    fun j => exists_orthonormalBasis_submodule (Sj j)
  choose fj hfj_mem hfj_orth hfj_span using hSj_basis
  -- Index set for the adapted orthonormal basis: Fin (finrank S0) ⊕ Σ j, Fin (finrank (Sj j))
  let ι := Fin (Module.finrank ℝ S0) ⊕ Σ j : Fin m, Fin (Module.finrank ℝ (Sj j))
  let f : ι → Tensor d := Sum.elim f0 (fun p => fj p.1 p.2)
  have hf_mem : ∀ b : ι, f b ∈ tangentSpace r T₀ := by
    rw [tangentSpace_eq_tuckerTangentSubspace hm hr hT₀ td]
    rintro (i | ⟨j, i⟩)
    · rcases hf0_mem i with ⟨dC, hdC⟩
      refine ⟨⟨dC, fun _ => 0, fun _ => by simp⟩, ?_⟩
      simp [gaugeToTangent, tuckerProd_update_zero, f, hdC]
    · rcases hfj_mem j i with ⟨dUj, hdUj, heq⟩
      refine ⟨⟨0, Function.update (fun _ => 0) j dUj, fun l => ?_⟩, ?_⟩
      · by_cases hlj : l = j
        · subst hlj; simpa using hdUj
        · simp [Function.update_of_ne hlj]
      · simp only [gaugeToTangent, tuckerProd_zero_core, zero_add, f, Sum.elim_inr]
        rw [Finset.sum_eq_single j]
        · simpa using heq
        · intro l _ hlj; simp [Function.update_of_ne hlj, tuckerProd_update_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
  have hf_orth : ∀ b₁ b₂ : ι, frobInner (f b₁) (f b₂) = if b₁ = b₂ then 1 else 0 := by
    rintro (i₁ | ⟨j₁, i₁⟩) (i₂ | ⟨j₂, i₂⟩)
    · have hinj : (Sum.inl i₁ : ι) = Sum.inl i₂ ↔ i₁ = i₂ := by simp
      simpa [f, frobInner_eq_dotProduct, hinj] using hf0_orth i₁ i₂
    · rcases hf0_mem i₁ with ⟨dC, hdC⟩
      rcases hfj_mem j₂ i₂ with ⟨dU, hdU, heq⟩
      simp only [f, Sum.elim_inl, Sum.elim_inr, ← hdC, ← heq, reduceCtorEq, ↓reduceIte]
      exact frobInner_gaugeToTangent_orth_core_factor td dC j₂ dU hdU
    · rcases hf0_mem i₂ with ⟨dC, hdC⟩
      rcases hfj_mem j₁ i₁ with ⟨dU, hdU, heq⟩
      simp only [f, Sum.elim_inl, Sum.elim_inr, ← hdC, ← heq, reduceCtorEq, ↓reduceIte]
      rw [frobInner_comm]
      exact frobInner_gaugeToTangent_orth_core_factor td dC j₁ dU hdU
    · by_cases hj : j₁ = j₂
      · subst hj
        have hinj : (Sum.inr ⟨j₁, i₁⟩ : ι) = Sum.inr ⟨j₁, i₂⟩ ↔ i₁ = i₂ := by
          simp [Sum.inr.injEq]
        simpa [f, hinj] using hfj_orth j₁ i₁ i₂
      · rcases hfj_mem j₁ i₁ with ⟨dU₁, hdU₁, heq₁⟩
        rcases hfj_mem j₂ i₂ with ⟨dU₂, hdU₂, heq₂⟩
        have hne : (Sum.inr ⟨j₁, i₁⟩ : ι) ≠ Sum.inr ⟨j₂, i₂⟩ := fun h =>
          hj (congrArg Sigma.fst (Sum.inr.inj h))
        simp only [f, Sum.elim_inr, ← heq₁, ← heq₂, hne, ↓reduceIte]
        exact frobInner_gaugeToTangent_orth_factors td hj dU₁ dU₂ hdU₁
  -- Every V ∈ tangentSpace r T₀ expands in BOTH bases e and f!
  have hexp_e : ∀ V ∈ tangentSpace r T₀, V = ∑ a : Fin k, frobInner V (e a) • e a := by
    intro V hV
    have hproj : projSubspace (tangentSpace r T₀) V = ∑ a : Fin k, frobInner V (e a) • e a := by
      rw [projSubspace_eq_iff]
      refine ⟨Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (he_mem a), fun Z hZ => ?_⟩
      rw [← he_span] at hZ
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hZ
      · rintro _ ⟨b, rfl⟩
        rw [frobInner_sub_left, frobInner_sum_left]
        have hs : ∑ a : Fin k, frobInner (frobInner V (e a) • e a) (e b) = frobInner V (e b) := by
          simp_rw [frobInner_smul_left, he_orth]
          rw [Finset.sum_eq_single b]
          · simp
          · intro a _ hab; simp [hab]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        linarith
      · exact frobInner_zero_right _
      · intro x y _ _ hx hy; rw [frobInner_add_right, hx, hy, add_zero]
      · intro c x _ hx; rw [frobInner_smul_right, hx, mul_zero]
    rw [projSubspace_self (tangentSpace r T₀) hV] at hproj
    exact hproj
  have hf_span : Submodule.span ℝ (Set.range f) = tangentSpace r T₀ := by
    refine le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨b, rfl⟩; exact hf_mem b)) ?_
    rw [tangentSpace_eq_tuckerTangentSubspace hm hr hT₀ td]
    rintro _ ⟨g, rfl⟩
    rw [gaugeToTangent]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun j _ => ?_)
    · have h0 : tuckerProd g.dCore td.factor ∈ S0 := ⟨g.dCore, rfl⟩
      rw [← hf0_span] at h0
      exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩) h0
    · have hj : tuckerProd td.core (Function.update td.factor j (g.dFactor j)) ∈ Sj j :=
        ⟨g.dFactor j, g.orth j, rfl⟩
      rw [← hfj_span j] at hj
      exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inr ⟨j, i⟩, rfl⟩) hj
  have hexp_f : ∀ V ∈ tangentSpace r T₀, V = ∑ b : ι, frobInner V (f b) • f b := by
    intro V hV
    have hproj : projSubspace (tangentSpace r T₀) V = ∑ b : ι, frobInner V (f b) • f b := by
      rw [projSubspace_eq_iff]
      refine ⟨Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hf_mem b), fun Z hZ => ?_⟩
      rw [← hf_span] at hZ
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hZ
      · rintro _ ⟨b₀, rfl⟩
        rw [frobInner_sub_left, frobInner_sum_left]
        have hs : ∑ b : ι, frobInner (frobInner V (f b) • f b) (f b₀) = frobInner V (f b₀) := by
          simp_rw [frobInner_smul_left, hf_orth]
          rw [Finset.sum_eq_single b₀]
          · simp
          · intro b _ hbb₀; simp [hbb₀]
          · intro hb₀; exact absurd (Finset.mem_univ b₀) hb₀
        linarith
      · exact frobInner_zero_right _
      · intro x y _ _ hx hy; rw [frobInner_add_right, hx, hy, add_zero]
      · intro c x _ hx; rw [frobInner_smul_right, hx, mul_zero]
    rw [projSubspace_self (tangentSpace r T₀) hV] at hproj
    exact hproj
  -- Basis-invariance of trace: ∑ a, II(e a, e a) = ∑ b, II(f b, f b)
  have htrace_eq : ∑ a : Fin k, secondFundForm r T₀ (e a) (e a) =
      ∑ b : ι, secondFundForm r T₀ (f b) (f b) := by
    have hstep1 : ∀ a : Fin k, secondFundForm r T₀ (e a) (e a) =
        ∑ b₁ : ι, ∑ b₂ : ι, (frobInner (e a) (f b₁) * frobInner (e a) (f b₂)) •
          secondFundForm r T₀ (f b₁) (f b₂) := by
      intro a
      conv_lhs => rw [hexp_f (e a) (he_mem a)]
      rw [secondFundForm_sum_left hm hr hT₀ Finset.univ _
        (fun b _ => Submodule.smul_mem _ _ (hf_mem b))
        (Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hf_mem b))]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [secondFundForm_sum_right hm hr hT₀ Finset.univ
        (Submodule.smul_mem _ _ (hf_mem b₁)) _ (fun b _ => Submodule.smul_mem _ _ (hf_mem b))]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      rw [secondFundForm_smul_left hm hr hT₀ _ (hf_mem b₁) (Submodule.smul_mem _ _ (hf_mem b₂)),
        secondFundForm_smul_right hm hr hT₀ _ (hf_mem b₁) (hf_mem b₂), smul_smul]
    simp_rw [hstep1]
    rw [Finset.sum_comm]
    have hswap : ∀ b₁ : ι, ∑ a : Fin k, ∑ b₂ : ι,
        (frobInner (e a) (f b₁) * frobInner (e a) (f b₂)) • secondFundForm r T₀ (f b₁) (f b₂) =
        ∑ b₂ : ι, (∑ a : Fin k, frobInner (e a) (f b₁) * frobInner (e a) (f b₂)) •
          secondFundForm r T₀ (f b₁) (f b₂) := by
      intro b₁; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      rw [Finset.sum_smul]
    simp_rw [hswap]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    have horth_sum : ∀ b₂ : ι, ∑ a : Fin k, frobInner (e a) (f b₁) * frobInner (e a) (f b₂) =
        if b₁ = b₂ then 1 else 0 := by
      intro b₂
      have h1 : frobInner (f b₁) (f b₂) =
          ∑ a : Fin k, frobInner (e a) (f b₁) * frobInner (e a) (f b₂) := by
        conv_lhs => rw [hexp_e (f b₁) (hf_mem b₁)]
        rw [frobInner_sum_left]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [frobInner_smul_left, frobInner_comm (f b₁) (e a)]
      rw [← h1, hf_orth b₁ b₂]
    simp_rw [horth_sum]
    rw [Finset.sum_eq_single b₁]
    · simp
    · intro b₂ _ hb₂; simp [hb₂.symm]
    · intro hb₁; exact absurd (Finset.mem_univ b₁) hb₁
  rw [htrace_eq]
  -- Every single adapted basis vector f b lies in a totally asymptotic block (II(f b, f b) = 0)!
  refine Finset.sum_eq_zero fun b _ => ?_
  have hmodeFold0 : ∀ l : Fin m, modeFold l (0 : Matrix (Fin (d l)) (ModeComplIdx d l) ℝ) = 0 :=
    fun l => by
    ext idx; rfl
  rcases b with i | ⟨j, i⟩
  · rcases hf0_mem i with ⟨dC, hdC⟩
    let g0 : TangentGauge td := ⟨dC, fun _ => 0, fun _ => by simp⟩
    have hg0 : gaugeToTangent td g0 = f (Sum.inl i) := by
      simp [gaugeToTangent, g0, tuckerProd_update_zero, f, hdC]
    rw [← hg0, secondFundForm_eq_gauge hm hr hT₀ td g0 g0]
    simp [secondFundFormGauge, secondFundFormCorePart, secondFundFormFactorPart, g0,
      projRowsKer_zero, hmodeFold0, tuckerProd_update_zero]
  · rcases hfj_mem j i with ⟨dUj, hdUj, heq⟩
    let gj : TangentGauge td := ⟨0, Function.update (fun _ => 0) j dUj, fun l => by
      by_cases hlj : l = j
      · subst hlj; simpa using hdUj
      · simp [Function.update_of_ne hlj]⟩
    have hgj : gaugeToTangent td gj = f (Sum.inr ⟨j, i⟩) := by
      simp only [gaugeToTangent, gj, tuckerProd_zero_core, zero_add, f, Sum.elim_inr]
      rw [Finset.sum_eq_single j]
      · simpa using heq
      · intro l _ hlj; simp [Function.update_of_ne hlj, tuckerProd_update_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [← hgj, secondFundForm_eq_gauge hm hr hT₀ td gj gj]
    have hcore0 : ∀ l : Fin m, secondFundFormCorePart td gj gj l = 0 := fun l => by
      have h0 : modeUnfold l gj.dCore = 0 := rfl
      simp [secondFundFormCorePart, h0, projRowsKer_zero, hmodeFold0]
    have hfac0 : ∀ l : Fin m, ∀ k ∈ Finset.univ.erase l,
      secondFundFormFactorPart td gj gj l k = 0 := by
      intro l k hk
      have hkl : k ≠ l := (Finset.mem_erase.mp hk).1
      simp only [secondFundFormFactorPart, gj]
      by_cases hlj : l = j
      · subst hlj
        rw [Function.update_of_ne hkl]
        exact tuckerProd_update_zero _ _ k
      · rw [Function.update_of_ne hlj, Function.update_comm hkl.symm]
        exact tuckerProd_update_zero _ _ l
    simp only [secondFundFormGauge, Finset.sum_eq_zero fun l _ => hcore0 l, zero_add]
    exact Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun k hk => hfac0 l k hk

/-- Gauss-equation Riemann curvature 4-tensor on the embedded submanifold `M_r ⊂ ℝ^{d*}`:
`⟨R(X, Y) Z, W⟩ = ⟨II(X, W), II(Y, Z)⟩ - ⟨II(X, Z), II(Y, W)⟩`. -/
noncomputable def riemannCurvature (r : Fin m → ℕ) (T₀ : Tensor d) (X Y Z W : Tensor d) : ℝ :=
  frobInner (secondFundForm r T₀ X W) (secondFundForm r T₀ Y Z) -
  frobInner (secondFundForm r T₀ X Z) (secondFundForm r T₀ Y W)

/-- Sectional curvature `K_{T₀}(V, W) = ⟨II(V, V), II(W, W)⟩ - ‖II(V, W)‖_F²` for orthonormal
tangent vectors `V, W ∈ T_{T₀} M_r`. -/
noncomputable def sectionalCurvature (r : Fin m → ℕ) (T₀ : Tensor d) (V W : Tensor d) : ℝ :=
  frobInner (secondFundForm r T₀ V V) (secondFundForm r T₀ W W) -
  frobNormSq (secondFundForm r T₀ V W)

/-- Ricci curvature `Ric_{T₀}(V, V) = ∑_a (⟨II(V, V), II(e_a, e_a)⟩ - ‖II(V, e_a)‖_F²)`. -/
noncomputable def ricciCurvature (r : Fin m → ℕ) (T₀ : Tensor d) {k : ℕ}
    (e : Fin k → Tensor d) (V : Tensor d) : ℝ :=
  ∑ a : Fin k, (frobInner (secondFundForm r T₀ V V) (secondFundForm r T₀ (e a) (e a)) -
    frobNormSq (secondFundForm r T₀ V (e a)))

/-- **Universal Non-Positive Ricci Curvature on Every Tucker Manifold `M_r`**
(even though sectional curvature takes strictly positive values for general rank `r ≥ 2`). -/
theorem tuckerManifold_ricci_nonpos {r : Fin m → ℕ} (hm : 0 < m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r) {k : ℕ}
    (e : Fin k → Tensor d) (he_mem : ∀ a, e a ∈ tangentSpace r T₀)
    (he_orth : ∀ a b, frobInner (e a) (e b) = if a = b then 1 else 0)
    (he_span : Submodule.span ℝ (Set.range e) = tangentSpace r T₀) (V : Tensor d) :
    ricciCurvature r T₀ e V ≤ 0 := by
  rw [ricciCurvature, Finset.sum_sub_distrib, ← frobInner_sum_right,
    tuckerManifold_minimal hm hr hT₀ e he_mem he_orth he_span, frobInner_zero_right, zero_sub]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun a _ => frobNormSq_nonneg _)

/-! ### Universal Dimension- and Rank-Free Curvature Envelope & Rank-1 Recovery -/

/-- Sharp elementary quadratic-form inequality on `Fin (m + 1)`:
`∑_{p < q} (x_p y_q + x_q y_p)² ≤ (2m / (m + 1)) ‖x‖² ‖y‖²` for `m ≥ 1`. -/
lemma sum_pair_sym_sq_le (m : ℕ) (hm : 1 ≤ m) (x y : Fin (m + 1) → ℝ) :
    ∑ p : Fin (m + 1), ∑ q ∈ Finset.univ.filter (fun q => p < q), (x p * y q + x q * y p) ^ 2 ≤
      (2 * (m : ℝ) / ((m : ℝ) + 1)) * (∑ p, x p ^ 2) * (∑ p, y p ^ 2) := by
  -- Express twice the upper-triangular sum as ∑_p ∑_q (x_p y_q + x_q y_p)² - ∑_p (2 x_p y_p)²
  have h2 : 2 * ∑ p : Fin (m + 1), ∑ q ∈ Finset.univ.filter (fun q => p < q),
      (x p * y q + x q * y p) ^ 2 =
      2 * ((∑ p, x p ^ 2) * (∑ q, y q ^ 2) + (∑ p, x p * y p) ^ 2 - 2 * ∑ p, (x p * y p) ^ 2) := by
    have hfull : ∑ p : Fin (m + 1), ∑ q : Fin (m + 1), (x p * y q + x q * y p) ^ 2 =
        2 * (∑ p, x p ^ 2) * (∑ q, y q ^ 2) + 2 * (∑ p, x p * y p) ^ 2 := by
      have hexp : ∀ p q, (x p * y q + x q * y p) ^ 2 =
          x p ^ 2 * y q ^ 2 + x q ^ 2 * y p ^ 2 + 2 * ((x p * y p) * (x q * y q)) :=
            fun p q => by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    have hsplit : ∑ p : Fin (m + 1), ∑ q : Fin (m + 1), (x p * y q + x q * y p) ^ 2 =
        (∑ p : Fin (m + 1), (2 * (x p * y p)) ^ 2) +
        2 * ∑ p : Fin (m + 1), ∑ q ∈ Finset.univ.filter (fun q => p < q),
          (x p * y q + x q * y p) ^ 2 := by
      -- Partition univ × univ into diagonal, p < q, and q < p
      have hpart : ∀ p : Fin (m + 1), ∑ q : Fin (m + 1), (x p * y q + x q * y p) ^ 2 =
          (2 * (x p * y p)) ^ 2 +
          (∑ q ∈ Finset.univ.filter (fun q => p < q), (x p * y q + x q * y p) ^ 2) +
          (∑ q ∈ Finset.univ.filter (fun q => q < p), (x p * y q + x q * y p) ^ 2) := by
        intro p
        have hdisj1 :
          Disjoint ({p} : Finset (Fin (m + 1))) (Finset.univ.filter (fun q => p < q)) := by
          simp
        have hdisj2 : Disjoint ({p} ∪ Finset.univ.filter (fun q => p < q))
            (Finset.univ.filter (fun q => q < p)) := by
          rw [Finset.disjoint_left]
          intro q hq1 hq2
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
            true_and] at hq1 hq2
          rcases hq1 with rfl | hlt
          · exact lt_irrefl _ hq2
          · exact lt_asymm hlt hq2
        have hunion : ({p} ∪ Finset.univ.filter (fun q => p < q)) ∪
            Finset.univ.filter (fun q => q < p) = Finset.univ := by
          ext q; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
            Finset.mem_univ, true_and, iff_true]
          rcases lt_trichotomy q p with h | rfl | h
          · exact Or.inr h
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr h)
        conv_lhs => rw [← hunion]
        rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
        congr 2; ring
      simp_rw [hpart, Finset.sum_add_distrib]
      have hsym : ∑ p : Fin (m + 1), ∑ q ∈ Finset.univ.filter (fun q => q < p),
          (x p * y q + x q * y p) ^ 2 =
          ∑ p : Fin (m + 1), ∑ q ∈ Finset.univ.filter (fun q => p < q),
          (x p * y q + x q * y p) ^ 2 := by
        calc ∑ p : Fin (m + 1), ∑ q ∈ Finset.univ.filter (fun q => q < p),
          (x p * y q + x q * y p) ^ 2
            = ∑ p : Fin (m + 1), ∑ q : Fin (m + 1),
              if q < p then (x p * y q + x q * y p) ^ 2 else 0 :=
              Finset.sum_congr rfl fun p _ => Finset.sum_filter _ _
          _ = ∑ q : Fin (m + 1), ∑ p : Fin (m + 1),
            if q < p then (x q * y p + x p * y q) ^ 2 else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
              split_ifs <;> ring
          _ = ∑ q : Fin (m + 1), ∑ p ∈ Finset.univ.filter (fun p => q < p),
            (x q * y p + x p * y q) ^ 2 :=
              Finset.sum_congr rfl fun q _ => (Finset.sum_filter _ _).symm
      rw [hsym]; ring
    have hdiag4 : ∑ p : Fin (m + 1), (2 * (x p * y p)) ^ 2 = 4 * ∑ p : Fin (m + 1),
      (x p * y p) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    linarith
  -- Cauchy-Schwarz bounds: (∑ x_p y_p)² ≤ (m+1) ∑ (x_p y_p)² and (∑ x_p y_p)² ≤ (∑ x_p²)(∑ y_p²)
  have hcs1 : (∑ p : Fin (m + 1), x p * y p) ^ 2 ≤
      ((m : ℝ) + 1) * ∑ p : Fin (m + 1), (x p * y p) ^ 2 := by
    have h :=
      sum_mul_sq_le_sq_mul_sq_finset Finset.univ (fun _ : Fin (m + 1) => (1 : ℝ)) (fun p =>
      x p * y p)
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hcs2 : (∑ p : Fin (m + 1), x p * y p) ^ 2 ≤
      (∑ p : Fin (m + 1), x p ^ 2) * (∑ p : Fin (m + 1), y p ^ 2) :=
    sum_mul_sq_le_sq_mul_sq_finset Finset.univ x y
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hfinal : ((m : ℝ) + 1) * ((∑ p, x p ^ 2) * (∑ q, y q ^ 2) + (∑ p, x p * y p) ^ 2 -
      2 * ∑ p, (x p * y p) ^ 2) ≤ (2 * (m : ℝ)) * (∑ p, x p ^ 2) * (∑ p, y p ^ 2) := by
    nlinarith
  have hdiv : (∑ p, x p ^ 2) * (∑ q, y q ^ 2) + (∑ p, x p * y p) ^ 2 - 2 * ∑ p, (x p * y p) ^ 2 ≤
      (2 * (m : ℝ) / ((m : ℝ) + 1)) * (∑ p, x p ^ 2) * (∑ p, y p ^ 2) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hm1_pos]
    linarith
  linarith


end TuckerGeometry
end SolveAll.TuckerManifoldIntrinsicCRLB

end

end Papers.tucker_crlb
