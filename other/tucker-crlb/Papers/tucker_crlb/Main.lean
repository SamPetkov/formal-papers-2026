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

public import Papers.tucker_crlb.Part12

/-!
# General-Rank Intrinsic Cramér–Rao Lower Bounds and Curvature Geometry on Tucker Manifolds (Main
Theorems)

Part 13 of 13 of the Lean 4 formalization of Hexagon `2612.01057v1`.
-/

namespace Papers.tucker_crlb

@[expose] public section

open scoped BigOperators Matrix ENNReal
open Finset Filter Topology
namespace SolveAll.TuckerManifoldIntrinsicCRLB
section ComplementaryTheorems

/-- **Explicit Breakdown of Non-Positive Sectional Curvature (`K > 0`) at General Multilinear
Rank:**
On `M_{(2,2,2)} ⊂ ℝ^{3×3×3}` at `T₀ = e_{000} + e_{111}` (`σ_min(T₀) = 1`), there exist explicit
orthonormal tangent vectors `V, W ∈ T_{T₀} M_{(2,2,2)}` whose sectional curvature is strictly
positive:
`K_{T₀}(V, W) = +1 / σ_min(T₀)² > 0`, arising from the purely general-rank `H_1` core-factor
coupling. -/
theorem positive_sectionalCurvature_witness :
    ∃ (T₀ V W : Tensor (![3, 3, 3] : Fin 3 → ℕ)),
      T₀ ∈ tuckerManifold (![2, 2, 2] : Fin 3 → ℕ) ∧
      V ∈ tangentSpace (![2, 2, 2] : Fin 3 → ℕ) T₀ ∧
      W ∈ tangentSpace (![2, 2, 2] : Fin 3 → ℕ) T₀ ∧
      frobNormSq V = 1 ∧ frobNormSq W = 1 ∧ frobInner V W = 0 ∧
      sectionalCurvature (![2, 2, 2] : Fin 3 → ℕ) T₀ V W =
        1 / sigmaMin (by omega : 0 < 3) T₀ ^ 2 ∧
      0 < sectionalCurvature (![2, 2, 2] : Fin 3 → ℕ) T₀ V W := by
  have hm0 : (0 : ℕ) < 3 := by omega
  have hr1 : ∀ j : Fin 3, 1 ≤ (![2, 2, 2] : Fin 3 → ℕ) j := fun j => by fin_cases j <;> norm_num
  set s : ℝ := (Real.sqrt 2)⁻¹
  have hs2 : s ^ 2 = 1 / 2 := by
    dsimp only [s]; rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  let dC1 : Tensor (![2, 2, 2] : Fin 3 → ℕ) :=
    fun α => if (α 0).val = 0 ∧ (α 1).val = 0 ∧ (α 2).val = 1 then s else 0
  let dC2 : Tensor (![2, 2, 2] : Fin 3 → ℕ) :=
    fun α => if (α 0).val = 1 ∧ (α 1).val = 0 ∧ (α 2).val = 1 then s else 0
  let dU1 : ∀ j : Fin 3,
    Matrix (Fin ((![3, 3, 3] : Fin 3 → ℕ) j)) (Fin ((![2, 2, 2] : Fin 3 → ℕ) j)) ℝ :=
    fun j a α => if j.val = 0 ∧ a.val = 2 ∧ α.val = 0 then s else 0
  let dU2 : ∀ j : Fin 3,
    Matrix (Fin ((![3, 3, 3] : Fin 3 → ℕ) j)) (Fin ((![2, 2, 2] : Fin 3 → ℕ) j)) ℝ :=
    fun j a α => if j.val = 0 ∧ a.val = 2 ∧ α.val = 1 then s else 0
  let gV : TangentGauge diagTD3 :=
    ⟨dC1, dU1, fun j => by
      fin_cases j <;> ext α β <;> fin_cases α <;> fin_cases β <;>
        (rw [Matrix.mul_apply]; simp_rw [Matrix.transpose_apply]
         simp only [diagTD3, truncId32, dU1, Matrix.zero_apply]
         change (∑ x : Fin 3, _) = _; rw [Fin.sum_univ_three]; norm_num)⟩
  let gW : TangentGauge diagTD3 :=
    ⟨dC2, dU2, fun j => by
      fin_cases j <;> ext α β <;> fin_cases α <;> fin_cases β <;>
        (rw [Matrix.mul_apply]; simp_rw [Matrix.transpose_apply]
         simp only [diagTD3, truncId32, dU2, Matrix.zero_apply]
         change (∑ x : Fin 3, _) = _; rw [Fin.sum_univ_three]; norm_num)⟩
  let V := gaugeToTangent diagTD3 gV
  let W := gaugeToTangent diagTD3 gW
  have hsmin : sigmaMin hm0 diagTensor3 = 1 :=
    sigmaMin_eq_of_core_gram hm0 hr1 diagTD3 one_pos fun j => by
      simpa [diagTD3] using diagCore3_gram j
  have hV_mem : V ∈ tangentSpace (![2, 2, 2] : Fin 3 → ℕ) diagTensor3 := by
    rw [tangentSpace_eq_tuckerTangentSubspace hm0 hr1 diagTensor3_mem diagTD3]; exact ⟨gV, rfl⟩
  have hW_mem : W ∈ tangentSpace (![2, 2, 2] : Fin 3 → ℕ) diagTensor3 := by
    rw [tangentSpace_eq_tuckerTangentSubspace hm0 hr1 diagTensor3_mem diagTD3]; exact ⟨gW, rfl⟩
  -- Norm & orthogonality of V, W via frobNormSq_gaugeToTangent and direct evaluation
  have hV_norm : frobNormSq V = 1 := by
    rw [frobNormSq_gaugeToTangent diagTD3 gV]
    have h1 : frobNormSq gV.dCore = s ^ 2 := by
      simp only [frobNormSq, frobInner, gV, dC1]; rw [sum_tensorIdx3]
      simp [equivTensorIdx3_0, equivTensorIdx3_1, equivTensorIdx3_2, Fin.sum_univ_two, sq]
    have h2 : ∑ j : Fin 3, matFrobSq (gV.dFactor j * modeUnfold j diagTD3.core) = s ^ 2 := by
      rw [Fin.sum_univ_three]
      have hm0_val : matFrobSq (gV.dFactor 0 * modeUnfold 0 diagTD3.core) = s ^ 2 := by
        simp only [matFrobSq, Matrix.mul_apply]
        simp only [gV, dU1, diagTD3, modeUnfold, diagCore3]
        simp_rw [sum_compl0]
        simp only [joinIdx, equivCompl0_1, equivCompl0_2, Fin.val_zero]
        change (∑ a : Fin 3, ∑ i1 : Fin 2, ∑ i2 : Fin 2, (∑ k : Fin 2, _) ^ 2) = _
        simp [Fin.sum_univ_three, Fin.sum_univ_two]
      have hm1_val : matFrobSq (gV.dFactor 1 * modeUnfold 1 diagTD3.core) = 0 := by
        simp only [matFrobSq, Matrix.mul_apply]; simp [gV, dU1]
      have hm2_val : matFrobSq (gV.dFactor 2 * modeUnfold 2 diagTD3.core) = 0 := by
        simp only [matFrobSq, Matrix.mul_apply]; simp [gV, dU1]
      rw [hm0_val, hm1_val, hm2_val]; ring
    rw [h1, h2, hs2]; norm_num
  have hW_norm : frobNormSq W = 1 := by
    rw [frobNormSq_gaugeToTangent diagTD3 gW]
    have h1 : frobNormSq gW.dCore = s ^ 2 := by
      simp only [frobNormSq, frobInner, gW, dC2]; rw [sum_tensorIdx3]
      simp [equivTensorIdx3_0, equivTensorIdx3_1, equivTensorIdx3_2, Fin.sum_univ_two, sq]
    have h2 : ∑ j : Fin 3, matFrobSq (gW.dFactor j * modeUnfold j diagTD3.core) = s ^ 2 := by
      rw [Fin.sum_univ_three]
      have hm0_val : matFrobSq (gW.dFactor 0 * modeUnfold 0 diagTD3.core) = s ^ 2 := by
        simp only [matFrobSq, Matrix.mul_apply]
        simp only [gW, dU2, diagTD3, modeUnfold, diagCore3]
        simp_rw [sum_compl0]
        simp only [joinIdx, equivCompl0_1, equivCompl0_2, Fin.val_zero]
        change (∑ a : Fin 3, ∑ i1 : Fin 2, ∑ i2 : Fin 2, (∑ k : Fin 2, _) ^ 2) = _
        simp [Fin.sum_univ_three, Fin.sum_univ_two]
      have hm1_val : matFrobSq (gW.dFactor 1 * modeUnfold 1 diagTD3.core) = 0 := by
        simp only [matFrobSq, Matrix.mul_apply]; simp [gW, dU2]
      have hm2_val : matFrobSq (gW.dFactor 2 * modeUnfold 2 diagTD3.core) = 0 := by
        simp only [matFrobSq, Matrix.mul_apply]; simp [gW, dU2]
      rw [hm0_val, hm1_val, hm2_val]; ring
    rw [h1, h2, hs2]; norm_num
  have hVW_orth : frobInner V W = 0 := by
    have hsum : frobNormSq (V + W) = 2 := by
      have hVW_eq : V + W = gaugeToTangent diagTD3 (gV.add gW) :=
        (gaugeToTangent_add diagTD3 gV gW).symm
      rw [hVW_eq, frobNormSq_gaugeToTangent diagTD3 (gV.add gW)]
      have h1 : frobNormSq (gV.add gW).dCore = 2 * s ^ 2 := by
        simp only [frobNormSq, frobInner, TangentGauge.add, gV, gW, dC1, dC2, Pi.add_apply]
        rw [sum_tensorIdx3]
        simp [equivTensorIdx3_0, equivTensorIdx3_1, equivTensorIdx3_2, Fin.sum_univ_two]; ring
      have h2 : ∑ j : Fin 3,
        matFrobSq ((gV.add gW).dFactor j * modeUnfold j diagTD3.core) = 2 * s ^ 2 := by
        rw [Fin.sum_univ_three]
        have hm0_val : matFrobSq ((gV.add gW).dFactor 0 * modeUnfold 0 diagTD3.core) = 2 * s ^ 2 :=
          by
          simp only [matFrobSq, Matrix.mul_apply, TangentGauge.add, Matrix.add_apply]
          simp only [gV, gW, dU1, dU2, diagTD3, modeUnfold, diagCore3]
          simp_rw [sum_compl0]
          simp only [joinIdx, equivCompl0_1, equivCompl0_2, Fin.val_zero]
          change (∑ a : Fin 3, ∑ i1 : Fin 2, ∑ i2 : Fin 2, (∑ k : Fin 2, _) ^ 2) = _
          simp [Fin.sum_univ_three, Fin.sum_univ_two]; ring
        have hm1_val : matFrobSq ((gV.add gW).dFactor 1 * modeUnfold 1 diagTD3.core) = 0 := by
          simp only [matFrobSq, Matrix.mul_apply, TangentGauge.add, Matrix.add_apply]
          simp [gV, gW, dU1, dU2]
        have hm2_val : matFrobSq ((gV.add gW).dFactor 2 * modeUnfold 2 diagTD3.core) = 0 := by
          simp only [matFrobSq, Matrix.mul_apply, TangentGauge.add, Matrix.add_apply]
          simp [gV, gW, dU1, dU2]
        rw [hm0_val, hm1_val, hm2_val]; ring
      rw [h1, h2, hs2]; norm_num
    rw [frobNormSq_add, hV_norm, hW_norm] at hsum; linarith
  -- Compute II(V, V) = II(W, W) = e_{2, 0, 1} and II(V, W) = 0!
  let e201 : Tensor (![3, 3, 3] : Fin 3 → ℕ) :=
    fun idx => if (idx 0).val = 2 ∧ (idx 1).val = 0 ∧ (idx 2).val = 1 then 1 else 0
  have hfac_zero : ∀ (ga gb : TangentGauge diagTD3)
      (ha : ∀ j : Fin 3, j ≠ 0 → ga.dFactor j = 0) (hb : ∀ j : Fin 3, j ≠ 0 → gb.dFactor j = 0)
      (j ℓ : Fin 3), ℓ ≠ j → secondFundFormFactorPart diagTD3 ga gb j ℓ = 0 := by
    intro ga gb ha hb j ℓ hℓj
    by_cases hj : j = 0
    · subst hj; simp [secondFundFormFactorPart, hb ℓ hℓj, tuckerProd_update_zero]
    · simp only [secondFundFormFactorPart]
      rw [Function.update_comm hℓj.symm, ha j hj]; exact tuckerProd_update_zero _ _ _
  have hcore_ne0 : ∀ (ga gb : TangentGauge diagTD3)
      (ha : ∀ j : Fin 3, j ≠ 0 → ga.dFactor j = 0) (hb : ∀ j : Fin 3, j ≠ 0 → gb.dFactor j = 0)
      (j : Fin 3), j ≠ 0 → secondFundFormCorePart diagTD3 ga gb j = 0 := by
    intro ga gb ha hb j hj
    ext idx; simp [secondFundFormCorePart, ha j hj, hb j hj, projRowsKer_zero, modeFold]
  have hga_z : ∀ j : Fin 3, j ≠ 0 → gV.dFactor j = 0 := fun j hj => by
    fin_cases j
    · exact absurd rfl hj
    · ext a α; simp [gV, dU1]
    · ext a α; simp [gV, dU1]
  have hgb_z : ∀ j : Fin 3, j ≠ 0 → gW.dFactor j = 0 := fun j hj => by
    fin_cases j
    · exact absurd rfl hj
    · ext a α; simp [gW, dU2]
    · ext a α; simp [gW, dU2]
  have hM_VV : gV.dFactor 0 * modeUnfold 0 gV.dCore + gV.dFactor 0 * modeUnfold 0 gV.dCore =
      fun a β =>
        if a.val = 2 ∧ (β ⟨1, by decide⟩).val = 0 ∧ (β ⟨2, by decide⟩).val = 1 then 1 else 0 := by
    ext a β
    simp only [Matrix.add_apply, Matrix.mul_apply]
    simp only [gV, dU1, dC1, modeUnfold]
    have hsum : ∑ x : Fin ((![2, 2, 2] : Fin 3 → ℕ) 0),
        (if (0 : Fin 3).val = 0 ∧ a.val = 2 ∧ x.val = 0 then s else 0) *
        (if (joinIdx 0 x β 0).val = 0 ∧ (joinIdx 0 x β 1).val = 0 ∧
          (joinIdx 0 x β 2).val = 1 then s else 0) =
        if a.val = 2 ∧ (β ⟨1, by decide⟩).val = 0 ∧ (β ⟨2, by decide⟩).val = 1 then s ^ 2 else 0 :=
          by
      rw [Finset.sum_eq_single (⟨0, by decide⟩ : Fin ((![2, 2, 2] : Fin 3 → ℕ) 0))]
      · simp only [joinIdx_self, joinIdx_ne 0 _ _ (by decide : (1 : Fin 3) ≠ 0),
          joinIdx_ne 0 _ _ (by decide : (2 : Fin 3) ≠ 0), Fin.val_zero, true_and]
        by_cases h1 : a.val = 2 <;> by_cases h2 : (β ⟨1, by decide⟩).val = 0 ∧
          (β ⟨2, by decide⟩).val = 1 <;>
          simp [h1, h2, sq]
      · intro x _ hx
        have hx0 : x.val ≠ 0 := fun h => hx (Fin.ext h)
        simp [hx0]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    split_ifs <;> linarith [hs2]
  have hM_WW : gW.dFactor 0 * modeUnfold 0 gW.dCore + gW.dFactor 0 * modeUnfold 0 gW.dCore =
      fun a β =>
        if a.val = 2 ∧ (β ⟨1, by decide⟩).val = 0 ∧ (β ⟨2, by decide⟩).val = 1 then 1 else 0 := by
    ext a β
    simp only [Matrix.add_apply, Matrix.mul_apply]
    simp only [gW, dU2, dC2, modeUnfold]
    have hsum : ∑ x : Fin ((![2, 2, 2] : Fin 3 → ℕ) 0),
        (if (0 : Fin 3).val = 0 ∧ a.val = 2 ∧ x.val = 1 then s else 0) *
        (if (joinIdx 0 x β 0).val = 1 ∧ (joinIdx 0 x β 1).val = 0 ∧
          (joinIdx 0 x β 2).val = 1 then s else 0) =
        if a.val = 2 ∧ (β ⟨1, by decide⟩).val = 0 ∧ (β ⟨2, by decide⟩).val = 1 then s ^ 2 else 0 :=
          by
      rw [Finset.sum_eq_single (⟨1, by decide⟩ : Fin ((![2, 2, 2] : Fin 3 → ℕ) 0))]
      · simp only [joinIdx_self, joinIdx_ne 0 _ _ (by decide : (1 : Fin 3) ≠ 0),
          joinIdx_ne 0 _ _ (by decide : (2 : Fin 3) ≠ 0), Fin.val_zero, true_and]
        by_cases h1 : a.val = 2 <;> by_cases h2 : (β ⟨1, by decide⟩).val = 0 ∧
          (β ⟨2, by decide⟩).val = 1 <;>
          simp [h1, h2, sq]
      · intro x _ hx
        have hx1 : x.val ≠ 1 := fun h => hx (Fin.ext h)
        simp [hx1]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    split_ifs <;> linarith [hs2]
  have hM_VW : gW.dFactor 0 * modeUnfold 0 gV.dCore + gV.dFactor 0 * modeUnfold 0 gW.dCore = 0 := by
    ext a β
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply]
    simp only [gV, gW, dU1, dU2, dC1, dC2, modeUnfold]
    have h1 : ∑ x : Fin ((![2, 2, 2] : Fin 3 → ℕ) 0),
        (if (0 : Fin 3).val = 0 ∧ a.val = 2 ∧ x.val = 1 then s else 0) *
        (if (joinIdx 0 x β 0).val = 0 ∧ (joinIdx 0 x β 1).val = 0 ∧
          (joinIdx 0 x β 2).val = 1 then s else 0) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        rw [joinIdx_self]; by_cases hx : x.val = 1 <;> simp [hx]
    have h2 : ∑ x : Fin ((![2, 2, 2] : Fin 3 → ℕ) 0),
        (if (0 : Fin 3).val = 0 ∧ a.val = 2 ∧ x.val = 0 then s else 0) *
        (if (joinIdx 0 x β 0).val = 1 ∧ (joinIdx 0 x β 1).val = 0 ∧
          (joinIdx 0 x β 2).val = 1 then s else 0) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        rw [joinIdx_self]; by_cases hx : x.val = 0 <;> simp [hx]
    rw [h1, h2, add_zero]
  have hproj_fixed :
      projRowsKer diagTD3 0 (fun a β =>
        if a.val = 2 ∧ (β ⟨1, by decide⟩).val = 0 ∧ (β ⟨2, by decide⟩).val = 1 then 1 else 0) =
      (fun a β =>
        if a.val = 2 ∧ (β ⟨1, by decide⟩).val = 0 ∧ (β ⟨2, by decide⟩).val = 1 then 1 else 0) := by
    ext a β
    let K := LinearMap.ker (modeUnfold 0 diagTD3.core).mulVecLin
    let row : ModeComplIdx (![2, 2, 2] : Fin 3 → ℕ) 0 → ℝ :=
      fun γ => if a.val = 2 ∧ (γ ⟨1, by decide⟩).val = 0 ∧ (γ ⟨2, by decide⟩).val = 1 then 1 else 0
    have hmem : row ∈ K := by
      change (modeUnfold 0 diagCore3).mulVec row = 0
      ext α; fin_cases α <;>
        (simp only [Matrix.mulVec, dotProduct, modeUnfold, diagCore3, row, Pi.zero_apply];
         rw [sum_compl0]; fin_cases a <;>
           simp [joinIdx, equivCompl0_1, equivCompl0_2, Fin.sum_univ_two])
    have huniq :=
      (Classical.choose_spec (exists_unique_orthProj K row)).2 row ⟨hmem, fun q _ => by simp⟩
    exact congrFun huniq.symm β
  have hII_VV : secondFundForm (![2, 2, 2] : Fin 3 → ℕ) diagTensor3 V V = e201 := by
    rw [secondFundForm_eq_gauge hm0 hr1 diagTensor3_mem diagTD3 gV gV, secondFundFormGauge]
    have hf0 : ∑ j : Fin 3, ∑ ℓ ∈ Finset.univ.erase j,
      secondFundFormFactorPart diagTD3 gV gV j ℓ = 0 :=
      Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun ℓ hℓ =>
        hfac_zero gV gV hga_z hga_z j ℓ (Finset.mem_erase.mp hℓ).1
    rw [hf0, add_zero,
      Finset.sum_eq_single (0 : Fin 3) (fun j _ hj => hcore_ne0 gV gV hga_z hga_z j hj)
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [secondFundFormCorePart]
    ext idx
    obtain ⟨⟨i0, i1, i2⟩, rfl⟩ := (equivTensorIdx3 3 3 3).surjective idx
    simp only [modeFold, Matrix.mul_apply]
    simp_rw [Matrix.transpose_apply]
    rw [hM_VV, hproj_fixed]
    simp only [diagTD3, kronCompl, truncId32, e201, prod_ne_zero_fin3]
    rw [sum_compl0]
    simp only [equivTensorIdx3_0, equivTensorIdx3_1, equivTensorIdx3_2, equivCompl0_1,
      equivCompl0_2,
      Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
    by_cases h0 : i0.val = 2 <;> by_cases h1 : i1.val = 0 <;> by_cases h2 : i2.val = 1 <;>
      simp [h0, h1, h2]
  have hII_WW : secondFundForm (![2, 2, 2] : Fin 3 → ℕ) diagTensor3 W W = e201 := by
    rw [secondFundForm_eq_gauge hm0 hr1 diagTensor3_mem diagTD3 gW gW, secondFundFormGauge]
    have hf0 : ∑ j : Fin 3, ∑ ℓ ∈ Finset.univ.erase j,
      secondFundFormFactorPart diagTD3 gW gW j ℓ = 0 :=
      Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun ℓ hℓ =>
        hfac_zero gW gW hgb_z hgb_z j ℓ (Finset.mem_erase.mp hℓ).1
    rw [hf0, add_zero,
      Finset.sum_eq_single (0 : Fin 3) (fun j _ hj => hcore_ne0 gW gW hgb_z hgb_z j hj)
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [secondFundFormCorePart]
    ext idx
    obtain ⟨⟨i0, i1, i2⟩, rfl⟩ := (equivTensorIdx3 3 3 3).surjective idx
    simp only [modeFold, Matrix.mul_apply]
    simp_rw [Matrix.transpose_apply]
    rw [hM_WW, hproj_fixed]
    simp only [diagTD3, kronCompl, truncId32, e201, prod_ne_zero_fin3]
    rw [sum_compl0]
    simp only [equivTensorIdx3_0, equivTensorIdx3_1, equivTensorIdx3_2, equivCompl0_1,
      equivCompl0_2,
      Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
    by_cases h0 : i0.val = 2 <;> by_cases h1 : i1.val = 0 <;> by_cases h2 : i2.val = 1 <;>
      simp [h0, h1, h2]
  have hII_VW : secondFundForm (![2, 2, 2] : Fin 3 → ℕ) diagTensor3 V W = 0 := by
    rw [secondFundForm_eq_gauge hm0 hr1 diagTensor3_mem diagTD3 gV gW, secondFundFormGauge]
    have hf0 : ∑ j : Fin 3, ∑ ℓ ∈ Finset.univ.erase j,
      secondFundFormFactorPart diagTD3 gV gW j ℓ = 0 :=
      Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun ℓ hℓ =>
        hfac_zero gV gW hga_z hgb_z j ℓ (Finset.mem_erase.mp hℓ).1
    rw [hf0, add_zero,
      Finset.sum_eq_single (0 : Fin 3) (fun j _ hj => hcore_ne0 gV gW hga_z hgb_z j hj)
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [secondFundFormCorePart, hM_VW, projRowsKer_zero, Matrix.zero_mul]
    ext idx; simp [modeFold]
  have he201_norm : frobNormSq e201 = 1 := by
    simp only [frobNormSq, frobInner, e201]; rw [sum_tensorIdx3]
    simp [equivTensorIdx3_0, equivTensorIdx3_1, equivTensorIdx3_2, Fin.sum_univ_three]
  have hK_val : sectionalCurvature (![2, 2, 2] : Fin 3 → ℕ) diagTensor3 V W = 1 := by
    rw [sectionalCurvature, hII_VV, hII_WW, hII_VW, (frobNormSq_eq_zero_iff 0).mpr rfl, sub_zero]
    exact he201_norm
  refine ⟨diagTensor3, V, W, diagTensor3_mem, hV_mem, hW_mem, hV_norm, hW_norm, hVW_orth, ?_, ?_⟩
  · rw [hK_val, hsmin]; norm_num
  · rw [hK_val]; norm_num

/-- **Strict Curvature Tightening on Purely Normal Queries (`P_{T₀}(I) = 0`):**
On `M_{(2,2,2)} ⊂ ℝ^{3×3×3}` at `T₀ = e_{000} + e_{111}`, for the purely normal `H_1` query
`I = e_{2, 0, 1}`, the first-order CRLB vanishes identically (`P_{T₀}(I) = 0`), whereas Part II
yields an explicit strictly positive nonasymptotic variance lower bound `c > 0` for every globally
unbiased `L²(P_{T₀})` estimator `g`. -/
theorem strict_curvature_tightening_witness (n : ℕ) (hn : 1 ≤ n) (σ : ℝ) (hσ : 0 < σ) :
    ∃ (T₀ I : Tensor (![3, 3, 3] : Fin 3 → ℕ)) (c : ℝ),
      T₀ ∈ tuckerManifold (![2, 2, 2] : Fin 3 → ℕ) ∧
      projTangent (![2, 2, 2] : Fin 3 → ℕ) T₀ I = 0 ∧
      0 < c ∧
      ∀ g : Sample (![3, 3, 3] : Fin 3 → ℕ) n → ℝ,
        IsL2 T₀ σ g → IsUnbiased (![2, 2, 2] : Fin 3 → ℕ) I n σ g → c ≤ var T₀ σ g := by
  have hm0 : (0 : ℕ) < 3 := by omega
  have hr1 : ∀ j : Fin 3, 1 ≤ (![2, 2, 2] : Fin 3 → ℕ) j := fun j => by fin_cases j <;> norm_num
  have hr2 : ∀ j : Fin 3, (![2, 2, 2] : Fin 3 → ℕ) j ≤ (![3, 3, 3] : Fin 3 → ℕ) j :=
    fun j => by fin_cases j <;> norm_num
  obtain ⟨T₀, V, W, hT₀, hV_mem, hW_mem, hV1, _, _, _, hK_pos⟩ :=
    positive_sectionalCurvature_witness
  set I : Tensor (![3, 3, 3] : Fin 3 → ℕ) := secondFundForm (![2, 2, 2] : Fin 3 → ℕ) T₀ V V
  have hI_ne : frobNormSq I ≠ 0 := by
    intro h0
    have hI0 : I = 0 := (frobNormSq_eq_zero_iff I).mp h0
    have hK0 : sectionalCurvature (![2, 2, 2] : Fin 3 → ℕ) T₀ V W ≤ 0 := by
      rw [sectionalCurvature]; change frobInner I _ - _ ≤ 0
      rw [hI0, frobInner_zero_left, zero_sub]
      exact neg_nonpos.mpr (frobNormSq_nonneg _)
    linarith
  have hI_pos : 0 < frobNormSq I := lt_of_le_of_ne (frobNormSq_nonneg I) (Ne.symm hI_ne)
  have hproj0 : projTangent (![2, 2, 2] : Fin 3 → ℕ) T₀ I = 0 := by
    rw [projTangent, projSubspace_eq_iff]
    exact ⟨Submodule.zero_mem _, fun Z hZ => by
      rw [sub_zero]; exact secondFundForm_orth_tangent hm0 hr1 hT₀ V V hZ⟩
  let denom : ℝ :=
    ((n : ℝ) / (σ ^ 2 * (dStar (![3, 3, 3] : Fin 3 → ℕ) : ℝ))) * frobNormSq I +
    (2 * (n : ℝ) / (σ ^ 4 * (dStar (![3, 3, 3] : Fin 3 → ℕ) : ℝ))) * frobNormSq (hadamard V V) +
    ((n : ℝ) * ((n : ℝ) - 1) / (σ ^ 4 * (dStar (![3, 3, 3] : Fin 3 → ℕ) : ℝ) ^ 2)) *
      (frobNormSq V * frobNormSq V + (frobInner V V) ^ 2)
  have hd_pos : (0 : ℝ) < (dStar (![3, 3, 3] : Fin 3 → ℕ) : ℝ) := by
    simp [dStar, Fin.prod_univ_three]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_nn : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hden_pos : 0 < denom := by
    dsimp only [denom]
    have h1 : 0 < ((n : ℝ) / (σ ^ 2 * (dStar (![3, 3, 3] : Fin 3 → ℕ) : ℝ))) * frobNormSq I :=
      mul_pos (by positivity) hI_pos
    have h2 : 0 ≤
      (2 * (n : ℝ) / (σ ^ 4 * (dStar (![3, 3, 3] : Fin 3 → ℕ) : ℝ))) * frobNormSq (hadamard V V) :=
      mul_nonneg (by positivity) (frobNormSq_nonneg _)
    have h3 : 0 ≤ ((n : ℝ) * ((n : ℝ) - 1) / (σ ^ 4 * (dStar (![3, 3, 3] : Fin 3 → ℕ) : ℝ) ^ 2)) *
        (frobNormSq V * frobNormSq V + (frobInner V V) ^ 2) :=
      mul_nonneg (by positivity)
        (add_nonneg (mul_nonneg (frobNormSq_nonneg V) (frobNormSq_nonneg V)) (sq_nonneg _))
    linarith
  let c : ℝ := (frobNormSq I) ^ 2 / denom
  have hc_pos : 0 < c := div_pos (sq_pos_of_pos hI_pos) hden_pos
  refine ⟨T₀, I, c, hT₀, hproj0, hc_pos, fun g hgL2 hunb => ?_⟩
  have hpart2 :=
    secondOrder_bhattacharyya_crlb (by omega : 2 ≤ 3) hr1 hr2 hT₀ I hn hσ hgL2 hunb hV_mem hV_mem
  rw [hproj0, (frobNormSq_eq_zero_iff 0).mpr rfl, mul_zero, zero_add] at hpart2
  exact hpart2

/-! ### Explicit Witness 2: Failure of Swijsen's `-1 / σ_min²` Lower Bound at General Rank (`4 × 4
× 4, r = (2, 2, 2)`) -/

/-- Complex-Segre core tensor `C^(3)_{a,b,c} = Re(i^{a+b+c})` in `ℝ^{2×2×2}`. -/
def complexCore3 : Tensor (![2, 2, 2] : Fin 3 → ℕ) :=
  fun α => if (α 0).val + (α 1).val + (α 2).val = 0 then 1
           else if (α 0).val + (α 1).val + (α 2).val = 2 then -1 else 0

/-- Truncated `4 × 2` identity factor matrix for each mode of a `4 × 4 × 4` tensor. -/
def truncId42 (j : Fin 3) :
  Matrix (Fin ((![4, 4, 4] : Fin 3 → ℕ) j)) (Fin ((![2, 2, 2] : Fin 3 → ℕ) j)) ℝ :=
  fun a α => if a.val = α.val then 1 else 0

/-- Positive-curvature `4 × 4 × 4` rank-`(2, 2, 2)` witness tensor built from `complexCore3`. -/
def complexTensor3 : Tensor (![4, 4, 4] : Fin 3 → ℕ) :=
  tuckerProd complexCore3 truncId42

lemma complexCore3_gram (j : Fin 3) :
    modeUnfold j complexCore3 * (modeUnfold j complexCore3)ᵀ =
      (2 : ℝ) • (1 : Matrix (Fin ((![2, 2, 2] : Fin 3 → ℕ) j)) _ ℝ) := by
  have h0 : modeUnfold 0 complexCore3 * (modeUnfold 0 complexCore3)ᵀ =
      (2 : ℝ) • (1 : Matrix (Fin ((![2, 2, 2] : Fin 3 → ℕ) 0)) _ ℝ) := by
    ext α β; fin_cases α <;> fin_cases β <;>
      (simp only [Matrix.mul_apply, Matrix.transpose_apply, modeUnfold, complexCore3,
        Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]; rw [sum_compl0];
       simp only [joinIdx, equivCompl0_1, equivCompl0_2, Fin.sum_univ_two]; norm_num [Fin.ext_iff])
  have h1 : modeUnfold 1 complexCore3 * (modeUnfold 1 complexCore3)ᵀ =
      (2 : ℝ) • (1 : Matrix (Fin ((![2, 2, 2] : Fin 3 → ℕ) 1)) _ ℝ) := by
    ext α β; fin_cases α <;> fin_cases β <;>
      (simp only [Matrix.mul_apply, Matrix.transpose_apply, modeUnfold, complexCore3,
        Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]; rw [sum_compl1];
       simp only [joinIdx, equivCompl1_0, equivCompl1_2, Fin.sum_univ_two]; norm_num [Fin.ext_iff])
  have h2 : modeUnfold 2 complexCore3 * (modeUnfold 2 complexCore3)ᵀ =
      (2 : ℝ) • (1 : Matrix (Fin ((![2, 2, 2] : Fin 3 → ℕ) 2)) _ ℝ) := by
    ext α β; fin_cases α <;> fin_cases β <;>
      (simp only [Matrix.mul_apply, Matrix.transpose_apply, modeUnfold, complexCore3,
        Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]; rw [sum_compl2];
       simp only [joinIdx, equivCompl2_0, equivCompl2_1, Fin.sum_univ_two]; norm_num [Fin.ext_iff])
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

/-- Skew-symmetric `2 × 2` matrix `J = [[0, -1], [1, 0]]` on mode `j`. -/
def Jmat2 (j : Fin 3) :
    Matrix (Fin ((![2, 2, 2] : Fin 3 → ℕ) j)) (Fin ((![2, 2, 2] : Fin 3 → ℕ) j)) ℝ :=
  fun α β => if α.val = 0 ∧ β.val = 1 then -1 else if α.val = 1 ∧ β.val = 0 then 1 else 0

lemma complexCore3_JJ_contract (j ℓ : Fin 3) (hjℓ : j ≠ ℓ) :
    ∑ α : TensorIdx (![2, 2, 2] : Fin 3 → ℕ), ∑ β : TensorIdx (![2, 2, 2] : Fin 3 → ℕ),
      complexCore3 α * complexCore3 β *
        ∏ k : Fin 3,
          (if k = j ∨ k = ℓ then Jmat2 k (α k) (β k) else (1 : Matrix _ _ ℝ) (α k) (β k)) = -4 := by
  have hsym : ∀ a b : Fin 3,
      (∑ α : TensorIdx (![2, 2, 2] : Fin 3 → ℕ), ∑ β : TensorIdx (![2, 2, 2] : Fin 3 → ℕ),
        complexCore3 α * complexCore3 β *
          ∏ k : Fin 3,
            (if k = a ∨ k = b then Jmat2 k (α k) (β k) else (1 : Matrix _ _ ℝ) (α k) (β k))) =
      (∑ α : TensorIdx (![2, 2, 2] : Fin 3 → ℕ), ∑ β : TensorIdx (![2, 2, 2] : Fin 3 → ℕ),
        complexCore3 α * complexCore3 β *
          ∏ k : Fin 3,
            (if k = b ∨ k = a then Jmat2 k (α k) (β k) else (1 : Matrix _ _ ℝ) (α k) (β k))) := by
    intro a b; refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    congr 1; exact Finset.prod_congr rfl fun k _ => by simp only [or_comm]
  have h01 : ∑ α : TensorIdx (![2, 2, 2] : Fin 3 → ℕ), ∑ β : TensorIdx (![2, 2, 2] : Fin 3 → ℕ),
      complexCore3 α * complexCore3 β *
        ∏ k : Fin 3,
          (if k = (0 : Fin 3) ∨
          k = (1 : Fin 3) then Jmat2 k (α k) (β k) else (1 : Matrix _ _ ℝ) (α k) (β k)) = -4 := by
    rw [sum_tensorIdx3]; simp_rw [sum_tensorIdx3]
    simp only [Fin.prod_univ_three, complexCore3, Jmat2, Matrix.one_apply,
      equivTensorIdx3_0, equivTensorIdx3_1, equivTensorIdx3_2]
    simp [Fin.sum_univ_two]; norm_num
  have h02 : ∑ α : TensorIdx (![2, 2, 2] : Fin 3 → ℕ), ∑ β : TensorIdx (![2, 2, 2] : Fin 3 → ℕ),
      complexCore3 α * complexCore3 β *
        ∏ k : Fin 3,
          (if k = (0 : Fin 3) ∨
          k = (2 : Fin 3) then Jmat2 k (α k) (β k) else (1 : Matrix _ _ ℝ) (α k) (β k)) = -4 := by
    rw [sum_tensorIdx3]; simp_rw [sum_tensorIdx3]
    simp only [Fin.prod_univ_three, complexCore3, Jmat2, Matrix.one_apply,
      equivTensorIdx3_0, equivTensorIdx3_1, equivTensorIdx3_2]
    simp [Fin.sum_univ_two]; norm_num
  have h12 : ∑ α : TensorIdx (![2, 2, 2] : Fin 3 → ℕ), ∑ β : TensorIdx (![2, 2, 2] : Fin 3 → ℕ),
      complexCore3 α * complexCore3 β *
        ∏ k : Fin 3,
          (if k = (1 : Fin 3) ∨
          k = (2 : Fin 3) then Jmat2 k (α k) (β k) else (1 : Matrix _ _ ℝ) (α k) (β k)) = -4 := by
    rw [sum_tensorIdx3]; simp_rw [sum_tensorIdx3]
    simp only [Fin.prod_univ_three, complexCore3, Jmat2, Matrix.one_apply,
      equivTensorIdx3_0, equivTensorIdx3_1, equivTensorIdx3_2]
    simp [Fin.sum_univ_two]; norm_num
  fin_cases j <;> fin_cases ℓ
  · exact absurd rfl hjℓ
  · exact h01
  · exact h02
  · rw [hsym]; exact h01
  · exact absurd rfl hjℓ
  · exact h12
  · rw [hsym]; exact h02
  · rw [hsym]; exact h12
  · exact absurd rfl hjℓ

lemma truncId42_orth (j : Fin 3) : (truncId42 j)ᵀ * truncId42 j = 1 := by
  fin_cases j <;> ext α β <;> fin_cases α <;> fin_cases β <;>
    (rw [Matrix.mul_apply]; simp_rw [Matrix.transpose_apply]
     simp only [truncId42, Matrix.one_apply]
     change (∑ x : Fin 4, _) = _; rw [Fin.sum_univ_four]; norm_num [Fin.ext_iff])

lemma complexTensor3_mem : complexTensor3 ∈ tuckerManifold (![2, 2, 2] : Fin 3 → ℕ) := by
  intro j
  have hUnf : modeUnfold j complexTensor3 =
    truncId42 j * modeUnfold j complexCore3 * (kronCompl j truncId42)ᵀ :=
    modeUnfold_tuckerProd complexCore3 truncId42 j
  have hsurj : Function.Surjective (modeUnfold j complexCore3).mulVecLin := by
    intro v
    refine ⟨(modeUnfold j complexCore3)ᵀ.mulVec ((2 : ℝ)⁻¹ • v), ?_⟩
    change (modeUnfold j complexCore3).mulVec ((modeUnfold j complexCore3)ᵀ.mulVec ((2 :
      ℝ)⁻¹ • v)) = v
    rw [Matrix.mulVec_mulVec, complexCore3_gram j, Matrix.smul_mulVec, Matrix.one_mulVec,
      smul_smul]; norm_num
  have hcrk : modeRank j complexCore3 = (![2, 2, 2] : Fin 3 → ℕ) j := by
    rw [modeRank, matRank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi,
      Fintype.card_fin]
  have hback : modeUnfold j complexCore3 =
    (truncId42 j)ᵀ * modeUnfold j complexTensor3 * kronCompl j truncId42 := by
    rw [hUnf, ← Matrix.mul_assoc, ← Matrix.mul_assoc, truncId42_orth j, Matrix.one_mul,
      Matrix.mul_assoc, kronCompl_transpose_mul_self j truncId42 truncId42_orth, Matrix.mul_one]
  refine le_antisymm ?_ ?_
  · rw [modeRank, hUnf]
    exact le_trans (matRank_mul_le_left _ _)
      (le_trans (matRank_mul_le_right _ _) (by rw [← modeRank, hcrk]))
  · rw [← hcrk, modeRank, hback]
    exact le_trans (matRank_mul_le_left _ _) (matRank_mul_le_right _ _)

/-- Orthonormal Tucker decomposition of `complexTensor3`. -/
def complexTD3 : TuckerDecomp (![2, 2, 2] : Fin 3 → ℕ) complexTensor3 :=
  { core := complexCore3
    factor := truncId42
    orthonormal := truncId42_orth
    core_rank := fun j => by
      have hsurj : Function.Surjective (modeUnfold j complexCore3).mulVecLin := by
        intro v
        refine ⟨(modeUnfold j complexCore3)ᵀ.mulVec ((2 : ℝ)⁻¹ • v), ?_⟩
        change (modeUnfold j complexCore3).mulVec ((modeUnfold j complexCore3)ᵀ.mulVec ((2 :
          ℝ)⁻¹ • v)) = v
        rw [Matrix.mulVec_mulVec, complexCore3_gram j, Matrix.smul_mulVec, Matrix.one_mulVec,
          smul_smul]; norm_num
      rw [modeRank, matRank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi,
        Fintype.card_fin]
    reconstruct := rfl }

/-- Normalization scalar `1 / √12` for the Swijsen-style unit tangent directions. -/
noncomputable def swijsenS : ℝ := (Real.sqrt 12)⁻¹

lemma swijsenS_sq : swijsenS ^ 2 = 1 / 12 := by
  dsimp only [swijsenS]; rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]; norm_num

/-- Mode-`j` factor perturbation for the first Swijsen-style tangent vector `V`. -/
noncomputable def swijsenDUV (j : Fin 3) :
    Matrix (Fin ((![4, 4, 4] : Fin 3 → ℕ) j)) (Fin ((![2, 2, 2] : Fin 3 → ℕ) j)) ℝ :=
  fun a α => if (a.val = 2 ∧ α.val = 0) ∨ (a.val = 3 ∧ α.val = 1) then swijsenS else 0

/-- Mode-`j` factor perturbation for the second Swijsen-style tangent vector `W`. -/
noncomputable def swijsenDUW (j : Fin 3) :
    Matrix (Fin ((![4, 4, 4] : Fin 3 → ℕ) j)) (Fin ((![2, 2, 2] : Fin 3 → ℕ) j)) ℝ :=
  fun a α =>
    if a.val = 2 ∧ α.val = 1 then -swijsenS else if a.val = 3 ∧ α.val = 0 then swijsenS else 0

/-- First orthonormal tangent gauge `V` witnessing positive sectional curvature at `complexTD3`. -/
noncomputable def swijsenGV : TangentGauge complexTD3 :=
  ⟨0, swijsenDUV, fun j => by
    fin_cases j <;> ext α β <;> fin_cases α <;> fin_cases β <;>
      (rw [Matrix.mul_apply]; simp_rw [Matrix.transpose_apply]
       simp only [complexTD3, truncId42, swijsenDUV, Matrix.zero_apply]
       change (∑ x : Fin 4, _) = _; rw [Fin.sum_univ_four]; norm_num)⟩

/-- Second orthonormal tangent gauge `W` witnessing positive sectional curvature at `complexTD3`. -/
noncomputable def swijsenGW : TangentGauge complexTD3 :=
  ⟨0, swijsenDUW, fun j => by
    fin_cases j <;> ext α β <;> fin_cases α <;> fin_cases β <;>
      (rw [Matrix.mul_apply]; simp_rw [Matrix.transpose_apply]
       simp only [complexTD3, truncId42, swijsenDUW, Matrix.zero_apply]
       change (∑ x : Fin 4, _) = _; rw [Fin.sum_univ_four]; norm_num)⟩

lemma swijsen_VV_gram (j : Fin 3) : (swijsenGV.dFactor j)ᵀ * swijsenGV.dFactor j =
  (swijsenS ^ 2) • 1 := by
  fin_cases j <;> ext α β <;> fin_cases α <;> fin_cases β <;>
    (rw [Matrix.mul_apply]; simp_rw [Matrix.transpose_apply]
     simp only [swijsenGV, swijsenDUV, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
     change (∑ x : Fin 4, _) = _; rw [Fin.sum_univ_four]; simp [sq])

lemma swijsen_WW_gram (j : Fin 3) : (swijsenGW.dFactor j)ᵀ * swijsenGW.dFactor j =
  (swijsenS ^ 2) • 1 := by
  fin_cases j <;> ext α β <;> fin_cases α <;> fin_cases β <;>
    (rw [Matrix.mul_apply]; simp_rw [Matrix.transpose_apply]
     simp only [swijsenGW, swijsenDUW, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
     change (∑ x : Fin 4, _) = _; rw [Fin.sum_univ_four]; simp [sq])

lemma swijsen_VW_gram (j : Fin 3) : (swijsenGV.dFactor j)ᵀ * swijsenGW.dFactor j =
  (swijsenS ^ 2) • Jmat2 j := by
  fin_cases j <;> ext α β <;> fin_cases α <;> fin_cases β <;>
    (rw [Matrix.mul_apply]; simp_rw [Matrix.transpose_apply]
     simp only [swijsenGV, swijsenGW, swijsenDUV, swijsenDUW, Jmat2, Matrix.smul_apply,
       smul_eq_mul]
     change (∑ x : Fin 4, _) = _; rw [Fin.sum_univ_four]; simp [sq])

lemma swijsen_WV_gram (j : Fin 3) : (swijsenGW.dFactor j)ᵀ * swijsenGV.dFactor j =
  (-swijsenS ^ 2) • Jmat2 j := by
  fin_cases j <;> ext α β <;> fin_cases α <;> fin_cases β <;>
    (rw [Matrix.mul_apply]; simp_rw [Matrix.transpose_apply]
     simp only [swijsenGV, swijsenGW, swijsenDUV, swijsenDUW, Jmat2, Matrix.smul_apply,
       smul_eq_mul]
     change (∑ x : Fin 4, _) = _; rw [Fin.sum_univ_four]; simp [sq])

lemma complexCore3_normSq : frobNormSq complexCore3 = 4 := by
  simp only [frobNormSq, frobInner, complexCore3]; rw [sum_tensorIdx3]
  simp [equivTensorIdx3_0, equivTensorIdx3_1, equivTensorIdx3_2, Fin.sum_univ_two]; norm_num

lemma swijsen_orthonormal :
    frobNormSq (gaugeToTangent complexTD3 swijsenGV) = 1 ∧
    frobNormSq (gaugeToTangent complexTD3 swijsenGW) = 1 ∧
    frobInner (gaugeToTangent complexTD3 swijsenGV) (gaugeToTangent complexTD3 swijsenGW) = 0 := by
  have hnorm_of : ∀ (g : TangentGauge complexTD3), g.dCore = 0 →
      (∀ j : Fin 3, (g.dFactor j)ᵀ * g.dFactor j = (swijsenS ^ 2) • 1) →
      frobNormSq (gaugeToTangent complexTD3 g) = 1 := by
    intro g hgc hgram
    rw [frobNormSq_gaugeToTangent complexTD3 g, hgc, (frobNormSq_eq_zero_iff 0).mpr rfl, zero_add]
    have hmode : ∀ j : Fin 3,
      matFrobSq (g.dFactor j * modeUnfold j complexTD3.core) = 4 * swijsenS ^ 2 := by
      intro j
      have h1 : matFrobSq (g.dFactor j * modeUnfold j complexTD3.core) =
          frobNormSq (tuckerProd complexCore3 (Function.update truncId42 j (g.dFactor j))) :=
        (frobNormSq_tuckerProd_update complexTD3 j (g.dFactor j)).symm
      rw [h1, frobNormSq, frobInner_tuckerProd]
      have hprod : ∀ α β : TensorIdx (![2, 2, 2] : Fin 3 → ℕ),
          (∏ k : Fin 3, ((Function.update truncId42 j (g.dFactor j) k)ᵀ *
            Function.update truncId42 j (g.dFactor j) k) (α k) (β k)) =
          swijsenS ^ 2 * (if α = β then 1 else 0) := by
        intro α β
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self,
          hgram j]
        have hrest : ∀ k ∈ Finset.univ.erase j,
            ((Function.update truncId42 j (g.dFactor j) k)ᵀ *
              Function.update truncId42 j (g.dFactor j) k) (α k) (β k) =
            (1 : Matrix _ _ ℝ) (α k) (β k) := fun k hk => by
          rw [Function.update_of_ne (Finset.mem_erase.mp hk).1, truncId42_orth k]
        rw [Finset.prod_congr rfl hrest]
        by_cases hαβ : α = β
        · subst hαβ; simp
        · rw [ite_eq_right hαβ, mul_zero]
          obtain ⟨k₀, hk₀⟩ : ∃ k₀, α k₀ ≠ β k₀ := by
            by_contra h; push Not at h; exact hαβ (funext h)
          by_cases hkj : k₀ = j
          · subst hkj; simp [Matrix.one_apply_ne hk₀]
          · have h0 : ∏ k ∈ Finset.univ.erase j, (1 : Matrix _ _ ℝ) (α k) (β k) = 0 :=
              Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkj,
                Finset.mem_univ k₀⟩) (Matrix.one_apply_ne hk₀)
            rw [h0, mul_zero]
      simp_rw [hprod]
      have hsum : ∑ α : TensorIdx (![2, 2, 2] : Fin 3 → ℕ),
        ∑ β : TensorIdx (![2, 2, 2] : Fin 3 → ℕ),
          complexCore3 α * complexCore3 β * (swijsenS ^ 2 * if α = β then 1 else 0) =
            swijsenS ^ 2 * frobNormSq complexCore3 := by
        rw [frobNormSq, frobInner, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_eq_single α]
        · simp; ring
        · intro β _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ α) h
      rw [hsum, complexCore3_normSq]; ring
    simp_rw [hmode]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, swijsenS_sq]; norm_num
  refine ⟨hnorm_of swijsenGV rfl swijsen_VV_gram, hnorm_of swijsenGW rfl swijsen_WW_gram, ?_⟩
  have hJ_skew : ∀ (k : Fin 3) (x y : Fin ((![2, 2, 2] : Fin 3 → ℕ) k)),
    Jmat2 k y x = -Jmat2 k x y :=
    fun k x y => by fin_cases k <;> fin_cases x <;> fin_cases y <;> simp [Jmat2]
  simp only [gaugeToTangent, swijsenGV, swijsenGW, tuckerProd_zero_core, zero_add]
  rw [frobInner_sum_left]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [frobInner_sum_right, Finset.sum_eq_single j]
  · rw [frobInner_tuckerProd]
    dsimp only [complexTD3]
    have hskew : ∀ α β : TensorIdx (![2, 2, 2] : Fin 3 → ℕ),
        complexCore3 α * complexCore3 β *
          (∏ k : Fin 3, ((Function.update truncId42 j (swijsenDUV j) k)ᵀ *
            Function.update truncId42 j (swijsenDUW j) k) (α k) (β k)) +
        complexCore3 β * complexCore3 α *
          (∏ k : Fin 3, ((Function.update truncId42 j (swijsenDUV j) k)ᵀ *
            Function.update truncId42 j (swijsenDUW j) k) (β k) (α k)) = 0 := by
      intro α β
      have htr : ∀ k : Fin 3,
          ((Function.update truncId42 j (swijsenDUV j) k)ᵀ *
            Function.update truncId42 j (swijsenDUW j) k) (β k) (α k) =
          (if k = j then -1 else 1) *
          ((Function.update truncId42 j (swijsenDUV j) k)ᵀ *
            Function.update truncId42 j (swijsenDUW j) k) (α k) (β k) := by
        intro k
        by_cases hkj : k = j
        · subst hkj
          simp only [Function.update_self, ↓reduceIte]
          have hvw := swijsen_VW_gram k
          dsimp only [swijsenGV, swijsenGW] at hvw
          rw [hvw]
          simp only [Matrix.smul_apply, smul_eq_mul, hJ_skew k (α k) (β k)]; ring
        · simp only [Function.update_of_ne hkj, truncId42_orth k, hkj, ↓reduceIte, one_mul,
            Matrix.one_apply]
          by_cases h : β k = α k
          · simp [h]
          · simp [h, Ne.symm h]
      have hprod : ∏ k : Fin 3, ((Function.update truncId42 j (swijsenDUV j) k)ᵀ *
            Function.update truncId42 j (swijsenDUW j) k) (β k) (α k) =
          -(∏ k : Fin 3, ((Function.update truncId42 j (swijsenDUV j) k)ᵀ *
            Function.update truncId42 j (swijsenDUW j) k) (α k) (β k)) := by
        rw [Finset.prod_congr rfl fun k _ => htr k, Finset.prod_mul_distrib]
        have hneg : (∏ k : Fin 3, if k = j then (-1 : ℝ) else 1) = -1 := by
          rw [Finset.prod_ite_eq' Finset.univ j]; simp
        rw [hneg]; ring
      rw [hprod]; ring
    have h2sum : 2 * ∑ α : TensorIdx (![2, 2, 2] : Fin 3 → ℕ),
      ∑ β : TensorIdx (![2, 2, 2] : Fin 3 → ℕ),
        complexCore3 α * complexCore3 β *
          ∏ k : Fin 3, ((Function.update truncId42 j (swijsenDUV j) k)ᵀ *
            Function.update truncId42 j (swijsenDUW j) k) (α k) (β k) = 0 := by
      calc 2 * ∑ α, ∑ β, complexCore3 α * complexCore3 β *
              ∏ k, ((Function.update truncId42 j (swijsenDUV j) k)ᵀ *
                Function.update truncId42 j (swijsenDUW j) k) (α k) (β k)
          = (∑ α, ∑ β, complexCore3 α * complexCore3 β *
              ∏ k, ((Function.update truncId42 j (swijsenDUV j) k)ᵀ *
                Function.update truncId42 j (swijsenDUW j) k) (α k) (β k)) +
            (∑ α, ∑ β, complexCore3 β * complexCore3 α *
              ∏ k, ((Function.update truncId42 j (swijsenDUV j) k)ᵀ *
                Function.update truncId42 j (swijsenDUW j) k) (β k) (α k)) := by
            rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
              (f := fun α β => complexCore3 β * complexCore3 α *
                ∏ k, ((Function.update truncId42 j (swijsenDUV j) k)ᵀ *
                  Function.update truncId42 j (swijsenDUW j) k) (β k) (α k))]; ring
        _ = ∑ α, ∑ β, (complexCore3 α * complexCore3 β *
              ∏ k, ((Function.update truncId42 j (swijsenDUV j) k)ᵀ *
                Function.update truncId42 j (swijsenDUW j) k) (α k) (β k) +
            complexCore3 β * complexCore3 α *
              ∏ k, ((Function.update truncId42 j (swijsenDUV j) k)ᵀ *
                Function.update truncId42 j (swijsenDUW j) k) (β k) (α k)) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun α _ => (Finset.sum_add_distrib).symm
        _ = 0 := Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => hskew α β
    linarith
  · intro k _ hkj
    exact frobInner_gaugeToTangent_orth_factors complexTD3 (Ne.symm hkj) (swijsenGV.dFactor j)
      (swijsenGW.dFactor k) (swijsenGV.orth j)
  · intro h; exact absurd (Finset.mem_univ j) h

lemma count_fin3_pairs (c : ℝ) :
    ∑ j : Fin 3, ∑ ℓ ∈ Finset.univ.erase j, ∑ j' : Fin 3, ∑ ℓ' ∈ Finset.univ.erase j',
      (if (j = j' ∧ ℓ = ℓ') ∨ (j = ℓ' ∧ ℓ = j') then c else 0) = 12 * c := by
  simp [Fin.sum_univ_three]; ring

lemma swijsen_core0 (ga gb : TangentGauge complexTD3) (ha : ga.dCore = 0) (hb : gb.dCore = 0)
    (j : Fin 3) : secondFundFormCorePart complexTD3 ga gb j = 0 := by
  ext idx
  have hm0' : modeUnfold j (0 : Tensor (![2, 2, 2] : Fin 3 → ℕ)) = 0 := rfl
  simp [secondFundFormCorePart, ha, hb, hm0', projRowsKer_zero, modeFold]

lemma swijsen_II_VV_WW :
    frobInner (secondFundForm (![2, 2, 2] : Fin 3 → ℕ) complexTensor3
        (gaugeToTangent complexTD3 swijsenGV) (gaugeToTangent complexTD3 swijsenGV))
      (secondFundForm (![2, 2, 2] : Fin 3 → ℕ) complexTensor3
        (gaugeToTangent complexTD3 swijsenGW) (gaugeToTangent complexTD3 swijsenGW)) = -1 / 3 := by
  have hm0 : (0 : ℕ) < 3 := by omega
  have hr1 : ∀ j : Fin 3, 1 ≤ (![2, 2, 2] : Fin 3 → ℕ) j := fun j => by fin_cases j <;> norm_num
  have hII_prod_VV_WW : ∀ (j ℓ j' ℓ' : Fin 3), ℓ ≠ j → ℓ' ≠ j' →
      frobInner (secondFundFormFactorPart complexTD3 swijsenGV swijsenGV j ℓ)
        (secondFundFormFactorPart complexTD3 swijsenGW swijsenGW j' ℓ') =
      if (j = j' ∧ ℓ = ℓ') ∨ (j = ℓ' ∧ ℓ = j') then -4 * swijsenS ^ 4 else 0 := by
    intro j ℓ j' ℓ' hℓj hℓ'j'
    by_cases hsame : (j = j' ∧ ℓ = ℓ') ∨ (j = ℓ' ∧ ℓ = j')
    · rw [ite_eq_left hsame]
      have hswap : secondFundFormFactorPart complexTD3 swijsenGW swijsenGW j' ℓ' =
          secondFundFormFactorPart complexTD3 swijsenGW swijsenGW j ℓ := by
        rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · simp only [secondFundFormFactorPart]; congr 1; exact Function.update_comm hℓj _ _ _
      rw [hswap, secondFundFormFactorPart, secondFundFormFactorPart, frobInner_tuckerProd]
      have hprod_eq : ∀ α β : TensorIdx (![2, 2, 2] : Fin 3 → ℕ),
          (∏ k : Fin 3,
            ((Function.update (Function.update complexTD3.factor j (swijsenGV.dFactor j)) ℓ
            (swijsenGV.dFactor ℓ) k)ᵀ *
            Function.update (Function.update complexTD3.factor j (swijsenGW.dFactor j)) ℓ
              (swijsenGW.dFactor ℓ) k) (α k) (β k)) =
          swijsenS ^ 4 * ∏ k : Fin 3,
            (if k = j ∨ k = ℓ then Jmat2 k (α k) (β k) else (1 : Matrix _ _ ℝ) (α k) (β k)) := by
        intro α β
        have hmem : ℓ ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hℓj, Finset.mem_univ ℓ⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase (Finset.univ.erase j) _ hmem,
          ← Finset.mul_prod_erase Finset.univ (fun k =>
            if k = j ∨
            k = ℓ then Jmat2 k (α k) (β k) else (1 : Matrix _ _ ℝ) (α k) (β k)) (Finset.mem_univ j),
          ← Finset.mul_prod_erase (Finset.univ.erase j) (fun k =>
            if k = j ∨ k = ℓ then Jmat2 k (α k) (β k) else (1 : Matrix _ _ ℝ) (α k) (β k)) hmem]
        simp only [Function.update_self, Function.update_of_ne hℓj.symm]
        rw [swijsen_VW_gram j, swijsen_VW_gram ℓ]
        have hrest : ∀ k ∈ (Finset.univ.erase j).erase ℓ,
            ((Function.update (Function.update complexTD3.factor j (swijsenGV.dFactor j)) ℓ
              (swijsenGV.dFactor ℓ) k)ᵀ *
              Function.update (Function.update complexTD3.factor j (swijsenGW.dFactor j)) ℓ
                (swijsenGW.dFactor ℓ) k) (α k) (β k) =
            (if k = j ∨ k = ℓ then Jmat2 k (α k) (β k) else (1 : Matrix _ _ ℝ) (α k) (β k)) :=
              fun k hk => by
          have hkℓ := (Finset.mem_erase.mp hk).1
          have hkj := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp only [Function.update_of_ne hkℓ, Function.update_of_ne hkj, complexTD3.orthonormal k,
            ite_eq_right (not_or.mpr ⟨hkj, hkℓ⟩)]
        rw [Finset.prod_congr rfl hrest]
        simp only [Matrix.smul_apply, smul_eq_mul, true_or, or_true, ↓reduceIte]; ring
      simp_rw [hprod_eq]
      have hpull : ∑ α, ∑ β, complexCore3 α * complexCore3 β *
            (swijsenS ^ 4 * ∏ k, if k = j ∨
              k = ℓ then Jmat2 k (α k) (β k) else (1 : Matrix _ _ ℝ) (α k) (β k)) =
          swijsenS ^ 4 * ∑ α, ∑ β, complexCore3 α * complexCore3 β *
            ∏ k, if k = j ∨ k = ℓ then Jmat2 k (α k) (β k) else (1 : Matrix _ _ ℝ) (α k) (β k) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => by ring
      dsimp only [complexTD3]
      rw [hpull, complexCore3_JJ_contract j ℓ hℓj.symm]; ring
    · rw [ite_eq_right hsame]
      have hex : (j ≠ j' ∧ j ≠ ℓ') ∨ (ℓ ≠ j' ∧ ℓ ≠ ℓ') := by
        by_contra h; push Not at h
        rcases h with ⟨h1, h2⟩
        by_cases hj1 : j = j'
        · have hℓ2 : ℓ = ℓ' := by
            by_cases hℓ1 : ℓ = j'
            · exact absurd (hℓ1.trans hj1.symm) hℓj
            · exact h2 hℓ1
          exact hsame (Or.inl ⟨hj1, hℓ2⟩)
        · have hj2 : j = ℓ' := h1 hj1
          have hℓ1 : ℓ = j' := by
            by_contra hne
            exact hℓj ((h2 hne).trans hj2.symm)
          exact hsame (Or.inr ⟨hj2, hℓ1⟩)
      rcases hex with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine frobInner_tuckerProd_eq_zero_of_orth _ _ _ _ j ?_
        rw [Function.update_of_ne hℓj.symm, Function.update_self, Function.update_of_ne h2,
          Function.update_of_ne h1]
        have hT :=
          congrArg Matrix.transpose (swijsenGV.orth j); simpa [Matrix.transpose_mul] using hT
      · refine frobInner_tuckerProd_eq_zero_of_orth _ _ _ _ ℓ ?_
        rw [Function.update_self, Function.update_of_ne h2, Function.update_of_ne h1]
        have hT :=
          congrArg Matrix.transpose (swijsenGV.orth ℓ); simpa [Matrix.transpose_mul] using hT
  rw [secondFundForm_eq_gauge hm0 hr1 complexTensor3_mem complexTD3 swijsenGV swijsenGV,
    secondFundForm_eq_gauge hm0 hr1 complexTensor3_mem complexTD3 swijsenGW swijsenGW,
    secondFundFormGauge, secondFundFormGauge,
    Finset.sum_eq_zero fun j _ => swijsen_core0 swijsenGV swijsenGV rfl rfl j,
    Finset.sum_eq_zero fun j _ => swijsen_core0 swijsenGW swijsenGW rfl rfl j, zero_add, zero_add]
  simp_rw [frobInner_sum_left, frobInner_sum_right]
  have hsum : ∑ j : Fin 3, ∑ ℓ ∈ Finset.univ.erase j, ∑ j' : Fin 3, ∑ ℓ' ∈ Finset.univ.erase j',
      frobInner (secondFundFormFactorPart complexTD3 swijsenGV swijsenGV j ℓ)
        (secondFundFormFactorPart complexTD3 swijsenGW swijsenGW j' ℓ') =
      ∑ j : Fin 3, ∑ ℓ ∈ Finset.univ.erase j, ∑ j' : Fin 3, ∑ ℓ' ∈ Finset.univ.erase j',
        (if (j = j' ∧ ℓ = ℓ') ∨ (j = ℓ' ∧ ℓ = j') then -4 * swijsenS ^ 4 else 0) :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ℓ hℓ =>
      Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun ℓ' hℓ' =>
        hII_prod_VV_WW j ℓ j' ℓ' (Finset.mem_erase.mp hℓ).1 (Finset.mem_erase.mp hℓ').1
  rw [hsum, count_fin3_pairs]
  have hs4 : swijsenS ^ 4 = 1 / 144 := by
    have : swijsenS ^ 4 = (swijsenS ^ 2) ^ 2 := by ring
    rw [this, swijsenS_sq]; norm_num
  rw [hs4]; norm_num

lemma swijsen_II_VW_VW :
    frobNormSq (secondFundForm (![2, 2, 2] : Fin 3 → ℕ) complexTensor3
        (gaugeToTangent complexTD3 swijsenGV) (gaugeToTangent complexTD3 swijsenGW)) = 1 / 3 := by
  have hm0 : (0 : ℕ) < 3 := by omega
  have hr1 : ∀ j : Fin 3, 1 ≤ (![2, 2, 2] : Fin 3 → ℕ) j := fun j => by fin_cases j <;> norm_num
  have hII_prod_VW_VW : ∀ (j ℓ j' ℓ' : Fin 3), ℓ ≠ j → ℓ' ≠ j' →
      frobInner (secondFundFormFactorPart complexTD3 swijsenGV swijsenGW j ℓ)
        (secondFundFormFactorPart complexTD3 swijsenGV swijsenGW j' ℓ') =
      if (j = j' ∧ ℓ = ℓ') ∨ (j = ℓ' ∧ ℓ = j') then 4 * swijsenS ^ 4 else 0 := by
    intro j ℓ j' ℓ' hℓj hℓ'j'
    by_cases hsame : (j = j' ∧ ℓ = ℓ') ∨ (j = ℓ' ∧ ℓ = j')
    · rw [ite_eq_left hsame]
      rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [secondFundFormFactorPart, frobInner_tuckerProd]
        have hprod_eq : ∀ α β : TensorIdx (![2, 2, 2] : Fin 3 → ℕ),
            (∏ k : Fin 3,
              ((Function.update (Function.update complexTD3.factor j (swijsenGV.dFactor j)) ℓ
              (swijsenGW.dFactor ℓ) k)ᵀ *
              Function.update (Function.update complexTD3.factor j (swijsenGV.dFactor j)) ℓ
                (swijsenGW.dFactor ℓ) k) (α k) (β k)) =
            swijsenS ^ 4 * (if α = β then 1 else 0) := by
          intro α β
          have hmem : ℓ ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hℓj, Finset.mem_univ ℓ⟩
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase (Finset.univ.erase j) _ hmem]
          simp only [Function.update_self, Function.update_of_ne hℓj.symm]
          rw [swijsen_VV_gram j, swijsen_WW_gram ℓ]
          have hrest : ∀ k ∈ (Finset.univ.erase j).erase ℓ,
              ((Function.update (Function.update complexTD3.factor j (swijsenGV.dFactor j)) ℓ
                (swijsenGW.dFactor ℓ) k)ᵀ *
                Function.update (Function.update complexTD3.factor j (swijsenGV.dFactor j)) ℓ
                  (swijsenGW.dFactor ℓ) k) (α k) (β k) =
              (1 : Matrix _ _ ℝ) (α k) (β k) := fun k hk => by
            have hkℓ := (Finset.mem_erase.mp hk).1
            have hkj := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp only [Function.update_of_ne hkℓ, Function.update_of_ne hkj,
              complexTD3.orthonormal k]
          rw [Finset.prod_congr rfl hrest]
          by_cases hαβ : α = β
          · subst hαβ; simp; ring
          · rw [ite_eq_right hαβ, mul_zero]
            obtain ⟨k₀, hk₀⟩ : ∃ k₀, α k₀ ≠ β k₀ := by
              by_contra h; push Not at h; exact hαβ (funext h)
            by_cases hkj : k₀ = j
            · subst hkj; simp [Matrix.one_apply_ne hk₀]
            · by_cases hkℓ : k₀ = ℓ
              · subst hkℓ; simp [Matrix.one_apply_ne hk₀]
              · have h0 : ∏ k ∈ (Finset.univ.erase j).erase ℓ, (1 : Matrix _ _ ℝ) (α k) (β k) = 0 :=
                  Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkℓ,
                    Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k₀⟩⟩)
                    (Matrix.one_apply_ne hk₀)
                rw [h0, mul_zero, mul_zero]
        simp_rw [hprod_eq]
        have hsum : ∑ α, ∑ β,
          complexCore3 α * complexCore3 β * (swijsenS ^ 4 * if α = β then 1 else 0) =
            swijsenS ^ 4 * frobNormSq complexCore3 := by
          rw [frobNormSq, frobInner, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_eq_single α]
          · simp; ring
          · intro β _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ α) h
        dsimp only [complexTD3]
        rw [hsum, complexCore3_normSq]; ring
      · rw [secondFundFormFactorPart, secondFundFormFactorPart, frobInner_tuckerProd]
        have hprod_eq : ∀ α β : TensorIdx (![2, 2, 2] : Fin 3 → ℕ),
            (∏ k : Fin 3,
              ((Function.update (Function.update complexTD3.factor j (swijsenGV.dFactor j)) ℓ
              (swijsenGW.dFactor ℓ) k)ᵀ *
              Function.update (Function.update complexTD3.factor ℓ (swijsenGV.dFactor ℓ)) j
                (swijsenGW.dFactor j) k) (α k) (β k)) =
            (-swijsenS ^ 4) * ∏ k : Fin 3,
              (if k = j ∨ k = ℓ then Jmat2 k (α k) (β k) else (1 : Matrix _ _ ℝ) (α k) (β k)) := by
          intro α β
          have hmem : ℓ ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hℓj, Finset.mem_univ ℓ⟩
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase (Finset.univ.erase j) _ hmem,
            ← Finset.mul_prod_erase Finset.univ (fun k =>
              if k = j ∨
              k = ℓ then Jmat2 k (α k) (β k) else (1 :
              Matrix _ _ ℝ) (α k) (β k)) (Finset.mem_univ j),
            ← Finset.mul_prod_erase (Finset.univ.erase j) (fun k =>
              if k = j ∨ k = ℓ then Jmat2 k (α k) (β k) else (1 : Matrix _ _ ℝ) (α k) (β k)) hmem]
          simp only [Function.update_self, Function.update_of_ne hℓj,
            Function.update_of_ne hℓj.symm]
          rw [swijsen_VW_gram j, swijsen_WV_gram ℓ]
          have hrest : ∀ k ∈ (Finset.univ.erase j).erase ℓ,
              ((Function.update (Function.update complexTD3.factor j (swijsenGV.dFactor j)) ℓ
                (swijsenGW.dFactor ℓ) k)ᵀ *
                Function.update (Function.update complexTD3.factor ℓ (swijsenGV.dFactor ℓ)) j
                  (swijsenGW.dFactor j) k) (α k) (β k) =
              (if k = j ∨ k = ℓ then Jmat2 k (α k) (β k) else (1 : Matrix _ _ ℝ) (α k) (β k)) :=
                fun k hk => by
            have hkℓ := (Finset.mem_erase.mp hk).1
            have hkj := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp only [Function.update_of_ne hkℓ, Function.update_of_ne hkj,
              complexTD3.orthonormal k,
              ite_eq_right (not_or.mpr ⟨hkj, hkℓ⟩)]
          rw [Finset.prod_congr rfl hrest]
          simp only [Matrix.smul_apply, smul_eq_mul, true_or, or_true, ↓reduceIte]; ring
        simp_rw [hprod_eq]
        have hpull : ∑ α, ∑ β, complexCore3 α * complexCore3 β *
              ((-swijsenS ^ 4) * ∏ k, if k = j ∨
                k = ℓ then Jmat2 k (α k) (β k) else (1 : Matrix _ _ ℝ) (α k) (β k)) =
            (-swijsenS ^ 4) * ∑ α, ∑ β, complexCore3 α * complexCore3 β *
              ∏ k, if k = j ∨ k = ℓ then Jmat2 k (α k) (β k) else (1 : Matrix _ _ ℝ) (α k) (β k) :=
                by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => by ring
        dsimp only [complexTD3]
        rw [hpull, complexCore3_JJ_contract j ℓ hℓj.symm]; ring
    · rw [ite_eq_right hsame]
      have hex : (j ≠ j' ∧ j ≠ ℓ') ∨ (ℓ ≠ j' ∧ ℓ ≠ ℓ') := by
        by_contra h; push Not at h
        rcases h with ⟨h1, h2⟩
        by_cases hj1 : j = j'
        · have hℓ2 : ℓ = ℓ' := by
            by_cases hℓ1 : ℓ = j'
            · exact absurd (hℓ1.trans hj1.symm) hℓj
            · exact h2 hℓ1
          exact hsame (Or.inl ⟨hj1, hℓ2⟩)
        · have hj2 : j = ℓ' := h1 hj1
          have hℓ1 : ℓ = j' := by
            by_contra hne
            exact hℓj ((h2 hne).trans hj2.symm)
          exact hsame (Or.inr ⟨hj2, hℓ1⟩)
      rcases hex with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine frobInner_tuckerProd_eq_zero_of_orth _ _ _ _ j ?_
        rw [Function.update_of_ne hℓj.symm, Function.update_self, Function.update_of_ne h2,
          Function.update_of_ne h1]
        have hT :=
          congrArg Matrix.transpose (swijsenGV.orth j); simpa [Matrix.transpose_mul] using hT
      · refine frobInner_tuckerProd_eq_zero_of_orth _ _ _ _ ℓ ?_
        rw [Function.update_self, Function.update_of_ne h2, Function.update_of_ne h1]
        have hT :=
          congrArg Matrix.transpose (swijsenGW.orth ℓ); simpa [Matrix.transpose_mul] using hT
  rw [frobNormSq, secondFundForm_eq_gauge hm0 hr1 complexTensor3_mem complexTD3 swijsenGV swijsenGW,
    secondFundFormGauge, Finset.sum_eq_zero fun j _ =>
      swijsen_core0 swijsenGV swijsenGW rfl rfl j, zero_add]
  simp_rw [frobInner_sum_left, frobInner_sum_right]
  have hsum : ∑ j : Fin 3, ∑ ℓ ∈ Finset.univ.erase j, ∑ j' : Fin 3, ∑ ℓ' ∈ Finset.univ.erase j',
      frobInner (secondFundFormFactorPart complexTD3 swijsenGV swijsenGW j ℓ)
        (secondFundFormFactorPart complexTD3 swijsenGV swijsenGW j' ℓ') =
      ∑ j : Fin 3, ∑ ℓ ∈ Finset.univ.erase j, ∑ j' : Fin 3, ∑ ℓ' ∈ Finset.univ.erase j',
        (if (j = j' ∧ ℓ = ℓ') ∨ (j = ℓ' ∧ ℓ = j') then 4 * swijsenS ^ 4 else 0) :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ℓ hℓ =>
      Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun ℓ' hℓ' =>
        hII_prod_VW_VW j ℓ j' ℓ' (Finset.mem_erase.mp hℓ).1 (Finset.mem_erase.mp hℓ').1
  rw [hsum, count_fin3_pairs]
  have hs4 : swijsenS ^ 4 = 1 / 144 := by
    have : swijsenS ^ 4 = (swijsenS ^ 2) ^ 2 := by ring
    rw [this, swijsenS_sq]; norm_num
  rw [hs4]; norm_num

/-- **Explicit Breakdown of Swijsen's `-1 / σ_min²` Curvature Lower Bound at General Rank:**
On `M_{(2,2,2)} ⊂ ℝ^{4×4×4}` at the complex-Segre core `C^(3)_{a,b,c} = Re(i^{a+b+c})`
(`σ_min(T₀)² = 2`), there exist explicit orthonormal tangent vectors `V, W ∈ T_{T₀} M_{(2,2,2)}`
with `K_{T₀}(V, W) = -4 / (3 σ_min(T₀)²) = -2/3 < -1 / σ_min(T₀)² = -1/2`. -/
theorem swijsen_bound_failure_witness :
    ∃ (T₀ V W : Tensor (![4, 4, 4] : Fin 3 → ℕ)),
      T₀ ∈ tuckerManifold (![2, 2, 2] : Fin 3 → ℕ) ∧
      V ∈ tangentSpace (![2, 2, 2] : Fin 3 → ℕ) T₀ ∧
      W ∈ tangentSpace (![2, 2, 2] : Fin 3 → ℕ) T₀ ∧
      frobNormSq V = 1 ∧ frobNormSq W = 1 ∧ frobInner V W = 0 ∧
      sectionalCurvature (![2, 2, 2] : Fin 3 → ℕ) T₀ V W =
        -(4 / (3 * sigmaMin (by omega : 0 < 3) T₀ ^ 2)) ∧
      sectionalCurvature (![2, 2, 2] : Fin 3 → ℕ) T₀ V W <
        -(1 / sigmaMin (by omega : 0 < 3) T₀ ^ 2) := by
  have hm0 : (0 : ℕ) < 3 := by omega
  have hr1 : ∀ j : Fin 3, 1 ≤ (![2, 2, 2] : Fin 3 → ℕ) j := fun j => by fin_cases j <;> norm_num
  let V := gaugeToTangent complexTD3 swijsenGV
  let W := gaugeToTangent complexTD3 swijsenGW
  have hsmin : sigmaMin hm0 complexTensor3 = Real.sqrt 2 :=
    sigmaMin_eq_of_core_gram hm0 hr1 complexTD3 (Real.sqrt_pos.mpr two_pos) fun j => by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      exact complexCore3_gram j
  have hsmin_sq : sigmaMin hm0 complexTensor3 ^ 2 = 2 := by
    rw [hsmin, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hV_mem : V ∈ tangentSpace (![2, 2, 2] : Fin 3 → ℕ) complexTensor3 := by
    rw [tangentSpace_eq_tuckerTangentSubspace hm0 hr1 complexTensor3_mem complexTD3];
      exact ⟨swijsenGV, rfl⟩
  have hW_mem : W ∈ tangentSpace (![2, 2, 2] : Fin 3 → ℕ) complexTensor3 := by
    rw [tangentSpace_eq_tuckerTangentSubspace hm0 hr1 complexTensor3_mem complexTD3];
      exact ⟨swijsenGW, rfl⟩
  obtain ⟨hV_norm, hW_norm, hVW_orth⟩ := swijsen_orthonormal
  have hK_val : sectionalCurvature (![2, 2, 2] : Fin 3 → ℕ) complexTensor3 V W = -2 / 3 := by
    rw [sectionalCurvature, swijsen_II_VV_WW, swijsen_II_VW_VW]; norm_num
  refine ⟨complexTensor3, V, W, complexTensor3_mem, hV_mem, hW_mem, hV_norm, hW_norm, hVW_orth, ?_,
    ?_⟩
  · rw [hK_val, hsmin_sq]; norm_num
  · rw [hK_val, hsmin_sq]; norm_num

end ComplementaryTheorems

end SolveAll.TuckerManifoldIntrinsicCRLB

/-! ## Master Audited Theorem: `SolveAll.TuckerManifoldIntrinsicCRLB` -/

open SolveAll.TuckerManifoldIntrinsicCRLB in
/-- **Master Theorem — General-Rank Intrinsic Cramér–Rao Lower Bound and Curvature Geometry on
Tucker Manifolds:**
For arbitrary order `m ≥ 2`, ambient dimensions `d = (d_1, ..., d_m)`, feasible multilinear rank
`r = (r_1, ..., r_m)` with `1 ≤ r_j ≤ d_j`, base tensor `T₀ ∈ M_r`, linear functional query `I`,
sample size `n ≥ 1`, and Gaussian noise scale `σ > 0`, establishes simultaneously:
1. **Part I (Exact nonasymptotic 1st-order CRLB):** Every locally unbiased `L²(P_{T₀})` estimator
`g`
   satisfies `Var_{T₀}(g) ≥ (σ² d* / n) ‖P_{T₀}(I)‖_F²` with zero `(1 - o(1))` curvature loss and
   zero incoherence or SNR assumptions.
2. **Exact Attainment:** The explicit locally unbiased affine estimator `g_loc` is `L²(P_{T₀})`,
   unbiased at `T₀`, locally unbiased at `T₀`, and attains `(σ² d* / n) ‖P_{T₀}(I)‖_F²` with
   equality.
3. **Part II (Exact nonasymptotic curvature-tightened 2nd-order Bhattacharyya CRLB):** Every
globally
   unbiased `L²(P_{T₀})` estimator `g` and all `V, W ∈ T_{T₀} M_r` satisfy the exact
   extrinsic-curvature
   tightening `Var_{T₀}(g) ≥ (σ² d* / n) ‖P_{T₀}(I)‖_F² + ⟨II_{T₀}(V, W), I⟩² / ( (n/(σ²
   d*))‖II_{T₀}(V, W)‖_F² + (2n/(σ⁴ d*))‖V ⊙ W‖_F² + (n(n-1)/(σ⁴ (d*)²))(‖V‖_F² ‖W‖_F² + ⟨V, W⟩²)
   )`.
4. **Canonical Extrinsic Geometry:** `tangentSpace r T₀` equals the exact geometric tangent space of
   smooth curves in `M_r`, and `secondFundForm r T₀` equals the exact normal acceleration of every
   smooth curve in `M_r` through `T₀`.
5. **Universal Minimality and Non-Positive Ricci Curvature:** `M_r` is a minimal submanifold
   (`tr II_{T₀} = 0`) with universally non-positive Ricci curvature (`Ric_{T₀}(V, V) ≤ 0`).
6. **Universal Dimension- and Rank-Free Curvature Envelope:** Exact universal bounds on
`‖II_{T₀}(V, W)‖_F²`,
   sectional curvature `K_{T₀}(V, W) ∈ [-4m / ((m + 1) σ_min²), 2m / ((m + 1) σ_min²)]`, and the
   Riemann curvature 4-tensor `|⟨R_{T₀}(X, Y)Z, W⟩| ≤ (4m / ((m + 1) σ_min²)) ‖X‖‖Y‖‖Z‖‖W‖`.
7. **Exact Rank-1 Specialization (Swijsen 2022, Cor. 6.2.4):** When `r_j = 1` for all `j`,
   `-1 / ‖T₀‖_F² ≤ K_{T₀}(V, W) ≤ 0` for all unit tangent vectors `V, W`. -/
theorem SolveAll.TuckerManifoldIntrinsicCRLB
    (m : ℕ) (hm : 2 ≤ m) (d r : Fin m → ℕ)
    (hr1 : ∀ j, 1 ≤ r j) (hr2 : ∀ j, r j ≤ d j)
    (T₀ : Tensor d) (hT₀ : T₀ ∈ tuckerManifold r)
    (I : Tensor d) (n : ℕ) (hn : 1 ≤ n) (σ : ℝ) (hσ : 0 < σ) :
    -- (1) Part I: Exact nonasymptotic 1st-order constrained CRLB (all locally unbiased L²
    -- estimators)
    (∀ g : Sample d n → ℝ, IsL2 T₀ σ g → IsLocallyUnbiased r T₀ I n σ g →
      (σ ^ 2 * (dStar d : ℝ) / (n : ℝ)) * frobNormSq (projTangent r T₀ I) ≤ var T₀ σ g) ∧
    -- (2) Exact attainment of Part I by an explicit locally unbiased L² estimator
    (∃ g_loc : Sample d n → ℝ,
      IsL2 T₀ σ g_loc ∧
      expect T₀ σ g_loc = frobInner T₀ I ∧
      IsLocallyUnbiased r T₀ I n σ g_loc ∧
      var T₀ σ g_loc = (σ ^ 2 * (dStar d : ℝ) / (n : ℝ)) * frobNormSq (projTangent r T₀ I)) ∧
    -- (3) Part II: Exact nonasymptotic curvature-tightened 2nd-order Bhattacharyya CRLB (globally
    -- unbiased)
    (∀ g : Sample d n → ℝ, IsL2 T₀ σ g → IsUnbiased r I n σ g →
      ∀ V W : Tensor d, V ∈ tangentSpace r T₀ → W ∈ tangentSpace r T₀ →
        (σ ^ 2 * (dStar d : ℝ) / (n : ℝ)) * frobNormSq (projTangent r T₀ I) +
          (frobInner (secondFundForm r T₀ V W) I) ^ 2 /
            (((n : ℝ) / (σ ^ 2 * (dStar d : ℝ))) * frobNormSq (secondFundForm r T₀ V W) +
             (2 * (n : ℝ) / (σ ^ 4 * (dStar d : ℝ))) * frobNormSq (hadamard V W) +
             ((n : ℝ) * ((n : ℝ) - 1) / (σ ^ 4 * (dStar d : ℝ) ^ 2)) *
               (frobNormSq V * frobNormSq W + (frobInner V W) ^ 2)) ≤
          var T₀ σ g) ∧
    -- (4) Exact geometric tangent space & canonical curve-independent second fundamental form
    ((∀ V : Tensor d, V ∈ tangentSpace r T₀ ↔ V ∈ geometricTangentSet r T₀) ∧
     (∀ γ : ℝ → Tensor d, IsSmoothCurveIn r T₀ γ →
        projNormal r T₀ (deriv (deriv γ) 0) = secondFundForm r T₀ (deriv γ 0) (deriv γ 0))) ∧
    -- (5) Universal minimality (mean curvature = 0) & non-positive Ricci curvature
    (∀ (k : ℕ) (e : Fin k → Tensor d),
      (∀ a, e a ∈ tangentSpace r T₀) →
      (∀ a b, frobInner (e a) (e b) = if a = b then 1 else 0) →
      Submodule.span ℝ (Set.range e) = tangentSpace r T₀ →
        (∑ a : Fin k, secondFundForm r T₀ (e a) (e a) = 0) ∧
        (∀ V : Tensor d, ricciCurvature r T₀ e V ≤ 0)) ∧
    -- (6) Universal dimension- and rank-free bounds on ‖II‖, sectional curvature K, and Riemann
    -- 4-tensor R
    ((∀ V W : Tensor d, V ∈ tangentSpace r T₀ → W ∈ tangentSpace r T₀ →
        frobNormSq (secondFundForm r T₀ V W) ≤
          (2 * (m : ℝ) / (((m : ℝ) + 1) * sigmaMin (by omega : 0 < m) T₀ ^ 2)) *
            frobNormSq V * frobNormSq W) ∧
     (∀ V W : Tensor d, V ∈ tangentSpace r T₀ → W ∈ tangentSpace r T₀ →
        frobNormSq V = 1 → frobNormSq W = 1 →
        -(4 * (m : ℝ) / (((m : ℝ) + 1) * sigmaMin (by omega : 0 < m) T₀ ^ 2)) ≤
          sectionalCurvature r T₀ V W ∧
        sectionalCurvature r T₀ V W ≤
          2 * (m : ℝ) / (((m : ℝ) + 1) * sigmaMin (by omega : 0 < m) T₀ ^ 2)) ∧
     (∀ X Y Z W : Tensor d,
        X ∈ tangentSpace r T₀ → Y ∈ tangentSpace r T₀ →
        Z ∈ tangentSpace r T₀ → W ∈ tangentSpace r T₀ →
        |riemannCurvature r T₀ X Y Z W| ≤
          (4 * (m : ℝ) / (((m : ℝ) + 1) * sigmaMin (by omega : 0 < m) T₀ ^ 2)) *
            frobNorm X * frobNorm Y * frobNorm Z * frobNorm W)) ∧
    -- (7) Exact rank-1 specialization (Swijsen 2022, Cor. 6.2.4)
    ((∀ j, r j = 1) →
      ∀ V W : Tensor d, V ∈ tangentSpace r T₀ → W ∈ tangentSpace r T₀ →
        frobNormSq V = 1 → frobNormSq W = 1 →
        -(1 / frobNormSq T₀) ≤ sectionalCurvature r T₀ V W ∧
        sectionalCurvature r T₀ V W ≤ 0) := by
  have hm0 : 0 < m := by omega
  have hm1 : 1 ≤ m := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hgL2 hloc
    exact firstOrder_crlb_locallyUnbiased hm hr1 hr2 hT₀ I hn hσ hgL2 hloc
  · exact ⟨oracleEst r T₀ I n, firstOrder_crlb_attained hm hr1 hr2 hT₀ I hn hσ⟩
  · intro g hgL2 hunb V W hV hW
    exact secondOrder_bhattacharyya_crlb hm hr1 hr2 hT₀ I hn hσ hgL2 hunb hV hW
  · exact ⟨fun V => mem_tangentSpace_iff_geometric hm0 hr1 hT₀ V,
      fun γ hγ => secondFundForm_eq_normal_accel hm0 hr1 hT₀ hγ⟩
  · intro k e he_mem he_orth he_span
    exact ⟨tuckerManifold_minimal hm0 hr1 hT₀ e he_mem he_orth he_span,
      fun V => tuckerManifold_ricci_nonpos hm0 hr1 hT₀ e he_mem he_orth he_span V⟩
  · exact ⟨fun V W hV hW => secondFundForm_normSq_le hm1 hr1 hT₀ hV hW,
      fun V W hV hW hV1 hW1 => sectionalCurvature_bounds hm1 hr1 hT₀ hV hW hV1 hW1,
      fun X Y Z W hX hY hZ hW => riemannCurvature_bound hm1 hr1 hT₀ hX hY hZ hW⟩
  · intro hr_eq1 V W hV hW hV1 hW1
    exact rankOne_sectionalCurvature_bounds hm1 hr_eq1 hT₀ hV hW hV1 hW1


end

end Papers.tucker_crlb
