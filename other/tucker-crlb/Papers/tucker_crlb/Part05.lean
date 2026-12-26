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

public import Papers.tucker_crlb.Part04

/-!
# General-Rank Intrinsic Cramér–Rao Lower Bounds and Curvature Geometry on Tucker Manifolds (Part
5)

Part 5 of 13 of the Lean 4 formalization of Hexagon `2612.01057v1`.
-/

namespace Papers.tucker_crlb

@[expose] public section

open scoped BigOperators Matrix ENNReal
open Finset Filter Topology
namespace SolveAll.TuckerManifoldIntrinsicCRLB
section TuckerGeometry
variable {m : ℕ} {d : Fin m → ℕ}

/-- **Universal Dimension- and Rank-Free Bound on the Second Fundamental Form `II_{T₀}`:**
`‖II_{T₀}(V, W)‖_F² ≤ (2m / ((m + 1) σ_min(T₀)²)) ‖V‖_F² ‖W‖_F²`
for all `m ≥ 1`, all `d_j`, all feasible multilinear ranks `r_j ≥ 1`, all `T₀ ∈ M_r`,
and all `V, W ∈ T_{T₀} M_r`. -/
theorem secondFundForm_normSq_le {r : Fin m → ℕ} (hm : 1 ≤ m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r)
    {V W : Tensor d} (hV : V ∈ tangentSpace r T₀) (hW : W ∈ tangentSpace r T₀) :
    frobNormSq (secondFundForm r T₀ V W) ≤
      (2 * (m : ℝ) / (((m : ℝ) + 1) * sigmaMin (Nat.lt_of_lt_of_le Nat.zero_lt_one hm) T₀ ^ 2)) *
        frobNormSq V * frobNormSq W := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one hm
  obtain ⟨td⟩ := exists_tuckerDecomp hT₀
  rw [tangentSpace_eq_tuckerTangentSubspace hm0 hr hT₀ td] at hV hW
  rcases hV with ⟨g₁, rfl⟩
  rcases hW with ⟨g₂, rfl⟩
  rw [secondFundForm_eq_gauge hm0 hr hT₀ td g₁ g₂]
  set s := sigmaMin hm0 T₀
  have hs_pos : 0 < s := sigmaMin_pos hm0 hr hT₀
  -- Pairwise orthogonality of the m core parts A_j ∈ H_{j} and (m choose 2) factor parts B_{j,ℓ}
  -- ∈ E_{j,ℓ}
  let A : Fin m → Tensor d := fun j => secondFundFormCorePart td g₁ g₂ j
  let B : Fin m → Fin m → Tensor d := fun j ℓ =>
    secondFundFormFactorPart td g₁ g₂ j ℓ + secondFundFormFactorPart td g₁ g₂ ℓ j
  -- Rewrite secondFundFormGauge td g₁ g₂ = ∑ j, A j + ∑ j, ∑ ℓ > j, B j ℓ
  have hrewrite : secondFundFormGauge td g₁ g₂ =
      (∑ j : Fin m, A j) +
      ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ), B j ℓ := by
    simp only [secondFundFormGauge, A, B]
    refine congrArg₂ (· + ·) rfl ?_
    have hsplit : ∀ j : Fin m, ∑ ℓ ∈ Finset.univ.erase j, secondFundFormFactorPart td g₁ g₂ j ℓ =
        (∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ), secondFundFormFactorPart td g₁ g₂ j ℓ) +
        (∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ < j), secondFundFormFactorPart td g₁ g₂ j ℓ) := by
      intro j
      have hdisj :
        Disjoint (Finset.univ.filter (fun ℓ => j < ℓ)) (Finset.univ.filter (fun ℓ => ℓ < j)) := by
        rw [Finset.disjoint_left]; intro ℓ h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact lt_asymm h1 h2
      have hun : Finset.univ.filter (fun ℓ => j < ℓ) ∪ Finset.univ.filter (fun ℓ => ℓ < j) =
          Finset.univ.erase j := by
        ext ℓ; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, and_true]
        exact ⟨fun h => h.elim (fun hlt => ne_of_gt hlt) (fun hlt => ne_of_lt hlt),
          fun hne => lt_or_gt_of_ne hne |>.symm⟩
      rw [← hun, Finset.sum_union hdisj]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap : ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ < j),
        secondFundFormFactorPart td g₁ g₂ j ℓ =
        ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ),
        secondFundFormFactorPart td g₁ g₂ ℓ j := by
      calc ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ < j),
        secondFundFormFactorPart td g₁ g₂ j ℓ
          = ∑ j : Fin m, ∑ ℓ : Fin m, if ℓ < j then secondFundFormFactorPart td g₁ g₂ j ℓ else 0 :=
            Finset.sum_congr rfl fun j _ => Finset.sum_filter _ _
        _ = ∑ ℓ : Fin m, ∑ j : Fin m, if ℓ < j then secondFundFormFactorPart td g₁ g₂ j ℓ else 0 :=
            Finset.sum_comm
        _ = ∑ ℓ : Fin m, ∑ j ∈ Finset.univ.filter (fun j => ℓ < j),
          secondFundFormFactorPart td g₁ g₂ j ℓ :=
            Finset.sum_congr rfl fun ℓ _ => (Finset.sum_filter _ _).symm
    rw [hswap, ← Finset.sum_add_distrib]
  -- Helper: mode-j factor orthogonality for A j (i.e., U_jᵀ * mat_j(A j) = 0, and U_k (k ≠ j) is
  -- on mode k)
  have hUA : ∀ j : Fin m, (td.factor j)ᵀ *
      projRowsKer td j (g₂.dFactor j * modeUnfold j g₁.dCore +
        g₁.dFactor j * modeUnfold j g₂.dCore) = 0 := by
    intro j
    let M := g₂.dFactor j * modeUnfold j g₁.dCore + g₁.dFactor j * modeUnfold j g₂.dCore
    let P := projRowsKer td j M
    have hUM : (td.factor j)ᵀ * M = 0 := by
      simp only [M, Matrix.mul_add, ← Matrix.mul_assoc, g₁.orth j, g₂.orth j, Matrix.zero_mul,
        add_zero]
    ext α β
    let K := LinearMap.ker (modeUnfold j td.core).mulVecLin
    let rowA : ModeComplIdx r j → ℝ := fun γ => ((td.factor j)ᵀ * P) α γ
    have hrowA_mem : rowA ∈ K := by
      have hlin : rowA = ∑ a : Fin (d j), td.factor j a α • projRowsKer td j M a := by
        ext γ; simp [rowA, P, M, Matrix.mul_apply, Matrix.transpose_apply]
      rw [hlin]
      exact Submodule.sum_mem K fun a _ => Submodule.smul_mem K _ (projRowsKer_mem_ker td j M a)
    have hrowA_orth : ∀ q ∈ K, dotProduct (0 - rowA) q = 0 := by
      intro q hq
      have hsub : (0 - rowA) = ∑ a : Fin (d j),
        td.factor j a α • ((fun γ => M a γ) - projRowsKer td j M a) := by
        ext γ
        have hMα : ∑ a : Fin (d j), td.factor j a α * M a γ = 0 := by
          have := congrFun (congrFun hUM α) γ;
            simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
        simp only [Pi.sub_apply, Pi.zero_apply, rowA, P, M, Matrix.mul_apply,
          Matrix.transpose_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, hMα]
      rw [hsub, sum_dotProduct]
      exact Finset.sum_eq_zero fun a _ => by
        rw [smul_dotProduct, projRowsKer_sub_orth td j M a q hq, smul_zero]
    have hdot0 : dotProduct rowA rowA = 0 := by
      have h0 := hrowA_orth rowA hrowA_mem
      simpa [sub_eq_add_neg, neg_dotProduct] using h0
    exact congrFun ((dotProduct_self_eq_zero_iff rowA).mp hdot0) β
  -- Helper 1: `modeFold j (P * K_jᵀ)` is orthogonal to any `Y` whose mode-`j` unfolding is `U_j *
  -- Q` when `U_jᵀ * P = 0`
  have hfold_orth : ∀ (j : Fin m) (P : Matrix (Fin (d j)) (ModeComplIdx r j) ℝ)
      (Y : Tensor d) (Q : Matrix (Fin (r j)) (ModeComplIdx d j) ℝ),
      (td.factor j)ᵀ * P = 0 → modeUnfold j Y = td.factor j * Q →
      frobInner (modeFold j (P * (kronCompl j td.factor)ᵀ)) Y = 0 := by
    intro j P Y Q hUP hYQ
    rw [frobInner_eq_modeUnfold j, modeUnfold_modeFold, hYQ]
    let R := P * (kronCompl j td.factor)ᵀ
    have hUR : (td.factor j)ᵀ * R = 0 := by
      simp only [R, ← Matrix.mul_assoc, hUP, Matrix.zero_mul]
    calc ∑ a : Fin (d j), ∑ b : ModeComplIdx d j, R a b * (td.factor j * Q) a b
        = ∑ a, ∑ b, ∑ α, (td.factor j a α * R a b) * Q α b := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          simp only [Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => by ring
      _ = ∑ a, ∑ α, ∑ b, (td.factor j a α * R a b) * Q α b :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ α, ∑ a, ∑ b, (td.factor j a α * R a b) * Q α b := Finset.sum_comm
      _ = ∑ α, ∑ b, ((td.factor j)ᵀ * R) α b * Q α b := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      _ = 0 := by simp [hUR]
  -- Helper 2: for k ≠ j, `modeUnfold j (modeFold k (Pk * K_kᵀ))` factors on the left through
  -- `td.factor j`
  have hfold_left_factor : ∀ (j k : Fin m), j ≠ k →
      ∀ (Pk : Matrix (Fin (d k)) (ModeComplIdx r k) ℝ),
      ∃ Q : Matrix (Fin (r j)) (ModeComplIdx d j) ℝ,
        modeUnfold j (modeFold k (Pk * (kronCompl k td.factor)ᵀ)) = td.factor j * Q := by
    intro j k hjk Pk
    let Q : Matrix (Fin (r j)) (ModeComplIdx d j) ℝ := fun α b => ∑ γ : ModeComplIdx r k,
      if γ ⟨j, hjk⟩ = α then
        Pk (b ⟨k, hjk.symm⟩) γ *
        ∏ l ∈ (Finset.univ.erase (⟨j, hjk⟩ : {l : Fin m // l ≠ k})).attach,
          td.factor l.val.val
            (b ⟨l.val.val, fun h => (Finset.mem_erase.mp l.property).1 (Subtype.ext h)⟩) (γ l.val)
      else 0
    refine ⟨Q, ?_⟩
    ext a b
    simp only [modeUnfold, modeFold, Matrix.mul_apply, Matrix.transpose_apply, kronCompl]
    simp only [Q]
    have hsplit_lhs : ∑ γ : ModeComplIdx r k,
        Pk (joinIdx j a b k) γ * ∏ l : {l : Fin m // l ≠ k},
          td.factor l.val (joinIdx j a b l.val) (γ l) =
        ∑ γ : ModeComplIdx r k, td.factor j a (γ ⟨j, hjk⟩) *
          (Pk (b ⟨k, hjk.symm⟩) γ *
            ∏ l ∈ (Finset.univ.erase (⟨j, hjk⟩ : {l : Fin m // l ≠ k})).attach,
              td.factor l.val.val (b ⟨l.val.val, fun h =>
                (Finset.mem_erase.mp l.property).1 (Subtype.ext h)⟩) (γ l.val)) := by
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [joinIdx_ne j a b hjk.symm,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨j, hjk⟩ : {l : Fin m // l ≠ k})),
        joinIdx_self]
      have hpeq : ∏ l ∈ Finset.univ.erase (⟨j, hjk⟩ : {l : Fin m // l ≠ k}),
          td.factor l.val (joinIdx j a b l.val) (γ l) =
          ∏ l ∈ (Finset.univ.erase (⟨j, hjk⟩ : {l : Fin m // l ≠ k})).attach,
            td.factor l.val.val (b ⟨l.val.val, fun h =>
              (Finset.mem_erase.mp l.property).1 (Subtype.ext h)⟩) (γ l.val) := by
        rw [← Finset.prod_attach]
        exact Finset.prod_congr rfl fun l _ => by
          rw [joinIdx_ne j a b (fun h => (Finset.mem_erase.mp l.property).1 (Subtype.ext h))]
      rw [hpeq]; ring
    rw [hsplit_lhs]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.sum_eq_single (γ ⟨j, hjk⟩)]
    · simp
    · intro α _ hα; simp [hα.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Helper 3: `A j` is orthogonal to `secondFundFormFactorPart td g₁ g₂ k ℓ` for all `j` and `k ≠
  -- ℓ`
  have hAF_orth : ∀ (j k ℓ : Fin m), k ≠ ℓ →
      frobInner (A j) (secondFundFormFactorPart td g₁ g₂ k ℓ) = 0 := by
    intro j k ℓ hkℓ
    by_cases hjk : j = k
    · subst hjk
      -- Mode ℓ has `g₂.dFactor ℓ` in F and `U ℓ` in A j!
      obtain ⟨Q, hQ⟩ := hfold_left_factor ℓ j hkℓ.symm
        (projRowsKer td j (g₂.dFactor j * modeUnfold j g₁.dCore +
          g₁.dFactor j * modeUnfold j g₂.dCore))
      rw [frobInner_comm, frobInner_eq_modeUnfold ℓ]
      have hF : modeUnfold ℓ (secondFundFormFactorPart td g₁ g₂ j ℓ) =
          g₂.dFactor ℓ * (modeUnfold ℓ td.core *
            (kronCompl ℓ
              (Function.update (Function.update td.factor j (g₁.dFactor j)) ℓ (g₂.dFactor ℓ)))ᵀ) :=
              by
        rw [secondFundFormFactorPart, modeUnfold_tuckerProd, Function.update_self, Matrix.mul_assoc]
      change ∑ a, ∑ b, modeUnfold ℓ (secondFundFormFactorPart td g₁ g₂ j ℓ) a b *
        modeUnfold ℓ (modeFold j _) a b = 0
      rw [hF, hQ]
      let R := modeUnfold ℓ td.core *
        (kronCompl ℓ
          (Function.update (Function.update td.factor j (g₁.dFactor j)) ℓ (g₂.dFactor ℓ)))ᵀ
      have hUT : (td.factor ℓ)ᵀ * g₂.dFactor ℓ = 0 := g₂.orth ℓ
      calc ∑ a, ∑ b, (g₂.dFactor ℓ * R) a b * (td.factor ℓ * Q) a b
          = ∑ a, ∑ b, ∑ α, ∑ β, (td.factor ℓ a β * g₂.dFactor ℓ a α) * (R α b * Q β b) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            simp only [Matrix.mul_apply]
            calc (∑ α, g₂.dFactor ℓ a α * R α b) * ∑ β, td.factor ℓ a β * Q β b
                = ∑ α, ∑ β, (g₂.dFactor ℓ a α * R α b) * (td.factor ℓ a β * Q β b) := by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ => Finset.mul_sum _ _ _
              _ = ∑ α, ∑ β, (td.factor ℓ a β * g₂.dFactor ℓ a α) * (R α b * Q β b) :=
                  Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
        _ = ∑ b, ∑ α, ∑ β, ∑ a, (td.factor ℓ a β * g₂.dFactor ℓ a α) * (R α b * Q β b) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
        _ = 0 := by
            refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun α _ =>
              Finset.sum_eq_zero fun β _ => ?_
            rw [← Finset.sum_mul]
            have h0 : ∑ a, td.factor ℓ a β * g₂.dFactor ℓ a α = 0 := by
              have := congrFun (congrFun hUT β) α
              simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
            rw [h0, zero_mul]
    · by_cases hjℓ : j = ℓ
      · subst hjℓ
        -- Mode k has `g₁.dFactor k` in F and `U k` in A j!
        obtain ⟨Q, hQ⟩ := hfold_left_factor k j hkℓ
          (projRowsKer td j (g₂.dFactor j * modeUnfold j g₁.dCore +
            g₁.dFactor j * modeUnfold j g₂.dCore))
        rw [frobInner_comm, frobInner_eq_modeUnfold k]
        have hF : modeUnfold k (secondFundFormFactorPart td g₁ g₂ k j) =
            g₁.dFactor k * (modeUnfold k td.core *
              (kronCompl k
                (Function.update (Function.update td.factor k (g₁.dFactor k)) j
                (g₂.dFactor j)))ᵀ) := by
          rw [secondFundFormFactorPart, modeUnfold_tuckerProd, Function.update_of_ne hkℓ,
            Function.update_self, Matrix.mul_assoc]
        change ∑ a, ∑ b, modeUnfold k (secondFundFormFactorPart td g₁ g₂ k j) a b *
          modeUnfold k (modeFold j _) a b = 0
        rw [hF, hQ]
        let R := modeUnfold k td.core *
          (kronCompl k
            (Function.update (Function.update td.factor k (g₁.dFactor k)) j (g₂.dFactor j)))ᵀ
        have hUT : (td.factor k)ᵀ * g₁.dFactor k = 0 := g₁.orth k
        calc ∑ a, ∑ b, (g₁.dFactor k * R) a b * (td.factor k * Q) a b
            = ∑ a, ∑ b, ∑ α, ∑ β, (td.factor k a β * g₁.dFactor k a α) * (R α b * Q β b) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              simp only [Matrix.mul_apply]
              calc (∑ α, g₁.dFactor k a α * R α b) * ∑ β, td.factor k a β * Q β b
                  = ∑ α, ∑ β, (g₁.dFactor k a α * R α b) * (td.factor k a β * Q β b) := by
                    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ => Finset.mul_sum _ _ _
                _ = ∑ α, ∑ β, (td.factor k a β * g₁.dFactor k a α) * (R α b * Q β b) :=
                    Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
          _ = ∑ b, ∑ α, ∑ β, ∑ a, (td.factor k a β * g₁.dFactor k a α) * (R α b * Q β b) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
          _ = 0 := by
              refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun α _ =>
                Finset.sum_eq_zero fun β _ => ?_
              rw [← Finset.sum_mul]
              have h0 : ∑ a, td.factor k a β * g₁.dFactor k a α = 0 := by
                have := congrFun (congrFun hUT β) α
                simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
              rw [h0, zero_mul]
      · -- j ≠ k and j ≠ ℓ: mode j of F has `td.factor j`!
        refine hfold_orth j _ _
          (modeUnfold j td.core *
            (kronCompl j
              (Function.update (Function.update td.factor k (g₁.dFactor k)) ℓ (g₂.dFactor ℓ)))ᵀ)
          (hUA j) ?_
        rw [secondFundFormFactorPart, modeUnfold_tuckerProd, Function.update_of_ne hjℓ,
          Function.update_of_ne hjk, Matrix.mul_assoc]
  -- Pairwise orthogonalities of A j and B j ℓ
  have hAA_orth : ∀ j k : Fin m, j ≠ k → frobInner (A j) (A k) = 0 := by
    intro j k hjk
    obtain ⟨Q, hQ⟩ := hfold_left_factor j k hjk _
    exact hfold_orth j _ _ Q (hUA j) hQ
  have hAB_orth : ∀ j k ℓ : Fin m, k < ℓ → frobInner (A j) (B k ℓ) = 0 := by
    intro j k ℓ hkℓ
    rw [frobInner_add_right, hAF_orth j k ℓ (ne_of_lt hkℓ), hAF_orth j ℓ k (ne_of_gt hkℓ), add_zero]
  have hBB_orth : ∀ j ℓ j' ℓ' : Fin m, j < ℓ → j' < ℓ' → (j ≠ j' ∨ ℓ ≠ ℓ') →
      frobInner (B j ℓ) (B j' ℓ') = 0 := by
    intro j ℓ j' ℓ' hjℓ hj'ℓ' hne
    -- There exists p ∈ {j, ℓ} \ {j', ℓ'}
    have hex : (j ≠ j' ∧ j ≠ ℓ') ∨ (ℓ ≠ j' ∧ ℓ ≠ ℓ') := by
      by_cases h1 : j = j'
      · subst h1
        have hℓ : ℓ ≠ ℓ' := hne.resolve_left (not_not.mpr rfl)
        exact Or.inr ⟨ne_of_gt hjℓ, hℓ⟩
      · by_cases h2 : j = ℓ'
        · subst h2
          exact Or.inr ⟨ne_of_gt (lt_trans hj'ℓ' hjℓ), ne_of_gt hjℓ⟩
        · exact Or.inl ⟨h1, h2⟩
    have hFF : ∀ a b c e : Fin m, a ≠ b → c ≠ e →
        ((a ≠ c ∧ a ≠ e) ∨ (b ≠ c ∧ b ≠ e)) →
        frobInner (secondFundFormFactorPart td g₁ g₂ a b)
          (secondFundFormFactorPart td g₁ g₂ c e) = 0 := by
      intro a b c e hab hce hp
      rcases hp with ⟨hac, hae⟩ | ⟨hbc, hbe⟩
      · refine frobInner_tuckerProd_eq_zero_of_orth _ _ _ _ a ?_
        rw [Function.update_of_ne hab, Function.update_self, Function.update_of_ne hae,
          Function.update_of_ne hac]
        have hT := congrArg Matrix.transpose (g₁.orth a)
        simpa [Matrix.transpose_mul] using hT
      · refine frobInner_tuckerProd_eq_zero_of_orth _ _ _ _ b ?_
        rw [Function.update_self, Function.update_of_ne hbe, Function.update_of_ne hbc]
        have hT := congrArg Matrix.transpose (g₂.orth b)
        simpa [Matrix.transpose_mul] using hT
    simp only [B, frobInner_add_left, frobInner_add_right]
    rw [hFF j ℓ j' ℓ' (ne_of_lt hjℓ) (ne_of_lt hj'ℓ') hex,
        hFF j ℓ ℓ' j' (ne_of_lt hjℓ) (ne_of_gt hj'ℓ')
          (by rcases hex with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨h2, h1⟩
              · exact Or.inr ⟨h2, h1⟩),
        hFF ℓ j j' ℓ' (ne_of_gt hjℓ) (ne_of_lt hj'ℓ')
          (by rcases hex with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inr ⟨h1, h2⟩
              · exact Or.inl ⟨h1, h2⟩),
        hFF ℓ j ℓ' j' (ne_of_gt hjℓ) (ne_of_gt hj'ℓ')
          (by rcases hex with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inr ⟨h2, h1⟩
              · exact Or.inl ⟨h2, h1⟩)]
    ring
  -- Pythagoras over all m + (m choose 2) orthogonal blocks
  have hpyth : frobNormSq (secondFundFormGauge td g₁ g₂) =
      (∑ j : Fin m, frobNormSq (A j)) +
      ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ), frobNormSq (B j ℓ) := by
    rw [hrewrite, frobNormSq_add]
    have hAB0 : frobInner (∑ j : Fin m, A j)
        (∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ), B j ℓ) = 0 := by
      rw [frobInner_sum_left]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [frobInner_sum_right]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [frobInner_sum_right]
      exact Finset.sum_eq_zero fun ℓ hℓ => hAB_orth j k ℓ (Finset.mem_filter.mp hℓ).2
    have hA_sum : frobNormSq (∑ j : Fin m, A j) = ∑ j : Fin m, frobNormSq (A j) := by
      rw [frobNormSq, frobInner_sum_left]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [frobInner_sum_right, Finset.sum_eq_single j]
      · rfl
      · intro k _ hkj; exact hAA_orth j k hkj.symm
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hB_sum : frobNormSq (∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ), B j ℓ) =
        ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ), frobNormSq (B j ℓ) := by
      rw [frobNormSq, frobInner_sum_left]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [frobInner_sum_left]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hjℓ : j < ℓ := (Finset.mem_filter.mp hℓ).2
      rw [frobInner_sum_right, Finset.sum_eq_single j]
      · rw [frobInner_sum_right, Finset.sum_eq_single ℓ]
        · rfl
        · intro ℓ' hℓ' hℓ'ℓ
          exact hBB_orth j ℓ j ℓ' hjℓ (Finset.mem_filter.mp hℓ').2 (Or.inr hℓ'ℓ.symm)
        · intro h; exact absurd hℓ h
      · intro j' _ hj'j
        rw [frobInner_sum_right]
        exact Finset.sum_eq_zero fun ℓ' hℓ' =>
          hBB_orth j ℓ j' ℓ' hjℓ (Finset.mem_filter.mp hℓ').2 (Or.inl hj'j.symm)
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hAB0, hA_sum, hB_sum]; ring
  -- Define block norms x, y : Fin (m + 1) → ℝ
  let x : Fin (m + 1) → ℝ := Fin.cons (frobNorm g₁.dCore)
    (fun j : Fin m => Real.sqrt (matFrobSq (g₁.dFactor j * modeUnfold j td.core)))
  let y : Fin (m + 1) → ℝ := Fin.cons (frobNorm g₂.dCore)
    (fun j : Fin m => Real.sqrt (matFrobSq (g₂.dFactor j * modeUnfold j td.core)))
  have hx_sq : ∑ p : Fin (m + 1), x p ^ 2 = frobNormSq (gaugeToTangent td g₁) := by
    rw [Fin.sum_univ_succ, frobNormSq_gaugeToTangent]
    simp only [x, Fin.cons_zero, Fin.cons_succ, frobNorm_sq]
    congr 1
    exact Finset.sum_congr rfl fun j _ => Real.sq_sqrt (matFrobSq_nonneg _)
  have hy_sq : ∑ p : Fin (m + 1), y p ^ 2 = frobNormSq (gaugeToTangent td g₂) := by
    rw [Fin.sum_univ_succ, frobNormSq_gaugeToTangent]
    simp only [y, Fin.cons_zero, Fin.cons_succ, frobNorm_sq]
    congr 1
    exact Finset.sum_congr rfl fun j _ => Real.sq_sqrt (matFrobSq_nonneg _)
  -- Coercivity on factor matrices
  have hcoerc1 : ∀ j : Fin m, Real.sqrt (matFrobSq (g₁.dFactor j)) ≤ x j.succ / s := by
    intro j
    rw [le_div_iff₀ hs_pos]
    have h := sigmaMin_sq_mul_matFrobSq_le hm0 td j (g₁.dFactor j) hs_pos.le
    have hsq : (Real.sqrt (matFrobSq (g₁.dFactor j)) * s) ^ 2 ≤ x j.succ ^ 2 := by
      simp only [x, Fin.cons_succ, mul_pow, Real.sq_sqrt (matFrobSq_nonneg _)]
      linarith
    have hnn1 : 0 ≤ Real.sqrt (matFrobSq (g₁.dFactor j)) * s :=
      mul_nonneg (Real.sqrt_nonneg _) hs_pos.le
    have hnn2 : 0 ≤ x j.succ := Real.sqrt_nonneg _
    nlinarith
  have hcoerc2 : ∀ j : Fin m, Real.sqrt (matFrobSq (g₂.dFactor j)) ≤ y j.succ / s := by
    intro j
    rw [le_div_iff₀ hs_pos]
    have h := sigmaMin_sq_mul_matFrobSq_le hm0 td j (g₂.dFactor j) hs_pos.le
    have hsq : (Real.sqrt (matFrobSq (g₂.dFactor j)) * s) ^ 2 ≤ y j.succ ^ 2 := by
      simp only [y, Fin.cons_succ, mul_pow, Real.sq_sqrt (matFrobSq_nonneg _)]
      linarith
    have hnn1 : 0 ≤ Real.sqrt (matFrobSq (g₂.dFactor j)) * s :=
      mul_nonneg (Real.sqrt_nonneg _) hs_pos.le
    have hnn2 : 0 ≤ y j.succ := Real.sqrt_nonneg _
    nlinarith
  -- Norm bound on A j: frobNormSq (A j) ≤ ((x 0 * y j.succ + x j.succ * y 0) / s)²
  have hA_bound : ∀ j : Fin m, frobNormSq (A j) ≤ ((x 0 * y j.succ + x j.succ * y 0) / s) ^ 2 := by
    intro j
    let M1 := g₂.dFactor j * modeUnfold j g₁.dCore
    let M2 := g₁.dFactor j * modeUnfold j g₂.dCore
    have hAfrob : frobNormSq (A j) = matFrobSq (projRowsKer td j (M1 + M2)) := by
      rw [frobNormSq_eq_matFrobSq j,
        show A j = modeFold j (projRowsKer td j (M1 + M2) * (kronCompl j td.factor)ᵀ) from rfl,
        modeUnfold_modeFold]
      set P := projRowsKer td j (M1 + M2)
      set K := kronCompl j td.factor
      have hK : Kᵀ * K = 1 := kronCompl_transpose_mul_self j td.factor td.orthonormal
      simp only [matFrobSq]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hdot : dotProduct (K.mulVec (fun β => P a β)) (K.mulVec (fun β => P a β)) =
          dotProduct (fun β => P a β) (fun β => P a β) := by
        calc dotProduct (K.mulVec (fun β => P a β)) (K.mulVec (fun β => P a β))
            = dotProduct ((Kᵀ * K).mulVec (fun β => P a β)) (fun β => P a β) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
          _ = dotProduct (fun β => P a β) (fun β => P a β) := by rw [hK, Matrix.one_mulVec]
      have hlhs : ∑ b, (P * Kᵀ) a b ^ 2 =
          dotProduct (K.mulVec (fun β => P a β)) (K.mulVec (fun β => P a β)) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, sq]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hs : ∑ β, P a β * K b β = ∑ β, K b β * P a β :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
        rw [hs]
      rw [hlhs, hdot]; simp [dotProduct, sq]
    have hstep1 : frobNormSq (A j) ≤ matFrobSq (M1 + M2) := by
      rw [hAfrob]; exact projRowsKer_norm_le td j (M1 + M2)
    have htri : Real.sqrt (matFrobSq (M1 + M2)) ≤
        Real.sqrt (matFrobSq M1) + Real.sqrt (matFrobSq M2) := by
      have hcs : (∑ p : Fin (d j) × ModeComplIdx r j, M1 p.1 p.2 * M2 p.1 p.2) ^ 2 ≤
          matFrobSq M1 * matFrobSq M2 := by
        have h := sum_mul_sq_le_sq_mul_sq_finset Finset.univ
            (fun p : Fin (d j) × ModeComplIdx r j => M1 p.1 p.2)
            (fun p : Fin (d j) × ModeComplIdx r j => M2 p.1 p.2)
        simpa only [matFrobSq, ← Fintype.sum_prod_type'] using h
      have hcross : ∑ p : Fin (d j) × ModeComplIdx r j, M1 p.1 p.2 * M2 p.1 p.2 ≤
          Real.sqrt (matFrobSq M1) * Real.sqrt (matFrobSq M2) := by
        have hsq : (∑ p : Fin (d j) × ModeComplIdx r j, M1 p.1 p.2 * M2 p.1 p.2) ^ 2 ≤
            (Real.sqrt (matFrobSq M1) * Real.sqrt (matFrobSq M2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (matFrobSq_nonneg _), Real.sq_sqrt (matFrobSq_nonneg _)]
          exact hcs
        have hnn := mul_nonneg (Real.sqrt_nonneg (matFrobSq M1)) (Real.sqrt_nonneg (matFrobSq M2))
        nlinarith
      have hexp : matFrobSq (M1 + M2) = matFrobSq M1 + matFrobSq M2 +
          2 * ∑ p : Fin (d j) × ModeComplIdx r j, M1 p.1 p.2 * M2 p.1 p.2 := by
        rw [Fintype.sum_prod_type' (f := fun a b => M1 a b * M2 a b)]
        simp only [matFrobSq, Matrix.add_apply, add_sq, Finset.sum_add_distrib]
        have h2 : ∑ a : Fin (d j), ∑ b : ModeComplIdx r j, 2 * M1 a b * M2 a b =
            2 * ∑ a : Fin (d j), ∑ b : ModeComplIdx r j, M1 a b * M2 a b := by
          simp_rw [Finset.mul_sum, mul_assoc]
        linarith
      have hsq : Real.sqrt (matFrobSq (M1 + M2)) ^ 2 ≤
          (Real.sqrt (matFrobSq M1) + Real.sqrt (matFrobSq M2)) ^ 2 := by
        rw [Real.sq_sqrt (matFrobSq_nonneg _), add_sq, Real.sq_sqrt (matFrobSq_nonneg _),
          Real.sq_sqrt (matFrobSq_nonneg _), hexp]
        linarith
      have hnn := add_nonneg (Real.sqrt_nonneg (matFrobSq M1)) (Real.sqrt_nonneg (matFrobSq M2))
      nlinarith [Real.sqrt_nonneg (matFrobSq (M1 + M2))]
    have hM1 : Real.sqrt (matFrobSq M1) ≤ x 0 * y j.succ / s := by
      have h1 : matFrobSq M1 ≤ matFrobSq (g₂.dFactor j) * frobNormSq g₁.dCore := by
        rw [frobNormSq_eq_matFrobSq j]; exact matFrobSq_mul_le _ _
      calc Real.sqrt (matFrobSq M1)
          ≤ Real.sqrt (matFrobSq (g₂.dFactor j) * frobNormSq g₁.dCore) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt (matFrobSq (g₂.dFactor j)) * frobNorm g₁.dCore := by
            rw [Real.sqrt_mul (matFrobSq_nonneg _), frobNorm]
        _ ≤ (y j.succ / s) * x 0 := mul_le_mul_of_nonneg_right (hcoerc2 j) (frobNorm_nonneg _)
        _ = x 0 * y j.succ / s := by ring
    have hM2 : Real.sqrt (matFrobSq M2) ≤ x j.succ * y 0 / s := by
      have h1 : matFrobSq M2 ≤ matFrobSq (g₁.dFactor j) * frobNormSq g₂.dCore := by
        rw [frobNormSq_eq_matFrobSq j]; exact matFrobSq_mul_le _ _
      calc Real.sqrt (matFrobSq M2)
          ≤ Real.sqrt (matFrobSq (g₁.dFactor j) * frobNormSq g₂.dCore) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt (matFrobSq (g₁.dFactor j)) * frobNorm g₂.dCore := by
            rw [Real.sqrt_mul (matFrobSq_nonneg _), frobNorm]
        _ ≤ (x j.succ / s) * y 0 := mul_le_mul_of_nonneg_right (hcoerc1 j) (frobNorm_nonneg _)
        _ = x j.succ * y 0 / s := by ring
    have hle_sqrt : Real.sqrt (matFrobSq (M1 + M2)) ≤ (x 0 * y j.succ + x j.succ * y 0) / s := by
      calc Real.sqrt (matFrobSq (M1 + M2))
          ≤ Real.sqrt (matFrobSq M1) + Real.sqrt (matFrobSq M2) := htri
        _ ≤ x 0 * y j.succ / s + x j.succ * y 0 / s := add_le_add hM1 hM2
        _ = (x 0 * y j.succ + x j.succ * y 0) / s := by ring
    calc frobNormSq (A j)
        ≤ matFrobSq (M1 + M2) := hstep1
      _ = Real.sqrt (matFrobSq (M1 + M2)) ^ 2 := (Real.sq_sqrt (matFrobSq_nonneg _)).symm
      _ ≤ ((x 0 * y j.succ + x j.succ * y 0) / s) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hle_sqrt 2
  -- Norm bound on secondFundFormFactorPart td g₁ g₂ j ℓ (j ≠ ℓ):
  have hF_bound : ∀ (j ℓ : Fin m), j ≠ ℓ →
      frobNorm (secondFundFormFactorPart td g₁ g₂ j ℓ) ≤ x j.succ * y ℓ.succ / s := by
    intro j ℓ hjℓ
    let U' := Function.update td.factor ℓ (g₂.dFactor ℓ)
    let H : Matrix (Fin (r j)) (ModeComplIdx d j) ℝ := modeUnfold j td.core * (kronCompl j U')ᵀ
    have hF_unfold : modeUnfold j (secondFundFormFactorPart td g₁ g₂ j ℓ) = g₁.dFactor j * H := by
      rw [secondFundFormFactorPart, Function.update_comm hjℓ, modeUnfold_tuckerProd,
        Function.update_self, Matrix.mul_assoc]
      congr 2
      ext β b; simp only [Matrix.transpose_apply, kronCompl, U']
      exact Finset.prod_congr rfl fun k _ => by rw [Function.update_of_ne k.property]
    have hH_norm : matFrobSq H = matFrobSq (g₂.dFactor ℓ * modeUnfold ℓ td.core) := by
      rw [← frobNormSq_tuckerProd_update td ℓ (g₂.dFactor ℓ), frobNormSq_eq_matFrobSq j,
        modeUnfold_tuckerProd, Function.update_of_ne hjℓ, Matrix.mul_assoc]
      change matFrobSq H = matFrobSq (td.factor j * H)
      have hU := td.orthonormal j
      simp only [matFrobSq]
      rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
      -- Wait: sum over columns b first, then rows!
      calc ∑ α : Fin (r j), ∑ b : ModeComplIdx d j, H α b ^ 2
          = ∑ b : ModeComplIdx d j, ∑ α : Fin (r j), H α b ^ 2 := Finset.sum_comm
        _ = ∑ b : ModeComplIdx d j, ∑ a : Fin (d j), (td.factor j * H) a b ^ 2 := by
            refine Finset.sum_congr rfl fun b _ => ?_
            have hdot : dotProduct ((td.factor j).mulVec (fun α => H α b))
                ((td.factor j).mulVec (fun α => H α b)) =
                dotProduct (fun α => H α b) (fun α => H α b) := by
              calc dotProduct ((td.factor j).mulVec (fun α => H α b))
                    ((td.factor j).mulVec (fun α => H α b))
                  = dotProduct (((td.factor j)ᵀ * td.factor j).mulVec (fun α => H α b))
                    (fun α => H α b) := by
                    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
                _ = dotProduct (fun α => H α b) (fun α => H α b) := by rw [hU, Matrix.one_mulVec]
            simpa [dotProduct, Matrix.mulVec, Matrix.mul_apply, sq] using hdot.symm
        _ = ∑ a : Fin (d j), ∑ b : ModeComplIdx d j, (td.factor j * H) a b ^ 2 := Finset.sum_comm
    have hmul : frobNormSq (secondFundFormFactorPart td g₁ g₂ j ℓ) ≤
        matFrobSq (g₁.dFactor j) * matFrobSq (g₂.dFactor ℓ * modeUnfold ℓ td.core) := by
      rw [frobNormSq_eq_matFrobSq j, hF_unfold, ← hH_norm]
      exact matFrobSq_mul_le (g₁.dFactor j) H
    calc frobNorm (secondFundFormFactorPart td g₁ g₂ j ℓ)
        ≤ Real.sqrt (matFrobSq (g₁.dFactor j) * matFrobSq (g₂.dFactor ℓ * modeUnfold ℓ td.core)) :=
          Real.sqrt_le_sqrt hmul
      _ = Real.sqrt (matFrobSq (g₁.dFactor j)) * y ℓ.succ := by
          rw [Real.sqrt_mul (matFrobSq_nonneg _)]; rfl
      _ ≤ (x j.succ / s) * y ℓ.succ := mul_le_mul_of_nonneg_right (hcoerc1 j) (Real.sqrt_nonneg _)
      _ = x j.succ * y ℓ.succ / s := by ring
  have hF_bound_symm : ∀ (j ℓ : Fin m), j ≠ ℓ →
      frobNorm (secondFundFormFactorPart td g₁ g₂ ℓ j) ≤ x ℓ.succ * y j.succ / s := by
    intro j ℓ hjℓ
    -- Symmetrically, unfold in mode ℓ!
    let U' := Function.update td.factor j (g₂.dFactor j)
    let H : Matrix (Fin (r ℓ)) (ModeComplIdx d ℓ) ℝ := modeUnfold ℓ td.core * (kronCompl ℓ U')ᵀ
    have hF_unfold : modeUnfold ℓ (secondFundFormFactorPart td g₁ g₂ ℓ j) = g₁.dFactor ℓ * H := by
      rw [secondFundFormFactorPart, Function.update_comm hjℓ.symm, modeUnfold_tuckerProd,
        Function.update_self, Matrix.mul_assoc]
      congr 2
      ext β b; simp only [Matrix.transpose_apply, kronCompl, U']
      exact Finset.prod_congr rfl fun k _ => by rw [Function.update_of_ne k.property]
    have hH_norm : matFrobSq H = matFrobSq (g₂.dFactor j * modeUnfold j td.core) := by
      rw [← frobNormSq_tuckerProd_update td j (g₂.dFactor j), frobNormSq_eq_matFrobSq ℓ,
        modeUnfold_tuckerProd, Function.update_of_ne hjℓ.symm, Matrix.mul_assoc]
      change matFrobSq H = matFrobSq (td.factor ℓ * H)
      have hU := td.orthonormal ℓ
      simp only [matFrobSq]
      calc ∑ α : Fin (r ℓ), ∑ b : ModeComplIdx d ℓ, H α b ^ 2
          = ∑ b : ModeComplIdx d ℓ, ∑ α : Fin (r ℓ), H α b ^ 2 := Finset.sum_comm
        _ = ∑ b : ModeComplIdx d ℓ, ∑ a : Fin (d ℓ), (td.factor ℓ * H) a b ^ 2 := by
            refine Finset.sum_congr rfl fun b _ => ?_
            have hdot : dotProduct ((td.factor ℓ).mulVec (fun α => H α b))
                ((td.factor ℓ).mulVec (fun α => H α b)) =
                dotProduct (fun α => H α b) (fun α => H α b) := by
              calc dotProduct ((td.factor ℓ).mulVec (fun α => H α b))
                    ((td.factor ℓ).mulVec (fun α => H α b))
                  = dotProduct (((td.factor ℓ)ᵀ * td.factor ℓ).mulVec (fun α => H α b))
                    (fun α => H α b) := by
                    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
                _ = dotProduct (fun α => H α b) (fun α => H α b) := by rw [hU, Matrix.one_mulVec]
            simpa [dotProduct, Matrix.mulVec, Matrix.mul_apply, sq] using hdot.symm
        _ = ∑ a : Fin (d ℓ), ∑ b : ModeComplIdx d ℓ, (td.factor ℓ * H) a b ^ 2 := Finset.sum_comm
    have hmul : frobNormSq (secondFundFormFactorPart td g₁ g₂ ℓ j) ≤
        matFrobSq (g₁.dFactor ℓ) * matFrobSq (g₂.dFactor j * modeUnfold j td.core) := by
      rw [frobNormSq_eq_matFrobSq ℓ, hF_unfold, ← hH_norm]
      exact matFrobSq_mul_le (g₁.dFactor ℓ) H
    calc frobNorm (secondFundFormFactorPart td g₁ g₂ ℓ j)
        ≤ Real.sqrt (matFrobSq (g₁.dFactor ℓ) * matFrobSq (g₂.dFactor j * modeUnfold j td.core)) :=
          Real.sqrt_le_sqrt hmul
      _ = Real.sqrt (matFrobSq (g₁.dFactor ℓ)) * y j.succ := by
          rw [Real.sqrt_mul (matFrobSq_nonneg _)]; rfl
      _ ≤ (x ℓ.succ / s) * y j.succ := mul_le_mul_of_nonneg_right (hcoerc1 ℓ) (Real.sqrt_nonneg _)
      _ = x ℓ.succ * y j.succ / s := by ring
  have hB_bound : ∀ (j ℓ : Fin m), j < ℓ →
      frobNormSq (B j ℓ) ≤ ((x j.succ * y ℓ.succ + x ℓ.succ * y j.succ) / s) ^ 2 := by
    intro j ℓ hjℓ
    have htri := frobNorm_add_le (secondFundFormFactorPart td g₁ g₂ j ℓ)
      (secondFundFormFactorPart td g₁ g₂ ℓ j)
    have hle : frobNorm (B j ℓ) ≤ (x j.succ * y ℓ.succ + x ℓ.succ * y j.succ) / s := by
      calc frobNorm (B j ℓ)
          ≤ frobNorm (secondFundFormFactorPart td g₁ g₂ j ℓ) +
            frobNorm (secondFundFormFactorPart td g₁ g₂ ℓ j) := htri
        _ ≤ x j.succ * y ℓ.succ / s + x ℓ.succ * y j.succ / s :=
            add_le_add (hF_bound j ℓ (ne_of_lt hjℓ)) (hF_bound_symm j ℓ (ne_of_lt hjℓ))
        _ = (x j.succ * y ℓ.succ + x ℓ.succ * y j.succ) / s := by ring
    rw [← frobNorm_sq]
    exact pow_le_pow_left₀ (frobNorm_nonneg _) hle 2
  -- Combine into ∑_{p < q} on Fin (m + 1) and apply sum_pair_sym_sq_le!
  have hsum_combine :
      (∑ j : Fin m, ((x 0 * y j.succ + x j.succ * y 0) / s) ^ 2) +
      (∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ),
        ((x j.succ * y ℓ.succ + x ℓ.succ * y j.succ) / s) ^ 2) =
      (s ^ 2)⁻¹ * ∑ p : Fin (m + 1), ∑ q ∈ Finset.univ.filter (fun q => p < q),
        (x p * y q + x q * y p) ^ 2 := by
    rw [Fin.sum_univ_succ, mul_add]
    congr 1
    · have h0 : Finset.univ.filter (fun q : Fin (m + 1) => (0 : Fin (m + 1)) < q) =
          Finset.univ.image Fin.succ := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        refine Fin.cases ?_ (fun j => ?_) q
        · simp
        · simp [Fin.succ_pos]
      rw [h0, Finset.sum_image (fun _ _ _ _ h => Fin.succ_injective _ h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsucc : Finset.univ.filter (fun q : Fin (m + 1) => j.succ < q) =
          (Finset.univ.filter (fun ℓ : Fin m => j < ℓ)).image Fin.succ := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        refine Fin.cases ?_ (fun ℓ => ?_) q
        · simp
        · simp [Fin.succ_lt_succ_iff]
      rw [hsucc, Finset.sum_image (fun _ _ _ _ h => Fin.succ_injective _ h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => by ring
  calc frobNormSq (secondFundFormGauge td g₁ g₂)
      = (∑ j : Fin m, frobNormSq (A j)) +
        ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ), frobNormSq (B j ℓ) := hpyth
    _ ≤ (∑ j : Fin m, ((x 0 * y j.succ + x j.succ * y 0) / s) ^ 2) +
        (∑ j : Fin m, ∑ ℓ ∈ Finset.univ.filter (fun ℓ => j < ℓ),
          ((x j.succ * y ℓ.succ + x ℓ.succ * y j.succ) / s) ^ 2) :=
        add_le_add (Finset.sum_le_sum fun j _ => hA_bound j)
          (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun ℓ hℓ =>
            hB_bound j ℓ (Finset.mem_filter.mp hℓ).2)
    _ = (s ^ 2)⁻¹ * ∑ p : Fin (m + 1), ∑ q ∈ Finset.univ.filter (fun q => p < q),
          (x p * y q + x q * y p) ^ 2 := hsum_combine
    _ ≤ (s ^ 2)⁻¹ * ((2 * (m : ℝ) / ((m : ℝ) + 1)) * (∑ p, x p ^ 2) * (∑ p, y p ^ 2)) :=
        mul_le_mul_of_nonneg_left (sum_pair_sym_sq_le m hm x y) (inv_nonneg.mpr (sq_nonneg s))
    _ = (2 * (m : ℝ) / (((m : ℝ) + 1) * s ^ 2)) *
          frobNormSq (gaugeToTangent td g₁) * frobNormSq (gaugeToTangent td g₂) := by
        rw [hx_sq, hy_sq]
        have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hs_pos.ne', hm1]

/-- **Universal Dimension- and Rank-Free Sectional Curvature Envelope on `M_r`:**
For all `m ≥ 1`, all `d_j`, all feasible multilinear ranks `r_j ≥ 1`, all `T₀ ∈ M_r`,
and all orthonormal tangent vectors `V, W ∈ T_{T₀} M_r`:
`-4m / ((m + 1) σ_min(T₀)²) ≤ K_{T₀}(V, W) ≤ 2m / ((m + 1) σ_min(T₀)²)`. -/
theorem sectionalCurvature_bounds {r : Fin m → ℕ} (hm : 1 ≤ m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r)
    {V W : Tensor d} (hV : V ∈ tangentSpace r T₀) (hW : W ∈ tangentSpace r T₀)
    (hV1 : frobNormSq V = 1) (hW1 : frobNormSq W = 1) :
    -(4 * (m : ℝ) / (((m : ℝ) + 1) * sigmaMin (Nat.lt_of_lt_of_le Nat.zero_lt_one hm) T₀ ^ 2)) ≤
      sectionalCurvature r T₀ V W ∧
    sectionalCurvature r T₀ V W ≤
      2 * (m : ℝ) / (((m : ℝ) + 1) * sigmaMin (Nat.lt_of_lt_of_le Nat.zero_lt_one hm) T₀ ^ 2) := by
  set C := 2 * (m : ℝ) / (((m : ℝ) + 1) * sigmaMin (Nat.lt_of_lt_of_le Nat.zero_lt_one hm) T₀ ^ 2)
  have hVV : frobNormSq (secondFundForm r T₀ V V) ≤ C := by
    simpa [C, hV1] using secondFundForm_normSq_le hm hr hT₀ hV hV
  have hWW : frobNormSq (secondFundForm r T₀ W W) ≤ C := by
    simpa [C, hW1] using secondFundForm_normSq_le hm hr hT₀ hW hW
  have hVW : frobNormSq (secondFundForm r T₀ V W) ≤ C := by
    simpa [C, hV1, hW1] using secondFundForm_normSq_le hm hr hT₀ hV hW
  have hC_nn : 0 ≤ C := by positivity
  have hcs : |frobInner (secondFundForm r T₀ V V) (secondFundForm r T₀ W W)| ≤ C := by
    calc |frobInner (secondFundForm r T₀ V V) (secondFundForm r T₀ W W)|
        ≤ frobNorm (secondFundForm r T₀ V V) * frobNorm (secondFundForm r T₀ W W) :=
          abs_frobInner_le _ _
      _ ≤ Real.sqrt C * Real.sqrt C :=
          mul_le_mul (Real.sqrt_le_sqrt hVV) (Real.sqrt_le_sqrt hWW) (frobNorm_nonneg _)
            (Real.sqrt_nonneg _)
      _ = C := Real.mul_self_sqrt hC_nn
  have hlo : -C ≤ frobInner (secondFundForm r T₀ V V) (secondFundForm r T₀ W W) := (abs_le.mp hcs).1
  have hhi : frobInner (secondFundForm r T₀ V V) (secondFundForm r T₀ W W) ≤ C := (abs_le.mp hcs).2
  have hVW_nn : 0 ≤ frobNormSq (secondFundForm r T₀ V W) := frobNormSq_nonneg _
  have h2C : 4 *
    (m : ℝ) / (((m : ℝ) + 1) * sigmaMin (Nat.lt_of_lt_of_le Nat.zero_lt_one hm) T₀ ^ 2) = 2 * C :=
    by
    simp only [C]; ring
  rw [h2C, sectionalCurvature]
  exact ⟨by linarith, by linarith⟩

/-- **Universal Dimension- and Rank-Free Bound on the Riemann Curvature 4-Tensor on `M_r`:**
`|⟨R_{T₀}(X, Y) Z, W⟩| ≤ (4m / ((m + 1) σ_min(T₀)²)) ‖X‖_F ‖Y‖_F ‖Z‖_F ‖W‖_F`. -/
theorem riemannCurvature_bound {r : Fin m → ℕ} (hm : 1 ≤ m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r)
    {X Y Z W : Tensor d} (hX : X ∈ tangentSpace r T₀) (hY : Y ∈ tangentSpace r T₀)
    (hZ : Z ∈ tangentSpace r T₀) (hW : W ∈ tangentSpace r T₀) :
    |riemannCurvature r T₀ X Y Z W| ≤
      (4 * (m : ℝ) / (((m : ℝ) + 1) * sigmaMin (Nat.lt_of_lt_of_le Nat.zero_lt_one hm) T₀ ^ 2)) *
        frobNorm X * frobNorm Y * frobNorm Z * frobNorm W := by
  set C := 2 * (m : ℝ) / (((m : ℝ) + 1) * sigmaMin (Nat.lt_of_lt_of_le Nat.zero_lt_one hm) T₀ ^ 2)
  have hC_nn : 0 ≤ C := by positivity
  have hbound : ∀ {A B : Tensor d}, A ∈ tangentSpace r T₀ → B ∈ tangentSpace r T₀ →
      frobNorm (secondFundForm r T₀ A B) ≤ Real.sqrt C * frobNorm A * frobNorm B := by
    intro A B hA hB
    have hsq := secondFundForm_normSq_le hm hr hT₀ hA hB
    calc frobNorm (secondFundForm r T₀ A B)
        ≤ Real.sqrt (C * frobNormSq A * frobNormSq B) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (C * frobNormSq A) * frobNorm B := by
          rw [Real.sqrt_mul (mul_nonneg hC_nn (frobNormSq_nonneg A))]; rfl
      _ = Real.sqrt C * frobNorm A * frobNorm B := by
          rw [Real.sqrt_mul hC_nn]; rfl
  have h1 : |frobInner (secondFundForm r T₀ X W) (secondFundForm r T₀ Y Z)| ≤
      C * frobNorm X * frobNorm Y * frobNorm Z * frobNorm W := by
    calc |frobInner (secondFundForm r T₀ X W) (secondFundForm r T₀ Y Z)|
        ≤ frobNorm (secondFundForm r T₀ X W) * frobNorm (secondFundForm r T₀ Y Z) :=
          abs_frobInner_le _ _
      _ ≤ (Real.sqrt C * frobNorm X * frobNorm W) * (Real.sqrt C * frobNorm Y * frobNorm Z) :=
          mul_le_mul (hbound hX hW) (hbound hY hZ) (frobNorm_nonneg _)
            (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (frobNorm_nonneg _)) (frobNorm_nonneg _))
      _ = (Real.sqrt C * Real.sqrt C) * frobNorm X * frobNorm Y * frobNorm Z * frobNorm W := by ring
      _ = C * frobNorm X * frobNorm Y * frobNorm Z * frobNorm W := by rw [Real.mul_self_sqrt hC_nn]
  have h2 : |frobInner (secondFundForm r T₀ X Z) (secondFundForm r T₀ Y W)| ≤
      C * frobNorm X * frobNorm Y * frobNorm Z * frobNorm W := by
    calc |frobInner (secondFundForm r T₀ X Z) (secondFundForm r T₀ Y W)|
        ≤ frobNorm (secondFundForm r T₀ X Z) * frobNorm (secondFundForm r T₀ Y W) :=
          abs_frobInner_le _ _
      _ ≤ (Real.sqrt C * frobNorm X * frobNorm Z) * (Real.sqrt C * frobNorm Y * frobNorm W) :=
          mul_le_mul (hbound hX hZ) (hbound hY hW) (frobNorm_nonneg _)
            (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (frobNorm_nonneg _)) (frobNorm_nonneg _))
      _ = (Real.sqrt C * Real.sqrt C) * frobNorm X * frobNorm Y * frobNorm Z * frobNorm W := by ring
      _ = C * frobNorm X * frobNorm Y * frobNorm Z * frobNorm W := by rw [Real.mul_self_sqrt hC_nn]
  have htri : |riemannCurvature r T₀ X Y Z W| ≤
      |frobInner (secondFundForm r T₀ X W) (secondFundForm r T₀ Y Z)| +
      |frobInner (secondFundForm r T₀ X Z) (secondFundForm r T₀ Y W)| := abs_sub _ _
  have h2C : 4 *
    (m : ℝ) / (((m : ℝ) + 1) * sigmaMin (Nat.lt_of_lt_of_le Nat.zero_lt_one hm) T₀ ^ 2) = 2 * C :=
    by
    simp only [C]; ring
  rw [h2C]
  linarith

/-- **Tangential-Acceleration-Corrected Polynomial Surface `corrPolySurface td g₁ g₂ s t`:**
Stays in `M_r` on an explicit neighborhood of `(0, 0)`, satisfies `T(0, 0) = T₀`, and has exact
mixed-difference parity expansion with leading `(1, 0)` term `V`, `(0, 1)` term `W`, and
exact `(1, 1)` mixed term `secondFundFormGauge td g₁ g₂` (zero tangential acceleration!). -/
lemma exists_tangential_correction {r : Fin m → ℕ} (hm : 0 < m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r) (td : TuckerDecomp r T₀)
    (g₁ g₂ : TangentGauge td) :
    ∃ ddU : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r j)) ℝ,
      (∀ j, (td.factor j)ᵀ * ddU j = 0) ∧
      (∀ j, ddU j * modeUnfold j td.core =
        (g₂.dFactor j * modeUnfold j g₁.dCore + g₁.dFactor j * modeUnfold j g₂.dCore) -
        projRowsKer td j (g₂.dFactor j * modeUnfold j g₁.dCore +
          g₁.dFactor j * modeUnfold j g₂.dCore)) := by
  have hsmin : 0 < sigmaMin hm T₀ := sigmaMin_pos hm hr hT₀
  have hmode : ∀ j : Fin m, ∃ D : Matrix (Fin (d j)) (Fin (r j)) ℝ,
      (td.factor j)ᵀ * D = 0 ∧
      D * modeUnfold j td.core =
        (g₂.dFactor j * modeUnfold j g₁.dCore + g₁.dFactor j * modeUnfold j g₂.dCore) -
        projRowsKer td j (g₂.dFactor j * modeUnfold j g₁.dCore +
          g₁.dFactor j * modeUnfold j g₂.dCore) := by
    intro j
    let M := g₂.dFactor j * modeUnfold j g₁.dCore + g₁.dFactor j * modeUnfold j g₂.dCore
    let N := M - projRowsKer td j M
    -- Each row a of N is orthogonal to ker C_{(j)}, hence lies in range C_{(j)}ᵀ!
    have hrow_range : ∀ a : Fin (d j), ∃ v : Fin (r j) → ℝ,
        (modeUnfold j td.core)ᵀ.mulVec v = fun β => N a β := by
      intro a
      let row : ModeComplIdx r j → ℝ := fun β => N a β
      let R := LinearMap.range (modeUnfold j td.core)ᵀ.mulVecLin
      obtain ⟨p, ⟨hpR, hp_orth⟩, _⟩ := exists_unique_orthProj R row
      have hker : (modeUnfold j td.core).mulVec (row - p) = 0 := by
        ext α
        have hmem : (fun γ => modeUnfold j td.core α γ) ∈ R := ⟨Pi.single α 1, by
          ext γ
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          rw [Finset.sum_eq_single α]
          · simp
          · intro δ _ hδ; simp [Pi.single_eq_of_ne hδ]
          · intro h; exact absurd (Finset.mem_univ α) h⟩
        simpa [Matrix.mulVec, dotProduct, mul_comm] using hp_orth _ hmem
      have hrow_orth_ker : dotProduct row (row - p) = 0 :=
        projRowsKer_sub_orth td j M a (row - p) hker
      have hsub_zero : row - p = 0 := by
        have hdot0 : dotProduct (row - p) (row - p) = 0 := by
          have hp_o : dotProduct (row - p) p = 0 := hp_orth p hpR
          rw [sub_dotProduct, hrow_orth_ker, dotProduct_comm p (row - p), hp_o, sub_self]
        exact (dotProduct_self_eq_zero_iff _).mp hdot0
      have hrow_eq_p : row = p := sub_eq_zero.mp hsub_zero
      rcases hpR with ⟨v, hv⟩
      exact ⟨v, by change (modeUnfold j td.core)ᵀ.mulVecLin v = row; rw [hv, hrow_eq_p]⟩
    choose v hv using hrow_range
    let D : Matrix (Fin (d j)) (Fin (r j)) ℝ := fun a α => v a α
    have hDC : D * modeUnfold j td.core = N := by
      ext a β
      have h := congrFun (hv a) β
      rw [Matrix.mul_apply]
      simpa [D, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using h
    -- Show U_jᵀ * D = 0 via coercivity: (U_jᵀ * D) * C_{(j)} = U_jᵀ * N = 0!
    have hUD : (td.factor j)ᵀ * D = 0 := by
      have hUM : (td.factor j)ᵀ * M = 0 := by
        simp only [M, Matrix.mul_add, ← Matrix.mul_assoc, g₁.orth j, g₂.orth j, Matrix.zero_mul,
          add_zero]
      have hUP : (td.factor j)ᵀ * projRowsKer td j M = 0 := by
        ext α β
        let K := LinearMap.ker (modeUnfold j td.core).mulVecLin
        let rowA : ModeComplIdx r j → ℝ := fun γ => ((td.factor j)ᵀ * projRowsKer td j M) α γ
        have hrowA_mem : rowA ∈ K := by
          have hlin : rowA = ∑ a : Fin (d j), td.factor j a α • projRowsKer td j M a := by
            ext γ; simp [rowA, Matrix.mul_apply, Matrix.transpose_apply]
          rw [hlin]
          exact Submodule.sum_mem K fun a _ => Submodule.smul_mem K _ (projRowsKer_mem_ker td j M a)
        have hrowA_orth : ∀ q ∈ K, dotProduct (0 - rowA) q = 0 := by
          intro q hq
          have hsub : (0 - rowA) = ∑ a : Fin (d j),
            td.factor j a α • ((fun γ => M a γ) - projRowsKer td j M a) := by
            ext γ
            have hMα : ∑ a : Fin (d j), td.factor j a α * M a γ = 0 := by
              have := congrFun (congrFun hUM α) γ;
                simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
            simp only [Pi.sub_apply, Pi.zero_apply, rowA, Matrix.mul_apply, Matrix.transpose_apply,
              Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, hMα]
          rw [hsub, sum_dotProduct]
          exact Finset.sum_eq_zero fun a _ => by
            rw [smul_dotProduct, projRowsKer_sub_orth td j M a q hq, smul_zero]
        have hdot0 : dotProduct rowA rowA = 0 := by
          simpa [sub_eq_add_neg, neg_dotProduct] using hrowA_orth rowA hrowA_mem
        exact congrFun ((dotProduct_self_eq_zero_iff rowA).mp hdot0) β
      have hUDC : ((td.factor j)ᵀ * D) * modeUnfold j td.core = 0 := by
        rw [Matrix.mul_assoc, hDC, Matrix.mul_sub, hUM, hUP, sub_self]
      have hcoerc := sigmaMin_sq_mul_matFrobSq_le hm td j ((td.factor j)ᵀ * D) hsmin.le
      rw [hUDC] at hcoerc
      have h0 : matFrobSq ((td.factor j)ᵀ * D) = 0 := by
        have hzero : matFrobSq (0 : Matrix (Fin (r j)) (ModeComplIdx r j) ℝ) = 0 := by
          simp [matFrobSq]
        rw [hzero] at hcoerc
        nlinarith [sq_pos_of_pos hsmin, matFrobSq_nonneg ((td.factor j)ᵀ * D)]
      ext α β
      have hα0 : ∑ γ, (((td.factor j)ᵀ * D) α γ) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp
          h0 α (Finset.mem_univ α)
      have hβ0 : (((td.factor j)ᵀ * D) α β) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hα0 β (Finset.mem_univ β)
      exact sq_eq_zero_iff.mp hβ0
    exact ⟨D, hUD, hDC⟩
  choose ddU hddU_orth hddU_eq using hmode
  exact ⟨ddU, hddU_orth, hddU_eq⟩

end TuckerGeometry

/-! ## Section 3A: Self-Contained Exponential Function & Exact Daniell–Lebesgue Integral on `ℝⁿ` -/

section RealExp

/-- Real exponential function defined via its convergent Maclaurin series `∑' k, x^k / k!`. -/
noncomputable def realExp (x : ℝ) : ℝ := ∑' k : ℕ, x ^ k / (k.factorial : ℝ)

lemma factorial_pos_real (k : ℕ) : (0 : ℝ) < (k.factorial : ℝ) := by
  exact_mod_cast Nat.factorial_pos k

lemma summable_abs_exp_term (x : ℝ) : Summable (fun k : ℕ => |x| ^ k / (k.factorial : ℝ)) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 * |x| ≤ (N : ℝ) + 1 :=
    exists_nat_gt (2 * |x|) |>.imp fun N h => by linarith
  have hbound : ∀ j : ℕ, |x| ^ (N + j) / ((N + j).factorial : ℝ) ≤
      (|x| ^ N / (N.factorial : ℝ)) * ((1 / 2 : ℝ) ^ j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        have hstep : |x| ^ (N + (j + 1)) / ((N + (j + 1)).factorial : ℝ) =
            (|x| ^ (N + j) / ((N + j).factorial : ℝ)) * (|x| / ((N + j + 1 : ℕ) : ℝ)) := by
          rw [← Nat.add_assoc, pow_succ, Nat.factorial_succ, Nat.cast_mul]
          have hf : ((N + j).factorial : ℝ) ≠ 0 := (factorial_pos_real _).ne'
          have hn : ((N + j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hf, hn]
        rw [hstep, pow_succ]
        have hratio : |x| / ((N + j + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
          have hden : (0 : ℝ) < ((N + j + 1 : ℕ) : ℝ) := by positivity
          rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
          have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          push_cast
          linarith
        have hnn1 : 0 ≤ |x| ^ (N + j) / ((N + j).factorial : ℝ) :=
          div_nonneg (pow_nonneg (abs_nonneg x) _) (factorial_pos_real _).le
        have hnn2 : 0 ≤ (|x| ^ N / (N.factorial : ℝ)) * (1 / 2 : ℝ) ^ j := by positivity
        calc (|x| ^ (N + j) / ((N + j).factorial : ℝ)) * (|x| / ((N + j + 1 : ℕ) : ℝ))
            ≤ (|x| ^ (N + j) / ((N + j).factorial : ℝ)) * (1 / 2) :=
              mul_le_mul_of_nonneg_left hratio hnn1
          _ ≤ ((|x| ^ N / (N.factorial : ℝ)) * (1 / 2 : ℝ) ^ j) * (1 / 2) :=
              mul_le_mul_of_nonneg_right ih (by norm_num)
          _ = (|x| ^ N / (N.factorial : ℝ)) * ((1 / 2 : ℝ) ^ j * (1 / 2)) := by ring
  have hgeom : Summable (fun j : ℕ => (|x| ^ N / (N.factorial : ℝ)) * ((1 / 2 : ℝ) ^ j)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hshift : Summable (fun j : ℕ => |x| ^ (j + N) / ((j + N).factorial : ℝ)) := by
    have h0 : Summable (fun j : ℕ => |x| ^ (N + j) / ((N + j).factorial : ℝ)) :=
      Summable.of_nonneg_of_le (fun j =>
        div_nonneg (pow_nonneg (abs_nonneg x) _) (factorial_pos_real _).le)
        hbound hgeom
    simpa only [Nat.add_comm] using h0
  exact (summable_nat_add_iff N).mp hshift

lemma summable_exp_term (x : ℝ) : Summable (fun k : ℕ => x ^ k / (k.factorial : ℝ)) := by
  refine Summable.of_norm ?_
  convert summable_abs_exp_term x using 1
  ext k
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (factorial_pos_real k)]

lemma realExp_zero : realExp 0 = 1 := by
  rw [realExp, tsum_eq_single 0]
  · simp
  · intro k hk; simp [zero_pow hk]

lemma sum_range_add_pow_div (a b : ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (a + b) ^ k / (k.factorial : ℝ) =
    ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p => p.1 + p.2 ≤ N),
      (a ^ p.1 / (p.1.factorial : ℝ)) * (b ^ p.2 / (p.2.factorial : ℝ)) := by
  have hterm : ∀ k : ℕ, (a + b) ^ k / (k.factorial : ℝ) =
      ∑ i ∈ Finset.range (k + 1),
        (a ^ i / (i.factorial : ℝ)) * (b ^ (k - i) / ((k - i).factorial : ℝ)) := by
    intro k
    rw [add_pow, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hch : ((k.choose i : ℕ) : ℝ) * (i.factorial : ℝ) * ((k - i).factorial : ℝ) =
      (k.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
    have hf1 : (i.factorial : ℝ) ≠ 0 := (factorial_pos_real i).ne'
    have hf2 : ((k - i).factorial : ℝ) ≠ 0 := (factorial_pos_real (k - i)).ne'
    have hf3 : (k.factorial : ℝ) ≠ 0 := (factorial_pos_real k).ne'
    rw [← div_eq_mul_inv]
    field_simp [hf1, hf2, hf3]
    calc a ^ i * b ^ (k - i) * ↑(k.choose i) * ↑i.factorial * ↑(k - i).factorial
        = a ^ i * b ^ (k - i) * (↑(k.choose i) * ↑i.factorial * ↑(k - i).factorial) := by ring
      _ = a ^ i * b ^ (k - i) * ↑k.factorial := by rw [hch]
  simp_rw [hterm]
  trans ∑ x ∈ (Finset.range (N + 1)).sigma (fun k => Finset.range (k + 1)),
      (a ^ x.2 / (x.2.factorial : ℝ)) * (b ^ (x.1 - x.2) / ((x.1 - x.2).factorial : ℝ))
  · exact (Finset.sum_sigma (Finset.range (N + 1)) (fun k => Finset.range (k + 1))
      (fun x =>
        (a ^ x.2 / (x.2.factorial : ℝ)) * (b ^ (x.1 - x.2) / ((x.1 - x.2).factorial : ℝ)))).symm
  symm
  refine Finset.sum_bij (fun p _ => (⟨p.1 + p.2, p.1⟩ : (k : ℕ) × ℕ)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    simp only [Finset.mem_sigma, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le hp.2, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩
  · intro p₁ _ p₂ _ h
    have h1 : p₁.1 + p₁.2 = p₂.1 + p₂.2 := congrArg Sigma.fst h
    have h2 : p₁.1 = p₂.1 := by
      have := congrArg Sigma.snd h
      simpa using this
    exact Prod.ext h2 (by omega)
  · rintro ⟨k, i⟩ hki
    simp only [Finset.mem_sigma, Finset.mem_range] at hki
    refine ⟨(i, k - i), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
  · intro p _
    simp

lemma realExp_add (x y : ℝ) : realExp (x + y) = realExp x * realExp y := by
  have hlim_x : Tendsto (fun N => ∑ i ∈ Finset.range (N + 1), x ^ i / (i.factorial : ℝ))
      atTop (𝓝 (realExp x)) :=
    (summable_exp_term x).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hlim_y : Tendsto (fun N => ∑ j ∈ Finset.range (N + 1), y ^ j / (j.factorial : ℝ))
      atTop (𝓝 (realExp y)) :=
    (summable_exp_term y).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hlim_xy : Tendsto (fun N => ∑ k ∈ Finset.range (N + 1), (x + y) ^ k / (k.factorial : ℝ))
      atTop (𝓝 (realExp (x + y))) :=
    (summable_exp_term (x + y)).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hprod_lim : Tendsto (fun N =>
      (∑ i ∈ Finset.range (N + 1), x ^ i / (i.factorial : ℝ)) *
      (∑ j ∈ Finset.range (N + 1), y ^ j / (j.factorial : ℝ)))
      atTop (𝓝 (realExp x * realExp y)) := hlim_x.mul hlim_y
  have hdiff_lim : Tendsto (fun N =>
      (∑ i ∈ Finset.range (N + 1), x ^ i / (i.factorial : ℝ)) *
      (∑ j ∈ Finset.range (N + 1), y ^ j / (j.factorial : ℝ)) -
      ∑ k ∈ Finset.range (N + 1), (x + y) ^ k / (k.factorial : ℝ))
      atTop (𝓝 0) := by
    have hbound : ∀ N : ℕ,
        |(∑ i ∈ Finset.range (N + 1), x ^ i / (i.factorial : ℝ)) *
         (∑ j ∈ Finset.range (N + 1), y ^ j / (j.factorial : ℝ)) -
         ∑ k ∈ Finset.range (N + 1), (x + y) ^ k / (k.factorial : ℝ)| ≤
        ((∑ i ∈ Finset.range (N + 1), |x| ^ i / (i.factorial : ℝ)) *
         (∑ j ∈ Finset.range (N + 1), |y| ^ j / (j.factorial : ℝ)) -
         ∑ k ∈ Finset.range (N + 1), (|x| + |y|) ^ k / (k.factorial : ℝ)) := by
      intro N
      have hsq_prod : ∀ a b : ℝ,
          (∑ i ∈ Finset.range (N + 1), a ^ i / (i.factorial : ℝ)) *
          (∑ j ∈ Finset.range (N + 1), b ^ j / (j.factorial : ℝ)) =
          ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
            (a ^ p.1 / (p.1.factorial : ℝ)) * (b ^ p.2 / (p.2.factorial : ℝ)) := by
        intro a b
        rw [Finset.sum_product, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      rw [hsq_prod x y, sum_range_add_pow_div x y N, hsq_prod |x| |y|,
        sum_range_add_pow_div |x| |y| N]
      let sq := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
      have hsplit : ∀ f : ℕ × ℕ → ℝ,
          ∑ p ∈ sq, f p - ∑ p ∈ sq.filter (fun p => p.1 + p.2 ≤ N), f p =
          ∑ p ∈ sq.filter (fun p => ¬ p.1 + p.2 ≤ N), f p := by
        intro f
        have h := Finset.sum_filter_add_sum_filter_not sq (fun p => p.1 + p.2 ≤ N) f
        linarith
      rw [hsplit, hsplit]
      calc |∑ p ∈ sq.filter (fun p => ¬p.1 + p.2 ≤ N),
              (x ^ p.1 / (p.1.factorial : ℝ)) * (y ^ p.2 / (p.2.factorial : ℝ))|
          ≤ ∑ p ∈ sq.filter (fun p => ¬p.1 + p.2 ≤ N),
              |(x ^ p.1 / (p.1.factorial : ℝ)) * (y ^ p.2 / (p.2.factorial : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ p ∈ sq.filter (fun p => ¬p.1 + p.2 ≤ N),
              (|x| ^ p.1 / (p.1.factorial : ℝ)) * (|y| ^ p.2 / (p.2.factorial : ℝ)) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [abs_mul, abs_div, abs_div, abs_pow, abs_pow,
              abs_of_pos (factorial_pos_real p.1), abs_of_pos (factorial_pos_real p.2)]
    have hupper : ∀ N : ℕ,
        (∑ i ∈ Finset.range (N + 1), |x| ^ i / (i.factorial : ℝ)) *
        (∑ j ∈ Finset.range (N + 1), |y| ^ j / (j.factorial : ℝ)) -
        ∑ k ∈ Finset.range (N + 1), (|x| + |y|) ^ k / (k.factorial : ℝ) ≤
        ∑ k ∈ Finset.range (2 * N + 1), (|x| + |y|) ^ k / (k.factorial : ℝ) -
        ∑ k ∈ Finset.range (N + 1), (|x| + |y|) ^ k / (k.factorial : ℝ) := by
      intro N
      suffices h : (∑ i ∈ Finset.range (N + 1), |x| ^ i / (i.factorial : ℝ)) *
          (∑ j ∈ Finset.range (N + 1), |y| ^ j / (j.factorial : ℝ)) ≤
          ∑ k ∈ Finset.range (2 * N + 1), (|x| + |y|) ^ k / (k.factorial : ℝ) by linarith
      have hsq : (∑ i ∈ Finset.range (N + 1), |x| ^ i / (i.factorial : ℝ)) *
          (∑ j ∈ Finset.range (N + 1), |y| ^ j / (j.factorial : ℝ)) =
          ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
            (|x| ^ p.1 / (p.1.factorial : ℝ)) * (|y| ^ p.2 / (p.2.factorial : ℝ)) := by
        rw [Finset.sum_product, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      rw [hsq, sum_range_add_pow_div |x| |y| (2 * N)]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => by positivity)
      intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hlim_abs :
      Tendsto (fun N => ∑ k ∈ Finset.range (N + 1), (|x| + |y|) ^ k / (k.factorial : ℝ))
        atTop (𝓝 (realExp (|x| + |y|))) :=
      (summable_exp_term (|x| + |y|)).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have hlim_abs2 :
      Tendsto (fun N => ∑ k ∈ Finset.range (2 * N + 1), (|x| + |y|) ^ k / (k.factorial : ℝ))
        atTop (𝓝 (realExp (|x| + |y|))) := by
      have hmono : Tendsto (fun N : ℕ => 2 * N + 1) atTop atTop :=
        tendsto_atTop_mono (fun N => by omega : ∀ N, N ≤ 2 * N + 1) tendsto_id
      exact (summable_exp_term (|x| + |y|)).hasSum.tendsto_sum_nat.comp hmono
    have hlim_zero : Tendsto (fun N =>
        ∑ k ∈ Finset.range (2 * N + 1), (|x| + |y|) ^ k / (k.factorial : ℝ) -
        ∑ k ∈ Finset.range (N + 1), (|x| + |y|) ^ k / (k.factorial : ℝ)) atTop (𝓝 0) := by
      simpa using hlim_abs2.sub hlim_abs
    refine squeeze_zero_norm (fun N => ?_) hlim_zero
    rw [Real.norm_eq_abs]
    exact le_trans (hbound N) (hupper N)
  have hdiff_lim2 := hprod_lim.sub hlim_xy
  have heq0 : realExp x * realExp y - realExp (x + y) = 0 :=
    tendsto_nhds_unique hdiff_lim2 hdiff_lim
  linarith

lemma realExp_ge_one_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 1 ≤ realExp x := by
  have h1 : x ^ 0 / ((0 : ℕ).factorial : ℝ) = 1 := by simp
  rw [← h1, realExp]
  exact (summable_exp_term x).le_tsum 0 fun k _ =>
    div_nonneg (pow_nonneg hx k) (factorial_pos_real k).le

lemma realExp_ge_one_add_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 1 + x ≤ realExp x := by
  rw [realExp]
  have hsum : ∑ k ∈ Finset.range 2, x ^ k / (k.factorial : ℝ) = 1 + x := by
    simp [Finset.sum_range_succ]
  rw [← hsum]
  exact (summable_exp_term x).sum_le_tsum (Finset.range 2) fun k _ =>
    div_nonneg (pow_nonneg hx k) (factorial_pos_real k).le

lemma realExp_pos (x : ℝ) : 0 < realExp x := by
  by_cases hx : 0 ≤ x
  · linarith [realExp_ge_one_of_nonneg hx]
  · have hpos : 0 < realExp (-x) := by linarith [realExp_ge_one_of_nonneg (by linarith : 0 ≤ -x)]
    have hmul : realExp x * realExp (-x) = 1 := by rw [← realExp_add, add_neg_cancel, realExp_zero]
    nlinarith

lemma realExp_neg (x : ℝ) : realExp (-x) = (realExp x)⁻¹ := by
  have hmul : realExp x * realExp (-x) = 1 := by rw [← realExp_add, add_neg_cancel, realExp_zero]
  exact eq_inv_of_mul_eq_one_right hmul

lemma realExp_sub (x y : ℝ) : realExp (x - y) = realExp x / realExp y := by
  rw [sub_eq_add_neg, realExp_add, realExp_neg, div_eq_mul_inv]

lemma realExp_mono {x y : ℝ} (h : x ≤ y) : realExp x ≤ realExp y := by
  have h1 : 1 ≤ realExp (y - x) := realExp_ge_one_of_nonneg (sub_nonneg.mpr h)
  have h2 : realExp y = realExp x * realExp (y - x) := by rw [← realExp_add]; ring_nf
  rw [h2]
  nlinarith [realExp_pos x]

/-- Exact order-2 Taylor remainder bound: `|realExp x - (1 + x + x²/2)| ≤ |x|³` for `|x| ≤ 1`. -/
lemma realExp_taylor2_bound {x : ℝ} (hx : |x| ≤ 1) :
    |realExp x - (1 + x + x ^ 2 / 2)| ≤ |x| ^ 3 := by
  have hfac : ∀ j : ℕ, 6 * (2 : ℝ) ^ j ≤ ((j + 3).factorial : ℝ) := by
    intro j
    induction j with
    | zero => norm_num [Nat.factorial]
    | succ j ih =>
        rw [pow_succ, show j + 1 + 3 = (j + 3) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
        have hge2 : (2 : ℝ) ≤ ((j + 3 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ j + 3 + 1)
        have hnn : 0 ≤ 6 * (2 : ℝ) ^ j := by positivity
        calc 6 * ((2 : ℝ) ^ j * 2) = 2 * (6 * (2 : ℝ) ^ j) := by ring
          _ ≤ ((j + 3 + 1 : ℕ) : ℝ) * (6 * (2 : ℝ) ^ j) := mul_le_mul_of_nonneg_right hge2 hnn
          _ ≤ ((j + 3 + 1 : ℕ) : ℝ) * ((j + 3).factorial : ℝ) :=
              mul_le_mul_of_nonneg_left ih (by positivity)
  have hterm_le6 : ∀ j : ℕ, |x| ^ (j + 3) / ((j + 3).factorial : ℝ) ≤
      (|x| ^ 3 / 6) * (1 / 2 : ℝ) ^ j := by
    intro j
    have hpow : |x| ^ (j + 3) ≤ |x| ^ 3 := by
      rw [pow_add]
      exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg x) 3) (pow_le_one₀ (abs_nonneg x) hx)
    have hden_pos : (0 : ℝ) < 6 * (2 : ℝ) ^ j := mul_pos (by norm_num) (pow_pos (by norm_num) j)
    have hdiv : |x| ^ (j + 3) / ((j + 3).factorial : ℝ) ≤ |x| ^ 3 / (6 * (2 : ℝ) ^ j) :=
      div_le_div₀ (pow_nonneg (abs_nonneg x) 3) hpow hden_pos (hfac j)
    have heq : |x| ^ 3 / (6 * (2 : ℝ) ^ j) = (|x| ^ 3 / 6) * (1 / 2 : ℝ) ^ j := by
      rw [one_div, inv_pow, div_eq_mul_inv, mul_inv, div_eq_mul_inv, mul_assoc]
    exact heq ▸ hdiv
  have hsplit := (summable_exp_term x).sum_add_tsum_nat_add 3
  have hsum3 : ∑ k ∈ Finset.range 3, x ^ k / (k.factorial : ℝ) = 1 + x + x ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum3] at hsplit
  have htail : realExp x - (1 + x + x ^ 2 / 2) =
      ∑' j : ℕ, x ^ (j + 3) / ((j + 3).factorial : ℝ) := by
    rw [realExp, ← hsplit]; ring
  rw [htail]
  have hsum_abs : Summable (fun j : ℕ => |x| ^ (j + 3) / ((j + 3).factorial : ℝ)) :=
    (summable_nat_add_iff 3).mpr (summable_abs_exp_term x)
  have hgeom6 : Summable (fun j : ℕ => (|x| ^ 3 / 6) * (1 / 2 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hnorm_eq : (fun j : ℕ => ‖x ^ (j + 3) / ((j + 3).factorial : ℝ)‖) =
      (fun j : ℕ => |x| ^ (j + 3) / ((j + 3).factorial : ℝ)) := by
    ext j
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (factorial_pos_real _)]
  have hsum_norm : Summable (fun j : ℕ => ‖x ^ (j + 3) / ((j + 3).factorial : ℝ)‖) :=
    hnorm_eq.symm ▸ hsum_abs
  have hnorm_le : |∑' j : ℕ, x ^ (j + 3) / ((j + 3).factorial : ℝ)| ≤
      ∑' j : ℕ, |x| ^ (j + 3) / ((j + 3).factorial : ℝ) := by
    rw [← Real.norm_eq_abs, ← hnorm_eq]
    exact norm_tsum_le_tsum_norm hsum_norm
  have htsum_le : ∑' j : ℕ, |x| ^ (j + 3) / ((j + 3).factorial : ℝ) ≤
      ∑' j : ℕ, (|x| ^ 3 / 6) * (1 / 2 : ℝ) ^ j :=
    hsum_abs.tsum_le_tsum hterm_le6 hgeom6
  have hval6 : ∑' j : ℕ, (|x| ^ 3 / 6) * (1 / 2 : ℝ) ^ j = |x| ^ 3 / 3 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    have h2 : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
    rw [h2]; ring
  have hnn : 0 ≤ |x| ^ 3 := pow_nonneg (abs_nonneg x) 3
  calc |∑' j : ℕ, x ^ (j + 3) / ((j + 3).factorial : ℝ)|
      ≤ ∑' j : ℕ, |x| ^ (j + 3) / ((j + 3).factorial : ℝ) := hnorm_le
    _ ≤ ∑' j : ℕ, (|x| ^ 3 / 6) * (1 / 2 : ℝ) ^ j := htsum_le
    _ = |x| ^ 3 / 3 := hval6
    _ ≤ |x| ^ 3 := by linarith only [hnn]

lemma realExp_taylor1_bound {x : ℝ} (hx : |x| ≤ 1) :
    |realExp x - (1 + x)| ≤ 2 * |x| ^ 2 := by
  have h2 := realExp_taylor2_bound hx
  have h1 : |realExp x - (1 + x)| = |(realExp x - (1 + x + x ^ 2 / 2)) + x ^ 2 / 2| := by
    congr 1; ring
  rw [h1]
  have htri := abs_add_le (realExp x - (1 + x + x ^ 2 / 2)) (x ^ 2 / 2)
  have hsq : |x ^ 2 / 2| = |x| ^ 2 / 2 := by rw [abs_div, abs_pow]; norm_num
  have hnn : 0 ≤ |x| ^ 2 := sq_nonneg |x|
  have hcube : |x| ^ 3 ≤ |x| ^ 2 := by nlinarith [abs_nonneg x]
  linarith


end RealExp
end SolveAll.TuckerManifoldIntrinsicCRLB

end

end Papers.tucker_crlb
