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

public import Papers.tucker_crlb.Part02

/-!
# General-Rank Intrinsic Cramér–Rao Lower Bounds and Curvature Geometry on Tucker Manifolds (Part
3)

Part 3 of 13 of the Lean 4 formalization of Hexagon `2612.01057v1`.
-/

namespace Papers.tucker_crlb

@[expose] public section

open scoped BigOperators Matrix ENNReal
open Finset Filter Topology
namespace SolveAll.TuckerManifoldIntrinsicCRLB
section TuckerGeometry
variable {m : ℕ} {d : Fin m → ℕ}

/-- Converse characterization: any tensor annihilating all normal test pairs `(u, w)` lies in
`tuckerTangentSubspace td`. -/
lemma mem_tuckerTangentSubspace_of_normal_orth {r : Fin m → ℕ} {T₀ : Tensor d}
    (td : TuckerDecomp r T₀) (X : Tensor d)
    (hX : ∀ (j : Fin m) (u : Fin (d j) → ℝ), (td.factor j)ᵀ.mulVec u = 0 →
      ∀ (w : ModeComplIdx d j → ℝ), (modeUnfold j T₀).mulVec w = 0 →
        dotProduct u ((modeUnfold j X).mulVec w) = 0) :
    X ∈ tuckerTangentSubspace td := by
  let S := tuckerTangentSubspace td
  let Y := X - projSubspace S X
  suffices hY0 : Y = 0 by
    have hEq : X = projSubspace S X := sub_eq_zero.mp hY0
    rw [hEq]; exact projSubspace_mem S X
  have hY_orth_S : ∀ Z ∈ S, frobInner Y Z = 0 := fun Z hZ => projSubspace_orth S X hZ
  have hY_orth_norm : ∀ (j : Fin m) (u : Fin (d j) → ℝ), (td.factor j)ᵀ.mulVec u = 0 →
      ∀ (w : ModeComplIdx d j → ℝ), (modeUnfold j T₀).mulVec w = 0 →
        dotProduct u ((modeUnfold j Y).mulVec w) = 0 := by
    intro j u hu w hw
    have hsub : modeUnfold j Y = modeUnfold j X - modeUnfold j (projSubspace S X) := rfl
    rw [hsub, Matrix.sub_mulVec, dotProduct_sub, hX j u hu w hw,
      tangent_normal_orth td (projSubspace_mem S X) j u hu w hw, sub_self]
  have hUnfold_T0 : ∀ j : Fin m, modeUnfold j T₀ =
      td.factor j * modeUnfold j td.core * (kronCompl j td.factor)ᵀ := by
    intro j; have h :=
      congrArg (modeUnfold j) td.reconstruct; rw [modeUnfold_tuckerProd] at h; exact h.symm
  -- Show blockProj td B Y = 0 for every B : Finset (Fin m)
  rw [← sum_blockProj td Y]
  refine Finset.sum_eq_zero fun B _ => ?_
  by_cases hB0 : B = ∅
  · subst hB0
    -- blockProj td ∅ Y = tuckerProd C' U for C' = Y × Uᵀ
    let C' : Tensor r :=
      fun α => ∑ idx' : TensorIdx d, Y idx' * ∏ j : Fin m, td.factor j (idx' j) (α j)
    have hC'_zero : C' = 0 := by
      have hmem : tuckerProd C' td.factor ∈ S := by
        refine ⟨⟨C', fun _ => 0, fun _ => by simp⟩, ?_⟩
        simp [gaugeToTangent, tuckerProd_update_zero]
      have horth := hY_orth_S _ hmem
      have heq : frobInner Y (tuckerProd C' td.factor) = frobNormSq C' := by
        simp only [frobInner, tuckerProd, frobNormSq]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => ?_
        have hl : ∑ idx : TensorIdx d, Y idx * (C' α * ∏ j : Fin m, td.factor j (idx j) (α j)) =
            C' α * ∑ idx : TensorIdx d, Y idx * ∏ j : Fin m, td.factor j (idx j) (α j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun idx _ => by ring
        rw [hl]
      rw [heq] at horth
      exact (frobNormSq_eq_zero_iff C').mp horth
    ext idx
    simp only [blockProj, Finset.notMem_empty, ↓reduceIte, Pi.zero_apply]
    have hfact : ∑ idx' : TensorIdx d, Y idx' *
        ∏ j : Fin m, (td.factor j * (td.factor j)ᵀ) (idx j) (idx' j) =
        tuckerProd C' td.factor idx := by
      simp only [tuckerProd, C']
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun idx' _ => ?_
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      have hmul : ∀ α : TensorIdx r,
          (∏ j : Fin m, td.factor j (idx' j) (α j)) * (∏ j : Fin m, td.factor j (idx j) (α j)) =
          ∏ j : Fin m, (td.factor j (idx j) (α j) * td.factor j (idx' j) (α j)) := by
        intro α; rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ => mul_comm _ _
      simp_rw [hmul]
      rw [(Fintype.prod_sum (fun (j : Fin m) (αj : Fin (r j)) =>
        td.factor j (idx j) αj * td.factor j (idx' j) αj)).symm]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [hfact, hC'_zero, tuckerProd_zero_core]; rfl
  · obtain ⟨j, hjB⟩ := Finset.ne_empty_iff_nonempty.mp hB0
    by_cases hB1 : B = {j}
    · subst hB1
      -- B = {j}: show N := (1 - U_j U_jᵀ) * mat_j(Y) * kronCompl j U = 0
      let PjPerp : Matrix (Fin (d j)) (Fin (d j)) ℝ := 1 - td.factor j * (td.factor j)ᵀ
      have hPj_orth : (td.factor j)ᵀ * PjPerp = 0 := by
        simp [PjPerp, Matrix.mul_sub, ← Matrix.mul_assoc, td.orthonormal j]
      let N : Matrix (Fin (d j)) (ModeComplIdx r j) ℝ :=
        PjPerp * modeUnfold j Y * kronCompl j td.factor
      have hN0 : N = 0 := by
        ext a β
        -- Show row a of N is 0 by showing it is orthogonal to range C_{(j)}ᵀ and ker C_{(j)}
        let row : ModeComplIdx r j → ℝ := fun γ => N a γ
        let u : Fin (d j) → ℝ := fun i => PjPerp a i
        have hu : (td.factor j)ᵀ.mulVec u = 0 := by
          ext α
          have h := congrFun (congrFun hPj_orth α) a
          have hsym : ∀ x y, PjPerp x y = PjPerp y x := by
            intro x y
            have hs : PjPerpᵀ = PjPerp := by
              simp [PjPerp, Matrix.transpose_sub, Matrix.transpose_mul]
            exact (congrFun (congrFun hs y) x)
          simp only [u, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
          rw [← h]
          exact Finset.sum_congr rfl fun i _ => by rw [hsym a i]
        have hrow_dot : ∀ q : ModeComplIdx r j → ℝ,
            dotProduct row q =
              dotProduct u ((modeUnfold j Y).mulVec ((kronCompl j td.factor).mulVec q)) := by
          intro q
          simp only [row, N, u, dotProduct, Matrix.mul_apply, Matrix.mulVec]
          calc ∑ γ, (∑ b, (∑ i, PjPerp a i * modeUnfold j Y i b) * kronCompl j td.factor b γ) * q γ
              = ∑ γ, ∑ b, ∑ i,
                PjPerp a i * (modeUnfold j Y i b * (kronCompl j td.factor b γ * q γ)) := by
                refine Finset.sum_congr rfl fun γ _ => ?_
                simp_rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun b _ => ?_
                refine Finset.sum_congr rfl fun i _ => by ring
            _ = ∑ b, ∑ γ, ∑ i,
              PjPerp a i * (modeUnfold j Y i b * (kronCompl j td.factor b γ * q γ)) :=
                Finset.sum_comm
            _ = ∑ b, ∑ i, ∑ γ,
              PjPerp a i * (modeUnfold j Y i b * (kronCompl j td.factor b γ * q γ)) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ i, ∑ b, ∑ γ,
              PjPerp a i * (modeUnfold j Y i b * (kronCompl j td.factor b γ * q γ)) :=
                Finset.sum_comm
            _ = ∑ i, PjPerp a i * ∑ b, modeUnfold j Y i b * ∑ γ, kronCompl j td.factor b γ * q γ :=
              by
                refine Finset.sum_congr rfl fun i _ => ?_
                simp_rw [← Finset.mul_sum]
        -- Orthogonal to ker C_{(j)}
        have hrow_ker : ∀ q : ModeComplIdx r j → ℝ, (modeUnfold j td.core).mulVec q = 0 →
            dotProduct row q = 0 := by
          intro q hq
          rw [hrow_dot q]
          refine hY_orth_norm j u hu ((kronCompl j td.factor).mulVec q) ?_
          rw [hUnfold_T0 j, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
            kronCompl_transpose_mul_self j td.factor td.orthonormal, Matrix.mul_one,
            ← Matrix.mulVec_mulVec, hq, Matrix.mulVec_zero]
        -- Orthogonal to range C_{(j)}ᵀ
        have hrow_range : ∀ v : Fin (r j) → ℝ,
            dotProduct row ((modeUnfold j td.core)ᵀ.mulVec v) = 0 := by
          intro v
          let dUj : Matrix (Fin (d j)) (Fin (r j)) ℝ := fun i α => u i * v α
          have hdUj : (td.factor j)ᵀ * dUj = 0 := by
            ext α γ
            rw [Matrix.mul_apply]
            simp_rw [Matrix.transpose_apply]
            simp only [dUj, Matrix.zero_apply]
            have h1 : ∑ i, td.factor j i α * (u i * v γ) =
                ((td.factor j)ᵀ.mulVec u α) * v γ := by
              simp [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
            rw [h1, hu, Pi.zero_apply, zero_mul]
          have hmem : tuckerProd td.core (Function.update td.factor j dUj) ∈ S := by
            refine ⟨⟨0, Function.update (fun _ => 0) j dUj, fun k => ?_⟩, ?_⟩
            · by_cases hkj : k = j
              · subst hkj; simpa using hdUj
              · simp [Function.update_of_ne hkj]
            · simp only [gaugeToTangent, tuckerProd_zero_core, zero_add]
              rw [Finset.sum_eq_single j]
              · simp
              · intro k _ hkj; simp [Function.update_of_ne hkj, tuckerProd_update_zero]
              · intro h; exact absurd (Finset.mem_univ j) h
          have horth := hY_orth_S _ hmem
          rw [frobInner_eq_modeUnfold j, modeUnfold_tuckerProd, Function.update_self] at horth
          have hk : kronCompl j (Function.update td.factor j dUj) = kronCompl j td.factor := by
            ext b γ; simp only [kronCompl]
            exact Finset.prod_congr rfl fun k _ => by rw [Function.update_of_ne k.property]
          rw [hk] at horth
          rw [hrow_dot]
          have hEq : dotProduct u ((modeUnfold j Y).mulVec ((kronCompl j td.factor).mulVec
              ((modeUnfold j td.core)ᵀ.mulVec v))) =
              ∑ i : Fin (d j), ∑ b : ModeComplIdx d j,
                modeUnfold j Y i b * (dUj * modeUnfold j td.core * (kronCompl j td.factor)ᵀ) i b :=
                  by
            simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, dUj]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            calc u i * (modeUnfold j Y i b * ∑ γ, kronCompl j td.factor b γ *
                    ∑ α, modeUnfold j td.core α γ * v α)
                = ∑ γ, ∑ α, u i * modeUnfold j Y i b * kronCompl j td.factor b γ *
                    modeUnfold j td.core α γ * v α := by
                  simp_rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun α _ => by ring
              _ = modeUnfold j Y i b * ∑ γ, (∑ α, u i * v α * modeUnfold j td.core α γ) *
                    kronCompl j td.factor b γ := by
                  simp_rw [Finset.sum_mul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun α _ => by ring
          rw [hEq, horth]
        -- Split row = p + (row - p) with p ∈ range C_{(j)}ᵀ and (row - p) ∈ ker C_{(j)}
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
          have ho := hp_orth _ hmem
          simpa [Matrix.mulVec, dotProduct, mul_comm] using ho
        rcases hpR with ⟨v, hv⟩
        have hdot0 : dotProduct row row = 0 := by
          have hsplit : row = p + (row - p) := by abel
          calc dotProduct row row
              = dotProduct row (p + (row - p)) := by rw [← hsplit]
            _ = dotProduct row p + dotProduct row (row - p) := dotProduct_add _ _ _
            _ = dotProduct row ((modeUnfold j td.core)ᵀ.mulVec v) + dotProduct row (row - p) := by
                rw [← hv]; rfl
            _ = 0 := by rw [hrow_range v, hrow_ker (row - p) hker, add_zero]
        have hrow0 : row = 0 := (dotProduct_self_eq_zero_iff row).mp hdot0
        exact congrFun hrow0 β
      -- Show blockProj td {j} Y idx = (N * (kronCompl j U)ᵀ) (idx j) (fun k => idx k.1) = 0
      ext idx
      have hpt : blockProj td {j} Y idx =
        (N * (kronCompl j td.factor)ᵀ) (idx j) (fun k => idx k.val) := by
        simp only [blockProj, N, Matrix.mul_apply, Matrix.transpose_apply, kronCompl, modeUnfold]
        -- Rewrite RHS as sum over idx' using splitIdxEquiv j
        have hrhs : ∑ γ : ModeComplIdx r j,
            (∑ b : ModeComplIdx d j, (∑ i : Fin (d j), PjPerp (idx j) i * Y (joinIdx j i b)) *
              ∏ k : {k : Fin m // k ≠ j}, td.factor k.val (b k) (γ k)) *
            ∏ k : {k : Fin m // k ≠ j}, td.factor k.val (idx k.val) (γ k) =
            ∑ i : Fin (d j), ∑ b : ModeComplIdx d j,
              Y (joinIdx j i b) * (PjPerp (idx j) i *
                ∏ k : {k : Fin m // k ≠ j},
                  (td.factor k.val * (td.factor k.val)ᵀ) (idx k.val) (b k)) :=
                  by
          calc ∑ γ : ModeComplIdx r j,
                (∑ b : ModeComplIdx d j, (∑ i : Fin (d j), PjPerp (idx j) i * Y (joinIdx j i b)) *
                  ∏ k : {k : Fin m // k ≠ j}, td.factor k.val (b k) (γ k)) *
                ∏ k : {k : Fin m // k ≠ j}, td.factor k.val (idx k.val) (γ k)
              = ∑ γ : ModeComplIdx r j, ∑ b : ModeComplIdx d j, ∑ i : Fin (d j),
                  Y (joinIdx j i b) * PjPerp (idx j) i *
                  ∏ k : {k : Fin m // k ≠ j},
                    (td.factor k.val (idx k.val) (γ k) * td.factor k.val (b k) (γ k)) := by
                refine Finset.sum_congr rfl fun γ _ => ?_
                simp_rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
                have hcomm : (∏ k : {k : Fin m // k ≠ j}, td.factor k.val (b k) (γ k)) *
                    (∏ k : {k : Fin m // k ≠ j}, td.factor k.val (idx k.val) (γ k)) =
                    ∏ k : {k : Fin m // k ≠ j},
                      (td.factor k.val (idx k.val) (γ k) * td.factor k.val (b k) (γ k)) := by
                  rw [← Finset.prod_mul_distrib]
                  exact Finset.prod_congr rfl fun k _ => mul_comm _ _
                rw [mul_assoc (PjPerp (idx j) i * Y (joinIdx j i b)), hcomm]; ring
            _ = ∑ b : ModeComplIdx d j, ∑ γ : ModeComplIdx r j, ∑ i : Fin (d j),
                  Y (joinIdx j i b) * PjPerp (idx j) i *
                  ∏ k : {k : Fin m // k ≠ j},
                    (td.factor k.val (idx k.val) (γ k) * td.factor k.val (b k) (γ k)) :=
                Finset.sum_comm
            _ = ∑ b : ModeComplIdx d j, ∑ i : Fin (d j), ∑ γ : ModeComplIdx r j,
                  Y (joinIdx j i b) * PjPerp (idx j) i *
                  ∏ k : {k : Fin m // k ≠ j},
                    (td.factor k.val (idx k.val) (γ k) * td.factor k.val (b k) (γ k)) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ i : Fin (d j), ∑ b : ModeComplIdx d j, ∑ γ : ModeComplIdx r j,
                  Y (joinIdx j i b) * PjPerp (idx j) i *
                  ∏ k : {k : Fin m // k ≠ j},
                    (td.factor k.val (idx k.val) (γ k) * td.factor k.val (b k) (γ k)) :=
                Finset.sum_comm
            _ = ∑ i : Fin (d j), ∑ b : ModeComplIdx d j,
                  Y (joinIdx j i b) * (PjPerp (idx j) i *
                    ∏ k : {k : Fin m // k ≠ j},
                      (td.factor k.val * (td.factor k.val)ᵀ) (idx k.val) (b k)) := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
                rw [← Finset.mul_sum, mul_assoc]
                congr 2
                rw [(Fintype.prod_sum (fun (k : {k : Fin m // k ≠ j}) (αk : Fin (r k.val)) =>
                  td.factor k.val (idx k.val) αk * td.factor k.val (b k) αk)).symm]
                refine Finset.prod_congr rfl fun k _ => ?_
                simp [Matrix.mul_apply, Matrix.transpose_apply]
        rw [hrhs, ← Fintype.sum_prod_type']
        refine Fintype.sum_equiv (splitIdxEquiv j) _ _ fun idx' => ?_
        have hinv : joinIdx j (idx' j) (fun k => idx' k.val) = idx' :=
          (splitIdxEquiv j).left_inv idx'
        simp only [splitIdxEquiv, Equiv.coe_fn_mk, splitIdx, hinv]
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [Finset.mem_singleton, ↓reduceIte, PjPerp]
        congr 1
        refine Finset.prod_bij (fun k hk => ⟨k, (Finset.mem_erase.mp hk).1⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun ⟨k, hk⟩ _ => ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩, rfl⟩)
          (fun k hk => by simp [(Finset.mem_erase.mp hk).1])
      rw [hpt, hN0]; simp
    · -- Case |B| ≥ 2: pick ℓ ∈ B with ℓ ≠ j
      obtain ⟨ℓ, hℓB, hℓj⟩ : ∃ ℓ ∈ B, ℓ ≠ j := by
        by_contra h; push Not at h
        apply hB1
        ext k; simp only [Finset.mem_singleton]
        exact ⟨h k, fun hk => hk ▸ hjB⟩
      ext idx
      simp only [blockProj, Pi.zero_apply]
      let PjPerp : Matrix (Fin (d j)) (Fin (d j)) ℝ := 1 - td.factor j * (td.factor j)ᵀ
      let u : Fin (d j) → ℝ := fun a => PjPerp (idx j) a
      let w : ModeComplIdx d j → ℝ := fun b =>
        ∏ k : {k : Fin m // k ≠ j},
          (if k.val ∈ B then (1 - td.factor k.val * (td.factor k.val)ᵀ)
           else (td.factor k.val * (td.factor k.val)ᵀ)) (idx k.val) (b k)
      have hu : (td.factor j)ᵀ.mulVec u = 0 := by
        ext α
        have hPj_orth : (td.factor j)ᵀ * PjPerp = 0 := by
          simp [PjPerp, Matrix.mul_sub, ← Matrix.mul_assoc, td.orthonormal j]
        have hsym : ∀ x y, PjPerp x y = PjPerp y x := by
          intro x y
          have hs : PjPerpᵀ = PjPerp := by simp [PjPerp, Matrix.transpose_sub, Matrix.transpose_mul]
          exact congrFun (congrFun hs y) x
        have h := congrFun (congrFun hPj_orth α) (idx j)
        simp only [u, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
        rw [← h]
        exact Finset.sum_congr rfl fun i _ => by rw [hsym (idx j) i]
      have hw : (modeUnfold j T₀).mulVec w = 0 := by
        rw [hUnfold_T0 j, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        have hKw : (kronCompl j td.factor)ᵀ.mulVec w = 0 := by
          ext β
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, kronCompl, w, Pi.zero_apply]
          have h1 : ∀ b : ModeComplIdx d j,
              (∏ k : {k : Fin m // k ≠ j}, td.factor k.val (b k) (β k)) *
              (∏ k : {k : Fin m // k ≠ j},
                (if k.val ∈ B then (1 - td.factor k.val * (td.factor k.val)ᵀ)
                else (td.factor k.val * (td.factor k.val)ᵀ)) (idx k.val) (b k)) =
              ∏ k : {k : Fin m // k ≠ j}, (td.factor k.val (b k) (β k) *
                (if k.val ∈ B then (1 - td.factor k.val * (td.factor k.val)ᵀ)
                 else (td.factor k.val * (td.factor k.val)ᵀ)) (idx k.val) (b k)) :=
            fun b => (Finset.prod_mul_distrib).symm
          simp_rw [h1]
          rw [(Fintype.prod_sum (fun (k : {k : Fin m // k ≠ j}) (i : Fin (d k.val)) =>
            td.factor k.val i (β k) *
              (if k.val ∈ B then (1 - td.factor k.val * (td.factor k.val)ᵀ)
               else (td.factor k.val * (td.factor k.val)ᵀ)) (idx k.val) i)).symm]
          refine Finset.prod_eq_zero (Finset.mem_univ (⟨ℓ, hℓj⟩ : {k : Fin m // k ≠ j})) ?_
          simp only [hℓB, ↓reduceIte]
          have hPℓ : (td.factor ℓ)ᵀ * (1 - td.factor ℓ * (td.factor ℓ)ᵀ) = 0 := by
            simp [Matrix.mul_sub, ← Matrix.mul_assoc, td.orthonormal ℓ]
          have hsym : ∀ x y,
            ((1 : Matrix (Fin (d ℓ)) (Fin (d ℓ)) ℝ) - td.factor ℓ * (td.factor ℓ)ᵀ) x y =
              ((1 : Matrix (Fin (d ℓ)) (Fin (d ℓ)) ℝ) - td.factor ℓ * (td.factor ℓ)ᵀ) y x := by
            intro x y
            have hs : ((1 : Matrix (Fin (d ℓ)) (Fin (d ℓ)) ℝ) - td.factor ℓ * (td.factor ℓ)ᵀ)ᵀ =
                1 - td.factor ℓ * (td.factor ℓ)ᵀ := by
                  simp [Matrix.transpose_sub, Matrix.transpose_mul]
            exact congrFun (congrFun hs y) x
          have h := congrFun (congrFun hPℓ (β ⟨ℓ, hℓj⟩)) (idx ℓ)
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
          rw [← h]
          exact Finset.sum_congr rfl fun i _ => by rw [hsym (idx ℓ) i]
        rw [← Matrix.mulVec_mulVec, hKw, Matrix.mulVec_zero, Matrix.mulVec_zero]
      have hdot_eq : ∑ idx' : TensorIdx d, Y idx' *
          ∏ k : Fin m, (if k ∈ B then (1 - td.factor k * (td.factor k)ᵀ)
                        else (td.factor k * (td.factor k)ᵀ)) (idx k) (idx' k) =
          dotProduct u ((modeUnfold j Y).mulVec w) := by
        simp only [dotProduct, Matrix.mulVec, modeUnfold]
        simp_rw [Finset.mul_sum]
        rw [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv (splitIdxEquiv j) _ _ fun idx' => ?_
        have hinv : joinIdx j (idx' j) (fun k => idx' k.val) = idx' :=
          (splitIdxEquiv j).left_inv idx'
        simp only [splitIdxEquiv, Equiv.coe_fn_mk, splitIdx, hinv, u, w]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [hjB, ↓reduceIte, PjPerp]
        have hprod : ∏ k ∈ Finset.univ.erase j,
            (if k ∈ B then (1 - td.factor k * (td.factor k)ᵀ)
             else (td.factor k * (td.factor k)ᵀ)) (idx k) (idx' k) =
            ∏ k : {k : Fin m // k ≠ j},
            (if k.val ∈ B then (1 - td.factor k.val * (td.factor k.val)ᵀ)
             else (td.factor k.val * (td.factor k.val)ᵀ)) (idx k.val) (idx' k.val) :=
          Finset.prod_bij (fun k hk => ⟨k, (Finset.mem_erase.mp hk).1⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun ⟨k, hk⟩ _ => ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩, rfl⟩)
            (fun _ _ => rfl)
        rw [hprod]; ring
      rw [hdot_eq]
      exact hY_orth_norm j u hu w hw

/-- Key local-rank Schur-complement identity along ANY smooth curve `γ` in `M_r`:
for any normal test pair `(u, w)` at mode `j`, `uᵀ mat_j(γ(s)) w = f(s) · h(s)` on a neighborhood
of `0`, where `f, h` are `C²` near `0` with `f(0) = 0`, `h(0) = 0`, and `f'(0), h'(0)` depend only
on `deriv γ 0`. -/
lemma smoothCurve_normal_factorization {r : Fin m → ℕ} {T₀ : Tensor d}
    (td : TuckerDecomp r T₀) {γ : ℝ → Tensor d} (hγ : IsSmoothCurveIn r T₀ γ)
    (j : Fin m) (u : Fin (d j) → ℝ) (hu : (td.factor j)ᵀ.mulVec u = 0)
    (w : ModeComplIdx d j → ℝ) (hw : (modeUnfold j T₀).mulVec w = 0) :
    ∃ (V : Matrix (ModeComplIdx d j) (Fin (r j)) ℝ)
      (A0inv : Matrix (Fin (r j)) (Fin (r j)) ℝ),
      dotProduct u ((modeUnfold j (deriv γ 0)).mulVec w) = 0 ∧
      dotProduct u ((modeUnfold j (deriv (deriv γ) 0)).mulVec w) =
        2 * dotProduct (((modeUnfold j (deriv γ 0) * V)ᵀ).mulVec u)
          (A0inv.mulVec ((td.factor j)ᵀ.mulVec ((modeUnfold j (deriv γ 0)).mulVec w))) ∧
      (∀ γ₂ : ℝ → Tensor d, IsSmoothCurveIn r T₀ γ₂ → deriv γ₂ 0 = deriv γ 0 →
        dotProduct u ((modeUnfold j (deriv (deriv γ₂) 0)).mulVec w) =
          dotProduct u ((modeUnfold j (deriv (deriv γ) 0)).mulVec w)) := by
  -- Orthonormal basis V of the row space range (modeUnfold j T₀)ᵀ
  let M0 := modeUnfold j T₀
  let RowSp := LinearMap.range M0ᵀ.mulVecLin
  obtain ⟨e, he_mem, he_orth, he_span⟩ := exists_orthonormalBasis_submodule RowSp
  -- Show finrank RowSp = r j
  have hdim_row : Module.finrank ℝ RowSp = r j := by
    have hUnfold : M0 = td.factor j * modeUnfold j td.core * (kronCompl j td.factor)ᵀ := by
      have h := congrArg (modeUnfold j) td.reconstruct
      rw [modeUnfold_tuckerProd] at h; exact h.symm
    have hM0T : M0ᵀ = kronCompl j td.factor * (modeUnfold j td.core)ᵀ * (td.factor j)ᵀ := by
      rw [hUnfold, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.mul_assoc]
    -- Show M0ᵀ.mulVecLin is injective on range (td.factor j) and vanishes on its orthogonal
    -- complement
    have hCT_inj : Function.Injective (modeUnfold j td.core)ᵀ.mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hsurj : Function.Surjective (modeUnfold j td.core).mulVecLin := by
        have hfin : Module.finrank ℝ (LinearMap.range (modeUnfold j td.core).mulVecLin) =
            Module.finrank ℝ (Fin (r j) → ℝ) := by
          simpa [modeRank, matRank] using td.core_rank j
        exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hfin)
      obtain ⟨z, hz⟩ := hsurj v
      have hdot : dotProduct v v = 0 := by
        calc dotProduct v v = dotProduct v ((modeUnfold j td.core).mulVec z) := by rw [← hz]; rfl
          _ = dotProduct ((modeUnfold j td.core)ᵀ.mulVec v) z := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          _ = 0 := by
              change dotProduct ((modeUnfold j td.core)ᵀ.mulVecLin v) z = 0
              rw [hv, zero_dotProduct]
      exact (dotProduct_self_eq_zero_iff v).mp hdot
    have hK_inj : Function.Injective (kronCompl j td.factor).mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have h := congrArg (kronCompl j td.factor)ᵀ.mulVec hv
      change (kronCompl j td.factor)ᵀ.mulVec ((kronCompl j td.factor).mulVec v) = _ at h
      rw [Matrix.mulVec_mulVec, kronCompl_transpose_mul_self j td.factor td.orthonormal,
        Matrix.one_mulVec, Matrix.mulVec_zero] at h
      exact h
    have hUT_surj : Function.Surjective (td.factor j)ᵀ.mulVecLin := by
      intro v
      refine ⟨(td.factor j).mulVec v, ?_⟩
      change (td.factor j)ᵀ.mulVec ((td.factor j).mulVec v) = v
      rw [Matrix.mulVec_mulVec, td.orthonormal j, Matrix.one_mulVec]
    have hrange : RowSp =
      LinearMap.range (kronCompl j td.factor * (modeUnfold j td.core)ᵀ).mulVecLin := by
      simp only [RowSp, hM0T, Matrix.mulVecLin_mul, LinearMap.range_comp,
        LinearMap.range_eq_top.mpr hUT_surj, Submodule.map_top]
    rw [hrange, Matrix.mulVecLin_mul]
    have hinj :
      Function.Injective
      ((kronCompl j td.factor).mulVecLin.comp (modeUnfold j td.core)ᵀ.mulVecLin) :=
      hK_inj.comp hCT_inj
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin]
  let V : Matrix (ModeComplIdx d j) (Fin (r j)) ℝ := fun b α => e (finCongr hdim_row.symm α) b
  have hVT_V : Vᵀ * V = 1 := by
    ext α β
    rw [Matrix.mul_apply]
    simp_rw [Matrix.transpose_apply]
    simp only [V, Matrix.one_apply]
    simpa [dotProduct,
      Equiv.apply_eq_iff_eq] using he_orth (finCongr hdim_row.symm α) (finCongr hdim_row.symm β)
  -- Show A0 := U_jᵀ * M0 * V is invertible
  let A0 : Matrix (Fin (r j)) (Fin (r j)) ℝ := (td.factor j)ᵀ * M0 * V
  have hA0_inj : Function.Injective A0.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hUnfold : M0 = td.factor j * modeUnfold j td.core * (kronCompl j td.factor)ᵀ := by
      have h := congrArg (modeUnfold j) td.reconstruct
      rw [modeUnfold_tuckerProd] at h; exact h.symm
    -- U_jᵀ M0 (V c) = 0 => M0 (V c) = U_j (U_jᵀ M0 (V c)) = 0
    have hM0Vc : M0.mulVec (V.mulVec c) = 0 := by
      have hproj : td.factor j * (td.factor j)ᵀ * M0 = M0 := by
        rw [hUnfold, Matrix.mul_assoc, Matrix.mul_assoc,
          ← Matrix.mul_assoc (td.factor j)ᵀ (td.factor j),
          td.orthonormal j, Matrix.one_mul, ← Matrix.mul_assoc]
      calc M0.mulVec (V.mulVec c)
          = (td.factor j * (td.factor j)ᵀ * M0).mulVec (V.mulVec c) := by rw [hproj]
        _ = (td.factor j).mulVec (A0.mulVec c) := by
            simp only [A0, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 := by change (td.factor j).mulVec (A0.mulVecLin c) = 0; rw [hc, Matrix.mulVec_zero]
    -- V c ∈ RowSp = range M0ᵀ, so V c = M0ᵀ z for some z
    have hVc_mem : V.mulVec c ∈ RowSp := by
      have hlin : V.mulVec c = ∑ α : Fin (r j), c α • e (finCongr hdim_row.symm α) := by
        ext b; simp [Matrix.mulVec, dotProduct, V, mul_comm]
      rw [hlin]
      exact Submodule.sum_mem RowSp fun α _ => Submodule.smul_mem RowSp _ (he_mem _)
    rcases hVc_mem with ⟨z, hz⟩
    have hVc0 : V.mulVec c = 0 := by
      have hdot : dotProduct (V.mulVec c) (V.mulVec c) = 0 := by
        calc dotProduct (V.mulVec c) (V.mulVec c)
            = dotProduct (M0ᵀ.mulVec z) (V.mulVec c) := by rw [← hz]; rfl
          _ = dotProduct z (M0.mulVec (V.mulVec c)) := by
              rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
                Matrix.transpose_transpose, dotProduct_comm]
          _ = 0 := by rw [hM0Vc, dotProduct_zero]
      exact (dotProduct_self_eq_zero_iff _).mp hdot
    have h := congrArg Vᵀ.mulVec hVc0
    rw [Matrix.mulVec_mulVec, hVT_V, Matrix.one_mulVec, Matrix.mulVec_zero] at h
    exact h
  have hA0_det : IsUnit A0.det := by
    have hbij : Function.Bijective A0.mulVecLin :=
      ⟨hA0_inj, LinearMap.injective_iff_surjective.mp hA0_inj⟩
    let B := LinearMap.toMatrix' (LinearEquiv.ofBijective A0.mulVecLin hbij).symm.toLinearMap
    have hBA0 : B * A0 = 1 := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro v
      change (B * A0).mulVecLin v = (1 : Matrix (Fin (r j)) (Fin (r j)) ℝ).mulVecLin v
      rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_one, LinearMap.comp_apply, LinearMap.id_apply]
      have h1 : B.mulVecLin = (LinearEquiv.ofBijective A0.mulVecLin hbij).symm.toLinearMap :=
        LinearMap.mulVecLin_toMatrix' _
      rw [h1]
      exact (LinearEquiv.ofBijective A0.mulVecLin hbij).symm_apply_apply v
    have hdet := congrArg Matrix.det hBA0
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact IsUnit.of_mul_eq_one_right B.det hdet
  -- Reusable core lemma for ANY smooth curve η in M_r at T₀ using the FIXED (V, A0⁻¹)
  have hcurve : ∀ η : ℝ → Tensor d, IsSmoothCurveIn r T₀ η →
      dotProduct u ((modeUnfold j (deriv η 0)).mulVec w) = 0 ∧
      dotProduct u ((modeUnfold j (deriv (deriv η) 0)).mulVec w) =
        2 * dotProduct (((modeUnfold j (deriv η 0) * V)ᵀ).mulVec u)
          (A0⁻¹.mulVec ((td.factor j)ᵀ.mulVec ((modeUnfold j (deriv η 0)).mulVec w))) := by
    intro η ⟨hη_smooth, hη0, hη_mem⟩
    let M : ℝ → Matrix (Fin (d j)) (ModeComplIdx d j) ℝ := fun s => modeUnfold j (η s)
    let A : ℝ → Matrix (Fin (r j)) (Fin (r j)) ℝ := fun s => (td.factor j)ᵀ * M s * V
    have hA_zero : A 0 = A0 := by simp [A, M, M0, hη0, A0]
    have hM_smooth : ∀ a b, ContDiff ℝ ⊤ (fun s => M s a b) := fun a b =>
      (contDiff_pi.mp hη_smooth) (joinIdx j a b)
    have hA_smooth : ∀ α β, ContDiff ℝ ⊤ (fun s => A s α β) := by
      intro α β
      simp only [A, Matrix.mul_apply, Matrix.transpose_apply]
      refine ContDiff.sum fun b _ => ContDiff.mul ?_ contDiff_const
      refine ContDiff.sum fun a _ => ContDiff.mul contDiff_const (hM_smooth a b)
    have hdet_smooth : ContDiff ℝ ⊤ (fun s => (A s).det) := by
      have hEq : (fun s => (A s).det) =
          fun s => ∑ σ : Equiv.Perm (Fin (r j)), (Equiv.Perm.sign σ : ℝ) *
            ∏ α : Fin (r j), A s (σ α) α := by
        ext s; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      rw [hEq]
      exact ContDiff.sum fun σ _ => contDiff_const.mul
        (contDiff_finset_prod' Finset.univ fun α _ => hA_smooth (σ α) α)
    have hdet_ne : ∀ᶠ s in 𝓝 (0 : ℝ), (A s).det ≠ 0 :=
      hdet_smooth.continuous.continuousAt.eventually_ne (by rw [hA_zero]; exact hA0_det.ne_zero)
    -- Define f(s) = ((M s * V)ᵀ *ᵥ u) and h(s) = ((A s)⁻¹ *ᵥ (U_jᵀ *ᵥ (M s *ᵥ w)))
    let f : Fin (r j) → ℝ → ℝ := fun α s => ((M s * V)ᵀ.mulVec u) α
    let h : Fin (r j) → ℝ → ℝ :=
      fun α s => ((A s)⁻¹.mulVec ((td.factor j)ᵀ.mulVec ((M s).mulVec w))) α
    have hf_smooth : ∀ α, ContDiffAt ℝ 2 (f α) 0 := by
      intro α
      have hfull : ContDiff ℝ ⊤ (f α) := by
        simp only [f, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply]
        refine ContDiff.sum fun a _ => ContDiff.mul ?_ contDiff_const
        exact ContDiff.sum fun b _ => (hM_smooth a b).mul contDiff_const
      exact hfull.contDiffAt.of_le (by norm_num)
    have hinv_smooth : ∀ α β, ContDiffAt ℝ 2 (fun s => (A s)⁻¹ α β) 0 := by
      intro α β
      have hadj_smooth : ContDiff ℝ ⊤ (fun s => (A s).adjugate α β) := by
        have hEq : (fun s => (A s).adjugate α β) =
            fun s => (Matrix.updateRow (A s) β (Pi.single α 1)).det := by
          ext s; exact Matrix.adjugate_apply (A s) α β
        rw [hEq]
        have hEq2 : (fun s => (Matrix.updateRow (A s) β (Pi.single α 1)).det) =
            fun s => ∑ σ : Equiv.Perm (Fin (r j)), (Equiv.Perm.sign σ : ℝ) *
              ∏ γ : Fin (r j), Matrix.updateRow (A s) β (Pi.single α 1) (σ γ) γ := by
          ext s; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
        rw [hEq2]
        refine ContDiff.sum fun σ _ =>
          contDiff_const.mul (contDiff_finset_prod' Finset.univ fun γ _ => ?_)
        by_cases hγ : σ γ = β
        · simpa [Matrix.updateRow_apply, hγ] using contDiff_const
        · simpa [Matrix.updateRow_apply, hγ] using hA_smooth (σ γ) γ
      have hdet_inv : ContDiffAt ℝ 2 (fun s => ((A s).det)⁻¹) 0 :=
        (hdet_smooth.contDiffAt.of_le (by norm_num)).inv (by rw [hA_zero]; exact hA0_det.ne_zero)
      have hprod := hdet_inv.mul (hadj_smooth.contDiffAt.of_le (by norm_num))
      refine hprod.congr_of_eventuallyEq ?_
      filter_upwards [hdet_ne] with s hs
      simp [Matrix.inv_def, Ring.inverse_of_isUnit (isUnit_iff_ne_zero.mpr hs),
        Matrix.smul_apply, smul_eq_mul]
    have hh_smooth : ∀ α, ContDiffAt ℝ 2 (h α) 0 := by
      intro α
      simp only [h, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      refine ContDiffAt.sum fun β _ => (hinv_smooth α β).mul ?_
      refine ContDiffAt.sum fun a _ => contDiffAt_const.mul ?_
      exact ContDiffAt.sum fun b _ =>
        ((hM_smooth a b).contDiffAt.of_le (by norm_num)).mul contDiffAt_const
    -- Show f α 0 = 0 and h α 0 = 0
    have hf0 : ∀ α, f α 0 = 0 := by
      intro α
      simp only [f, M, hη0]
      have hUnfold : modeUnfold j T₀ =
        td.factor j * modeUnfold j td.core * (kronCompl j td.factor)ᵀ := by
        have h :=
          congrArg (modeUnfold j) td.reconstruct; rw [modeUnfold_tuckerProd] at h; exact h.symm
      have hvec : ((modeUnfold j T₀ * V)ᵀ.mulVec u) = 0 := by
        rw [hUnfold, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.transpose_mul,
          ← Matrix.mulVec_mulVec,
          hu, Matrix.mulVec_zero]
      exact congrFun hvec α
    have hh0 : ∀ α, h α 0 = 0 := by
      intro α
      simp only [h, M, hη0, hw, Matrix.mulVec_zero, Pi.zero_apply]
    -- Show scalar identity u · (M s *ᵥ w) = ∑ α, f α s * h α s near 0
    have hscalar_ev : ∀ᶠ s in 𝓝 (0 : ℝ),
        dotProduct u ((M s).mulVec w) = ∑ α : Fin (r j), f α s * h α s := by
      filter_upwards [hη_mem, hdet_ne] with s hs_mem hs_det
      have hAs_unit : IsUnit (A s).det := isUnit_iff_ne_zero.mpr hs_det
      let φ : (Fin (r j) → ℝ) →ₗ[ℝ] (Fin (d j) → ℝ) := (M s * V).mulVecLin
      have hφ_inj : Function.Injective φ := by
        rw [injective_iff_map_eq_zero]
        intro c hc
        have h1 : (A s).mulVec c = 0 := by
          have : (td.factor j)ᵀ.mulVec ((M s * V).mulVec c) = 0 := by
            change (td.factor j)ᵀ.mulVec (φ c) = 0; rw [hc, Matrix.mulVec_zero]
          simpa [A, Matrix.mulVec_mulVec, Matrix.mul_assoc] using this
        have h2 := congrArg (A s)⁻¹.mulVec h1
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hAs_unit, Matrix.one_mulVec,
          Matrix.mulVec_zero] at h2
        exact h2
      have hrange_le : LinearMap.range φ ≤ LinearMap.range (M s).mulVecLin := by
        simp only [φ, Matrix.mulVecLin_mul]
        exact LinearMap.range_comp_le_range _ _
      have hrange_eq : LinearMap.range φ = LinearMap.range (M s).mulVecLin := by
        refine Submodule.eq_of_le_of_finrank_eq hrange_le ?_
        rw [LinearMap.finrank_range_of_inj hφ_inj, Module.finrank_pi, Fintype.card_fin]
        exact (hs_mem j).symm
      have hw_mem : (M s).mulVec w ∈ LinearMap.range φ := by
        rw [hrange_eq]; exact ⟨w, rfl⟩
      rcases hw_mem with ⟨c, hc⟩
      have hc_eq : c = fun α => h α s := by
        have h1 : (A s).mulVec c = (td.factor j)ᵀ.mulVec ((M s).mulVec w) := by
          have := congrArg (td.factor j)ᵀ.mulVec hc
          simpa [φ, A, Matrix.mulVec_mulVec, Matrix.mul_assoc] using this
        have h2 := congrArg (A s)⁻¹.mulVec h1
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hAs_unit, Matrix.one_mulVec] at h2
        exact h2
      calc dotProduct u ((M s).mulVec w)
          = dotProduct u ((M s * V).mulVec c) := by rw [← hc]; rfl
        _ = dotProduct ((M s * V)ᵀ.mulVec u) c := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = ∑ α : Fin (r j), f α s * h α s := by rw [hc_eq]; rfl
    -- Derivative of componentwise functions of η
    have hη_diff : ∀ s, DifferentiableAt ℝ η s := fun s => hη_smooth.differentiable (by simp) s
    have hη_deriv_coord : ∀ idx, HasDerivAt (fun s => η s idx) (deriv η 0 idx) 0 := fun idx =>
      (hasDerivAt_pi'.mp (hη_diff 0).hasDerivAt) idx
    have hd_smooth : ContDiff ℝ ⊤ (deriv η) := contDiff_deriv' (n := ⊤) (by simpa using hη_smooth)
    -- Left-hand side first and second derivatives
    let L : ℝ → ℝ := fun s => dotProduct u ((M s).mulVec w)
    have hL_deriv_all : ∀ s, HasDerivAt L (dotProduct u ((modeUnfold j (deriv η s)).mulVec w)) s :=
      by
      intro s
      simp only [L, M, dotProduct, Matrix.mulVec, modeUnfold]
      refine hasDerivAt_finset_sum' Finset.univ fun a _ => hasDerivAt_const_mul' (u a) ?_
      refine hasDerivAt_finset_sum' Finset.univ fun b _ => ?_
      have hd := (hasDerivAt_pi'.mp (hη_diff s).hasDerivAt) (joinIdx j a b)
      simpa [mul_comm] using hasDerivAt_const_mul' (w b) hd
    have hL_dderiv :
      HasDerivAt (deriv L) (dotProduct u ((modeUnfold j (deriv (deriv η) 0)).mulVec w)) 0 := by
      have hderiv_eq : deriv L = fun s => dotProduct u ((modeUnfold j (deriv η s)).mulVec w) := by
        ext s; exact (hL_deriv_all s).deriv
      rw [hderiv_eq]
      simp only [dotProduct, Matrix.mulVec, modeUnfold]
      refine hasDerivAt_finset_sum' Finset.univ fun a _ => hasDerivAt_const_mul' (u a) ?_
      refine hasDerivAt_finset_sum' Finset.univ fun b _ => ?_
      have hd2 :=
        (hasDerivAt_pi'.mp (hd_smooth.differentiable (by simp) 0).hasDerivAt) (joinIdx j a b)
      simpa [mul_comm] using hasDerivAt_const_mul' (w b) hd2
    -- First derivative of RHS at 0 is 0
    have hR_deriv0 : HasDerivAt (fun s => ∑ α : Fin (r j), f α s * h α s) 0 0 := by
      have hsum := hasDerivAt_finset_sum' Finset.univ fun α _ =>
        hasDerivAt_mul' ((hf_smooth α).differentiableAt (by norm_num)).hasDerivAt
          ((hh_smooth α).differentiableAt (by norm_num)).hasDerivAt
      simpa [hf0, hh0] using hsum
    have hfirst : dotProduct u ((modeUnfold j (deriv η 0)).mulVec w) = 0 :=
      (hL_deriv_all 0).unique (hR_deriv0.congr_of_eventuallyEq hscalar_ev)
    -- Compute deriv (f α) 0 and deriv (h α) 0
    have hdf0 : ∀ α, deriv (f α) 0 = ((modeUnfold j (deriv η 0) * V)ᵀ.mulVec u) α := by
      intro α
      have hd : HasDerivAt (f α) (((modeUnfold j (deriv η 0) * V)ᵀ.mulVec u) α) 0 := by
        simp only [f, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply, M,
          modeUnfold]
        refine hasDerivAt_finset_sum' Finset.univ fun a _ => ?_
        have h1 : HasDerivAt (fun s => ∑ b, η s (joinIdx j a b) * V b α)
            (∑ b, deriv η 0 (joinIdx j a b) * V b α) 0 :=
          hasDerivAt_finset_sum' Finset.univ fun b _ => by
            simpa [mul_comm] using hasDerivAt_const_mul' (V b α) (hη_deriv_coord (joinIdx j a b))
        simpa [mul_comm] using hasDerivAt_const_mul' (u a) h1
      exact hd.deriv
    have hdh0 : ∀ α, deriv (h α) 0 =
        (A0⁻¹.mulVec ((td.factor j)ᵀ.mulVec ((modeUnfold j (deriv η 0)).mulVec w))) α := by
      intro α
      let q : Fin (r j) → ℝ → ℝ := fun β s => ((td.factor j)ᵀ.mulVec ((M s).mulVec w)) β
      have hq0 : ∀ β, q β 0 = 0 :=
        fun β => by simp only [q, M, hη0, hw, Matrix.mulVec_zero, Pi.zero_apply]
      have hq_deriv : ∀ β, HasDerivAt (q β)
          (((td.factor j)ᵀ.mulVec ((modeUnfold j (deriv η 0)).mulVec w)) β) 0 := by
        intro β
        simp only [q, Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, modeUnfold]
        refine hasDerivAt_finset_sum' Finset.univ fun a _ =>
          hasDerivAt_const_mul' (td.factor j a β) ?_
        refine hasDerivAt_finset_sum' Finset.univ fun b _ => ?_
        simpa [mul_comm] using hasDerivAt_const_mul' (w b) (hη_deriv_coord (joinIdx j a b))
      have hd : HasDerivAt (h α)
          (∑ β, (A0⁻¹ α β) * ((td.factor j)ᵀ.mulVec ((modeUnfold j (deriv η 0)).mulVec w)) β) 0 :=
            by
        have hsum := hasDerivAt_finset_sum' Finset.univ fun β _ =>
          hasDerivAt_mul' ((hinv_smooth α β).differentiableAt (by norm_num)).hasDerivAt (hq_deriv β)
        convert hsum using 1
        · ext t; simp [h, q, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [hq0 β, mul_zero, zero_add, hA_zero]
      exact hd.deriv
    -- Second derivative of RHS at 0
    have hR_dderiv0 : HasDerivAt (deriv (fun s => ∑ α : Fin (r j), f α s * h α s))
        (2 * dotProduct (((modeUnfold j (deriv η 0) * V)ᵀ).mulVec u)
          (A0⁻¹.mulVec ((td.factor j)ᵀ.mulVec ((modeUnfold j (deriv η 0)).mulVec w)))) 0 := by
      have hderiv_sum_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
          deriv (fun s => ∑ α : Fin (r j), f α s * h α s) t =
          ∑ α : Fin (r j), deriv (fun s => f α s * h α s) t := by
        have hdiff_all : ∀ α : Fin (r j), ∀ᶠ t in 𝓝 (0 : ℝ),
            DifferentiableAt ℝ (fun s => f α s * h α s) t := by
          intro α
          have h1 :=
            ((hf_smooth α).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by decide)
          have h2 :=
            ((hh_smooth α).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by decide)
          filter_upwards [h1, h2] with t ht1 ht2
          exact (hasDerivAt_mul' (ht1.differentiableAt (by norm_num)).hasDerivAt
            (ht2.differentiableAt (by norm_num)).hasDerivAt).differentiableAt
        have hall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ α : Fin (r j),
            DifferentiableAt ℝ (fun s => f α s * h α s) t :=
          eventually_all.mpr hdiff_all
        filter_upwards [hall] with t ht
        exact (hasDerivAt_finset_sum' Finset.univ fun α _ => (ht α).hasDerivAt).deriv
      have h2 := hasDerivAt_finset_sum' Finset.univ fun α _ =>
        hasDerivAt_deriv_mul_of_zero (hf_smooth α) (hh_smooth α) (hf0 α) (hh0 α)
      have h2' := h2.congr_of_eventuallyEq hderiv_sum_ev
      convert h2' using 1
      simp only [dotProduct, Finset.mul_sum, hdf0, hdh0]
      refine Finset.sum_congr rfl fun α _ => by ring
    have hscalar_eq : L =ᶠ[𝓝 0] (fun s => ∑ α : Fin (r j), f α s * h α s) := hscalar_ev
    have hderiv_LR_ev : deriv L =ᶠ[𝓝 0] deriv (fun s => ∑ α : Fin (r j), f α s * h α s) :=
      Filter.EventuallyEq.deriv hscalar_eq
    have hsecond := hL_dderiv.unique (hR_dderiv0.congr_of_eventuallyEq hderiv_LR_ev)
    exact ⟨hfirst, hsecond⟩
  obtain ⟨h1, h2⟩ := hcurve γ hγ
  refine ⟨V, A0⁻¹, h1, h2, fun γ₂ hγ₂ hderiv_eq => ?_⟩
  rw [(hcurve γ₂ hγ₂).2, h2, hderiv_eq]

/-- **Exact equivalence of the geometric tangent space of `M_r` and the explicit Tucker tangent
subspace `tuckerTangentSubspace td`.** -/
theorem geometricTangentSet_eq_tuckerTangentSubspace {r : Fin m → ℕ} (hm : 0 < m)
    (hr : ∀ j, 1 ≤ r j) {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r) (td : TuckerDecomp r T₀) :
    geometricTangentSet r T₀ = (tuckerTangentSubspace td : Set (Tensor d)) := by
  ext V
  constructor
  · rintro ⟨γ, hγ, hV⟩
    have hVd : deriv γ 0 = V := hV.deriv
    rw [SetLike.mem_coe, ← hVd]
    refine mem_tuckerTangentSubspace_of_normal_orth td (deriv γ 0) fun j u hu w hw => ?_
    exact (smoothCurve_normal_factorization td hγ j u hu w hw).choose_spec.choose_spec.1
  · rintro ⟨g, rfl⟩
    exact ⟨polyCurve td g, polyCurve_isSmoothCurveIn hm hr hT₀ td g, polyCurve_hasDerivAt td g⟩

/-- Canonical tangent space `T_{T₀} M_r` as a linear subspace of `Tensor d`
(independent of the choice of Tucker decomposition; equal to `geometricTangentSet r T₀`). -/
noncomputable def tangentSpace (r : Fin m → ℕ) (T₀ : Tensor d) : Submodule ℝ (Tensor d) :=
  Submodule.span ℝ (geometricTangentSet r T₀)

theorem tangentSpace_eq_tuckerTangentSubspace {r : Fin m → ℕ} (hm : 0 < m)
    (hr : ∀ j, 1 ≤ r j) {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r) (td : TuckerDecomp r T₀) :
    tangentSpace r T₀ = tuckerTangentSubspace td := by
  rw [tangentSpace, geometricTangentSet_eq_tuckerTangentSubspace hm hr hT₀ td, Submodule.span_eq]

theorem mem_tangentSpace_iff_geometric {r : Fin m → ℕ} (hm : 0 < m) (hr : ∀ j, 1 ≤ r j)
    {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r) (V : Tensor d) :
    V ∈ tangentSpace r T₀ ↔ V ∈ geometricTangentSet r T₀ := by
  obtain ⟨td⟩ := exists_tuckerDecomp hT₀
  rw [tangentSpace_eq_tuckerTangentSubspace hm hr hT₀ td,
    geometricTangentSet_eq_tuckerTangentSubspace hm hr hT₀ td]
  rfl

/-- Canonical orthogonal projector `P_{T₀} : Tensor d → T_{T₀} M_r` under the Frobenius metric. -/
noncomputable def projTangent (r : Fin m → ℕ) (T₀ : Tensor d) (X : Tensor d) : Tensor d :=
  projSubspace (tangentSpace r T₀) X

/-- Canonical normal projector `P_{T₀}^⊥(X) := X - P_{T₀}(X)`. -/
noncomputable def projNormal (r : Fin m → ℕ) (T₀ : Tensor d) (X : Tensor d) : Tensor d :=
  X - projTangent r T₀ X

/-! ### Closed-Form General-Rank Second Fundamental Form `II_{T₀}`, Minimality, and Curvature
Bounds -/

/-- Row-wise orthogonal projection onto `ker(C_{(j)})` for the purely general-rank core-factor
normal blocks `H_{j}` (corresponding to right-multiplication by `Q_j^⊥ = I - C_{(j)}^+ C_{(j)}`). -/
noncomputable def projRowsKer {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (j : Fin m) (M : Matrix (Fin (d j)) (ModeComplIdx r j) ℝ) :
    Matrix (Fin (d j)) (ModeComplIdx r j) ℝ :=
  let K := LinearMap.ker (modeUnfold j td.core).mulVecLin
  fun a => Classical.choose (exists_unique_orthProj K (fun β => M a β))

lemma projRowsKer_mem_ker {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (j : Fin m) (M : Matrix (Fin (d j)) (ModeComplIdx r j) ℝ) (a : Fin (d j)) :
    (modeUnfold j td.core).mulVec (projRowsKer td j M a) = 0 :=
  (Classical.choose_spec (exists_unique_orthProj
    (LinearMap.ker (modeUnfold j td.core).mulVecLin) (fun β => M a β))).1.1

lemma projRowsKer_sub_orth {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (j : Fin m) (M : Matrix (Fin (d j)) (ModeComplIdx r j) ℝ) (a : Fin (d j))
    (q : ModeComplIdx r j → ℝ) (hq : (modeUnfold j td.core).mulVec q = 0) :
    dotProduct ((fun β => M a β) - projRowsKer td j M a) q = 0 :=
  (Classical.choose_spec (exists_unique_orthProj
    (LinearMap.ker (modeUnfold j td.core).mulVecLin) (fun β => M a β))).1.2 q hq

lemma projRowsKer_norm_le {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (j : Fin m) (M : Matrix (Fin (d j)) (ModeComplIdx r j) ℝ) :
    matFrobSq (projRowsKer td j M) ≤ matFrobSq M := by
  simp only [matFrobSq]
  refine Finset.sum_le_sum fun a _ => ?_
  set r_a : ModeComplIdx r j → ℝ := fun β => M a β
  set p_a : ModeComplIdx r j → ℝ := projRowsKer td j M a
  have horth : dotProduct (r_a - p_a) p_a = 0 :=
    projRowsKer_sub_orth td j M a p_a (projRowsKer_mem_ker td j M a)
  have hpyth : dotProduct r_a r_a = dotProduct (r_a - p_a) (r_a - p_a) + dotProduct p_a p_a := by
    have hsplit : r_a = (r_a - p_a) + p_a := by abel
    conv_lhs => rw [hsplit]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, horth, dotProduct_comm p_a (r_a - p_a),
      horth]
    ring
  have hnn := dotProduct_self_nonneg (r_a - p_a)
  have hle : dotProduct p_a p_a ≤ dotProduct r_a r_a := by linarith
  simpa [dotProduct, sq, p_a, r_a] using hle

lemma projRowsKer_add {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (j : Fin m) (M₁ M₂ : Matrix (Fin (d j)) (ModeComplIdx r j) ℝ) :
    projRowsKer td j (M₁ + M₂) = projRowsKer td j M₁ + projRowsKer td j M₂ := by
  ext a β
  let K := LinearMap.ker (modeUnfold j td.core).mulVecLin
  have huniq := (Classical.choose_spec (exists_unique_orthProj K (fun γ => (M₁ + M₂) a γ))).2
    (projRowsKer td j M₁ a + projRowsKer td j M₂ a)
  have hmem : projRowsKer td j M₁ a + projRowsKer td j M₂ a ∈ K :=
    K.add_mem (projRowsKer_mem_ker td j M₁ a) (projRowsKer_mem_ker td j M₂ a)
  have horth : ∀ q ∈ K, dotProduct ((fun γ => (M₁ + M₂) a γ) -
      (projRowsKer td j M₁ a + projRowsKer td j M₂ a)) q = 0 := by
    intro q hq
    have hsub : (fun γ => (M₁ + M₂) a γ) - (projRowsKer td j M₁ a + projRowsKer td j M₂ a) =
        ((fun γ => M₁ a γ) - projRowsKer td j M₁ a) +
        ((fun γ => M₂ a γ) - projRowsKer td j M₂ a) := by ext γ; simp; ring
    rw [hsub, add_dotProduct, projRowsKer_sub_orth td j M₁ a q hq,
      projRowsKer_sub_orth td j M₂ a q hq, add_zero]
  exact congrFun (huniq ⟨hmem, horth⟩).symm β

lemma projRowsKer_smul {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (j : Fin m) (c : ℝ) (M : Matrix (Fin (d j)) (ModeComplIdx r j) ℝ) :
    projRowsKer td j (c • M) = c • projRowsKer td j M := by
  ext a β
  let K := LinearMap.ker (modeUnfold j td.core).mulVecLin
  have huniq := (Classical.choose_spec (exists_unique_orthProj K (fun γ => (c • M) a γ))).2
    (c • projRowsKer td j M a)
  have hmem : c • projRowsKer td j M a ∈ K := K.smul_mem c (projRowsKer_mem_ker td j M a)
  have horth : ∀ q ∈ K, dotProduct ((fun γ => (c • M) a γ) - c • projRowsKer td j M a) q = 0 := by
    intro q hq
    have hsub : (fun γ => (c • M) a γ) - c • projRowsKer td j M a =
        c • ((fun γ => M a γ) - projRowsKer td j M a) := by ext γ; simp; ring
    rw [hsub, smul_dotProduct, projRowsKer_sub_orth td j M a q hq, smul_zero]
  exact congrFun (huniq ⟨hmem, horth⟩).symm β

lemma projRowsKer_zero {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀) (j : Fin m) :
    projRowsKer td j 0 = 0 := by
  ext a β
  let K := LinearMap.ker (modeUnfold j td.core).mulVecLin
  have huniq := (Classical.choose_spec (exists_unique_orthProj K (fun _ => (0 : ℝ)))).2 0
    ⟨K.zero_mem, fun q _ => by simp⟩
  exact congrFun huniq.symm β

/-- Exact closed-form general-rank second fundamental form in gauge coordinates:
`II_{T₀}(V, W) = ∑_j mat_j⁻¹((W_U_j V_C_(j) + V_U_j W_C_(j)) Q_j^⊥) ×_{k≠j} U_k`
`               + ∑_{j ≠ ℓ} C ×_j V_U_j ×_ℓ W_U_ℓ ×_{k≠j,ℓ} U_k`. -/
noncomputable def secondFundFormCorePart {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (g₁ g₂ : TangentGauge td) (j : Fin m) : Tensor d :=
  modeFold j (projRowsKer td j (g₂.dFactor j * modeUnfold j g₁.dCore +
    g₁.dFactor j * modeUnfold j g₂.dCore) * (kronCompl j td.factor)ᵀ)

/-- Factor-factor cross term `(j, ℓ)` of the Tucker second fundamental form. -/
noncomputable def secondFundFormFactorPart {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (g₁ g₂ : TangentGauge td) (j ℓ : Fin m) : Tensor d :=
  tuckerProd td.core (Function.update (Function.update td.factor j (g₁.dFactor j)) ℓ (g₂.dFactor ℓ))

/-- Second fundamental form `II(V₁, V₂)` of the Tucker manifold expressed in tangent gauge. -/
noncomputable def secondFundFormGauge {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (g₁ g₂ : TangentGauge td) : Tensor d :=
  (∑ j : Fin m, secondFundFormCorePart td g₁ g₂ j) +
  (∑ j : Fin m, ∑ ℓ ∈ Finset.univ.erase j, secondFundFormFactorPart td g₁ g₂ j ℓ)

lemma secondFundFormGauge_symm {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (g₁ g₂ : TangentGauge td) :
    secondFundFormGauge td g₁ g₂ = secondFundFormGauge td g₂ g₁ := by
  simp only [secondFundFormGauge]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [secondFundFormCorePart, add_comm]
  · -- Swap indices (j, ℓ) ↔ (ℓ, j) in the off-diagonal sum
    have hswap : ∀ j ℓ : Fin m, j ≠ ℓ →
        secondFundFormFactorPart td g₁ g₂ j ℓ = secondFundFormFactorPart td g₂ g₁ ℓ j := by
      intro j ℓ hjℓ
      simp only [secondFundFormFactorPart]
      congr 1
      exact Function.update_comm hjℓ _ _ td.factor
    calc ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.erase j, secondFundFormFactorPart td g₁ g₂ j ℓ
        = ∑ j : Fin m, ∑ ℓ : Fin m, if ℓ ≠ j then secondFundFormFactorPart td g₁ g₂ j ℓ else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_filter]; congr 1; ext ℓ; simp
      _ = ∑ ℓ : Fin m, ∑ j : Fin m, if ℓ ≠ j then secondFundFormFactorPart td g₁ g₂ j ℓ else 0 :=
          Finset.sum_comm
      _ = ∑ ℓ : Fin m, ∑ j ∈ Finset.univ.erase ℓ, secondFundFormFactorPart td g₂ g₁ ℓ j := by
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [← Finset.sum_filter]
          have hf : Finset.filter (fun j : Fin m => ℓ ≠ j) Finset.univ = Finset.univ.erase ℓ := by
            ext j; simp [ne_comm]
          rw [hf]
          refine Finset.sum_congr rfl fun j hj => hswap j ℓ (Finset.mem_erase.mp hj).1

/-- Every `secondFundFormCorePart` lies in `H_{j}` and hence is orthogonal to
`tuckerTangentSubspace td`. -/
lemma secondFundFormCorePart_orth_tangent {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (g₁ g₂ g : TangentGauge td) (j : Fin m) :
    frobInner (secondFundFormCorePart td g₁ g₂ j) (gaugeToTangent td g) = 0 := by
  let A := projRowsKer td j (g₂.dFactor j * modeUnfold j g₁.dCore +
    g₁.dFactor j * modeUnfold j g₂.dCore)
  -- First note U_jᵀ * A = 0 since every row of g₂.dFactor j * ... lies in ker U_jᵀ?
  -- Carefully: columns of (g₂.dFactor j * M + g₁.dFactor j * N) lie in (im U_j)⊥, i.e. U_jᵀ * M =
  -- 0.
  -- Because projRowsKer acts ROW-WISE (linearly across rows: it commutes with left multiplication
  -- by U_jᵀ!),
  -- U_jᵀ * A = 0! Let's prove this directly in 6 lines!
  have hUA : (td.factor j)ᵀ * A = 0 := by
    let M := g₂.dFactor j * modeUnfold j g₁.dCore + g₁.dFactor j * modeUnfold j g₂.dCore
    have hUM : (td.factor j)ᵀ * M = 0 := by
      simp only [M, Matrix.mul_add, ← Matrix.mul_assoc, g₁.orth j, g₂.orth j, Matrix.zero_mul,
        add_zero]
    ext α β
    -- Show row α of (U_jᵀ * A) is the projection onto ker C_{(j)} of row α of (U_jᵀ * M) = 0!
    let K := LinearMap.ker (modeUnfold j td.core).mulVecLin
    let rowA : ModeComplIdx r j → ℝ := fun γ => ((td.factor j)ᵀ * A) α γ
    have hrowA_mem : rowA ∈ K := by
      have hlin : rowA = ∑ a : Fin (d j), td.factor j a α • projRowsKer td j M a := by
        ext γ; simp [rowA, A, M, Matrix.mul_apply, Matrix.transpose_apply]
      rw [hlin]
      exact Submodule.sum_mem K fun a _ => Submodule.smul_mem K _ (projRowsKer_mem_ker td j M a)
    have hrowA_orth : ∀ q ∈ K, dotProduct (0 - rowA) q = 0 := by
      intro q hq
      have h0M : (fun γ => ((td.factor j)ᵀ * M) α γ) = 0 := by ext γ; simp [hUM]
      have hsub : (0 - rowA) = ∑ a : Fin (d j),
        td.factor j a α • ((fun γ => M a γ) - projRowsKer td j M a) := by
        ext γ
        have hMα : ∑ a : Fin (d j), td.factor j a α * M a γ = 0 := by
          have := congrFun (congrFun hUM α) γ;
            simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
        simp only [Pi.sub_apply, Pi.zero_apply, rowA, A, M, Matrix.mul_apply,
          Matrix.transpose_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, hMα]
      rw [hsub, sum_dotProduct]
      exact Finset.sum_eq_zero fun a _ => by
        rw [smul_dotProduct, projRowsKer_sub_orth td j M a q hq, smul_zero]
    have h0 := hrowA_orth rowA hrowA_mem
    have hdot0 : dotProduct rowA rowA = 0 := by simpa [sub_eq_add_neg, neg_dotProduct] using h0
    exact congrFun ((dotProduct_self_eq_zero_iff rowA).mp hdot0) β
  -- Now compute frobInner (modeFold j (A * (kronCompl j U)ᵀ)) (gaugeToTangent td g)
  rw [frobInner_eq_modeUnfold j, secondFundFormCorePart, modeUnfold_modeFold]
  have hsum_unfold : modeUnfold j (gaugeToTangent td g) =
      modeUnfold j (tuckerProd g.dCore td.factor) +
        ∑ ℓ : Fin m,
          modeUnfold j (tuckerProd td.core (Function.update td.factor ℓ (g.dFactor ℓ))) := by
    ext a b; simp [gaugeToTangent, modeUnfold, Matrix.sum_apply]
  rw [hsum_unfold]
  -- Helper: ⟨A * Kᵀ, X * Y * K'ᵀ⟩ = 0 if Aᵀ * X = 0
  have hmat_inner : ∀ (B : Matrix (Fin (d j)) (ModeComplIdx d j) ℝ),
      (∑ a, ∑ b, (A * (kronCompl j td.factor)ᵀ) a b * B a b) =
        ∑ a, ∑ β, A a β * (B * kronCompl j td.factor) a β := by
    intro B
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hmat_inner]
  simp only [Matrix.add_mul, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  have hcore0 : ∑ a, ∑ β,
    A a β * (modeUnfold j (tuckerProd g.dCore td.factor) * kronCompl j td.factor) a β = 0 := by
    rw [modeUnfold_tuckerProd, Matrix.mul_assoc, Matrix.mul_assoc,
      kronCompl_transpose_mul_self j td.factor td.orthonormal, Matrix.mul_one]
    simp only [Matrix.mul_apply]
    have hEq : ∑ a, ∑ β, A a β * ∑ α, td.factor j a α * modeUnfold j g.dCore α β =
        ∑ α, ∑ β, ((td.factor j)ᵀ * A) α β * modeUnfold j g.dCore α β := by
      calc ∑ a, ∑ β, A a β * ∑ α, td.factor j a α * modeUnfold j g.dCore α β
          = ∑ a, ∑ β, ∑ α, td.factor j a α * A a β * modeUnfold j g.dCore α β := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun β _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => by ring
        _ = ∑ a, ∑ α, ∑ β, td.factor j a α * A a β * modeUnfold j g.dCore α β :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ α, ∑ a, ∑ β, td.factor j a α * A a β * modeUnfold j g.dCore α β := Finset.sum_comm
        _ = ∑ α, ∑ β, ∑ a, td.factor j a α * A a β * modeUnfold j g.dCore α β :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ α, ∑ β, ((td.factor j)ᵀ * A) α β * modeUnfold j g.dCore α β := by
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
            simp [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [hEq, hUA]; simp
  have hfac0 : ∑ a, ∑ β, A a β *
      ((∑ ℓ : Fin m,
        modeUnfold j (tuckerProd td.core (Function.update td.factor ℓ (g.dFactor ℓ)))) *
        kronCompl j td.factor) a β = 0 := by
    have hdist :
      (∑ ℓ : Fin m, modeUnfold j (tuckerProd td.core (Function.update td.factor ℓ (g.dFactor ℓ)))) *
        kronCompl j td.factor =
        ∑ ℓ : Fin m, modeUnfold j (tuckerProd td.core (Function.update td.factor ℓ (g.dFactor ℓ))) *
          kronCompl j td.factor := by
      ext a β
      simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hdist]
    have hsw : ∀ a, ∑ β, A a β *
        (∑ ℓ : Fin m,
          modeUnfold j (tuckerProd td.core (Function.update td.factor ℓ (g.dFactor ℓ))) *
          kronCompl j td.factor) a β =
        ∑ ℓ : Fin m, ∑ β, A a β *
        (modeUnfold j (tuckerProd td.core (Function.update td.factor ℓ (g.dFactor ℓ))) *
          kronCompl j td.factor) a β := by
      intro a
      simp_rw [Matrix.sum_apply, Finset.mul_sum]
      exact Finset.sum_comm
    simp_rw [hsw]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun ℓ _ => ?_
    rw [modeUnfold_tuckerProd]
    by_cases hℓj : ℓ = j
    · subst hℓj
      have hk : kronCompl ℓ (Function.update td.factor ℓ (g.dFactor ℓ)) = kronCompl ℓ td.factor :=
        by
        ext b γ; simp only [kronCompl]
        exact Finset.prod_congr rfl fun k _ => by rw [Function.update_of_ne k.property]
      rw [Function.update_self, hk, Matrix.mul_assoc, Matrix.mul_assoc,
        kronCompl_transpose_mul_self ℓ td.factor td.orthonormal, Matrix.mul_one]
      refine Finset.sum_eq_zero fun a _ => ?_
      have hker := projRowsKer_mem_ker td ℓ (g₂.dFactor ℓ * modeUnfold ℓ g₁.dCore +
        g₁.dFactor ℓ * modeUnfold ℓ g₂.dCore) a
      have hsum_row : ∑ β, A a β * (g.dFactor ℓ * modeUnfold ℓ td.core) a β =
          ∑ α, g.dFactor ℓ a α * ((modeUnfold ℓ td.core).mulVec (A a) α) := by
        simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
      rw [hsum_row]
      exact Finset.sum_eq_zero fun α _ => by
        have h0 : (modeUnfold ℓ td.core).mulVec (A a) α = 0 := congrFun hker α
        simp [h0]
    · have hk0 : (kronCompl j (Function.update td.factor ℓ (g.dFactor ℓ)))ᵀ *
        kronCompl j td.factor = 0 := by
        rw [kronCompl_mul_transpose]
        ext γ β
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨ℓ, hℓj⟩ : {k : Fin m // k ≠ j})) ?_
        rw [Function.update_self]
        have hT : (g.dFactor ℓ)ᵀ * td.factor ℓ = 0 := by
          have h := congrArg Matrix.transpose (g.orth ℓ)
          simpa [Matrix.transpose_mul] using h
        exact congrFun (congrFun hT (γ ⟨ℓ, hℓj⟩)) (β ⟨ℓ, hℓj⟩)
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hk0, Matrix.mul_zero, Matrix.mul_zero]
      simp
  rw [hcore0, hfac0, add_zero]

/-- Every `secondFundFormFactorPart` (`j ≠ ℓ`) lies in `E_{j, ℓ}` and is orthogonal to
`tuckerTangentSubspace td`. -/
lemma secondFundFormFactorPart_orth_tangent {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (g₁ g₂ g : TangentGauge td) {j ℓ : Fin m} (hjℓ : j ≠ ℓ) :
    frobInner (secondFundFormFactorPart td g₁ g₂ j ℓ) (gaugeToTangent td g) = 0 := by
  rw [gaugeToTangent, frobInner_add_right, frobInner_sum_right]
  have h1 : frobInner (secondFundFormFactorPart td g₁ g₂ j ℓ) (tuckerProd g.dCore td.factor) = 0 :=
    by
    refine frobInner_tuckerProd_eq_zero_of_orth _ _ _ _ j ?_
    rw [Function.update_of_ne hjℓ, Function.update_self]
    have hT := congrArg Matrix.transpose (g₁.orth j)
    simpa [Matrix.transpose_mul] using hT
  have h2 : ∀ k : Fin m,
      frobInner (secondFundFormFactorPart td g₁ g₂ j ℓ)
        (tuckerProd td.core (Function.update td.factor k (g.dFactor k))) = 0 := by
    intro k
    by_cases hkj : k = j
    · subst hkj
      refine frobInner_tuckerProd_eq_zero_of_orth _ _ _ _ ℓ ?_
      rw [Function.update_self, Function.update_of_ne hjℓ.symm]
      have hT := congrArg Matrix.transpose (g₂.orth ℓ)
      simpa [Matrix.transpose_mul] using hT
    · refine frobInner_tuckerProd_eq_zero_of_orth _ _ _ _ j ?_
      rw [Function.update_of_ne hjℓ, Function.update_self, Function.update_of_ne (Ne.symm hkj)]
      have hT := congrArg Matrix.transpose (g₁.orth j)
      simpa [Matrix.transpose_mul] using hT
  rw [h1, Finset.sum_eq_zero fun k _ => h2 k, add_zero]

lemma secondFundFormGauge_orth_tangent {r : Fin m → ℕ} {T₀ : Tensor d} (td : TuckerDecomp r T₀)
    (g₁ g₂ : TangentGauge td) {Z : Tensor d} (hZ : Z ∈ tuckerTangentSubspace td) :
    frobInner (secondFundFormGauge td g₁ g₂) Z = 0 := by
  rcases hZ with ⟨g, rfl⟩
  rw [secondFundFormGauge, frobInner_add_left, frobInner_sum_left, frobInner_sum_left]
  rw [Finset.sum_eq_zero fun j _ => secondFundFormCorePart_orth_tangent td g₁ g₂ g j, zero_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [frobInner_sum_left]
  exact Finset.sum_eq_zero fun ℓ hℓ =>
    secondFundFormFactorPart_orth_tangent td g₁ g₂ g (Finset.mem_erase.mp hℓ).1.symm


end TuckerGeometry
end SolveAll.TuckerManifoldIntrinsicCRLB

end

end Papers.tucker_crlb
