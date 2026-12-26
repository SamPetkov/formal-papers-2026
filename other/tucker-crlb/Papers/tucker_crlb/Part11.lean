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

public import Papers.tucker_crlb.Part10

/-!
# General-Rank Intrinsic Cramér–Rao Lower Bounds and Curvature Geometry on Tucker Manifolds (Part
11)

Part 11 of 13 of the Lean 4 formalization of Hexagon `2612.01057v1`.
-/

namespace Papers.tucker_crlb

@[expose] public section

open scoped BigOperators Matrix ENNReal
open Finset Filter Topology
namespace SolveAll.TuckerManifoldIntrinsicCRLB
section IntrinsicCRLB
open Filter Topology

lemma hasParityJet_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ → ℝ) (a b c e : ι → ℝ)
    (hf : ∀ i ∈ s, HasParityJet (f i) (a i) (b i) (c i) (e i)) :
    HasParityJet (fun x y => ∑ i ∈ s, f i x y)
      (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∑ i ∈ s, c i) (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasParityJet_affine_bilinear 0 0 0 0
  | insert x s hx ih =>
      simp only [Finset.sum_insert hx]
      exact hasParityJet_add (hf x (Finset.mem_insert_self x s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma hasParityJet_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ → ℝ) (a b c e : ι → ℝ)
    (hf : ∀ i ∈ s, HasParityJet (f i) (a i) (b i) (c i) (e i)) :
    HasParityJet (fun x y => ∏ i ∈ s, f i x y)
      (∏ i ∈ s, a i)
      (∑ i ∈ s, b i * ∏ j ∈ s.erase i, a j)
      (∑ i ∈ s, c i * ∏ j ∈ s.erase i, a j)
      ((∑ i ∈ s, e i * ∏ j ∈ s.erase i, a j) +
        ∑ i ∈ s, ∑ j ∈ s.erase i, b i * c j * ∏ k ∈ (s.erase i).erase j, a k) := by
  induction s using Finset.induction_on with
  | empty => simpa using hasParityJet_affine_bilinear 1 0 0 0
  | insert x s hx ih =>
      have hmul := hasParityJet_mul (hf x (Finset.mem_insert_self x s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have heq_f : (fun u v => ∏ i ∈ insert x s, f i u v) =
        (fun u v => f x u v * ∏ i ∈ s, f i u v) := by
        ext u v; exact Finset.prod_insert hx
      have heq_0 : ∏ i ∈ insert x s, a i = a x * ∏ i ∈ s, a i := Finset.prod_insert hx
      have herase_ne : ∀ i ∈ s, (insert x s).erase i = insert x (s.erase i) := fun i hi => by
        ext k; simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hki, rfl | hk⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hki, hk⟩
        · rintro (rfl | ⟨hki, hk⟩)
          · exact ⟨fun h => hx (h ▸ hi), Or.inl rfl⟩
          · exact ⟨hki, Or.inr hk⟩
      have hprod_erase : ∀ i ∈ s, ∏ j ∈ (insert x s).erase i, a j = a x * ∏ j ∈ s.erase i, a j := by
        intro i hi
        rw [herase_ne i hi, Finset.prod_insert (fun h => hx (Finset.mem_of_mem_erase h))]
      have heq_10 : ∑ i ∈ insert x s, b i * ∏ j ∈ (insert x s).erase i, a j =
          a x * (∑ i ∈ s, b i * ∏ j ∈ s.erase i, a j) + b x * ∏ i ∈ s, a i := by
        rw [Finset.sum_insert hx, Finset.erase_insert hx, Finset.mul_sum, add_comm]
        congr 1; refine Finset.sum_congr rfl fun i hi => by rw [hprod_erase i hi]; ring
      have heq_01 : ∑ i ∈ insert x s, c i * ∏ j ∈ (insert x s).erase i, a j =
          a x * (∑ i ∈ s, c i * ∏ j ∈ s.erase i, a j) + c x * ∏ i ∈ s, a i := by
        rw [Finset.sum_insert hx, Finset.erase_insert hx, Finset.mul_sum, add_comm]
        congr 1; refine Finset.sum_congr rfl fun i hi => by rw [hprod_erase i hi]; ring
      have heq_11 : (∑ i ∈ insert x s, e i * ∏ j ∈ (insert x s).erase i, a j) +
          ∑ i ∈ insert x s, ∑ j ∈ (insert x s).erase i,
            b i * c j * ∏ k ∈ ((insert x s).erase i).erase j, a k =
          a x * ((∑ i ∈ s, e i * ∏ j ∈ s.erase i, a j) +
            ∑ i ∈ s, ∑ j ∈ s.erase i, b i * c j * ∏ k ∈ (s.erase i).erase j, a k) +
          e x * (∏ i ∈ s, a i) +
          b x * (∑ i ∈ s, c i * ∏ j ∈ s.erase i, a j) +
          c x * (∑ i ∈ s, b i * ∏ j ∈ s.erase i, a j) := by
        have he_sum : ∑ i ∈ insert x s, e i * ∏ j ∈ (insert x s).erase i, a j =
            a x * (∑ i ∈ s, e i * ∏ j ∈ s.erase i, a j) + e x * ∏ i ∈ s, a i := by
          rw [Finset.sum_insert hx, Finset.erase_insert hx, Finset.mul_sum, add_comm]
          congr 1; refine Finset.sum_congr rfl fun i hi => by rw [hprod_erase i hi]; ring
        have hdbl : ∑ i ∈ insert x s, ∑ j ∈ (insert x s).erase i,
              b i * c j * ∏ k ∈ ((insert x s).erase i).erase j, a k =
            b x * (∑ j ∈ s, c j * ∏ k ∈ s.erase j, a k) +
            c x * (∑ i ∈ s, b i * ∏ k ∈ s.erase i, a k) +
            a x * ∑ i ∈ s, ∑ j ∈ s.erase i, b i * c j * ∏ k ∈ (s.erase i).erase j, a k := by
          rw [Finset.sum_insert hx, Finset.erase_insert hx]
          have hfirst : ∑ j ∈ s, b x * c j * ∏ k ∈ s.erase j, a k =
              b x * ∑ j ∈ s, c j * ∏ k ∈ s.erase j, a k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          have hrest : ∑ i ∈ s, ∑ j ∈ (insert x s).erase i,
                b i * c j * ∏ k ∈ ((insert x s).erase i).erase j, a k =
              c x * (∑ i ∈ s, b i * ∏ k ∈ s.erase i, a k) +
              a x * ∑ i ∈ s, ∑ j ∈ s.erase i, b i * c j * ∏ k ∈ (s.erase i).erase j, a k := by
            have hinner : ∀ i ∈ s, ∑ j ∈ (insert x s).erase i,
                b i * c j * ∏ k ∈ ((insert x s).erase i).erase j, a k =
                c x * (b i * ∏ k ∈ s.erase i, a k) +
                a x * ∑ j ∈ s.erase i, b i * c j * ∏ k ∈ (s.erase i).erase j, a k := by
              intro i hi
              have hxni : x ∉ s.erase i := fun h => hx (Finset.mem_of_mem_erase h)
              rw [herase_ne i hi, Finset.sum_insert hxni, Finset.erase_insert hxni, Finset.mul_sum]
              congr 1
              · ring
              · refine Finset.sum_congr rfl fun j hj => ?_
                have hjx : j ≠ x := fun h => hxni (h ▸ hj)
                have her : (insert x (s.erase i)).erase j = insert x ((s.erase i).erase j) := by
                  ext k; simp only [Finset.mem_erase, Finset.mem_insert]
                  constructor
                  · rintro ⟨hkj, rfl | hk⟩
                    · exact Or.inl rfl
                    · exact Or.inr ⟨hkj, hk⟩
                  · rintro (rfl | ⟨hkj, hk⟩)
                    · exact ⟨hjx.symm, Or.inl rfl⟩
                    · exact ⟨hkj, Or.inr hk⟩
                rw [her, Finset.prod_insert (fun h => hxni (Finset.mem_of_mem_erase h))]; ring
            rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum,
              ← Finset.mul_sum]
          rw [hfirst, hrest]; ring
        rw [he_sum, hdbl]; ring
      rw [heq_f, heq_0, heq_10, heq_01, heq_11]
      exact hmul

/-- Tangential-acceleration-corrected polynomial surface on `M_r`:
`S(s, t) = (C + s dC₁ + t dC₂) ×_j (U_j + s dU₁_j + t dU₂_j - s t ddU_j)`. -/
def corrPolySurface {m : ℕ} {d r : Fin m → ℕ} {T₀ : Tensor d}
    (td : TuckerDecomp r T₀) (g₁ g₂ : TangentGauge td)
    (ddU : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r j)) ℝ) (s t : ℝ) : Tensor d :=
  tuckerProd (td.core + s • g₁.dCore + t • g₂.dCore)
    (fun j => td.factor j + s • g₁.dFactor j + t • g₂.dFactor j - (s * t) • ddU j)

lemma corrPolySurface_mem_tuckerManifold {m : ℕ} {d r : Fin m → ℕ}
    (hm : 0 < m) (hr : ∀ j, 1 ≤ r j) {T₀ : Tensor d} (hT₀ : T₀ ∈ tuckerManifold r)
    (td : TuckerDecomp r T₀) (g₁ g₂ : TangentGauge td)
    (ddU : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r j)) ℝ)
    (hddU_orth : ∀ j, (td.factor j)ᵀ * ddU j = 0) :
    ∃ δ > 0, ∀ s t : ℝ, |s| < δ → |t| < δ →
      corrPolySurface td g₁ g₂ ddU s t ∈ tuckerManifold r := by
  have hsmin : 0 < sigmaMin hm T₀ := sigmaMin_pos hm hr hT₀
  let denom : ℝ := frobNorm g₁.dCore + frobNorm g₂.dCore + 1
  have hden : 0 < denom := by
    dsimp only [denom]; linarith [frobNorm_nonneg g₁.dCore, frobNorm_nonneg g₂.dCore]
  refine ⟨sigmaMin hm T₀ / denom, div_pos hsmin hden, fun s t hs ht => ?_⟩
  have hcore_eq : td.core + s • g₁.dCore + t • g₂.dCore =
    td.core + (s • g₁.dCore + t • g₂.dCore) := by
    ext α; simp; ring
  have hfac_eq : (fun j => td.factor j + s • g₁.dFactor j + t • g₂.dFactor j - (s * t) • ddU j) =
      (fun j => td.factor j + (s • g₁.dFactor j + t • g₂.dFactor j - (s * t) • ddU j)) := by
    funext j; ext a α; simp; ring
  rw [corrPolySurface, hcore_eq, hfac_eq]
  refine tuckerProd_perturb_mem_tuckerManifold hm td (s • g₁.dCore + t • g₂.dCore)
    (fun j => s • g₁.dFactor j + t • g₂.dFactor j - (s * t) • ddU j) ?_ ?_
  · have hnorm_smul : ∀ (c : ℝ) (X : Tensor r), frobNorm (c • X) = |c| * frobNorm X := fun c X => by
      rw [frobNorm, frobNormSq, frobInner_smul_left, frobInner_smul_right, ← mul_assoc, ← sq,
        Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]; rfl
    have htri := frobNorm_add_le (s • g₁.dCore) (t • g₂.dCore)
    rw [hnorm_smul, hnorm_smul] at htri
    have hlt : |s| * frobNorm g₁.dCore + |t| * frobNorm g₂.dCore <
      (sigmaMin hm T₀ / denom) * denom := by
      have h1 : |s| * frobNorm g₁.dCore ≤ (sigmaMin hm T₀ / denom) * frobNorm g₁.dCore :=
        mul_le_mul_of_nonneg_right hs.le (frobNorm_nonneg _)
      have h2 : |t| * frobNorm g₂.dCore ≤ (sigmaMin hm T₀ / denom) * frobNorm g₂.dCore :=
        mul_le_mul_of_nonneg_right ht.le (frobNorm_nonneg _)
      have h3 : 0 < sigmaMin hm T₀ / denom := div_pos hsmin hden
      dsimp only [denom] at h1 h2 h3 ⊢
      nlinarith
    rw [div_mul_cancel₀ _ hden.ne'] at hlt
    exact lt_of_le_of_lt htri hlt
  · intro j
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      g₁.orth j, g₂.orth j, hddU_orth j, smul_zero, smul_zero, smul_zero, add_zero, sub_self]

lemma corrPolySurface_hasParityJet {m : ℕ} {d r : Fin m → ℕ} {T₀ : Tensor d}
    (td : TuckerDecomp r T₀) (g₁ g₂ : TangentGauge td)
    (ddU : ∀ j : Fin m, Matrix (Fin (d j)) (Fin (r j)) ℝ)
    (hddU_eq : ∀ j, ddU j * modeUnfold j td.core =
      (g₂.dFactor j * modeUnfold j g₁.dCore + g₁.dFactor j * modeUnfold j g₂.dCore) -
      projRowsKer td j (g₂.dFactor j * modeUnfold j g₁.dCore +
        g₁.dFactor j * modeUnfold j g₂.dCore))
    (idx : TensorIdx d) :
    HasParityJet (fun s t => corrPolySurface td g₁ g₂ ddU s t idx)
      (T₀ idx) (gaugeToTangent td g₁ idx) (gaugeToTangent td g₂ idx)
      (secondFundFormGauge td g₁ g₂ idx) := by
  have hterm : ∀ α : TensorIdx r,
      HasParityJet
        (fun s t => (td.core α + s * g₁.dCore α + t * g₂.dCore α) *
          ∏ j : Fin m, (td.factor j (idx j) (α j) + s * g₁.dFactor j (idx j) (α j) +
            t * g₂.dFactor j (idx j) (α j) - s * t * ddU j (idx j) (α j)))
        (td.core α * ∏ j : Fin m, td.factor j (idx j) (α j))
        (td.core α *
          (∑ j : Fin m, g₁.dFactor j (idx j) (α j) * ∏ k ∈ Finset.univ.erase j,
          td.factor k (idx k) (α k)) +
          g₁.dCore α * ∏ j : Fin m, td.factor j (idx j) (α j))
        (td.core α *
          (∑ j : Fin m, g₂.dFactor j (idx j) (α j) * ∏ k ∈ Finset.univ.erase j,
          td.factor k (idx k) (α k)) +
          g₂.dCore α * ∏ j : Fin m, td.factor j (idx j) (α j))
        (td.core α *
          ((∑ j : Fin m, (-ddU j (idx j) (α j)) * ∏ k ∈ Finset.univ.erase j,
          td.factor k (idx k) (α k)) +
            ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.erase j,
              g₁.dFactor j (idx j) (α j) * g₂.dFactor ℓ (idx ℓ) (α ℓ) *
                ∏ k ∈ (Finset.univ.erase j).erase ℓ, td.factor k (idx k) (α k)) +
          0 * (∏ j : Fin m, td.factor j (idx j) (α j)) +
          g₁.dCore α *
            (∑ j : Fin m, g₂.dFactor j (idx j) (α j) * ∏ k ∈ Finset.univ.erase j,
            td.factor k (idx k) (α k)) +
          g₂.dCore α *
            (∑ j : Fin m, g₁.dFactor j (idx j) (α j) * ∏ k ∈ Finset.univ.erase j,
            td.factor k (idx k) (α k))) := by
    intro α
    have hc : HasParityJet (fun s t => td.core α + s * g₁.dCore α + t * g₂.dCore α)
        (td.core α) (g₁.dCore α) (g₂.dCore α) 0 := by
      simpa using hasParityJet_affine_bilinear (td.core α) (g₁.dCore α) (g₂.dCore α) 0
    have hfac : HasParityJet
        (fun s t => ∏ j : Fin m, (td.factor j (idx j) (α j) + s * g₁.dFactor j (idx j) (α j) +
          t * g₂.dFactor j (idx j) (α j) - s * t * ddU j (idx j) (α j)))
        (∏ j : Fin m, td.factor j (idx j) (α j))
        (∑ j : Fin m, g₁.dFactor j (idx j) (α j) * ∏ k ∈ Finset.univ.erase j,
          td.factor k (idx k) (α k))
        (∑ j : Fin m, g₂.dFactor j (idx j) (α j) * ∏ k ∈ Finset.univ.erase j,
          td.factor k (idx k) (α k))
        ((∑ j : Fin m, (-ddU j (idx j) (α j)) * ∏ k ∈ Finset.univ.erase j,
          td.factor k (idx k) (α k)) +
          ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.erase j,
            g₁.dFactor j (idx j) (α j) * g₂.dFactor ℓ (idx ℓ) (α ℓ) *
              ∏ k ∈ (Finset.univ.erase j).erase ℓ, td.factor k (idx k) (α k)) := by
      refine hasParityJet_finset_prod Finset.univ _ _ _ _ _ fun j _ => ?_
      have hj := hasParityJet_affine_bilinear (td.factor j (idx j) (α j))
        (g₁.dFactor j (idx j) (α j)) (g₂.dFactor j (idx j) (α j)) (-ddU j (idx j) (α j))
      convert hj using 1; ext s t; ring
    exact hasParityJet_mul hc hfac
  have hsum := hasParityJet_finset_sum Finset.univ _ _ _ _ _ fun α _ => hterm α
  -- Match the function and each of the 4 jet coefficients
  have hf_eq : (fun s t => ∑ α : TensorIdx r, (td.core α + s * g₁.dCore α + t * g₂.dCore α) *
      ∏ j : Fin m, (td.factor j (idx j) (α j) + s * g₁.dFactor j (idx j) (α j) +
        t * g₂.dFactor j (idx j) (α j) - s * t * ddU j (idx j) (α j))) =
      (fun s t => corrPolySurface td g₁ g₂ ddU s t idx) := by
    ext s t; simp [corrPolySurface, tuckerProd]
  have h0_eq : ∑ α : TensorIdx r, td.core α * ∏ j : Fin m, td.factor j (idx j) (α j) = T₀ idx := by
    simpa [tuckerProd] using congrFun td.reconstruct idx
  have hprod_upd1 : ∀ (j : Fin m) (M : Matrix (Fin (d j)) (Fin (r j)) ℝ) (α : TensorIdx r),
      M (idx j) (α j) * ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k) =
      ∏ k : Fin m, Function.update td.factor j M k (idx k) (α k) := fun j M α => by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    congr 1; refine Finset.prod_congr rfl fun k hk =>
      by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  have hprod_upd2 : ∀ (j : Fin m) (ℓ : Fin m), ℓ ≠ j → ∀ (α : TensorIdx r),
      g₁.dFactor j (idx j) (α j) * g₂.dFactor ℓ (idx ℓ) (α ℓ) *
        ∏ k ∈ (Finset.univ.erase j).erase ℓ, td.factor k (idx k) (α k) =
      ∏ k : Fin m,
        Function.update (Function.update td.factor j (g₁.dFactor j)) ℓ (g₂.dFactor ℓ) k (idx k)
        (α k) := by
    intro j ℓ hℓj α
    have hmem : ℓ ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hℓj, Finset.mem_univ ℓ⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase (Finset.univ.erase j) _ hmem,
      Function.update_of_ne hℓj.symm, Function.update_self, Function.update_self, ← mul_assoc]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    have hkℓ := (Finset.mem_erase.mp hk).1
    have hkj := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [Function.update_of_ne hkℓ, Function.update_of_ne hkj]
  have htan_eq : ∀ g : TangentGauge td,
      ∑ α : TensorIdx r, (td.core α * (∑ j : Fin m, g.dFactor j (idx j) (α j) *
          ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k)) +
        g.dCore α * ∏ j : Fin m, td.factor j (idx j) (α j)) = gaugeToTangent td g idx := by
    intro g
    rw [Finset.sum_add_distrib, add_comm]
    simp only [gaugeToTangent, Pi.add_apply, Finset.sum_apply, tuckerProd]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun α _ => ?_
    rw [hprod_upd1 j (g.dFactor j) α]
  have h11_eq :
      ∑ α : TensorIdx r,
        (td.core α *
          ((∑ j : Fin m, (-ddU j (idx j) (α j)) * ∏ k ∈ Finset.univ.erase j,
          td.factor k (idx k) (α k)) +
            ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.erase j,
              g₁.dFactor j (idx j) (α j) * g₂.dFactor ℓ (idx ℓ) (α ℓ) *
                ∏ k ∈ (Finset.univ.erase j).erase ℓ, td.factor k (idx k) (α k)) +
          0 * (∏ j : Fin m, td.factor j (idx j) (α j)) +
          g₁.dCore α *
            (∑ j : Fin m, g₂.dFactor j (idx j) (α j) * ∏ k ∈ Finset.univ.erase j,
            td.factor k (idx k) (α k)) +
          g₂.dCore α *
            (∑ j : Fin m, g₁.dFactor j (idx j) (α j) * ∏ k ∈ Finset.univ.erase j,
            td.factor k (idx k) (α k))) =
      secondFundFormGauge td g₁ g₂ idx := by
    -- Split into core-factor part + factor-factor part
    have hcore_j : ∀ j : Fin m,
        tuckerProd g₁.dCore (Function.update td.factor j (g₂.dFactor j)) idx +
        tuckerProd g₂.dCore (Function.update td.factor j (g₁.dFactor j)) idx -
        tuckerProd td.core (Function.update td.factor j (ddU j)) idx =
        secondFundFormCorePart td g₁ g₂ j idx := by
      intro j
      have hT : tuckerProd g₁.dCore (Function.update td.factor j (g₂.dFactor j)) +
          tuckerProd g₂.dCore (Function.update td.factor j (g₁.dFactor j)) -
          tuckerProd td.core (Function.update td.factor j (ddU j)) =
          secondFundFormCorePart td g₁ g₂ j := by
        rw [← modeFold_modeUnfold j
          (tuckerProd g₁.dCore (Function.update td.factor j (g₂.dFactor j)) +
            tuckerProd g₂.dCore (Function.update td.factor j (g₁.dFactor j)) -
            tuckerProd td.core (Function.update td.factor j (ddU j))), secondFundFormCorePart]
        congr 1
        have hu : modeUnfold j (tuckerProd g₁.dCore (Function.update td.factor j (g₂.dFactor j)) +
            tuckerProd g₂.dCore (Function.update td.factor j (g₁.dFactor j)) -
            tuckerProd td.core (Function.update td.factor j (ddU j))) =
            modeUnfold j (tuckerProd g₁.dCore (Function.update td.factor j (g₂.dFactor j))) +
            modeUnfold j (tuckerProd g₂.dCore (Function.update td.factor j (g₁.dFactor j))) -
            modeUnfold j (tuckerProd td.core (Function.update td.factor j (ddU j))) := rfl
        rw [hu, modeUnfold_tuckerProd, modeUnfold_tuckerProd, modeUnfold_tuckerProd,
          Function.update_self, Function.update_self, Function.update_self]
        have hk : ∀ M : Matrix (Fin (d j)) (Fin (r j)) ℝ,
            kronCompl j (Function.update td.factor j M) = kronCompl j td.factor := fun M => by
          ext b β; simp only [kronCompl]
          exact Finset.prod_congr rfl fun k _ => by rw [Function.update_of_ne k.property]
        rw [hk, hk, hk, ← Matrix.add_mul, ← Matrix.sub_mul, hddU_eq j, sub_sub_cancel]
      simpa using congrFun hT idx
    -- Rewrite the α-sum into sums over j and (j, ℓ)
    have hsplit_α : ∀ α : TensorIdx r,
        td.core α *
          ((∑ j : Fin m, (-ddU j (idx j) (α j)) * ∏ k ∈ Finset.univ.erase j,
          td.factor k (idx k) (α k)) +
          ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.erase j,
            g₁.dFactor j (idx j) (α j) * g₂.dFactor ℓ (idx ℓ) (α ℓ) *
              ∏ k ∈ (Finset.univ.erase j).erase ℓ, td.factor k (idx k) (α k)) +
        0 * (∏ j : Fin m, td.factor j (idx j) (α j)) +
        g₁.dCore α *
          (∑ j : Fin m, g₂.dFactor j (idx j) (α j) * ∏ k ∈ Finset.univ.erase j,
          td.factor k (idx k) (α k)) +
        g₂.dCore α *
          (∑ j : Fin m, g₁.dFactor j (idx j) (α j) * ∏ k ∈ Finset.univ.erase j,
          td.factor k (idx k) (α k)) =
        (∑ j : Fin m,
          (g₁.dCore α * (∏ k : Fin m, Function.update td.factor j (g₂.dFactor j) k (idx k) (α k)) +
          g₂.dCore α * (∏ k : Fin m, Function.update td.factor j (g₁.dFactor j) k (idx k) (α k)) -
          td.core α * (∏ k : Fin m, Function.update td.factor j (ddU j) k (idx k) (α k)))) +
        ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.erase j,
          td.core α * ∏ k : Fin m,
            Function.update (Function.update td.factor j (g₁.dFactor j)) ℓ (g₂.dFactor ℓ) k (idx k)
            (α k) := by
      intro α
      rw [zero_mul, add_zero, mul_add]
      simp_rw [Finset.mul_sum, ← hprod_upd1]
      have hneg : ∑ j : Fin m,
        td.core α *
        ((-ddU j (idx j) (α j)) * ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k)) =
          -(∑ j : Fin m,
            td.core α *
            (ddU j (idx j) (α j) * ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k))) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
      have hcomb : ∑ j : Fin m,
        (g₁.dCore α *
        (g₂.dFactor j (idx j) (α j) * ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k)) +
          g₂.dCore α *
            (g₁.dFactor j (idx j) (α j) * ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k)) -
          td.core α *
            (ddU j (idx j) (α j) * ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k))) =
          (∑ j : Fin m,
            g₁.dCore α *
            (g₂.dFactor j (idx j) (α j) * ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k))) +
          (∑ j : Fin m,
            g₂.dCore α *
            (g₁.dFactor j (idx j) (α j) * ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k))) -
          (∑ j : Fin m,
            td.core α *
            (ddU j (idx j) (α j) * ∏ k ∈ Finset.univ.erase j, td.factor k (idx k) (α k))) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hfac2 : ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.erase j,
            td.core α * (g₁.dFactor j (idx j) (α j) * g₂.dFactor ℓ (idx ℓ) (α ℓ) *
              ∏ k ∈ (Finset.univ.erase j).erase ℓ, td.factor k (idx k) (α k)) =
          ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.erase j,
            td.core α * ∏ k : Fin m,
              Function.update (Function.update td.factor j (g₁.dFactor j)) ℓ (g₂.dFactor ℓ) k
              (idx k) (α k) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ℓ hℓ => by
          rw [hprod_upd2 j ℓ (Finset.mem_erase.mp hℓ).1 α]
      rw [hneg, hcomb, hfac2]; ring
    simp_rw [hsplit_α, Finset.sum_add_distrib]
    simp only [secondFundFormGauge, Pi.add_apply, Finset.sum_apply]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      exact hcore_j j
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      rfl
  rw [← hf_eq, ← h0_eq, ← htan_eq g₁, ← htan_eq g₂, ← h11_eq]
  exact hsum

lemma polyCurve_hasParityJet {m : ℕ} {d r : Fin m → ℕ} {T₀ : Tensor d}
    (td : TuckerDecomp r T₀) (g : TangentGauge td) (idx : TensorIdx d) :
    HasParityJet (fun s _ => polyCurve td g s idx) (T₀ idx) (gaugeToTangent td g idx) 0 0 := by
  let g0 : TangentGauge td := ⟨0, fun _ => 0, fun _ => by simp⟩
  have hdd0 : ∀ j : Fin m, (0 : Matrix (Fin (d j)) (Fin (r j)) ℝ) * modeUnfold j td.core =
      (g0.dFactor j * modeUnfold j g.dCore + g.dFactor j * modeUnfold j g0.dCore) -
      projRowsKer td j (g0.dFactor j * modeUnfold j g.dCore +
        g.dFactor j * modeUnfold j g0.dCore) := by
    intro j
    have hm0 : modeUnfold j (0 : Tensor r) = 0 := rfl
    simp [g0, hm0, projRowsKer_zero]
  have hj := corrPolySurface_hasParityJet td g g0 (fun _ => 0) hdd0 idx
  have hf : (fun s t => corrPolySurface td g g0 (fun _ => 0) s t idx) =
    (fun s _ => polyCurve td g s idx) := by
    ext s t; simp [corrPolySurface, polyCurve, g0]
  have h01 : gaugeToTangent td g0 idx = 0 := by
    simp [gaugeToTangent, g0, tuckerProd_zero_core, tuckerProd_update_zero]
  have h11 : secondFundFormGauge td g g0 idx = 0 := by
    have hm0 : ∀ j : Fin m, modeUnfold j (0 : Tensor r) = 0 := fun _ => rfl
    have hcp : ∀ j, secondFundFormCorePart td g g0 j = 0 := fun j => by
      ext idx'; simp [secondFundFormCorePart, g0, hm0, projRowsKer_zero, modeFold]
    have hfp : ∀ j ℓ, ℓ ≠ j → secondFundFormFactorPart td g g0 j ℓ = 0 := fun j ℓ _ => by
      simp [secondFundFormFactorPart, g0, tuckerProd_update_zero]
    simp only [secondFundFormGauge, Finset.sum_eq_zero fun j _ => hcp j, zero_add]
    have h2 : ∑ j : Fin m, ∑ ℓ ∈ Finset.univ.erase j, secondFundFormFactorPart td g g0 j ℓ = 0 :=
      Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun ℓ hℓ =>
        hfp j ℓ (Finset.mem_erase.mp hℓ).1
    rw [h2]; rfl
  rwa [hf, h01, h11] at hj

/-- Second-order Taylor remainder bound for `(1 + u)^n`: valid for all `n : ℕ` and `|u| ≤ 1`. -/
lemma one_add_pow_taylor2 (n : ℕ) {u : ℝ} (hu : |u| ≤ 1) :
    |(1 + u) ^ n - (1 + (n : ℝ) * u + ((n : ℝ) * ((n : ℝ) - 1) / 2) * u ^ 2)| ≤
      (3 : ℝ) ^ n * |u| ^ 3 := by
  have hsq_le_pow3 : ∀ k : ℕ, ((k : ℝ) * ((k : ℝ) - 1) / 2) ≤ (3 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
        cases k with
        | zero => norm_num
        | succ k' =>
            have hk_le : ((k' + 1 : ℕ) : ℝ) ^ 2 ≤ (3 : ℝ) ^ (k' + 1) := by
              clear ih
              induction k' with
              | zero => norm_num
              | succ j ihj =>
                  cases j with
                  | zero => norm_num
                  | succ j' =>
                      rw [pow_succ (3 : ℝ)]
                      have hj2 : (2 : ℝ) ≤ ((j' + 2 : ℕ) : ℝ) := by
                        exact_mod_cast (by omega : 2 ≤ j' + 2)
                      have hcast : ((j' + 3 : ℕ) : ℝ) = ((j' + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
                      rw [hcast]
                      nlinarith only [ihj, hj2]
            have hcast : (((k' + 1 + 1 : ℕ) : ℝ) * (((k' + 1 + 1 : ℕ) : ℝ) - 1) / 2) ≤
                3 * ((k' + 1 : ℕ) : ℝ) ^ 2 := by
              have hc : ((k' + 1 + 1 : ℕ) : ℝ) = ((k' + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
              have hge1 : (1 : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k'
              rw [hc]; nlinarith
            rw [pow_succ]; nlinarith
  induction n with
  | zero => simp
  | succ k ih =>
      let Pk : ℝ := 1 + (k : ℝ) * u + ((k : ℝ) * ((k : ℝ) - 1) / 2) * u ^ 2
      let Pk1 : ℝ :=
        1 + ((k + 1 : ℕ) : ℝ) * u + (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2) * u ^ 2
      have hsplit : (1 + u) ^ (k + 1) - Pk1 =
          (1 + u) * ((1 + u) ^ k - Pk) + ((k : ℝ) * ((k : ℝ) - 1) / 2) * u ^ 3 := by
        dsimp only [Pk, Pk1]; push_cast; ring
      rw [hsplit]
      have h1u : |1 + u| ≤ 2 := by
        have htri := abs_add_le (1 : ℝ) u
        rw [abs_one] at htri; linarith
      have hk_nn : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 := by
        cases k with
        | zero => norm_num
        | succ k' =>
            have : (1 : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k'
            nlinarith
      calc |(1 + u) * ((1 + u) ^ k - Pk) + ((k : ℝ) * ((k : ℝ) - 1) / 2) * u ^ 3|
          ≤ |(1 + u) * ((1 + u) ^ k - Pk)| + |((k : ℝ) * ((k : ℝ) - 1) / 2) * u ^ 3| :=
            abs_add_le _ _
        _ = |1 + u| * |(1 + u) ^ k - Pk| + ((k : ℝ) * ((k : ℝ) - 1) / 2) * |u| ^ 3 := by
            rw [abs_mul, abs_mul, abs_of_nonneg hk_nn, abs_pow]
        _ ≤ 2 * ((3 : ℝ) ^ k * |u| ^ 3) + (3 : ℝ) ^ k * |u| ^ 3 := by
            refine add_le_add ?_
              (mul_le_mul_of_nonneg_right (hsq_le_pow3 k) (pow_nonneg (abs_nonneg u) 3))
            exact mul_le_mul h1u ih (abs_nonneg _) (by norm_num)
        _ = (3 : ℝ) ^ (k + 1) * |u| ^ 3 := by rw [pow_succ]; ring

/-- Shorthand for the exact Gaussian likelihood-ratio Gram kernel `E_{T₀}[L_{T₁} L_{T₂}]`. -/
noncomputable def gramKernel {m : ℕ} {d : Fin m → ℕ}
    (T₀ : Tensor d) (σ : ℝ) (n : ℕ) (T₁ T₂ : Tensor d) : ℝ :=
  expect T₀ σ (fun z : Sample d n => likelihoodRatio T₁ T₀ σ z * likelihoodRatio T₂ T₀ σ z)

/-- Unified `O(|h|^6)` second-order expansion of the Gaussian likelihood-ratio Gram kernel
`E_{T₀}[L_{T₁} L_{T₂}]` whenever `‖T₁ - T₀‖_∞, ‖T₂ - T₀‖_∞ ≤ C |h|`. -/
lemma gramKernel_taylor2 {m : ℕ} {d : Fin m → ℕ} (hd : ∀ j, 0 < d j)
    (T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ (h₀ K_err : ℝ), 0 < h₀ ∧ 0 ≤ K_err ∧
      ∀ (T₁ T₂ : Tensor d) (h : ℝ), |h| ≤ h₀ →
        (∀ idx, |T₁ idx - T₀ idx| ≤ C * |h|) →
        (∀ idx, |T₂ idx - T₀ idx| ≤ C * |h|) →
        |gramKernel T₀ σ n T₁ T₂ -
          (1 + ((n : ℝ) / (σ ^ 2 * (dStar d : ℝ))) * frobInner (T₁ - T₀) (T₂ - T₀)
             + ((n : ℝ) / (2 * σ ^ 4 * (dStar d : ℝ))) * ∑ idx : TensorIdx d,
               (T₁ idx - T₀ idx) ^ 2 * (T₂ idx - T₀ idx) ^ 2
             + ((n : ℝ) * ((n : ℝ) - 1) / (2 * σ ^ 4 * (dStar d : ℝ) ^ 2)) *
               (frobInner (T₁ - T₀) (T₂ - T₀)) ^ 2)|
          ≤ K_err * |h| ^ 6 := by
  have hdStar_pos : (0 : ℝ) < (dStar d : ℝ) := Nat.cast_pos.mpr (Finset.prod_pos fun j _ => hd j)
  let B : ℝ := C ^ 2 / σ ^ 2
  have hB_nn : 0 ≤ B := by positivity
  let h₀ : ℝ := (2 * Real.sqrt (B + 1))⁻¹
  have hh₀_pos : 0 < h₀ := inv_pos.mpr (mul_pos two_pos (Real.sqrt_pos.mpr (by linarith)))
  let K_err : ℝ := (27 * (3 : ℝ) ^ n + (n : ℝ) + 2 * (n : ℝ) ^ 2) * B ^ 3
  have hK_nn : 0 ≤ K_err := by positivity
  refine ⟨h₀, K_err, hh₀_pos, hK_nn, fun T₁ T₂ h hh hT₁ hT₂ => ?_⟩
  have hBh2_le : B * h ^ 2 ≤ 1 / 4 := by
    have hsq : h ^ 2 ≤ h₀ ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg h) hh 2
      simpa [sq_abs] using this
    have hh₀_sq : h₀ ^ 2 = (4 * (B + 1))⁻¹ := by
      dsimp only [h₀]
      rw [inv_pow, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ B + 1)]; norm_num
    rw [hh₀_sq] at hsq
    have hB1 : 0 < 4 * (B + 1) := by linarith
    calc B * h ^ 2 ≤ B * (4 * (B + 1))⁻¹ := mul_le_mul_of_nonneg_left hsq hB_nn
      _ = B / (4 * (B + 1)) := by rw [div_eq_mul_inv]
      _ ≤ 1 / 4 := by rw [div_le_div_iff₀ hB1 (by norm_num)]; linarith
  let x : TensorIdx d → ℝ := fun idx => (T₁ idx - T₀ idx) * (T₂ idx - T₀ idx) / σ ^ 2
  have hx_bound : ∀ idx : TensorIdx d, |x idx| ≤ B * h ^ 2 := fun idx => by
    dsimp only [x, B]
    rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hσ)]
    have hmul : |T₁ idx - T₀ idx| * |T₂ idx - T₀ idx| ≤ (C * |h|) * (C * |h|) :=
      mul_le_mul (hT₁ idx) (hT₂ idx) (abs_nonneg _) (mul_nonneg hC (abs_nonneg h))
    have hsq : (C * |h|) * (C * |h|) = C ^ 2 * h ^ 2 := by rw [← sq_abs h]; ring
    rw [hsq] at hmul
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hmul (sq_nonneg σ)
  let u : ℝ := (dStar d : ℝ)⁻¹ * ∑ idx : TensorIdx d, (realExp (x idx) - 1)
  let u₁ : ℝ := (dStar d : ℝ)⁻¹ * ∑ idx : TensorIdx d, x idx
  let u₂ : ℝ := (dStar d : ℝ)⁻¹ * ∑ idx : TensorIdx d, x idx ^ 2 / 2
  have hgram_eq : gramKernel T₀ σ n T₁ T₂ = (1 + u) ^ n := by
    rw [gramKernel, expect_likelihoodRatio_mul n hσ T₀ T₁ T₂]
    congr 1
    simp only [u, x]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_tensorIdx_eq_dStar,
      nsmul_eq_mul, mul_one, mul_sub, inv_mul_cancel₀ hdStar_pos.ne']
    ring
  have havg_bound : ∀ (φ : TensorIdx d → ℝ) (M : ℝ), (∀ idx, |φ idx| ≤ M) →
      |(dStar d : ℝ)⁻¹ * ∑ idx : TensorIdx d, φ idx| ≤ M := fun φ M hM => by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hdStar_pos)]
    calc (dStar d : ℝ)⁻¹ * |∑ idx : TensorIdx d, φ idx|
        ≤ (dStar d : ℝ)⁻¹ * ∑ idx : TensorIdx d, |φ idx| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hdStar_pos.le)
      _ ≤ (dStar d : ℝ)⁻¹ * ∑ _idx : TensorIdx d, M :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun idx _ =>
            hM idx) (inv_nonneg.mpr hdStar_pos.le)
      _ = M := by
          rw [Finset.sum_const, Finset.card_univ, card_tensorIdx_eq_dStar, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hdStar_pos.ne', one_mul]
  have hu₁_b : |u₁| ≤ B * h ^ 2 := havg_bound x (B * h ^ 2) hx_bound
  have hu₂_b : |u₂| ≤ B ^ 2 * h ^ 4 / 2 := by
    refine havg_bound (fun idx => x idx ^ 2 / 2) (B ^ 2 * h ^ 4 / 2) fun idx => ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ x idx ^ 2 / 2)]
    have hsq : x idx ^ 2 ≤ (B * h ^ 2) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg (x idx)) (hx_bound idx) 2
      simpa [sq_abs] using this
    nlinarith only [hsq]
  have hru_b : |u - (u₁ + u₂)| ≤ B ^ 3 * |h| ^ 6 := by
    have hdiff : u - (u₁ + u₂) = (dStar d : ℝ)⁻¹ * ∑ idx : TensorIdx d,
        (realExp (x idx) - (1 + x idx + x idx ^ 2 / 2)) := by
      simp only [u, u₁, u₂, ← mul_add, ← mul_sub, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun idx _ => by ring
    rw [hdiff]
    refine havg_bound _ (B ^ 3 * |h| ^ 6) fun idx => ?_
    have h1 : |x idx| ≤ 1 := le_trans (hx_bound idx) (by linarith)
    calc |realExp (x idx) - (1 + x idx + x idx ^ 2 / 2)|
        ≤ |x idx| ^ 3 := realExp_taylor2_bound h1
      _ ≤ (B * h ^ 2) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (hx_bound idx) 3
      _ = B ^ 3 * |h| ^ 6 := by rw [← sq_abs h]; ring
  have hu_b : |u| ≤ 3 * B * h ^ 2 := by
    have htri := abs_add_le (u - (u₁ + u₂)) (u₁ + u₂)
    rw [sub_add_cancel] at htri
    have h12 := abs_add_le u₁ u₂
    have hh6_eq : |h| ^ 6 = (h ^ 2) ^ 3 := by rw [← sq_abs h]; ring
    have hBh_nn : 0 ≤ B * h ^ 2 := by positivity
    have hB2 : B ^ 2 * h ^ 4 ≤ B * h ^ 2 := by nlinarith only [hBh2_le, hBh_nn]
    have hB3 : B ^ 3 * |h| ^ 6 ≤ B * h ^ 2 := by
      rw [hh6_eq]
      have : B ^ 3 * (h ^ 2) ^ 3 = (B * h ^ 2) * (B * h ^ 2) * (B * h ^ 2) := by ring
      rw [this]; nlinarith only [hBh2_le, hBh_nn]
    linarith
  have hu_le1 : |u| ≤ 1 := by linarith
  have hu2_diff : |u ^ 2 - u₁ ^ 2| ≤ 4 * B ^ 3 * |h| ^ 6 := by
    have hfac : u ^ 2 - u₁ ^ 2 = (u - u₁) * (u + u₁) := by ring
    rw [hfac, abs_mul]
    have hsum_b : |u + u₁| ≤ 4 * B * h ^ 2 := le_trans (abs_add_le u u₁) (by linarith)
    have hsub_b : |u - u₁| ≤ B ^ 2 * h ^ 4 := by
      have hs : u - u₁ = (u - (u₁ + u₂)) + u₂ := by ring
      rw [hs]
      have htri := abs_add_le (u - (u₁ + u₂)) u₂
      have hh6_eq : |h| ^ 6 = (h ^ 2) ^ 3 := by rw [← sq_abs h]; ring
      have hBh_nn : 0 ≤ B * h ^ 2 := by positivity
      have hB3_le : B ^ 3 * |h| ^ 6 ≤ B ^ 2 * h ^ 4 / 2 := by
        rw [hh6_eq]
        have hfac3 : B ^ 3 * (h ^ 2) ^ 3 = (B * h ^ 2) * (B ^ 2 * h ^ 4) := by ring
        have hB2_nn : 0 ≤ B ^ 2 * h ^ 4 := by positivity
        rw [hfac3]; nlinarith only [hBh2_le, hBh_nn, hB2_nn]
      linarith
    have hmul := mul_le_mul hsub_b hsum_b (abs_nonneg _) (by positivity)
    have hrhs : B ^ 2 * h ^ 4 * (4 * B * h ^ 2) = 4 * B ^ 3 * |h| ^ 6 := by
      have h4 : h ^ 4 = (h ^ 2) ^ 2 := by ring
      rw [h4, ← sq_abs h]; ring
    linarith
  -- Compare algebraic target with 1 + n u₁ + n u₂ + (n(n-1)/2) u₁^2
  have htarget_eq :
      1 + ((n : ℝ) / (σ ^ 2 * (dStar d : ℝ))) * frobInner (T₁ - T₀) (T₂ - T₀)
        + ((n : ℝ) / (2 * σ ^ 4 * (dStar d : ℝ))) * ∑ idx : TensorIdx d,
          (T₁ idx - T₀ idx) ^ 2 * (T₂ idx - T₀ idx) ^ 2
        + ((n : ℝ) * ((n : ℝ) - 1) / (2 * σ ^ 4 * (dStar d : ℝ) ^ 2)) *
          (frobInner (T₁ - T₀) (T₂ - T₀)) ^ 2 =
      1 + (n : ℝ) * u₁ + (n : ℝ) * u₂ + ((n : ℝ) * ((n : ℝ) - 1) / 2) * u₁ ^ 2 := by
    have hu1_eq : u₁ = (σ ^ 2 * (dStar d : ℝ))⁻¹ * frobInner (T₁ - T₀) (T₂ - T₀) := by
      simp only [u₁, x, frobInner, Pi.sub_apply, div_eq_mul_inv, ← Finset.sum_mul]
      field_simp [hσ.ne', hdStar_pos.ne']
    have hu2_eq : u₂ = (2 * σ ^ 4 * (dStar d : ℝ))⁻¹ *
        ∑ idx : TensorIdx d, (T₁ idx - T₀ idx) ^ 2 * (T₂ idx - T₀ idx) ^ 2 := by
      simp only [u₂, x]
      have hsq : ∀ idx : TensorIdx d, ((T₁ idx - T₀ idx) * (T₂ idx - T₀ idx) / σ ^ 2) ^ 2 / 2 =
          ((T₁ idx - T₀ idx) ^ 2 * (T₂ idx - T₀ idx) ^ 2) * (2 * σ ^ 4)⁻¹ := fun idx => by
        field_simp [hσ.ne']
      simp_rw [hsq, ← Finset.sum_mul]
      field_simp [hσ.ne', hdStar_pos.ne']
    rw [hu1_eq, hu2_eq]
    field_simp [hσ.ne', hdStar_pos.ne']
  rw [hgram_eq, htarget_eq]
  have hpow_b := one_add_pow_taylor2 n hu_le1
  have hsplit : (1 + u) ^ n -
    (1 + (n : ℝ) * u₁ + (n : ℝ) * u₂ + ((n : ℝ) * ((n : ℝ) - 1) / 2) * u₁ ^ 2) =
      ((1 + u) ^ n - (1 + (n : ℝ) * u + ((n : ℝ) * ((n : ℝ) - 1) / 2) * u ^ 2)) +
      (n : ℝ) * (u - (u₁ + u₂)) + ((n : ℝ) * ((n : ℝ) - 1) / 2) * (u ^ 2 - u₁ ^ 2) := by ring
  rw [hsplit]
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn2_nn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    cases n with
    | zero => norm_num
    | succ k =>
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        nlinarith only [hk1]
  have htri : |((1 + u) ^ n - (1 + (n : ℝ) * u + ((n : ℝ) * ((n : ℝ) - 1) / 2) * u ^ 2)) +
      (n : ℝ) * (u - (u₁ + u₂)) + ((n : ℝ) * ((n : ℝ) - 1) / 2) * (u ^ 2 - u₁ ^ 2)| ≤
      |(1 + u) ^ n - (1 + (n : ℝ) * u + ((n : ℝ) * ((n : ℝ) - 1) / 2) * u ^ 2)| +
      (n : ℝ) * |u - (u₁ + u₂)| + ((n : ℝ) * ((n : ℝ) - 1) / 2) * |u ^ 2 - u₁ ^ 2| := by
    calc _ ≤ |((1 + u) ^ n - (1 + (n : ℝ) * u + ((n : ℝ) * ((n : ℝ) - 1) / 2) * u ^ 2)) +
            (n : ℝ) * (u - (u₁ + u₂))| + |((n : ℝ) * ((n : ℝ) - 1) / 2) * (u ^ 2 - u₁ ^ 2)| :=
              abs_add_le _ _
      _ ≤ |(1 + u) ^ n - (1 + (n : ℝ) * u + ((n : ℝ) * ((n : ℝ) - 1) / 2) * u ^ 2)| +
            |(n : ℝ) * (u - (u₁ + u₂))| + |((n : ℝ) * ((n : ℝ) - 1) / 2) * (u ^ 2 - u₁ ^ 2)| := by
          linarith [abs_add_le ((1 + u) ^ n -
            (1 + (n : ℝ) * u + ((n : ℝ) * ((n : ℝ) - 1) / 2) * u ^ 2)) ((n : ℝ) * (u - (u₁ + u₂)))]
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg hn_nn, abs_of_nonneg hn2_nn]
  have hu3_le : |u| ^ 3 ≤ 27 * B ^ 3 * |h| ^ 6 := by
    calc |u| ^ 3 ≤ (3 * B * h ^ 2) ^ 3 := pow_le_pow_left₀ (abs_nonneg u) hu_b 3
      _ = 27 * B ^ 3 * |h| ^ 6 := by rw [← sq_abs h]; ring
  have h1 : (3 : ℝ) ^ n * |u| ^ 3 ≤ (27 * (3 : ℝ) ^ n) * B ^ 3 * |h| ^ 6 := by
    have := mul_le_mul_of_nonneg_left hu3_le (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ n)
    linarith
  have h2 : (n : ℝ) * |u - (u₁ + u₂)| ≤ (n : ℝ) * B ^ 3 * |h| ^ 6 := by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hru_b hn_nn
  have h3 : ((n : ℝ) * ((n : ℝ) - 1) / 2) * |u ^ 2 - u₁ ^ 2| ≤
    (2 * (n : ℝ) ^ 2) * B ^ 3 * |h| ^ 6 := by
    have hle1 := mul_le_mul_of_nonneg_left hu2_diff hn2_nn
    have hcoef : ((n : ℝ) * ((n : ℝ) - 1) / 2) * 4 ≤ 2 * (n : ℝ) ^ 2 := by nlinarith only [hn_nn]
    have hB6_nn : 0 ≤ B ^ 3 * |h| ^ 6 := by positivity
    calc ((n : ℝ) * ((n : ℝ) - 1) / 2) * |u ^ 2 - u₁ ^ 2|
        ≤ ((n : ℝ) * ((n : ℝ) - 1) / 2) * (4 * B ^ 3 * |h| ^ 6) := hle1
      _ = (((n : ℝ) * ((n : ℝ) - 1) / 2) * 4) * (B ^ 3 * |h| ^ 6) := by ring
      _ ≤ (2 * (n : ℝ) ^ 2) * (B ^ 3 * |h| ^ 6) := mul_le_mul_of_nonneg_right hcoef hB6_nn
      _ = (2 * (n : ℝ) ^ 2) * B ^ 3 * |h| ^ 6 := by ring
  dsimp only [K_err]
  linarith

/-- Generic zero-sum weighted combination of likelihood ratios `∑ i, w i * L_{P i}`. -/
noncomputable def weightedLik {m : ℕ} {d : Fin m → ℕ} {n : ℕ} {ι : Type*} [Fintype ι]
    (T₀ : Tensor d) (σ : ℝ) (w : ι → ℝ) (P : ι → Tensor d) (z : Sample d n) : ℝ :=
  ∑ i : ι, w i * likelihoodRatio (P i) T₀ σ z

lemma weightedLik_isL2 {m : ℕ} {d : Fin m → ℕ} {n : ℕ} {ι : Type*} [Fintype ι]
    (T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ) (w : ι → ℝ) (P : ι → Tensor d) :
    IsL2 T₀ σ (weightedLik (n := n) T₀ σ w P) := by
  unfold weightedLik
  exact isL2_finset_sum hσ Finset.univ _ fun i _ =>
    isL2_smul hσ (w i) (likelihoodRatio_isL2 n (P i) T₀ hσ)

lemma expect_weightedLik_zero {m : ℕ} {d : Fin m → ℕ} {n : ℕ} {ι : Type*} [Fintype ι]
    (hd : ∀ j, 0 < d j) (T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ) (w : ι → ℝ) (P : ι → Tensor d)
    (hw : ∑ i : ι, w i = 0) :
    expect T₀ σ (weightedLik (n := n) T₀ σ w P) = 0 := by
  unfold weightedLik
  have hi := fun i : ι => isL2_isLebInt hσ (isL2_smul hσ (w i) (likelihoodRatio_isL2 n (P i) T₀ hσ))
  rw [expect_finset_sum T₀ σ Finset.univ (fun i z => w i * likelihoodRatio (P i) T₀ σ z) fun i _ =>
    hi i]
  have hterm : ∀ i : ι,
    expect T₀ σ (fun z : Sample d n => w i * likelihoodRatio (P i) T₀ σ z) = w i := fun i => by
    rw [expect_smul T₀ σ (w i) (f := likelihoodRatio (n := n) (P i) T₀ σ)
        (isL2_isLebInt hσ (likelihoodRatio_isL2 n (P i) T₀ hσ)),
      expect_likelihoodRatio_eq_one n hd (P i) T₀ hσ, mul_one]
  simp_rw [hterm, hw]

lemma cov_weightedLik_right {m : ℕ} {d : Fin m → ℕ} {n : ℕ} {ι : Type*} [Fintype ι]
    (hd : ∀ j, 0 < d j) (T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ)
    {g : Sample d n → ℝ} (hg : IsL2 T₀ σ g) (w : ι → ℝ) (P : ι → Tensor d)
    (hw : ∑ i : ι, w i = 0) :
    cov T₀ σ g (weightedLik (n := n) T₀ σ w P) = ∑ i : ι, w i * expect (P i) σ g := by
  rw [cov_eq_expect_mul_of_mean_zero T₀ hσ hg (weightedLik_isL2 T₀ hσ w P)
    (expect_weightedLik_zero hd T₀ hσ w P hw)]
  have hterm_int := fun i : ι =>
    isL2_isLebInt_mul hσ hg (isL2_smul hσ (w i) (likelihoodRatio_isL2 n (P i) T₀ hσ))
  have hterm_int2 := fun i : ι =>
    isL2_isLebInt_mul hσ hg (likelihoodRatio_isL2 n (P i) T₀ hσ)
  calc expect T₀ σ (fun z => g z * weightedLik T₀ σ w P z)
      = expect T₀ σ (fun z => ∑ i : ι, g z * (w i * likelihoodRatio (P i) T₀ σ z)) :=
        expect_congr T₀ σ fun z => by unfold weightedLik; rw [Finset.mul_sum]
    _ = ∑ i : ι, expect T₀ σ (fun z => g z * (w i * likelihoodRatio (P i) T₀ σ z)) :=
        expect_finset_sum T₀ σ Finset.univ
          (fun i z => g z * (w i * likelihoodRatio (P i) T₀ σ z)) fun i _ => hterm_int i
    _ = ∑ i : ι, w i * expect (P i) σ g := by
        refine Finset.sum_congr rfl fun i _ => ?_
        calc expect T₀ σ (fun z => g z * (w i * likelihoodRatio (P i) T₀ σ z))
            = expect T₀ σ (fun z => w i * (g z * likelihoodRatio (P i) T₀ σ z)) :=
              expect_congr T₀ σ fun z => by ring
          _ = w i * expect T₀ σ (fun z => g z * likelihoodRatio (P i) T₀ σ z) :=
              expect_smul T₀ σ (w i) (f :=
                fun z => g z * likelihoodRatio (P i) T₀ σ z) (hterm_int2 i)
          _ = w i * expect (P i) σ g := by rw [← expect_eq_expect_mul_likelihoodRatio (P i) T₀ hσ g]

lemma cov_weightedLik_weightedLik {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (hd : ∀ j, 0 < d j) (T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ)
    (w₁ : ι₁ → ℝ) (P₁ : ι₁ → Tensor d) (_hw₁ : ∑ i : ι₁, w₁ i = 0)
    (w₂ : ι₂ → ℝ) (P₂ : ι₂ → Tensor d) (hw₂ : ∑ j : ι₂, w₂ j = 0) :
    cov T₀ σ (weightedLik (n := n) T₀ σ w₁ P₁) (weightedLik (n := n) T₀ σ w₂ P₂) =
      ∑ i : ι₁, ∑ j : ι₂, w₁ i * w₂ j * gramKernel T₀ σ n (P₁ i) (P₂ j) := by
  rw [cov_weightedLik_right hd T₀ hσ (weightedLik_isL2 T₀ hσ w₁ P₁) w₂ P₂ hw₂]
  have hinner : ∀ j : ι₂,
      expect (P₂ j) σ (weightedLik (n := n) T₀ σ w₁ P₁) =
        ∑ i : ι₁, w₁ i * gramKernel T₀ σ n (P₁ i) (P₂ j) := by
    intro j
    rw [expect_eq_expect_mul_likelihoodRatio (P₂ j) T₀ hσ (weightedLik (n := n) T₀ σ w₁ P₁)]
    have hL2 := likelihoodRatio_isL2 n (P₂ j) T₀ hσ
    have hti := fun i : ι₁ =>
      isL2_isLebInt_mul hσ (isL2_smul hσ (w₁ i) (likelihoodRatio_isL2 n (P₁ i) T₀ hσ)) hL2
    have hti2 := fun i : ι₁ => isL2_isLebInt_mul hσ (likelihoodRatio_isL2 n (P₁ i) T₀ hσ) hL2
    calc expect T₀ σ (fun z => weightedLik T₀ σ w₁ P₁ z * likelihoodRatio (P₂ j) T₀ σ z)
        = expect T₀ σ (fun z =>
          ∑ i : ι₁, (w₁ i * likelihoodRatio (P₁ i) T₀ σ z) * likelihoodRatio (P₂ j) T₀ σ z) :=
          expect_congr T₀ σ fun z => by unfold weightedLik; rw [Finset.sum_mul]
      _ = ∑ i : ι₁,
        expect T₀ σ (fun z =>
        (w₁ i * likelihoodRatio (P₁ i) T₀ σ z) * likelihoodRatio (P₂ j) T₀ σ z) :=
          expect_finset_sum T₀ σ Finset.univ
            (fun i z =>
              (w₁ i * likelihoodRatio (P₁ i) T₀ σ z) * likelihoodRatio (P₂ j) T₀ σ z) fun i _ =>
              hti i
      _ = ∑ i : ι₁, w₁ i * gramKernel T₀ σ n (P₁ i) (P₂ j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          calc expect T₀ σ (fun z =>
            (w₁ i * likelihoodRatio (P₁ i) T₀ σ z) * likelihoodRatio (P₂ j) T₀ σ z)
              = expect T₀ σ (fun z =>
                w₁ i * (likelihoodRatio (P₁ i) T₀ σ z * likelihoodRatio (P₂ j) T₀ σ z)) :=
                expect_congr T₀ σ fun z => by ring
            _ = w₁ i * gramKernel T₀ σ n (P₁ i) (P₂ j) :=
                expect_smul T₀ σ (w₁ i)
                  (f := fun z =>
                    likelihoodRatio (P₁ i) T₀ σ z * likelihoodRatio (P₂ j) T₀ σ z) (hti2 i)
  simp_rw [hinner, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Leading polynomial approximation `Q₀(T₁, T₂)` of `gramKernel T₀ σ n T₁ T₂` up to `O(|h|^6)`. -/
noncomputable def gramPoly0 {m : ℕ} {d : Fin m → ℕ}
    (T₀ : Tensor d) (σ : ℝ) (n : ℕ) (T₁ T₂ : Tensor d) : ℝ :=
  1 + ((n : ℝ) / (σ ^ 2 * (dStar d : ℝ))) * frobInner (T₁ - T₀) (T₂ - T₀)
    + ((n : ℝ) / (2 * σ ^ 4 * (dStar d : ℝ))) * ∑ idx : TensorIdx d,
      (T₁ idx - T₀ idx) ^ 2 * (T₂ idx - T₀ idx) ^ 2
    + ((n : ℝ) * ((n : ℝ) - 1) / (2 * σ ^ 4 * (dStar d : ℝ) ^ 2)) *
      (frobInner (T₁ - T₀) (T₂ - T₀)) ^ 2

/-- Factorization of any zero-sum weighted double sum of `gramPoly0`. -/
lemma gramPoly0_double_sum_factor {m : ℕ} {d : Fin m → ℕ}
    (T₀ : Tensor d) (σ : ℝ) (n : ℕ)
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (w₁ : ι₁ → ℝ) (P₁ : ι₁ → Tensor d)
    (w₂ : ι₂ → ℝ) (P₂ : ι₂ → Tensor d) (hw₂ : ∑ j : ι₂, w₂ j = 0) :
    ∑ i : ι₁, ∑ j : ι₂, w₁ i * w₂ j * gramPoly0 T₀ σ n (P₁ i) (P₂ j) =
      ((n : ℝ) / (σ ^ 2 * (dStar d : ℝ))) *
        ∑ idx : TensorIdx d, (∑ i, w₁ i * (P₁ i idx - T₀ idx)) * (∑ j, w₂ j * (P₂ j idx - T₀ idx)) +
      ((n : ℝ) / (2 * σ ^ 4 * (dStar d : ℝ))) *
        ∑ idx : TensorIdx d,
          (∑ i, w₁ i * (P₁ i idx - T₀ idx) ^ 2) * (∑ j, w₂ j * (P₂ j idx - T₀ idx) ^ 2) +
      ((n : ℝ) * ((n : ℝ) - 1) / (2 * σ ^ 4 * (dStar d : ℝ) ^ 2)) *
        ∑ idx₁ : TensorIdx d, ∑ idx₂ : TensorIdx d,
          (∑ i, w₁ i * ((P₁ i idx₁ - T₀ idx₁) * (P₁ i idx₂ - T₀ idx₂))) *
          (∑ j, w₂ j * ((P₂ j idx₁ - T₀ idx₁) * (P₂ j idx₂ - T₀ idx₂))) := by
  have h0 : ∑ i : ι₁, ∑ j : ι₂, w₁ i * w₂ j * (1 : ℝ) = 0 := by
    simp_rw [mul_one, ← Finset.mul_sum, hw₂, mul_zero, Finset.sum_const_zero]
  have h1 : ∑ i : ι₁, ∑ j : ι₂, w₁ i * w₂ j * frobInner (P₁ i - T₀) (P₂ j - T₀) =
      ∑ idx : TensorIdx d, (∑ i, w₁ i * (P₁ i idx - T₀ idx)) * (∑ j, w₂ j * (P₂ j idx - T₀ idx)) :=
        by
    simp only [frobInner, Pi.sub_apply]
    calc ∑ i, ∑ j, w₁ i * w₂ j * ∑ idx, (P₁ i idx - T₀ idx) * (P₂ j idx - T₀ idx)
        = ∑ i, ∑ j, ∑ idx, (w₁ i * (P₁ i idx - T₀ idx)) * (w₂ j * (P₂ j idx - T₀ idx)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun idx _ => by ring
      _ = ∑ i, ∑ idx, ∑ j, (w₁ i * (P₁ i idx - T₀ idx)) * (w₂ j * (P₂ j idx - T₀ idx)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ idx, ∑ i, ∑ j, (w₁ i * (P₁ i idx - T₀ idx)) * (w₂ j * (P₂ j idx - T₀ idx)) :=
        Finset.sum_comm
      _ = ∑ idx, (∑ i, w₁ i * (P₁ i idx - T₀ idx)) * (∑ j, w₂ j * (P₂ j idx - T₀ idx)) := by
          refine Finset.sum_congr rfl fun idx _ => ?_
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have h2 : ∑ i : ι₁, ∑ j : ι₂, w₁ i * w₂ j *
        ∑ idx : TensorIdx d, (P₁ i idx - T₀ idx) ^ 2 * (P₂ j idx - T₀ idx) ^ 2 =
      ∑ idx : TensorIdx d,
        (∑ i, w₁ i * (P₁ i idx - T₀ idx) ^ 2) * (∑ j, w₂ j * (P₂ j idx - T₀ idx) ^ 2) := by
    calc ∑ i, ∑ j, w₁ i * w₂ j * ∑ idx, (P₁ i idx - T₀ idx) ^ 2 * (P₂ j idx - T₀ idx) ^ 2
        = ∑ i, ∑ j, ∑ idx, (w₁ i * (P₁ i idx - T₀ idx) ^ 2) * (w₂ j * (P₂ j idx - T₀ idx) ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun idx _ => by ring
      _ = ∑ i, ∑ idx, ∑ j, (w₁ i * (P₁ i idx - T₀ idx) ^ 2) * (w₂ j * (P₂ j idx - T₀ idx) ^ 2) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ idx, ∑ i, ∑ j, (w₁ i * (P₁ i idx - T₀ idx) ^ 2) * (w₂ j * (P₂ j idx - T₀ idx) ^ 2) :=
        Finset.sum_comm
      _ = ∑ idx, (∑ i, w₁ i * (P₁ i idx - T₀ idx) ^ 2) * (∑ j, w₂ j * (P₂ j idx - T₀ idx) ^ 2) := by
          refine Finset.sum_congr rfl fun idx _ => ?_
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have h3 : ∑ i : ι₁, ∑ j : ι₂, w₁ i * w₂ j * (frobInner (P₁ i - T₀) (P₂ j - T₀)) ^ 2 =
      ∑ idx₁ : TensorIdx d, ∑ idx₂ : TensorIdx d,
        (∑ i, w₁ i * ((P₁ i idx₁ - T₀ idx₁) * (P₁ i idx₂ - T₀ idx₂))) *
        (∑ j, w₂ j * ((P₂ j idx₁ - T₀ idx₁) * (P₂ j idx₂ - T₀ idx₂))) := by
    have hsq : ∀ (i : ι₁) (j : ι₂), (frobInner (P₁ i - T₀) (P₂ j - T₀)) ^ 2 =
        ∑ idx₁ : TensorIdx d, ∑ idx₂ : TensorIdx d,
          ((P₁ i idx₁ - T₀ idx₁) * (P₁ i idx₂ - T₀ idx₂)) *
          ((P₂ j idx₁ - T₀ idx₁) * (P₂ j idx₂ - T₀ idx₂)) := fun i j => by
      rw [sq, frobInner, Finset.sum_mul]
      refine Finset.sum_congr rfl fun idx₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx₂ _ => by simp only [Pi.sub_apply]; ring
    simp_rw [hsq]
    calc ∑ i, ∑ j, w₁ i * w₂ j * ∑ idx₁, ∑ idx₂,
            ((P₁ i idx₁ - T₀ idx₁) * (P₁ i idx₂ - T₀ idx₂)) *
              ((P₂ j idx₁ - T₀ idx₁) * (P₂ j idx₂ - T₀ idx₂))
        = ∑ i, ∑ j, ∑ idx₁, ∑ idx₂,
            (w₁ i * ((P₁ i idx₁ - T₀ idx₁) * (P₁ i idx₂ - T₀ idx₂))) *
            (w₂ j * ((P₂ j idx₁ - T₀ idx₁) * (P₂ j idx₂ - T₀ idx₂))) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun idx₁ _ => Finset.sum_congr rfl fun idx₂ _ => by ring
      _ = ∑ i, ∑ idx₁, ∑ j, ∑ idx₂,
            (w₁ i * ((P₁ i idx₁ - T₀ idx₁) * (P₁ i idx₂ - T₀ idx₂))) *
            (w₂ j * ((P₂ j idx₁ - T₀ idx₁) * (P₂ j idx₂ - T₀ idx₂))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ idx₁, ∑ i, ∑ j, ∑ idx₂,
            (w₁ i * ((P₁ i idx₁ - T₀ idx₁) * (P₁ i idx₂ - T₀ idx₂))) *
            (w₂ j * ((P₂ j idx₁ - T₀ idx₁) * (P₂ j idx₂ - T₀ idx₂))) := Finset.sum_comm
      _ = ∑ idx₁, ∑ i, ∑ idx₂, ∑ j,
            (w₁ i * ((P₁ i idx₁ - T₀ idx₁) * (P₁ i idx₂ - T₀ idx₂))) *
            (w₂ j * ((P₂ j idx₁ - T₀ idx₁) * (P₂ j idx₂ - T₀ idx₂))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ idx₁, ∑ idx₂, ∑ i, ∑ j,
            (w₁ i * ((P₁ i idx₁ - T₀ idx₁) * (P₁ i idx₂ - T₀ idx₂))) *
            (w₂ j * ((P₂ j idx₁ - T₀ idx₁) * (P₂ j idx₂ - T₀ idx₂))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun idx₁ _ => Finset.sum_congr rfl fun idx₂ _ => ?_
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hexp : ∀ i j, w₁ i * w₂ j * gramPoly0 T₀ σ n (P₁ i) (P₂ j) =
      w₁ i * w₂ j * 1 +
      ((n : ℝ) / (σ ^ 2 * (dStar d : ℝ))) * (w₁ i * w₂ j * frobInner (P₁ i - T₀) (P₂ j - T₀)) +
      ((n : ℝ) / (2 * σ ^ 4 * (dStar d : ℝ))) *
        (w₁ i * w₂ j * ∑ idx : TensorIdx d, (P₁ i idx - T₀ idx) ^ 2 * (P₂ j idx - T₀ idx) ^ 2) +
      ((n : ℝ) * ((n : ℝ) - 1) / (2 * σ ^ 4 * (dStar d : ℝ) ^ 2)) *
        (w₁ i * w₂ j * (frobInner (P₁ i - T₀) (P₂ j - T₀)) ^ 2) := fun i j => by
    unfold gramPoly0; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h0, zero_add, h1, h2, h3]

/-- Unified displacement bound and parity-component limits from a tensor-valued `HasParityJet`. -/
lemma parityJet_disp_and_limits {m : ℕ} {d : Fin m → ℕ}
    (T₀ V W II : Tensor d) (S : ℝ → ℝ → Tensor d)
    (hS : ∀ idx : TensorIdx d,
      HasParityJet (fun s t => S s t idx) (T₀ idx) (V idx) (W idx) (II idx)) :
    (∃ C ≥ 0, ∀ (h : ℝ), |h| ≤ 1 → ∀ (b₁ b₂ : Bool) (idx : TensorIdx d),
      |S (bSgn b₁ * h) (bSgn b₂ * h) idx - T₀ idx| ≤ C * |h|) ∧
    (∀ idx : TensorIdx d,
      Tendsto (fun h : ℝ => p00 (fun s t => S s t idx) h - T₀ idx) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ idx : TensorIdx d,
      Tendsto (fun h : ℝ => (p00 (fun s t => S s t idx) h - T₀ idx) / h) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ idx : TensorIdx d,
      Tendsto (fun h : ℝ => p10 (fun s t => S s t idx) h / h) (𝓝[>] 0) (𝓝 (V idx))) ∧
    (∀ idx : TensorIdx d,
      Tendsto (fun h : ℝ => p01 (fun s t => S s t idx) h / h) (𝓝[>] 0) (𝓝 (W idx))) ∧
    (∀ idx : TensorIdx d,
      Tendsto (fun h : ℝ => p11 (fun s t => S s t idx) h / h ^ 2) (𝓝[>] 0) (𝓝 (II idx))) := by
  choose M hM_nn hM_b using hS
  have hid_lim : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  let Mmax : ℝ := ∑ idx : TensorIdx d, (M idx + |V idx| + |W idx| + |II idx|)
  have hMmax_nn : 0 ≤ Mmax := Finset.sum_nonneg fun idx _ => by
    have := hM_nn idx; positivity
  have hM_le : ∀ idx, M idx ≤ Mmax := fun idx =>
    Finset.single_le_sum (f := fun i => M i + |V i| + |W i| + |II i|)
      (fun i _ => by have := hM_nn i; positivity) (Finset.mem_univ idx) |>
      fun h => by linarith [abs_nonneg (V idx), abs_nonneg (W idx), abs_nonneg (II idx)]
  have hV_le : ∀ idx, |V idx| ≤ Mmax := fun idx =>
    Finset.single_le_sum (f := fun i => M i + |V i| + |W i| + |II i|)
      (fun i _ => by have := hM_nn i; positivity) (Finset.mem_univ idx) |>
      fun h => by have := hM_nn idx; linarith [abs_nonneg (W idx), abs_nonneg (II idx)]
  have hW_le : ∀ idx, |W idx| ≤ Mmax := fun idx =>
    Finset.single_le_sum (f := fun i => M i + |V i| + |W i| + |II i|)
      (fun i _ => by have := hM_nn i; positivity) (Finset.mem_univ idx) |>
      fun h => by have := hM_nn idx; linarith [abs_nonneg (V idx), abs_nonneg (II idx)]
  have hII_le : ∀ idx, |II idx| ≤ Mmax := fun idx =>
    Finset.single_le_sum (f := fun i => M i + |V i| + |W i| + |II i|)
      (fun i _ => by have := hM_nn i; positivity) (Finset.mem_univ idx) |>
      fun h => by have := hM_nn idx; linarith [abs_nonneg (V idx), abs_nonneg (W idx)]
  refine ⟨⟨7 * Mmax, by linarith, fun h hh b₁ b₂ idx => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have hr := parity_reconstruct (fun s t => S s t idx) h b₁ b₂
    rcases hM_b idx h hh with ⟨h00, h10, h01, h11⟩
    have hsplit : S (bSgn b₁ * h) (bSgn b₂ * h) idx - T₀ idx =
        (p00 (fun s t => S s t idx) h - T₀ idx) + bSgn b₁ * p10 (fun s t => S s t idx) h +
        bSgn b₂ * p01 (fun s t => S s t idx) h +
          (bSgn b₁ * bSgn b₂) * p11 (fun s t => S s t idx) h := by
      linarith
    rw [hsplit]
    have hs1 : |bSgn b₁| = 1 := by cases b₁ <;> simp [bSgn]
    have hs2 : |bSgn b₂| = 1 := by cases b₂ <;> simp [bSgn]
    have hh_nn : 0 ≤ |h| := abs_nonneg h
    have hh2_le : h ^ 2 ≤ |h| := by rw [← sq_abs h]; nlinarith only [hh, hh_nn]
    have hh3_le : |h| ^ 3 ≤ |h| := by nlinarith only [hh, hh_nn, sq_nonneg |h|]
    have hh4_le : h ^ 4 ≤ |h| := by
      have h4 : h ^ 4 = (h ^ 2) ^ 2 := by ring
      have hsq_le : |h| ^ 2 ≤ |h| := by nlinarith only [hh, hh_nn]
      rw [h4, ← sq_abs h]
      calc (|h| ^ 2) ^ 2 ≤ |h| ^ 2 := by nlinarith only [hsq_le, hh, hh_nn, sq_nonneg |h|]
        _ ≤ |h| := hsq_le
    have hb00 : |p00 (fun s t => S s t idx) h - T₀ idx| ≤ Mmax * |h| :=
      le_trans h00 (mul_le_mul (hM_le idx) hh2_le (sq_nonneg h) hMmax_nn)
    have hb10 : |p10 (fun s t => S s t idx) h| ≤ 2 * Mmax * |h| := by
      have ht := abs_add_le (p10 (fun s t => S s t idx) h - h * V idx) (h * V idx)
      rw [sub_add_cancel, abs_mul] at ht
      have h1 : M idx * |h| ^ 3 ≤ Mmax * |h| :=
        mul_le_mul (hM_le idx) hh3_le (pow_nonneg hh_nn 3) hMmax_nn
      have h2 : |h| * |V idx| ≤ Mmax * |h| := by nlinarith only [hV_le idx, hh_nn]
      linarith
    have hb01 : |p01 (fun s t => S s t idx) h| ≤ 2 * Mmax * |h| := by
      have ht := abs_add_le (p01 (fun s t => S s t idx) h - h * W idx) (h * W idx)
      rw [sub_add_cancel, abs_mul] at ht
      have h1 : M idx * |h| ^ 3 ≤ Mmax * |h| :=
        mul_le_mul (hM_le idx) hh3_le (pow_nonneg hh_nn 3) hMmax_nn
      have h2 : |h| * |W idx| ≤ Mmax * |h| := by nlinarith only [hW_le idx, hh_nn]
      linarith
    have hb11 : |p11 (fun s t => S s t idx) h| ≤ 2 * Mmax * |h| := by
      have ht := abs_add_le (p11 (fun s t => S s t idx) h - h ^ 2 * II idx) (h ^ 2 * II idx)
      rw [sub_add_cancel, abs_mul, abs_of_nonneg (sq_nonneg h)] at ht
      have h1 : M idx * h ^ 4 ≤ Mmax * |h| := mul_le_mul (hM_le idx) hh4_le (by positivity) hMmax_nn
      have h2 : h ^ 2 * |II idx| ≤ Mmax * |h| :=
        mul_le_mul hh2_le (hII_le idx) (abs_nonneg _) hh_nn |> fun hx => by linarith
      linarith
    have htri :=
      abs_add_le ((p00 (fun s t => S s t idx) h - T₀ idx) + bSgn b₁ * p10 (fun s t => S s t idx) h +
        bSgn b₂ * p01 (fun s t => S s t idx) h) ((bSgn b₁ * bSgn b₂) * p11 (fun s t => S s t idx) h)
    have htri2 :=
      abs_add_le ((p00 (fun s t => S s t idx) h - T₀ idx) + bSgn b₁ * p10 (fun s t => S s t idx) h)
        (bSgn b₂ * p01 (fun s t => S s t idx) h)
    have htri3 :=
      abs_add_le (p00 (fun s t => S s t idx) h - T₀ idx) (bSgn b₁ * p10 (fun s t => S s t idx) h)
    rw [abs_mul, abs_mul, hs1, hs2, one_mul, one_mul] at htri
    rw [abs_mul, hs2, one_mul] at htri2
    rw [abs_mul, hs1, one_mul] at htri3
    linarith
  · intro idx
    have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), ‖p00 (fun s t => S s t idx) h - T₀ idx‖ ≤ M idx * h ^ 2 := by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with h hh
      rw [Real.norm_eq_abs]
      exact (hM_b idx h (by rw [abs_of_pos hh.1]; exact hh.2.le)).1
    exact squeeze_zero_norm' hev (by simpa using (hid_lim.pow 2).const_mul (M idx))
  · intro idx
    have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), ‖(p00 (fun s t => S s t idx) h - T₀ idx) / h‖ ≤ M idx * h := by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with h hh
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hh.1, div_le_iff₀ hh.1]
      have h00 := (hM_b idx h (by rw [abs_of_pos hh.1]; exact hh.2.le)).1
      linarith [show M idx * h * h = M idx * h ^ 2 by ring]
    exact squeeze_zero_norm' hev (by simpa using hid_lim.const_mul (M idx))
  · intro idx
    have hrem :
      Tendsto (fun h : ℝ => (p10 (fun s t => S s t idx) h - h * V idx) / h) (𝓝[>] 0) (𝓝 0) := by
      have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        ‖(p10 (fun s t => S s t idx) h - h * V idx) / h‖ ≤ M idx * h ^ 2 := by
        filter_upwards [Ioo_mem_nhdsGT one_pos] with h hh
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hh.1, div_le_iff₀ hh.1]
        have h10 := (hM_b idx h (by rw [abs_of_pos hh.1]; exact hh.2.le)).2.1
        rw [abs_of_pos hh.1] at h10
        linarith [show M idx * h ^ 2 * h = M idx * h ^ 3 by ring]
      exact squeeze_zero_norm' hev (by simpa using (hid_lim.pow 2).const_mul (M idx))
    have hadd := (tendsto_const_nhds (x := V idx)).add hrem
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    field_simp [hh.ne']; ring
  · intro idx
    have hrem :
      Tendsto (fun h : ℝ => (p01 (fun s t => S s t idx) h - h * W idx) / h) (𝓝[>] 0) (𝓝 0) := by
      have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        ‖(p01 (fun s t => S s t idx) h - h * W idx) / h‖ ≤ M idx * h ^ 2 := by
        filter_upwards [Ioo_mem_nhdsGT one_pos] with h hh
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hh.1, div_le_iff₀ hh.1]
        have h01 := (hM_b idx h (by rw [abs_of_pos hh.1]; exact hh.2.le)).2.2.1
        rw [abs_of_pos hh.1] at h01
        linarith [show M idx * h ^ 2 * h = M idx * h ^ 3 by ring]
      exact squeeze_zero_norm' hev (by simpa using (hid_lim.pow 2).const_mul (M idx))
    have hadd := (tendsto_const_nhds (x := W idx)).add hrem
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    field_simp [hh.ne']; ring
  · intro idx
    have hrem :
      Tendsto (fun h : ℝ =>
      (p11 (fun s t => S s t idx) h - h ^ 2 * II idx) / h ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        ‖(p11 (fun s t => S s t idx) h - h ^ 2 * II idx) / h ^ 2‖ ≤ M idx * h ^ 2 := by
        filter_upwards [Ioo_mem_nhdsGT one_pos] with h hh
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hh.1),
          div_le_iff₀ (sq_pos_of_pos hh.1)]
        have h11 := (hM_b idx h (by rw [abs_of_pos hh.1]; exact hh.2.le)).2.2.2
        linarith [show M idx * h ^ 2 * h ^ 2 = M idx * h ^ 4 by ring]
      exact squeeze_zero_norm' hev (by simpa using (hid_lim.pow 2).const_mul (M idx))
    have hadd := (tendsto_const_nhds (x := II idx)).add hrem
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    field_simp [hh.ne']; ring

/-- Exact `var(A_h)` limit along the symmetric curve perturbation `η(±h)`. -/
lemma bhattacharyya_varA_limit {m : ℕ} {d : Fin m → ℕ}
    (hd : ∀ j, 0 < d j) (T₀ Z : Tensor d) (n : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (η : ℝ → Tensor d)
    (hη_jet : ∀ idx : TensorIdx d, HasParityJet (fun s _ => η s idx) (T₀ idx) (Z idx) 0 0) :
    Tendsto (fun h : ℝ => var T₀ σ (weightedLik (n := n) T₀ σ (fun a : Bool => bSgn a / (2 * h))
      (fun a : Bool => η (bSgn a * h)))) (𝓝[>] 0)
      (𝓝 (((n : ℝ) / (σ ^ 2 * (dStar d : ℝ))) * frobNormSq Z)) := by
  obtain ⟨⟨C, hC_nn, hdisp⟩, _, hη_p00_lim, hη_p10_lim, _, _⟩ :=
    parityJet_disp_and_limits T₀ Z 0 0 (fun s _ => η s) hη_jet
  obtain ⟨h₀, K_err, hh₀_pos, _, hgram_err⟩ := gramKernel_taylor2 hd T₀ hσ n hC_nn
  have hid_lim : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  let wA : ℝ → Bool → ℝ := fun h a => bSgn a / (2 * h)
  let PA : ℝ → Bool → Tensor d := fun h a => η (bSgn a * h)
  have hwA_sum : ∀ h : ℝ, ∑ a : Bool, wA h a = 0 := fun h => by simp [wA, bSgn]; ring
  have havgA_lin : ∀ (h : ℝ) (idx : TensorIdx d),
      ∑ a : Bool, wA h a * (PA h a idx - T₀ idx) = p10 (fun s _ => η s idx) h / h := fun h idx => by
    simp only [wA, PA, bSgn, p10, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_mul,
      neg_one_mul]; ring
  have havgA_prod : ∀ (h : ℝ) (idx₁ idx₂ : TensorIdx d),
      ∑ a : Bool, wA h a * ((PA h a idx₁ - T₀ idx₁) * (PA h a idx₂ - T₀ idx₂)) =
        ((p00 (fun s _ => η s idx₁) h - T₀ idx₁) * (p10 (fun s _ => η s idx₂) h) +
         (p10 (fun s _ => η s idx₁) h) * (p00 (fun s _ => η s idx₂) h - T₀ idx₂)) / h :=
           fun h idx₁ idx₂ => by
    simp only [wA, PA, bSgn, p00, p10, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_mul,
      neg_one_mul]; ring
  have havgA_prod_lim : ∀ idx₁ idx₂ : TensorIdx d,
      Tendsto (fun h : ℝ =>
        ∑ a : Bool, wA h a * ((PA h a idx₁ - T₀ idx₁) * (PA h a idx₂ - T₀ idx₂)))
        (𝓝[>] 0) (𝓝 0) := fun idx₁ idx₂ => by
    have h1 := (hη_p00_lim idx₁).mul (hid_lim.mul (hη_p10_lim idx₂))
    have h2 := (hid_lim.mul (hη_p10_lim idx₁)).mul (hη_p00_lim idx₂)
    have hsum := h1.add h2
    simp only [zero_mul, mul_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [havgA_prod h idx₁ idx₂]; field_simp [hh.ne']
  have hQ_lim : Tendsto (fun h : ℝ => ∑ a₁ : Bool, ∑ a₂ : Bool,
      wA h a₁ * wA h a₂ * gramPoly0 T₀ σ n (PA h a₁) (PA h a₂))
      (𝓝[>] 0) (𝓝 (((n : ℝ) / (σ ^ 2 * (dStar d : ℝ))) * frobNormSq Z)) := by
    have h1 : Tendsto (fun h : ℝ => ∑ idx : TensorIdx d,
        (∑ a, wA h a * (PA h a idx - T₀ idx)) * (∑ a, wA h a * (PA h a idx - T₀ idx)))
        (𝓝[>] 0) (𝓝 (frobNormSq Z)) := by
      have hs := tendsto_finsetSum Finset.univ fun idx _ => (hη_p10_lim idx).mul (hη_p10_lim idx)
      rw [frobNormSq, frobInner]
      exact hs.congr fun h => Finset.sum_congr rfl fun idx _ => by rw [havgA_lin h idx]
    have h2 : Tendsto (fun h : ℝ => ∑ idx : TensorIdx d,
        (∑ a, wA h a * (PA h a idx - T₀ idx) ^ 2) * (∑ a, wA h a * (PA h a idx - T₀ idx) ^ 2))
        (𝓝[>] 0) (𝓝 0) := by
      have hs :=
        tendsto_finsetSum Finset.univ fun idx _ =>
        (havgA_prod_lim idx idx).mul (havgA_prod_lim idx idx)
      simp only [mul_zero, Finset.sum_const_zero] at hs
      exact hs.congr fun h => Finset.sum_congr rfl fun idx _ => by simp_rw [sq]
    have h3 : Tendsto (fun h : ℝ => ∑ idx₁ : TensorIdx d, ∑ idx₂ : TensorIdx d,
        (∑ a, wA h a * ((PA h a idx₁ - T₀ idx₁) * (PA h a idx₂ - T₀ idx₂))) *
        (∑ a, wA h a * ((PA h a idx₁ - T₀ idx₁) * (PA h a idx₂ - T₀ idx₂))))
        (𝓝[>] 0) (𝓝 0) := by
      have hs := tendsto_finsetSum Finset.univ fun idx₁ _ =>
        tendsto_finsetSum Finset.univ fun idx₂ _ =>
          (havgA_prod_lim idx₁ idx₂).mul (havgA_prod_lim idx₁ idx₂)
      simp only [mul_zero, Finset.sum_const_zero] at hs
      exact hs
    have hcomb := ((h1.const_mul ((n : ℝ) / (σ ^ 2 * (dStar d : ℝ)))).add
      (h2.const_mul ((n : ℝ) / (2 * σ ^ 4 * (dStar d : ℝ))))).add
      (h3.const_mul ((n : ℝ) * ((n : ℝ) - 1) / (2 * σ ^ 4 * (dStar d : ℝ) ^ 2)))
    simp only [mul_zero, add_zero] at hcomb
    exact hcomb.congr fun h =>
      (gramPoly0_double_sum_factor T₀ σ n (wA h) (PA h) (wA h) (PA h) (hwA_sum h)).symm
  have hrem : Tendsto (fun h : ℝ => var T₀ σ (weightedLik (n := n) T₀ σ (wA h) (PA h)) -
      ∑ a₁ : Bool, ∑ a₂ : Bool,
        wA h a₁ * wA h a₂ * gramPoly0 T₀ σ n (PA h a₁) (PA h a₂)) (𝓝[>] 0) (𝓝 0) := by
    have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        ‖var T₀ σ (weightedLik (n := n) T₀ σ (wA h) (PA h)) -
          ∑ a₁ : Bool, ∑ a₂ : Bool,
            wA h a₁ * wA h a₂ * gramPoly0 T₀ σ n (PA h a₁) (PA h a₂)‖ ≤ K_err * h ^ 4 := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos hh₀_pos)] with h hh
      have hh1 : |h| ≤ 1 := by rw [abs_of_pos hh.1]; exact le_trans hh.2.le (min_le_left _ _)
      have hh0 : |h| ≤ h₀ := by rw [abs_of_pos hh.1]; exact le_trans hh.2.le (min_le_right _ _)
      have hvar_eq : var T₀ σ (weightedLik (n := n) T₀ σ (wA h) (PA h)) =
          cov T₀ σ (weightedLik (n := n) T₀ σ (wA h) (PA h)) (weightedLik (n :=
            n) T₀ σ (wA h) (PA h)) := by
        unfold var cov; refine expect_congr T₀ σ fun z => sq _
      rw [hvar_eq,
        cov_weightedLik_weightedLik hd T₀ hσ (wA h) (PA h) (hwA_sum h) (wA h) (PA h) (hwA_sum h)]
      rw [Real.norm_eq_abs, ← Finset.sum_sub_distrib]
      calc |∑ a₁ : Bool, (∑ a₂ : Bool, wA h a₁ * wA h a₂ * gramKernel T₀ σ n (PA h a₁) (PA h a₂) -
              ∑ a₂ : Bool, wA h a₁ * wA h a₂ * gramPoly0 T₀ σ n (PA h a₁) (PA h a₂))|
          ≤ ∑ a₁ : Bool, ∑ a₂ : Bool, |wA h a₁| * |wA h a₂| *
              |gramKernel T₀ σ n (PA h a₁) (PA h a₂) - gramPoly0 T₀ σ n (PA h a₁) (PA h a₂)| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a₁ _ => ?_)
            rw [← Finset.sum_sub_distrib]
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a₂ _ => ?_)
            rw [← mul_sub, abs_mul, abs_mul]
        _ ≤ ∑ a₁ : Bool, ∑ a₂ : Bool, (1 / (2 * h)) * (1 / (2 * h)) * (K_err * |h| ^ 6) := by
            refine Finset.sum_le_sum fun a₁ _ => Finset.sum_le_sum fun a₂ _ => ?_
            have hw1 : |wA h a₁| = 1 / (2 * h) := by
              simp only [wA, abs_div, show |bSgn a₁| = 1 by cases a₁ <;> simp [bSgn],
                abs_of_pos (mul_pos two_pos hh.1)]
            have hw2 : |wA h a₂| = 1 / (2 * h) := by
              simp only [wA, abs_div, show |bSgn a₂| = 1 by cases a₂ <;> simp [bSgn],
                abs_of_pos (mul_pos two_pos hh.1)]
            rw [hw1, hw2]
            have hh_pos : 0 < h := hh.1
            exact mul_le_mul_of_nonneg_left
              (hgram_err (PA h a₁) (PA h a₂) h hh0 (hdisp h hh1 a₁ true) (hdisp h hh1 a₂ true))
                (by positivity)
        _ = K_err * h ^ 4 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul,
              abs_of_pos hh.1]
            field_simp [hh.1.ne']; ring
    exact squeeze_zero_norm' hev (by simpa using (hid_lim.pow 4).const_mul K_err)
  have htot := hQ_lim.add hrem
  rw [add_zero] at htot
  exact htot.congr fun h => add_sub_cancel _ _


end IntrinsicCRLB
end SolveAll.TuckerManifoldIntrinsicCRLB

end

end Papers.tucker_crlb
