module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Complete Unconditional Resolution of Marcus's Block-Permanent Conjecture at
Order Six via a Three-Channel Multi-Bend Walled-Brauer Decomposition and Exact Rational LDL^T
Certificates",
Hexagon 2612.01617v1 (2026), https://hexagonmath.org/2612.01617v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/marcus-m6k2-all-rank-lean/tree/a6dce2be715c915219d20857f9a04a78dfa0332c
-/

public import Papers.marcus_m6k2_all_rank.Definitions
public import Papers.marcus_m6k2_all_rank.TransferCorePart2
public import Papers.marcus_m6k2_all_rank.TransferBatches.CoverAll202410Part2


/-!
# ThreeChannelTransfer
-/
namespace Papers.marcus_m6k2_all_rank

@[expose] public section

/-
# Exact 3-Channel Multi-Bend Complex Gram Transfer Identity for Marcus (m = 6, k = 2)

This module proves unconditionally (zero `sorry`, zero `native_decide`, standard axioms only):
1. Complex six-packet tensor expansion `permForm_sixPacket_eq`, `(S_2)^6`-bi-invariant summation
   `sum_biinvariant_permForm_sixPacket`, and `permanent_sub_blockPerm6x2_eq_sum_split`:
   `per(Xᴴ * X) - per(blockPerm6x2 (Xᴴ * X)) = ∑ σ : Perm (Fin 12), splitInd (M(σ)) * ⟨F^{⊗ 6}, σ
   F^{⊗ 6}⟩`.
2. Unified parametric `(A + B*)` bent sesquilinear form `bentChannelForm` for all three splits
   `(A, B) ∈ {(5, 1), (4, 2), (3, 3)}`, proving Hermiticity (`bentChannelForm_hermitian`),
   exact `S_A × S_B` invariance (`bentChannelForm_actAB`), and exact symmetrizer absorption
   (`bentChannelForm_symAB`) onto `Sym^A(Sym² V) ⊗ Sym^B(Sym² S)*`.
3. Master exact 3-channel complex Gram transfer identities for ANY `X : Matrix (Fin 12) (Fin 12) ℂ`
   (all ranks `1..12`), expressing `1,200,000 * 720 * (per A - per G)` over all `41 = 6 + 15 + 20`
   bent packet subsets (`transfer_identity_72M`, `transfer_identity_864M`,
   `transfer_identity_864M_S6`).
-/


open scoped BigOperators Matrix
open Equiv Finset Matrix

namespace Marcus62

/-! ## Section 1: Six-Packet Tensor Expansion & `per(A) - per(blockPerm6x2 A)` -/

/-- The 6-packet tensor `F_0 ⊗ ⋯ ⊗ F_5 ∈ (ℂ^{12})^{⊗ 12}`. -/
noncomputable def sixPacket (X : Matrix (Fin 12) (Fin 12) ℂ) : (Fin 12 → Fin 12) → ℂ :=
  fun f => ∏ a : Fin 6, quadPacket X a (f (blockIdx (a, 0)), f (blockIdx (a, 1)))

/-- Permute the 6 blocks of columns of `X` by `π ∈ Perm (Fin 6)`. -/
def permuteBlockCols (X : Matrix (Fin 12) (Fin 12) ℂ) (π : Perm (Fin 6)) : Matrix (Fin 12)
  (Fin 12) ℂ :=
  fun r i => X r (liftBlockPerm π i)

/-- Unbent permutation inner product `⟨Ψ, σ Φ⟩` on `(ℂ^d)^{⊗ 12}`. -/
def permForm {d : ℕ} (σ : Perm (Fin 12)) (Ψ Φ : (Fin 12 → Fin d) → ℂ) : ℂ :=
  ∑ f : Fin 12 → Fin d, star (Ψ f) * Φ (f ∘ σ)

/-- Expansion of `sixPacket X` as the `(S_2)^6`-symmetrization of the 12-atom product. -/
lemma sixPacket_eq_sum_local (X : Matrix (Fin 12) (Fin 12) ℂ) (f : Fin 12 → Fin 12) :
    sixPacket X f =
      ((1 : ℂ) / 64) * ∑ τ : Fin 6 → Perm (Fin 2), ∏ i : Fin 12, X (f i) (blockLocalPerm τ i) := by
  unfold sixPacket
  have hpair : ∀ a : Fin 6,
      quadPacket X a (f (blockIdx (a, 0)), f (blockIdx (a, 1))) =
        ((1 : ℂ) / 2) * ∑ τa : Perm (Fin 2),
          ∏ p : Fin 2, X (f (blockIdx (a, p))) (blockIdx (a, τa p)) := by
    intro a
    have huniv : (Finset.univ : Finset (Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    rw [huniv, Finset.sum_pair (by decide : (1 : Perm (Fin 2)) ≠ Equiv.swap 0 1)]
    simp [quadPacket, Fin.prod_univ_two, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  simp_rw [hpair, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpow : ((1 : ℂ) / 2) ^ 6 = (1 : ℂ) / 64 := by norm_num
  rw [hpow, Fintype.prod_sum]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Equiv.prod_comp blockIdx (fun i => X (f i) (blockLocalPerm τ i)), Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun p _ => ?_
  simp [blockLocalPerm_apply]

/-- Master exact formula for `⟨F^{⊗ 6}, σ F^{⊗ 6}⟩` in terms of `A = Xᴴ * X`. -/
theorem permForm_sixPacket_eq (X : Matrix (Fin 12) (Fin 12) ℂ) (σ : Perm (Fin 12)) :
    permForm σ (sixPacket X) (sixPacket X) =
      ((1 : ℂ) / 4096) * ∑ τL : Fin 6 → Perm (Fin 2), ∑ τR : Fin 6 → Perm (Fin 2),
        ∏ k : Fin 12, (Xᴴ * X) ((blockLocalPerm τL * σ * (blockLocalPerm τR)⁻¹) k) k := by
  unfold permForm
  simp_rw [sixPacket_eq_sum_local]
  simp only [Function.comp_apply]
  have hstar64 : star ((1 : ℂ) / 64) = (1 : ℂ) / 64 := by norm_num
  have hstep1 :
      (∑ f : Fin 12 → Fin 12,
        star (((1 : ℂ) / 64) * ∑ τL : Fin 6 → Perm (Fin 2), ∏ i : Fin 12,
          X (f i) (blockLocalPerm τL i)) *
             (((1 : ℂ) / 64) * ∑ τR : Fin 6 → Perm (Fin 2), ∏ i : Fin 12,
               X (f (σ i)) (blockLocalPerm τR i))) =
      ((1 : ℂ) / 4096) * ∑ τL : Fin 6 → Perm (Fin 2), ∑ τR : Fin 6 → Perm (Fin 2),
        ∑ f : Fin 12 → Fin 12,
          (∏ i : Fin 12, star (X (f i) (blockLocalPerm τL i))) *
          (∏ i : Fin 12, X (f (σ i)) (blockLocalPerm τR i)) := by
    have hterm : ∀ f : Fin 12 → Fin 12,
        star (((1 : ℂ) / 64) * ∑ τL : Fin 6 → Perm (Fin 2), ∏ i : Fin 12,
          X (f i) (blockLocalPerm τL i)) *
             (((1 : ℂ) / 64) * ∑ τR : Fin 6 → Perm (Fin 2), ∏ i : Fin 12,
               X (f (σ i)) (blockLocalPerm τR i)) =
        ((1 : ℂ) / 4096) * ∑ τL : Fin 6 → Perm (Fin 2), ∑ τR : Fin 6 → Perm (Fin 2),
          (∏ i : Fin 12, star (X (f i) (blockLocalPerm τL i))) *
          (∏ i : Fin 12, X (f (σ i)) (blockLocalPerm τR i)) := by
      intro f
      rw [StarMul.star_mul, hstar64, star_sum]
      simp_rw [star_prod]
      have h4096 : ((1 : ℂ) / 64) * ((1 : ℂ) / 64) = (1 : ℂ) / 4096 := by norm_num
      calc
        (∑ τL, ∏ i, star (X (f i) (blockLocalPerm τL i))) * (1 / 64 : ℂ) *
          ((1 / 64 : ℂ) * ∑ τR, ∏ i, X (f (σ i)) (blockLocalPerm τR i))
          = ((1 / 64 : ℂ) * (1 / 64 : ℂ)) *
              ((∑ τL, ∏ i, star (X (f i) (blockLocalPerm τL i))) *
               (∑ τR, ∏ i, X (f (σ i)) (blockLocalPerm τR i))) := by ring
        _ = (1 / 4096 : ℂ) * ∑ τL, ∑ τR,
              (∏ i, star (X (f i) (blockLocalPerm τL i))) *
              (∏ i, X (f (σ i)) (blockLocalPerm τR i)) := by
            rw [h4096,
              Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
    trans (∑ f : Fin 12 → Fin 12, ((1 : ℂ) / 4096) *
        ∑ τL : Fin 6 → Perm (Fin 2), ∑ τR : Fin 6 → Perm (Fin 2),
          (∏ i : Fin 12, star (X (f i) (blockLocalPerm τL i))) *
          (∏ i : Fin 12, X (f (σ i)) (blockLocalPerm τR i)))
    · exact Finset.sum_congr rfl fun f _ => hterm f
    rw [← Finset.mul_sum]
    apply congr_arg (((1 : ℂ) / 4096) * ·)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τL _ => Finset.sum_comm
  rw [hstep1]
  apply congr_arg (((1 : ℂ) / 4096) * ·)
  refine Finset.sum_congr rfl fun τL _ => Finset.sum_congr rfl fun τR _ => ?_
  have hprod_eq : ∀ f : Fin 12 → Fin 12,
      (∏ i : Fin 12, star (X (f i) (blockLocalPerm τL i))) *
      (∏ i : Fin 12, X (f (σ i)) (blockLocalPerm τR i)) =
      ∏ j : Fin 12, (star (X (f j) (blockLocalPerm τL j)) *
        X (f j) (blockLocalPerm τR (σ⁻¹ j))) := by
    intro f
    have hre : (∏ i : Fin 12, X (f (σ i)) (blockLocalPerm τR i)) =
        ∏ j : Fin 12, X (f j) (blockLocalPerm τR (σ⁻¹ j)) := by
      rw [← Equiv.prod_comp σ.symm (fun i => X (f (σ i)) (blockLocalPerm τR i))]
      refine Finset.prod_congr rfl fun j _ => by simp
    rw [hre, ← Finset.prod_mul_distrib]
  trans (∑ f : Fin 12 → Fin 12,
      ∏ j : Fin 12, (star (X (f j) (blockLocalPerm τL j)) * X (f j) (blockLocalPerm τR (σ⁻¹ j))))
  · exact Finset.sum_congr rfl fun f _ => hprod_eq f
  rw [← Fintype.prod_sum (fun j r => star (X r (blockLocalPerm τL j)) *
    X r (blockLocalPerm τR (σ⁻¹ j)))]
  have hmat : ∀ j : Fin 12,
      (∑ r : Fin 12, star (X r (blockLocalPerm τL j)) * X r (blockLocalPerm τR (σ⁻¹ j))) =
      (Xᴴ * X) (blockLocalPerm τL j) (blockLocalPerm τR (σ⁻¹ j)) := fun j => by
    simp [Matrix.mul_apply, conjTranspose_apply]
  simp_rw [hmat]
  rw [← Equiv.prod_comp (σ * (blockLocalPerm τR)⁻¹)
    (fun j => (Xᴴ * X) (blockLocalPerm τL j) (blockLocalPerm τR (σ⁻¹ j)))]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hL : blockLocalPerm τL ((σ * (blockLocalPerm τR)⁻¹) k) =
      (blockLocalPerm τL * σ * (blockLocalPerm τR)⁻¹) k := rfl
  have hR : blockLocalPerm τR (σ⁻¹ ((σ * (blockLocalPerm τR)⁻¹) k)) = k := by
    change blockLocalPerm τR (σ.symm (σ ((blockLocalPerm τR).symm k))) = k
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  rw [hL, hR]

/-- For ANY weight `w : Perm (Fin 12) → ℂ` bi-invariant under `(S_2)^6`,
    `∑ σ, w σ * ⟨F^{⊗ 6}, σ F^{⊗ 6}⟩ = ∑ σ, w σ * ∏ k, (Xᴴ * X) (σ k) k`. -/
theorem sum_biinvariant_permForm_sixPacket (X : Matrix (Fin 12) (Fin 12) ℂ)
    (w : Perm (Fin 12) → ℂ)
    (hL : ∀ τ σ, w (blockLocalPerm τ * σ) = w σ)
    (hR : ∀ σ τ, w (σ * blockLocalPerm τ) = w σ) :
    (∑ σ : Perm (Fin 12), w σ * permForm σ (sixPacket X) (sixPacket X)) =
      ∑ σ : Perm (Fin 12), w σ * ∏ k : Fin 12, (Xᴴ * X) (σ k) k := by
  simp_rw [permForm_sixPacket_eq]
  have h1 :
      (∑ σ : Perm (Fin 12), w σ * (((1 : ℂ) / 4096) *
        ∑ τL : Fin 6 → Perm (Fin 2), ∑ τR : Fin 6 → Perm (Fin 2),
          ∏ k : Fin 12, (Xᴴ * X) ((blockLocalPerm τL * σ * (blockLocalPerm τR)⁻¹) k) k)) =
      ((1 : ℂ) / 4096) * ∑ τL : Fin 6 → Perm (Fin 2), ∑ τR : Fin 6 → Perm (Fin 2),
        ∑ σ : Perm (Fin 12), w σ *
          ∏ k : Fin 12, (Xᴴ * X) ((blockLocalPerm τL * σ * (blockLocalPerm τR)⁻¹) k) k := by
    have hpull : ∀ σ : Perm (Fin 12),
        w σ * (((1 : ℂ) / 4096) *
          ∑ τL : Fin 6 → Perm (Fin 2), ∑ τR : Fin 6 → Perm (Fin 2),
            ∏ k : Fin 12, (Xᴴ * X) ((blockLocalPerm τL * σ * (blockLocalPerm τR)⁻¹) k) k) =
        ((1 : ℂ) / 4096) * ∑ τL : Fin 6 → Perm (Fin 2), ∑ τR : Fin 6 → Perm (Fin 2),
          w σ * ∏ k : Fin 12, (Xᴴ * X) ((blockLocalPerm τL * σ * (blockLocalPerm τR)⁻¹) k) k := by
      intro σ
      rw [← mul_assoc, mul_comm (w σ), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun τL _ => Finset.mul_sum _ _ _
    trans (∑ σ : Perm (Fin 12), ((1 : ℂ) / 4096) *
        ∑ τL : Fin 6 → Perm (Fin 2), ∑ τR : Fin 6 → Perm (Fin 2),
          w σ * ∏ k : Fin 12, (Xᴴ * X) ((blockLocalPerm τL * σ * (blockLocalPerm τR)⁻¹) k) k)
    · exact Finset.sum_congr rfl fun σ _ => hpull σ
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τL _ => Finset.sum_comm
  rw [h1]
  have hinner : ∀ τL τR : Fin 6 → Perm (Fin 2),
      (∑ σ : Perm (Fin 12), w σ *
        ∏ k : Fin 12, (Xᴴ * X) ((blockLocalPerm τL * σ * (blockLocalPerm τR)⁻¹) k) k) =
      ∑ π : Perm (Fin 12), w π * ∏ k : Fin 12, (Xᴴ * X) (π k) k := by
    intro τL τR
    have hinv_eq : (blockLocalPerm τR)⁻¹ = blockLocalPerm (fun a => (τR a)⁻¹) := by
      refine Equiv.ext fun i => ?_
      obtain ⟨⟨a, p⟩, rfl⟩ := blockIdx.surjective i
      rw [Perm.inv_def, blockLocalPerm_apply]
      change (blockLocalPerm τR).symm (blockIdx (a, p)) = blockIdx (a, (τR a).symm p)
      simp [blockLocalPerm]
    have hwinv : ∀ σ : Perm (Fin 12),
        w σ = w (blockLocalPerm τL * σ * (blockLocalPerm τR)⁻¹) := fun σ => by
      rw [hinv_eq, hR, hL]
    trans (∑ σ : Perm (Fin 12), w (blockLocalPerm τL * σ * (blockLocalPerm τR)⁻¹) *
        ∏ k : Fin 12, (Xᴴ * X) ((blockLocalPerm τL * σ * (blockLocalPerm τR)⁻¹) k) k)
    · exact Finset.sum_congr rfl fun σ _ => by rw [hwinv σ]
    let e : Perm (Fin 12) ≃ Perm (Fin 12) :=
      (Equiv.mulLeft (blockLocalPerm τL)).trans (Equiv.mulRight (blockLocalPerm τR)⁻¹)
    exact Equiv.sum_comp e (fun π => w π * ∏ k : Fin 12, (Xᴴ * X) (π k) k)
  have hstep2 :
      (∑ τL : Fin 6 → Perm (Fin 2), ∑ τR : Fin 6 → Perm (Fin 2),
        ∑ σ : Perm (Fin 12), w σ *
          ∏ k : Fin 12, (Xᴴ * X) ((blockLocalPerm τL * σ * (blockLocalPerm τR)⁻¹) k) k) =
      ∑ _τL : Fin 6 → Perm (Fin 2), ∑ _τR : Fin 6 → Perm (Fin 2),
        (∑ π : Perm (Fin 12), w π * ∏ k : Fin 12, (Xᴴ * X) (π k) k) :=
    Finset.sum_congr rfl fun τL _ => Finset.sum_congr rfl fun τR _ => hinner τL τR
  rw [hstep2]
  generalize (∑ π : Perm (Fin 12), w π * ∏ k : Fin 12, (Xᴴ * X) (π k) k) = S
  simp only [Finset.sum_const, Finset.card_univ]
  have hcard : Fintype.card (Fin 6 → Perm (Fin 2)) = 64 := by
    simp only [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin]; decide
  rw [hcard]
  simp only [nsmul_eq_mul]
  push_cast
  ring

/-- Characterize unsplit permutations in `Perm (Fin 12)` as the wreath product `S_2 ≀ S_6`. -/
lemma isUnsplit_routingOfPerm_iff (σ : Perm (Fin 12)) :
    isUnsplit (routingOfPerm σ) ↔
      ∃ (ρ : Perm (Fin 6)) (τ : Fin 6 → Perm (Fin 2)), σ = liftBlockPerm ρ * blockLocalPerm τ := by
  constructor
  · intro hu
    have hex : ∀ a : Fin 6, ∃ b : Fin 6, ∀ p : Fin 2, (blockIdx.symm (σ (blockIdx (a,
      p)))).1 = b := by
      intro a
      obtain ⟨b, hb⟩ := hu a
      refine ⟨b, fun p => ?_⟩
      simp only [routingOfPerm, Fin.sum_univ_two] at hb
      have h0 : (blockIdx.symm (σ (blockIdx (a, 0)))).1 = b := by
        by_contra hne; rw [ite_eq_right hne] at hb; (split_ifs at hb; omega)
      have h1 : (blockIdx.symm (σ (blockIdx (a, 1)))).1 = b := by
        by_contra hne; rw [ite_eq_right hne] at hb; (split_ifs at hb; omega)
      fin_cases p
      · exact h0
      · exact h1
    choose f hf using hex
    have hfinj : Function.Injective f := by
      intro a₁ a₂ hEq
      by_contra hne
      have hsub : ∀ p : Fin 2, (blockIdx.symm (σ (blockIdx (a₁,
        p)))).1 = f a₂ := fun p => (hf a₁ p).trans hEq
      have hcard_le : ∀ x₁ x₂ x₃ : Fin 2, x₁ = x₂ ∨ x₁ = x₃ ∨ x₂ = x₃ := by decide
      set q1 := (blockIdx.symm (σ (blockIdx (a₁, 0)))).2
      set q2 := (blockIdx.symm (σ (blockIdx (a₂, 0)))).2
      set q3 := (blockIdx.symm (σ (blockIdx (a₂, 1)))).2
      rcases hcard_le q1 q2 q3 with h12 | h13 | h23
      · have hpair : blockIdx.symm (σ (blockIdx (a₁, 0))) = blockIdx.symm (σ (blockIdx (a₂, 0))) :=
          Prod.ext ((hsub 0).trans (hf a₂ 0).symm) h12
        exact hne (congr_arg Prod.fst (blockIdx.injective (σ.injective
          (blockIdx.symm.injective hpair))))
      · have hpair : blockIdx.symm (σ (blockIdx (a₁, 0))) = blockIdx.symm (σ (blockIdx (a₂, 1))) :=
          Prod.ext ((hsub 0).trans (hf a₂ 1).symm) h13
        exact hne (congr_arg Prod.fst (blockIdx.injective (σ.injective
          (blockIdx.symm.injective hpair))))
      · have hpair : blockIdx.symm (σ (blockIdx (a₂, 0))) = blockIdx.symm (σ (blockIdx (a₂, 1))) :=
          Prod.ext ((hf a₂ 0).trans (hf a₂ 1).symm) h23
        have h01 : (0 : Fin 2) = 1 :=
          congr_arg Prod.snd (blockIdx.injective (σ.injective (blockIdx.symm.injective hpair)))
        exact absurd h01 (by decide)
    let ρ : Perm (Fin 6) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    have hlocal : ∀ a : Fin 6, ∀ p : Fin 2,
        (blockIdx.symm (((liftBlockPerm ρ)⁻¹ * σ) (blockIdx (a, p)))).1 = a := by
      intro a p
      change (blockIdx.symm ((liftBlockPerm ρ).symm (σ (blockIdx (a, p))))).1 = a
      have hz1 : (blockIdx.symm (σ (blockIdx (a, p)))).1 = ρ a := hf a p
      obtain ⟨⟨c, q⟩, hz⟩ := blockIdx.surjective (σ (blockIdx (a, p)))
      rw [← hz] at hz1 ⊢
      have hc : c = ρ a := by simpa using hz1
      subst hc
      rw [liftBlockPerm_symm, liftBlockPerm_apply]
      simp
    obtain ⟨τ, hτ⟩ := (mem_range_blockLocalPerm_iff ((liftBlockPerm ρ)⁻¹ * σ)).mpr hlocal
    exact ⟨ρ, τ, by rw [hτ, mul_inv_cancel_left]⟩
  · rintro ⟨ρ, τ, rfl⟩ a
    exact ⟨ρ a, by simp [routingOfPerm, Perm.mul_apply, blockLocalPerm_apply, liftBlockPerm_apply]⟩

lemma wreath_injective :
    Function.Injective (fun p : Perm (Fin 6) × (Fin 6 → Perm (Fin 2)) =>
      liftBlockPerm p.1 * blockLocalPerm p.2) := by
  rintro ⟨ρ₁, τ₁⟩ ⟨ρ₂, τ₂⟩ hEq
  have hρ : ρ₁ = ρ₂ := by
    refine Equiv.ext fun a => ?_
    have h1 := congr_arg (fun σ => (blockIdx.symm (σ (blockIdx (a, 0)))).1) hEq
    simpa [Perm.mul_apply, blockLocalPerm_apply, liftBlockPerm_apply] using h1
  subst hρ
  exact Prod.ext rfl (blockLocalPerm_injective (mul_left_cancel hEq))

private lemma perm_split_hAll (X : Matrix (Fin 12) (Fin 12) ℂ) :
    (Xᴴ * X).permanent = ∑ σ : Perm (Fin 12), permForm σ (sixPacket X) (sixPacket X) := by
  have h := sum_biinvariant_permForm_sixPacket X (fun _ => (1 : ℂ)) (fun _ _ => rfl)
    (fun _ _ => rfl)
  simpa [Matrix.permanent] using h.symm

private lemma perm_split_hsum_img (A : Matrix (Fin 12) (Fin 12) ℂ) :
    (∑ σ : Perm (Fin 12), (if isUnsplit (routingOfPerm σ) then (1 : ℂ) else 0) *
      ∏ k : Fin 12, A (σ k) k) =
    ∑ p : Perm (Fin 6) × (Fin 6 → Perm (Fin 2)),
      ∏ k : Fin 12, A ((liftBlockPerm p.1 * blockLocalPerm p.2) k) k := by
  symm
  refine Finset.sum_bij_ne_zero
    (fun p _ _ => liftBlockPerm p.1 * blockLocalPerm p.2)
    (fun p _ _ => @Finset.mem_univ _ _ (liftBlockPerm p.1 * blockLocalPerm p.2))
    (fun _ _ _ _ _ _ h => wreath_injective h)
    (fun σ _ hne => ?_)
    (fun p _ _ => ?_)
  · have hu : isUnsplit (routingOfPerm σ) := by
      by_contra hnu
      apply hne
      simp [hnu]
    obtain ⟨ρ, τ, rfl⟩ := (isUnsplit_routingOfPerm_iff σ).mp hu
    refine ⟨(ρ, τ), @Finset.mem_univ _ _ (ρ, τ), ?_, rfl⟩
    intro h0
    dsimp only at h0
    exact hne (by rw [h0, mul_zero])
  · have hu : isUnsplit (routingOfPerm (liftBlockPerm p.1 * blockLocalPerm p.2)) :=
      (isUnsplit_routingOfPerm_iff _).mpr ⟨p.1, p.2, rfl⟩
    simp [hu]

private lemma perm_split_hperm_wreath (A : Matrix (Fin 12) (Fin 12) ℂ) :
    (blockPerm6x2 A).permanent =
      ∑ p : Perm (Fin 6) × (Fin 6 → Perm (Fin 2)),
        ∏ k : Fin 12, A ((liftBlockPerm p.1 * blockLocalPerm p.2) k) k := by
  let fW : Perm (Fin 6) × (Fin 6 → Perm (Fin 2)) → Perm (Fin 12) :=
    fun p => liftBlockPerm p.1 * blockLocalPerm p.2
  unfold Matrix.permanent blockPerm6x2
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  simp only [Matrix.permanent]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Equiv.prod_comp blockIdx (fun k => A (fW (ρ, τ) k) k), Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun p _ => ?_
  simp [fW, block2, Perm.mul_apply, blockLocalPerm_apply, liftBlockPerm_apply]

private lemma sum_sub_eq_of_pointwise {α : Type*} (s : Finset α) (F G H : α → ℂ)
    (h : ∀ a, F a - G a = H a) :
    s.sum F - s.sum G = s.sum H := by
  change (∑ a ∈ s, F a) - (∑ a ∈ s, G a) = ∑ a ∈ s, H a
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => h a

/-- Exact identity `per(A) - per(blockPerm6x2 A) = ∑ σ, splitInd(M(σ)) * ⟨F^{⊗ 6}, σ F^{⊗ 6}⟩`. -/
theorem permanent_sub_blockPerm6x2_eq_sum_split (X : Matrix (Fin 12) (Fin 12) ℂ) :
    (Xᴴ * X).permanent - (blockPerm6x2 (Xᴴ * X)).permanent =
      ∑ σ : Perm (Fin 12), (splitInd (routingOfPerm σ) : ℂ) *
        permForm σ (sixPacket X) (sixPacket X) := by
  have hUnsplit :
      (blockPerm6x2 (Xᴴ * X)).permanent =
        ∑ σ : Perm (Fin 12), (if isUnsplit (routingOfPerm σ) then (1 : ℂ) else 0) *
          permForm σ (sixPacket X) (sixPacket X) := by
    have hbi := sum_biinvariant_permForm_sixPacket X
      (fun σ => if isUnsplit (routingOfPerm σ) then (1 : ℂ) else 0)
      (fun τ σ => by simp only [routingOfPerm_blockLocalPerm_left])
      (fun σ τ => by simp only [routingOfPerm_blockLocalPerm_right])
    rw [hbi, perm_split_hsum_img, perm_split_hperm_wreath]
  refine (congrArg₂ (· - ·) (perm_split_hAll X) hUnsplit).trans ?_
  refine sum_sub_eq_of_pointwise Finset.univ
    (fun σ : Perm (Fin 12) => permForm σ (sixPacket X) (sixPacket X))
    (fun σ : Perm (Fin 12) => (if isUnsplit (routingOfPerm σ) then (1 : ℂ) else 0) *
      permForm σ (sixPacket X) (sixPacket X))
    (fun σ : Perm (Fin 12) => (splitInd (routingOfPerm σ) : ℂ) *
      permForm σ (sixPacket X) (sixPacket X))
    (fun σ => ?_)
  unfold splitInd
  by_cases hu : isUnsplit (routingOfPerm σ) <;> simp [hu]

/-! ## Section 2: Unified Parametric `(A + B*)` Bent Channel Forms & Symmetrizer Absorption -/

/-- First `2a` coordinates of a 12-tuple (covariant packets `0 .. a-1`). -/
def takeCov {a b : ℕ} (hab : a + b = 6) {α : Type*} (f : Fin 12 → α) : Fin (2 * a) → α :=
  fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt
    (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_add_right a b))
      (Nat.le_of_eq (congrArg (2 * ·) hab)))⟩

/-- Last `2b` coordinates of a 12-tuple (bent/dual packets `a .. 5`). -/
def takeDual {a b : ℕ} (hab : a + b = 6) {α : Type*} (f : Fin 12 → α) : Fin (2 * b) → α :=
  fun j => f ⟨2 * a + j.val,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt (2 * a))
      (Nat.le_of_eq ((Nat.mul_add 2 a b).symm.trans (congrArg (2 * ·) hab)))⟩

/-- Bent permutation sesquilinear form `⟨Ψ, σ^{Γ_B} Φ⟩` on `(ℂ^d)^{⊗ 2a} ⊗ ((ℂ^d)^{⊗ 2b})^*`. -/
def bentPermForm {a b : ℕ} (hab : a + b = 6) {d : ℕ} (σ : Perm (Fin 12))
    (Ψ Φ : (Fin (2 * a) → Fin d) → (Fin (2 * b) → Fin d) → ℂ) : ℂ :=
  ∑ f : Fin 12 → Fin d,
    star (Ψ (takeCov hab f) (takeDual hab (f ∘ σ))) *
         Φ (takeCov hab (f ∘ σ)) (takeDual hab f)

/-- General `(A + B*)` bent transfer sesquilinear form for channel weight `q`. -/
def bentChannelForm {a b : ℕ} (hab : a + b = 6) (q : Matrix (Fin 6) (Fin 6) ℕ → ℤ) {d : ℕ}
    (Ψ Φ : (Fin (2 * a) → Fin d) → (Fin (2 * b) → Fin d) → ℂ) : ℂ :=
  ∑ σ : Perm (Fin 12), (q (routingOfPerm σ) : ℂ) * bentPermForm hab σ Ψ Φ

lemma bentPermForm_star {a b : ℕ} (hab : a + b = 6) {d : ℕ} (σ : Perm (Fin 12))
    (Ψ Φ : (Fin (2 * a) → Fin d) → (Fin (2 * b) → Fin d) → ℂ) :
    star (bentPermForm hab σ Φ Ψ) = bentPermForm hab σ⁻¹ Ψ Φ := by
  unfold bentPermForm
  rw [star_sum]
  let e : (Fin 12 → Fin d) ≃ (Fin 12 → Fin d) := Equiv.arrowCongr σ (Equiv.refl (Fin d))
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun g _ => ?_
  have h1 : e g = g ∘ ⇑σ⁻¹ := rfl
  have h2 : (g ∘ ⇑σ⁻¹) ∘ ⇑σ = g := by ext i; simp [Perm.inv_def]
  rw [StarMul.star_mul, star_star, h1, h2, mul_comm]

private lemma star_sum_fintype_eq {α : Type*} [Fintype α] (F G : α → ℂ) (e : α ≃ α)
    (h : ∀ a, star (F (e a)) = G a) :
    star (Finset.univ.sum F) = Finset.univ.sum G := by
  change star (∑ a : α, F a) = ∑ a : α, G a
  rw [star_sum, ← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun a _ => h a

/-- Exact Hermiticity of `bentChannelForm` for any transpose-invariant weight `q`. -/
theorem bentChannelForm_hermitian {a b : ℕ} (hab : a + b = 6)
    (q : Matrix (Fin 6) (Fin 6) ℕ → ℤ) (hqT : ∀ M, q Mᵀ = q M) {d : ℕ}
    (Ψ Φ : (Fin (2 * a) → Fin d) → (Fin (2 * b) → Fin d) → ℂ) :
    star (bentChannelForm hab q Φ Ψ) = bentChannelForm hab q Ψ Φ := by
  have hL : star (bentChannelForm hab q Φ Ψ) =
      star (Finset.univ.sum (fun σ : Perm (Fin 12) => (q (routingOfPerm σ) : ℂ) *
        bentPermForm hab σ Φ Ψ)) := rfl
  have hR : Finset.univ.sum (fun σ : Perm (Fin 12) => (q (routingOfPerm σ) : ℂ) *
    bentPermForm hab σ Ψ Φ) =
      bentChannelForm hab q Ψ Φ := rfl
  refine hL.trans ((star_sum_fintype_eq
    (fun σ : Perm (Fin 12) => (q (routingOfPerm σ) : ℂ) * bentPermForm hab σ Φ Ψ)
    (fun σ : Perm (Fin 12) => (q (routingOfPerm σ) : ℂ) * bentPermForm hab σ Ψ Φ)
    (Equiv.inv (Perm (Fin 12)))
    (fun σ => ?_)).trans hR)
  change star ((q (routingOfPerm σ⁻¹) : ℂ) * bentPermForm hab σ⁻¹ Φ Ψ) =
    (q (routingOfPerm σ) : ℂ) * bentPermForm hab σ Ψ Φ
  rw [StarMul.star_mul, bentPermForm_star, inv_inv, mul_comm]
  have hq : star (q (routingOfPerm σ⁻¹) : ℂ) = (q (routingOfPerm σ) : ℂ) := by
    rw [routingOfPerm_inv, hqT]; simp
  rw [hq]

/-- Lift `σ : Perm (Fin n)` to `Perm (Fin (2 * n))` permuting `n` pairs of size 2. -/
def liftPairs {n : ℕ} (σ : Perm (Fin n)) : Perm (Fin (2 * n)) where
  toFun i := ⟨2 * (σ ⟨i.val / 2, Nat.div_lt_of_lt_mul i.isLt⟩).val + i.val % 2,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt i.val Nat.zero_lt_two) _)
      (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt (σ ⟨i.val / 2, Nat.div_lt_of_lt_mul i.isLt⟩).isLt))⟩
  invFun i := ⟨2 * (σ.symm ⟨i.val / 2, Nat.div_lt_of_lt_mul i.isLt⟩).val + i.val % 2,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt i.val Nat.zero_lt_two) _)
      (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt (σ.symm ⟨i.val / 2, Nat.div_lt_of_lt_mul
      i.isLt⟩).isLt))⟩
  left_inv i := Fin.ext (by
    change 2 * (σ.symm ⟨(2 * (σ ⟨i.val / 2, _⟩).val + i.val % 2) / 2, _⟩).val +
        (2 * (σ ⟨i.val / 2, _⟩).val + i.val % 2) % 2 = i.val
    have hdiv : (2 * (σ ⟨i.val / 2, Nat.div_lt_of_lt_mul i.isLt⟩).val + i.val % 2) / 2 =
        (σ ⟨i.val / 2, Nat.div_lt_of_lt_mul i.isLt⟩).val := by
      rw [Nat.mul_add_div Nat.zero_lt_two, Nat.div_eq_of_lt (Nat.mod_lt i.val Nat.zero_lt_two),
        Nat.add_zero]
    have hmod : (2 * (σ ⟨i.val / 2, Nat.div_lt_of_lt_mul i.isLt⟩).val + i.val % 2) % 2 =
      i.val % 2 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt i.val Nat.zero_lt_two)]
    have hfin : (⟨(2 * (σ ⟨i.val / 2, Nat.div_lt_of_lt_mul i.isLt⟩).val + i.val % 2) / 2,
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt i.val
        Nat.zero_lt_two) _)
          (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt (σ ⟨i.val / 2, Nat.div_lt_of_lt_mul
          i.isLt⟩).isLt)))⟩ : Fin n) =
        σ ⟨i.val / 2, Nat.div_lt_of_lt_mul i.isLt⟩ := Fin.ext hdiv
    rw [hfin, hmod, Equiv.symm_apply_apply]
    exact Nat.div_add_mod i.val 2)
  right_inv i := Fin.ext (by
    change 2 * (σ ⟨(2 * (σ.symm ⟨i.val / 2, _⟩).val + i.val % 2) / 2, _⟩).val +
        (2 * (σ.symm ⟨i.val / 2, _⟩).val + i.val % 2) % 2 = i.val
    have hdiv : (2 * (σ.symm ⟨i.val / 2, Nat.div_lt_of_lt_mul i.isLt⟩).val + i.val % 2) / 2 =
        (σ.symm ⟨i.val / 2, Nat.div_lt_of_lt_mul i.isLt⟩).val := by
      rw [Nat.mul_add_div Nat.zero_lt_two, Nat.div_eq_of_lt (Nat.mod_lt i.val Nat.zero_lt_two),
        Nat.add_zero]
    have hmod : (2 * (σ.symm ⟨i.val / 2, Nat.div_lt_of_lt_mul i.isLt⟩).val + i.val % 2) % 2 =
      i.val % 2 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt i.val Nat.zero_lt_two)]
    have hfin : (⟨(2 * (σ.symm ⟨i.val / 2, Nat.div_lt_of_lt_mul i.isLt⟩).val + i.val % 2) / 2,
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt i.val
        Nat.zero_lt_two) _)
          (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt (σ.symm ⟨i.val / 2, Nat.div_lt_of_lt_mul
          i.isLt⟩).isLt)))⟩ : Fin n) =
        σ.symm ⟨i.val / 2, Nat.div_lt_of_lt_mul i.isLt⟩ := Fin.ext hdiv
    rw [hfin, hmod, Equiv.apply_symm_apply]
    exact Nat.div_add_mod i.val 2)

/-- Action of `S_a × S_b` permuting covariant and dual packets of a bent tensor. -/
def actAB {a b : ℕ} {d : ℕ} (σA : Perm (Fin a)) (σB : Perm (Fin b))
    (Ψ : (Fin (2 * a) → Fin d) → (Fin (2 * b) → Fin d) → ℂ) :
    (Fin (2 * a) → Fin d) → (Fin (2 * b) → Fin d) → ℂ :=
  fun x y => Ψ (x ∘ liftPairs σA) (y ∘ liftPairs σB)

/-- Symmetrization projector onto `Sym^a(Sym² V) ⊗ Sym^b(Sym² S)^*`. -/
noncomputable def symAB {a b : ℕ} {d : ℕ}
    (Ψ : (Fin (2 * a) → Fin d) → (Fin (2 * b) → Fin d) → ℂ) :
    (Fin (2 * a) → Fin d) → (Fin (2 * b) → Fin d) → ℂ :=
  fun x y =>
    ((1 : ℂ) / ((a.factorial * b.factorial : ℕ) : ℂ)) *
      ∑ σA : Perm (Fin a), ∑ σB : Perm (Fin b), actAB σA σB Ψ x y

lemma takeCov_liftBlockPerm_splitPerm {a b : ℕ} (hab : a + b = 6) {d : ℕ}
    (f : Fin 12 → Fin d) (σA : Perm (Fin a)) (σB : Perm (Fin b)) :
    takeCov hab (f ∘ liftBlockPerm (splitPerm hab σA σB)) = takeCov hab f ∘ liftPairs σA := by
  ext i
  simp only [takeCov, Function.comp_apply, liftBlockPerm, blockIdx, splitPerm, liftPairs]
  have hi : i.val / 2 < a := by omega
  simp [hi]

lemma takeDual_liftBlockPerm_splitPerm {a b : ℕ} (hab : a + b = 6) {d : ℕ}
    (f : Fin 12 → Fin d) (σA : Perm (Fin a)) (σB : Perm (Fin b)) :
    takeDual hab (f ∘ liftBlockPerm (splitPerm hab σA σB)) = takeDual hab f ∘ liftPairs σB := by
  funext j
  simp only [takeDual, Function.comp_apply, liftBlockPerm, blockIdx, splitPerm, liftPairs]
  have hj : ¬ ((2 * a + j.val) / 2 < a) := by omega
  simp only [Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, dite_eq_right hj]
  congr 1
  apply Fin.ext
  dsimp only
  have hsub : (⟨(2 * a + j.val) / 2 - a, by omega⟩ : Fin b) = ⟨j.val / 2, by omega⟩ := by
    ext; dsimp; omega
  have hval : (σB ⟨(2 * a + j.val) / 2 - a, by omega⟩).val = (σB ⟨j.val / 2, by omega⟩).val :=
    congr_arg Fin.val (congr_arg σB hsub)
  rw [hval]; omega

/-- Exact `S_a × S_b` invariance of `bentChannelForm` on both arguments. -/
theorem bentChannelForm_actAB {a b : ℕ} (hab : a + b = 6)
    (q : Matrix (Fin 6) (Fin 6) ℕ → ℤ)
    (hqInv : ∀ M πL πR, IsSplitPerm a πL → IsSplitPerm a πR → q (M.submatrix πL πR) = q M)
    {d : ℕ} (σAL σAR : Perm (Fin a)) (σBL σBR : Perm (Fin b))
    (Ψ Φ : (Fin (2 * a) → Fin d) → (Fin (2 * b) → Fin d) → ℂ) :
    bentChannelForm hab q (actAB σAL σBL Ψ) (actAB σAR σBR Φ) = bentChannelForm hab q Ψ Φ := by
  let α : Perm (Fin 12) := liftBlockPerm (splitPerm hab σAL σBR)
  let β : Perm (Fin 12) := liftBlockPerm (splitPerm hab σAR σBL)
  have hperm : ∀ σ : Perm (Fin 12),
      bentPermForm hab σ (actAB σAL σBL Ψ) (actAB σAR σBR Φ) =
        bentPermForm hab (α⁻¹ * σ * β) Ψ Φ := by
    intro σ
    unfold bentPermForm actAB
    let e : (Fin 12 → Fin d) ≃ (Fin 12 → Fin d) := Equiv.arrowCongr α (Equiv.refl (Fin d))
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hcomp_a : e g ∘ ⇑α = g := by ext i; simp [e]
    have hcomp_b : (e g ∘ ⇑σ) ∘ ⇑β = g ∘ ⇑(α⁻¹ * σ * β) := by ext i; simp [e, Perm.inv_def]
    have h1 : takeCov hab (e g) ∘ liftPairs σAL = takeCov hab g := by
      rw [← takeCov_liftBlockPerm_splitPerm hab (e g) σAL σBR]; exact congr_arg
        (takeCov hab) hcomp_a
    have h2 : takeDual hab (e g) ∘ liftPairs σBR = takeDual hab g := by
      rw [← takeDual_liftBlockPerm_splitPerm hab (e g) σAL σBR]; exact congr_arg
        (takeDual hab) hcomp_a
    have h3 : takeCov hab (e g ∘ σ) ∘ liftPairs σAR = takeCov hab (g ∘ ⇑(α⁻¹ * σ * β)) := by
      rw [← takeCov_liftBlockPerm_splitPerm hab (e g ∘ σ) σAR σBL]; exact congr_arg
        (takeCov hab) hcomp_b
    have h4 : takeDual hab (e g ∘ σ) ∘ liftPairs σBL = takeDual hab (g ∘ ⇑(α⁻¹ * σ * β)) := by
      rw [← takeDual_liftBlockPerm_splitPerm hab (e g ∘ σ) σAR σBL]; exact congr_arg
        (takeDual hab) hcomp_b
    rw [h1, h2, h3, h4]
  unfold bentChannelForm
  have hq : ∀ σ : Perm (Fin 12), q (routingOfPerm σ) = q (routingOfPerm (α⁻¹ * σ * β)) := by
    intro σ
    have hαinv : α⁻¹ = liftBlockPerm (splitPerm hab σAL.symm σBR.symm) := rfl
    rw [hαinv, routingOfPerm_liftBlockPerm, splitPerm_symm]
    exact (hqInv _ _ _ (isSplitPerm_splitPerm hab _ _) (isSplitPerm_splitPerm hab _ _)).symm
  trans (∑ σ : Perm (Fin 12), (q (routingOfPerm (α⁻¹ * σ * β)) : ℂ) * bentPermForm hab (α⁻¹ * σ * β)
  Ψ Φ)
  · exact Finset.sum_congr rfl fun σ _ => by rw [hperm σ, hq σ]
  let eσ : Perm (Fin 12) ≃ Perm (Fin 12) := (Equiv.mulLeft α⁻¹).trans (Equiv.mulRight β)
  exact Equiv.sum_comp eσ (fun τ => (q (routingOfPerm τ) : ℂ) * bentPermForm hab τ Ψ Φ)

/-- Exact symmetrizer absorption: `(F_a ⊗ F_b) Q^{Γ_b} (F_a ⊗ F_b) = Q^{Γ_b}`. -/
theorem bentChannelForm_symAB {a b : ℕ} (hab : a + b = 6)
    (q : Matrix (Fin 6) (Fin 6) ℕ → ℤ)
    (hqInv : ∀ M πL πR, IsSplitPerm a πL → IsSplitPerm a πR → q (M.submatrix πL πR) = q M)
    {d : ℕ} (Ψ Φ : (Fin (2 * a) → Fin d) → (Fin (2 * b) → Fin d) → ℂ) :
    bentChannelForm hab q (symAB Ψ) (symAB Φ) = bentChannelForm hab q Ψ Φ := by
  set N : ℕ := a.factorial * b.factorial
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero a)
    (Nat.factorial_ne_zero b))
  have hstarN : star ((1 : ℂ) / (N : ℂ)) = (1 : ℂ) / (N : ℂ) := by simp
  have hlin :
      bentChannelForm hab q (symAB Ψ) (symAB Φ) =
        ((1 : ℂ) / ((N : ℂ) * (N : ℂ))) *
          ∑ σAL : Perm (Fin a), ∑ σBL : Perm (Fin b), ∑ σAR : Perm (Fin a), ∑ σBR : Perm (Fin b),
            bentChannelForm hab q (actAB σAL σBL Ψ) (actAB σAR σBR Φ) := by
    unfold bentChannelForm bentPermForm symAB
    have hterm : ∀ σ : Perm (Fin 12), ∀ f : Fin 12 → Fin d,
        (q (routingOfPerm σ) : ℂ) *
          (star (((1 : ℂ) / (N : ℂ)) * ∑ σAL, ∑ σBL, actAB σAL σBL Ψ (takeCov hab f) (takeDual hab
          (f ∘ σ))) *
                (((1 : ℂ) / (N : ℂ)) * ∑ σAR, ∑ σBR, actAB σAR σBR Φ (takeCov hab (f ∘ σ)) (takeDual
                hab f))) =
        ((1 : ℂ) / ((N : ℂ) * (N : ℂ))) *
          ∑ σAL, ∑ σBL, ∑ σAR, ∑ σBR,
            (q (routingOfPerm σ) : ℂ) *
              (star (actAB σAL σBL Ψ (takeCov hab f) (takeDual hab (f ∘ σ))) *
                    (actAB σAR σBR Φ (takeCov hab (f ∘ σ)) (takeDual hab f))) := by
      intro σ f
      rw [StarMul.star_mul, hstarN, star_sum]
      simp_rw [star_sum]
      have hdiv : ((1 : ℂ) / (N : ℂ)) * ((1 : ℂ) / (N : ℂ)) = (1 : ℂ) / ((N : ℂ) * (N : ℂ)) := by
        ring
      calc
        (q (routingOfPerm σ) : ℂ) *
            (((∑ σAL, ∑ σBL, star (actAB σAL σBL Ψ (takeCov hab f) (takeDual hab (f ∘ σ)))) * ((1 :
            ℂ) / (N : ℂ))) *
             (((1 : ℂ) / (N : ℂ)) * ∑ σAR, ∑ σBR, actAB σAR σBR Φ (takeCov hab (f ∘ σ)) (takeDual
             hab f)))
          = (((1 : ℂ) / (N : ℂ)) * ((1 : ℂ) / (N : ℂ))) *
              ((q (routingOfPerm σ) : ℂ) *
                ((∑ σAL, ∑ σBL, star (actAB σAL σBL Ψ (takeCov hab f) (takeDual hab (f ∘ σ)))) *
                 (∑ σAR, ∑ σBR, actAB σAR σBR Φ (takeCov hab (f ∘ σ)) (takeDual hab f)))) := by ring
        _ = ((1 : ℂ) / ((N : ℂ) * (N : ℂ))) *
              ∑ σAL, ∑ σBL, ∑ σAR, ∑ σBR,
                (q (routingOfPerm σ) : ℂ) *
                  (star (actAB σAL σBL Ψ (takeCov hab f) (takeDual hab (f ∘ σ))) *
                   actAB σAR σBR Φ (takeCov hab (f ∘ σ)) (takeDual hab f)) := by
            rw [hdiv]; congr 1
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun σAL _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun σBL _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun σAR _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
    trans (∑ σ : Perm (Fin 12), ∑ f : Fin 12 → Fin d,
        ((1 : ℂ) / ((N : ℂ) * (N : ℂ))) * ∑ σAL, ∑ σBL, ∑ σAR, ∑ σBR,
          (q (routingOfPerm σ) : ℂ) *
            (star (actAB σAL σBL Ψ (takeCov hab f) (takeDual hab (f ∘ σ))) *
                  (actAB σAR σBR Φ (takeCov hab (f ∘ σ)) (takeDual hab f))))
    · refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ => hterm σ f
    have hpull :
        (∑ σ : Perm (Fin 12), ∑ f : Fin 12 → Fin d,
          ((1 : ℂ) / ((N : ℂ) * (N : ℂ))) * ∑ σAL, ∑ σBL, ∑ σAR, ∑ σBR,
            (q (routingOfPerm σ) : ℂ) *
              (star (actAB σAL σBL Ψ (takeCov hab f) (takeDual hab (f ∘ σ))) *
                    (actAB σAR σBR Φ (takeCov hab (f ∘ σ)) (takeDual hab f)))) =
        ((1 : ℂ) / ((N : ℂ) * (N : ℂ))) * ∑ σ : Perm (Fin 12), ∑ f : Fin 12 → Fin d,
          ∑ σAL, ∑ σBL, ∑ σAR, ∑ σBR,
            (q (routingOfPerm σ) : ℂ) *
              (star (actAB σAL σBL Ψ (takeCov hab f) (takeDual hab (f ∘ σ))) *
                    (actAB σAR σBR Φ (takeCov hab (f ∘ σ)) (takeDual hab f))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    rw [hpull]
    apply congr_arg (((1 : ℂ) / ((N : ℂ) * (N : ℂ))) * ·)
    let P := (Perm (Fin a) × Perm (Fin b)) × (Perm (Fin a) × Perm (Fin b))
    have hL_prod : ∀ σ f,
        (∑ σAL : Perm (Fin a), ∑ σBL : Perm (Fin b), ∑ σAR : Perm (Fin a), ∑ σBR : Perm (Fin b),
          (q (routingOfPerm σ) : ℂ) *
            (star (actAB σAL σBL Ψ (takeCov hab f) (takeDual hab (f ∘ σ))) *
                  (actAB σAR σBR Φ (takeCov hab (f ∘ σ)) (takeDual hab f)))) =
        ∑ p : P,
          (q (routingOfPerm σ) : ℂ) *
            (star (actAB p.1.1 p.1.2 Ψ (takeCov hab f) (takeDual hab (f ∘ σ))) *
                  (actAB p.2.1 p.2.2 Φ (takeCov hab (f ∘ σ)) (takeDual hab f))) := fun σ f => by
      simp [P, Fintype.sum_prod_type]
    have hR_prod :
        (∑ σAL : Perm (Fin a), ∑ σBL : Perm (Fin b), ∑ σAR : Perm (Fin a), ∑ σBR : Perm (Fin b),
          ∑ σ : Perm (Fin 12), (q (routingOfPerm σ) : ℂ) * ∑ f : Fin 12 → Fin d,
            star (actAB σAL σBL Ψ (takeCov hab f) (takeDual hab (f ∘ σ))) *
                 (actAB σAR σBR Φ (takeCov hab (f ∘ σ)) (takeDual hab f))) =
        ∑ p : P, ∑ σ : Perm (Fin 12), ∑ f : Fin 12 → Fin d,
          (q (routingOfPerm σ) : ℂ) *
            (star (actAB p.1.1 p.1.2 Ψ (takeCov hab f) (takeDual hab (f ∘ σ))) *
                  (actAB p.2.1 p.2.2 Φ (takeCov hab (f ∘ σ)) (takeDual hab f))) := by
      have hpush : ∀ (σAL : Perm (Fin a)) (σBL : Perm (Fin b)) (σAR : Perm (Fin a))
        (σBR : Perm (Fin b)),
          (∑ σ : Perm (Fin 12), (q (routingOfPerm σ) : ℂ) * ∑ f : Fin 12 → Fin d,
            star (actAB σAL σBL Ψ (takeCov hab f) (takeDual hab (f ∘ σ))) *
                 (actAB σAR σBR Φ (takeCov hab (f ∘ σ)) (takeDual hab f))) =
          ∑ σ : Perm (Fin 12), ∑ f : Fin 12 → Fin d,
            (q (routingOfPerm σ) : ℂ) *
              (star (actAB σAL σBL Ψ (takeCov hab f) (takeDual hab (f ∘ σ))) *
                    (actAB σAR σBR Φ (takeCov hab (f ∘ σ)) (takeDual hab f))) := fun _ _ _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
      simp_rw [hpush]
      simp [P, Fintype.sum_prod_type]
    simp_rw [hL_prod]
    rw [hR_prod]
    trans (∑ σ : Perm (Fin 12), ∑ p : P, ∑ f : Fin 12 → Fin d,
        (q (routingOfPerm σ) : ℂ) *
          (star (actAB p.1.1 p.1.2 Ψ (takeCov hab f) (takeDual hab (f ∘ σ))) *
                (actAB p.2.1 p.2.2 Φ (takeCov hab (f ∘ σ)) (takeDual hab f))))
    · refine Finset.sum_congr rfl fun σ _ => Finset.sum_comm
    exact Finset.sum_comm
  rw [hlin]
  simp_rw [bentChannelForm_actAB hab q hqInv]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hcast : ((a.factorial : ℂ) * ((b.factorial : ℂ) * ((a.factorial : ℂ) * ((b.factorial : ℂ) *
    bentChannelForm hab q Ψ Φ)))) =
      ((N : ℂ) * (N : ℂ)) * bentChannelForm hab q Ψ Φ := by
    simp only [N, Nat.cast_mul]; ring
  rw [hcast]
  field_simp [hN_ne]

/-- Raw `(A + B*)` bent 6-packet tensor `K_{π(0..a-1)} ⊗ conj(B_{π(a..5)})`. -/
noncomputable def bentPacket {a b : ℕ} (hab : a + b = 6) (X : Matrix (Fin 12) (Fin 12) ℂ)
    (π : Perm (Fin 6)) : (Fin (2 * a) → Fin 12) → (Fin (2 * b) → Fin 12) → ℂ :=
  fun x y =>
    (∏ c : Fin a, quadPacket X (π ⟨c.val, Nat.lt_of_lt_of_le c.isLt (hab ▸ Nat.le_add_right a b)⟩)
      (x ⟨2 * c.val, Nat.mul_lt_mul_of_pos_left c.isLt Nat.zero_lt_two⟩,
       x ⟨2 * c.val + 1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left Nat.one_lt_two (2 * c.val))
         (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt c.isLt))⟩)) *
    star (∏ d : Fin b, quadPacket X (π ⟨a + d.val, hab ▸ Nat.add_lt_add_left d.isLt a⟩)
      (y ⟨2 * d.val, Nat.mul_lt_mul_of_pos_left d.isLt Nat.zero_lt_two⟩,
       y ⟨2 * d.val + 1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left Nat.one_lt_two (2 * d.val))
         (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt d.isLt))⟩))

/-- `S_a × S_b`-symmetrized bent packet state in `Sym^a(Sym² ℂ^{12}) ⊗ Sym^b(Sym² S)^*`. -/
noncomputable def symBentPacket {a b : ℕ} (hab : a + b = 6) (X : Matrix (Fin 12) (Fin 12) ℂ)
    (π : Perm (Fin 6)) : (Fin (2 * a) → Fin 12) → (Fin (2 * b) → Fin 12) → ℂ :=
  symAB (bentPacket hab X π)

/-- Exact bending identity for any `(A + B*)` split:
    `⟨bentPacket hab X π, σ^{Γ_B} (bentPacket hab X π)⟩ = ⟨F_π^{⊗ 6}, σ F_π^{⊗ 6}⟩`. -/
lemma bentPermForm_bentPacket {a b : ℕ} (hab : a + b = 6) (X : Matrix (Fin 12) (Fin 12) ℂ)
    (π : Perm (Fin 6)) (σ : Perm (Fin 12)) :
    bentPermForm hab σ (bentPacket hab X π) (bentPacket hab X π) =
      permForm σ (sixPacket (permuteBlockCols X π)) (sixPacket (permuteBlockCols X π)) := by
  unfold bentPermForm permForm bentPacket sixPacket
  refine Finset.sum_congr rfl fun f _ => ?_
  have hsix : ∀ g : Fin 12 → Fin 12,
      (∏ c : Fin 6, quadPacket (permuteBlockCols X π) c (g (blockIdx (c, 0)), g (blockIdx (c, 1))))
      =
      (∏ c : Fin a, quadPacket X (π ⟨c.val, by omega⟩)
        (takeCov hab g ⟨2 * c.val, by omega⟩, takeCov hab g ⟨2 * c.val + 1, by omega⟩)) *
      (∏ d : Fin b, quadPacket X (π ⟨a + d.val, by omega⟩)
        (takeDual hab g ⟨2 * d.val, by omega⟩, takeDual hab g ⟨2 * d.val + 1, by omega⟩)) := by
    intro g
    have hq : ∀ (c : Fin 6) (r s : Fin 12),
        quadPacket (permuteBlockCols X π) c (r, s) = quadPacket X (π c) (r, s) := fun c r s => by
      simp [quadPacket, permuteBlockCols, liftBlockPerm_apply]
    simp_rw [hq]
    -- Split `∏ c : Fin 6` into `Fin a ⊕ Fin b ≃ Fin 6`
    let e : Fin a ⊕ Fin b ≃ Fin 6 :=
      { toFun := Sum.elim (fun c => ⟨c.val, by omega⟩) (fun d => ⟨a + d.val, by omega⟩)
        invFun := fun i => if h : i.val < a then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - a,
          by omega⟩
        left_inv := fun s => by
          rcases s with c | d
          · simp [c.isLt]
          · have hn : ¬ (a + d.val < a) := by omega
            simp [hn]
        right_inv := fun i => by
          by_cases h : i.val < a
          · simp [h]
          · simp only [dite_eq_right h, Sum.elim_inr]; ext; dsimp; omega }
    rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun c _ => ?_)
      (Finset.prod_congr rfl fun d _ => ?_)
    · simp only [e, Equiv.coe_fn_mk, Sum.elim_inl, takeCov]
      have h0 : blockIdx (⟨c.val, by omega⟩, 0) = ⟨2 * c.val, by omega⟩ := by
        ext; simp [blockIdx]
      have h1 : blockIdx (⟨c.val, by omega⟩, 1) = ⟨2 * c.val + 1, by omega⟩ := by
        ext; simp [blockIdx]
      rw [h0, h1]
    · simp only [e, Equiv.coe_fn_mk, Sum.elim_inr, takeDual]
      have h0 : blockIdx (⟨a + d.val, by omega⟩, 0) = ⟨2 * a + 2 * d.val,
        by omega⟩ := by ext; simp [blockIdx]; omega
      have h1 : blockIdx (⟨a + d.val, by omega⟩, 1) = ⟨2 * a + (2 * d.val + 1),
        by omega⟩ := by ext; simp [blockIdx]; omega
      rw [h0, h1]
  rw [hsix f, hsix (f ∘ σ)]
  simp only [StarMul.star_mul, star_star]
  ring

lemma permForm_sixPacket_permuteBlockCols (X : Matrix (Fin 12) (Fin 12) ℂ)
    (π : Perm (Fin 6)) (σ : Perm (Fin 12)) :
    permForm σ (sixPacket (permuteBlockCols X π)) (sixPacket (permuteBlockCols X π)) =
      permForm (liftBlockPerm π * σ * (liftBlockPerm π)⁻¹) (sixPacket X) (sixPacket X) := by
  unfold permForm
  have hfp : ∀ g : Fin 12 → Fin 12,
      sixPacket (permuteBlockCols X π) g = sixPacket X (g ∘ ⇑(liftBlockPerm π)⁻¹) := by
    intro g
    unfold sixPacket
    have hq : ∀ (a : Fin 6) (r s : Fin 12),
        quadPacket (permuteBlockCols X π) a (r, s) = quadPacket X (π a) (r, s) := fun a r s => by
      simp [quadPacket, permuteBlockCols, liftBlockPerm_apply]
    simp_rw [hq]
    symm
    rw [← Equiv.prod_comp π (fun b => quadPacket X b ((g ∘ ⇑(liftBlockPerm π)⁻¹) (blockIdx (b, 0)),
      (g ∘ ⇑(liftBlockPerm π)⁻¹) (blockIdx (b, 1))))]
    refine Finset.prod_congr rfl fun a _ => ?_
    have h0 : (liftBlockPerm π)⁻¹ (blockIdx (π a, 0)) = blockIdx (a, 0) := by
      change (liftBlockPerm π).symm (blockIdx (π a, 0)) = blockIdx (a, 0)
      rw [liftBlockPerm_symm, liftBlockPerm_apply, Equiv.symm_apply_apply]
    have h1 : (liftBlockPerm π)⁻¹ (blockIdx (π a, 1)) = blockIdx (a, 1) := by
      change (liftBlockPerm π).symm (blockIdx (π a, 1)) = blockIdx (a, 1)
      rw [liftBlockPerm_symm, liftBlockPerm_apply, Equiv.symm_apply_apply]
    rw [Function.comp_apply, Function.comp_apply, h0, h1]
  simp_rw [hfp]
  let e : (Fin 12 → Fin 12) ≃ (Fin 12 → Fin 12) :=
    Equiv.arrowCongr (liftBlockPerm π) (Equiv.refl (Fin 12))
  rw [← Equiv.sum_comp e (fun g => star (sixPacket X g) *
    sixPacket X (g ∘ ⇑(liftBlockPerm π * σ * (liftBlockPerm π)⁻¹)))]
  refine Finset.sum_congr rfl fun g _ => ?_
  have he1 : e g = g ∘ ⇑(liftBlockPerm π)⁻¹ := rfl
  have he2 : e g ∘ ⇑(liftBlockPerm π * σ * (liftBlockPerm π)⁻¹) =
    (g ∘ ⇑σ) ∘ ⇑(liftBlockPerm π)⁻¹ := by
    ext i; simp [e, Perm.inv_def]
  rw [he2, he1]

lemma bentChannelForm_symBentPacket_eq_sum {a b : ℕ} (hab : a + b = 6)
    (q : Matrix (Fin 6) (Fin 6) ℕ → ℤ)
    (hqInv : ∀ M πL πR, IsSplitPerm a πL → IsSplitPerm a πR → q (M.submatrix πL πR) = q M)
    (X : Matrix (Fin 12) (Fin 12) ℂ) (π : Perm (Fin 6)) :
    bentChannelForm hab q (symBentPacket hab X π) (symBentPacket hab X π) =
      ∑ τ : Perm (Fin 12), (q (conjPerm π (routingOfPerm τ)) : ℂ) *
        permForm τ (sixPacket X) (sixPacket X) := by
  rw [symBentPacket, bentChannelForm_symAB hab q hqInv]
  unfold bentChannelForm
  simp_rw [bentPermForm_bentPacket, permForm_sixPacket_permuteBlockCols]
  let e : Perm (Fin 12) ≃ Perm (Fin 12) :=
    (Equiv.mulLeft (liftBlockPerm π)).trans (Equiv.mulRight (liftBlockPerm π)⁻¹)
  symm
  rw [← Equiv.sum_comp e (fun τ => (q (conjPerm π (routingOfPerm τ)) : ℂ) *
    permForm τ (sixPacket X) (sixPacket X))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hmat : conjPerm π (routingOfPerm (e σ)) = routingOfPerm σ := by
    have he : e σ = liftBlockPerm π * σ * (liftBlockPerm π)⁻¹ := rfl
    rw [he]
    have hinv : (liftBlockPerm π)⁻¹ = liftBlockPerm π.symm := rfl
    rw [hinv, routingOfPerm_liftBlockPerm]
    ext r c; simp [conjPerm, submatrix_apply]
  rw [hmat]; rfl

/-! ## Section 3: The Three Concrete Bent Channels & Master Transfer Identities -/

/-- Channel `(5+1*)` bent transfer sesquilinear form `(1,200,000 * Q*_{5+1*})^{Γ_1}`. -/
noncomputable def bentForm51 {d : ℕ}
    (Ψ Φ : (Fin (2 * 5) → Fin d) → (Fin (2 * 1) → Fin d) → ℂ) : ℂ :=
  bentChannelForm (rfl : 5 + 1 = 6) q51 Ψ Φ

/-- Channel `(4+2*)` bent transfer sesquilinear form `(1,200,000 * Q*_{4+2*})^{Γ_2}`. -/
noncomputable def bentForm42 {d : ℕ}
    (Ψ Φ : (Fin (2 * 4) → Fin d) → (Fin (2 * 2) → Fin d) → ℂ) : ℂ :=
  bentChannelForm (rfl : 4 + 2 = 6) q42 Ψ Φ

/-- Channel `(3+3*)` bent transfer sesquilinear form `(1,200,000 * Q*_{3+3*})^{Γ_3}`. -/
noncomputable def bentForm33 {d : ℕ}
    (Ψ Φ : (Fin (2 * 3) → Fin d) → (Fin (2 * 3) → Fin d) → ℂ) : ℂ :=
  bentChannelForm (rfl : 3 + 3 = 6) q33 Ψ Φ

/-- Symmetrized `(5+1*)` bent packet state for `π ∈ S_6`. -/
noncomputable def symBentPacket51 (X : Matrix (Fin 12) (Fin 12) ℂ) (π : Perm (Fin 6)) :=
  symBentPacket (rfl : 5 + 1 = 6) X π

/-- Symmetrized `(4+2*)` bent packet state for `π ∈ S_6`. -/
noncomputable def symBentPacket42 (X : Matrix (Fin 12) (Fin 12) ℂ) (π : Perm (Fin 6)) :=
  symBentPacket (rfl : 4 + 2 = 6) X π

/-- Symmetrized `(3+3*)` bent packet state for `π ∈ S_6`. -/
noncomputable def symBentPacket33 (X : Matrix (Fin 12) (Fin 12) ℂ) (π : Perm (Fin 6)) :=
  symBentPacket (rfl : 3 + 3 = 6) X π

theorem bentForm51_hermitian {d : ℕ} (Ψ Φ : (Fin (2 * 5) → Fin d) → (Fin (2 * 1) → Fin d) → ℂ) :
    star (bentForm51 Φ Ψ) = bentForm51 Ψ Φ :=
  bentChannelForm_hermitian (by omega : 5 + 1 = 6) q51 q51_transpose Ψ Φ

theorem bentForm42_hermitian {d : ℕ} (Ψ Φ : (Fin (2 * 4) → Fin d) → (Fin (2 * 2) → Fin d) → ℂ) :
    star (bentForm42 Φ Ψ) = bentForm42 Ψ Φ :=
  bentChannelForm_hermitian (by omega : 4 + 2 = 6) q42 q42_transpose Ψ Φ

theorem bentForm33_hermitian {d : ℕ} (Ψ Φ : (Fin (2 * 3) → Fin d) → (Fin (2 * 3) → Fin d) → ℂ) :
    star (bentForm33 Φ Ψ) = bentForm33 Ψ Φ :=
  bentChannelForm_hermitian (by omega : 3 + 3 = 6) q33 q33_transpose Ψ Φ

private noncomputable def term51 (X : Matrix (Fin 12) (Fin 12) ℂ) (k : Fin 6)
  (τ : Perm (Fin 12)) : ℂ :=
  (q51 (conjPerm (subset51 k) (routingOfPerm τ)) : ℂ) * permForm τ (sixPacket X) (sixPacket X)

private noncomputable def term42 (X : Matrix (Fin 12) (Fin 12) ℂ) (k : Fin 15)
  (τ : Perm (Fin 12)) : ℂ :=
  (q42 (conjPerm (subset42 k) (routingOfPerm τ)) : ℂ) * permForm τ (sixPacket X) (sixPacket X)

private noncomputable def term33 (X : Matrix (Fin 12) (Fin 12) ℂ) (k : Fin 20)
  (τ : Perm (Fin 12)) : ℂ :=
  (q33 (conjPerm (subset33 k) (routingOfPerm τ)) : ℂ) * permForm τ (sixPacket X) (sixPacket X)

private noncomputable def term51S6 (X : Matrix (Fin 12) (Fin 12) ℂ) (π : Perm (Fin 6))
  (τ : Perm (Fin 12)) : ℂ :=
  (q51 (conjPerm π (routingOfPerm τ)) : ℂ) * permForm τ (sixPacket X) (sixPacket X)

private noncomputable def term42S6 (X : Matrix (Fin 12) (Fin 12) ℂ) (π : Perm (Fin 6))
  (τ : Perm (Fin 12)) : ℂ :=
  (q42 (conjPerm π (routingOfPerm τ)) : ℂ) * permForm τ (sixPacket X) (sixPacket X)

private noncomputable def term33S6 (X : Matrix (Fin 12) (Fin 12) ℂ) (π : Perm (Fin 6))
  (τ : Perm (Fin 12)) : ℂ :=
  (q33 (conjPerm π (routingOfPerm τ)) : ℂ) * permForm τ (sixPacket X) (sixPacket X)

private noncomputable def termSplit (X : Matrix (Fin 12) (Fin 12) ℂ) (σ : Perm (Fin 12)) : ℂ :=
  (splitInd (routingOfPerm σ) : ℂ) * permForm σ (sixPacket X) (sixPacket X)

private lemma sum_three_channels_eq {α ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (s : Finset α) (c c₁ c₂ c₃ : ℂ) (F : α → ℂ)
    (G₁ : ι₁ → α → ℂ) (G₂ : ι₂ → α → ℂ) (G₃ : ι₃ → α → ℂ)
    (h : ∀ a, c * F a =
      c₁ * (∑ i : ι₁, G₁ i a) + c₂ * (∑ i : ι₂, G₂ i a) + c₃ * (∑ i : ι₃, G₃ i a)) :
    c * s.sum F =
      c₁ * (∑ i : ι₁, s.sum (G₁ i)) +
      c₂ * (∑ i : ι₂, s.sum (G₂ i)) +
      c₃ * (∑ i : ι₃, s.sum (G₃ i)) := by
  change c * (∑ a ∈ s, F a) =
    c₁ * (∑ i : ι₁, ∑ a ∈ s, G₁ i a) +
    c₂ * (∑ i : ι₂, ∑ a ∈ s, G₂ i a) +
    c₃ * (∑ i : ι₃, ∑ a ∈ s, G₃ i a)
  rw [Finset.mul_sum,
      Finset.sum_comm (s := Finset.univ) (t := s), Finset.mul_sum,
      Finset.sum_comm (s := Finset.univ) (t := s), Finset.mul_sum,
      Finset.sum_comm (s := Finset.univ) (t := s), Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => h a

private lemma sum_s6_three_channels_eq {α ι : Type*} [Fintype ι]
    (s : Finset α) (c : ℂ) (F : α → ℂ) (G₁ G₂ G₃ : ι → α → ℂ)
    (h : ∀ a, c * F a = ∑ i : ι, (G₁ i a + G₂ i a + G₃ i a)) :
    c * s.sum F = ∑ i : ι, (s.sum (G₁ i) + s.sum (G₂ i) + s.sum (G₃ i)) := by
  change c * (∑ a ∈ s, F a) =
    ∑ i : ι, ((∑ a ∈ s, G₁ i a) + (∑ a ∈ s, G₂ i a) + (∑ a ∈ s, G₃ i a))
  rw [Finset.mul_sum]
  simp_rw [← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => h a

/-- **Master 41-Subset 3-Channel Complex Gram Transfer Identity (`72,000,000 * (per A - per G)`):**
    For EVERY `X : Matrix (Fin 12) (Fin 12) ℂ` (arbitrary rank `1..12`), with `A = Xᴴ * X`:
    `72,000,000 * (per A - per G) = 10 * ∑_{k:Fin 6} ⟨Ψ_k^{51}, (D Q_{51}^*)^Γ Ψ_k^{51}⟩`
    ` + 4 * ∑_{k:Fin 15} ⟨Ψ_k^{42}, (D Q_{42}^*)^Γ Ψ_k^{42}⟩ + 3 * ∑_{k:Fin 20} ⟨Ψ_k^{33}, (D
    Q_{33}^*)^Γ Ψ_k^{33}⟩`. -/
theorem transfer_identity_72M (X : Matrix (Fin 12) (Fin 12) ℂ) :
    (72000000 : ℂ) * ((Xᴴ * X).permanent - (blockPerm6x2 (Xᴴ * X)).permanent) =
      10 * (∑ k : Fin 6, bentForm51 (symBentPacket51 X (subset51 k)) (symBentPacket51 X (subset51
      k))) +
      4 * (∑ k : Fin 15, bentForm42 (symBentPacket42 X (subset42 k)) (symBentPacket42 X (subset42
      k))) +
      3 * (∑ k : Fin 20, bentForm33 (symBentPacket33 X (subset33 k))
        (symBentPacket33 X (subset33 k))) := by
  have h51 : ∀ k : Fin 6,
      bentForm51 (symBentPacket51 X (subset51 k)) (symBentPacket51 X (subset51 k)) =
        Finset.univ.sum (term51 X k) := fun k =>
    (bentChannelForm_symBentPacket_eq_sum (by omega : 5 + 1 =
      6) q51 (fun M _ _ hL hR => q51_inv M hL hR) X (subset51 k)).trans
      (Finset.sum_congr rfl fun _ _ => rfl)
  have h42 : ∀ k : Fin 15,
      bentForm42 (symBentPacket42 X (subset42 k)) (symBentPacket42 X (subset42 k)) =
        Finset.univ.sum (term42 X k) := fun k =>
    (bentChannelForm_symBentPacket_eq_sum (by omega : 4 + 2 =
      6) q42 (fun M _ _ hL hR => q42_inv M hL hR) X (subset42 k)).trans
      (Finset.sum_congr rfl fun _ _ => rfl)
  have h33 : ∀ k : Fin 20,
      bentForm33 (symBentPacket33 X (subset33 k)) (symBentPacket33 X (subset33 k)) =
        Finset.univ.sum (term33 X k) := fun k =>
    (bentChannelForm_symBentPacket_eq_sum (by omega : 3 + 3 =
      6) q33 (fun M _ _ hL hR => q33_inv M hL hR) X (subset33 k)).trans
      (Finset.sum_congr rfl fun _ _ => rfl)
  have hL : (72000000 : ℂ) * ((Xᴴ * X).permanent - (blockPerm6x2 (Xᴴ * X)).permanent) =
      (72000000 : ℂ) * Finset.univ.sum (termSplit X) :=
    congr_arg ((72000000 : ℂ) * ·)
      ((permanent_sub_blockPerm6x2_eq_sum_split X).trans (Finset.sum_congr rfl fun _ _ => rfl))
  have hR :
      (10 : ℂ) * (∑ k : Fin 6, Finset.univ.sum (term51 X k)) +
      (4 : ℂ) * (∑ k : Fin 15, Finset.univ.sum (term42 X k)) +
      (3 : ℂ) * (∑ k : Fin 20, Finset.univ.sum (term33 X k)) =
      10 * (∑ k : Fin 6, bentForm51 (symBentPacket51 X (subset51 k)) (symBentPacket51 X (subset51
      k))) +
      4 * (∑ k : Fin 15, bentForm42 (symBentPacket42 X (subset42 k)) (symBentPacket42 X (subset42
      k))) +
      3 * (∑ k : Fin 20, bentForm33 (symBentPacket33 X (subset33 k))
        (symBentPacket33 X (subset33 k))) :=
    congrArg₂ (· + ·)
      (congrArg₂ (· + ·)
        (congr_arg ((10 : ℂ) * ·) (Finset.sum_congr rfl fun k _ => (h51 k).symm))
        (congr_arg ((4 : ℂ) * ·) (Finset.sum_congr rfl fun k _ => (h42 k).symm)))
      (congr_arg ((3 : ℂ) * ·) (Finset.sum_congr rfl fun k _ => (h33 k).symm))
  refine hL.trans ((sum_three_channels_eq Finset.univ (72000000 : ℂ) 10 4 3
    (termSplit X) (term51 X) (term42 X) (term33 X) (fun σ => ?_)).trans hR)
  have havg := avg41_eq_72M_splitInd (routingOfPerm σ) (isRouting6_routingOfPerm σ)
  have havgC : (avg41 (routingOfPerm σ) : ℂ) = (72000000 : ℂ) *
    (splitInd (routingOfPerm σ) : ℂ) := by
    have := congr_arg (Int.cast (R := ℂ)) havg
    simpa [Int.cast_mul] using this
  unfold avg41 at havgC
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_ofNat] at havgC
  simp only [termSplit, term51, term42, term33]
  calc
    (72000000 : ℂ) * ((splitInd (routingOfPerm σ) : ℂ) * permForm σ (sixPacket X) (sixPacket X))
      = ((72000000 : ℂ) * (splitInd (routingOfPerm σ) : ℂ)) *
        permForm σ (sixPacket X) (sixPacket X) := by ring
    _ = (10 * ∑ k : Fin 6, (q51 (conjPerm (subset51 k) (routingOfPerm σ)) : ℂ) +
         4 * ∑ k : Fin 15, (q42 (conjPerm (subset42 k) (routingOfPerm σ)) : ℂ) +
         3 * ∑ k : Fin 20, (q33 (conjPerm (subset33 k) (routingOfPerm σ)) : ℂ)) *
        permForm σ (sixPacket X) (sixPacket X) := by rw [← havgC]
    _ = 10 * ∑ k : Fin 6, (q51 (conjPerm (subset51 k) (routingOfPerm σ)) : ℂ) *
          permForm σ (sixPacket X) (sixPacket X) +
        4 * ∑ k : Fin 15, (q42 (conjPerm (subset42 k) (routingOfPerm σ)) : ℂ) *
          permForm σ (sixPacket X) (sixPacket X) +
        3 * ∑ k : Fin 20, (q33 (conjPerm (subset33 k) (routingOfPerm σ)) : ℂ) *
          permForm σ (sixPacket X) (sixPacket X) := by
      simp only [add_mul, mul_assoc, Finset.sum_mul]

/-- **Master `1,200,000 * 720` 3-Channel Complex Gram Transfer Identity over All `41 = 6 + 15 + 20`
    Bent Subsets.** -/
theorem transfer_identity_864M (X : Matrix (Fin 12) (Fin 12) ℂ) :
    ((1200000 : ℂ) * 720) * ((Xᴴ * X).permanent - (blockPerm6x2 (Xᴴ * X)).permanent) =
      120 * (∑ k : Fin 6, bentForm51 (symBentPacket51 X (subset51 k)) (symBentPacket51 X (subset51
      k))) +
      48 * (∑ k : Fin 15, bentForm42 (symBentPacket42 X (subset42 k)) (symBentPacket42 X (subset42
      k))) +
      36 * (∑ k : Fin 20, bentForm33 (symBentPacket33 X (subset33 k))
        (symBentPacket33 X (subset33 k))) := by
  have h12 : ((1200000 : ℂ) * 720) = 12 * 72000000 := by norm_num
  rw [h12, mul_assoc, transfer_identity_72M X]
  ring

/-- **Master Full 720-Element `S_6`-Averaged 3-Channel Complex Gram Transfer Identity.** -/
theorem transfer_identity_864M_S6 (X : Matrix (Fin 12) (Fin 12) ℂ) :
    ((1200000 : ℂ) * 720) * ((Xᴴ * X).permanent - (blockPerm6x2 (Xᴴ * X)).permanent) =
      ∑ π : Perm (Fin 6),
        (bentForm51 (symBentPacket51 X π) (symBentPacket51 X π) +
         bentForm42 (symBentPacket42 X π) (symBentPacket42 X π) +
         bentForm33 (symBentPacket33 X π) (symBentPacket33 X π)) := by
  have h51 : ∀ π : Perm (Fin 6),
      bentForm51 (symBentPacket51 X π) (symBentPacket51 X π) =
        Finset.univ.sum (term51S6 X π) := fun π =>
    (bentChannelForm_symBentPacket_eq_sum (by omega : 5 + 1 =
      6) q51 (fun M _ _ hL hR => q51_inv M hL hR) X π).trans
      (Finset.sum_congr rfl fun _ _ => rfl)
  have h42 : ∀ π : Perm (Fin 6),
      bentForm42 (symBentPacket42 X π) (symBentPacket42 X π) =
        Finset.univ.sum (term42S6 X π) := fun π =>
    (bentChannelForm_symBentPacket_eq_sum (by omega : 4 + 2 =
      6) q42 (fun M _ _ hL hR => q42_inv M hL hR) X π).trans
      (Finset.sum_congr rfl fun _ _ => rfl)
  have h33 : ∀ π : Perm (Fin 6),
      bentForm33 (symBentPacket33 X π) (symBentPacket33 X π) =
        Finset.univ.sum (term33S6 X π) := fun π =>
    (bentChannelForm_symBentPacket_eq_sum (by omega : 3 + 3 =
      6) q33 (fun M _ _ hL hR => q33_inv M hL hR) X π).trans
      (Finset.sum_congr rfl fun _ _ => rfl)
  have hL : ((1200000 : ℂ) * 720) * ((Xᴴ * X).permanent - (blockPerm6x2 (Xᴴ * X)).permanent) =
      ((1200000 : ℂ) * 720) * Finset.univ.sum (termSplit X) :=
    congr_arg (((1200000 : ℂ) * 720) * ·)
      ((permanent_sub_blockPerm6x2_eq_sum_split X).trans (Finset.sum_congr rfl fun _ _ => rfl))
  have hR :
      (∑ π : Perm (Fin 6),
        (Finset.univ.sum (term51S6 X π) + Finset.univ.sum (term42S6 X π) + Finset.univ.sum (term33S6
        X π))) =
      ∑ π : Perm (Fin 6),
        (bentForm51 (symBentPacket51 X π) (symBentPacket51 X π) +
         bentForm42 (symBentPacket42 X π) (symBentPacket42 X π) +
         bentForm33 (symBentPacket33 X π) (symBentPacket33 X π)) :=
    Finset.sum_congr rfl fun π _ =>
      congrArg₂ (· + ·) (congrArg₂ (· + ·) (h51 π).symm (h42 π).symm) (h33 π).symm
  refine hL.trans ((sum_s6_three_channels_eq Finset.univ ((1200000 : ℂ) * 720)
    (termSplit X) (term51S6 X) (term42S6 X) (term33S6 X) (fun σ => ?_)).trans hR)
  have havg := avgS6_eq_864M_splitInd (routingOfPerm σ) (isRouting6_routingOfPerm σ)
  have havgC : (avgS6 (routingOfPerm σ) : ℂ) = ((1200000 : ℂ) * 720) *
    (splitInd (routingOfPerm σ) : ℂ) := by
    have := congr_arg (Int.cast (R := ℂ)) havg
    have h864 : (864000000 : ℂ) = (1200000 : ℂ) * 720 := by norm_num
    simpa [Int.cast_mul, h864] using this
  unfold avgS6 at havgC
  simp only [Int.cast_sum, Int.cast_add] at havgC
  simp only [termSplit, term51S6, term42S6, term33S6]
  calc
    ((1200000 : ℂ) * 720) * ((splitInd (routingOfPerm σ) : ℂ) * permForm σ (sixPacket X) (sixPacket
    X))
      = (((1200000 : ℂ) * 720) * (splitInd (routingOfPerm σ) : ℂ)) *
        permForm σ (sixPacket X) (sixPacket X) := by ring
    _ = (∑ π : Perm (Fin 6), ((q51 (conjPerm π (routingOfPerm σ)) : ℂ) +
          (q42 (conjPerm π (routingOfPerm σ)) : ℂ) +
          (q33 (conjPerm π (routingOfPerm σ)) : ℂ))) * permForm σ (sixPacket X) (sixPacket X) := by
            rw [← havgC]
    _ = ∑ π : Perm (Fin 6),
          ((q51 (conjPerm π (routingOfPerm σ)) : ℂ) * permForm σ (sixPacket X) (sixPacket X) +
           (q42 (conjPerm π (routingOfPerm σ)) : ℂ) * permForm σ (sixPacket X) (sixPacket X) +
           (q33 (conjPerm π (routingOfPerm σ)) : ℂ) * permForm σ (sixPacket X) (sixPacket X)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun π _ => by ring

end Marcus62

end

end Papers.marcus_m6k2_all_rank
