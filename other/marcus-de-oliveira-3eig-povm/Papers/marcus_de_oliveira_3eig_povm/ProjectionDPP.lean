module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "The Complete 3 x 3 Three-Outcome POVM Minor Polytope, All (r_1, r_2, r_3) x (N
- 3, 1, 1, 1)
Complex Normal Marcus-de Oliveira Conjecture, and Universal m-Way Projection-DPP Dominance",
Hexagon 2612.01995v1 (2026), https://hexagonmath.org/2612.01995v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/marcus-de-oliveira-3eig-povm-lean/tree/567b8a38ae443b364d07a65a067eb681b2d32572
Changes: ported to Lean 4 v4.37.0 and PaperLib module layout under
Papers.marcus_de_oliveira_3eig_povm,
removed set_option directives, and split large modules to satisfy the 1,500-line file limit.
-/

public import Papers.marcus_de_oliveira_3eig_povm.ExteriorAlgebra

/-!
# Theorem 1: Universal `m`-way cross-intersecting projection-DPP inequality

Proves `mway_cross_intersecting_projection_dpp`: pairwise cross-intersecting families for
orthogonal projection determinantal point processes have total probability at most `1`.
-/

namespace Papers.marcus_de_oliveira_3eig_povm

@[expose] public section

open scoped Matrix BigOperators ComplexOrder

noncomputable section

namespace DPPAndSharpness

/-! ### Section 2: Theorem 1 — Universal $m$-Way Pairwise Cross-Intersecting Projection-DPP -/

section Theorem1

variable {n : ℕ}

/-- Coordinate formula for `extWedge (extBasis I) ω`. -/
private lemma extWedge_extBasis_left_apply (I : Finset (Fin n)) (ω : Finset (Fin n) → ℂ)
    (U : Finset (Fin n)) :
    extWedge (extBasis I) ω U = if I ⊆ U then mergeSign I (U \ I) * ω (U \ I) else 0 := by
  unfold extWedge extBasis
  have h0 : ∀ S ∈ U.powerset, mergeSign S (U \ S) * (if S = I then 1 else 0) * ω (U \ S) =
      if S = I then mergeSign I (U \ I) * ω (U \ I) else 0 := fun S _ => by
    by_cases hSI : S = I <;> simp [hSI]
  rw [Finset.sum_congr rfl h0, Finset.sum_ite_eq']
  by_cases hIU : I ⊆ U <;> simp [hIU]

/-- Coordinate formula for `extWedge ω (extBasis J)`. -/
private lemma extWedge_extBasis_right_apply (J : Finset (Fin n)) (ω : Finset (Fin n) → ℂ)
    (U : Finset (Fin n)) :
    extWedge ω (extBasis J) U = if J ⊆ U then mergeSign (U \ J) J * ω (U \ J) else 0 := by
  unfold extWedge extBasis
  have h0 : ∀ S ∈ U.powerset, mergeSign S (U \ S) * ω S * (if U \ S = J then 1 else 0) =
      if S = U \ J ∧ J ⊆ U then mergeSign (U \ J) J * ω (U \ J) else 0 := fun S hS => by
    by_cases h1 : U \ S = J
    · have hJU : J ⊆ U := h1 ▸ Finset.sdiff_subset
      have hSU : S = U \ J := by
        rw [← h1, Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS)]
      simp [hJU, hSU]
    · have h2 : ¬ (S = U \ J ∧ J ⊆ U) := fun ⟨hSJ, hJU⟩ =>
        h1 (by rw [hSJ, Finset.sdiff_sdiff_eq_self hJU])
      simp [h1, h2]
  rw [Finset.sum_congr rfl h0]
  by_cases hJU : J ⊆ U
  · simp only [hJU, and_true, ↓reduceIte, Finset.sum_ite_eq',
      Finset.mem_powerset.mpr Finset.sdiff_subset]
  · simp [hJU]

/-- Norm contraction `‖e_I ∧ ω‖² ≤ ‖ω‖²`. -/
private lemma extNormSq_extWedge_extBasis_left_le (I : Finset (Fin n)) (ω : Finset (Fin n) → ℂ) :
    extNormSq (extWedge (extBasis I) ω) ≤ extNormSq ω := by
  unfold extNormSq
  have h1 : ∀ U : Finset (Fin n), Complex.normSq (extWedge (extBasis I) ω U) =
      if I ⊆ U then Complex.normSq (ω (U \ I)) else 0 := fun U => by
    rw [extWedge_extBasis_left_apply I ω U]
    by_cases hIU : I ⊆ U
    · have hms : Complex.normSq (mergeSign I (U \ I)) = 1 :=
        Complex.ofReal_injective (by
          rw [← Complex.mul_conj, ← Complex.star_def, mergeSign_star, mergeSign_mul_self,
              Complex.ofReal_one])
      simp [hIU, map_mul, hms]
    · simp [hIU]
  simp_rw [h1, ← Finset.sum_filter]
  have hbij : ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) => I ⊆ U),
        Complex.normSq (ω (U \ I)) =
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => Disjoint I T),
        Complex.normSq (ω T) := by
    refine Finset.sum_nbij' (fun U => U \ I) (fun T => I ∪ T) ?_ ?_ ?_ ?_ ?_
    · intro U _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_sdiff⟩
    · intro T _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩
    · intro U hU; exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hU).2
    · intro T hT; exact Finset.union_sdiff_cancel_left (Finset.mem_filter.mp hT).2
    · intro _ _; rfl
  rw [hbij]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => Complex.normSq_nonneg _)

/-- Norm contraction `‖ω ∧ e_J‖² ≤ ‖ω‖²`. -/
private lemma extNormSq_extWedge_extBasis_right_le (J : Finset (Fin n)) (ω : Finset (Fin n) → ℂ) :
    extNormSq (extWedge ω (extBasis J)) ≤ extNormSq ω := by
  unfold extNormSq
  have h1 : ∀ U : Finset (Fin n), Complex.normSq (extWedge ω (extBasis J) U) =
      if J ⊆ U then Complex.normSq (ω (U \ J)) else 0 := fun U => by
    rw [extWedge_extBasis_right_apply J ω U]
    by_cases hJU : J ⊆ U
    · have hms : Complex.normSq (mergeSign (U \ J) J) = 1 :=
        Complex.ofReal_injective (by
          rw [← Complex.mul_conj, ← Complex.star_def, mergeSign_star, mergeSign_mul_self,
              Complex.ofReal_one])
      simp [hJU, map_mul, hms]
    · simp [hJU]
  simp_rw [h1, ← Finset.sum_filter]
  have hbij : ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) => J ⊆ U),
        Complex.normSq (ω (U \ J)) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => Disjoint S J),
        Complex.normSq (ω S) := by
    refine Finset.sum_nbij' (fun U => U \ J) (fun S => S ∪ J) ?_ ?_ ?_ ?_ ?_
    · intro U _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.sdiff_disjoint⟩
    · intro S _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right⟩
    · intro U hU; exact Finset.sdiff_union_of_subset (Finset.mem_filter.mp hU).2
    · intro S hS; exact Finset.union_sdiff_cancel_right (Finset.mem_filter.mp hS).2
    · intro _ _; rfl
  rw [hbij]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => Complex.normSq_nonneg _)

/-- Hit components of degree-homogeneous remainders annihilate the complementary basis blades. -/
private lemma dpp_step_hit_vanish {I J : Finset (Fin n)} {ωA ωB : Finset (Fin n) → ℂ}
    (hωA_I : ωA I = 0) (hωB_J : ωB J = 0)
    (hωA_deg : ∀ S, S.card ≠ I.card → ωA S = 0)
    (hωB_deg : ∀ T, T.card ≠ J.card → ωB T = 0) :
    extWedge (restrictSet (I ∪ J).powerset ωA) (extBasis J) = 0 ∧
    extWedge (extBasis I) (restrictSet (I ∪ J).powerset ωB) = 0 := by
  let hitSet : Finset (Finset (Fin n)) := (I ∪ J).powerset
  constructor
  · funext U; unfold extWedge extBasis
    refine Finset.sum_eq_zero fun S hS => ?_
    by_cases hSJ : U \ S = J
    · by_cases hSh : S ∈ hitSet
      · by_cases hSI : S = I
        · subst hSI; simp [restrictSet, hωA_I]
        · by_cases hcard : S.card = I.card
          · exfalso
            have hdisjSJ : Disjoint S J := hSJ ▸ Finset.disjoint_sdiff
            have hsubI : S ⊆ I := by
              intro x hx
              rcases Finset.mem_union.mp (Finset.mem_powerset.mp hSh hx) with hxI | hxJ
              · exact hxI
              · exact absurd hxJ (Finset.disjoint_left.mp hdisjSJ hx)
            exact hSI (Finset.eq_of_subset_of_card_le hsubI (le_of_eq hcard.symm))
          · simp [restrictSet, hωA_deg S hcard]
      · dsimp only [hitSet] at hSh; simp [restrictSet, hSh]
    · simp [hSJ]
  · funext U; unfold extWedge extBasis
    refine Finset.sum_eq_zero fun S hS => ?_
    by_cases hSI : S = I
    · subst hSI
      set T := U \ S
      by_cases hTh : T ∈ hitSet
      · by_cases hTJ : T = J
        · rw [hTJ]; simp [restrictSet, hωB_J]
        · by_cases hcard : T.card = J.card
          · exfalso
            have hdisjIT : Disjoint S T := Finset.disjoint_sdiff
            have hsubJ : T ⊆ J := by
              intro x hx
              rcases Finset.mem_union.mp (Finset.mem_powerset.mp hTh hx) with hxI | hxJ
              · exact absurd hx (Finset.disjoint_left.mp hdisjIT hxI)
              · exact hxJ
            exact hTJ (Finset.eq_of_subset_of_card_le hsubJ (le_of_eq hcard.symm))
          · simp [restrictSet, hωB_deg T hcard]
      · dsimp only [hitSet] at hTh; simp [restrictSet, hTh]
    · simp [hSI]

/-- Cross-term bound `2 α β ≤ ‖ωAh‖² + ‖ωBh‖²` from the `I ∪ J` coordinate of `pA ∧ pB = 0`. -/
private lemma dpp_step_cross_bound {I J : Finset (Fin n)} (hIJ : Disjoint I J)
    {pA pB : Finset (Fin n) → ℂ} {α β : ℝ}
    (hpA_I : pA I = (α : ℂ)) (hpB_J : pB J = (β : ℂ)) (hcross : extWedge pA pB = 0) :
    let hitSet : Finset (Finset (Fin n)) := (I ∪ J).powerset
    let ωA : Finset (Fin n) → ℂ := fun S => pA S - (α : ℂ) * extBasis I S
    let ωB : Finset (Fin n) → ℂ := fun T => pB T - (β : ℂ) * extBasis J T
    2 * α * β ≤ extNormSq (restrictSet hitSet ωA) + extNormSq (restrictSet hitSet ωB) := by
  intro hitSet ωA ωB
  let ωAh : Finset (Fin n) → ℂ := restrictSet hitSet ωA
  let ωBh : Finset (Fin n) → ℂ := restrictSet hitSet ωB
  have hzero := congrFun hcross (I ∪ J)
  simp only [Pi.zero_apply] at hzero
  unfold extWedge at hzero
  have hI_mem : I ∈ (I ∪ J).powerset := Finset.mem_powerset.mpr Finset.subset_union_left
  rw [← Finset.add_sum_erase _ _ hI_mem, Finset.union_sdiff_cancel_left hIJ, hpA_I, hpB_J]
    at hzero
  have hsum_eq : (α : ℂ) * (β : ℂ) =
      -(mergeSign I J) * ∑ S ∈ (I ∪ J).powerset.erase I,
        mergeSign S ((I ∪ J) \ S) * ωAh S * ωBh ((I ∪ J) \ S) := by
    have hterm : ∀ S ∈ (I ∪ J).powerset.erase I,
        mergeSign S ((I ∪ J) \ S) * pA S * pB ((I ∪ J) \ S) =
        mergeSign S ((I ∪ J) \ S) * ωAh S * ωBh ((I ∪ J) \ S) := by
      intro S hS
      have hSI : S ≠ I := (Finset.mem_erase.mp hS).1
      have hSmem : S ∈ hitSet := (Finset.mem_erase.mp hS).2
      have hTmem : (I ∪ J) \ S ∈ hitSet := Finset.mem_powerset.mpr Finset.sdiff_subset
      have hTJ : (I ∪ J) \ S ≠ J := fun heq => hSI (by
        have hsub : S ⊆ I ∪ J := Finset.mem_powerset.mp hSmem
        rw [← Finset.sdiff_sdiff_eq_self hsub, heq, Finset.union_sdiff_cancel_right hIJ])
      simp [ωAh, ωBh, ωA, ωB, restrictSet, hSmem, hTmem, extBasis, hSI, hTJ]
    rw [Finset.sum_congr rfl hterm] at hzero
    have hm := congrArg (fun z => mergeSign I J * z) hzero
    simp only [mul_add, mul_zero] at hm
    calc (α : ℂ) * (β : ℂ)
        = (mergeSign I J * mergeSign I J) * ((α : ℂ) * (β : ℂ)) := by
            rw [mergeSign_mul_self, one_mul]
      _ = -(mergeSign I J) * ∑ S ∈ (I ∪ J).powerset.erase I,
            mergeSign S ((I ∪ J) \ S) * ωAh S * ωBh ((I ∪ J) \ S) := by linear_combination hm
  have hre : 2 * (α * β) =
      ∑ S ∈ (I ∪ J).powerset.erase I,
        (-(2 : ℝ) *
          (mergeSign I J * mergeSign S ((I ∪ J) \ S) * ωAh S * ωBh ((I ∪ J) \ S)).re) := by
    have hC := congrArg (fun z : ℂ => 2 * z.re) hsum_eq
    rw [show (2 : ℝ) * ((α : ℂ) * (β : ℂ)).re = 2 * (α * β) by simp] at hC
    rw [hC, Finset.mul_sum, POVM3.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hmul : -(mergeSign I J) * (mergeSign S ((I ∪ J) \ S) * ωAh S * ωBh ((I ∪ J) \ S)) =
        -(mergeSign I J * mergeSign S ((I ∪ J) \ S) * ωAh S * ωBh ((I ∪ J) \ S)) := by ring
    rw [hmul, Complex.neg_re]; ring
  have hpt : ∀ S ∈ (I ∪ J).powerset.erase I,
      -(2 : ℝ) * (mergeSign I J * mergeSign S ((I ∪ J) \ S) * ωAh S * ωBh ((I ∪ J) \ S)).re ≤
      Complex.normSq (ωAh S) + Complex.normSq (ωBh ((I ∪ J) \ S)) := by
    intro S _
    set sgn : ℂ := mergeSign I J * mergeSign S ((I ∪ J) \ S)
    have hsgn_sq : Complex.normSq sgn = 1 := by
      have h1 : sgn * star sgn = 1 := by
        dsimp only [sgn]; rw [star_mul', mergeSign_star, mergeSign_star]
        have hA := mergeSign_mul_self I J
        have hB := mergeSign_mul_self S ((I ∪ J) \ S)
        linear_combination mergeSign S ((I ∪ J) \ S) * mergeSign S ((I ∪ J) \ S) * hA + hB
      exact Complex.ofReal_injective
        (by rw [← Complex.mul_conj, ← Complex.star_def, h1, Complex.ofReal_one])
    have hnn : 0 ≤ Complex.normSq (sgn * ωAh S + star (ωBh ((I ∪ J) \ S))) :=
      Complex.normSq_nonneg _
    have hexp : Complex.normSq (sgn * ωAh S + star (ωBh ((I ∪ J) \ S))) =
        Complex.normSq (ωAh S) + Complex.normSq (ωBh ((I ∪ J) \ S)) +
        2 * (sgn * ωAh S * ωBh ((I ∪ J) \ S)).re := by
      have hns1 : Complex.normSq (sgn * ωAh S) = Complex.normSq (ωAh S) := by
        rw [map_mul, hsgn_sq, one_mul]
      have hadd : ∀ z w : ℂ, Complex.normSq (z + star w) =
          Complex.normSq z + Complex.normSq w + 2 * (z * w).re := fun z w => by
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      rw [hadd, hns1]
    linarith
  have hsum_le := Finset.sum_le_sum hpt
  rw [← hre, Finset.sum_add_distrib] at hsum_le
  have hA_le : ∑ S ∈ (I ∪ J).powerset.erase I, Complex.normSq (ωAh S) ≤ extNormSq ωAh := by
    rw [extNormSq_restrictSet]
    have heq : ∑ S ∈ (I ∪ J).powerset.erase I, Complex.normSq (ωAh S) =
        ∑ S ∈ (I ∪ J).powerset.erase I, Complex.normSq (ωA S) :=
      Finset.sum_congr rfl fun S hS => by
        have hmem : S ∈ hitSet := (Finset.mem_erase.mp hS).2
        simp [ωAh, restrictSet, hmem]
    rw [heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun _ _ _ => Complex.normSq_nonneg _)
  have hB_le :
      ∑ S ∈ (I ∪ J).powerset.erase I, Complex.normSq (ωBh ((I ∪ J) \ S)) ≤ extNormSq ωBh := by
    rw [extNormSq_restrictSet]
    have hbij : ∑ S ∈ (I ∪ J).powerset.erase I, Complex.normSq (ωBh ((I ∪ J) \ S)) =
        ∑ T ∈ (I ∪ J).powerset.erase J, Complex.normSq (ωB T) := by
      refine Finset.sum_nbij' (fun S => (I ∪ J) \ S) (fun T => (I ∪ J) \ T) ?_ ?_ ?_ ?_ ?_
      · intro S hS
        rcases Finset.mem_erase.mp hS with ⟨hSI, hSmem⟩
        exact Finset.mem_erase.mpr ⟨fun heq => hSI (by
          rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hSmem), heq,
              Finset.union_sdiff_cancel_right hIJ]),
          Finset.mem_powerset.mpr Finset.sdiff_subset⟩
      · intro T hT
        rcases Finset.mem_erase.mp hT with ⟨hTJ, hTmem⟩
        exact Finset.mem_erase.mpr ⟨fun heq => hTJ (by
          rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hTmem), heq,
              Finset.union_sdiff_cancel_left hIJ]),
          Finset.mem_powerset.mpr Finset.sdiff_subset⟩
      · intro S hS
        exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_erase.mp hS).2)
      · intro T hT
        exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_erase.mp hT).2)
      · intro S _
        have hmem : (I ∪ J) \ S ∈ hitSet := Finset.mem_powerset.mpr Finset.sdiff_subset
        simp [ωBh, restrictSet, hmem]
    rw [hbij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun _ _ _ => Complex.normSq_nonneg _)
  linarith

/-- Core inductive step in the `f`-basis (`ξ_A = e_I`, `ξ_B = e_J`, `I ∩ J = ∅`). -/
lemma dpp_inductive_step_basis {I J : Finset (Fin n)} (hIJ : Disjoint I J)
    {pA rA pB rB : Finset (Fin n) → ℂ} {α β : ℝ}
    (hpA_deg : ∀ S, S.card ≠ I.card → pA S = 0)
    (hpB_deg : ∀ T, T.card ≠ J.card → pB T = 0)
    (hsumA : ∀ S, pA S + rA S = extBasis I S)
    (hsumB : ∀ T, pB T + rB T = extBasis J T)
    (hα_eq : extInner pA (extBasis I) = (α : ℂ))
    (hβ_eq : extInner pB (extBasis J) = (β : ℂ))
    (hrA_le : extNormSq rA ≤ 1 - α)
    (hrB_le : extNormSq rB ≤ 1 - β)
    (hcross : extWedge pA pB = 0) :
    let ξAB := extWedge (extBasis I) (extBasis J)
    let rAB := extWedge rA rB
    let pAB := fun U => ξAB U - rAB U
    extInner pAB ξAB = ((α + β : ℝ) : ℂ) ∧ extNormSq rAB ≤ 1 - (α + β) := by
  intro ξAB rAB pAB
  have hξAB : ξAB = fun U => mergeSign I J * extBasis (I ∪ J) U := by
    dsimp only [ξAB]; rw [extWedge_extBasis, ite_eq_left hIJ]
  have hpA_I : pA I = (α : ℂ) := by
    have h1 : extInner pA (extBasis I) = star (pA I) := by unfold extInner extBasis; simp
    rw [h1] at hα_eq
    simpa [Complex.star_def, Complex.conj_ofReal] using congrArg star hα_eq
  have hpB_J : pB J = (β : ℂ) := by
    have h1 : extInner pB (extBasis J) = star (pB J) := by unfold extInner extBasis; simp
    rw [h1] at hβ_eq
    simpa [Complex.star_def, Complex.conj_ofReal] using congrArg star hβ_eq
  let ωA : Finset (Fin n) → ℂ := fun S => pA S - (α : ℂ) * extBasis I S
  let ωB : Finset (Fin n) → ℂ := fun T => pB T - (β : ℂ) * extBasis J T
  have hωA_I : ωA I = 0 := by simp [ωA, hpA_I, extBasis]
  have hωB_J : ωB J = 0 := by simp [ωB, hpB_J, extBasis]
  have hrA_eq : ∀ S, rA S = ((1 - α : ℝ) : ℂ) * extBasis I S - ωA S := fun S => by
    have h := hsumA S; dsimp only [ωA]; push_cast; linear_combination h
  have hrB_eq : ∀ T, rB T = ((1 - β : ℝ) : ℂ) * extBasis J T - ωB T := fun T => by
    have h := hsumB T; dsimp only [ωB]; push_cast; linear_combination h
  have hωA_norm : extNormSq ωA ≤ α * (1 - α) := by
    have hrA_n : extNormSq rA = (1 - α) ^ 2 + extNormSq ωA := by
      have hsplit : ∀ S, Complex.normSq (rA S) =
          (if S = I then (1 - α) ^ 2 else 0) + Complex.normSq (ωA S) := fun S => by
        rw [hrA_eq S]
        by_cases hSI : S = I
        · subst hSI
          simp only [extBasis, ↓reduceIte, mul_one, hωA_I, sub_zero, Complex.normSq_ofReal, sq,
            Complex.normSq_zero, add_zero]
        · simp [extBasis, hSI]
      unfold extNormSq; simp_rw [hsplit, Finset.sum_add_distrib]; simp
    nlinarith
  have hωB_norm : extNormSq ωB ≤ β * (1 - β) := by
    have hrB_n : extNormSq rB = (1 - β) ^ 2 + extNormSq ωB := by
      have hsplit : ∀ T, Complex.normSq (rB T) =
          (if T = J then (1 - β) ^ 2 else 0) + Complex.normSq (ωB T) := fun T => by
        rw [hrB_eq T]
        by_cases hTJ : T = J
        · subst hTJ
          simp only [extBasis, ↓reduceIte, mul_one, hωB_J, sub_zero, Complex.normSq_ofReal, sq,
            Complex.normSq_zero, add_zero]
        · simp [extBasis, hTJ]
      unfold extNormSq; simp_rw [hsplit, Finset.sum_add_distrib]; simp
    nlinarith
  let hitSet : Finset (Finset (Fin n)) := (I ∪ J).powerset
  let ωAh : Finset (Fin n) → ℂ := restrictSet hitSet ωA
  let ωAm : Finset (Fin n) → ℂ := fun S => ωA S - ωAh S
  let ωBh : Finset (Fin n) → ℂ := restrictSet hitSet ωB
  let ωBm : Finset (Fin n) → ℂ := fun T => ωB T - ωBh T
  have hωA_pyth : extNormSq ωA = extNormSq ωAh + extNormSq ωAm := by
    unfold extNormSq; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => by
      by_cases hS : S ∈ hitSet <;> simp [ωAh, ωAm, restrictSet, hS]
  have hωB_pyth : extNormSq ωB = extNormSq ωBh + extNormSq ωBm := by
    unfold extNormSq; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ => by
      by_cases hT : T ∈ hitSet <;> simp [ωBh, ωBm, restrictSet, hT]
  have ⟨hωAh_J, hI_ωBh⟩ := dpp_step_hit_vanish hωA_I hωB_J
    (fun S hS => by
      have hne : S ≠ I := fun h => hS (congrArg Finset.card h)
      simp [ωA, hpA_deg S hS, extBasis, hne])
    (fun T hT => by
      have hne : T ≠ J := fun h => hT (congrArg Finset.card h)
      simp [ωB, hpB_deg T hT, extBasis, hne])
  have hrAB_decomp : ∀ U, rAB U =
      ((1 - α - β : ℝ) : ℂ) * ξAB U - extWedge (extBasis I) ωBm U -
        extWedge ωAm (extBasis J) U := by
    have h1 : rAB = fun U => ξAB U - extWedge (extBasis I) pB U - extWedge pA (extBasis J) U := by
      have hrA' : rA = fun S => extBasis I S - pA S :=
        funext fun S => by linear_combination hsumA S
      have hrB' : rB = fun T => extBasis J T - pB T :=
        funext fun T => by linear_combination hsumB T
      dsimp only [rAB]
      rw [hrA', hrB', extWedge_sub_left, extWedge_sub_right, extWedge_sub_right, hcross]
      funext U; simp [ξAB]
    have hpA_w : pA = fun S => (α : ℂ) * extBasis I S + ωAh S + ωAm S :=
      funext fun S => by dsimp only [ωA, ωAm]; ring
    have hpB_w : pB = fun T => (β : ℂ) * extBasis J T + ωBh T + ωBm T :=
      funext fun T => by dsimp only [ωB, ωBm]; ring
    intro U
    rw [h1, hpA_w, hpB_w]; dsimp only
    have he1 : extWedge (extBasis I) (fun T => (β : ℂ) * extBasis J T + ωBh T + ωBm T) U =
        (β : ℂ) * ξAB U + extWedge (extBasis I) ωBm U := by
      rw [extWedge_add_right, extWedge_add_right, extWedge_smul_right, hI_ωBh]; simp [ξAB]
    have he2 : extWedge (fun S => (α : ℂ) * extBasis I S + ωAh S + ωAm S) (extBasis J) U =
        (α : ℂ) * ξAB U + extWedge ωAm (extBasis J) U := by
      rw [extWedge_add_left, extWedge_add_left, extWedge_smul_left, hωAh_J]; simp [ξAB]
    rw [he1, he2]; push_cast; ring
  have hI_ωBm_zero_IJ : extWedge (extBasis I) ωBm (I ∪ J) = 0 := by
    rw [extWedge_extBasis_left_apply, ite_eq_left Finset.subset_union_left,
      Finset.union_sdiff_cancel_left hIJ]
    have hJhit : J ∈ hitSet := Finset.mem_powerset.mpr Finset.subset_union_right
    simp [ωBm, ωBh, restrictSet, hJhit]
  have hωAm_J_zero_IJ : extWedge ωAm (extBasis J) (I ∪ J) = 0 := by
    rw [extWedge_extBasis_right_apply, ite_eq_left Finset.subset_union_right,
      Finset.union_sdiff_cancel_right hIJ]
    have hIhit : I ∈ hitSet := Finset.mem_powerset.mpr Finset.subset_union_left
    simp [ωAm, ωAh, restrictSet, hIhit]
  have hdisj_miss : ∀ U, extWedge (extBasis I) ωBm U = 0 ∨ extWedge ωAm (extBasis J) U = 0 := by
    intro U
    by_cases hIU : I ⊆ U
    · by_cases hJU : J ⊆ U
      · left; rw [extWedge_extBasis_left_apply, ite_eq_left hIU]
        by_cases hcard : (U \ I).card = J.card
        · have hJsub : J ⊆ U \ I := fun x hx =>
            Finset.mem_sdiff.mpr ⟨hJU hx, fun hxI => Finset.disjoint_left.mp hIJ hxI hx⟩
          have heq : U \ I = J := (Finset.eq_of_subset_of_card_le hJsub (le_of_eq hcard)).symm
          rw [heq]; simp [ωBm, ωBh, restrictSet, hitSet]
        · have hne : U \ I ≠ J := fun h => hcard (congrArg Finset.card h)
          have h0 : ωB (U \ I) = 0 := by simp [ωB, hpB_deg (U \ I) hcard, extBasis, hne]
          simp [ωBm, ωBh, restrictSet, h0]
      · right; rw [extWedge_extBasis_right_apply, ite_eq_right hJU]
    · left; rw [extWedge_extBasis_left_apply, ite_eq_right hIU]
  have hI1 : extInner pAB ξAB = ((α + β : ℝ) : ℂ) := by
    have hr_inner : extInner rAB ξAB = ((1 - α - β : ℝ) : ℂ) := by
      rw [hξAB]; unfold extInner extBasis
      have h0 : ∀ U : Finset (Fin n),
          star (rAB U) * (mergeSign I J * if U = I ∪ J then 1 else 0) =
          if U = I ∪ J then star (rAB (I ∪ J)) * mergeSign I J else 0 := fun U => by
        by_cases hU : U = I ∪ J <;> simp [hU]
      simp only [h0, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hrAB_decomp (I ∪ J), hI_ωBm_zero_IJ, hωAm_J_zero_IJ, hξAB]
      simp only [extBasis, ↓reduceIte, mul_one, sub_zero, star_mul', mergeSign_star,
        Complex.star_def, Complex.conj_ofReal]
      calc ((1 - α - β : ℝ) : ℂ) * mergeSign I J * mergeSign I J
          = ((1 - α - β : ℝ) : ℂ) * (mergeSign I J * mergeSign I J) := by ring
        _ = ((1 - α - β : ℝ) : ℂ) := by rw [mergeSign_mul_self, mul_one]
    have hξ_norm : extInner ξAB ξAB = 1 := by
      rw [hξAB]; unfold extInner extBasis
      have h0 : ∀ U : Finset (Fin n),
          star (mergeSign I J * if U = I ∪ J then 1 else 0) *
            (mergeSign I J * if U = I ∪ J then 1 else 0) =
          if U = I ∪ J then 1 else 0 := fun U => by
        by_cases hU : U = I ∪ J
        · simp [hU, mergeSign_star, mergeSign_mul_self]
        · simp [hU]
      simp_rw [h0]; simp
    dsimp only [pAB]
    rw [extInner_sub_left, hξ_norm, hr_inner]; push_cast; ring
  have h2ab : 2 * α * β ≤ extNormSq ωAh + extNormSq ωBh :=
    dpp_step_cross_bound hIJ hpA_I hpB_J hcross
  have hI2 : extNormSq rAB ≤ 1 - (α + β) := by
    have hnorm_sum : extNormSq rAB =
        (1 - α - β) ^ 2 + extNormSq (extWedge (extBasis I) ωBm) +
        extNormSq (extWedge ωAm (extBasis J)) := by
      have hpt : ∀ U : Finset (Fin n), Complex.normSq (rAB U) =
          (if U = I ∪ J then (1 - α - β) ^ 2 else 0) +
          Complex.normSq (extWedge (extBasis I) ωBm U) +
          Complex.normSq (extWedge ωAm (extBasis J) U) := by
        intro U; rw [hrAB_decomp U]
        by_cases hU : U = I ∪ J
        · subst hU; rw [hI_ωBm_zero_IJ, hωAm_J_zero_IJ, hξAB]
          have hms : Complex.normSq (mergeSign I J) = 1 :=
            Complex.ofReal_injective (by
              rw [← Complex.mul_conj, ← Complex.star_def, mergeSign_star, mergeSign_mul_self,
                  Complex.ofReal_one])
          simp only [extBasis, ↓reduceIte, mul_one, sub_zero, map_zero, add_zero, map_mul, hms,
            Complex.normSq_ofReal]
          ring
        · have hξ0 : ξAB U = 0 := by rw [hξAB]; simp [extBasis, hU]
          rw [hξ0, mul_zero, zero_sub, ite_eq_right hU, zero_add]
          rcases hdisj_miss U with h1 | h2
          · rw [h1]; simp
          · rw [h2]; simp
      unfold extNormSq; simp_rw [hpt, Finset.sum_add_distrib]; simp
    have hnorm_B := extNormSq_extWedge_extBasis_left_le I ωBm
    have hnorm_A := extNormSq_extWedge_extBasis_right_le J ωAm
    nlinarith [hnorm_sum, hnorm_A, hnorm_B, hωA_pyth, hωB_pyth, hωA_norm, hωB_norm, h2ab]
  exact ⟨hI1, hI2⟩

/-- Unitary complementary minor norm equality (`|det(Q_{S, I})|² = |det(Q_{Sᶜ, Iᶜ})|²`). -/
lemma unitary_complementary_minor_normSq {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q * Qᴴ = 1)
    {r : ℕ} (S I : Finset (Fin n)) (hS : S.card = r) (hI : I.card = r) :
    Complex.normSq (submat Q S I hS hI).det =
      Complex.normSq (submat (r := n - r) Q Sᶜ Iᶜ (by rw [Finset.card_compl, Fintype.card_fin, hS])
        (by rw [Finset.card_compl, Fintype.card_fin, hI])).det := by
  have hSc : Sᶜ.card = n - r := by rw [Finset.card_compl, Fintype.card_fin, hS]
  have hIc : Iᶜ.card = n - r := by rw [Finset.card_compl, Fintype.card_fin, hI]
  let eS : Fin r ⊕ Fin (n - r) ≃ Fin n :=
    { toFun := Sum.elim (fun i => (S.orderIsoOfFin hS i).val)
        (fun j => (Sᶜ.orderIsoOfFin hSc j).val)
      invFun := fun x => if hx : x ∈ S then Sum.inl ((S.orderIsoOfFin hS).symm ⟨x, hx⟩)
                         else Sum.inr ((Sᶜ.orderIsoOfFin hSc).symm ⟨x, Finset.mem_compl.mpr hx⟩)
      left_inv := fun x => by cases x with
        | inl i =>
          dsimp only [Sum.elim]
          rw [dite_eq_left (S.orderIsoOfFin hS i).property]
          congr 1; exact (S.orderIsoOfFin hS).symm_apply_apply i
        | inr j =>
          dsimp only [Sum.elim]
          have hnot : (Sᶜ.orderIsoOfFin hSc j).val ∉ S :=
            Finset.mem_compl.mp (Sᶜ.orderIsoOfFin hSc j).property
          rw [dite_eq_right hnot]
          congr 1; exact (Sᶜ.orderIsoOfFin hSc).symm_apply_apply j
      right_inv := fun x => by
        dsimp only [Sum.elim]
        by_cases hx : x ∈ S
        · rw [dite_eq_left hx]; simp
        · rw [dite_eq_right hx]; simp }
  let eI : Fin r ⊕ Fin (n - r) ≃ Fin n :=
    { toFun := Sum.elim (fun i => (I.orderIsoOfFin hI i).val)
        (fun j => (Iᶜ.orderIsoOfFin hIc j).val)
      invFun := fun x => if hx : x ∈ I then Sum.inl ((I.orderIsoOfFin hI).symm ⟨x, hx⟩)
                         else Sum.inr ((Iᶜ.orderIsoOfFin hIc).symm ⟨x, Finset.mem_compl.mpr hx⟩)
      left_inv := fun x => by cases x with
        | inl i =>
          dsimp only [Sum.elim]
          rw [dite_eq_left (I.orderIsoOfFin hI i).property]
          congr 1; exact (I.orderIsoOfFin hI).symm_apply_apply i
        | inr j =>
          dsimp only [Sum.elim]
          have hnot : (Iᶜ.orderIsoOfFin hIc j).val ∉ I :=
            Finset.mem_compl.mp (Iᶜ.orderIsoOfFin hIc j).property
          rw [dite_eq_right hnot]
          congr 1; exact (Iᶜ.orderIsoOfFin hIc).symm_apply_apply j
      right_inv := fun x => by
        dsimp only [Sum.elim]
        by_cases hx : x ∈ I
        · rw [dite_eq_left hx]; simp
        · rw [dite_eq_right hx]; simp }
  let A : Matrix (Fin r) (Fin r) ℂ := submat Q S I hS hI
  let B : Matrix (Fin r) (Fin (n - r)) ℂ :=
    fun i k => Q (S.orderIsoOfFin hS i).val (Iᶜ.orderIsoOfFin hIc k).val
  let C : Matrix (Fin (n - r)) (Fin r) ℂ :=
    fun k j => Q (Sᶜ.orderIsoOfFin hSc k).val (I.orderIsoOfFin hI j).val
  let D : Matrix (Fin (n - r)) (Fin (n - r)) ℂ := submat Q Sᶜ Iᶜ hSc hIc
  let V : Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) ℂ := Q.submatrix eS eI
  have hV_blk : V = Matrix.fromBlocks A B C D := by ext x y; cases x <;> cases y <;> rfl
  have hV_unit : V * Vᴴ = 1 := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    simp only [V, Matrix.submatrix_apply]
    have hsum := Fintype.sum_equiv eI (fun z => Q (eS x) (eI z) * star (Q (eS y) (eI z)))
      (fun k => Q (eS x) k * Qᴴ k (eS y)) (fun _ => rfl)
    rw [hsum]
    have hm : ∑ k : Fin n, Q (eS x) k * Qᴴ k (eS y) = (Q * Qᴴ) (eS x) (eS y) := rfl
    rw [hm, hQ, Matrix.one_apply]
    simp [eS.injective.eq_iff]
  have hblk_eq : Matrix.fromBlocks A B C D * Matrix.fromBlocks Aᴴ Cᴴ Bᴴ Dᴴ =
      Matrix.fromBlocks 1 0 0 1 := by
    rw [← Matrix.fromBlocks_conjTranspose, ← hV_blk, hV_unit, Matrix.fromBlocks_one]
  rw [Matrix.fromBlocks_multiply] at hblk_eq
  have h11 : A * Aᴴ + B * Bᴴ = 1 := by
    ext i j; simpa using congrFun (congrFun hblk_eq (Sum.inl i)) (Sum.inl j)
  have h12 : A * Cᴴ + B * Dᴴ = 0 := by
    ext i j; simpa using congrFun (congrFun hblk_eq (Sum.inl i)) (Sum.inr j)
  have hprod : Matrix.fromBlocks A B 0 1 * Vᴴ = Matrix.fromBlocks 1 0 Bᴴ Dᴴ := by
    rw [hV_blk, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, h11, h12]; simp
  have hdet_eq : A.det * Vᴴ.det = star D.det := by
    have h := congrArg Matrix.det hprod
    rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
        Matrix.det_one, Matrix.det_one, mul_one, one_mul, Matrix.det_conjTranspose D] at h
    exact h
  have hVdet_ns : Complex.normSq Vᴴ.det = 1 := by
    have h1 : Vᴴ.det * star Vᴴ.det = 1 := by
      rw [← Matrix.det_conjTranspose, Matrix.conjTranspose_conjTranspose, ← Matrix.det_mul,
          mul_eq_one_comm.mp hV_unit, Matrix.det_one]
    exact Complex.ofReal_injective
      (by rw [← Complex.mul_conj, ← Complex.star_def, h1, Complex.ofReal_one])
  have hns := congrArg Complex.normSq hdet_eq
  rw [map_mul, hVdet_ns, mul_one, Complex.star_def, Complex.normSq_conj] at hns
  exact hns

/-- Helper: `extMap Q` preserves homogeneity of degree `d`. -/
private lemma extMap_deg (Q : Matrix (Fin n) (Fin n) ℂ) {ω : Finset (Fin n) → ℂ} {d : ℕ}
    (hω : ∀ S, S.card ≠ d → ω S = 0) :
    ∀ U, U.card ≠ d → extMap Q ω U = 0 := by
  intro U hU
  unfold extMap
  refine Finset.sum_eq_zero fun T _ => ?_
  by_cases hT : T.card = d
  · have hne : U.card ≠ (colsList Q T).length := by simp [colsList, hT, hU]
    rw [listWedge_eq_zero_of_card_ne _ U hne, mul_zero]
  · rw [hω T hT, zero_mul]

/-- `extWedge` of homogeneous forms of degrees `d₁, d₂` is homogeneous of degree `d₁ + d₂`. -/
private lemma extWedge_deg {ω η : Finset (Fin n) → ℂ} {d₁ d₂ : ℕ}
    (hω : ∀ S, S.card ≠ d₁ → ω S = 0) (hη : ∀ T, T.card ≠ d₂ → η T = 0) :
    ∀ U, U.card ≠ d₁ + d₂ → extWedge ω η U = 0 := by
  intro U hU
  unfold extWedge
  refine Finset.sum_eq_zero fun S hS => ?_
  by_cases h1 : S.card = d₁
  · have h2 : (U \ S).card ≠ d₂ := by
      rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hS), h1]
      have hle : d₁ ≤ U.card := h1 ▸ Finset.card_le_card (Finset.mem_powerset.mp hS)
      omega
    rw [hη (U \ S) h2, mul_zero]
  · rw [hω S h1, mul_zero, zero_mul]

/-- Helper: `extMap Q` scales linearly. -/
private lemma extMap_smul (Q : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (ω : Finset (Fin n) → ℂ) :
    extMap Q (fun S => c * ω S) = fun U => c * extMap Q ω U := by
  funext U; unfold extMap; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => by ring

/-- Complete pairwise orthogonal isometries `V a` into a unitary `Q` with disjoint column blocks
`I a` matching all projection minors `det((V a * (V a)ᴴ)_{T, T}).re = |extMap Q (e_{I a}) T|²`. -/
private lemma mway_dpp_unitary_setup {m' : ℕ}
    (r : Fin (m' + 1) → ℕ) (hsum_r : ∑ a : Fin (m' + 1), r a ≤ n)
    (V : ∀ a : Fin (m' + 1), Matrix (Fin n) (Fin (r a)) ℂ)
    (hV_iso : ∀ a : Fin (m' + 1), (V a)ᴴ * V a = 1)
    (hV_orth : ∀ a b : Fin (m' + 1), a ≠ b → (V a)ᴴ * V b = 0) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℂ) (I : Fin (m' + 1) → Finset (Fin n)),
      Q * Qᴴ = 1 ∧
      (∀ a : Fin (m' + 1), (I a).card = r a) ∧
      (∀ a b : Fin (m' + 1), a ≠ b → Disjoint (I a) (I b)) ∧
      (∀ (a : Fin (m' + 1)) (T : Finset (Fin n)) (hT : T.card = r a),
        (submat (V a * (V a)ᴴ) T T hT hT).det.re =
          Complex.normSq (extMap Q (extBasis (I a)) T)) := by
  classical
  let K := ∑ a : Fin (m' + 1), r a
  have hK_le : K ≤ n := hsum_r
  let eIdx : (Σ a : Fin (m' + 1), Fin (r a)) ≃ Fin K :=
    (Fintype.equivFin _).trans (finCongr (by rw [Fintype.card_sigma]; simp [K]))
  let V_all : Matrix (Fin n) (Fin K) ℂ := fun i col =>
    V (eIdx.symm col).1 i (eIdx.symm col).2
  have hV_all_iso : V_allᴴ * V_all = 1 := by
    ext c₁ c₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    dsimp only [V_all]
    generalize h1 : eIdx.symm c₁ = p₁
    generalize h2 : eIdx.symm c₂ = p₂
    rcases p₁ with ⟨a₁, j₁⟩
    rcases p₂ with ⟨a₂, j₂⟩
    by_cases ha : a₁ = a₂
    · subst ha
      have hEntry := congrFun (congrFun (hV_iso a₁) j₁) j₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hEntry
      have hiff : c₁ = c₂ ↔ j₁ = j₂ := by
        constructor
        · intro hc; subst hc
          have hEq : (⟨a₁, j₁⟩ : Σ a, Fin (r a)) = ⟨a₁, j₂⟩ := h1.symm.trans h2
          exact eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
        · intro hj; subst hj
          exact eIdx.symm.injective (h1.trans h2.symm)
      simpa [hiff] using hEntry
    · have hne : c₁ ≠ c₂ := fun hc => by
        subst hc; exact ha (congrArg Sigma.fst (h1.symm.trans h2))
      have hEntry := congrFun (congrFun (hV_orth a₁ a₂ ha) j₁) j₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply] at hEntry
      simpa [hne] using hEntry
  obtain ⟨Q, hQ, hQ_cols⟩ :=
    MarcusDeOliveira3Eig.exists_unitary_complete_isometry hK_le V_all hV_all_iso
  let colOf (a : Fin (m' + 1)) (j : Fin (r a)) : Fin n :=
    ⟨(eIdx ⟨a, j⟩).val, lt_of_lt_of_le (eIdx ⟨a, j⟩).isLt hK_le⟩
  have hcolOf_inj : ∀ {a₁ a₂ : Fin (m' + 1)} {j₁ : Fin (r a₁)} {j₂ : Fin (r a₂)},
      colOf a₁ j₁ = colOf a₂ j₂ → (⟨a₁, j₁⟩ : Σ a, Fin (r a)) = ⟨a₂, j₂⟩ := by
    intro a₁ a₂ j₁ j₂ h
    exact eIdx.injective (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
  let I (a : Fin (m' + 1)) : Finset (Fin n) := Finset.univ.image (colOf a)
  have hI_card : ∀ a : Fin (m' + 1), (I a).card = r a := fun a => by
    dsimp only [I]
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ h =>
      eq_of_heq (Sigma.mk.inj_iff.mp (hcolOf_inj h)).2), Finset.card_univ, Fintype.card_fin]
  have hI_disj : ∀ a b : Fin (m' + 1), a ≠ b → Disjoint (I a) (I b) := fun a b hab => by
    rw [Finset.disjoint_left]
    intro x hxa hxb
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hxa
    obtain ⟨j₂, _, hj₂⟩ := Finset.mem_image.mp hxb
    exact hab (congrArg Sigma.fst (hcolOf_inj hj₂)).symm
  have hQ_colOf : ∀ (a : Fin (m' + 1)) (i : Fin n) (j : Fin (r a)),
      Q i (colOf a j) = V a i j := fun a i j => by
    dsimp only [colOf]
    rw [hQ_cols i (eIdx ⟨a, j⟩)]
    change V (eIdx.symm (eIdx ⟨a, j⟩)).1 i (eIdx.symm (eIdx ⟨a, j⟩)).2 = V a i j
    generalize h : eIdx.symm (eIdx ⟨a, j⟩) = p
    have hp : p = ⟨a, j⟩ := h ▸ eIdx.symm_apply_apply ⟨a, j⟩
    subst hp; rfl
  refine ⟨Q, I, hQ, hI_card, hI_disj, fun a T hT => ?_⟩
  have hd := det_submat_proj_eq_normSq_listWedge (V a) T hT
  rw [hd, Complex.ofReal_re, extMap_extBasis, colsList]
  have hTI : T.card = (I a).card := hT.trans (hI_card a).symm
  rw [listWedge_ofFn_eq_det _ T hT, listWedge_ofFn_eq_det _ T hTI]
  let eCol : Fin (r a) ≃ Fin (I a).card :=
    { toFun := fun j => ((I a).orderIsoOfFin rfl).symm
        ⟨colOf a j, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
      invFun := fun k => Classical.choose (Finset.mem_image.mp ((I a).orderIsoOfFin rfl k).property)
      left_inv := fun j => by
        have hmem : colOf a j ∈ I a := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
        have h1 : ((I a).orderIsoOfFin rfl
            (((I a).orderIsoOfFin rfl).symm ⟨colOf a j, hmem⟩)).val = colOf a j := by simp
        have h2 := (Classical.choose_spec (Finset.mem_image.mp ((I a).orderIsoOfFin rfl
            (((I a).orderIsoOfFin rfl).symm ⟨colOf a j, hmem⟩)).property)).2
        exact eq_of_heq (Sigma.mk.inj_iff.mp (hcolOf_inj (h2.trans h1))).2
      right_inv := fun k => by
        have h2 :=
          (Classical.choose_spec (Finset.mem_image.mp ((I a).orderIsoOfFin rfl k).property)).2
        apply ((I a).orderIsoOfFin rfl).injective
        apply Subtype.ext
        simpa using h2 }
  let eIcard : Fin (r a) ≃ Fin (I a).card := finCongr (hI_card a).symm
  let σ : Equiv.Perm (Fin (r a)) := eCol.trans eIcard.symm
  let M_Q : Matrix (Fin (r a)) (Fin (r a)) ℂ :=
    fun i j => Q (T.orderIsoOfFin hT j).val ((I a).orderIsoOfFin rfl (eIcard i)).val
  have hdet_Q : Matrix.det (fun i j : Fin (I a).card =>
        Q (T.orderIsoOfFin hTI j).val ((I a).orderIsoOfFin rfl i).val) = M_Q.det := by
    rw [← Matrix.det_reindex_self eIcard M_Q]
    refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    dsimp only [M_Q]
    simp only [Equiv.apply_symm_apply]
    have hTeq : (T.orderIsoOfFin hT (eIcard.symm j)).val = (T.orderIsoOfFin hTI j).val :=
      orderIsoOfFin_val_congr T T rfl hT hTI (hI_card a).symm (eIcard.symm j) j (by simp [eIcard])
    rw [hTeq]
  have hM_V : (fun i j : Fin (r a) => V a (T.orderIsoOfFin hT j).val i) = M_Q.submatrix σ id := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, σ, Equiv.trans_apply]
    dsimp only [M_Q]
    simp only [Equiv.apply_symm_apply]
    have hcol : ((I a).orderIsoOfFin rfl (eCol i)).val = colOf a i := by simp [eCol]
    rw [hcol, hQ_colOf]
  rw [hdet_Q, hM_V, Matrix.det_permute, map_mul]
  have hsign : Complex.normSq (Equiv.Perm.sign σ : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hsign, one_mul]

/-- Inductive step combining the accumulated `(pt, rt)` on `I_prev` with family `b` on `I b`. -/
private lemma mway_dpp_step {m' : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q * Qᴴ = 1)
    (r : Fin (m' + 1) → ℕ) (I : Fin (m' + 1) → Finset (Fin n))
    (hI_card : ∀ a, (I a).card = r a)
    (ℱ : Fin (m' + 1) → Finset (Finset (Fin n)))
    (hℱ_card : ∀ a, ∀ T ∈ ℱ a, T.card = r a)
    (hcross : ∀ a b, a ≠ b → ∀ S ∈ ℱ a, ∀ T ∈ ℱ b, (S ∩ T).Nonempty)
    {t : ℕ} {b : Fin (m' + 1)} (hb_val : b.val = t + 1)
    {I_prev : Finset (Fin n)} (hdisj_Ib : Disjoint I_prev (I b)) {α_prev : ℝ}
    {pt rt : Finset (Fin n) → ℂ}
    (hpt_deg : ∀ S, S.card ≠ I_prev.card → pt S = 0)
    (hsumt : ∀ S, pt S + rt S = extMap Q (extBasis I_prev) S)
    (hαt : extInner pt (extMap Q (extBasis I_prev)) = (α_prev : ℂ))
    (hrt_le : extNormSq rt ≤ 1 - α_prev)
    (hpt_supp : ∀ U, pt U ≠ 0 → ∃ a : Fin (m' + 1), a.val ≤ t ∧ ∃ S ∈ ℱ a, S ⊆ U) :
    let ξb := extMap Q (extBasis (I b))
    let qb := extNormSq (restrictSet (ℱ b) ξb)
    ∃ (pNext rNext : Finset (Fin n) → ℂ),
      (∀ S, S.card ≠ (I_prev ∪ I b).card → pNext S = 0) ∧
      (∀ S, pNext S + rNext S = extMap Q (extBasis (I_prev ∪ I b)) S) ∧
      extInner pNext (extMap Q (extBasis (I_prev ∪ I b))) = ((α_prev + qb : ℝ) : ℂ) ∧
      extNormSq rNext ≤ 1 - (α_prev + qb) ∧
      (∀ U, pNext U ≠ 0 → ∃ a : Fin (m' + 1), a.val ≤ t + 1 ∧ ∃ S ∈ ℱ a, S ⊆ U) := by
  intro ξb qb
  have hQ' : Qᴴ * Q = 1 := mul_eq_one_comm.mp hQ
  have hQh : Qᴴ * Qᴴᴴ = 1 := by simpa using hQ'
  let pb : Finset (Fin n) → ℂ := restrictSet (ℱ b) ξb
  let rb : Finset (Fin n) → ℂ := fun S => ξb S - pb S
  have hcross_tb : extWedge pt pb = 0 := by
    funext U; unfold extWedge
    refine Finset.sum_eq_zero fun S _ => ?_
    by_cases hpt0 : pt S = 0
    · rw [hpt0, mul_zero, zero_mul]
    · by_cases hpb0 : pb (U \ S) = 0
      · rw [hpb0, mul_zero]
      · exfalso
        obtain ⟨a, ha_le, S₀, hS₀, hS₀_sub⟩ := hpt_supp S hpt0
        have hUS_mem : U \ S ∈ ℱ b := by
          by_contra hn; exact hpb0 (by simp [pb, restrictSet, hn])
        have hab : a ≠ b := fun h => by have := congrArg Fin.val h; omega
        obtain ⟨x, hx⟩ := hcross a b hab S₀ hS₀ (U \ S) hUS_mem
        rcases Finset.mem_inter.mp hx with ⟨hxS₀, hxUS⟩
        exact (Finset.mem_sdiff.mp hxUS).2 (hS₀_sub hxS₀)
  let pA := extMap Qᴴ pt
  let rA := extMap Qᴴ rt
  let pB := extMap Qᴴ pb
  let rB := extMap Qᴴ rb
  have hQinv_e : ∀ S : Finset (Fin n), extMap Qᴴ (extMap Q (extBasis S)) = extBasis S := fun S =>
    by simpa using extMap_conjTranspose_inv hQh (extBasis S)
  have hsumA : ∀ S, pA S + rA S = extBasis I_prev S := fun S => by
    have h1 := congrFun (congrArg (extMap Qᴴ) (funext hsumt)) S
    rw [extMap_add, hQinv_e] at h1; exact h1
  have hsumB : ∀ T, pB T + rB T = extBasis (I b) T := fun T => by
    have hpb_sum : (fun U => pb U + rb U) = extMap Q (extBasis (I b)) :=
      funext fun U => by dsimp only [rb, ξb]; ring
    have h1 := congrFun (congrArg (extMap Qᴴ) hpb_sum) T
    rw [extMap_add, hQinv_e] at h1; exact h1
  have hpA_deg : ∀ S, S.card ≠ I_prev.card → pA S = 0 := extMap_deg Qᴴ hpt_deg
  have hpB_deg : ∀ T, T.card ≠ (I b).card → pB T = 0 := extMap_deg Qᴴ fun T hT => by
    rw [hI_card b] at hT
    by_cases hmem : T ∈ ℱ b
    · exact absurd (hℱ_card b T hmem) hT
    · simp [pb, restrictSet, hmem]
  have hαA : extInner pA (extBasis I_prev) = (α_prev : ℂ) := by
    rw [← hQinv_e I_prev, extInner_extMap hQh, hαt]
  have hβB : extInner pB (extBasis (I b)) = (qb : ℂ) := by
    rw [← hQinv_e (I b), extInner_extMap hQh]
    exact extInner_restrictSet_self (ℱ b) ξb
  have hrA_le : extNormSq rA ≤ 1 - α_prev := by rw [extNormSq_extMap hQh]; exact hrt_le
  have hrB_le : extNormSq rB ≤ 1 - qb := by
    rw [extNormSq_extMap hQh]
    have hξ1 : extNormSq ξb = 1 := by
      dsimp only [ξb]; rw [extNormSq_extMap hQ]
      unfold extNormSq extBasis
      have h1 : ∀ S : Finset (Fin n), Complex.normSq (if S = I b then (1 : ℂ) else 0) =
          if S = I b then 1 else 0 := fun S => by by_cases h : S = I b <;> simp [h]
      simp_rw [h1]; simp
    have hpyth : extNormSq pb + extNormSq rb = extNormSq ξb := by
      unfold extNormSq; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => by
        by_cases hS : S ∈ ℱ b <;> simp [pb, rb, restrictSet, hS]
    dsimp only [qb]; linarith
  have hcross_AB : extWedge pA pB = 0 := by
    dsimp only [pA, pB]; rw [← extMap_extWedge hQh, hcross_tb]; funext U; simp [extMap]
  have ⟨hstep1, hstep2⟩ := dpp_inductive_step_basis hdisj_Ib hpA_deg hpB_deg hsumA hsumB
    hαA hβB hrA_le hrB_le hcross_AB
  set sgn : ℂ := mergeSign I_prev (I b)
  let rAB := extWedge rA rB
  let ξAB := extWedge (extBasis I_prev) (extBasis (I b))
  let pAB := fun U => ξAB U - rAB U
  let pNext := fun U => sgn * extMap Q pAB U
  let rNext := fun U => sgn * extMap Q rAB U
  have hξAB_eq : ξAB = fun U => sgn * extBasis (I_prev ∪ I b) U := by
    dsimp only [ξAB, sgn]; rw [extWedge_extBasis, ite_eq_left hdisj_Ib]
  have hQ_ξAB : (fun U => sgn * extMap Q ξAB U) = extMap Q (extBasis (I_prev ∪ I b)) := by
    rw [hξAB_eq, extMap_smul]; funext U
    calc sgn * (sgn * extMap Q (extBasis (I_prev ∪ I b)) U)
        = (sgn * sgn) * extMap Q (extBasis (I_prev ∪ I b)) U := by ring
      _ = extMap Q (extBasis (I_prev ∪ I b)) U := by rw [mergeSign_mul_self, one_mul]
  have hpAB_alt : pAB = fun U => extWedge (extBasis I_prev) pB U + extWedge pA (extBasis (I b)) U :=
    by
    have hrA' : rA = fun S => extBasis I_prev S - pA S :=
      funext fun S => by linear_combination hsumA S
    have hrB' : rB = fun T => extBasis (I b) T - pB T :=
      funext fun T => by linear_combination hsumB T
    dsimp only [pAB, rAB]
    rw [hrA', hrB', extWedge_sub_left, extWedge_sub_right, extWedge_sub_right, hcross_AB]
    funext U; dsimp only [ξAB]; simp; ring
  have hpNext_alt : pNext = fun U =>
      sgn * (extWedge (extMap Q (extBasis I_prev)) pb U + extWedge pt ξb U) := by
    dsimp only [pNext]
    rw [hpAB_alt, extMap_add, extMap_extWedge hQ, extMap_extWedge hQ,
        extMap_conjTranspose_inv hQ, extMap_conjTranspose_inv hQ]
  refine ⟨pNext, rNext, ?_, ?_, ?_, ?_, ?_⟩
  · intro U hU
    rw [Finset.card_union_of_disjoint hdisj_Ib] at hU
    have hpAB_deg : ∀ S, S.card ≠ I_prev.card + (I b).card → pAB S = 0 := fun S hS => by
      rw [hpAB_alt]; dsimp only
      have h1 := extWedge_deg (d₁ := I_prev.card) (d₂ := (I b).card)
        (ω := extBasis I_prev) (η := pB)
        (fun A hA => by unfold extBasis; exact ite_eq_right (fun h => hA (congrArg Finset.card h)))
        hpB_deg S hS
      have h2 := extWedge_deg (d₁ := I_prev.card) (d₂ := (I b).card)
        (ω := pA) (η := extBasis (I b)) hpA_deg
        (fun B hB => by unfold extBasis; exact ite_eq_right (fun h => hB (congrArg Finset.card h)))
        S hS
      rw [h1, h2, add_zero]
    dsimp only [pNext]; rw [extMap_deg Q hpAB_deg U hU, mul_zero]
  · intro U
    rw [← hQ_ξAB]
    have h1 : extMap Q pAB U + extMap Q rAB U = extMap Q ξAB U := by
      have := congrFun (extMap_add Q pAB rAB).symm U
      have hpr : (fun S => pAB S + rAB S) = ξAB := funext fun S => by dsimp only [pAB]; ring
      rw [hpr] at this; exact this
    dsimp only [pNext, rNext]; linear_combination sgn * h1
  · rw [← hQ_ξAB]; dsimp only [pNext]
    rw [extInner_smul_left, extInner_smul_right, extInner_extMap hQ, hstep1, mergeSign_star]
    calc sgn * (sgn * ((α_prev + qb : ℝ) : ℂ))
        = (sgn * sgn) * ((α_prev + qb : ℝ) : ℂ) := by ring
      _ = ((α_prev + qb : ℝ) : ℂ) := by rw [mergeSign_mul_self, one_mul]
  · have hns : extNormSq rNext = extNormSq rAB := by
      have h1 : extNormSq rNext = Complex.normSq sgn * extNormSq (extMap Q rAB) := by
        unfold extNormSq; dsimp only [rNext]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun U _ => map_mul _ _ _
      have hsgn1 : Complex.normSq sgn = 1 :=
        Complex.ofReal_injective (by
          rw [← Complex.mul_conj, ← Complex.star_def, mergeSign_star, mergeSign_mul_self,
              Complex.ofReal_one])
      rw [h1, hsgn1, one_mul, extNormSq_extMap hQ]
    rw [hns]; exact hstep2
  · intro U hU
    rw [hpNext_alt] at hU; dsimp only at hU
    have hsum_ne :
        extWedge (extMap Q (extBasis I_prev)) pb U + extWedge pt ξb U ≠ 0 :=
      fun h => hU (by rw [h, mul_zero])
    by_cases h1 : extWedge (extMap Q (extBasis I_prev)) pb U ≠ 0
    · unfold extWedge at h1
      have hex : ∃ S ∈ U.powerset,
          mergeSign S (U \ S) * extMap Q (extBasis I_prev) S * pb (U \ S) ≠ 0 := by
        by_contra hall; push Not at hall; exact h1 (Finset.sum_eq_zero hall)
      obtain ⟨S, _, hterm⟩ := hex
      have hpb_ne : pb (U \ S) ≠ 0 := fun h => hterm (by rw [h, mul_zero])
      have hUS_mem : U \ S ∈ ℱ b := by
        by_contra hn; exact hpb_ne (by simp [pb, restrictSet, hn])
      exact ⟨b, by omega, U \ S, hUS_mem, Finset.sdiff_subset⟩
    · push Not at h1
      have h2 : extWedge pt ξb U ≠ 0 := by rw [h1, zero_add] at hsum_ne; exact hsum_ne
      unfold extWedge at h2
      have hex : ∃ S ∈ U.powerset, mergeSign S (U \ S) * pt S * ξb (U \ S) ≠ 0 := by
        by_contra hall; push Not at hall; exact h2 (Finset.sum_eq_zero hall)
      obtain ⟨S, hSU, hterm⟩ := hex
      have hpt_ne : pt S ≠ 0 := fun h => hterm (by rw [h, mul_zero, zero_mul])
      obtain ⟨a, ha_le, S₀, hS₀, hS₀_sub⟩ := hpt_supp S hpt_ne
      exact ⟨a, by omega, S₀, hS₀, hS₀_sub.trans (Finset.mem_powerset.mp hSU)⟩

/-- **Theorem 1 (Universal $m$-Way Pairwise Cross-Intersecting Projection-DPP Inequality):**
Let `m, n : ℕ`, ranks `r : Fin m → ℕ` with `∑ a, r a ≤ n`, pairwise orthogonal isometries
`V a : Matrix (Fin n) (Fin (r a)) ℂ` (`(V a)ᴴ * V a = 1`, `(V a)ᴴ * V b = 0` for `a ≠ b`,
defining orthogonal projections `P a = V a * (V a)ᴴ` with `∑ P a ≼ I_n`), and pairwise
cross-intersecting set families `ℱ a` of `r a`-subsets of `Fin n`. Then:
`∑ a : Fin m, ∑ T ∈ (ℱ a).attach, (submat (V a * (V a)ᴴ) T.val T.val _ _).det.re ≤ 1`. -/
theorem mway_cross_intersecting_projection_dpp
    {m : ℕ} (r : Fin m → ℕ) (hsum_r : ∑ a : Fin m, r a ≤ n)
    (V : ∀ a : Fin m, Matrix (Fin n) (Fin (r a)) ℂ)
    (hV_iso : ∀ a : Fin m, (V a)ᴴ * V a = 1)
    (hV_orth : ∀ a b : Fin m, a ≠ b → (V a)ᴴ * V b = 0)
    (ℱ : Fin m → Finset (Finset (Fin n)))
    (hℱ_card : ∀ a : Fin m, ∀ T ∈ ℱ a, T.card = r a)
    (hcross : ∀ a b : Fin m, a ≠ b → ∀ S ∈ ℱ a, ∀ T ∈ ℱ b, (S ∩ T).Nonempty) :
    ∑ a : Fin m, ∑ T ∈ (ℱ a).attach,
      (submat (V a * (V a)ᴴ) T.val T.val
        (hℱ_card a T.val T.property) (hℱ_card a T.val T.property)).det.re ≤ 1 := by
  classical
  cases m with
  | zero => simp
  | succ m' =>
    obtain ⟨Q, I, hQ, hI_card, hI_disj, hnorm_match⟩ :=
      mway_dpp_unitary_setup r hsum_r V hV_iso hV_orth
    let ξ (a : Fin (m' + 1)) : Finset (Fin n) → ℂ := extMap Q (extBasis (I a))
    let p (a : Fin (m' + 1)) : Finset (Fin n) → ℂ := restrictSet (ℱ a) (ξ a)
    let r_rem (a : Fin (m' + 1)) : Finset (Fin n) → ℂ := fun S => ξ a S - p a S
    let q (a : Fin (m' + 1)) : ℝ := extNormSq (p a)
    have hsum_eq : ∀ a : Fin (m' + 1),
        ∑ T ∈ (ℱ a).attach,
          (submat (V a * (V a)ᴴ) T.val T.val
            (hℱ_card a T.val T.property) (hℱ_card a T.val T.property)).det.re = q a := by
      intro a
      dsimp only [q, p]
      rw [extNormSq_restrictSet, ← Finset.sum_attach (ℱ a) (fun T => Complex.normSq (ξ a T))]
      refine Finset.sum_congr rfl fun T _ => hnorm_match a T.val (hℱ_card a T.val T.property)
    simp_rw [hsum_eq]
    let Icum (t : ℕ) : Finset (Fin n) :=
      Finset.univ.biUnion fun a : Fin (m' + 1) => if a.val ≤ t then I a else ∅
    let αcum (t : ℕ) : ℝ :=
      ∑ a ∈ Finset.univ.filter (fun a : Fin (m' + 1) => a.val ≤ t), q a
    have hind : ∀ t : ℕ, t ≤ m' →
        ∃ (pt rt : Finset (Fin n) → ℂ),
          (∀ S, S.card ≠ (Icum t).card → pt S = 0) ∧
          (∀ S, pt S + rt S = extMap Q (extBasis (Icum t)) S) ∧
          extInner pt (extMap Q (extBasis (Icum t))) = (αcum t : ℂ) ∧
          extNormSq rt ≤ 1 - αcum t ∧
          (∀ U, pt U ≠ 0 → ∃ a : Fin (m' + 1), a.val ≤ t ∧ ∃ S ∈ ℱ a, S ⊆ U) := by
      intro t
      induction t with
      | zero =>
        intro _
        have hI0 : Icum 0 = I 0 := by
          ext x; simp only [Icum, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨a, ha⟩
            by_cases h0 : a.val ≤ 0
            · have ha0 : a = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
              subst ha0; simpa using ha
            · simp [h0] at ha
          · intro hx; exact ⟨0, by simpa using hx⟩
        have hα0 : αcum 0 = q 0 := by
          dsimp only [αcum]
          have hf : Finset.univ.filter (fun a : Fin (m' + 1) => a.val ≤ 0) = {0} := by
            ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => Fin.ext (by rw [Fin.val_zero]; omega), fun h => by subst h; simp⟩
          rw [hf, Finset.sum_singleton]
        refine ⟨p 0, r_rem 0, ?_, ?_, ?_, ?_, ?_⟩
        · intro S hS
          rw [hI0, hI_card 0] at hS; dsimp only [p, restrictSet]
          by_cases hmem : S ∈ ℱ 0
          · exact absurd (hℱ_card 0 S hmem) hS
          · simp [hmem]
        · intro S; rw [hI0]; dsimp only [r_rem, ξ]; ring
        · rw [hI0, hα0]; exact extInner_restrictSet_self (ℱ 0) (ξ 0)
        · rw [hα0]
          have hξ1 : extNormSq (ξ 0) = 1 := by
            dsimp only [ξ]; rw [extNormSq_extMap hQ]
            unfold extNormSq extBasis
            have h1 : ∀ S : Finset (Fin n), Complex.normSq (if S = I 0 then (1 : ℂ) else 0) =
                if S = I 0 then 1 else 0 := fun S => by by_cases h : S = I 0 <;> simp [h]
            simp_rw [h1]; simp
          have hpyth : extNormSq (p 0) + extNormSq (r_rem 0) = extNormSq (ξ 0) := by
            unfold extNormSq; rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun S _ => by
              by_cases hS : S ∈ ℱ 0 <;> simp [p, r_rem, restrictSet, hS]
          dsimp only [q]; linarith
        · intro U hU
          have hmem : U ∈ ℱ 0 := by
            by_contra hn; exact hU (by simp [p, restrictSet, hn])
          exact ⟨0, by simp, U, hmem, Finset.Subset.refl U⟩
      | succ t ih =>
        intro ht
        obtain ⟨pt, rt, hpt_deg, hsumt, hαt, hrt_le, hpt_supp⟩ := ih (Nat.le_of_succ_le ht)
        let b : Fin (m' + 1) := ⟨t + 1, by omega⟩
        have hdisj_Ib : Disjoint (Icum t) (I b) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Icum, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx1
          obtain ⟨a, ha⟩ := hx1
          by_cases hle : a.val ≤ t
          · rw [ite_eq_left hle] at ha
            have hab : a ≠ b := fun h => by have := congrArg Fin.val h; dsimp [b] at this; omega
            exact Finset.disjoint_left.mp (hI_disj a b hab) ha hx2
          · simp [hle] at ha
        have hI_succ : Icum (t + 1) = Icum t ∪ I b := by
          ext x
          simp only [Icum, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨a, ha⟩
            by_cases h1 : a.val ≤ t + 1
            · rw [ite_eq_left h1] at ha
              by_cases h2 : a.val ≤ t
              · exact Or.inl ⟨a, by rwa [ite_eq_left h2]⟩
              · have hab : a = b := Fin.ext (by dsimp [b]; omega)
                exact Or.inr (hab ▸ ha)
            · simp [h1] at ha
          · rintro (⟨a, ha⟩ | hx)
            · by_cases h2 : a.val ≤ t
              · rw [ite_eq_left h2] at ha; exact ⟨a, by rw [ite_eq_left (by omega)]; exact ha⟩
              · simp [h2] at ha
            · exact ⟨b, by rw [ite_eq_left (by dsimp [b]; omega)]; exact hx⟩
        have hα_succ : αcum (t + 1) = αcum t + q b := by
          dsimp only [αcum]
          have hfilt : Finset.univ.filter (fun a : Fin (m' + 1) => a.val ≤ t + 1) =
              insert b (Finset.univ.filter (fun a : Fin (m' + 1) => a.val ≤ t)) := by
            ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · intro h
              by_cases h2 : a.val ≤ t
              · exact Or.inr h2
              · exact Or.inl (Fin.ext (by dsimp [b]; omega))
            · rintro (rfl | h2)
              · dsimp [b]; omega
              · omega
          have hb_not : b ∉ Finset.univ.filter (fun a : Fin (m' + 1) => a.val ≤ t) := by
            simp [b]
          rw [hfilt, Finset.sum_insert hb_not, add_comm]
        rw [hI_succ, hα_succ]
        exact mway_dpp_step hQ r I hI_card ℱ hℱ_card hcross (b := b) rfl hdisj_Ib
          hpt_deg hsumt hαt hrt_le hpt_supp
    obtain ⟨_, rm, _, _, _, hrm_le, _⟩ := hind m' (le_refl m')
    have hα_all : αcum m' = ∑ a : Fin (m' + 1), q a := by
      dsimp only [αcum]
      have hf : Finset.univ.filter (fun a : Fin (m' + 1) => a.val ≤ m') = Finset.univ := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact Nat.le_of_lt_succ a.isLt
      rw [hf]
    rw [hα_all] at hrm_le
    linarith [extNormSq_nonneg rm]

end Theorem1


end DPPAndSharpness

end
end

end Papers.marcus_de_oliveira_3eig_povm
