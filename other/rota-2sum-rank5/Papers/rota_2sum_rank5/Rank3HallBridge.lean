module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Rota's Basis Conjecture for Two-Sums of Rank at Most Four Matroids and
All Rank-Five Matroids Without Three-Connected Simplification",
Hexagon 2612.01721v1 (2026), https://hexagonmath.org/2612.01721v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/rota-2sum-rank5-lean/tree/7da42aa3642cb3119ff633caa0c3a49606685cbc
-/

public import Papers.rota_2sum_rank5.Rank1And2PinnedBands

/-!
# Theorem B2: Unconditional Analytic Rank-3 Pinned Cyclic Bands

Part 1 of Section 3 of `Rank2And3PinnedBands`: Hall's marriage theorem on 3 lines
and universal rank-3 basis insertion (`rank3_basis_insertion`).
-/

namespace Papers.rota_2sum_rank5

@[expose] public section

open Set Matroid
open scoped BigOperators

namespace Rota2Sum

/-! ### Section 3: Universal Rank-3 Basis Insertion, Rank-3 Cyclic Band & Hall on 3 Lines -/

section Rank3HallBridge

variable {α : Type*} {M : Matroid α}

/-- Pure Boolean 3×3 Hall lemma, checked by kernel reduction `rfl` on 512 Bool combinations
(zero extra axioms!). -/
private def hall3Check : Bool :=
  [false, true].all fun p00 => [false, true].all fun p01 => [false, true].all fun p02 =>
  [false, true].all fun p10 => [false, true].all fun p11 => [false, true].all fun p12 =>
  [false, true].all fun p20 => [false, true].all fun p21 => [false, true].all fun p22 =>
    (p00 && p10 && p20) ||
    (p01 && p11 && p21) ||
    (p02 && p12 && p22) ||
    (!p00 && !p11 && !p22) ||
    (!p00 && !p21 && !p12) ||
    (!p10 && !p01 && !p22) ||
    (!p10 && !p21 && !p02) ||
    (!p20 && !p01 && !p12) ||
    (!p20 && !p11 && !p02) ||
    ((p00 && p01 && p02) ||
     ((p10 && p11 && p12) ||
      ((p20 && p21 && p22) ||
       (((p00 && p10 && p01 && p11) ||
         ((p00 && p20 && p01 && p21) || (p10 && p20 && p11 && p21))) ||
        (((p00 && p10 && p02 && p12) ||
          ((p00 && p20 && p02 && p22) || (p10 && p20 && p12 && p22))) ||
         ((p01 && p11 && p02 && p12) ||
          ((p01 && p21 && p02 && p22) || (p11 && p21 && p12 && p22))))))))

private lemma hall3Check_eq_true : hall3Check = true := rfl

private lemma all_bool_apply {f : Bool → Bool} (h : [false, true].all f = true) (b : Bool) :
    f b = true := by
  cases b <;> simp_all

private lemma and3_decide_eq_false {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    (h : ¬ (P ∧ Q ∧ R)) : (decide P && decide Q && decide R) = false := by
  by_cases hp : P <;> by_cases hq : Q <;> by_cases hr : R <;> simp_all

private lemma and3_not_decide_eq_false {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    (h : ¬ (¬P ∧ ¬Q ∧ ¬R)) : (!decide P && !decide Q && !decide R) = false := by
  by_cases hp : P <;> by_cases hq : Q <;> by_cases hr : R <;> simp_all

private lemma hall3_bool (p00 p01 p02 p10 p11 p12 p20 p21 p22 : Bool)
    (h1 : (p00 && p10 && p20) = false)
    (h2 : (p01 && p11 && p21) = false)
    (h3 : (p02 && p12 && p22) = false)
    (hf1 : (!p00 && !p11 && !p22) = false)
    (hf2 : (!p00 && !p21 && !p12) = false)
    (hf3 : (!p10 && !p01 && !p22) = false)
    (hf4 : (!p10 && !p21 && !p02) = false)
    (hf5 : (!p20 && !p01 && !p12) = false)
    (hf6 : (!p20 && !p11 && !p02) = false) :
    ((p00 && p01 && p02) ||
     ((p10 && p11 && p12) ||
      ((p20 && p21 && p22) ||
       (((p00 && p10 && p01 && p11) ||
         ((p00 && p20 && p01 && p21) || (p10 && p20 && p11 && p21))) ||
        (((p00 && p10 && p02 && p12) ||
          ((p00 && p20 && p02 && p22) || (p10 && p20 && p12 && p22))) ||
         ((p01 && p11 && p02 && p12) ||
          ((p01 && p21 && p02 && p22) || (p11 && p21 && p12 && p22)))))))) = true := by
  have h := all_bool_apply (all_bool_apply (all_bool_apply (all_bool_apply (all_bool_apply
    (all_bool_apply
      (all_bool_apply (all_bool_apply (all_bool_apply hall3Check_eq_true p00) p01) p02)
    p10) p11) p12) p20) p21) p22
  simp only [h1, h2, h3, hf1, hf2, hf3, hf4, hf5, hf6, Bool.false_or] at h
  exact h

private lemma hall_three_sets_prop {L1 L2 L3 : Set α} {b0 b1 b2 : α}
    (h1 : ¬ (b0 ∈ L1 ∧ b1 ∈ L1 ∧ b2 ∈ L1))
    (h2 : ¬ (b0 ∈ L2 ∧ b1 ∈ L2 ∧ b2 ∈ L2))
    (h3 : ¬ (b0 ∈ L3 ∧ b1 ∈ L3 ∧ b2 ∈ L3))
    (hf1 : ¬ (b0 ∉ L1 ∧ b1 ∉ L2 ∧ b2 ∉ L3))
    (hf2 : ¬ (b0 ∉ L1 ∧ b2 ∉ L2 ∧ b1 ∉ L3))
    (hf3 : ¬ (b1 ∉ L1 ∧ b0 ∉ L2 ∧ b2 ∉ L3))
    (hf4 : ¬ (b1 ∉ L1 ∧ b2 ∉ L2 ∧ b0 ∉ L3))
    (hf5 : ¬ (b2 ∉ L1 ∧ b0 ∉ L2 ∧ b1 ∉ L3))
    (hf6 : ¬ (b2 ∉ L1 ∧ b1 ∉ L2 ∧ b0 ∉ L3)) :
    (b0 ∈ L1 ∧ b0 ∈ L2 ∧ b0 ∈ L3) ∨
    (b1 ∈ L1 ∧ b1 ∈ L2 ∧ b1 ∈ L3) ∨
    (b2 ∈ L1 ∧ b2 ∈ L2 ∧ b2 ∈ L3) ∨
    ((b0 ∈ L1 ∧ b1 ∈ L1 ∧ b0 ∈ L2 ∧ b1 ∈ L2) ∨
     (b0 ∈ L1 ∧ b2 ∈ L1 ∧ b0 ∈ L2 ∧ b2 ∈ L2) ∨
     (b1 ∈ L1 ∧ b2 ∈ L1 ∧ b1 ∈ L2 ∧ b2 ∈ L2)) ∨
    ((b0 ∈ L1 ∧ b1 ∈ L1 ∧ b0 ∈ L3 ∧ b1 ∈ L3) ∨
     (b0 ∈ L1 ∧ b2 ∈ L1 ∧ b0 ∈ L3 ∧ b2 ∈ L3) ∨
     (b1 ∈ L1 ∧ b2 ∈ L1 ∧ b1 ∈ L3 ∧ b2 ∈ L3)) ∨
    ((b0 ∈ L2 ∧ b1 ∈ L2 ∧ b0 ∈ L3 ∧ b1 ∈ L3) ∨
     (b0 ∈ L2 ∧ b2 ∈ L2 ∧ b0 ∈ L3 ∧ b2 ∈ L3) ∨
     (b1 ∈ L2 ∧ b2 ∈ L2 ∧ b1 ∈ L3 ∧ b2 ∈ L3)) := by
  classical
  have hb := hall3_bool
    (decide (b0 ∈ L1)) (decide (b0 ∈ L2)) (decide (b0 ∈ L3))
    (decide (b1 ∈ L1)) (decide (b1 ∈ L2)) (decide (b1 ∈ L3))
    (decide (b2 ∈ L1)) (decide (b2 ∈ L2)) (decide (b2 ∈ L3))
    (and3_decide_eq_false h1) (and3_decide_eq_false h2) (and3_decide_eq_false h3)
    (and3_not_decide_eq_false hf1) (and3_not_decide_eq_false hf2) (and3_not_decide_eq_false hf3)
    (and3_not_decide_eq_false hf4) (and3_not_decide_eq_false hf5) (and3_not_decide_eq_false hf6)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hb
  exact hb

private lemma hall_three_lines {u1 v1 u2 v2 u3 v3 b0 b1 b2 : α}
    (hM : M.eRank = 3)
    (h1 : Indep2 M u1 v1) (h2 : Indep2 M u2 v2) (h3 : Indep2 M u3 v3)
    (hB : M.IsBase {b0, b1, b2})
    (hfail : ∀ x y z, {x, y, z} = ({b0, b1, b2} : Set α) →
      ¬ (M.IsBase {u1, v1, x} ∧ M.IsBase {u2, v2, y} ∧ M.IsBase {u3, v3, z})) :
    let L1 := M.closure {u1, v1}
    let L2 := M.closure {u2, v2}
    let L3 := M.closure {u3, v3}
    (b0 ∈ L1 ∧ b0 ∈ L2 ∧ b0 ∈ L3) ∨
    (b1 ∈ L1 ∧ b1 ∈ L2 ∧ b1 ∈ L3) ∨
    (b2 ∈ L1 ∧ b2 ∈ L2 ∧ b2 ∈ L3) ∨
    (L1 = L2 ∧ (L1 = M.closure {b0, b1} ∨ L1 = M.closure {b0, b2} ∨ L1 = M.closure {b1, b2})) ∨
    (L1 = L3 ∧ (L1 = M.closure {b0, b1} ∨ L1 = M.closure {b0, b2} ∨ L1 = M.closure {b1, b2})) ∨
    (L2 = L3 ∧ (L2 = M.closure {b0, b1} ∨ L2 = M.closure {b0, b2} ∨ L2 = M.closure {b1, b2})) := by
  intro L1 L2 L3
  have hb0E : b0 ∈ M.E := hB.subset_ground (by simp)
  have hb1E : b1 ∈ M.E := hB.subset_ground (by simp)
  have hb2E : b2 ∈ M.E := hB.subset_ground (by simp)
  have h01 : Indep2 M b0 b1 := isBase_rank3_indep2_12 hM hB
  have h02 : Indep2 M b0 b2 := isBase_rank3_indep2_13 hM hB
  have h12 : Indep2 M b1 b2 := isBase_rank3_indep2_23 hM hB
  have hperm : ∀ x y z, {x, y, z} = ({b0, b1, b2} : Set α) →
      x ∈ M.E → y ∈ M.E → z ∈ M.E → ¬ (x ∉ L1 ∧ y ∉ L2 ∧ z ∉ L3) := by
    intro x y z hset hx hy hz ⟨hx1, hy2, hz3⟩
    exact hfail x y z hset
      ⟨(isBase_rank3_iff hM h1 hx).mpr hx1,
       (isBase_rank3_iff hM h2 hy).mpr hy2,
       (isBase_rank3_iff hM h3 hz).mpr hz3⟩
  have hhall := hall_three_sets_prop
    (not_all_mem_line hM h1 hB) (not_all_mem_line hM h2 hB) (not_all_mem_line hM h3 hB)
    (hperm b0 b1 b2 rfl hb0E hb1E hb2E)
    (hperm b0 b2 b1 (triple_swap23 b0 b1 b2).symm hb0E hb2E hb1E)
    (hperm b1 b0 b2 (triple_swap12 b0 b1 b2).symm hb1E hb0E hb2E)
    (hperm b1 b2 b0 (triple_rot1 b0 b1 b2).symm hb1E hb2E hb0E)
    (hperm b2 b0 b1 (triple_rot2 b0 b1 b2).symm hb2E hb0E hb1E)
    (hperm b2 b1 b0 (triple_swap13 b0 b1 b2).symm hb2E hb1E hb0E)
  rcases hhall with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · right; right; right; left
    rcases h with ⟨a1, a2, b1', b2'⟩ | ⟨a1, a2, b1', b2'⟩ | ⟨a1, a2, b1', b2'⟩
    · have e1 := closure_pair_eq_of_mem hM h1 h01 a1 a2
      have e2 := closure_pair_eq_of_mem hM h2 h01 b1' b2'
      exact ⟨e1.symm.trans e2, Or.inl e1.symm⟩
    · have e1 := closure_pair_eq_of_mem hM h1 h02 a1 a2
      have e2 := closure_pair_eq_of_mem hM h2 h02 b1' b2'
      exact ⟨e1.symm.trans e2, Or.inr (Or.inl e1.symm)⟩
    · have e1 := closure_pair_eq_of_mem hM h1 h12 a1 a2
      have e2 := closure_pair_eq_of_mem hM h2 h12 b1' b2'
      exact ⟨e1.symm.trans e2, Or.inr (Or.inr e1.symm)⟩
  · right; right; right; right; left
    rcases h with ⟨a1, a2, b1', b2'⟩ | ⟨a1, a2, b1', b2'⟩ | ⟨a1, a2, b1', b2'⟩
    · have e1 := closure_pair_eq_of_mem hM h1 h01 a1 a2
      have e2 := closure_pair_eq_of_mem hM h3 h01 b1' b2'
      exact ⟨e1.symm.trans e2, Or.inl e1.symm⟩
    · have e1 := closure_pair_eq_of_mem hM h1 h02 a1 a2
      have e2 := closure_pair_eq_of_mem hM h3 h02 b1' b2'
      exact ⟨e1.symm.trans e2, Or.inr (Or.inl e1.symm)⟩
    · have e1 := closure_pair_eq_of_mem hM h1 h12 a1 a2
      have e2 := closure_pair_eq_of_mem hM h3 h12 b1' b2'
      exact ⟨e1.symm.trans e2, Or.inr (Or.inr e1.symm)⟩
  · right; right; right; right; right
    rcases h with ⟨a1, a2, b1', b2'⟩ | ⟨a1, a2, b1', b2'⟩ | ⟨a1, a2, b1', b2'⟩
    · have e1 := closure_pair_eq_of_mem hM h2 h01 a1 a2
      have e2 := closure_pair_eq_of_mem hM h3 h01 b1' b2'
      exact ⟨e1.symm.trans e2, Or.inl e1.symm⟩
    · have e1 := closure_pair_eq_of_mem hM h2 h02 a1 a2
      have e2 := closure_pair_eq_of_mem hM h3 h02 b1' b2'
      exact ⟨e1.symm.trans e2, Or.inr (Or.inl e1.symm)⟩
    · have e1 := closure_pair_eq_of_mem hM h2 h12 a1 a2
      have e2 := closure_pair_eq_of_mem hM h3 h12 b1' b2'
      exact ⟨e1.symm.trans e2, Or.inr (Or.inr e1.symm)⟩

private lemma no_hall_of_disjoint_triple {u1 v1 u2 v2 u3 v3 b0 b1 b2 : α}
    (hM : M.eRank = 3)
    (h1 : Indep2 M u1 v1) (h2 : Indep2 M u2 v2) (h3 : Indep2 M u3 v3)
    (hB : M.IsBase {b0, b1, b2})
    (hne12 : M.closure {u1, v1} ≠ M.closure {u2, v2})
    (hne13 : M.closure {u1, v1} ≠ M.closure {u3, v3})
    (hne23 : M.closure {u2, v2} ≠ M.closure {u3, v3})
    (htri : ∀ b, M.Indep {b} → b ∈ M.closure {u1, v1} → b ∈ M.closure {u2, v2} →
      b ∈ M.closure {u3, v3} → False)
    (hfail : ∀ x y z, {x, y, z} = ({b0, b1, b2} : Set α) →
      ¬ (M.IsBase {u1, v1, x} ∧ M.IsBase {u2, v2, y} ∧ M.IsBase {u3, v3, z})) :
    False := by
  have hall := hall_three_lines hM h1 h2 h3 hB hfail
  rcases hall with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩
  · exact htri b0 (indep_singleton_of_isBase_mem hB (by simp)) a b c
  · exact htri b1 (indep_singleton_of_isBase_mem hB (by simp)) a b c
  · exact htri b2 (indep_singleton_of_isBase_mem hB (by simp)) a b c
  · exact hne12 heq
  · exact hne13 heq
  · exact hne23 heq

/-- **Hall's Marriage Theorem on 3 Lines
(Direct Mathlib `Finset.all_card_le_biUnion_card_iff_exists_injective` Proof):**
Given three pairwise-distinct rank-2 lines `L₀ = cl{u₁,v₁}`, `L₁ = cl{u₂,v₂}`, `L₂ = cl{u₃,v₃}`
whose triple intersection contains no independent point
(including all non-simple parallel classes!),
any rank-3 basis `B` can be ordered as `(x, y, z)` so that `{u₁, v₁, x}`, `{u₂, v₂, y}`, and
`{u₃, v₃, z}` are simultaneously bases of `M`. -/
theorem rank3_hall_three_lines_insertion {u1 v1 u2 v2 u3 v3 : α} {B : Set α}
    (hM : M.eRank = 3)
    (h1 : Indep2 M u1 v1) (h2 : Indep2 M u2 v2) (h3 : Indep2 M u3 v3)
    (hB : M.IsBase B)
    (hne12 : M.closure {u1, v1} ≠ M.closure {u2, v2})
    (hne13 : M.closure {u1, v1} ≠ M.closure {u3, v3})
    (hne23 : M.closure {u2, v2} ≠ M.closure {u3, v3})
    (htri : ∀ b, M.Indep {b} → b ∈ M.closure {u1, v1} → b ∈ M.closure {u2, v2} →
      b ∈ M.closure {u3, v3} → False) :
    ∃ x y z, {x, y, z} = B ∧
      M.IsBase {u1, v1, x} ∧ M.IsBase {u2, v2, y} ∧ M.IsBase {u3, v3, z} := by
  classical
  obtain ⟨b0, b1, b2, h01ne, h02ne, h12ne, hBeq⟩ := isBase_rank3_exists hM hB
  let Bfin : Finset α := {b0, b1, b2}
  have hBfin_coe : (Bfin : Set α) = B := by rw [hBeq]; simp [Bfin]
  have hBfin_card : Bfin.card = 3 := by
    simp [Bfin, h01ne, h02ne, h12ne]
  have hBfin_ind2 : ∀ a b, a ∈ Bfin → b ∈ Bfin → a ≠ b → Indep2 M a b := by
    intro a b ha hb hab
    refine ⟨hB.indep.subset ?_, hab⟩
    intro x hx; rcases hx with rfl | rfl
    · rw [← hBfin_coe]; exact ha
    · rw [← hBfin_coe]; exact hb
  let L : Fin 3 → Set α := fun j =>
    match j.val with
    | 0 => M.closure {u1, v1}
    | 1 => M.closure {u2, v2}
    | _ => M.closure {u3, v3}
  have hL_ind2 : ∀ j : Fin 3, ∃ u v, Indep2 M u v ∧ L j = M.closure {u, v} := fun j => by
    fin_cases j
    · exact ⟨u1, v1, h1, rfl⟩
    · exact ⟨u2, v2, h2, rfl⟩
    · exact ⟨u3, v3, h3, rfl⟩
  have hL_ne : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ → L j₁ ≠ L j₂ := by
    intro j₁ j₂ hne
    fin_cases j₁ <;> fin_cases j₂ <;> simp_all [L, Ne.symm]
  let t : Fin 3 → Finset α := fun j => Bfin.filter (fun b => b ∉ L j)
  have hHall : ∀ s : Finset (Fin 3), s.card ≤ (s.biUnion t).card := by
    intro s
    have hsc : s.card ≤ 3 := s.card_le_univ.trans (by simp)
    interval_cases hcard : s.card
    · simp
    · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hcard
      rw [Finset.singleton_biUnion]
      by_contra hlt
      have hempty : t j = ∅ := Finset.card_eq_zero.mp (by omega)
      have hall_in : ∀ b ∈ Bfin, b ∈ L j := by
        intro b hb
        by_contra hnot
        have hmem : b ∈ t j := Finset.mem_filter.mpr ⟨hb, hnot⟩
        rw [hempty] at hmem; exact Finset.notMem_empty b hmem
      obtain ⟨u, v, huv, hLj⟩ := hL_ind2 j
      exact not_all_mem_line hM huv (hBeq ▸ hB)
        ⟨hLj ▸ hall_in b0 (by simp [Bfin]),
         hLj ▸ hall_in b1 (by simp [Bfin]),
         hLj ▸ hall_in b2 (by simp [Bfin])⟩
    · obtain ⟨j₁, j₂, hjne, rfl⟩ := Finset.card_eq_two.mp hcard
      by_contra hlt
      have hU_sub : ({j₁, j₂} : Finset (Fin 3)).biUnion t ⊆ Bfin := by
        intro b hb; rcases Finset.mem_biUnion.mp hb with ⟨j, _, hj⟩
        exact (Finset.mem_filter.mp hj).1
      set U := ({j₁, j₂} : Finset (Fin 3)).biUnion t
      have hdiff_card : 2 ≤ (Bfin \ U).card := by
        have := Finset.card_sdiff_add_card_eq_card hU_sub
        omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (Bfin \ U).card)
      have haB : a ∈ Bfin := (Finset.mem_sdiff.mp ha).1
      have hbB : b ∈ Bfin := (Finset.mem_sdiff.mp hb).1
      have haU : a ∉ U := (Finset.mem_sdiff.mp ha).2
      have hbU : b ∉ U := (Finset.mem_sdiff.mp hb).2
      have hinL : ∀ x, x ∈ Bfin → x ∉ U → x ∈ L j₁ ∧ x ∈ L j₂ := by
        intro x hxB hxU
        constructor <;> by_contra hnot
        · exact hxU (Finset.mem_biUnion.mpr ⟨j₁, by simp, Finset.mem_filter.mpr ⟨hxB, hnot⟩⟩)
        · exact hxU (Finset.mem_biUnion.mpr ⟨j₂, by simp, Finset.mem_filter.mpr ⟨hxB, hnot⟩⟩)
      have ⟨ha1, ha2⟩ := hinL a haB haU
      have ⟨hb1, hb2⟩ := hinL b hbB hbU
      obtain ⟨u₁, v₁, huv₁, hL1⟩ := hL_ind2 j₁
      obtain ⟨u₂, v₂, huv₂, hL2⟩ := hL_ind2 j₂
      have hab2 : Indep2 M a b := hBfin_ind2 a b haB hbB hab
      have e1 := closure_pair_eq_of_mem hM huv₁ hab2 (hL1 ▸ ha1) (hL1 ▸ hb1)
      have e2 := closure_pair_eq_of_mem hM huv₂ hab2 (hL2 ▸ ha2) (hL2 ▸ hb2)
      exact hL_ne j₁ j₂ hjne (hL1.trans (e1.symm.trans (e2.trans hL2.symm)))
    · have hs_univ : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hcard)
      subst hs_univ
      by_contra hlt
      set U := (Finset.univ : Finset (Fin 3)).biUnion t
      have hU_sub : U ⊆ Bfin := by
        intro b hb; rcases Finset.mem_biUnion.mp hb with ⟨j, _, hj⟩
        exact (Finset.mem_filter.mp hj).1
      have hdiff_ne : (Bfin \ U).Nonempty := Finset.card_pos.mp (by
        have := Finset.card_sdiff_add_card_eq_card hU_sub; omega)
      obtain ⟨b, hb⟩ := hdiff_ne
      have hbB : b ∈ Bfin := (Finset.mem_sdiff.mp hb).1
      have hbU : b ∉ U := (Finset.mem_sdiff.mp hb).2
      have hmemL : ∀ j : Fin 3, b ∈ L j := fun j => by
        by_contra hnot
        exact hbU (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hbB, hnot⟩⟩)
      have hb_ind : M.Indep {b} := indep_singleton_of_isBase_mem hB (hBfin_coe ▸ hbB)
      exact htri b hb_ind (hmemL 0) (hmemL 1) (hmemL 2)
  obtain ⟨g, hginj, hgmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  have hgB : ∀ j : Fin 3, g j ∈ Bfin := fun j => (Finset.mem_filter.mp (hgmem j)).1
  have hgL : ∀ j : Fin 3, g j ∉ L j := fun j => (Finset.mem_filter.mp (hgmem j)).2
  have himg_eq : Finset.univ.image g = Bfin := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact hgB j
    · rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin, hBfin_card]
  have hset_eq : ({g 0, g 1, g 2} : Set α) = B := by
    rw [← hBfin_coe, ← himg_eq]
    ext a; simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and,
      mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨j, rfl⟩; fin_cases j <;> simp
  refine ⟨g 0, g 1, g 2, hset_eq, ?_, ?_, ?_⟩
  · exact (isBase_rank3_iff hM h1 (hB.subset_ground (hBfin_coe ▸ hgB 0))).mpr (hgL 0)
  · exact (isBase_rank3_iff hM h2 (hB.subset_ground (hBfin_coe ▸ hgB 1))).mpr (hgL 1)
  · exact (isBase_rank3_iff hM h3 (hB.subset_ground (hBfin_coe ▸ hgB 2))).mpr (hgL 2)

private lemma rank3_bridge_step3 {p1 y1 x3 z1 y3 p2 b0 b1 b2 : α}
    (hM : M.eRank = 3)
    (hC1 : M.IsBase {p1, y1, x3}) (hC2 : M.IsBase {z1, y3, p2}) (hB : M.IsBase {b0, b1, b2})
    (_hy1z1 : Indep2 M y1 z1) (_hx3y3 : Indep2 M x3 y3)
    (hp1z1 : Indep2 M p1 z1) (hx3p2 : Indep2 M x3 p2) (hz1x3 : Indep2 M z1 x3)
    (h0_1 : b0 ∈ M.closure {p1, y1}) (h0_2 : b0 ∈ M.closure {z1, x3})
    (h0_3 : b0 ∈ M.closure {y3, p2})
    (h1_1 : b1 ∈ M.closure {p1, z1}) (h1_2 : b1 ∈ M.closure {y1, x3})
    (h1_3 : b1 ∈ M.closure {y3, p2})
    (h2_1 : b2 ∈ M.closure {p1, y1}) (h2_2 : b2 ∈ M.closure {z1, y3})
    (h2_3 : b2 ∈ M.closure {x3, p2})
    (hfail3 : Indep2 M y1 y3 → ∀ x y z, {x, y, z} = ({b0, b1, b2} : Set α) →
      ¬ (M.IsBase {p1, z1, x} ∧ M.IsBase {y1, y3, y} ∧ M.IsBase {x3, p2, z})) :
    False := by
  have hp1y1 : Indep2 M p1 y1 := isBase_rank3_indep2_12 hM hC1
  have hy1x3 : Indep2 M y1 x3 := isBase_rank3_indep2_23 hM hC1
  have hz1y3 : Indep2 M z1 y3 := isBase_rank3_indep2_12 hM hC2
  have hy3p2 : Indep2 M y3 p2 := isBase_rank3_indep2_23 hM hC2
  have h01 : Indep2 M b0 b1 := isBase_rank3_indep2_12 hM hB
  have h02 : Indep2 M b0 b2 := isBase_rank3_indep2_13 hM hB
  have h12 : Indep2 M b1 b2 := isBase_rank3_indep2_23 hM hB
  have hb0_ind : M.Indep {b0} := h01.indep_left
  have hb1_ind : M.Indep {b1} := h01.indep_right
  have hb2_ind : M.Indep {b2} := h02.indep_right
  have hside01 : M.closure {y3, p2} = M.closure {b0, b1} :=
    (closure_pair_eq_of_mem hM hy3p2 h01 h0_3 h1_3).symm
  have hside02 : M.closure {p1, y1} = M.closure {b0, b2} :=
    (closure_pair_eq_of_mem hM hp1y1 h02 h0_1 h2_1).symm
  have hx3_not02 : x3 ∉ M.closure {b0, b2} := hside02 ▸ isBase_rank3_notMem_closure hM hC1
  have hz1_not01 : z1 ∉ M.closure {b0, b1} :=
    hside01 ▸ isBase_rank3_notMem_closure hM (triple_rot1 z1 y3 p2 ▸ hC2)
  have hb2_not01 : b2 ∉ M.closure {b0, b1} := isBase_rank3_notMem_closure hM hB
  have hb1_not02 : b1 ∉ M.closure {b0, b2} :=
    isBase_rank3_notMem_closure hM (triple_swap23 b0 b1 b2 ▸ hB)
  have hb0_not12 : b0 ∉ M.closure {b1, b2} :=
    isBase_rank3_notMem_closure hM (triple_rot1 b0 b1 b2 ▸ hB)
  have hside_ne : M.closure {b0, b1} ≠ M.closure {b0, b2} := fun heq =>
    hb2_not01 (heq ▸ M.mem_closure_of_mem' (by simp) h02.mem_ground_right)
  rcases par_or_indep2 hp1y1.indep_right hy3p2.indep_left with hpar13 | hy1y3
  · have hy1_02 : y1 ∈ M.closure {b0, b2} :=
      hside02 ▸ M.mem_closure_of_mem' (by simp) hp1y1.mem_ground_right
    have hy1_01 : y1 ∈ M.closure {b0, b1} := hside01 ▸
      M.closure_subset_closure_of_subset_closure
        (singleton_subset_iff.mpr (M.mem_closure_of_mem' (by simp) hy3p2.mem_ground_left))
        hpar13.2.2
    have hy1_b0 : Par M y1 b0 := par_of_mem_inter_ne hM h01 h02 hside_ne
      hp1y1.indep_right hb0_ind hy1_01 hy1_02
      (M.mem_closure_of_mem' (by simp) h01.mem_ground_left)
      (M.mem_closure_of_mem' (by simp) h02.mem_ground_left)
    have hb0x3 : Indep2 M b0 x3 := hy1_b0.indep2_left hy1x3
    have hcl_eq : M.closure {b0, b1} = M.closure {b0, x3} :=
      closure_pair_eq_of_mem hM hb0x3 h01 (M.mem_closure_of_mem' (by simp) hb0x3.mem_ground_left)
        (hy1_b0.closure_pair_eq_left ▸ h1_2)
    have hx3_01 : x3 ∈ M.closure {b0, b1} :=
      hcl_eq ▸ M.mem_closure_of_mem' (by simp) hb0x3.mem_ground_right
    have hp2_01 : p2 ∈ M.closure {b0, b1} :=
      hside01 ▸ M.mem_closure_of_mem' (by simp) hy3p2.mem_ground_right
    exact hb2_not01 ((closure_pair_eq_of_mem hM h01 hx3p2 hx3_01 hp2_01) ▸ h2_3)
  · have hall3 := hall_three_lines hM hp1z1 hy1y3 hx3p2 hB (hfail3 hy1y3)
    have hb0_not_S1 : b0 ∉ M.closure {p1, z1} := fun hb0 =>
      hz1_not01 ((closure_pair_eq_of_mem hM hp1z1 h01 hb0 h1_1) ▸
        M.mem_closure_of_mem' (by simp) hp1z1.mem_ground_right)
    have hb0_not_S3 : b0 ∉ M.closure {x3, p2} := fun hb0 =>
      hx3_not02 ((closure_pair_eq_of_mem hM hx3p2 h02 hb0 h2_3) ▸
        M.mem_closure_of_mem' (by simp) hx3p2.mem_ground_left)
    have hS1_ne_S3 : M.closure {p1, z1} ≠ M.closure {x3, p2} := by
      intro heq
      have hS3_12 : M.closure {x3, p2} = M.closure {b1, b2} :=
        (closure_pair_eq_of_mem hM hx3p2 h12 (heq ▸ h1_1) h2_3).symm
      have hz1_12 : z1 ∈ M.closure {b1, b2} :=
        (heq.trans hS3_12) ▸ M.mem_closure_of_mem' (by simp) hp1z1.mem_ground_right
      have hx3_12 : x3 ∈ M.closure {b1, b2} :=
        hS3_12 ▸ M.mem_closure_of_mem' (by simp) hx3p2.mem_ground_left
      exact hb0_not12 ((closure_pair_eq_of_mem hM h12 hz1x3 hz1_12 hx3_12) ▸ h0_2)
    rcases hall3 with ⟨hb0, _, _⟩ | ⟨_, hb1_2, hb1_3⟩ | ⟨hb2_1, hb2_2, _⟩
      | ⟨h12_eq, h12_side⟩ | ⟨h13_eq, _⟩ | ⟨h23_eq, h23_side⟩
    · exact hb0_not_S1 hb0
    · have hp2_01 : p2 ∈ M.closure {b0, b1} :=
        hside01 ▸ M.mem_closure_of_mem' (by simp) hy3p2.mem_ground_right
      have hS3_ne_01 : M.closure {x3, p2} ≠ M.closure {b0, b1} := fun heq => hb2_not01 (heq ▸ h2_3)
      have hb1_p2 : Par M b1 p2 := par_of_mem_inter_ne hM hx3p2 h01 hS3_ne_01
        hb1_ind hy3p2.indep_right hb1_3 (M.mem_closure_of_mem' (by simp) h01.mem_ground_right)
        (M.mem_closure_of_mem' (by simp) hx3p2.mem_ground_right) hp2_01
      have hp2_S2 : p2 ∈ M.closure {y1, y3} :=
        M.closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr hb1_2) hb1_p2.symm.2.2
      have hS2_01 : M.closure {y1, y3} = M.closure {b0, b1} :=
        (closure_pair_eq_of_mem hM hy1y3 hy3p2
          (M.mem_closure_of_mem' (by simp) hy1y3.mem_ground_right) hp2_S2).symm.trans hside01
      have hy1_01 : y1 ∈ M.closure {b0, b1} :=
        hS2_01 ▸ M.mem_closure_of_mem' (by simp) hy1y3.mem_ground_left
      have hy1_02 : y1 ∈ M.closure {b0, b2} :=
        hside02 ▸ M.mem_closure_of_mem' (by simp) hp1y1.mem_ground_right
      have hy1_b0 : Par M y1 b0 := par_of_mem_inter_ne hM h01 h02 hside_ne
        hp1y1.indep_right hb0_ind hy1_01 hy1_02
        (M.mem_closure_of_mem' (by simp) h01.mem_ground_left)
        (M.mem_closure_of_mem' (by simp) h02.mem_ground_left)
      have hb0x3 : Indep2 M b0 x3 := hy1_b0.indep2_left hy1x3
      have hcl_eq : M.closure {b0, b1} = M.closure {b0, x3} :=
        closure_pair_eq_of_mem hM hb0x3 h01 (M.mem_closure_of_mem' (by simp) hb0x3.mem_ground_left)
          (hy1_b0.closure_pair_eq_left ▸ h1_2)
      have hx3_01 : x3 ∈ M.closure {b0, b1} :=
        hcl_eq ▸ M.mem_closure_of_mem' (by simp) hb0x3.mem_ground_right
      exact hb2_not01 ((closure_pair_eq_of_mem hM h01 hx3p2 hx3_01 hp2_01) ▸ h2_3)
    · have hp1_02 : p1 ∈ M.closure {b0, b2} :=
        hside02 ▸ M.mem_closure_of_mem' (by simp) hp1y1.mem_ground_left
      have hS1_ne_02 : M.closure {p1, z1} ≠ M.closure {b0, b2} := fun heq => hb1_not02 (heq ▸ h1_1)
      have hb2_p1 : Par M b2 p1 := par_of_mem_inter_ne hM hp1z1 h02 hS1_ne_02
        hb2_ind hp1y1.indep_left hb2_1 (M.mem_closure_of_mem' (by simp) h02.mem_ground_right)
        (M.mem_closure_of_mem' (by simp) hp1z1.mem_ground_left) hp1_02
      have hp1_S2 : p1 ∈ M.closure {y1, y3} :=
        M.closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr hb2_2) hb2_p1.symm.2.2
      have hS2_02 : M.closure {y1, y3} = M.closure {b0, b2} :=
        (closure_pair_eq_of_mem hM hy1y3 hp1y1 hp1_S2
          (M.mem_closure_of_mem' (by simp) hy1y3.mem_ground_left)).symm.trans hside02
      have hy3_02 : y3 ∈ M.closure {b0, b2} :=
        hS2_02 ▸ M.mem_closure_of_mem' (by simp) hy1y3.mem_ground_right
      have hy3_01 : y3 ∈ M.closure {b0, b1} :=
        hside01 ▸ M.mem_closure_of_mem' (by simp) hy3p2.mem_ground_left
      have hy3_b0 : Par M y3 b0 := par_of_mem_inter_ne hM h01 h02 hside_ne
        hy3p2.indep_left hb0_ind hy3_01 hy3_02
        (M.mem_closure_of_mem' (by simp) h01.mem_ground_left)
        (M.mem_closure_of_mem' (by simp) h02.mem_ground_left)
      have hz1b0 : Indep2 M z1 b0 := hy3_b0.indep2_right hz1y3
      have hcl_eq : M.closure {b0, b2} = M.closure {z1, b0} :=
        closure_pair_eq_of_mem hM hz1b0 h02 (M.mem_closure_of_mem' (by simp) hz1b0.mem_ground_right)
          (hy3_b0.closure_pair_eq_right ▸ h2_2)
      have hz1_02 : z1 ∈ M.closure {b0, b2} :=
        hcl_eq ▸ M.mem_closure_of_mem' (by simp) hz1b0.mem_ground_left
      exact hb1_not02 ((closure_pair_eq_of_mem hM h02 hp1z1 hp1_02 hz1_02) ▸ h1_1)
    · have hS1_12 : M.closure {p1, z1} = M.closure {b1, b2} := by
        rcases h12_side with h | h | h
        · exact absurd (h ▸ M.mem_closure_of_mem' (by simp) h01.mem_ground_left) hb0_not_S1
        · exact absurd (h ▸ M.mem_closure_of_mem' (by simp) h02.mem_ground_left) hb0_not_S1
        · exact h
      have hS2_12 : M.closure {y1, y3} = M.closure {b1, b2} := h12_eq.symm.trans hS1_12
      have hp1_12 : p1 ∈ M.closure {b1, b2} :=
        hS1_12 ▸ M.mem_closure_of_mem' (by simp) hp1z1.mem_ground_left
      have hy1_12 : y1 ∈ M.closure {b1, b2} :=
        hS2_12 ▸ M.mem_closure_of_mem' (by simp) hy1y3.mem_ground_left
      exact hb0_not12 ((closure_pair_eq_of_mem hM h12 hp1y1 hp1_12 hy1_12) ▸ h0_1)
    · exact hS1_ne_S3 h13_eq
    · have hS3_12 : M.closure {x3, p2} = M.closure {b1, b2} := by
        rcases h23_side with h | h | h
        · exact absurd ((h23_eq.symm.trans h) ▸ M.mem_closure_of_mem' (by simp) h01.mem_ground_left)
            hb0_not_S3
        · exact absurd ((h23_eq.symm.trans h) ▸ M.mem_closure_of_mem' (by simp) h02.mem_ground_left)
            hb0_not_S3
        · exact h23_eq.symm.trans h
      have hS2_12 : M.closure {y1, y3} = M.closure {b1, b2} := h23_eq.trans hS3_12
      have hp2_12 : p2 ∈ M.closure {b1, b2} :=
        hS3_12 ▸ M.mem_closure_of_mem' (by simp) hx3p2.mem_ground_right
      have hy3_12 : y3 ∈ M.closure {b1, b2} :=
        hS2_12 ▸ M.mem_closure_of_mem' (by simp) hy1y3.mem_ground_right
      exact hb0_not12 ((closure_pair_eq_of_mem hM h12 hy3p2 hy3_12 hp2_12) ▸ h0_3)

private lemma rank3_bridge_nondeg {p1 y1 x3 z1 y3 p2 b0 b1 b2 : α}
    (hM : M.eRank = 3)
    (hC1 : M.IsBase {p1, y1, x3}) (hC2 : M.IsBase {z1, y3, p2}) (hB : M.IsBase {b0, b1, b2})
    (hy1z1 : Indep2 M y1 z1) (hx3y3 : Indep2 M x3 y3)
    (hp1z1 : Indep2 M p1 z1) (hx3p2 : Indep2 M x3 p2) (hz1x3 : Indep2 M z1 x3)
    (hfail0 : ∀ x y z, {x, y, z} = ({b0, b1, b2} : Set α) →
      ¬ (M.IsBase {p1, y1, x} ∧ M.IsBase {z1, x3, y} ∧ M.IsBase {y3, p2, z}))
    (hfail1 : ∀ x y z, {x, y, z} = ({b0, b1, b2} : Set α) →
      ¬ (M.IsBase {p1, z1, x} ∧ M.IsBase {y1, x3, y} ∧ M.IsBase {y3, p2, z}))
    (hfail2 : ∀ x y z, {x, y, z} = ({b0, b1, b2} : Set α) →
      ¬ (M.IsBase {p1, y1, x} ∧ M.IsBase {z1, y3, y} ∧ M.IsBase {x3, p2, z}))
    (hfail3 : Indep2 M y1 y3 → ∀ x y z, {x, y, z} = ({b0, b1, b2} : Set α) →
      ¬ (M.IsBase {p1, z1, x} ∧ M.IsBase {y1, y3, y} ∧ M.IsBase {x3, p2, z})) :
    False := by
  have hp1y1 : Indep2 M p1 y1 := isBase_rank3_indep2_12 hM hC1
  have hy1x3 : Indep2 M y1 x3 := isBase_rank3_indep2_23 hM hC1
  have hz1y3 : Indep2 M z1 y3 := isBase_rank3_indep2_12 hM hC2
  have hy3p2 : Indep2 M y3 p2 := isBase_rank3_indep2_23 hM hC2
  have hx3_not_p1y1 : x3 ∉ M.closure {p1, y1} := isBase_rank3_notMem_closure hM hC1
  have hp1_not_y1x3 : p1 ∉ M.closure {y1, x3} :=
    isBase_rank3_notMem_closure hM (triple_rot1 p1 y1 x3 ▸ hC1)
  have hz1_not_y3p2 : z1 ∉ M.closure {y3, p2} :=
    isBase_rank3_notMem_closure hM (triple_rot1 z1 y3 p2 ▸ hC2)
  have hp2_not_z1y3 : p2 ∉ M.closure {z1, y3} := isBase_rank3_notMem_closure hM hC2
  have hall0 := hall_three_lines hM hp1y1 hz1x3 hy3p2 hB hfail0
  have hL1_ne_L2 : M.closure {p1, y1} ≠ M.closure {z1, x3} := fun heq =>
    hx3_not_p1y1 (heq ▸ M.mem_closure_of_mem' (by simp) hz1x3.mem_ground_right)
  have hL2_ne_L3 : M.closure {z1, x3} ≠ M.closure {y3, p2} := fun heq =>
    hz1_not_y3p2 (heq ▸ M.mem_closure_of_mem' (by simp) hz1x3.mem_ground_left)
  have hQ1_ne_Q2 : M.closure {p1, z1} ≠ M.closure {y1, x3} := fun heq =>
    hp1_not_y1x3 (heq ▸ M.mem_closure_of_mem' (by simp) hp1z1.mem_ground_left)
  have hQ1_ne_Q3 : M.closure {p1, z1} ≠ M.closure {y3, p2} := fun heq =>
    hz1_not_y3p2 (heq ▸ M.mem_closure_of_mem' (by simp) hp1z1.mem_ground_right)
  have hR1_ne_R3 : M.closure {p1, y1} ≠ M.closure {x3, p2} := fun heq =>
    hx3_not_p1y1 (heq ▸ M.mem_closure_of_mem' (by simp) hx3p2.mem_ground_left)
  have hR2_ne_R3 : M.closure {z1, y3} ≠ M.closure {x3, p2} := fun heq =>
    hp2_not_z1y3 (heq ▸ M.mem_closure_of_mem' (by simp) hx3p2.mem_ground_right)
  have hL1_ne_L3 : M.closure {p1, y1} ≠ M.closure {y3, p2} := by
    intro heq
    have hQ2_ne_Q3 : M.closure {y1, x3} ≠ M.closure {y3, p2} := fun h =>
      hx3_not_p1y1 ((h.trans heq.symm) ▸ M.mem_closure_of_mem' (by simp) hy1x3.mem_ground_right)
    exact no_hall_of_disjoint_triple hM hp1z1 hy1x3 hy3p2 hB hQ1_ne_Q2 hQ1_ne_Q3 hQ2_ne_Q3
      (fun b hb h1 h2 h3 => by
        have hby1 : Par M b y1 := par_of_mem_inter_ne hM hp1y1 hy1x3
          (fun h => hx3_not_p1y1 (h ▸ M.mem_closure_of_mem' (by simp) hy1x3.mem_ground_right))
          hb hp1y1.indep_right (heq ▸ h3) h2
          (M.mem_closure_of_mem' (by simp) hp1y1.mem_ground_right)
          (M.mem_closure_of_mem' (by simp) hy1x3.mem_ground_left)
        have hy1_Q1 : y1 ∈ M.closure {p1, z1} :=
          M.closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr h1) hby1.symm.2.2
        have hQ1_L1 : M.closure {p1, z1} = M.closure {p1, y1} :=
          (closure_pair_eq_of_mem hM hp1z1 hp1y1
            (M.mem_closure_of_mem' (by simp) hp1z1.mem_ground_left) hy1_Q1).symm
        exact hQ1_ne_Q3 (hQ1_L1.trans heq))
      hfail1
  have hCh0_triple : ∃ u0 u1 u2, {u0, u1, u2} = ({b0, b1, b2} : Set α) ∧
      u0 ∈ M.closure {p1, y1} ∧ u0 ∈ M.closure {z1, x3} ∧ u0 ∈ M.closure {y3, p2} := by
    rcases hall0 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨b0, b1, b2, rfl, h1, h2, h3⟩
    · exact ⟨b1, b0, b2, (triple_swap12 b0 b1 b2).symm, h1, h2, h3⟩
    · exact ⟨b2, b0, b1, (triple_rot2 b0 b1 b2).symm, h1, h2, h3⟩
    · exact absurd h hL1_ne_L2
    · exact absurd h hL1_ne_L3
    · exact absurd h hL2_ne_L3
  obtain ⟨u0, u1, u2, hu_eq, hu0_1, hu0_2, hu0_3⟩ := hCh0_triple
  have hBu : M.IsBase {u0, u1, u2} := hu_eq.symm ▸ hB
  have hu0_ind : M.Indep {u0} := indep_singleton_of_isBase_mem hBu (by simp)
  have hQ2_ne_Q3 : M.closure {y1, x3} ≠ M.closure {y3, p2} := by
    intro heq
    have hu0_y1 : Par M u0 y1 := par_of_mem_inter_ne hM hp1y1 hy1x3
      (fun h => hx3_not_p1y1 (h ▸ M.mem_closure_of_mem' (by simp) hy1x3.mem_ground_right))
      hu0_ind hp1y1.indep_right hu0_1 (heq ▸ hu0_3)
      (M.mem_closure_of_mem' (by simp) hp1y1.mem_ground_right)
      (M.mem_closure_of_mem' (by simp) hy1x3.mem_ground_left)
    have hy1_z1x3 : y1 ∈ M.closure {z1, x3} :=
      M.closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr hu0_2) hu0_y1.symm.2.2
    have hcl_eq : M.closure {y1, x3} = M.closure {z1, x3} :=
      closure_pair_eq_of_mem hM hz1x3 hy1x3 hy1_z1x3
        (M.mem_closure_of_mem' (by simp) hz1x3.mem_ground_right)
    exact hL2_ne_L3 (hcl_eq.symm.trans heq)
  have hCh1_not_u0 :
      ¬ (u0 ∈ M.closure {p1, z1} ∧ u0 ∈ M.closure {y1, x3} ∧ u0 ∈ M.closure {y3, p2}) := by
    rintro ⟨h1, h2, _⟩
    have hu0_y1 : Par M u0 y1 := par_of_mem_inter_ne hM hp1y1 hy1x3
      (fun h => hx3_not_p1y1 (h ▸ M.mem_closure_of_mem' (by simp) hy1x3.mem_ground_right))
      hu0_ind hp1y1.indep_right hu0_1 h2
      (M.mem_closure_of_mem' (by simp) hp1y1.mem_ground_right)
      (M.mem_closure_of_mem' (by simp) hy1x3.mem_ground_left)
    have hy1_p1z1 : y1 ∈ M.closure {p1, z1} :=
      M.closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr h1) hu0_y1.symm.2.2
    have hz1_p1y1 : z1 ∈ M.closure {p1, y1} :=
      (closure_pair_eq_of_mem hM hp1z1 hp1y1
        (M.mem_closure_of_mem' (by simp) hp1z1.mem_ground_left) hy1_p1z1) ▸
      M.mem_closure_of_mem' (by simp) hp1z1.mem_ground_right
    have hy1_z1x3 : y1 ∈ M.closure {z1, x3} :=
      M.closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr hu0_2) hu0_y1.symm.2.2
    have e1 := closure_pair_eq_of_mem hM hp1y1 hy1z1
      (M.mem_closure_of_mem' (by simp) hp1y1.mem_ground_right) hz1_p1y1
    have e2 := closure_pair_eq_of_mem hM hz1x3 hy1z1 hy1_z1x3
      (M.mem_closure_of_mem' (by simp) hz1x3.mem_ground_left)
    exact hL1_ne_L2 (e1.symm.trans e2)
  have hR1_ne_R2 : M.closure {p1, y1} ≠ M.closure {z1, y3} := by
    intro heq
    have hu0_y3 : Par M u0 y3 := par_of_mem_inter_ne hM hz1y3 hy3p2
      (fun h => hz1_not_y3p2 (h ▸ M.mem_closure_of_mem' (by simp) hz1y3.mem_ground_left))
      hu0_ind hy3p2.indep_left (heq ▸ hu0_1) hu0_3
      (M.mem_closure_of_mem' (by simp) hz1y3.mem_ground_right)
      (M.mem_closure_of_mem' (by simp) hy3p2.mem_ground_left)
    have hy3_z1x3 : y3 ∈ M.closure {z1, x3} :=
      M.closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr hu0_2) hu0_y3.symm.2.2
    have hcl_eq := closure_pair_eq_of_mem hM hz1x3 hz1y3
      (M.mem_closure_of_mem' (by simp) hz1x3.mem_ground_left) hy3_z1x3
    exact hL1_ne_L2 (heq.trans hcl_eq)
  have hCh2_not_u0 :
      ¬ (u0 ∈ M.closure {p1, y1} ∧ u0 ∈ M.closure {z1, y3} ∧ u0 ∈ M.closure {x3, p2}) := by
    rintro ⟨_, h2, h3⟩
    have hu0_y3 : Par M u0 y3 := par_of_mem_inter_ne hM hz1y3 hy3p2
      (fun h => hz1_not_y3p2 (h ▸ M.mem_closure_of_mem' (by simp) hz1y3.mem_ground_left))
      hu0_ind hy3p2.indep_left h2 hu0_3
      (M.mem_closure_of_mem' (by simp) hz1y3.mem_ground_right)
      (M.mem_closure_of_mem' (by simp) hy3p2.mem_ground_left)
    have hy3_x3p2 : y3 ∈ M.closure {x3, p2} :=
      M.closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr h3) hu0_y3.symm.2.2
    have hx3_y3p2 : x3 ∈ M.closure {y3, p2} :=
      (closure_pair_eq_of_mem hM hx3p2 hy3p2 hy3_x3p2
        (M.mem_closure_of_mem' (by simp) hx3p2.mem_ground_right)) ▸
      M.mem_closure_of_mem' (by simp) hx3p2.mem_ground_left
    have hy3_z1x3 : y3 ∈ M.closure {z1, x3} :=
      M.closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr hu0_2) hu0_y3.symm.2.2
    have e1 := closure_pair_eq_of_mem hM hy3p2 hx3y3 hx3_y3p2
      (M.mem_closure_of_mem' (by simp) hy3p2.mem_ground_left)
    have e2 := closure_pair_eq_of_mem hM hz1x3 hx3y3
      (M.mem_closure_of_mem' (by simp) hz1x3.mem_ground_right) hy3_z1x3
    exact hL2_ne_L3 (e2.symm.trans e1)
  have hall1u :=
    hall_three_lines hM hp1z1 hy1x3 hy3p2 hBu (fun x y z hs => hfail1 x y z (hs.trans hu_eq))
  have hall2u :=
    hall_three_lines hM hp1y1 hz1y3 hx3p2 hBu (fun x y z hs => hfail2 x y z (hs.trans hu_eq))
  have hCh1_u12 : (u1 ∈ M.closure {p1, z1} ∧ u1 ∈ M.closure {y1, x3} ∧ u1 ∈ M.closure {y3, p2}) ∨
      (u2 ∈ M.closure {p1, z1} ∧ u2 ∈ M.closure {y1, x3} ∧ u2 ∈ M.closure {y3, p2}) := by
    rcases hall1u with h | h | h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact absurd h hCh1_not_u0
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hQ1_ne_Q2
    · exact absurd h hQ1_ne_Q3
    · exact absurd h hQ2_ne_Q3
  have hCh2_u12 : (u1 ∈ M.closure {p1, y1} ∧ u1 ∈ M.closure {z1, y3} ∧ u1 ∈ M.closure {x3, p2}) ∨
      (u2 ∈ M.closure {p1, y1} ∧ u2 ∈ M.closure {z1, y3} ∧ u2 ∈ M.closure {x3, p2}) := by
    rcases hall2u with h | h | h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact absurd h hCh2_not_u0
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hR1_ne_R2
    · exact absurd h hR1_ne_R3
    · exact absurd h hR2_ne_R3
  have hnot_same : ∀ v, Indep2 M u0 v →
      v ∈ M.closure {p1, y1} → v ∈ M.closure {y3, p2} → False := by
    intro v huv hv1 hv3
    exact hL1_ne_L3 ((closure_pair_eq_of_mem hM hp1y1 huv hu0_1 hv1).symm.trans
      (closure_pair_eq_of_mem hM hy3p2 huv hu0_3 hv3))
  rcases hCh1_u12 with ⟨h11, h12, h13⟩ | ⟨h11, h12, h13⟩
  · rcases hCh2_u12 with ⟨h21, _, _⟩ | ⟨h21, h22, h23⟩
    · exact hnot_same u1 (isBase_rank3_indep2_12 hM hBu) h21 h13
    · exact rank3_bridge_step3 hM hC1 hC2 hBu hy1z1 hx3y3 hp1z1 hx3p2 hz1x3
        hu0_1 hu0_2 hu0_3 h11 h12 h13 h21 h22 h23
        (fun h x y z hs => hfail3 h x y z (hs.trans hu_eq))
  · rcases hCh2_u12 with ⟨h21, h22, h23⟩ | ⟨h21, _, _⟩
    · have hBu' : M.IsBase {u0, u2, u1} := triple_swap23 u0 u1 u2 ▸ hBu
      have hu_eq' : ({u0, u2, u1} : Set α) = {b0, b1, b2} :=
        (triple_swap23 u0 u1 u2).symm.trans hu_eq
      exact rank3_bridge_step3 hM hC1 hC2 hBu' hy1z1 hx3y3 hp1z1 hx3p2 hz1x3
        hu0_1 hu0_2 hu0_3 h11 h12 h13 h21 h22 h23
        (fun h x y z hs => hfail3 h x y z (hs.trans hu_eq'))
    · exact hnot_same u2 (isBase_rank3_indep2_13 hM hBu) h21 h13

/-- **Universal Rank-3 Basis-Insertion Lemma (100% Analytic, Zero SAT):** -/
theorem rank3_basis_insertion {p1 y1 x3 z1 y3 p2 : α} {B : Set α}
    (hM : M.eRank = 3)
    (hC1 : M.IsBase {p1, y1, x3}) (hC2 : M.IsBase {z1, y3, p2}) (hB : M.IsBase B)
    (hy1z1 : Indep2 M y1 z1) (hx3y3 : Indep2 M x3 y3) :
    ∃ y1' z1' x3' y3' x2 y2 z2,
      ((y1' = y1 ∧ z1' = z1) ∨ (y1' = z1 ∧ z1' = y1)) ∧
      ((x3' = x3 ∧ y3' = y3) ∨ (x3' = y3 ∧ y3' = x3)) ∧
      {x2, y2, z2} = B ∧
      M.IsBase {p1, y1', x2} ∧ M.IsBase {z1', y2, x3'} ∧ M.IsBase {z2, y3', p2} := by
  obtain ⟨b0, b1, b2, _, _, _, hBeq⟩ := isBase_rank3_exists hM hB
  subst hBeq
  by_contra hnone
  have hfail_choice : ∀ y1' z1' x3' y3',
      ((y1' = y1 ∧ z1' = z1) ∨ (y1' = z1 ∧ z1' = y1)) →
      ((x3' = x3 ∧ y3' = y3) ∨ (x3' = y3 ∧ y3' = x3)) →
      ∀ x2 y2 z2, {x2, y2, z2} = ({b0, b1, b2} : Set α) →
        ¬ (M.IsBase {p1, y1', x2} ∧ M.IsBase {z1', x3', y2} ∧ M.IsBase {y3', p2, z2}) := by
    intro y1' z1' x3' y3' h1 h2 x2 y2 z2 hs ⟨ha, hb, hc⟩
    exact hnone ⟨y1', z1', x3', y3', x2, y2, z2, h1, h2, hs, ha,
      triple_swap23 z1' x3' y2 ▸ hb, triple_rot2 y3' p2 z2 ▸ hc⟩
  have hp1y1 : Indep2 M p1 y1 := isBase_rank3_indep2_12 hM hC1
  have hp1x3 : Indep2 M p1 x3 := isBase_rank3_indep2_13 hM hC1
  have hy1x3 : Indep2 M y1 x3 := isBase_rank3_indep2_23 hM hC1
  have hz1y3 : Indep2 M z1 y3 := isBase_rank3_indep2_12 hM hC2
  have hz1p2 : Indep2 M z1 p2 := isBase_rank3_indep2_13 hM hC2
  have hy3p2 : Indep2 M y3 p2 := isBase_rank3_indep2_23 hM hC2
  have hx3_not_p1y1 : x3 ∉ M.closure {p1, y1} := isBase_rank3_notMem_closure hM hC1
  have hp1_not_y1x3 : p1 ∉ M.closure {y1, x3} :=
    isBase_rank3_notMem_closure hM (triple_rot1 p1 y1 x3 ▸ hC1)
  have hz1_not_y3p2 : z1 ∉ M.closure {y3, p2} :=
    isBase_rank3_notMem_closure hM (triple_rot1 z1 y3 p2 ▸ hC2)
  rcases par_or_indep2 hp1y1.indep_left hz1y3.indep_left with hpar_p1z1 | hp1z1
  · have hz1x3 : Indep2 M z1 x3 := hpar_p1z1.indep2_left hp1x3
    have hcl_z1x3 : M.closure {z1, x3} = M.closure {p1, x3} := hpar_p1z1.symm.closure_pair_eq_left
    have hL1_ne_L2 : M.closure {p1, y1} ≠ M.closure {z1, x3} := fun heq =>
      hx3_not_p1y1 (heq ▸ M.mem_closure_of_mem' (by simp) hz1x3.mem_ground_right)
    have hL1_ne_L3 : M.closure {p1, y1} ≠ M.closure {y3, p2} := fun heq =>
      hz1_not_y3p2 (M.closure_subset_closure_of_subset_closure
        (singleton_subset_iff.mpr (heq ▸ M.mem_closure_of_mem' (by simp) hp1y1.mem_ground_left))
        hpar_p1z1.symm.2.2)
    have hL2_ne_L3 : M.closure {z1, x3} ≠ M.closure {y3, p2} := fun heq =>
      hz1_not_y3p2 (heq ▸ M.mem_closure_of_mem' (by simp) hz1x3.mem_ground_left)
    exact no_hall_of_disjoint_triple hM hp1y1 hz1x3 hy3p2 hB hL1_ne_L2 hL1_ne_L3 hL2_ne_L3
      (fun b hb h1 h2 h3 => by
        have hbp1 : Par M b p1 := par_of_mem_inter_ne hM hp1y1 hz1x3 hL1_ne_L2 hb hp1y1.indep_left
          h1 h2 (M.mem_closure_of_mem' (by simp) hp1y1.mem_ground_left)
          (hcl_z1x3 ▸ M.mem_closure_of_mem' (by simp) hp1x3.mem_ground_left)
        exact hz1_not_y3p2 (M.closure_subset_closure_of_subset_closure
          (singleton_subset_iff.mpr h3) (hpar_p1z1.symm.trans hbp1.symm).2.2))
      (hfail_choice y1 z1 x3 y3 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩))
  rcases par_or_indep2 hp1x3.indep_right hy3p2.indep_right with hpar_x3p2 | hx3p2
  · have hz1x3 : Indep2 M z1 x3 := hpar_x3p2.symm.indep2_right hz1p2
    have hcl_z1x3 : M.closure {z1, x3} = M.closure {z1, p2} := hpar_x3p2.closure_pair_eq_right
    have hL1_ne_L2 : M.closure {p1, y1} ≠ M.closure {z1, x3} := fun heq =>
      hx3_not_p1y1 (heq ▸ M.mem_closure_of_mem' (by simp) hz1x3.mem_ground_right)
    have hL2_ne_L3 : M.closure {z1, x3} ≠ M.closure {y3, p2} := fun heq =>
      hz1_not_y3p2 (heq ▸ M.mem_closure_of_mem' (by simp) hz1x3.mem_ground_left)
    have hL1_ne_L3 : M.closure {p1, y1} ≠ M.closure {y3, p2} := fun heq =>
      hx3_not_p1y1 (M.closure_subset_closure_of_subset_closure
        (singleton_subset_iff.mpr
          (heq.symm ▸ M.mem_closure_of_mem' (by simp) hy3p2.mem_ground_right))
        hpar_x3p2.2.2)
    exact no_hall_of_disjoint_triple hM hp1y1 hz1x3 hy3p2 hB hL1_ne_L2 hL1_ne_L3 hL2_ne_L3
      (fun b hb h1 h2 h3 => by
        have hbp2 : Par M b p2 := par_of_mem_inter_ne hM hz1x3 hy3p2 hL2_ne_L3 hb hy3p2.indep_right
          h2 h3 (hcl_z1x3 ▸ M.mem_closure_of_mem' (by simp) hz1p2.mem_ground_right)
          (M.mem_closure_of_mem' (by simp) hy3p2.mem_ground_right)
        exact hx3_not_p1y1 (M.closure_subset_closure_of_subset_closure
          (singleton_subset_iff.mpr h1) (hpar_x3p2.trans hbp2.symm).2.2))
      (hfail_choice y1 z1 x3 y3 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩))
  rcases par_or_indep2 hz1y3.indep_left hp1x3.indep_right with hpar_z1x3 | hz1x3
  · have hcl_p1z1 : M.closure {p1, z1} = M.closure {p1, x3} := hpar_z1x3.closure_pair_eq_right
    have hQ1_ne_Q2 : M.closure {p1, z1} ≠ M.closure {y1, x3} := fun heq =>
      hp1_not_y1x3 (heq ▸ M.mem_closure_of_mem' (by simp) hp1z1.mem_ground_left)
    have hQ1_ne_Q3 : M.closure {p1, z1} ≠ M.closure {y3, p2} := fun heq =>
      hz1_not_y3p2 (heq ▸ M.mem_closure_of_mem' (by simp) hp1z1.mem_ground_right)
    have hQ2_ne_Q3 : M.closure {y1, x3} ≠ M.closure {y3, p2} := fun heq =>
      hz1_not_y3p2 (M.closure_subset_closure_of_subset_closure
        (singleton_subset_iff.mpr (heq ▸ M.mem_closure_of_mem' (by simp) hy1x3.mem_ground_right))
        hpar_z1x3.2.2)
    exact no_hall_of_disjoint_triple hM hp1z1 hy1x3 hy3p2 hB hQ1_ne_Q2 hQ1_ne_Q3 hQ2_ne_Q3
      (fun b hb h1 h2 h3 => by
        have hbx3 : Par M b x3 := par_of_mem_inter_ne hM hp1z1 hy1x3 hQ1_ne_Q2 hb hy1x3.indep_right
          h1 h2 (hcl_p1z1 ▸ M.mem_closure_of_mem' (by simp) hp1x3.mem_ground_right)
          (M.mem_closure_of_mem' (by simp) hy1x3.mem_ground_right)
        exact hz1_not_y3p2 (M.closure_subset_closure_of_subset_closure
          (singleton_subset_iff.mpr h3) (hpar_z1x3.trans hbx3.symm).2.2))
      (hfail_choice z1 y1 x3 y3 (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩))
  exact rank3_bridge_nondeg hM hC1 hC2 hB hy1z1 hx3y3 hp1z1 hx3p2 hz1x3
    (hfail_choice y1 z1 x3 y3 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩))
    (hfail_choice z1 y1 x3 y3 (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩))
    (hfail_choice y1 z1 y3 x3 (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩))
    (fun _ => hfail_choice z1 y1 y3 x3 (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩))

end Rank3HallBridge

end Rota2Sum

end

end Papers.rota_2sum_rank5
