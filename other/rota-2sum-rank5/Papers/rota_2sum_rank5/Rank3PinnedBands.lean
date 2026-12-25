module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Rota's Basis Conjecture for Two-Sums of Rank at Most Four Matroids and All Rank-Five Matroids Without Three-Connected Simplification",
Hexagon 2612.01721v1 (2026), https://hexagonmath.org/2612.01721v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/rota-2sum-rank5-lean/tree/7da42aa3642cb3119ff633caa0c3a49606685cbc
-/

public import Papers.rota_2sum_rank5.Rank1And2PinnedBands

/-!
# Theorem B2: Unconditional Analytic Rank-3 Pinned Cyclic Bands

Section 3 of `Rank2And3PinnedBands`: universal rank-3 basis insertion, Hall's marriage theorem on 3 lines, and `rank3_pinned_cyclic_band`.
-/

namespace Papers.rota_2sum_rank5

@[expose] public section

open Set Matroid
open scoped BigOperators

namespace Rota2Sum

/-! ### Section 3: Universal Rank-3 Basis Insertion, Rank-3 Cyclic Band & Hall on 3 Lines -/

section Rank3Analytic

variable {α : Type*} {M : Matroid α}

/-- Pure Boolean 3×3 Hall lemma, checked by kernel reduction `rfl` on 512 Bool combinations (zero extra axioms!). -/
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
       (((p00 && p10 && p01 && p11) || ((p00 && p20 && p01 && p21) || (p10 && p20 && p11 && p21))) ||
        (((p00 && p10 && p02 && p12) || ((p00 && p20 && p02 && p22) || (p10 && p20 && p12 && p22))) ||
         ((p01 && p11 && p02 && p12) || ((p01 && p21 && p02 && p22) || (p11 && p21 && p12 && p22))))))))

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
       (((p00 && p10 && p01 && p11) || ((p00 && p20 && p01 && p21) || (p10 && p20 && p11 && p21))) ||
        (((p00 && p10 && p02 && p12) || ((p00 && p20 && p02 && p22) || (p10 && p20 && p12 && p22))) ||
         ((p01 && p11 && p02 && p12) || ((p01 && p21 && p02 && p22) || (p11 && p21 && p12 && p22)))))))) = true := by
  have h := all_bool_apply (all_bool_apply (all_bool_apply (all_bool_apply (all_bool_apply
    (all_bool_apply (all_bool_apply (all_bool_apply (all_bool_apply hall3Check_eq_true p00) p01) p02)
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

/-- **Hall's Marriage Theorem on 3 Lines (Direct Mathlib `Finset.all_card_le_biUnion_card_iff_exists_injective` Proof):**
Given three pairwise-distinct rank-2 lines `L₀ = cl{u₁,v₁}`, `L₁ = cl{u₂,v₂}`, `L₂ = cl{u₃,v₃}`
whose triple intersection contains no independent point (including all non-simple parallel classes!),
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
    (h0_1 : b0 ∈ M.closure {p1, y1}) (h0_2 : b0 ∈ M.closure {z1, x3}) (h0_3 : b0 ∈ M.closure {y3, p2})
    (h1_1 : b1 ∈ M.closure {p1, z1}) (h1_2 : b1 ∈ M.closure {y1, x3}) (h1_3 : b1 ∈ M.closure {y3, p2})
    (h2_1 : b2 ∈ M.closure {p1, y1}) (h2_2 : b2 ∈ M.closure {z1, y3}) (h2_3 : b2 ∈ M.closure {x3, p2})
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
  · have hy1_02 : y1 ∈ M.closure {b0, b2} := hside02 ▸ M.mem_closure_of_mem' (by simp) hp1y1.mem_ground_right
    have hy1_01 : y1 ∈ M.closure {b0, b1} := hside01 ▸
      M.closure_subset_closure_of_subset_closure
        (singleton_subset_iff.mpr (M.mem_closure_of_mem' (by simp) hy3p2.mem_ground_left)) hpar13.2.2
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
    have hp2_01 : p2 ∈ M.closure {b0, b1} := hside01 ▸ M.mem_closure_of_mem' (by simp) hy3p2.mem_ground_right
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
    · have hp2_01 : p2 ∈ M.closure {b0, b1} := hside01 ▸ M.mem_closure_of_mem' (by simp) hy3p2.mem_ground_right
      have hS3_ne_01 : M.closure {x3, p2} ≠ M.closure {b0, b1} := fun heq => hb2_not01 (heq ▸ h2_3)
      have hb1_p2 : Par M b1 p2 := par_of_mem_inter_ne hM hx3p2 h01 hS3_ne_01
        hb1_ind hy3p2.indep_right hb1_3 (M.mem_closure_of_mem' (by simp) h01.mem_ground_right)
        (M.mem_closure_of_mem' (by simp) hx3p2.mem_ground_right) hp2_01
      have hp2_S2 : p2 ∈ M.closure {y1, y3} :=
        M.closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr hb1_2) hb1_p2.symm.2.2
      have hS2_01 : M.closure {y1, y3} = M.closure {b0, b1} :=
        (closure_pair_eq_of_mem hM hy1y3 hy3p2
          (M.mem_closure_of_mem' (by simp) hy1y3.mem_ground_right) hp2_S2).symm.trans hside01
      have hy1_01 : y1 ∈ M.closure {b0, b1} := hS2_01 ▸ M.mem_closure_of_mem' (by simp) hy1y3.mem_ground_left
      have hy1_02 : y1 ∈ M.closure {b0, b2} := hside02 ▸ M.mem_closure_of_mem' (by simp) hp1y1.mem_ground_right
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
    · have hp1_02 : p1 ∈ M.closure {b0, b2} := hside02 ▸ M.mem_closure_of_mem' (by simp) hp1y1.mem_ground_left
      have hS1_ne_02 : M.closure {p1, z1} ≠ M.closure {b0, b2} := fun heq => hb1_not02 (heq ▸ h1_1)
      have hb2_p1 : Par M b2 p1 := par_of_mem_inter_ne hM hp1z1 h02 hS1_ne_02
        hb2_ind hp1y1.indep_left hb2_1 (M.mem_closure_of_mem' (by simp) h02.mem_ground_right)
        (M.mem_closure_of_mem' (by simp) hp1z1.mem_ground_left) hp1_02
      have hp1_S2 : p1 ∈ M.closure {y1, y3} :=
        M.closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr hb2_2) hb2_p1.symm.2.2
      have hS2_02 : M.closure {y1, y3} = M.closure {b0, b2} :=
        (closure_pair_eq_of_mem hM hy1y3 hp1y1 hp1_S2
          (M.mem_closure_of_mem' (by simp) hy1y3.mem_ground_left)).symm.trans hside02
      have hy3_02 : y3 ∈ M.closure {b0, b2} := hS2_02 ▸ M.mem_closure_of_mem' (by simp) hy1y3.mem_ground_right
      have hy3_01 : y3 ∈ M.closure {b0, b1} := hside01 ▸ M.mem_closure_of_mem' (by simp) hy3p2.mem_ground_left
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
      have hp1_12 : p1 ∈ M.closure {b1, b2} := hS1_12 ▸ M.mem_closure_of_mem' (by simp) hp1z1.mem_ground_left
      have hy1_12 : y1 ∈ M.closure {b1, b2} := hS2_12 ▸ M.mem_closure_of_mem' (by simp) hy1y3.mem_ground_left
      exact hb0_not12 ((closure_pair_eq_of_mem hM h12 hp1y1 hp1_12 hy1_12) ▸ h0_1)
    · exact hS1_ne_S3 h13_eq
    · have hS3_12 : M.closure {x3, p2} = M.closure {b1, b2} := by
        rcases h23_side with h | h | h
        · exact absurd ((h23_eq.symm.trans h) ▸ M.mem_closure_of_mem' (by simp) h01.mem_ground_left) hb0_not_S3
        · exact absurd ((h23_eq.symm.trans h) ▸ M.mem_closure_of_mem' (by simp) h02.mem_ground_left) hb0_not_S3
        · exact h23_eq.symm.trans h
      have hS2_12 : M.closure {y1, y3} = M.closure {b1, b2} := h23_eq.trans hS3_12
      have hp2_12 : p2 ∈ M.closure {b1, b2} := hS3_12 ▸ M.mem_closure_of_mem' (by simp) hx3p2.mem_ground_right
      have hy3_12 : y3 ∈ M.closure {b1, b2} := hS2_12 ▸ M.mem_closure_of_mem' (by simp) hy1y3.mem_ground_right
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
      closure_pair_eq_of_mem hM hz1x3 hy1x3 hy1_z1x3 (M.mem_closure_of_mem' (by simp) hz1x3.mem_ground_right)
    exact hL2_ne_L3 (hcl_eq.symm.trans heq)
  have hCh1_not_u0 : ¬ (u0 ∈ M.closure {p1, z1} ∧ u0 ∈ M.closure {y1, x3} ∧ u0 ∈ M.closure {y3, p2}) := by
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
    have e1 := closure_pair_eq_of_mem hM hp1y1 hy1z1 (M.mem_closure_of_mem' (by simp) hp1y1.mem_ground_right) hz1_p1y1
    have e2 := closure_pair_eq_of_mem hM hz1x3 hy1z1 hy1_z1x3 (M.mem_closure_of_mem' (by simp) hz1x3.mem_ground_left)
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
    have hcl_eq := closure_pair_eq_of_mem hM hz1x3 hz1y3 (M.mem_closure_of_mem' (by simp) hz1x3.mem_ground_left) hy3_z1x3
    exact hL1_ne_L2 (heq.trans hcl_eq)
  have hCh2_not_u0 : ¬ (u0 ∈ M.closure {p1, y1} ∧ u0 ∈ M.closure {z1, y3} ∧ u0 ∈ M.closure {x3, p2}) := by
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
    have e1 := closure_pair_eq_of_mem hM hy3p2 hx3y3 hx3_y3p2 (M.mem_closure_of_mem' (by simp) hy3p2.mem_ground_left)
    have e2 := closure_pair_eq_of_mem hM hz1x3 hx3y3 (M.mem_closure_of_mem' (by simp) hz1x3.mem_ground_right) hy3_z1x3
    exact hL2_ne_L3 (e2.symm.trans e1)
  have hall1u := hall_three_lines hM hp1z1 hy1x3 hy3p2 hBu (fun x y z hs => hfail1 x y z (hs.trans hu_eq))
  have hall2u := hall_three_lines hM hp1y1 hz1y3 hx3p2 hBu (fun x y z hs => hfail2 x y z (hs.trans hu_eq))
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
  have hnot_same : ∀ v, Indep2 M u0 v → v ∈ M.closure {p1, y1} → v ∈ M.closure {y3, p2} → False := by
    intro v huv hv1 hv3
    exact hL1_ne_L3 ((closure_pair_eq_of_mem hM hp1y1 huv hu0_1 hv1).symm.trans
      (closure_pair_eq_of_mem hM hy3p2 huv hu0_3 hv3))
  rcases hCh1_u12 with ⟨h11, h12, h13⟩ | ⟨h11, h12, h13⟩
  · rcases hCh2_u12 with ⟨h21, _, _⟩ | ⟨h21, h22, h23⟩
    · exact hnot_same u1 (isBase_rank3_indep2_12 hM hBu) h21 h13
    · exact rank3_bridge_step3 hM hC1 hC2 hBu hy1z1 hx3y3 hp1z1 hx3p2 hz1x3
        hu0_1 hu0_2 hu0_3 h11 h12 h13 h21 h22 h23 (fun h x y z hs => hfail3 h x y z (hs.trans hu_eq))
  · rcases hCh2_u12 with ⟨h21, h22, h23⟩ | ⟨h21, _, _⟩
    · have hBu' : M.IsBase {u0, u2, u1} := triple_swap23 u0 u1 u2 ▸ hBu
      have hu_eq' : ({u0, u2, u1} : Set α) = {b0, b1, b2} := (triple_swap23 u0 u1 u2).symm.trans hu_eq
      exact rank3_bridge_step3 hM hC1 hC2 hBu' hy1z1 hx3y3 hp1z1 hx3p2 hz1x3
        hu0_1 hu0_2 hu0_3 h11 h12 h13 h21 h22 h23 (fun h x y z hs => hfail3 h x y z (hs.trans hu_eq'))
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
        (singleton_subset_iff.mpr (heq.symm ▸ M.mem_closure_of_mem' (by simp) hy3p2.mem_ground_right))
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

/-- Elementary symmetric single-element basis exchange for rank-3 matroids. -/
theorem rank3_symm_exchange (hM : M.eRank = 3) {B1 B2 : Set α}
    (hB1 : M.IsBase B1) (hB2 : M.IsBase B2) :
    ∃ x1 y1 z1 x2 y2 z2,
      {x1, y1, z1} = B1 ∧ {x2, y2, z2} = B2 ∧
      M.IsBase {z1, y2, x1} ∧ M.IsBase {z2, y1, x2} := by
  obtain ⟨a, b, c, _, _, _, hB1eq⟩ := isBase_rank3_exists hM hB1
  obtain ⟨d, e, f, _, _, _, hB2eq⟩ := isBase_rank3_exists hM hB2
  subst hB1eq hB2eq
  have hb_ind : M.Indep {b} := indep_singleton_of_isBase_mem hB1 (by simp)
  have hd_ind : M.Indep {d} := indep_singleton_of_isBase_mem hB2 (by simp)
  have he_ind : M.Indep {e} := indep_singleton_of_isBase_mem hB2 (by simp)
  have hf_ind : M.Indep {f} := indep_singleton_of_isBase_mem hB2 (by simp)
  have hB1_bac : M.IsBase {b, a, c} := triple_swap12 a b c ▸ hB1
  rcases par_or_indep2 hb_ind hd_ind with hpar | hbd
  · refine ⟨a, b, c, e, d, f, rfl, (triple_swap12 d e f).symm, ?_, ?_⟩
    · exact triple_rot2 d a c ▸ hpar.isBase_rank3_left hM hB1_bac
    · exact triple_rot2 b e f ▸ hpar.symm.isBase_rank3_left hM hB2
  rcases par_or_indep2 hb_ind he_ind with hpar | hbe
  · refine ⟨a, b, c, d, e, f, rfl, rfl, ?_, ?_⟩
    · exact triple_rot2 e a c ▸ hpar.isBase_rank3_left hM hB1_bac
    · exact triple_rot2 b d f ▸ hpar.symm.isBase_rank3_left hM (triple_swap12 d e f ▸ hB2)
  rcases par_or_indep2 hb_ind hf_ind with hpar | hbf
  · refine ⟨a, b, c, d, f, e, rfl, (triple_swap23 d e f).symm, ?_, ?_⟩
    · exact triple_rot2 f a c ▸ hpar.isBase_rank3_left hM hB1_bac
    · exact triple_rot2 b d e ▸ hpar.symm.isBase_rank3_left hM (triple_rot2 d e f ▸ hB2)
  have hac2 : Indep2 M a c := isBase_rank3_indep2_13 hM hB1
  have hde2 : Indep2 M d e := isBase_rank3_indep2_12 hM hB2
  have hdf2 : Indep2 M d f := isBase_rank3_indep2_13 hM hB2
  have hef2 : Indep2 M e f := isBase_rank3_indep2_23 hM hB2
  have hbE : b ∈ M.E := hB1.subset_ground (by simp)
  have hdE : d ∈ M.E := hB2.subset_ground (by simp)
  have heE : e ∈ M.E := hB2.subset_ground (by simp)
  have hfE : f ∈ M.E := hB2.subset_ground (by simp)
  by_cases hd_ok : d ∉ M.closure {a, c} ∧ b ∉ M.closure {e, f}
  · refine ⟨a, b, c, e, d, f, rfl, (triple_swap12 d e f).symm, ?_, ?_⟩
    · exact triple_rot1 a c d ▸ (isBase_rank3_iff hM hac2 hdE).mpr hd_ok.1
    · exact triple_rot1 e f b ▸ (isBase_rank3_iff hM hef2 hbE).mpr hd_ok.2
  by_cases he_ok : e ∉ M.closure {a, c} ∧ b ∉ M.closure {d, f}
  · refine ⟨a, b, c, d, e, f, rfl, rfl, ?_, ?_⟩
    · exact triple_rot1 a c e ▸ (isBase_rank3_iff hM hac2 heE).mpr he_ok.1
    · exact triple_rot1 d f b ▸ (isBase_rank3_iff hM hdf2 hbE).mpr he_ok.2
  by_cases hf_ok : f ∉ M.closure {a, c} ∧ b ∉ M.closure {d, e}
  · refine ⟨a, b, c, d, f, e, rfl, (triple_swap23 d e f).symm, ?_, ?_⟩
    · exact triple_rot1 a c f ▸ (isBase_rank3_iff hM hac2 hfE).mpr hf_ok.1
    · exact triple_rot1 d e b ▸ (isBase_rank3_iff hM hde2 hbE).mpr hf_ok.2
  exfalso
  have hnot_ef_df : ¬ (b ∈ M.closure {e, f} ∧ b ∈ M.closure {d, f}) := by
    rintro ⟨h1, h2⟩
    have hne : M.closure {e, f} ≠ M.closure {d, f} := fun heq =>
      isBase_rank3_notMem_closure hM (triple_rot1 d e f ▸ hB2)
        (heq ▸ M.mem_closure_of_mem' (by simp) hdf2.mem_ground_left)
    have hpar := par_of_mem_inter_ne hM hef2 hdf2 hne hb_ind hf_ind h1 h2
      (M.mem_closure_of_mem' (by simp) hef2.mem_ground_right)
      (M.mem_closure_of_mem' (by simp) hdf2.mem_ground_right)
    exact (indep2_iff_notMem_closure hb_ind hf_ind).mp hbf hpar.2.2
  have hnot_ef_de : ¬ (b ∈ M.closure {e, f} ∧ b ∈ M.closure {d, e}) := by
    rintro ⟨h1, h2⟩
    have hne : M.closure {e, f} ≠ M.closure {d, e} := fun heq =>
      isBase_rank3_notMem_closure hM (triple_rot1 d e f ▸ hB2)
        (heq ▸ M.mem_closure_of_mem' (by simp) hde2.mem_ground_left)
    have hpar := par_of_mem_inter_ne hM hef2 hde2 hne hb_ind he_ind h1 h2
      (M.mem_closure_of_mem' (by simp) hef2.mem_ground_left)
      (M.mem_closure_of_mem' (by simp) hde2.mem_ground_right)
    exact (indep2_iff_notMem_closure hb_ind he_ind).mp hbe hpar.2.2
  have hnot_df_de : ¬ (b ∈ M.closure {d, f} ∧ b ∈ M.closure {d, e}) := by
    rintro ⟨h1, h2⟩
    have hne : M.closure {d, f} ≠ M.closure {d, e} := fun heq =>
      isBase_rank3_notMem_closure hM (triple_swap23 d e f ▸ hB2)
        (heq ▸ M.mem_closure_of_mem' (by simp) hde2.mem_ground_right)
    have hpar := par_of_mem_inter_ne hM hdf2 hde2 hne hb_ind hd_ind h1 h2
      (M.mem_closure_of_mem' (by simp) hdf2.mem_ground_left)
      (M.mem_closure_of_mem' (by simp) hde2.mem_ground_left)
    exact (indep2_iff_notMem_closure hb_ind hd_ind).mp hbd hpar.2.2
  have hnot_all_ac := not_all_mem_line hM hac2 hB2
  have hb_not_ac : b ∉ M.closure {a, c} :=
    isBase_rank3_notMem_closure hM (triple_swap23 a b c ▸ hB1)
  by_cases hd_ac : d ∈ M.closure {a, c} <;> by_cases he_ac : e ∈ M.closure {a, c} <;>
    by_cases hf_ac : f ∈ M.closure {a, c}
  · exact hnot_all_ac ⟨hd_ac, he_ac, hf_ac⟩
  · exact hf_ok ⟨hf_ac, (closure_pair_eq_of_mem hM hac2 hde2 hd_ac he_ac) ▸ hb_not_ac⟩
  · exact he_ok ⟨he_ac, (closure_pair_eq_of_mem hM hac2 hdf2 hd_ac hf_ac) ▸ hb_not_ac⟩
  · exact hnot_df_de ⟨by_contra fun h => he_ok ⟨he_ac, h⟩, by_contra fun h => hf_ok ⟨hf_ac, h⟩⟩
  · exact hd_ok ⟨hd_ac, (closure_pair_eq_of_mem hM hac2 hef2 he_ac hf_ac) ▸ hb_not_ac⟩
  · exact hnot_ef_de ⟨by_contra fun h => hd_ok ⟨hd_ac, h⟩, by_contra fun h => hf_ok ⟨hf_ac, h⟩⟩
  · exact hnot_ef_df ⟨by_contra fun h => hd_ok ⟨hd_ac, h⟩, by_contra fun h => he_ok ⟨he_ac, h⟩⟩
  · exact hnot_ef_df ⟨by_contra fun h => hd_ok ⟨hd_ac, h⟩, by_contra fun h => he_ok ⟨he_ac, h⟩⟩

/-- **Pin-Preserving Rank-3 Unpinned Insertion Step (`k → k + 1`, `k ≥ 3`):**
Given a valid `k × 3` cyclic band `f` for `B 0 .. B (k-1)` with `k ≥ 3` and any new basis `B_new`,
inserts `B_new` at row `k` by swapping ONLY cols `(0, 1)` of row `k - 1` and cols `(1, 2)` of row `0`.
In particular, **column `0` of EVERY row `0 ≤ i < k - 1` is completely untouched**! -/
theorem rank3_insert_preserving_pins {k : ℕ} (hk : 3 ≤ k) (hM : M.eRank = 3)
    (B : Fin k → Set α) (hB : ∀ i, M.IsBase (B i)) (B_new : Set α) (hB_new : M.IsBase B_new)
    (f : Fin k → Fin 3 → α)
    (hfrow : ∀ i, Set.range (f i) = B i)
    (hfcol : ∀ j : Fin k, M.IsBase (Set.range fun d : Fin 3 =>
      f ⟨(j.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ d)) :
    ∃ f' : Fin (k + 1) → Fin 3 → α,
      (∀ i : Fin k, Set.range (f' ⟨i.val, by omega⟩) = B i) ∧
      Set.range (f' ⟨k, by omega⟩) = B_new ∧
      (∀ i : Fin k, i.val < k - 1 → f' ⟨i.val, by omega⟩ 0 = f i 0) ∧
      (∀ j : Fin (k + 1), M.IsBase (Set.range fun d : Fin 3 =>
        f' ⟨(j.val + d.val) % (k + 1), Nat.mod_lt _ (by omega)⟩ d)) := by
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let ik1 : Fin k := ⟨k - 1, by omega⟩
  let ik2 : Fin k := ⟨k - 2, by omega⟩
  have hrange3 : ∀ (g : Fin 3 → α), Set.range g = {g 0, g 1, g 2} := fun g => by
    ext a; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨d, rfl⟩; fin_cases d <;> simp
    · rintro (rfl | rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩
  have hrange3_diag : ∀ {n : ℕ} (hn : 0 < n) (g : Fin n → Fin 3 → α) (j : Fin n),
      Set.range (fun d : Fin 3 => g ⟨(j.val + d.val) % n, Nat.mod_lt _ hn⟩ d) =
      {g ⟨(j.val + 0) % n, Nat.mod_lt _ hn⟩ 0,
       g ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩ 1,
       g ⟨(j.val + 2) % n, Nat.mod_lt _ hn⟩ 2} := fun hn g j => by
    rw [hrange3]; rfl
  have hC1 : M.IsBase {f ik2 0, f ik1 1, f i0 2} := by
    have h := hfcol ik2
    rw [hrange3_diag (by omega)] at h
    have hm0 : (⟨(ik2.val + 0) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ik2 :=
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    have hm1 : (⟨(ik2.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ik1 :=
      Fin.ext (by dsimp only [ik2, ik1]; rw [show k - 2 + 1 = k - 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
    have hm2 : (⟨(ik2.val + 2) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i0 :=
      Fin.ext (by dsimp only [ik2, i0]; rw [show k - 2 + 2 = k by omega, Nat.mod_self])
    rw [hm0, hm1, hm2] at h; exact h
  have hC2 : M.IsBase {f ik1 0, f i0 1, f i1 2} := by
    have h := hfcol ik1
    rw [hrange3_diag (by omega)] at h
    have hm0 : (⟨(ik1.val + 0) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ik1 :=
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    have hm1 : (⟨(ik1.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i0 :=
      Fin.ext (by dsimp only [ik1, i0]; rw [show k - 1 + 1 = k by omega, Nat.mod_self])
    have hm2 : (⟨(ik1.val + 2) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i1 :=
      Fin.ext (by dsimp only [ik1, i1]; rw [show k - 1 + 2 = 1 + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
    rw [hm0, hm1, hm2] at h; exact h
  have hBik1 : M.IsBase {f ik1 0, f ik1 1, f ik1 2} := by
    rw [← hrange3 (f ik1), hfrow ik1]; exact hB ik1
  have hBi0 : M.IsBase {f i0 0, f i0 1, f i0 2} := by
    rw [← hrange3 (f i0), hfrow i0]; exact hB i0
  have hy1z1 : Indep2 M (f ik1 1) (f ik1 0) := (isBase_rank3_indep2_12 hM hBik1).symm
  have hx3y3 : Indep2 M (f i0 2) (f i0 1) := (isBase_rank3_indep2_23 hM hBi0).symm
  obtain ⟨y1', z1', x3', y3', x2, y2, z2, hsw1, hsw2, hrowk, hN1, hN2, hN3⟩ :=
    rank3_basis_insertion hM hC1 hC2 hB_new hy1z1 hx3y3
  let f' : Fin (k + 1) → Fin 3 → α := fun i d =>
    if h0 : i.val = 0 then
      match d.val with | 0 => f i0 0 | 1 => y3' | _ => x3'
    else if hk1 : i.val = k - 1 then
      match d.val with | 0 => z1' | 1 => y1' | _ => f ik1 2
    else if hlt : i.val < k then f ⟨i.val, hlt⟩ d
    else
      match d.val with | 0 => z2 | 1 => y2 | _ => x2
  refine ⟨f', ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hrange3]
    by_cases h0 : i.val = 0
    · have hi0 : i = i0 := Fin.ext h0
      subst hi0
      have heq : ({f' ⟨0, by omega⟩ 0, f' ⟨0, by omega⟩ 1, f' ⟨0, by omega⟩ 2} : Set α) =
          {f i0 0, y3', x3'} := by simp [f']
      rw [heq, ← hfrow i0, hrange3]
      rcases hsw2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact triple_swap23 (f i0 0) (f i0 2) (f i0 1)
    · by_cases hk1 : i.val = k - 1
      · have hik1 : i = ik1 := Fin.ext hk1
        subst hik1
        have h0' : (k - 1 : ℕ) ≠ 0 := by omega
        have heq : ({f' ⟨k - 1, by omega⟩ 0, f' ⟨k - 1, by omega⟩ 1, f' ⟨k - 1, by omega⟩ 2} : Set α) =
            {z1', y1', f ik1 2} := by simp [f', h0']
        rw [heq, ← hfrow ik1, hrange3]
        rcases hsw1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact triple_swap12 (f ik1 1) (f ik1 0) (f ik1 2)
      · have heq : ({f' ⟨i.val, by omega⟩ 0, f' ⟨i.val, by omega⟩ 1, f' ⟨i.val, by omega⟩ 2} : Set α) =
            {f i 0, f i 1, f i 2} := by simp [f', h0, hk1, i.isLt]
        rw [heq, ← hrange3, hfrow i]
  · rw [hrange3]
    have heq : ({f' ⟨k, by omega⟩ 0, f' ⟨k, by omega⟩ 1, f' ⟨k, by omega⟩ 2} : Set α) = {z2, y2, x2} := by
      simp [f', show k ≠ 0 by omega, show k ≠ k - 1 by omega]
    rw [heq, triple_swap13, hrowk]
  · intro i hilt
    by_cases h0 : i.val = 0
    · have hi0 : i = i0 := Fin.ext h0; subst hi0; simp [f', i0]
    · have hk1 : i.val ≠ k - 1 := by omega
      simp [f', h0, hk1, i.isLt]
  · intro j
    rw [hrange3_diag (by omega)]
    have hjlt := j.isLt
    by_cases hjk2 : j.val < k - 2
    · have h0 : (⟨(j.val + 0) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨j.val, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      have h1 : (⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨j.val + 1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      have h2 : (⟨(j.val + 2) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨j.val + 2, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      have hm0 : (⟨(j.val + 0) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨j.val, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      have hm1 : (⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨j.val + 1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      have hm2 : (⟨(j.val + 2) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨j.val + 2, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [h0, h1, h2]
      have e0 : f' ⟨j.val, by omega⟩ 0 = f ⟨j.val, by omega⟩ 0 := by
        by_cases hj0 : j.val = 0
        · have hfin : (⟨j.val, by omega⟩ : Fin k) = i0 := Fin.ext hj0
          rw [hfin]; dsimp only [f']; rw [dite_eq_left hj0]; rfl
        · dsimp only [f']; rw [dite_eq_right hj0, dite_eq_right (by omega), dite_eq_left (by omega)]
      have e1 : f' ⟨j.val + 1, by omega⟩ 1 = f ⟨j.val + 1, by omega⟩ 1 := by
        dsimp only [f']; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
      have e2 : f' ⟨j.val + 2, by omega⟩ 2 = f ⟨j.val + 2, by omega⟩ 2 := by
        by_cases hj2 : j.val + 2 = k - 1
        · have hfin : (⟨j.val + 2, by omega⟩ : Fin k) = ik1 := Fin.ext hj2
          rw [hfin]; dsimp only [f']; rw [dite_eq_right (by omega), dite_eq_left hj2]; rfl
        · dsimp only [f']; rw [dite_eq_right (by omega), dite_eq_right hj2, dite_eq_left (by omega)]
      rw [e0, e1, e2]
      have hc := hfcol ⟨j.val, by omega⟩
      rw [hrange3_diag (by omega)] at hc
      rw [hm0, hm1, hm2] at hc; exact hc
    · by_cases hjeq2 : j.val = k - 2
      · have h0 : (⟨(j.val + 0) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨k - 2, by omega⟩ :=
          Fin.ext (by dsimp; rw [hjeq2]; exact Nat.mod_eq_of_lt (by omega))
        have h1 : (⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨k - 1, by omega⟩ :=
          Fin.ext (by dsimp; rw [hjeq2, show k - 2 + 1 = k - 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
        have h2 : (⟨(j.val + 2) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨k, by omega⟩ :=
          Fin.ext (by dsimp; rw [hjeq2, show k - 2 + 2 = k by omega]; exact Nat.mod_eq_of_lt (by omega))
        rw [h0, h1, h2]
        have e0 : f' ⟨k - 2, by omega⟩ 0 = f ik2 0 := by
          simp [f', show k - 2 ≠ 0 by omega, show k - 2 ≠ k - 1 by omega, show k - 2 < k by omega, ik2]
        have e1 : f' ⟨k - 1, by omega⟩ 1 = y1' := by
          simp [f', show k - 1 ≠ 0 by omega]
        have e2 : f' ⟨k, by omega⟩ 2 = x2 := by
          simp [f', show k ≠ 0 by omega, show k ≠ k - 1 by omega]
        rw [e0, e1, e2]; exact hN1
      · by_cases hjeq1 : j.val = k - 1
        · have h0 : (⟨(j.val + 0) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨k - 1, by omega⟩ :=
            Fin.ext (by dsimp; rw [hjeq1]; exact Nat.mod_eq_of_lt (by omega))
          have h1 : (⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨k, by omega⟩ :=
            Fin.ext (by dsimp; rw [hjeq1, show k - 1 + 1 = k by omega]; exact Nat.mod_eq_of_lt (by omega))
          have h2 : (⟨(j.val + 2) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨0, by omega⟩ :=
            Fin.ext (by dsimp; rw [hjeq1, show k - 1 + 2 = k + 1 by omega, Nat.mod_self])
          rw [h0, h1, h2]
          have e0 : f' ⟨k - 1, by omega⟩ 0 = z1' := by
            simp [f', show k - 1 ≠ 0 by omega]
          have e1 : f' ⟨k, by omega⟩ 1 = y2 := by
            simp [f', show k ≠ 0 by omega, show k ≠ k - 1 by omega]
          have e2 : f' ⟨0, by omega⟩ 2 = x3' := by simp [f']
          rw [e0, e1, e2]; exact hN2
        · have hjeqk : j.val = k := by omega
          have h0 : (⟨(j.val + 0) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨k, by omega⟩ :=
            Fin.ext (by dsimp; rw [hjeqk]; exact Nat.mod_eq_of_lt (by omega))
          have h1 : (⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨0, by omega⟩ :=
            Fin.ext (by dsimp; rw [hjeqk, Nat.mod_self])
          have h2 : (⟨(j.val + 2) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨1, by omega⟩ :=
            Fin.ext (by dsimp; rw [hjeqk, show k + 2 = 1 + (k + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
          rw [h0, h1, h2]
          have e0 : f' ⟨k, by omega⟩ 0 = z2 := by
            simp [f', show k ≠ 0 by omega, show k ≠ k - 1 by omega]
          have e1 : f' ⟨0, by omega⟩ 1 = y3' := by simp [f']
          have e2 : f' ⟨1, by omega⟩ 2 = f i1 2 := by
            simp [f', show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ k - 1 by omega, show 1 < k by omega, i1]
          rw [e0, e1, e2]; exact hN3

/-- **Rank-3 Cyclic-Band Theorem (`HasCyclicBand M 3 k` for all `k ≥ 2`, 100% Analytic):** -/
theorem rank3_cyclic_band (hM : M.eRank = 3) {k : ℕ} (hk : 2 ≤ k) :
    HasCyclicBand M 3 k := by
  have hrange3 : ∀ (g : Fin 3 → α), Set.range g = {g 0, g 1, g 2} := fun g => by
    ext a; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨d, rfl⟩; fin_cases d <;> simp
    · rintro (rfl | rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩
  -- First prove k = 2 and k = 3, then induct k ≥ 3 via `rank3_insert_preserving_pins`!
  have hk2 : HasCyclicBand M 3 2 := by
    apply hasCyclicBand_of_range hM
    intro B hB
    obtain ⟨x0, y0, z0, x1, y1, z1, h0, h1, hc0, hc1⟩ :=
      rank3_symm_exchange hM (hB 0) (hB 1)
    let f : Fin 2 → Fin 3 → α := fun i d =>
      if i.val = 0 then (match d.val with | 0 => z0 | 1 => y0 | _ => x0)
      else (match d.val with | 0 => z1 | 1 => y1 | _ => x1)
    refine ⟨f, fun i => ?_, fun j => ?_⟩
    · rw [hrange3]; fin_cases i
      · simpa [f, triple_swap13] using h0
      · simpa [f, triple_swap13] using h1
    · rw [hrange3]; fin_cases j
      · simpa [f] using hc0
      · simpa [f] using hc1
  by_cases heq2 : k = 2
  · subst heq2; exact hk2
  · have hk3 : 3 ≤ k := by omega
    clear heq2 hk
    induction k, hk3 using Nat.le_induction with
    | base =>
      apply hasCyclicBand_of_range hM
      intro B hB
      obtain ⟨f2, hf2row, hf2col⟩ := hk2 (fun i => B ⟨i.val, by omega⟩) (fun i => hB ⟨i.val, by omega⟩)
      have hC1 : M.IsBase {f2 0 0, f2 1 1, f2 0 2} := by
        have h := hf2col 0; rw [hrange3] at h; simpa using h
      have hC2 : M.IsBase {f2 1 0, f2 0 1, f2 1 2} := by
        have h := hf2col 1; rw [hrange3] at h; simpa using h
      have hB1 : M.IsBase {f2 1 0, f2 1 1, f2 1 2} := by
        rw [← hrange3 (f2 1), (hf2row 1).2]; exact hB 1
      have hB0 : M.IsBase {f2 0 0, f2 0 1, f2 0 2} := by
        rw [← hrange3 (f2 0), (hf2row 0).2]; exact hB 0
      obtain ⟨y1', z1', x3', y3', x2, y2, z2, hsw1, hsw2, hrowk, hN1, hN2, hN3⟩ :=
        rank3_basis_insertion hM hC1 hC2 (hB 2)
          (isBase_rank3_indep2_12 hM hB1).symm (isBase_rank3_indep2_23 hM hB0).symm
      let f : Fin 3 → Fin 3 → α := fun i d =>
        match i.val, d.val with
        | 0, 0 => f2 0 0 | 0, 1 => y3' | 0, _ => x3'
        | 1, 0 => z1' | 1, 1 => y1' | 1, _ => f2 1 2
        | _, 0 => z2 | _, 1 => y2 | _, _ => x2
      refine ⟨f, fun i => ?_, fun j => ?_⟩
      · rw [hrange3]; fin_cases i
        · dsimp only [f]
          have hb0 : B ⟨0, by decide⟩ = Set.range (f2 0) := (hf2row 0).2.symm
          rw [hb0, hrange3]
          rcases hsw2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact triple_swap23 (f2 0 0) (f2 0 2) (f2 0 1)
        · dsimp only [f]
          have hb1 : B ⟨1, by decide⟩ = Set.range (f2 1) := (hf2row 1).2.symm
          rw [hb1, hrange3]
          rcases hsw1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact triple_swap12 (f2 1 1) (f2 1 0) (f2 1 2)
        · dsimp only [f]; rw [triple_swap13]; exact hrowk
      · rw [hrange3]; fin_cases j
        · exact hN1
        · exact hN2
        · exact hN3
    | succ k hk ih =>
      apply hasCyclicBand_of_range hM
      intro B hB
      obtain ⟨f, hfrow, hfcol⟩ := ih (fun i => B ⟨i.val, by omega⟩) (fun i => hB ⟨i.val, by omega⟩)
      obtain ⟨f', hf'sub, hf'k, _, hf'col⟩ :=
        rank3_insert_preserving_pins hk hM (fun i => B ⟨i.val, by omega⟩)
          (fun i => hB ⟨i.val, by omega⟩) (B ⟨k, by omega⟩) (hB ⟨k, by omega⟩)
          f (fun i => (hfrow i).2) hfcol
      refine ⟨f', fun i => ?_, hf'col⟩
      by_cases hi : i.val < k
      · exact hf'sub ⟨i.val, hi⟩
      · have hik : i = ⟨k, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
        rw [hik]; exact hf'k

/-- **Wendy Chan's 1995 Theorem (`rota_rank3`):** Rota's Basis Conjecture holds for every rank-3 matroid. -/
theorem rota_rank3 (M : Matroid α) : SatisfiesRota M 3 := fun hM =>
  satisfiesRota_of_hasCyclicBand (rank3_cyclic_band hM (by omega)) hM

/-- **Theorem B2 (`rank3_pinned_cyclic_band`, 100% Purely Analytic, ZERO SAT):**
For EVERY rank-3 matroid `M` (finite or infinite, simple or non-simple, representable or not),
every element `p`, every `k ≥ 3`, and every `m ≤ k`, `M` admits a contiguous `m`-pinned cyclic
3-band of length `k` at `p`. -/
theorem rank3_pinned_cyclic_band {M : Matroid α} (hM : M.eRank = 3)
    {k m : ℕ} (hk : 3 ≤ k) (hm : m ≤ k) (p : α) :
    HasContiguousPinnedCyclicBand M 3 p k m := by
  have hrange3 : ∀ (g : Fin 3 → α), Set.range g = {g 0, g 1, g 2} := fun g => by
    ext a; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨d, rfl⟩; fin_cases d <;> simp
    · rintro (rfl | rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩
  have hrange3_diag : ∀ {n : ℕ} (hn : 0 < n) (g : Fin n → Fin 3 → α) (j : Fin n),
      Set.range (fun d : Fin 3 => g ⟨(j.val + d.val) % n, Nat.mod_lt _ hn⟩ d) =
      {g ⟨(j.val + 0) % n, Nat.mod_lt _ hn⟩ 0,
       g ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩ 1,
       g ⟨(j.val + 2) % n, Nat.mod_lt _ hn⟩ 2} := fun hn g j => by
    rw [hrange3]; rfl
  -- Case 1: m = 0 (unpinned)
  by_cases hm0 : m = 0
  · subst hm0; intro B hB _
    obtain ⟨f, hrow, hcol⟩ := rank3_cyclic_band hM (by omega) B hB
    exact ⟨f, hrow, fun _ i hi => absurd hi (Nat.not_lt_zero _), hcol⟩
  -- Case 2: m = k (all-pinned via M / {p} + Rank-2 Cyclic Band)
  by_cases hmk : m = k
  · subst hmk
    exact all_pinned_of_contract_cyclic_band hM (by decide) (by omega)
      (fun hp => rank2_cyclic_band (eRank_contract_singleton hp hM (by decide)) (by omega))
  -- Case 3: m = 1 (base k = 3 via 3×3 cyclic column shift, then induct k ≥ 3)
  by_cases hm1 : m = 1
  · subst hm1
    induction k, hk using Nat.le_induction with
    | base =>
      intro B hB hpin
      obtain ⟨f, hfrow, hfcol⟩ := rank3_cyclic_band hM (by decide) B hB
      have hp0 : p ∈ Set.range (f 0) := by rw [(hfrow 0).2]; exact hpin 0 (by decide)
      obtain ⟨c, hc⟩ := hp0
      let g : Fin 3 → Fin 3 → α := fun i d => f i ⟨(d.val + c.val) % 3, Nat.mod_lt _ (by decide)⟩
      have hgrow : ∀ i, Set.range (g i) = B i := by
        intro i; rw [← (hfrow i).2]; ext a; simp only [mem_range, g]
        constructor
        · rintro ⟨d, rfl⟩; exact ⟨_, rfl⟩
        · rintro ⟨u, rfl⟩
          refine ⟨⟨(u.val + 3 - c.val) % 3, Nat.mod_lt _ (by decide)⟩, ?_⟩
          congr 1; apply Fin.ext; dsimp; have := u.isLt; have := c.isLt; omega
      refine ⟨g, fun i => ⟨injective_of_range_encard (hgrow i) ((hB i).encard_eq_eRank.trans hM), hgrow i⟩,
        fun _ i hi => ?_, fun j => ?_⟩
      · have hi0 : i = 0 := Fin.ext (by dsimp at hi ⊢; omega)
        rw [hi0]; dsimp only [g]
        have hfin : (⟨(0 + c.val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = c :=
          Fin.ext (by simp [Nat.mod_eq_of_lt c.isLt])
        rw [hfin, hc]
      · let j0 : Fin 3 := ⟨(j.val + 3 - c.val) % 3, Nat.mod_lt _ (by decide)⟩
        have hdiag : Set.range (fun d : Fin 3 =>
            g ⟨(j.val + d.val) % 3, Nat.mod_lt _ (by decide)⟩ d) =
            Set.range (fun u : Fin 3 =>
              f ⟨(j0.val + u.val) % 3, Nat.mod_lt _ (by decide)⟩ u) := by
          ext a; simp only [mem_range, g]
          constructor
          · rintro ⟨d, rfl⟩
            let u : Fin 3 := ⟨(d.val + c.val) % 3, Nat.mod_lt _ (by decide)⟩
            refine ⟨u, ?_⟩
            have h1 : (j0.val + u.val) % 3 = (j.val + d.val) % 3 := by
              dsimp only [j0, u]; have := j.isLt; have := c.isLt; have := d.isLt; omega
            congr 1; exact Fin.ext h1
          · rintro ⟨u, rfl⟩
            let d : Fin 3 := ⟨(u.val + 3 - c.val) % 3, Nat.mod_lt _ (by decide)⟩
            refine ⟨d, ?_⟩
            have h1 : (j.val + d.val) % 3 = (j0.val + u.val) % 3 := by
              dsimp only [j0, d]; have := j.isLt; have := c.isLt; have := u.isLt; omega
            have h2 : (d.val + c.val) % 3 = u.val := by
              dsimp only [d]; have := c.isLt; have := u.isLt; omega
            have hf1 : (⟨(j.val + d.val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) =
                ⟨(j0.val + u.val) % 3, Nat.mod_lt _ (by decide)⟩ := Fin.ext h1
            have hf2 : (⟨(d.val + c.val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = u := Fin.ext h2
            rw [hf1, hf2]
        rw [hdiag]; exact hfcol j0
    | succ k hk ih =>
      intro B hB hpin
      obtain ⟨f, hfrow, hfpin, hfcol⟩ :=
        ih (by omega) (by omega) (fun i => B ⟨i.val, by omega⟩) (fun i => hB ⟨i.val, by omega⟩)
          (fun i hi => hpin ⟨i.val, by omega⟩ hi)
      obtain ⟨f', hf'sub, hf'k, hf'pin, hf'col⟩ :=
        rank3_insert_preserving_pins hk hM (fun i => B ⟨i.val, by omega⟩)
          (fun i => hB ⟨i.val, by omega⟩) (B ⟨k, by omega⟩) (hB ⟨k, by omega⟩)
          f (fun i => (hfrow i).2) hfcol
      have hf'row : ∀ i, Set.range (f' i) = B i := fun i => by
        by_cases hi : i.val < k
        · exact hf'sub ⟨i.val, hi⟩
        · have hik : i = ⟨k, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega); rw [hik]; exact hf'k
      refine ⟨f', fun i => ⟨injective_of_range_encard (hf'row i) ((hB i).encard_eq_eRank.trans hM), hf'row i⟩,
        fun _ i hi => ?_, hf'col⟩
      have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by dsimp at hi ⊢; omega)
      rw [hi0]
      calc f' ⟨0, by omega⟩ 0 = f ⟨0, by omega⟩ 0 := hf'pin ⟨0, by omega⟩ (by omega)
        _ = p := hfpin (by decide) ⟨0, by omega⟩ (by omega)
  -- Case 4: 2 ≤ m ≤ k - 1 (base k = m + 1 via M/{p} + Hall-on-3-lines, then induct k ≥ m + 1)
  · have hm2 : 2 ≤ m := by omega
    have hkm1 : m + 1 ≤ k := by omega
    induction k, hkm1 using Nat.le_induction with
    | base =>
      intro B hB hpin
      -- First build all-pinned m × 3 cyclic band on rows 0..m-1 via M / {p}
      obtain ⟨f, hfrow, hfpin, hfcol⟩ :=
        all_pinned_of_contract_cyclic_band hM (by decide) (by omega)
          (fun hp => rank2_cyclic_band (eRank_contract_singleton hp hM (by decide)) hm2)
          (fun i : Fin m => B ⟨i.val, by omega⟩)
          (fun i => hB ⟨i.val, by omega⟩)
          (fun i hi => hpin ⟨i.val, by omega⟩ hi)
      let i0 : Fin m := ⟨0, by omega⟩
      let i1 : Fin m := ⟨1, by omega⟩
      let im1 : Fin m := ⟨m - 1, by omega⟩
      let im2 : Fin m := ⟨m - 2, by omega⟩
      have hp_eq : ∀ i : Fin m, f i 0 = p := fun i => hfpin (by decide) i i.isLt
      have hDm2 : M.IsBase {p, f im1 1, f i0 2} := by
        have h := hfcol im2
        rw [hrange3_diag (by omega)] at h
        have hm0 : (⟨(im2.val + 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = im2 :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        have hm1 : (⟨(im2.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = im1 :=
          Fin.ext (by dsimp only [im2, im1]; rw [show m - 2 + 1 = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
        have hm2' : (⟨(im2.val + 2) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i0 :=
          Fin.ext (by dsimp only [im2, i0]; rw [show m - 2 + 2 = m by omega, Nat.mod_self])
        rw [hm0, hm1, hm2', hp_eq im2] at h; exact h
      have hDm1 : M.IsBase {p, f i0 1, f i1 2} := by
        have h := hfcol im1
        rw [hrange3_diag (by omega)] at h
        have hm0 : (⟨(im1.val + 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = im1 :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        have hm1 : (⟨(im1.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i0 :=
          Fin.ext (by dsimp only [im1, i0]; rw [show m - 1 + 1 = m by omega, Nat.mod_self])
        have hm2' : (⟨(im1.val + 2) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i1 :=
          Fin.ext (by dsimp only [im1, i1]; rw [show m - 1 + 2 = 1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
        rw [hm0, hm1, hm2', hp_eq im1] at h; exact h
      -- Verify the 3 lines L0 = cl{y0, z1}, L1 = cl{p, z0}, L2 = cl{p, y_{m-1}} satisfy Hall's conditions!
      have hI0 : Indep2 M (f i0 1) (f i1 2) := isBase_rank3_indep2_23 hM hDm1
      have hI1 : Indep2 M p (f i0 2) := isBase_rank3_indep2_13 hM hDm2
      have hI2 : Indep2 M p (f im1 1) := isBase_rank3_indep2_12 hM hDm2
      have hp_not0 : p ∉ M.closure {f i0 1, f i1 2} :=
        isBase_rank3_notMem_closure hM (triple_rot1 p (f i0 1) (f i1 2) ▸ hDm1)
      have hz0_not2 : f i0 2 ∉ M.closure {p, f im1 1} := isBase_rank3_notMem_closure hM hDm2
      have hne01 : M.closure {f i0 1, f i1 2} ≠ M.closure {p, f i0 2} := fun heq =>
        hp_not0 (heq ▸ M.mem_closure_of_mem' (by simp) hI1.mem_ground_left)
      have hne02 : M.closure {f i0 1, f i1 2} ≠ M.closure {p, f im1 1} := fun heq =>
        hp_not0 (heq ▸ M.mem_closure_of_mem' (by simp) hI2.mem_ground_left)
      have hne12 : M.closure {p, f i0 2} ≠ M.closure {p, f im1 1} := fun heq =>
        hz0_not2 (heq ▸ M.mem_closure_of_mem' (by simp) hI1.mem_ground_right)
      have htri : ∀ b, M.Indep {b} → b ∈ M.closure {f i0 1, f i1 2} →
          b ∈ M.closure {p, f i0 2} → b ∈ M.closure {p, f im1 1} → False := by
        intro b hb hb0 hb1 hb2
        have hbp : Par M b p := par_of_mem_inter_ne hM hI1 hI2 hne12 hb hI1.indep_left
          hb1 hb2 (M.mem_closure_of_mem' (by simp) hI1.mem_ground_left)
          (M.mem_closure_of_mem' (by simp) hI2.mem_ground_left)
        exact hp_not0 (M.closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr hb0) hbp.symm.2.2)
      -- Apply Hall's Marriage Theorem on 3 lines!
      obtain ⟨xm, ym, zm, hBm_eq, hD_m, hD_m1, hD_m2⟩ :=
        rank3_hall_three_lines_insertion hM hI0 hI1 hI2 (hB ⟨m, by omega⟩) hne01 hne02 hne12 htri
      -- Append row m = (xm, ym, zm) with ZERO swaps on rows 0..m-1!
      let f' : Fin (m + 1) → Fin 3 → α := fun i d =>
        if hi : i.val < m then f ⟨i.val, hi⟩ d
        else match d.val with | 0 => xm | 1 => ym | _ => zm
      have hf'row : ∀ i, Set.range (f' i) = B i := by
        intro i; by_cases hi : i.val < m
        · have heq : Set.range (f' i) = Set.range (f ⟨i.val, hi⟩) := by
            congr 1; funext d; simp [f', hi]
          rw [heq, (hfrow ⟨i.val, hi⟩).2]
        · have him : i = ⟨m, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
          rw [him, hrange3]
          have heq : ({f' ⟨m, by omega⟩ 0, f' ⟨m, by omega⟩ 1, f' ⟨m, by omega⟩ 2} : Set α) = {xm, ym, zm} := by
            simp [f']
          rw [heq, hBm_eq]
      refine ⟨f', fun i => ⟨injective_of_range_encard (hf'row i) ((hB i).encard_eq_eRank.trans hM), hf'row i⟩,
        fun _ i hi => by dsimp only [f']; rw [dite_eq_left hi]; exact hp_eq ⟨i.val, hi⟩, fun j => ?_⟩
      rw [hrange3_diag (by omega)]
      have hjlt := j.isLt
      by_cases hjm2 : j.val < m - 2
      · have h0 : (⟨(j.val + 0) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨j.val, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        have h1 : (⟨(j.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨j.val + 1, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        have h2 : (⟨(j.val + 2) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨j.val + 2, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        have hm0 : (⟨(j.val + 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨j.val, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        have hm1 : (⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨j.val + 1, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        have hm2' : (⟨(j.val + 2) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨j.val + 2, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [h0, h1, h2]
        have e0 : f' ⟨j.val, by omega⟩ 0 = f ⟨j.val, by omega⟩ 0 := by simp [f', show j.val < m by omega]
        have e1 : f' ⟨j.val + 1, by omega⟩ 1 = f ⟨j.val + 1, by omega⟩ 1 := by simp [f', show j.val + 1 < m by omega]
        have e2 : f' ⟨j.val + 2, by omega⟩ 2 = f ⟨j.val + 2, by omega⟩ 2 := by simp [f', show j.val + 2 < m by omega]
        rw [e0, e1, e2]
        have hc := hfcol ⟨j.val, by omega⟩
        rw [hrange3_diag (by omega)] at hc
        rw [hm0, hm1, hm2'] at hc; exact hc
      · by_cases hjeq2 : j.val = m - 2
        · have h0 : (⟨(j.val + 0) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨m - 2, by omega⟩ :=
            Fin.ext (by rw [hjeq2]; exact Nat.mod_eq_of_lt (by omega))
          have h1 : (⟨(j.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ :=
            Fin.ext (by rw [hjeq2, show m - 2 + 1 = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
          have h2 : (⟨(j.val + 2) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨m, by omega⟩ :=
            Fin.ext (by rw [hjeq2, show m - 2 + 2 = m by omega]; exact Nat.mod_eq_of_lt (by omega))
          rw [h0, h1, h2]
          have e0 : f' ⟨m - 2, by omega⟩ 0 = p := by
            simp only [f', show m - 2 < m by omega, dite_true]; exact hp_eq im2
          have e1 : f' ⟨m - 1, by omega⟩ 1 = f im1 1 := by simp [f', show m - 1 < m by omega, im1]
          have e2 : f' ⟨m, by omega⟩ 2 = zm := by simp [f']
          rw [e0, e1, e2]; exact hD_m2
        · by_cases hjeq1 : j.val = m - 1
          · have h0 : (⟨(j.val + 0) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ :=
              Fin.ext (by dsimp; rw [hjeq1]; exact Nat.mod_eq_of_lt (by omega))
            have h1 : (⟨(j.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨m, by omega⟩ :=
              Fin.ext (by dsimp; rw [hjeq1, show m - 1 + 1 = m by omega]; exact Nat.mod_eq_of_lt (by omega))
            have h2 : (⟨(j.val + 2) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨0, by omega⟩ :=
              Fin.ext (by dsimp; rw [hjeq1, show m - 1 + 2 = m + 1 by omega, Nat.mod_self])
            rw [h0, h1, h2]
            have e0 : f' ⟨m - 1, by omega⟩ 0 = p := by
              simp only [f', show m - 1 < m by omega, dite_true]; exact hp_eq im1
            have e1 : f' ⟨m, by omega⟩ 1 = ym := by simp [f']
            have e2 : f' ⟨0, by omega⟩ 2 = f i0 2 := by simp [f', show 0 < m by omega, i0]
            rw [e0, e1, e2]; exact triple_swap23 p (f i0 2) ym ▸ hD_m1
          · have hjeqm : j.val = m := by omega
            have h0 : (⟨(j.val + 0) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨m, by omega⟩ :=
              Fin.ext (by dsimp; rw [hjeqm]; exact Nat.mod_eq_of_lt (by omega))
            have h1 : (⟨(j.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨0, by omega⟩ :=
              Fin.ext (by dsimp; rw [hjeqm, Nat.mod_self])
            have h2 : (⟨(j.val + 2) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨1, by omega⟩ :=
              Fin.ext (by dsimp; rw [hjeqm, show m + 2 = 1 + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
            rw [h0, h1, h2]
            have e0 : f' ⟨m, by omega⟩ 0 = xm := by simp [f']
            have e1 : f' ⟨0, by omega⟩ 1 = f i0 1 := by simp [f', show 0 < m by omega, i0]
            have e2 : f' ⟨1, by omega⟩ 2 = f i1 2 := by simp [f', show 1 < m by omega, i1]
            rw [e0, e1, e2]; exact triple_rot2 (f i0 1) (f i1 2) xm ▸ hD_m
    | succ k hkm ih =>
      intro B hB hpin
      obtain ⟨f, hfrow, hfpin, hfcol⟩ :=
        ih (by omega) (by omega) (by omega) (fun i => B ⟨i.val, by omega⟩)
          (fun i => hB ⟨i.val, by omega⟩) (fun i hi => hpin ⟨i.val, by omega⟩ hi)
      obtain ⟨f', hf'sub, hf'k, hf'pin, hf'col⟩ :=
        rank3_insert_preserving_pins (by omega) hM (fun i => B ⟨i.val, by omega⟩)
          (fun i => hB ⟨i.val, by omega⟩) (B ⟨k, by omega⟩) (hB ⟨k, by omega⟩)
          f (fun i => (hfrow i).2) hfcol
      have hf'row : ∀ i, Set.range (f' i) = B i := fun i => by
        by_cases hi : i.val < k
        · exact hf'sub ⟨i.val, hi⟩
        · have hik : i = ⟨k, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega); rw [hik]; exact hf'k
      refine ⟨f', fun i => ⟨injective_of_range_encard (hf'row i) ((hB i).encard_eq_eRank.trans hM), hf'row i⟩,
        fun _ i hi => ?_, hf'col⟩
      have hilt : i.val < k := by omega
      have hilt1 : i.val < k - 1 := by omega
      calc f' i 0 = f' ⟨i.val, by omega⟩ 0 := rfl
        _ = f ⟨i.val, hilt⟩ 0 := hf'pin ⟨i.val, hilt⟩ hilt1
        _ = p := hfpin (by decide) ⟨i.val, hilt⟩ hi

/-- Unified cyclic-band theorem for all ranks `1 ≤ r ≤ 3` and `k ≥ r` (100% Analytic). -/
theorem rank_le_three_cyclic_band {M : Matroid α} {r k : ℕ}
    (hM : M.eRank = r) (hr1 : 1 ≤ r) (hr3 : r ≤ 3) (hrk : r ≤ k) :
    HasCyclicBand M r k := by
  interval_cases r
  · exact rank1_cyclic_band hM hrk
  · exact rank2_cyclic_band hM hrk
  · exact rank3_cyclic_band hM (by omega)

/-- Unified Theorem B2: contiguous pinned cyclic band for ALL ranks `1 ≤ r ≤ 3`, `k ≥ r`, `m ≤ k`. -/
theorem rank_le_three_pinned_cyclic_band {M : Matroid α} {r k m : ℕ}
    (hM : M.eRank = r) (hr1 : 1 ≤ r) (hr3 : r ≤ 3) (hrk : r ≤ k) (hm : m ≤ k) (p : α) :
    HasContiguousPinnedCyclicBand M r p k m := by
  interval_cases r
  · exact rank1_pinned_cyclic_band hM hrk p m
  · exact rank2_pinned_cyclic_band hM hrk p m
  · exact rank3_pinned_cyclic_band hM hrk hm p

end Rank3Analytic

end Rota2Sum

end Papers.rota_2sum_rank5
