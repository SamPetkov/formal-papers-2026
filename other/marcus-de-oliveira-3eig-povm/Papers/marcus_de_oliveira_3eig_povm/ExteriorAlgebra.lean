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

public import Papers.marcus_de_oliveira_3eig_povm.MarcusDeOliveira3Eig
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Concrete exterior algebra, Koszul wedge product, and Gram–Cauchy–Binet identity

Finite-dimensional exterior algebra over `ℂ^n` with exact Koszul wedge product, inner product,
and the Gram–Cauchy–Binet determinant theorem (`extInner_listWedge_ofFn`, `cauchy_binet_gram_det`).
-/

namespace Papers.marcus_de_oliveira_3eig_povm

@[expose] public section

open scoped Matrix BigOperators ComplexOrder

noncomputable section

namespace DPPAndSharpness


/-! ### Section 1: Concrete Exterior Algebra, Exact Koszul Wedge, & Gram–Cauchy–Binet -/

section ExteriorAlgebra

variable {n : ℕ}

/-- Concrete Koszul sign `(-1) ^ #{s ∈ S | s < j}` in `ℂ`. -/
def koszulSign (S : Finset (Fin n)) (j : Fin n) : ℂ :=
  (-1 : ℂ) ^ (S.filter (· < j)).card

/-- Exact inversion-count Koszul sign `(-1) ^ #{(a, b) ∈ S × T | b < a}` for merging `S, T`. -/
def mergeSign (S T : Finset (Fin n)) : ℂ :=
  (-1 : ℂ) ^ ((S ×ˢ T).filter fun p => p.2 < p.1).card

lemma koszulSign_star (S : Finset (Fin n)) (j : Fin n) :
    star (koszulSign S j) = koszulSign S j := by simp [koszulSign]

lemma koszulSign_mul_self (S : Finset (Fin n)) (j : Fin n) :
    koszulSign S j * koszulSign S j = 1 := by
  simp [koszulSign, ← pow_add, ← two_mul, pow_mul]

lemma mergeSign_star (S T : Finset (Fin n)) :
    star (mergeSign S T) = mergeSign S T := by simp [mergeSign]

lemma mergeSign_mul_self (S T : Finset (Fin n)) :
    mergeSign S T * mergeSign S T = 1 := by
  simp [mergeSign, ← pow_add, ← two_mul, pow_mul]

lemma mergeSign_empty_left (T : Finset (Fin n)) : mergeSign ∅ T = 1 := by simp [mergeSign]

lemma mergeSign_empty_right (S : Finset (Fin n)) : mergeSign S ∅ = 1 := by simp [mergeSign]

lemma koszulSign_insert_self (S : Finset (Fin n)) (j : Fin n) :
    koszulSign (insert j S) j = koszulSign S j := by
  unfold koszulSign; congr 2; ext x
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hx, hlt⟩
    · exact absurd hlt (lt_irrefl _)
    · exact ⟨hx, hlt⟩
  · rintro ⟨hx, hlt⟩; exact ⟨Or.inr hx, hlt⟩

lemma koszulSign_erase_self (S : Finset (Fin n)) (j : Fin n) :
    koszulSign (S.erase j) j = koszulSign S j := by
  unfold koszulSign; congr 2; ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hx⟩, hlt⟩; exact ⟨hx, hlt⟩
  · rintro ⟨hx, hlt⟩; exact ⟨⟨ne_of_lt hlt, hx⟩, hlt⟩

lemma koszulSign_insert_of_lt {S : Finset (Fin n)} {a b : Fin n} (ha : a ∉ S) (hab : a < b) :
    koszulSign (insert a S) b = - koszulSign S b := by
  unfold koszulSign
  have hfilt : (insert a S).filter (· < b) = insert a (S.filter (· < b)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hx, hlt⟩ <;> [exact Or.inl rfl; exact Or.inr ⟨hx, hlt⟩]
    · rintro (rfl | ⟨hx, hlt⟩) <;> [exact ⟨Or.inl rfl, hab⟩; exact ⟨Or.inr hx, hlt⟩]
  have hnotmem : a ∉ S.filter (· < b) := by simp [ha]
  rw [hfilt, Finset.card_insert_of_notMem hnotmem, pow_succ]; ring

lemma koszulSign_insert_of_gt {S : Finset (Fin n)} {a b : Fin n} (hab : b < a) :
    koszulSign (insert a S) b = koszulSign S b := by
  unfold koszulSign; congr 2; ext x
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hx, hlt⟩
    · exact absurd (lt_trans hab hlt) (lt_irrefl _)
    · exact ⟨hx, hlt⟩
  · rintro ⟨hx, hlt⟩; exact ⟨Or.inr hx, hlt⟩

lemma koszulSign_anticomm {S : Finset (Fin n)} {a b : Fin n} (ha : a ∈ S) (hb : b ∉ S) :
    koszulSign S b * koszulSign (insert b S) a +
      koszulSign S a * koszulSign (S.erase a) b = 0 := by
  set T := S.erase a
  have haT : a ∉ T := Finset.notMem_erase a S
  have hbT : b ∉ T := fun h => hb (Finset.mem_of_mem_erase h)
  have hS : S = insert a T := (Finset.insert_erase ha).symm
  have hab : a ≠ b := fun h => hb (h ▸ ha)
  have h1 : koszulSign S a = koszulSign T a := by rw [hS, koszulSign_insert_self]
  have h2 : koszulSign (insert b S) a = koszulSign (insert b T) a := by
    rw [hS, Finset.insert_comm, koszulSign_insert_self]
  rw [h1, h2, hS]
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rw [koszulSign_insert_of_lt haT hlt, koszulSign_insert_of_gt hlt]; ring
  · rw [koszulSign_insert_of_gt hgt, koszulSign_insert_of_lt hbT hgt]; ring

lemma mergeSign_insert_left {S T : Finset (Fin n)} {j : Fin n} (hjS : j ∉ S) :
    mergeSign (insert j S) T = koszulSign T j * mergeSign S T := by
  unfold mergeSign koszulSign
  rw [← pow_add]
  congr 1
  have hsplit : ((insert j S) ×ˢ T).filter (fun p => p.2 < p.1) =
      ((T.filter (· < j)).image (fun t => (j, t))) ∪ ((S ×ˢ T).filter (fun p => p.2 < p.1)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_union,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨rfl | ha, hb⟩, hlt⟩
      · exact Or.inl ⟨b, ⟨hb, hlt⟩, rfl⟩
      · exact Or.inr ⟨⟨ha, hb⟩, hlt⟩
    · rintro (⟨t, ⟨ht, hlt⟩, hEq⟩ | ⟨⟨ha, hb⟩, hlt⟩)
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact ⟨⟨Or.inl rfl, ht⟩, hlt⟩
      · exact ⟨⟨Or.inr ha, hb⟩, hlt⟩
  have hdisj : Disjoint ((T.filter (· < j)).image (fun t => (j, t)))
      ((S ×ˢ T).filter (fun p => p.2 < p.1)) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    obtain ⟨t, _, hEq⟩ := Finset.mem_image.mp h1
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    exact hjS (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
  rw [hsplit, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]

lemma mergeSign_union_left {A B C : Finset (Fin n)} (hAB : Disjoint A B) :
    mergeSign (A ∪ B) C = mergeSign A C * mergeSign B C := by
  unfold mergeSign; rw [← pow_add]; congr 1
  have hsplit : ((A ∪ B) ×ˢ C).filter (fun p => p.2 < p.1) =
      ((A ×ˢ C).filter (fun p => p.2 < p.1)) ∪ ((B ×ˢ C).filter (fun p => p.2 < p.1)) := by
    ext ⟨a, c⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union]; tauto
  have hdisj : Disjoint ((A ×ˢ C).filter (fun p => p.2 < p.1))
      ((B ×ˢ C).filter (fun p => p.2 < p.1)) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, c⟩ h1 h2
    exact Finset.disjoint_left.mp hAB (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
      (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
  rw [hsplit, Finset.card_union_of_disjoint hdisj]

lemma mergeSign_union_right {A B C : Finset (Fin n)} (hBC : Disjoint B C) :
    mergeSign A (B ∪ C) = mergeSign A B * mergeSign A C := by
  unfold mergeSign; rw [← pow_add]; congr 1
  have hsplit : (A ×ˢ (B ∪ C)).filter (fun p => p.2 < p.1) =
      ((A ×ˢ B).filter (fun p => p.2 < p.1)) ∪ ((A ×ˢ C).filter (fun p => p.2 < p.1)) := by
    ext ⟨a, c⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union]; tauto
  have hdisj : Disjoint ((A ×ˢ B).filter (fun p => p.2 < p.1))
      ((A ×ˢ C).filter (fun p => p.2 < p.1)) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, c⟩ h1 h2
    exact Finset.disjoint_left.mp hBC (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2
      (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2
  rw [hsplit, Finset.card_union_of_disjoint hdisj]

lemma mergeSign_comm {S T : Finset (Fin n)} (hST : Disjoint S T) :
    mergeSign S T * mergeSign T S = (-1 : ℂ) ^ (S.card * T.card) := by
  unfold mergeSign; rw [← pow_add]; congr 1
  have hswap : ((T ×ˢ S).filter (fun p => p.2 < p.1)).card =
      ((S ×ˢ T).filter (fun p => p.1 < p.2)).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · rintro ⟨b, a⟩ h; simp only [Finset.mem_filter, Finset.mem_product] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
    · rintro ⟨b₁, a₁⟩ _ ⟨b₂, a₂⟩ _ h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
    · rintro ⟨a, b⟩ h; refine ⟨(b, a), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product] at h ⊢; exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
  rw [hswap]
  have hdisj : Disjoint ((S ×ˢ T).filter (fun p => p.2 < p.1))
      ((S ×ˢ T).filter (fun p => p.1 < p.2)) := by
    rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
    exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion : ((S ×ˢ T).filter (fun p => p.2 < p.1)) ∪ ((S ×ˢ T).filter (fun p => p.1 < p.2)) =
      S ×ˢ T := by
    ext ⟨a, b⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · rintro ⟨ha, hb⟩
      have hne : a ≠ b := fun heq => Finset.disjoint_left.mp hST ha (heq ▸ hb)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨⟨ha, hb⟩, hlt⟩
      · exact Or.inl ⟨⟨ha, hb⟩, hgt⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_product]

lemma koszulSign_union {S T : Finset (Fin n)} (hST : Disjoint S T) (j : Fin n) :
    koszulSign (S ∪ T) j = koszulSign S j * koszulSign T j := by
  unfold koszulSign; rw [← pow_add]; congr 1
  have hsplit : (S ∪ T).filter (· < j) = (S.filter (· < j)) ∪ (T.filter (· < j)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_union]; tauto
  have hdisj : Disjoint (S.filter (· < j)) (T.filter (· < j)) :=
    Finset.disjoint_filter_filter hST
  rw [hsplit, Finset.card_union_of_disjoint hdisj]

/-- Unified sesquilinear inner product on `Λ(ℂⁿ)` (conjugate-linear in 1st slot, linear in 2nd). -/
def extInner (ω η : Finset (Fin n) → ℂ) : ℂ :=
  ∑ S : Finset (Fin n), star (ω S) * η S

/-- Squared Euclidean norm on `Λ(ℂⁿ)`. -/
def extNormSq (ω : Finset (Fin n) → ℂ) : ℝ :=
  ∑ S : Finset (Fin n), Complex.normSq (ω S)

lemma extNormSq_nonneg (ω : Finset (Fin n) → ℂ) : 0 ≤ extNormSq ω :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma extInner_self (ω : Finset (Fin n) → ℂ) :
    extInner ω ω = (extNormSq ω : ℂ) := by
  unfold extInner extNormSq
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj]

lemma extInner_conj_symm (ω η : Finset (Fin n) → ℂ) :
    star (extInner ω η) = extInner η ω := by
  unfold extInner; rw [star_sum]
  refine Finset.sum_congr rfl fun S _ => by rw [star_mul', star_star, mul_comm]

lemma extInner_add_left (ω₁ ω₂ η : Finset (Fin n) → ℂ) :
    extInner (fun S => ω₁ S + ω₂ S) η = extInner ω₁ η + extInner ω₂ η := by
  unfold extInner; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => by rw [star_add, add_mul]

lemma extInner_add_right (ω η₁ η₂ : Finset (Fin n) → ℂ) :
    extInner ω (fun S => η₁ S + η₂ S) = extInner ω η₁ + extInner ω η₂ := by
  unfold extInner; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => mul_add _ _ _

lemma extInner_sub_left (ω₁ ω₂ η : Finset (Fin n) → ℂ) :
    extInner (fun S => ω₁ S - ω₂ S) η = extInner ω₁ η - extInner ω₂ η := by
  unfold extInner; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => by rw [star_sub, sub_mul]

lemma extInner_smul_left (c : ℂ) (ω η : Finset (Fin n) → ℂ) :
    extInner (fun S => c * ω S) η = star c * extInner ω η := by
  unfold extInner; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => by rw [star_mul']; ring

lemma extInner_smul_right (c : ℂ) (ω η : Finset (Fin n) → ℂ) :
    extInner ω (fun S => c * η S) = c * extInner ω η := by
  unfold extInner; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => by ring

lemma extNormSq_add_of_orth {ω η : Finset (Fin n) → ℂ} (horth : extInner ω η = 0) :
    extNormSq (fun S => ω S + η S) = extNormSq ω + extNormSq η := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, ← extInner_self, ← extInner_self, ← extInner_self,
      extInner_add_left, extInner_add_right, extInner_add_right, horth]
  have h2 : extInner η ω = 0 := by rw [← extInner_conj_symm, horth, star_zero]
  rw [h2]; ring

/-- Left exterior multiplication `L_v` on `Λ(ℂⁿ)`. -/
def leftWedge (v : Fin n → ℂ) (ω : Finset (Fin n) → ℂ) (T : Finset (Fin n)) : ℂ :=
  ∑ j ∈ T, v j * koszulSign T j * ω (T.erase j)

/-- Interior multiplication `i_v = L_v^*` on `Λ(ℂⁿ)`. -/
def interiorProd (v : Fin n → ℂ) (ω : Finset (Fin n) → ℂ) (S : Finset (Fin n)) : ℂ :=
  ∑ j ∈ Finset.univ \ S, star (v j) * koszulSign S j * ω (insert j S)

/-- Full bilinear exterior wedge product `ω ∧ η` on `Λ(ℂⁿ)`. -/
def extWedge (ω η : Finset (Fin n) → ℂ) (U : Finset (Fin n)) : ℂ :=
  ∑ S ∈ U.powerset, mergeSign S (U \ S) * ω S * η (U \ S)

/-- Exterior vacuum `e_∅`. -/
def extOne : Finset (Fin n) → ℂ := fun S => if S = ∅ then 1 else 0

/-- Basis blade `e_T`. -/
def extBasis (T : Finset (Fin n)) : Finset (Fin n) → ℂ := fun S => if S = T then 1 else 0

/-- Iterated left wedge product `v₀ ∧ ... ∧ v_{r-1}`. -/
def listWedge : List (Fin n → ℂ) → (Finset (Fin n) → ℂ)
  | [] => extOne
  | v :: vs => leftWedge v (listWedge vs)

/-- Coordinate restriction to a family `𝒜`. -/
def restrictSet (𝒜 : Finset (Finset (Fin n))) (ω : Finset (Fin n) → ℂ) : Finset (Fin n) → ℂ :=
  fun S => if S ∈ 𝒜 then ω S else 0

lemma extNormSq_restrictSet (𝒜 : Finset (Finset (Fin n))) (ω : Finset (Fin n) → ℂ) :
    extNormSq (restrictSet 𝒜 ω) = ∑ S ∈ 𝒜, Complex.normSq (ω S) := by
  unfold extNormSq restrictSet
  simp_rw [apply_ite Complex.normSq, map_zero]
  rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (· ∈ 𝒜) = 𝒜 := by ext x; simp
  rw [hfilt]

lemma extInner_restrictSet_self (𝒜 : Finset (Finset (Fin n))) (ω : Finset (Fin n) → ℂ) :
    extInner (restrictSet 𝒜 ω) ω = (extNormSq (restrictSet 𝒜 ω) : ℂ) := by
  rw [← extInner_self]; unfold extInner restrictSet
  refine Finset.sum_congr rfl fun S _ => by by_cases hS : S ∈ 𝒜 <;> simp [hS]

lemma leftWedge_adjoint (v : Fin n → ℂ) (ω η : Finset (Fin n) → ℂ) :
    extInner (leftWedge v ω) η = extInner ω (interiorProd v η) := by
  unfold extInner leftWedge interiorProd
  have hL : ∀ T : Finset (Fin n),
      star (∑ j ∈ T, v j * koszulSign T j * ω (T.erase j)) * η T =
      ∑ j : Fin n, if j ∈ T then
        star (v j) * koszulSign T j * star (ω (T.erase j)) * η T else 0 := by
    intro T
    rw [star_sum, Finset.sum_mul, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (· ∈ T) = T := by ext x; simp
    rw [hfilt]
    refine Finset.sum_congr rfl fun j _ => by rw [star_mul, star_mul, koszulSign_star]; ring
  have hR : ∀ S : Finset (Fin n),
      star (ω S) * (∑ j ∈ Finset.univ \ S, star (v j) * koszulSign S j * η (insert j S)) =
      ∑ j : Fin n, if j ∉ S then
        star (v j) * koszulSign S j * star (ω S) * η (insert j S) else 0 := by
    intro S
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (· ∉ S) = Finset.univ \ S := by ext x; simp
    rw [hfilt]
    refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hL, hR]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun T => T.erase j) (fun S => insert j S) ?_ ?_ ?_ ?_ ?_
  · intro T _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Finset.notMem_erase j T
  · intro S _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Finset.mem_insert_self j S
  · intro T hT; exact Finset.insert_erase (Finset.mem_filter.mp hT).2
  · intro S hS; exact Finset.erase_insert (Finset.mem_filter.mp hS).2
  · intro T hT
    have hjT : j ∈ T := (Finset.mem_filter.mp hT).2
    rw [koszulSign_erase_self, Finset.insert_erase hjT]

lemma car_identity (w u : Fin n → ℂ) (ω : Finset (Fin n) → ℂ) (S : Finset (Fin n)) :
    interiorProd w (leftWedge u ω) S + leftWedge u (interiorProd w ω) S =
      (∑ j : Fin n, star (w j) * u j) * ω S := by
  unfold interiorProd leftWedge
  have h1 :
      ∑ b ∈ Finset.univ \ S, star (w b) * koszulSign S b *
        (∑ a ∈ insert b S, u a * koszulSign (insert b S) a * ω ((insert b S).erase a)) =
      (∑ b ∈ Finset.univ \ S, star (w b) * u b * ω S) +
      ∑ b ∈ Finset.univ \ S, ∑ a ∈ S,
        star (w b) * u a * (koszulSign S b * koszulSign (insert b S) a) *
          ω (insert b (S.erase a)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbS : b ∉ S := (Finset.mem_sdiff.mp hb).2
    rw [Finset.sum_insert hbS, mul_add, Finset.mul_sum]
    congr 1
    · rw [koszulSign_insert_self, Finset.erase_insert hbS]
      calc star (w b) * koszulSign S b * (u b * koszulSign S b * ω S)
          = star (w b) * u b * (koszulSign S b * koszulSign S b) * ω S := by ring
        _ = star (w b) * u b * ω S := by rw [koszulSign_mul_self, mul_one]
    · refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.erase_insert_of_ne (fun h : b = a => hbS (h ▸ ha))]; ring
  have h2 :
      ∑ a ∈ S, u a * koszulSign S a *
        (∑ b ∈ Finset.univ \ S.erase a,
          star (w b) * koszulSign (S.erase a) b * ω (insert b (S.erase a))) =
      (∑ a ∈ S, star (w a) * u a * ω S) +
      ∑ a ∈ S, ∑ b ∈ Finset.univ \ S,
        star (w b) * u a * (koszulSign S a * koszulSign (S.erase a) b) *
          ω (insert b (S.erase a)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hsdiff : Finset.univ \ S.erase a = insert a (Finset.univ \ S) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_insert]
      by_cases hxa : x = a
      · subst hxa; simp [ha]
      · simp [hxa]
    have ha_not : a ∉ Finset.univ \ S := by simp [ha]
    rw [hsdiff, Finset.sum_insert ha_not, mul_add, Finset.mul_sum]
    congr 1
    · rw [koszulSign_erase_self, Finset.insert_erase ha]
      calc u a * koszulSign S a * (star (w a) * koszulSign S a * ω S)
          = star (w a) * u a * (koszulSign S a * koszulSign S a) * ω S := by ring
        _ = star (w a) * u a * ω S := by rw [koszulSign_mul_self, mul_one]
    · refine Finset.sum_congr rfl fun b _ => by ring
  rw [h1, h2]
  have hcross :
      (∑ b ∈ Finset.univ \ S, ∑ a ∈ S,
        star (w b) * u a * (koszulSign S b * koszulSign (insert b S) a) *
          ω (insert b (S.erase a))) +
      (∑ a ∈ S, ∑ b ∈ Finset.univ \ S,
        star (w b) * u a * (koszulSign S a * koszulSign (S.erase a) b) *
          ω (insert b (S.erase a))) = 0 := by
    rw [Finset.sum_comm (s := S) (t := Finset.univ \ S), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a ha => ?_
    have hsign := koszulSign_anticomm ha (Finset.mem_sdiff.mp hb).2
    calc star (w b) * u a * (koszulSign S b * koszulSign (insert b S) a) *
            ω (insert b (S.erase a)) +
          star (w b) * u a * (koszulSign S a * koszulSign (S.erase a) b) * ω (insert b (S.erase a))
        = star (w b) * u a * (koszulSign S b * koszulSign (insert b S) a +
            koszulSign S a * koszulSign (S.erase a) b) * ω (insert b (S.erase a)) := by ring
      _ = 0 := by rw [hsign, mul_zero, zero_mul]
  have hdiag' :
      (∑ b ∈ Finset.univ \ S, star (w b) * u b * ω S) +
      (∑ a ∈ S, star (w a) * u a * ω S) =
      (∑ j : Fin n, star (w j) * u j) * ω S := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul]
    congr 1; exact Finset.sum_sdiff (f := fun j => star (w j) * u j) (Finset.subset_univ S)
  linear_combination hdiag' + hcross

lemma leftWedge_anticomm (u v : Fin n → ℂ) (ω : Finset (Fin n) → ℂ) :
    leftWedge u (leftWedge v ω) = fun T => - leftWedge v (leftWedge u ω) T := by
  funext T
  unfold leftWedge
  have h1 : ∑ a ∈ T, u a * koszulSign T a *
        ∑ b ∈ T.erase a, v b * koszulSign (T.erase a) b * ω ((T.erase a).erase b) =
      ∑ a ∈ T, ∑ b ∈ T, if a ≠ b then
        u a * v b * (koszulSign T a * koszulSign (T.erase a) b) *
          ω ((T.erase a).erase b) else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have hf : T.filter (fun b => a ≠ b) = T.erase a := by ext b; simp [ne_comm, and_comm]
    rw [hf]; refine Finset.sum_congr rfl fun b _ => by ring
  have h2 : ∑ b ∈ T, v b * koszulSign T b *
        ∑ a ∈ T.erase b, u a * koszulSign (T.erase b) a * ω ((T.erase b).erase a) =
      ∑ a ∈ T, ∑ b ∈ T, if a ≠ b then
        u a * v b * (koszulSign T b * koszulSign (T.erase b) a) *
          ω ((T.erase a).erase b) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have hf : T.filter (fun a => a ≠ b) = T.erase b := by ext a; simp [and_comm]
    rw [hf]; refine Finset.sum_congr rfl fun a _ => by rw [Finset.erase_right_comm]; ring
  rw [h1, h2, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_
  by_cases hab : a = b
  · simp [hab]
  · rw [ite_eq_left hab, ite_eq_left hab]
    have hsign : koszulSign T a * koszulSign (T.erase a) b =
        -(koszulSign T b * koszulSign (T.erase b) a) := by
      have ha' : a ∈ T.erase b := Finset.mem_erase.mpr ⟨hab, ha⟩
      have hb' : b ∉ T.erase b := Finset.notMem_erase b T
      have h0 := koszulSign_anticomm ha' hb'
      rw [Finset.insert_erase hb, Finset.erase_right_comm] at h0
      have hT : koszulSign (T.erase b) b = koszulSign T b := koszulSign_erase_self T b
      have hTa : koszulSign ((T.erase a).erase b) b = koszulSign (T.erase a) b :=
        koszulSign_erase_self (T.erase a) b
      rw [hT, hTa] at h0
      have hsq1 := koszulSign_mul_self T b
      have hsq2 := koszulSign_mul_self (T.erase a) b
      linear_combination koszulSign T b * koszulSign (T.erase a) b * h0
        - koszulSign T a * koszulSign (T.erase a) b * hsq1
        - koszulSign T b * koszulSign (T.erase b) a * hsq2
    rw [hsign]; ring

lemma leftWedge_self (u : Fin n → ℂ) (ω : Finset (Fin n) → ℂ) :
    leftWedge u (leftWedge u ω) = 0 := by
  have h := leftWedge_anticomm u u ω
  funext T
  have hT := congrFun h T
  simp only [Pi.zero_apply]
  linear_combination hT / 2

lemma leftWedge_add_right (v : Fin n → ℂ) (ω η : Finset (Fin n) → ℂ) :
    leftWedge v (fun S => ω S + η S) = fun S => leftWedge v ω S + leftWedge v η S := by
  funext T; unfold leftWedge; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => mul_add _ _ _

lemma leftWedge_smul_right (v : Fin n → ℂ) (c : ℂ) (ω : Finset (Fin n) → ℂ) :
    leftWedge v (fun S => c * ω S) = fun S => c * leftWedge v ω S := by
  funext T; unfold leftWedge; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma listWedge_eq_zero_of_card_ne :
    ∀ (L : List (Fin n → ℂ)) (T : Finset (Fin n)), T.card ≠ L.length → listWedge L T = 0
  | [], T, hT => by
      simp only [listWedge, extOne, List.length_nil] at hT ⊢
      rw [ite_eq_right (Finset.card_ne_zero.mp hT).ne_empty]
  | v :: vs, T, hT => by
      simp only [listWedge, leftWedge, List.length_cons] at hT ⊢
      refine Finset.sum_eq_zero fun j hj => ?_
      have hcard : (T.erase j).card ≠ vs.length := by
        rw [Finset.card_erase_of_mem hj]
        have hpos : 0 < T.card := Finset.card_pos.mpr ⟨j, hj⟩; omega
      rw [listWedge_eq_zero_of_card_ne vs (T.erase j) hcard, mul_zero]

lemma leftWedge_extWedge (v : Fin n → ℂ) (ω η : Finset (Fin n) → ℂ) :
    leftWedge v (extWedge ω η) = extWedge (leftWedge v ω) η := by
  funext U
  unfold leftWedge extWedge
  -- Expand both sides as sums over pairs `(j, S)` with `j ∈ U, S ⊆ U \ {j}` vs `S' ⊆ U, j ∈ S'`
  have hL :
      ∑ j ∈ U, v j * koszulSign U j *
        (∑ S ∈ (U.erase j).powerset, mergeSign S ((U.erase j) \ S) * ω S * η ((U.erase j) \ S)) =
      ∑ S ∈ U.powerset, ∑ j ∈ U, if j ∉ S then
        v j * koszulSign U j * mergeSign S ((U.erase j) \ S) * ω S *
          η ((U.erase j) \ S) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have hf : U.powerset.filter (fun S => j ∉ S) = (U.erase j).powerset := by
      ext S; simp [Finset.subset_erase]
    rw [hf]; refine Finset.sum_congr rfl fun S _ => by ring
  have hR :
      ∑ S' ∈ U.powerset, mergeSign S' (U \ S') *
        (∑ j ∈ S', v j * koszulSign S' j * ω (S'.erase j)) * η (U \ S') =
      ∑ S' ∈ U.powerset, ∑ j ∈ U, if j ∈ S' then
        v j * mergeSign S' (U \ S') * koszulSign S' j * ω (S'.erase j) * η (U \ S') else 0 := by
    refine Finset.sum_congr rfl fun S' hS' => ?_
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_filter]
    have hf : U.filter (fun j => j ∈ S') = S' := by
      ext j; simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_powerset.mp hS' h, h⟩⟩
    rw [hf]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hL, hR, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun S => insert j S) (fun S' => S'.erase j) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSU, _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.insert_subset_iff.mpr ⟨hj, Finset.mem_powerset.mp hSU⟩), Finset.mem_insert_self j S⟩
  · intro S' hS'
    rcases Finset.mem_filter.mp hS' with ⟨hS'U, _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      ((Finset.erase_subset j S').trans (Finset.mem_powerset.mp hS'U)), Finset.notMem_erase j S'⟩
  · intro S hS; exact Finset.erase_insert (Finset.mem_filter.mp hS).2
  · intro S' hS'; exact Finset.insert_erase (Finset.mem_filter.mp hS').2
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSU, hjS⟩
    have hsub : S ⊆ U := Finset.mem_powerset.mp hSU
    have hsdiff : (U.erase j) \ S = U \ insert j S := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
    have hT : U = insert j (S ∪ (U \ insert j S)) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff]
      by_cases hxj : x = j
      · subst hxj; simp [hj]
      · by_cases hxS : x ∈ S
        · simp [hxj, hxS, hsub hxS]
        · simp [hxj, hxS]
    have hdisjST : Disjoint S (U \ insert j S) := by
      rw [Finset.disjoint_left]; intro x hxS hxT
      exact (Finset.mem_sdiff.mp hxT).2 (Finset.mem_insert_of_mem hxS)
    have hsign : koszulSign U j * mergeSign S (U \ insert j S) =
        mergeSign (insert j S) (U \ insert j S) * koszulSign (insert j S) j := by
      have hku : koszulSign U j = koszulSign S j * koszulSign (U \ insert j S) j := by
        conv_lhs => rw [hT]
        rw [koszulSign_insert_self, koszulSign_union hdisjST]
      rw [hku, mergeSign_insert_left hjS, koszulSign_insert_self]
      ring
    rw [hsdiff, Finset.erase_insert hjS]
    calc v j * koszulSign U j * mergeSign S (U \ insert j S) * ω S * η (U \ insert j S)
        = v j * (koszulSign U j * mergeSign S (U \ insert j S)) * ω S *
            η (U \ insert j S) := by ring
      _ = v j * (mergeSign (insert j S) (U \ insert j S) * koszulSign (insert j S) j) *
            ω S * η (U \ insert j S) := by rw [hsign]
      _ = v j * mergeSign (insert j S) (U \ insert j S) * koszulSign (insert j S) j *
            ω S * η (U \ insert j S) := by ring

lemma extWedge_extOne_left (η : Finset (Fin n) → ℂ) : extWedge extOne η = η := by
  funext U; unfold extWedge extOne
  have h0 : ∀ S ∈ U.powerset, mergeSign S (U \ S) * (if S = ∅ then 1 else 0) * η (U \ S) =
      if S = ∅ then η U else 0 := fun S _ => by
    by_cases hS : S = ∅ <;> simp [hS, mergeSign_empty_left]
  rw [Finset.sum_congr rfl h0, Finset.sum_ite_eq', ite_eq_left (Finset.empty_mem_powerset U)]

lemma listWedge_append_eq_extWedge :
    ∀ (L₁ L₂ : List (Fin n → ℂ)),
      listWedge (L₁ ++ L₂) = extWedge (listWedge L₁) (listWedge L₂)
  | [], L₂ => by simp [listWedge, extWedge_extOne_left]
  | v :: L₁, L₂ => by
      simp only [List.cons_append, listWedge]
      rw [listWedge_append_eq_extWedge L₁ L₂, leftWedge_extWedge]

lemma extWedge_add_left (ω₁ ω₂ η : Finset (Fin n) → ℂ) :
    extWedge (fun S => ω₁ S + ω₂ S) η = fun U => extWedge ω₁ η U + extWedge ω₂ η U := by
  funext U; unfold extWedge; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => by ring

lemma extWedge_add_right (ω η₁ η₂ : Finset (Fin n) → ℂ) :
    extWedge ω (fun S => η₁ S + η₂ S) = fun U => extWedge ω η₁ U + extWedge ω η₂ U := by
  funext U; unfold extWedge; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => by ring

lemma extWedge_sub_left (ω₁ ω₂ η : Finset (Fin n) → ℂ) :
    extWedge (fun S => ω₁ S - ω₂ S) η = fun U => extWedge ω₁ η U - extWedge ω₂ η U := by
  funext U; unfold extWedge; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => by ring

lemma extWedge_sub_right (ω η₁ η₂ : Finset (Fin n) → ℂ) :
    extWedge ω (fun S => η₁ S - η₂ S) = fun U => extWedge ω η₁ U - extWedge ω η₂ U := by
  funext U; unfold extWedge; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => by ring

lemma extWedge_smul_left (c : ℂ) (ω η : Finset (Fin n) → ℂ) :
    extWedge (fun S => c * ω S) η = fun U => c * extWedge ω η U := by
  funext U; unfold extWedge; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => by ring

lemma extWedge_smul_right (c : ℂ) (ω η : Finset (Fin n) → ℂ) :
    extWedge ω (fun S => c * η S) = fun U => c * extWedge ω η U := by
  funext U; unfold extWedge; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => by ring

lemma extWedge_zero_left (η : Finset (Fin n) → ℂ) : extWedge 0 η = 0 := by
  funext U; simp [extWedge]

lemma extWedge_zero_right (ω : Finset (Fin n) → ℂ) : extWedge ω 0 = 0 := by
  funext U; simp [extWedge]

lemma extWedge_assoc (ω η ζ : Finset (Fin n) → ℂ) :
    extWedge (extWedge ω η) ζ = extWedge ω (extWedge η ζ) := by
  funext U; unfold extWedge
  have hL :
      ∑ ST ∈ U.powerset, mergeSign ST (U \ ST) *
        (∑ S ∈ ST.powerset, mergeSign S (ST \ S) * ω S * η (ST \ S)) * ζ (U \ ST) =
      ∑ S ∈ U.powerset, ∑ T ∈ (U \ S).powerset,
        mergeSign (S ∪ T) (U \ (S ∪ T)) * mergeSign S T * ω S * η T * ζ (U \ (S ∪ T)) := by
    have h1 : ∀ ST ∈ U.powerset, mergeSign ST (U \ ST) *
        (∑ S ∈ ST.powerset, mergeSign S (ST \ S) * ω S * η (ST \ S)) * ζ (U \ ST) =
        ∑ S ∈ U.powerset, if S ⊆ ST then
          mergeSign ST (U \ ST) * mergeSign S (ST \ S) * ω S * η (ST \ S) * ζ (U \ ST) else 0 := by
      intro ST hST
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_filter]
      have hf : U.powerset.filter (fun S => S ⊆ ST) = ST.powerset := by
        ext S; simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun h => h.2, fun h => ⟨h.trans (Finset.mem_powerset.mp hST), h⟩⟩
      rw [hf]; refine Finset.sum_congr rfl fun S _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun ST => ST \ S) (fun T => S ∪ T) ?_ ?_ ?_ ?_ ?_
    · intro ST hST
      rcases Finset.mem_filter.mp hST with ⟨hSTU, _⟩
      exact Finset.mem_powerset.mpr
        (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hSTU) (Finset.Subset.refl S))
    · intro T hT
      have hTS : T ⊆ U \ S := Finset.mem_powerset.mp hT
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.union_subset (Finset.mem_powerset.mp hS) (hTS.trans Finset.sdiff_subset)),
        Finset.subset_union_left⟩
    · intro ST hST; exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hST).2
    · intro T hT
      have hdisj : Disjoint S T :=
        Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hT)
      exact Finset.union_sdiff_cancel_left hdisj
    · intro ST hST
      have hsub : S ⊆ ST := (Finset.mem_filter.mp hST).2
      rw [Finset.union_sdiff_of_subset hsub]
  have hR :
      ∑ S ∈ U.powerset, mergeSign S (U \ S) * ω S *
        (∑ T ∈ (U \ S).powerset, mergeSign T ((U \ S) \ T) * η T * ζ ((U \ S) \ T)) =
      ∑ S ∈ U.powerset, ∑ T ∈ (U \ S).powerset,
        mergeSign S (U \ S) * mergeSign T (U \ (S ∪ T)) * ω S * η T * ζ (U \ (S ∪ T)) := by
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hs : (U \ S) \ T = U \ (S ∪ T) := by ext x; simp; tauto
    rw [hs]; ring
  rw [hL, hR]
  refine Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun T hT => ?_
  have hTU : T ⊆ U \ S := Finset.mem_powerset.mp hT
  have hdisjST : Disjoint S T := Finset.disjoint_sdiff.mono_right hTU
  have hdisjTR : Disjoint T (U \ (S ∪ T)) := by
    rw [Finset.disjoint_left]; intro x hxT hxR
    exact (Finset.mem_sdiff.mp hxR).2 (Finset.mem_union_right S hxT)
  have hUS : U \ S = T ∪ (U \ (S ∪ T)) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    by_cases hxT : x ∈ T
    · have hxUS := hTU hxT; simp only [Finset.mem_sdiff] at hxUS; simp [hxT, hxUS.1, hxUS.2]
    · simp [hxT]
  have hsign : mergeSign (S ∪ T) (U \ (S ∪ T)) * mergeSign S T =
      mergeSign S (U \ S) * mergeSign T (U \ (S ∪ T)) := by
    rw [mergeSign_union_left hdisjST, hUS, mergeSign_union_right hdisjTR]; ring
  rw [hsign]

lemma extWedge_comm_homogeneous {ω η : Finset (Fin n) → ℂ} {d₁ d₂ : ℕ}
    (hω : ∀ S, S.card ≠ d₁ → ω S = 0) (hη : ∀ T, T.card ≠ d₂ → η T = 0) :
    extWedge ω η = fun U => (-1 : ℂ) ^ (d₁ * d₂) * extWedge η ω U := by
  funext U; unfold extWedge
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun S => U \ S) (fun T => U \ T)
    (fun S _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
    (fun T _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
    (fun S hS => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS))
    (fun T hT => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT)) ?_
  intro S hS
  have hsub : S ⊆ U := Finset.mem_powerset.mp hS
  rw [Finset.sdiff_sdiff_eq_self hsub]
  by_cases hc1 : S.card = d₁
  · by_cases hc2 : (U \ S).card = d₂
    · have hdisj : Disjoint S (U \ S) := Finset.disjoint_sdiff
      have hcomm := mergeSign_comm hdisj
      rw [hc1, hc2] at hcomm
      have hms : mergeSign S (U \ S) = (-1 : ℂ) ^ (d₁ * d₂) * mergeSign (U \ S) S := by
        calc mergeSign S (U \ S)
            = mergeSign S (U \ S) * (mergeSign (U \ S) S * mergeSign (U \ S) S) := by
              rw [mergeSign_mul_self, mul_one]
          _ = (mergeSign S (U \ S) * mergeSign (U \ S) S) * mergeSign (U \ S) S := by ring
          _ = (-1 : ℂ) ^ (d₁ * d₂) * mergeSign (U \ S) S := by rw [hcomm]
      rw [hms]; ring
    · rw [hη (U \ S) hc2]; ring
  · rw [hω S hc1]; ring

lemma extWedge_extBasis (I J : Finset (Fin n)) :
    extWedge (extBasis I) (extBasis J) =
      if Disjoint I J then fun U => mergeSign I J * extBasis (I ∪ J) U else 0 := by
  funext U
  by_cases hIJ : Disjoint I J
  · simp only [hIJ, ↓reduceIte, extWedge, extBasis]
    by_cases hU : U = I ∪ J
    · subst hU
      have h0 : ∀ S ∈ (I ∪ J).powerset,
          mergeSign S ((I ∪ J) \ S) * (if S = I then 1 else 0) *
            (if (I ∪ J) \ S = J then 1 else 0) =
          if S = I then mergeSign I J else 0 := fun S _ => by
        by_cases hSI : S = I
        · subst hSI; simp [Finset.union_sdiff_cancel_left hIJ]
        · simp [hSI]
      rw [Finset.sum_congr rfl h0, Finset.sum_ite_eq',
          ite_eq_left (Finset.mem_powerset.mpr Finset.subset_union_left)]
      simp
    · simp only [hU, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun S hS => ?_
      by_cases hSI : S = I
      · subst hSI
        have hne : U \ S ≠ J := fun heq =>
          hU (by rw [← heq, Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hS)])
        simp [hne]
      · simp [hSI]
  · simp only [hIJ, ↓reduceIte, Pi.zero_apply, extWedge, extBasis]
    refine Finset.sum_eq_zero fun S _ => ?_
    by_cases hSI : S = I
    · subst hSI
      have hne : U \ S ≠ J := fun heq => hIJ (heq ▸ Finset.disjoint_sdiff)
      simp [hne]
    · simp [hSI]

lemma extWedge_eq_zero_of_cross_intersecting {𝒜 ℬ : Finset (Finset (Fin n))}
    (hcross : ∀ S ∈ 𝒜, ∀ T ∈ ℬ, (S ∩ T).Nonempty)
    {ω η : Finset (Fin n) → ℂ}
    (hω : ∀ S, S ∉ 𝒜 → ω S = 0) (hη : ∀ T, T ∉ ℬ → η T = 0) :
    extWedge ω η = 0 := by
  funext U; unfold extWedge
  refine Finset.sum_eq_zero fun S _ => ?_
  by_cases hS : S ∈ 𝒜
  · by_cases hT : U \ S ∈ ℬ
    · exfalso
      obtain ⟨x, hx⟩ := hcross S hS (U \ S) hT
      rcases Finset.mem_inter.mp hx with ⟨hxS, hxUS⟩
      exact (Finset.mem_sdiff.mp hxUS).2 hxS
    · rw [hη (U \ S) hT, mul_zero]
  · rw [hω S hS, mul_zero, zero_mul]

/-- Order-preserving `r × r` submatrix `A_{S, T}`. -/
def submat (A : Matrix (Fin n) (Fin n) ℂ) (S T : Finset (Fin n)) {r : ℕ}
    (hS : S.card = r) (hT : T.card = r) : Matrix (Fin r) (Fin r) ℂ :=
  fun i j => A (S.orderIsoOfFin hS i).val (T.orderIsoOfFin hT j).val

lemma orderIsoOfFin_val_congr {r₁ r₂ : ℕ} (A B : Finset (Fin n)) (hAB : A = B)
    (h1 : A.card = r₁) (h2 : B.card = r₂) (hr : r₁ = r₂) (i : Fin r₁) (j : Fin r₂)
    (hij : i.val = j.val) :
    (A.orderIsoOfFin h1 i).val = (B.orderIsoOfFin h2 j).val := by
  subst hAB; subst hr
  have : i = j := Fin.ext hij
  subst this; rfl

lemma orderIso_fin_eq_refl {r : ℕ} (f : Fin r ≃o Fin r) : f = OrderIso.refl (Fin r) := by
  ext i
  exact le_antisymm
    (by have h := f.symm.strictMono.id_le (f i); rwa [f.symm_apply_apply] at h)
    (f.strictMono.id_le i)

private lemma card_filter_lt_orderIsoOfFin {r : ℕ} (T : Finset (Fin n)) (hT : T.card = r)
    (j : Fin r) :
    (T.filter (· < (T.orderIsoOfFin hT j).val)).card = j.val := by
  set e := T.orderIsoOfFin hT
  have himg : T.filter (· < (e j).val) =
      (Finset.univ.filter (· < j)).image (fun k : Fin r => (e k).val) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxT, hxlt⟩
      refine ⟨e.symm ⟨x, hxT⟩, ?_, by simp⟩
      have : e (e.symm ⟨x, hxT⟩) < e j := by rw [OrderIso.apply_symm_apply]; exact hxlt
      exact e.lt_iff_lt.mp this
    · rintro ⟨k, hk, rfl⟩; exact ⟨(e k).property, e.lt_iff_lt.mpr hk⟩
  rw [himg, Finset.card_image_of_injective _ (fun _ _ h => e.injective (Subtype.ext h))]
  have hIio : Finset.univ.filter (· < j) = Finset.Iio j := by ext k; simp
  rw [hIio, Fin.card_Iio]

private lemma orderIsoOfFin_erase_eq_succAbove {r : ℕ} (T : Finset (Fin n)) (hT : T.card = r + 1)
    (j : Fin (r + 1)) (hcard : (T.erase (T.orderIsoOfFin hT j).val).card = r) (k : Fin r) :
    ((T.erase (T.orderIsoOfFin hT j).val).orderIsoOfFin hcard k).val =
      (T.orderIsoOfFin hT (j.succAbove k)).val := by
  set e := T.orderIsoOfFin hT
  set x := (e j).val
  set Te := T.erase x
  have hmem : ∀ m : Fin r, (e (j.succAbove m)).val ∈ Te := fun m =>
    Finset.mem_erase.mpr ⟨fun heq => Fin.succAbove_ne j m (e.injective (Subtype.ext heq)),
      (e (j.succAbove m)).property⟩
  let emb : Fin r ↪o Te :=
    OrderEmbedding.ofStrictMono (fun m => ⟨(e (j.succAbove m)).val, hmem m⟩)
      (fun _ _ hab => e.strictMono (j.strictMono_succAbove hab))
  have hsurj : Function.Surjective emb := by
    rintro ⟨y, hy⟩
    have hyT : y ∈ T := Finset.mem_of_mem_erase hy
    have hyne : y ≠ x := (Finset.mem_erase.mp hy).1
    set idx : Fin (r + 1) := e.symm ⟨y, hyT⟩
    have hidx_ne : idx ≠ j := fun heq =>
      hyne (by simpa [idx, x] using congrArg (fun t => (e t).val) heq)
    obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hidx_ne
    refine ⟨m, Subtype.ext ?_⟩
    change (e (j.succAbove m)).val = y
    rw [hm]; simp [idx]
  let g : Fin r ≃o Te := RelIso.ofSurjective emb hsurj
  have hk : g.symm (Te.orderIsoOfFin hcard k) = k :=
    congrArg (fun f : Fin r ≃o Fin r => f k)
      (orderIso_fin_eq_refl ((Te.orderIsoOfFin hcard).trans g.symm))
  have hk' := congrArg (fun y : Te => y.val) (congrArg g hk)
  rwa [g.apply_symm_apply] at hk'

/-- The `T`-coordinate of `u₀ ∧ ... ∧ u_{r-1}` equals `det (u i (e_T j))`. -/
lemma listWedge_ofFn_eq_det :
    ∀ {r : ℕ} (u : Fin r → (Fin n → ℂ)) (T : Finset (Fin n)) (hT : T.card = r),
      listWedge (List.ofFn u) T =
        Matrix.det (fun i j : Fin r => u i (T.orderIsoOfFin hT j).val)
  | 0, u, T, hT => by
      have hTe : T = ∅ := Finset.card_eq_zero.mp hT; subst hTe
      let M0 : Matrix (Fin 0) (Fin 0) ℂ :=
        fun i j => u i ((∅ : Finset (Fin n)).orderIsoOfFin hT j).val
      change (1 : ℂ) = M0.det; exact Matrix.det_isEmpty.symm
  | r + 1, u, T, hT => by
      rw [List.ofFn_succ]; simp only [listWedge, leftWedge]
      let M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := fun i j => u i (T.orderIsoOfFin hT j).val
      change _ = M.det; rw [Matrix.det_succ_row_zero]
      set e := T.orderIsoOfFin hT
      have hsum :
          ∑ x ∈ T, u 0 x * koszulSign T x *
            listWedge (List.ofFn (fun i : Fin r => u i.succ)) (T.erase x) =
          ∑ j : Fin (r + 1),
            u 0 (e j).val * koszulSign T (e j).val *
              listWedge (List.ofFn (fun i : Fin r => u i.succ)) (T.erase (e j).val) := by
        rw [← Finset.sum_coe_sort T (fun x =>
          u 0 x * koszulSign T x * listWedge (List.ofFn (fun i : Fin r => u i.succ)) (T.erase x))]
        exact (Fintype.sum_equiv e.toEquiv _ _ fun _ => rfl).symm
      rw [hsum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcard_erase : (T.erase (e j).val).card = r := by
        rw [Finset.card_erase_of_mem (e j).property, hT]; omega
      have hkosz : koszulSign T (e j).val = (-1 : ℂ) ^ (j : ℕ) := by
        unfold koszulSign; rw [card_filter_lt_orderIsoOfFin T hT j]
      rw [listWedge_ofFn_eq_det (fun i : Fin r => u i.succ) (T.erase (e j).val) hcard_erase, hkosz]
      have hsub :
          (fun i k : Fin r => u i.succ ((T.erase (e j).val).orderIsoOfFin hcard_erase k).val) =
          M.submatrix Fin.succ j.succAbove := by
        ext i k; simp only [Matrix.submatrix_apply]; dsimp only [M]
        rw [orderIsoOfFin_erase_eq_succAbove T hT j hcard_erase k]
      rw [hsub]; change _ = (-1 : ℂ) ^ (j : ℕ) * u 0 (e j).val * _; ring

/-- Antiderivation rule for `interiorProd w` on a blade `listWedge (List.ofFn v)`. -/
lemma interiorProd_listWedge_ofFn :
    ∀ {r : ℕ} (w : Fin n → ℂ) (v : Fin (r + 1) → (Fin n → ℂ)) (S : Finset (Fin n)),
      interiorProd w (listWedge (List.ofFn v)) S =
        ∑ j : Fin (r + 1), (-1 : ℂ) ^ (j : ℕ) * (∑ x : Fin n, star (w x) * v j x) *
          listWedge (List.ofFn (fun l : Fin r => v (j.succAbove l))) S
  | 0, w, v, S => by
      rw [List.ofFn_succ, List.ofFn_zero, listWedge, listWedge]
      have hcar := car_identity w (v 0) extOne S
      have hint0 : interiorProd w extOne = 0 := by
        funext T; unfold interiorProd extOne
        refine Finset.sum_eq_zero fun j _ => by simp
      have hLw0 : leftWedge (v 0) (interiorProd w extOne) S = 0 := by
        rw [hint0]; unfold leftWedge; simp
      rw [hLw0, add_zero] at hcar
      rw [Fin.sum_univ_one]
      simpa [List.ofFn_zero, listWedge] using hcar
  | r + 1, w, v, S => by
      rw [List.ofFn_succ, listWedge]
      have hcar := car_identity w (v 0) (listWedge (List.ofFn fun i : Fin (r + 1) => v i.succ)) S
      have hih : interiorProd w (listWedge (List.ofFn fun i : Fin (r + 1) => v i.succ)) =
          fun T => ∑ j : Fin (r + 1), (-1 : ℂ) ^ (j : ℕ) * (∑ x : Fin n, star (w x) * v j.succ x) *
            listWedge (List.ofFn (fun l : Fin r => v (j.succAbove l).succ)) T := by
        funext T; exact interiorProd_listWedge_ofFn w (fun i : Fin (r + 1) => v i.succ) T
      have hLw : leftWedge (v 0)
            (interiorProd w (listWedge (List.ofFn fun i : Fin (r + 1) => v i.succ))) S =
          ∑ j : Fin (r + 1), (-1 : ℂ) ^ (j : ℕ) * (∑ x : Fin n, star (w x) * v j.succ x) *
            leftWedge (v 0) (listWedge (List.ofFn fun l : Fin r => v (j.succAbove l).succ)) S := by
        rw [hih]; unfold leftWedge
        have hexp : ∀ x ∈ S,
            v 0 x * koszulSign S x *
              (∑ j : Fin (r + 1), (-1 : ℂ) ^ (j : ℕ) * (∑ y : Fin n, star (w y) * v j.succ y) *
                listWedge (List.ofFn fun l : Fin r => v (j.succAbove l).succ) (S.erase x)) =
            ∑ j : Fin (r + 1), (-1 : ℂ) ^ (j : ℕ) * (∑ y : Fin n, star (w y) * v j.succ y) *
              (v 0 x * koszulSign S x *
                listWedge (List.ofFn fun l : Fin r => v (j.succAbove l).succ) (S.erase x)) := by
          intro x _; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      rw [Fin.sum_univ_succ]
      have h0 : (-1 : ℂ) ^ ((0 : Fin (r + 2)) : ℕ) * (∑ x : Fin n, star (w x) * v 0 x) *
          listWedge (List.ofFn fun l : Fin (r + 1) => v ((0 : Fin (r + 2)).succAbove l)) S =
          (∑ x : Fin n, star (w x) * v 0 x) *
            listWedge (List.ofFn fun i : Fin (r + 1) => v i.succ) S := by
        simp
      have hrest : ∑ j : Fin (r + 1), (-1 : ℂ) ^ (j.succ : ℕ) *
          (∑ x : Fin n, star (w x) * v j.succ x) *
          listWedge (List.ofFn fun l : Fin (r + 1) => v (j.succ.succAbove l)) S =
          - leftWedge (v 0)
              (interiorProd w (listWedge (List.ofFn fun i : Fin (r + 1) => v i.succ))) S := by
        rw [hLw, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hfn : List.ofFn (fun l : Fin (r + 1) => v (j.succ.succAbove l)) =
            v 0 :: List.ofFn (fun l : Fin r => v (j.succAbove l).succ) := by
          rw [List.ofFn_succ]
          refine congrArg₂ List.cons ?_ ?_
          · refine congrArg v (Fin.ext ?_)
            rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])]; rfl
          · refine congrArg List.ofFn (funext fun l => congrArg v (Fin.ext ?_))
            unfold Fin.succAbove
            split_ifs <;> simp [Fin.lt_def] at * <;> omega
        rw [hfn, listWedge, Fin.val_succ, pow_succ]
        ring
      rw [h0, hrest]
      linear_combination hcar

/-- **Universal Gram–Cauchy–Binet Identity in `Λ(ℂⁿ)`:**
`⟨u₀ ∧ ... ∧ u_{r-1}, v₀ ∧ ... ∧ v_{r-1}⟩ = det (⟨u_i, v_j⟩_{i,j})`. -/
theorem extInner_listWedge_ofFn :
    ∀ {r : ℕ} (u v : Fin r → (Fin n → ℂ)),
      extInner (listWedge (List.ofFn u)) (listWedge (List.ofFn v)) =
        Matrix.det (fun i j : Fin r => ∑ x : Fin n, star (u i x) * v j x)
  | 0, u, v => by
      let G0 : Matrix (Fin 0) (Fin 0) ℂ := fun i j => ∑ x : Fin n, star (u i x) * v j x
      change _ = G0.det
      simp only [listWedge, extInner, extOne, List.ofFn_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero, star_one, Matrix.det_isEmpty]
  | r + 1, u, v => by
      let G : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := fun i j => ∑ x : Fin n, star (u i x) * v j x
      change _ = G.det; rw [List.ofFn_succ, listWedge, leftWedge_adjoint, Matrix.det_succ_row_zero]
      have hint : interiorProd (u 0) (listWedge (List.ofFn v)) =
          fun S => ∑ j : Fin (r + 1), (-1 : ℂ) ^ (j : ℕ) * (∑ x : Fin n, star (u 0 x) * v j x) *
            listWedge (List.ofFn fun l : Fin r => v (j.succAbove l)) S := by
        funext S; exact interiorProd_listWedge_ofFn (u 0) v S
      rw [hint]
      have hlin : extInner (listWedge (List.ofFn fun i : Fin r => u i.succ))
            (fun S => ∑ j : Fin (r + 1), (-1 : ℂ) ^ (j : ℕ) * (∑ x : Fin n, star (u 0 x) * v j x) *
              listWedge (List.ofFn fun l : Fin r => v (j.succAbove l)) S) =
          ∑ j : Fin (r + 1), (-1 : ℂ) ^ (j : ℕ) * (∑ x : Fin n, star (u 0 x) * v j x) *
            extInner (listWedge (List.ofFn fun i : Fin r => u i.succ))
              (listWedge (List.ofFn fun l : Fin r => v (j.succAbove l))) := by
        unfold extInner
        have hexp : ∀ S : Finset (Fin n),
            star (listWedge (List.ofFn fun i : Fin r => u i.succ) S) *
              (∑ j : Fin (r + 1), (-1 : ℂ) ^ (j : ℕ) * (∑ x : Fin n, star (u 0 x) * v j x) *
                listWedge (List.ofFn fun l : Fin r => v (j.succAbove l)) S) =
            ∑ j : Fin (r + 1), (-1 : ℂ) ^ (j : ℕ) * (∑ x : Fin n, star (u 0 x) * v j x) *
              (star (listWedge (List.ofFn fun i : Fin r => u i.succ) S) *
                listWedge (List.ofFn fun l : Fin r => v (j.succAbove l)) S) := by
          intro S; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hexp]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      rw [hlin]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [extInner_listWedge_ofFn (fun i : Fin r => u i.succ) (fun l : Fin r => v (j.succAbove l))]
      rfl

/-- **Classical Cauchy–Binet for Gram Determinants:**
For ANY `M : Matrix (Fin n) (Fin r) ℂ`, `det (Mᴴ * M) = ∑_{|T|=r} |det (M_{T, :})|²`. -/
theorem cauchy_binet_gram_det {r : ℕ} (M : Matrix (Fin n) (Fin r) ℂ) :
    (Mᴴ * M).det =
      ∑ T : {T : Finset (Fin n) // T.card = r},
        (Complex.normSq
          (Matrix.det fun i j : Fin r => M (T.val.orderIsoOfFin T.property i).val j) : ℂ) := by
  let u : Fin r → (Fin n → ℂ) := fun j x => M x j
  have hgram : (fun i j : Fin r => ∑ x : Fin n, star (u i x) * u j x) = Mᴴ * M := by
    ext i j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, u]
  rw [← hgram, ← extInner_listWedge_ofFn u u, extInner_self]
  unfold extNormSq
  rw [Complex.ofReal_sum]
  have hfilt : ∑ T : Finset (Fin n), (Complex.normSq (listWedge (List.ofFn u) T) : ℂ) =
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = r),
        (Complex.normSq (listWedge (List.ofFn u) T) : ℂ) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun T _ hT => ?_
    have hne : T.card ≠ (List.ofFn u).length := by
      simp only [List.length_ofFn]; exact fun h => hT (Finset.mem_filter.mpr ⟨Finset.mem_univ T, h⟩)
    simp [listWedge_eq_zero_of_card_ne _ T hne]
  rw [hfilt, ← Finset.sum_coe_sort (Finset.univ.filter (fun T : Finset (Fin n) => T.card = r))
    (fun T => (Complex.normSq (listWedge (List.ofFn u) T) : ℂ))]
  let eF : {T : Finset (Fin n) // T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = r)} ≃
      {T : Finset (Fin n) // T.card = r} :=
    { toFun := fun x => ⟨x.val, (Finset.mem_filter.mp x.property).2⟩
      invFun := fun y => ⟨y.val, Finset.mem_filter.mpr ⟨Finset.mem_univ y.val, y.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine Fintype.sum_equiv eF _ _ fun x => ?_
  have hcard : x.val.card = r := (Finset.mem_filter.mp x.property).2
  dsimp only [eF, Equiv.coe_fn_mk]
  rw [listWedge_ofFn_eq_det u x.val hcard]
  let MT : Matrix (Fin r) (Fin r) ℂ := fun i j => M (x.val.orderIsoOfFin hcard i).val j
  have htr : (fun i j : Fin r => u i (x.val.orderIsoOfFin hcard j).val) = MTᵀ := rfl
  rw [htr, Matrix.det_transpose]

/-- Projection-DPP minor identity: for `P = V * Vᴴ`, `det(P_{T, T}) = |listWedge V T|²`. -/
lemma det_submat_proj_eq_normSq_listWedge {r : ℕ} (V : Matrix (Fin n) (Fin r) ℂ)
    (T : Finset (Fin n)) (hT : T.card = r) :
    (submat (V * Vᴴ) T T hT hT).det =
      (Complex.normSq (listWedge (List.ofFn fun j i => V i j) T) : ℂ) := by
  let VT : Matrix (Fin r) (Fin r) ℂ := fun i j => V (T.orderIsoOfFin hT i).val j
  have hsub : submat (V * Vᴴ) T T hT hT = VT * VTᴴ := by
    ext i j; simp only [submat, Matrix.mul_apply, Matrix.conjTranspose_apply]; rfl
  rw [hsub, Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.mul_conj,
      listWedge_ofFn_eq_det _ T hT]
  have htr : (fun i j : Fin r => V (T.orderIsoOfFin hT j).val i) = VTᵀ := rfl
  rw [htr, Matrix.det_transpose]

/-- Sorted list of columns of `Q` indexed by `T`. -/
def colsList (Q : Matrix (Fin n) (Fin n) ℂ) (T : Finset (Fin n)) : List (Fin n → ℂ) :=
  List.ofFn fun j : Fin T.card => fun i => Q i (T.orderIsoOfFin rfl j).val

/-- Unitary exterior basis map `extMap Q`: sends `e_T` to `listWedge (colsList Q T)`. -/
def extMap (Q : Matrix (Fin n) (Fin n) ℂ) (ω : Finset (Fin n) → ℂ) (S : Finset (Fin n)) : ℂ :=
  ∑ T : Finset (Fin n), ω T * listWedge (colsList Q T) S

lemma extMap_extBasis (Q : Matrix (Fin n) (Fin n) ℂ) (T : Finset (Fin n)) :
    extMap Q (extBasis T) = listWedge (colsList Q T) := by
  funext S; unfold extMap extBasis
  simp [ite_mul, one_mul, zero_mul]

lemma extMap_add (Q : Matrix (Fin n) (Fin n) ℂ) (ω η : Finset (Fin n) → ℂ) :
    extMap Q (fun S => ω S + η S) = fun S => extMap Q ω S + extMap Q η S := by
  funext S; unfold extMap; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => add_mul _ _ _

lemma extMap_sub (Q : Matrix (Fin n) (Fin n) ℂ) (ω η : Finset (Fin n) → ℂ) :
    extMap Q (fun S => ω S - η S) = fun S => extMap Q ω S - extMap Q η S := by
  funext S; unfold extMap; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun T _ => sub_mul _ _ _

lemma extInner_listWedge_colsList {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q * Qᴴ = 1)
    (S T : Finset (Fin n)) :
    extInner (listWedge (colsList Q S)) (listWedge (colsList Q T)) = if S = T then 1 else 0 := by
  have hQ' : Qᴴ * Q = 1 := mul_eq_one_comm.mp hQ
  by_cases hcard : S.card = T.card
  · let u : Fin S.card → (Fin n → ℂ) := fun j i => Q i (S.orderIsoOfFin rfl j).val
    let v : Fin S.card → (Fin n → ℂ) := fun j i => Q i (T.orderIsoOfFin hcard.symm j).val
    have hT_eq : colsList Q T = List.ofFn v := by
      unfold colsList
      refine List.ext_getElem (by simp [hcard]) fun i hi1 hi2 => ?_
      simp only [List.getElem_ofFn, v]
      funext x
      exact congrArg (Q x) (orderIsoOfFin_val_congr T T rfl rfl hcard.symm hcard.symm
        ⟨i, by simpa using hi1⟩ ⟨i, by simpa using hi2⟩ rfl)
    rw [colsList, hT_eq, extInner_listWedge_ofFn u v]
    have hentry : (fun a b : Fin S.card => ∑ x : Fin n, star (u a x) * v b x) =
        fun a b =>
          if (S.orderIsoOfFin rfl a).val = (T.orderIsoOfFin hcard.symm b).val then 1 else 0 := by
      ext a b
      have h := congrFun (congrFun hQ' (S.orderIsoOfFin rfl a).val)
        (T.orderIsoOfFin hcard.symm b).val
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, u, v] using h
    rw [hentry]
    by_cases hST : S = T
    · subst hST
      simp only [↓reduceIte, Subtype.val_inj, OrderIso.apply_eq_iff_eq]
      have h1 : (fun a b : Fin S.card => if a = b then (1 : ℂ) else 0) =
          (1 : Matrix (Fin S.card) (Fin S.card) ℂ) := by
        ext a b; simp [Matrix.one_apply]
      rw [h1, Matrix.det_one]
    · simp only [hST, ↓reduceIte]
      have hex : ∃ a : Fin S.card, (S.orderIsoOfFin rfl a).val ∉ T := by
        by_contra hall; push Not at hall
        have hsub : S ⊆ T := fun x hx => by
          have := hall ((S.orderIsoOfFin rfl).symm ⟨x, hx⟩)
          simpa using this
        exact hST (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm))
      obtain ⟨a, ha⟩ := hex
      refine Matrix.det_eq_zero_of_row_eq_zero a fun b => ?_
      have hne : (S.orderIsoOfFin rfl a).val ≠ (T.orderIsoOfFin hcard.symm b).val :=
        fun h => ha (h ▸ (T.orderIsoOfFin hcard.symm b).property)
      exact ite_eq_right hne
  · have hne : S ≠ T := fun h => hcard (congrArg Finset.card h)
    simp only [hne, ↓reduceIte]
    unfold extInner
    refine Finset.sum_eq_zero fun U _ => ?_
    by_cases hU : U.card = S.card
    · have hUT : U.card ≠ (colsList Q T).length := by simp [colsList, hU, hcard]
      rw [listWedge_eq_zero_of_card_ne _ U hUT, mul_zero]
    · have hUS : U.card ≠ (colsList Q S).length := by simp [colsList, hU]
      rw [listWedge_eq_zero_of_card_ne _ U hUS, star_zero, zero_mul]

lemma extInner_extMap {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q * Qᴴ = 1)
    (ω η : Finset (Fin n) → ℂ) :
    extInner (extMap Q ω) (extMap Q η) = extInner ω η := by
  unfold extInner extMap
  have hL : ∀ U : Finset (Fin n),
      star (∑ S : Finset (Fin n), ω S * listWedge (colsList Q S) U) *
        (∑ T : Finset (Fin n), η T * listWedge (colsList Q T) U) =
      ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        star (ω S) * η T * (star (listWedge (colsList Q S) U) * listWedge (colsList Q T) U) := by
    intro U; rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ => by rw [star_mul']; ring
  simp_rw [hL]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_comm]
  have hinner : ∀ T : Finset (Fin n),
      ∑ U : Finset (Fin n),
        star (ω S) * η T * (star (listWedge (colsList Q S) U) * listWedge (colsList Q T) U) =
      star (ω S) * η T * extInner (listWedge (colsList Q S)) (listWedge (colsList Q T)) :=
    fun T => (Finset.mul_sum _ _ _).symm
  simp_rw [hinner, extInner_listWedge_colsList hQ]
  simp

lemma extNormSq_extMap {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q * Qᴴ = 1)
    (ω : Finset (Fin n) → ℂ) :
    extNormSq (extMap Q ω) = extNormSq ω := by
  apply Complex.ofReal_injective
  rw [← extInner_self, ← extInner_self, extInner_extMap hQ]

lemma extMap_conjTranspose_inv {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q * Qᴴ = 1)
    (ω : Finset (Fin n) → ℂ) :
    extMap Q (extMap Qᴴ ω) = ω := by
  have hQ' : Qᴴ * Q = 1 := mul_eq_one_comm.mp hQ
  have hadj : ∀ S T : Finset (Fin n),
      listWedge (colsList Qᴴ S) T = star (listWedge (colsList Q T) S) := by
    intro S T
    by_cases hcard : T.card = S.card
    · rw [colsList, colsList, listWedge_ofFn_eq_det _ T hcard, listWedge_ofFn_eq_det _ S hcard.symm]
      let M1 : Matrix (Fin S.card) (Fin S.card) ℂ :=
        fun i j => Qᴴ (T.orderIsoOfFin hcard j).val (S.orderIsoOfFin rfl i).val
      let M2 : Matrix (Fin T.card) (Fin T.card) ℂ :=
        fun i j => Q (S.orderIsoOfFin hcard.symm j).val (T.orderIsoOfFin rfl i).val
      change M1.det = star M2.det; rw [← Matrix.det_conjTranspose]
      let eC : Fin S.card ≃ Fin T.card := finCongr hcard.symm
      rw [← Matrix.det_reindex_self eC M1]
      refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply, eC,
        finCongr_symm, finCongr_apply]
      dsimp only [M1, M2]; simp only [Matrix.conjTranspose_apply]
      have h1 : (T.orderIsoOfFin hcard (Fin.cast hcard j)).val = (T.orderIsoOfFin rfl j).val :=
        orderIsoOfFin_val_congr T T rfl hcard rfl hcard.symm _ _ rfl
      have h2 : (S.orderIsoOfFin rfl (Fin.cast hcard i)).val = (S.orderIsoOfFin hcard.symm i).val :=
        orderIsoOfFin_val_congr S S rfl rfl hcard.symm hcard.symm _ _ rfl
      rw [h1, h2]
    · have h1 : T.card ≠ (colsList Qᴴ S).length := by simp [colsList, hcard]
      have h2 : S.card ≠ (colsList Q T).length := by simp [colsList, Ne.symm hcard]
      rw [listWedge_eq_zero_of_card_ne _ T h1, listWedge_eq_zero_of_card_ne _ S h2, star_zero]
  funext U
  have h1 : extMap Q (extMap Qᴴ ω) U = extInner (extBasis U) (extMap Q (extMap Qᴴ ω)) := by
    unfold extInner extBasis; simp
  rw [h1]
  have h2 : extBasis U = extMap Q (listWedge (colsList Qᴴ U)) := by
    -- Wait: check `extInner (extBasis U) (extMap Q η) = extInner (extMap Qᴴ (extBasis U)) η`!
    funext V
    unfold extMap extBasis
    have hsum : ∑ T : Finset (Fin n), listWedge (colsList Qᴴ U) T * listWedge (colsList Q T) V =
        ∑ T : Finset (Fin n), star (listWedge (colsList Q T) U) * listWedge (colsList Q T) V :=
      Finset.sum_congr rfl fun T _ => by rw [hadj]
    rw [hsum]
    -- Apply `extInner_listWedge_colsList` to `Qᴴ`!
    have hQh : Qᴴ * Qᴴᴴ = 1 := by simpa using hQ'
    have h3 := extInner_listWedge_colsList hQh U V
    unfold extInner at h3
    have h4 : ∑ T : Finset (Fin n),
          star (listWedge (colsList Qᴴ U) T) * listWedge (colsList Qᴴ V) T =
        ∑ T : Finset (Fin n), listWedge (colsList Q T) U * star (listWedge (colsList Q T) V) :=
      Finset.sum_congr rfl fun T _ => by rw [hadj, hadj, star_star]
    rw [h4] at h3
    have h3s := congrArg star h3
    rw [star_sum] at h3s
    have h5 : ∑ T : Finset (Fin n),
          star (listWedge (colsList Q T) U * star (listWedge (colsList Q T) V)) =
        ∑ T : Finset (Fin n), star (listWedge (colsList Q T) U) * listWedge (colsList Q T) V :=
      Finset.sum_congr rfl fun T _ => by rw [star_mul', star_star, mul_comm]
    rw [h5] at h3s
    rw [h3s]
    by_cases hVU : V = U
    · simp [hVU]
    · simp [hVU, Ne.symm hVU]
  rw [h2, extInner_extMap hQ]
  unfold extInner extMap
  have hswap :
      ∑ T : Finset (Fin n), star (listWedge (colsList Qᴴ U) T) *
        (∑ S : Finset (Fin n), ω S * listWedge (colsList Qᴴ S) T) =
      ∑ S : Finset (Fin n), ω S *
        extInner (listWedge (colsList Qᴴ U)) (listWedge (colsList Qᴴ S)) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold extInner; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by ring
  rw [hswap]
  have hQh : Qᴴ * Qᴴᴴ = 1 := by simpa using hQ'
  simp_rw [extInner_listWedge_colsList hQh]
  simp

private lemma orderIsoOfFin_zero_eq_min' (A : Finset (Fin n)) (hne : A.Nonempty) :
    (A.orderIsoOfFin rfl ⟨0, Finset.card_pos.mpr hne⟩).val = A.min' hne := by
  set e := A.orderIsoOfFin rfl
  apply le_antisymm
  · set j := e.symm ⟨A.min' hne, Finset.min'_mem A hne⟩
    have hle : (⟨0, Finset.card_pos.mpr hne⟩ : Fin A.card) ≤ j := Nat.zero_le j.val
    have hm : e ⟨0, Finset.card_pos.mpr hne⟩ ≤ e j := e.monotone hle
    have hej : (e j).val = A.min' hne := congrArg Subtype.val (e.apply_symm_apply _)
    exact le_trans hm (le_of_eq hej)
  · exact Finset.min'_le A _ (e ⟨0, Finset.card_pos.mpr hne⟩).property

private lemma colsList_cons_min (Q : Matrix (Fin n) (Fin n) ℂ) (A : Finset (Fin n))
    (hne : A.Nonempty) :
    colsList Q A = (fun i => Q i (A.min' hne)) :: colsList Q (A.erase (A.min' hne)) := by
  set m := A.min' hne
  have hm : m ∈ A := Finset.min'_mem A hne
  have hcard : A.card = (A.erase m).card + 1 := by
    have := Finset.card_erase_of_mem hm
    have hpos : 0 < A.card := Finset.card_pos.mpr hne
    omega
  refine List.ext_getElem (by simp [colsList, hcard]) fun idx hi1 hi2 => ?_
  cases idx with
  | zero =>
    simp only [colsList, List.getElem_ofFn, List.getElem_cons_zero]
    funext i; congr 1
    exact orderIsoOfFin_zero_eq_min' A hne
  | succ k =>
    simp only [colsList, List.getElem_ofFn, List.getElem_cons_succ]
    funext i; congr 1
    have hk : k < (A.erase m).card := by simpa [colsList] using hi2
    have h0eq : (A.orderIsoOfFin hcard 0).val = m := by
      have hsame := orderIsoOfFin_val_congr A A rfl hcard rfl hcard.symm
        0 ⟨0, Finset.card_pos.mpr hne⟩ rfl
      rw [hsame, orderIsoOfFin_zero_eq_min' A hne]
    have her := orderIsoOfFin_erase_eq_succAbove A hcard 0
      (by rw [h0eq]) ⟨k, hk⟩
    have hL := orderIsoOfFin_val_congr A A rfl rfl hcard hcard
      ⟨k + 1, by simpa [colsList] using hi1⟩
      ((0 : Fin ((A.erase m).card + 1)).succAbove ⟨k, hk⟩) (by simp [Fin.succAbove])
    have hR := orderIsoOfFin_val_congr (A.erase (A.orderIsoOfFin hcard 0).val) (A.erase m)
      (by rw [h0eq]) (by rw [h0eq]) rfl rfl ⟨k, hk⟩ ⟨k, hk⟩ rfl
    rw [hL, ← her, hR]

private lemma leftWedge_col_colsList (Q : Matrix (Fin n) (Fin n) ℂ) :
    ∀ (d : ℕ) (A : Finset (Fin n)), A.card = d → ∀ (a : Fin n),
      leftWedge (fun i => Q i a) (listWedge (colsList Q A)) =
        if a ∈ A then 0 else fun U => koszulSign A a * listWedge (colsList Q (insert a A)) U := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro A hAd a
    by_cases hne : A.Nonempty
    · set m := A.min' hne
      have hmA : m ∈ A := Finset.min'_mem A hne
      set A' := A.erase m
      have hA'_lt : A'.card < d := by
        rw [← hAd, Finset.card_erase_of_mem hmA]
        exact Nat.sub_lt (Finset.card_pos.mpr hne) (by norm_num)
      have hcolsA : colsList Q A = (fun i => Q i m) :: colsList Q A' := colsList_cons_min Q A hne
      rw [hcolsA, listWedge]
      rcases lt_trichotomy a m with hlt | rfl | hgt
      · -- `a < m`: `a ∉ A`, `koszulSign A a = 1`, `a` is min of `insert a A`
        have haA : a ∉ A := fun h => not_le_of_gt hlt (Finset.min'_le A a h)
        rw [ite_eq_right haA]
        have hks : koszulSign A a = 1 := by
          unfold koszulSign
          have hfe : A.filter (· < a) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro x hx; exact not_lt_of_ge (le_trans (le_of_lt hlt) (Finset.min'_le A x hx))
          simp [hfe]
        have hneI : (insert a A).Nonempty := Finset.insert_nonempty a A
        have hminI : (insert a A).min' hneI = a := by
          apply le_antisymm
          · exact Finset.min'_le _ _ (Finset.mem_insert_self a A)
          · rw [Finset.le_min'_iff]
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxA
            · exact le_refl x
            · exact le_trans (le_of_lt hlt) (Finset.min'_le A x hxA)
        have hcolsI : colsList Q (insert a A) = (fun i => Q i a) :: colsList Q A := by
          have h1 := colsList_cons_min Q (insert a A) hneI
          rw [hminI, Finset.erase_insert haA] at h1
          exact h1
        rw [hcolsI, hks, listWedge, hcolsA, listWedge]
        funext U; simp
      · -- `a = m`: `leftWedge_self` gives `0`
        rw [ite_eq_left hmA]
        exact leftWedge_self (fun i => Q i m) (listWedge (colsList Q A'))
      · -- `m < a`: anticommute past `m` and apply IH on `A'`
        rw [leftWedge_anticomm]
        have hih := ih A'.card hA'_lt A' rfl a
        by_cases haA' : a ∈ A'
        · have haA : a ∈ A := Finset.mem_of_mem_erase haA'
          rw [ite_eq_left haA'] at hih
          rw [ite_eq_left haA, hih]
          funext U; simp [leftWedge]
        · have haA : a ∉ A := fun h => haA' (Finset.mem_erase.mpr ⟨ne_of_gt hgt, h⟩)
          rw [ite_eq_right haA'] at hih
          rw [ite_eq_right haA, hih, leftWedge_smul_right]
          have hneI : (insert a A).Nonempty := Finset.insert_nonempty a A
          have hminI : (insert a A).min' hneI = m := by
            apply le_antisymm
            · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem hmA)
            · rw [Finset.le_min'_iff]
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hxA
              · exact le_of_lt hgt
              · exact Finset.min'_le A x hxA
          have herI : (insert a A).erase m = insert a A' :=
            Finset.erase_insert_of_ne (ne_of_gt hgt)
          have hcolsI : colsList Q (insert a A) = (fun i => Q i m) :: colsList Q (insert a A') := by
            have h1 := colsList_cons_min Q (insert a A) hneI
            rw [hminI, herI] at h1
            exact h1
          have hks : -koszulSign A' a = koszulSign A a := by
            have h1 := koszulSign_insert_of_lt (S := A') (Finset.notMem_erase m A) hgt
            rw [Finset.insert_erase hmA] at h1
            linear_combination -h1
          rw [hcolsI, listWedge]
          funext U; rw [← hks]; ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      simp only [Finset.notMem_empty, ↓reduceIte, koszulSign, Finset.filter_empty,
        Finset.card_empty,
        pow_zero, one_mul]
      have hins : insert a (∅ : Finset (Fin n)) = {a} := rfl
      have h0 : colsList Q ∅ = [] := by simp [colsList]
      have h1 : colsList Q {a} = [fun i => Q i a] := by
        refine List.ext_getElem (by simp [colsList]) fun idx hi1 hi2 => ?_
        have hidx : idx = 0 := by
          simp only [colsList, List.length_ofFn, Finset.card_singleton] at hi1; omega
        subst hidx
        simp only [colsList, List.getElem_ofFn, List.getElem_singleton]
        funext i; congr 1
        have hmem := (({a} : Finset (Fin n)).orderIsoOfFin rfl ⟨0, by simp⟩).property
        exact Finset.mem_singleton.mp hmem
      rw [hins, h0, h1]; rfl

/-- `listWedge` of merged sorted columns equals `mergeSign S T • listWedge (colsList (S ∪ T))`. -/
lemma extWedge_listWedge_colsList (Q : Matrix (Fin n) (Fin n) ℂ) (S T : Finset (Fin n)) :
    extWedge (listWedge (colsList Q S)) (listWedge (colsList Q T)) =
      if Disjoint S T then fun U => mergeSign S T * listWedge (colsList Q (S ∪ T)) U else 0 := by
  have hgen : ∀ (d : ℕ) (S : Finset (Fin n)), S.card = d →
      extWedge (listWedge (colsList Q S)) (listWedge (colsList Q T)) =
        if Disjoint S T then fun U => mergeSign S T * listWedge (colsList Q (S ∪ T)) U else 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro S hSd
      by_cases hne : S.Nonempty
      · set m := S.min' hne
        have hmS : m ∈ S := Finset.min'_mem S hne
        set S' := S.erase m
        have hS'_lt : S'.card < d := by
          rw [← hSd, Finset.card_erase_of_mem hmS]
          exact Nat.sub_lt (Finset.card_pos.mpr hne) (by norm_num)
        have hcolsS : colsList Q S = (fun i => Q i m) :: colsList Q S' := colsList_cons_min Q S hne
        rw [hcolsS, listWedge, ← leftWedge_extWedge]
        rw [ih S'.card hS'_lt S' rfl]
        by_cases hdisj' : Disjoint S' T
        · rw [ite_eq_left hdisj', leftWedge_smul_right,
              leftWedge_col_colsList Q (S' ∪ T).card (S' ∪ T) rfl m]
          by_cases hmU : m ∈ S' ∪ T
          · have hmT : m ∈ T := (Finset.mem_union.mp hmU).resolve_left (Finset.notMem_erase m S)
            have hndisj : ¬ Disjoint S T := fun h => Finset.disjoint_left.mp h hmS hmT
            rw [ite_eq_left hmU, ite_eq_right hndisj]
            funext U; simp
          · have hmT : m ∉ T := fun h => hmU (Finset.mem_union_right S' h)
            have hdisj : Disjoint S T := by
              rw [← Finset.insert_erase hmS, Finset.disjoint_insert_left]
              exact ⟨hmT, hdisj'⟩
            rw [ite_eq_right hmU, ite_eq_left hdisj]
            have hun : insert m (S' ∪ T) = S ∪ T := by
              rw [← Finset.insert_union, Finset.insert_erase hmS]
            have hksS' : koszulSign S' m = 1 := by
              unfold koszulSign
              have hfe : S'.filter (· < m) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro x hx; exact not_lt_of_ge (Finset.min'_le S x (Finset.mem_of_mem_erase hx))
              simp [hfe]
            have hms : mergeSign S' T * koszulSign (S' ∪ T) m = mergeSign S T := by
              rw [koszulSign_union hdisj', hksS', one_mul, mul_comm,
                  ← mergeSign_insert_left (Finset.notMem_erase m S), Finset.insert_erase hmS]
            rw [hun]; funext U; rw [← hms]; ring
        · have hndisj : ¬ Disjoint S T := fun h => hdisj' (h.mono_left (Finset.erase_subset m S))
          rw [ite_eq_right hdisj', ite_eq_right hndisj]
          funext U; simp [leftWedge]
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        have h0 : colsList Q ∅ = [] := by simp [colsList]
        rw [h0, listWedge, extWedge_extOne_left]
        simp [mergeSign_empty_left]
  exact hgen S.card S rfl

lemma extMap_extWedge {Q : Matrix (Fin n) (Fin n) ℂ} (_hQ : Q * Qᴴ = 1)
    (ω η : Finset (Fin n) → ℂ) :
    extMap Q (extWedge ω η) = extWedge (extMap Q ω) (extMap Q η) := by
  have h1 : extWedge (extMap Q ω) (extMap Q η) =
      fun U => ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        ω S * η T * extWedge (listWedge (colsList Q S)) (listWedge (colsList Q T)) U := by
    funext U; unfold extWedge extMap
    have hexp : ∀ A ∈ U.powerset,
        mergeSign A (U \ A) * (∑ S, ω S * listWedge (colsList Q S) A) *
          (∑ T, η T * listWedge (colsList Q T) (U \ A)) =
        ∑ S, ∑ T, ω S * η T *
          (mergeSign A (U \ A) * listWedge (colsList Q S) A *
            listWedge (colsList Q T) (U \ A)) := by
      intro A _
      have h1 : mergeSign A (U \ A) * (∑ S : Finset (Fin n), ω S * listWedge (colsList Q S) A) =
          ∑ S : Finset (Fin n), mergeSign A (U \ A) * (ω S * listWedge (colsList Q S) A) :=
        Finset.mul_sum _ _ _
      rw [h1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ => by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => (Finset.mul_sum _ _ _).symm
  rw [h1]
  funext U
  simp_rw [extWedge_listWedge_colsList Q]
  unfold extMap extWedge
  have hR : ∑ W : Finset (Fin n),
      (∑ S ∈ W.powerset, mergeSign S (W \ S) * ω S * η (W \ S)) * listWedge (colsList Q W) U =
      ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        if Disjoint S T then
          ω S * η T * (mergeSign S T * listWedge (colsList Q (S ∪ T)) U) else 0 := by
    have hsplit : ∀ W : Finset (Fin n),
        (∑ S ∈ W.powerset, mergeSign S (W \ S) * ω S * η (W \ S)) * listWedge (colsList Q W) U =
        ∑ S : Finset (Fin n), if S ⊆ W then
          ω S * η (W \ S) * (mergeSign S (W \ S) * listWedge (colsList Q W) U) else 0 := by
      intro W; rw [Finset.sum_mul, ← Finset.sum_filter]
      have hf : Finset.univ.filter (fun S : Finset (Fin n) => S ⊆ W) = W.powerset := by
        ext S; simp
      rw [hf]; refine Finset.sum_congr rfl fun S _ => by ring
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun W => W \ S) (fun T => S ∪ T) ?_ ?_ ?_ ?_ ?_
    · intro W _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_sdiff⟩
    · intro T hT; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩
    · intro W hW; exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hW).2
    · intro T hT; exact Finset.union_sdiff_cancel_left (Finset.mem_filter.mp hT).2
    · intro W hW; rw [Finset.union_sdiff_of_subset (Finset.mem_filter.mp hW).2]
  rw [hR]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => by
    by_cases h : Disjoint S T <;> simp [h]

end ExteriorAlgebra


end DPPAndSharpness

end
end

end Papers.marcus_de_oliveira_3eig_povm
