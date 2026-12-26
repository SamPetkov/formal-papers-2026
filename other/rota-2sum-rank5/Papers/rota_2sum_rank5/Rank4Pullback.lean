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

public import Papers.rota_2sum_rank5.CorollariesB2

/-!
# Finite Rank-4 CNF-UNSAT Interfaces and `Matroid.comap` Pullback Bridge

Section 1 of `Rank4PinnedAndRank5`: explicit `Rank4LratBundle` specification
(zero custom axioms) and universal `Matroid.comap` pullback proofs.
-/

namespace Papers.rota_2sum_rank5

@[expose] public section

open Set Matroid
open scoped BigOperators

namespace Rota2Sum

/-! ### Section 1: Exact Finite Rank-4 CNF-UNSAT Interfaces & `Matroid.comap` Pullback Bridge -/

section Rank4Pullback

variable {α : Type*}

/-- Three elements `a, b, c` form an independent 3-element set. -/
def Indep3 (M : Matroid α) (a b c : α) : Prop :=
  M.Indep {a, b, c} ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

lemma isBase_rank4_exists {M : Matroid α} {B : Set α} (hM : M.eRank = 4) (hB : M.IsBase B) :
    ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ B = {a, b, c, d} := by
  have hc : B.encard = 4 := hB.encard_eq_eRank.trans hM
  have hne : B.Nonempty := Set.encard_pos.mp (by rw [hc]; exact (by decide : (0 : ℕ∞) < 4))
  obtain ⟨a, ha⟩ := hne
  have hc1 : (B \ {a}).encard = 3 := by
    have h1 := Set.encard_insert_of_notMem (a := a) (s := B \ {a}) (by simp)
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem ha, hc] at h1
    cases h : (B \ {a}).encard with
    | top => rw [h] at h1; simp at h1
    | coe k =>
      rw [h] at h1
      have : k + 1 = 4 := by exact_mod_cast h1.symm
      have : k = 3 := by omega
      subst this; rfl
  obtain ⟨b, c, d, hbc, hbd, hcd, hdiff⟩ := Set.encard_eq_three.mp hc1
  have hab : a ≠ b := fun h => by
    have : b ∈ B \ {a} := by rw [hdiff]; simp
    exact this.2 h.symm
  have hac : a ≠ c := fun h => by
    have : c ∈ B \ {a} := by rw [hdiff]; simp
    exact this.2 h.symm
  have had : a ≠ d := fun h => by
    have : d ∈ B \ {a} := by rw [hdiff]; simp
    exact this.2 h.symm
  refine ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, ?_⟩
  rw [← Set.insert_eq_of_mem ha, ← Set.insert_sdiff_singleton, hdiff]

lemma range_fin4_eq (g : Fin 4 → α) :
    Set.range g = {g 0, g 1, g 2, g 3} := by
  ext x; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨d, rfl⟩; fin_cases d <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

lemma range_diag4 {k : ℕ} (hk : 0 < k) (f : Fin k → Fin 4 → α) (j : Fin k) :
    Set.range (fun d : Fin 4 => f ⟨(j.val + d.val) % k, Nat.mod_lt _ hk⟩ d) =
    {f ⟨(j.val + 0) % k, Nat.mod_lt _ hk⟩ 0,
     f ⟨(j.val + 1) % k, Nat.mod_lt _ hk⟩ 1,
     f ⟨(j.val + 2) % k, Nat.mod_lt _ hk⟩ 2,
     f ⟨(j.val + 3) % k, Nat.mod_lt _ hk⟩ 3} := by
  rw [range_fin4_eq]; rfl

lemma quad_union22 (a b c d : α) : ({a, b, c, d} : Set α) = {a, b} ∪ {c, d} := by
  ext t; simp only [mem_union, mem_insert_iff, mem_singleton_iff]; tauto

lemma quad_union31 (a b c d : α) : ({a, b, c, d} : Set α) = {a, b, c} ∪ {d} := by
  ext t; simp only [mem_union, mem_insert_iff, mem_singleton_iff]; tauto

lemma quad_union13 (a b c d : α) : ({a, b, c, d} : Set α) = {a} ∪ {b, c, d} := by
  ext t; simp only [mem_union, mem_insert_iff, mem_singleton_iff]

lemma quad_swap34 (a b c d : α) : ({a, b, c, d} : Set α) = {a, b, d, c} := by
  ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto

lemma quad_perm_1342 (a b c d : α) : ({a, b, c, d} : Set α) = {a, c, d, b} := by
  ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto

lemma quad_perm_2341 (a b c d : α) : ({a, b, c, d} : Set α) = {b, c, d, a} := by
  ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto

private lemma quad_perm_1432 (a b c d : α) : ({a, b, c, d} : Set α) = {a, d, c, b} := by
  ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto

private lemma quad_perm_1243 (a b c d : α) : ({a, b, c, d} : Set α) = {a, b, d, c} := by
  ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto

private lemma quad_perm_1423 (a b c d : α) : ({a, b, c, d} : Set α) = {a, d, b, c} := by
  ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto

private lemma quad_perm_1324 (a b c d : α) : ({a, b, c, d} : Set α) = {a, c, b, d} := by
  ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto

/-- Exact finite loopless rank-4 matroid axiom system on `Fin N`, matching
`build_loopless_rank4_axioms(N)` in `anc/verify_rota_2sum_all.py` clause-for-clause. -/
structure LooplessRank4Axioms (N : ℕ)
    (I2 : Fin N → Fin N → Prop)
    (I3 : Fin N → Fin N → Fin N → Prop)
    (I4 : Fin N → Fin N → Fin N → Fin N → Prop) : Prop where
  sym2 : ∀ a b, I2 a b → I2 b a
  ne2 : ∀ a b, I2 a b → a ≠ b
  sym3_12 : ∀ a b c, I3 a b c → I3 b a c
  sym3_23 : ∀ a b c, I3 a b c → I3 a c b
  sym4_12 : ∀ a b c d, I4 a b c d → I4 b a c d
  sym4_23 : ∀ a b c d, I4 a b c d → I4 a c b d
  sym4_34 : ∀ a b c d, I4 a b c d → I4 a b d c
  hered43 : ∀ a b c d, I4 a b c d → I3 a b c
  hered32 : ∀ a b c, I3 a b c → I2 a b
  aug12 : ∀ a b c : Fin N, a ≠ b → a ≠ c → b ≠ c → I2 b c → I2 a b ∨ I2 a c
  aug23 : ∀ f c d e : Fin N,
    f ≠ c → f ≠ d → f ≠ e → c ≠ d → c ≠ e → d ≠ e →
    I2 f c → I3 f d e → I3 f c d ∨ I3 f c e
  aug34 : ∀ f0 f1 c d e : Fin N,
    f0 ≠ f1 → f0 ≠ c → f0 ≠ d → f0 ≠ e →
    f1 ≠ c → f1 ≠ d → f1 ≠ e → c ≠ d → c ≠ e → d ≠ e →
    I3 f0 f1 c → I4 f0 f1 d e → I4 f0 f1 c d ∨ I4 f0 f1 c e

/-- Comap independence predicates on `Fin N` pulled back from ANY matroid `M : Matroid α`. -/
def comapI2 (M : Matroid α) {N : ℕ} (φ : Fin N → α) (a b : Fin N) : Prop :=
  (M.comap φ).Indep {a, b} ∧ a ≠ b

/-- Comap 3-element independence predicate on `Fin N` pulled back from `M : Matroid α`. -/
def comapI3 (M : Matroid α) {N : ℕ} (φ : Fin N → α) (a b c : Fin N) : Prop :=
  (M.comap φ).Indep {a, b, c} ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

/-- Comap 4-element independence predicate on `Fin N` pulled back from `M : Matroid α`. -/
def comapI4 (M : Matroid α) {N : ℕ} (φ : Fin N → α) (a b c d : Fin N) : Prop :=
  (M.comap φ).Indep {a, b, c, d} ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

private lemma encard3_of_ne {β : Type*} {a b c : β} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Set β).encard = 3 := by
  rw [Set.encard_insert_of_notMem (by simp [hab, hac]), Set.encard_pair hbc]; norm_num

private lemma encard4_of_ne {β : Type*} {a b c d : β}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Set β).encard = 4 := by
  rw [Set.encard_insert_of_notMem (by simp [hab, hac, had]),
      Set.encard_insert_of_notMem (by simp [hbc, hbd]), Set.encard_pair hcd]; norm_num

/-- **Universal Pullback Theorem (`Matroid.comap`):**
For ANY matroid `M : Matroid α` (finite or infinite, simple or non-simple, non-representable)
and ANY map `φ : Fin N → α` hitting only non-loops of `M`, the pullback predicates
`comapI2, comapI3, comapI4` satisfy ALL loopless rank-4 matroid axioms `LooplessRank4Axioms N`! -/
theorem comap_satisfies_looplessRank4Axioms (M : Matroid α) {N : ℕ} (φ : Fin N → α)
    (hnl : ∀ i : Fin N, M.Indep {φ i}) :
    LooplessRank4Axioms N (comapI2 M φ) (comapI3 M φ) (comapI4 M φ) where
  sym2 := fun a b ⟨h, hne⟩ => ⟨by rwa [pair_comm], hne.symm⟩
  ne2 := fun _ _ h => h.2
  sym3_12 := fun a b c ⟨h, h1, h2, h3⟩ =>
    ⟨by rwa [show ({b, a, c} : Set (Fin N)) = {a, b, c} by ext x; simp; tauto], h1.symm, h3, h2⟩
  sym3_23 := fun a b c ⟨h, h1, h2, h3⟩ =>
    ⟨by rwa [show ({a, c, b} : Set (Fin N)) = {a, b, c} by ext x; simp; tauto], h2, h1, h3.symm⟩
  sym4_12 := fun a b c d ⟨h, h1, h2, h3, h4, h5, h6⟩ =>
    ⟨by rwa [show ({b, a, c, d} : Set (Fin N)) = {a, b, c, d} by ext x; simp; tauto],
      h1.symm, h4, h5, h2, h3, h6⟩
  sym4_23 := fun a b c d ⟨h, h1, h2, h3, h4, h5, h6⟩ =>
    ⟨by rwa [show ({a, c, b, d} : Set (Fin N)) = {a, b, c, d} by ext x; simp; tauto],
      h2, h1, h3, h4.symm, h6, h5⟩
  sym4_34 := fun a b c d ⟨h, h1, h2, h3, h4, h5, h6⟩ =>
    ⟨by rwa [show ({a, b, d, c} : Set (Fin N)) = {a, b, c, d} by ext x; simp; tauto],
      h1, h3, h2, h5, h4, h6.symm⟩
  hered43 := fun a b c d ⟨h, h1, h2, _, h4, _, _⟩ =>
    ⟨h.subset (by intro x hx; simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢; tauto),
      h1, h2, h4⟩
  hered32 := fun a b c ⟨h, h1, _, _⟩ =>
    ⟨h.subset (by intro x hx; simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢; tauto), h1⟩
  aug12 := fun a b c hab hac hbc ⟨hbcI, _⟩ => by
    have haI : (M.comap φ).Indep {a} := by
      rw [Matroid.comap_indep_iff, Set.image_singleton]
      exact ⟨hnl a, Set.injOn_singleton _ _⟩
    have hlt : ({a} : Set (Fin N)).encard < ({b, c} : Set (Fin N)).encard := by
      rw [Set.encard_singleton, Set.encard_pair hbc]; exact (by decide : (1 : ℕ∞) < 2)
    obtain ⟨e, he, haug⟩ := haI.exists_insert_of_encard_lt hbcI hlt
    rcases he.1 with rfl | rfl
    · left; refine ⟨?_, hab⟩
      rwa [show ({a, e} : Set (Fin N)) = insert e {a} by ext x; simp; tauto]
    · right; refine ⟨?_, hac⟩
      rwa [show ({a, e} : Set (Fin N)) = insert e {a} by ext x; simp; tauto]
  aug23 := fun f c d e hfc hfd hfe hcd hce hde ⟨hfcI, _⟩ ⟨hfdeI, _⟩ => by
    have hlt : ({f, c} : Set (Fin N)).encard < ({f, d, e} : Set (Fin N)).encard := by
      rw [Set.encard_pair hfc, encard3_of_ne hfd hfe hde]; exact (by decide : (2 : ℕ∞) < 3)
    obtain ⟨x, hx, haug⟩ := hfcI.exists_insert_of_encard_lt hfdeI hlt
    have hx_not_f : x ≠ f := fun h => hx.2 (by simp [h])
    rcases hx.1 with rfl | rfl | rfl
    · exact absurd rfl hx_not_f
    · left; refine ⟨?_, hfc, hfd, hcd⟩
      rwa [show ({f, c, x} : Set (Fin N)) = insert x {f, c} by ext z; simp; tauto]
    · right; refine ⟨?_, hfc, hfe, hce⟩
      rwa [show ({f, c, x} : Set (Fin N)) = insert x {f, c} by ext z; simp; tauto]
  aug34 := fun f0 f1 c d e h01 h0c h0d h0e h1c h1d h1e hcd hce hde ⟨h3I, _⟩ ⟨h4I, _⟩ => by
    have hlt : ({f0, f1, c} : Set (Fin N)).encard < ({f0, f1, d, e} : Set (Fin N)).encard := by
      rw [encard3_of_ne h01 h0c h1c, encard4_of_ne h01 h0d h0e h1d h1e hde]
      exact (by decide : (3 : ℕ∞) < 4)
    obtain ⟨x, hx, haug⟩ := h3I.exists_insert_of_encard_lt h4I hlt
    have hx_not_0 : x ≠ f0 := fun h => hx.2 (by simp [h])
    have hx_not_1 : x ≠ f1 := fun h => hx.2 (by simp [h])
    rcases hx.1 with rfl | rfl | rfl | rfl
    · exact absurd rfl hx_not_0
    · exact absurd rfl hx_not_1
    · left; refine ⟨?_, h01, h0c, h0d, h1c, h1d, hcd⟩
      rwa [show ({f0, f1, c, x} : Set (Fin N)) = insert x {f0, f1, c} by ext z; simp; tauto]
    · right; refine ⟨?_, h01, h0c, h0e, h1c, h1e, hce⟩
      rwa [show ({f0, f1, c, x} : Set (Fin N)) = insert x {f0, f1, c} by ext z; simp; tauto]

lemma comapI2_of_indep2 {M : Matroid α} {N : ℕ} (φ : Fin N → α) {a b : Fin N}
    (hab : a ≠ b) (h : Indep2 M (φ a) (φ b)) : comapI2 M φ a b := by
  refine ⟨?_, hab⟩
  rw [Matroid.comap_indep_iff]
  have himg : φ '' ({a, b} : Set (Fin N)) = {φ a, φ b} := by
    simp only [Set.image_insert_eq, Set.image_singleton]
  rw [himg]
  refine ⟨h.1, ?_⟩
  apply Set.Finite.injOn_of_encard_image_eq (Set.toFinite _)
  rw [himg, Set.encard_pair h.2, Set.encard_pair hab]

lemma comapI3_of_indep3 {M : Matroid α} {N : ℕ} (φ : Fin N → α) {a b c : Fin N}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h : Indep3 M (φ a) (φ b) (φ c)) :
    comapI3 M φ a b c := by
  refine ⟨?_, hab, hac, hbc⟩
  rw [Matroid.comap_indep_iff]
  have himg : φ '' ({a, b, c} : Set (Fin N)) = {φ a, φ b, φ c} := by
    simp only [Set.image_insert_eq, Set.image_singleton]
  rw [himg]
  refine ⟨h.1, ?_⟩
  apply Set.Finite.injOn_of_encard_image_eq (Set.toFinite _)
  rw [himg, encard3_of_ne h.2.1 h.2.2.1 h.2.2.2, encard3_of_ne hab hac hbc]

lemma comapI4_of_isBase {M : Matroid α} (hM : M.eRank = 4) {N : ℕ} (φ : Fin N → α)
    {a b c d : Fin N} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hB : M.IsBase {φ a, φ b, φ c, φ d}) : comapI4 M φ a b c d := by
  refine ⟨?_, hab, hac, had, hbc, hbd, hcd⟩
  rw [Matroid.comap_indep_iff]
  have himg : φ '' ({a, b, c, d} : Set (Fin N)) = {φ a, φ b, φ c, φ d} := by
    simp only [Set.image_insert_eq, Set.image_singleton]
  rw [himg]
  refine ⟨hB.indep, ?_⟩
  apply Set.Finite.injOn_of_encard_image_eq (Set.toFinite _)
  rw [himg, hB.encard_eq_eRank, hM, encard4_of_ne hab hac had hbc hbd hcd]

lemma isBase_of_comapI4 {M : Matroid α} (hM : M.eRank = 4) {N : ℕ} (φ : Fin N → α)
    {a b c d : Fin N} (h : comapI4 M φ a b c d) : M.IsBase {φ a, φ b, φ c, φ d} := by
  rcases h with ⟨hI, hab, hac, had, hbc, hbd, hcd⟩
  rw [Matroid.comap_indep_iff] at hI
  have himg : φ '' ({a, b, c, d} : Set (Fin N)) = {φ a, φ b, φ c, φ d} := by
    simp only [Set.image_insert_eq, Set.image_singleton]
  rw [himg] at hI
  rw [isBase_iff_indep_encard_eq hM]
  refine ⟨hI.1, ?_⟩
  rw [← himg, hI.2.encard_image, encard4_of_ne hab hac had hbc hbd hcd]; rfl

/-! #### Exact Finite CNF-UNSAT Predicates (Matching Pure-RUP LRAT Certificates) -/

/-- **Certificate P1 (`P1_14el_24swap`, 14 elements, 2,328 pure-RUP LRAT lemmas, 0 RAT):**
Exact finite statement matching `build_P1_cnf()` in `anc/verify_rota_2sum_all.py`. -/
def P114el24swapUnsat : Prop :=
  ∀ (I2 : Fin 14 → Fin 14 → Prop)
    (I3 : Fin 14 → Fin 14 → Fin 14 → Prop)
    (I4 : Fin 14 → Fin 14 → Fin 14 → Fin 14 → Prop),
    LooplessRank4Axioms 14 I2 I3 I4 →
    I4 0 1 3 6 → I4 0 2 5 8 → I4 0 4 7 9 → I4 10 11 12 13 → I4 0 4 5 6 →
    I3 0 2 3 → I3 0 7 8 →
    ∃ (u1 u2 v1 v2 v3 q2 q3 x0 x1 x2 x3 : Fin 14),
      ({u1, u2} : Set (Fin 14)) = {2, 3} ∧
      ({v1, v2, v3} : Set (Fin 14)) = {4, 5, 6} ∧
      ({q2, q3} : Set (Fin 14)) = {7, 8} ∧
      ({x0, x1, x2, x3} : Set (Fin 14)) = {10, 11, 12, 13} ∧
      I4 0 1 u2 x3 ∧ I4 0 u1 v3 x2 ∧ I4 0 v2 q3 x1 ∧ I4 x0 v1 q2 9

/-- **Certificate P3 (`P3_11el_k3m2`, 11 elements, 14,501 pure-RUP LRAT lemmas, 0 RAT):**
Exact finite statement matching `build_P3_cnf()` in `anc/verify_rota_2sum_all.py`. -/
def P311elK3m2Unsat : Prop :=
  ∀ (I2 : Fin 11 → Fin 11 → Prop)
    (I3 : Fin 11 → Fin 11 → Fin 11 → Prop)
    (I4 : Fin 11 → Fin 11 → Fin 11 → Fin 11 → Prop),
    LooplessRank4Axioms 11 I2 I3 I4 →
    I4 0 1 2 3 → I4 0 4 5 6 → I4 7 8 9 10 →
    ∃ (a1 a2 a3 b1 b2 b3 c0 c1 c2 c3 : Fin 11),
      ({a1, a2, a3} : Set (Fin 11)) = {1, 2, 3} ∧
      ({b1, b2, b3} : Set (Fin 11)) = {4, 5, 6} ∧
      ({c0, c1, c2, c3} : Set (Fin 11)) = {7, 8, 9, 10} ∧
      I4 0 b1 c2 a3 ∧ I4 0 c1 a2 b3 ∧ I4 c0 a1 b2 c3

/-- **Certificate P2 (`P2_15el_72R_p`, 15 elements, 45,738 pure-RUP LRAT lemmas, 0 RAT):**
Exact finite statement matching `build_P2_cnf()` in `anc/verify_rota_2sum_all.py`.
Crucially omits `I2 0 10`, so `a₃ = f(2, 3) ∥ p` at `m = 2` is handled without any
simplicity restriction! -/
def P215el72RpUnsat : Prop :=
  ∀ (I2 : Fin 15 → Fin 15 → Prop)
    (I3 : Fin 15 → Fin 15 → Fin 15 → Prop)
    (I4 : Fin 15 → Fin 15 → Fin 15 → Fin 15 → Prop),
    LooplessRank4Axioms 15 I2 I3 I4 →
    I4 0 1 4 7 → I4 0 3 6 9 → I4 2 5 8 10 → I4 11 12 13 14 → I4 0 5 6 7 →
    I3 2 3 4 → I3 0 8 9 →
    ∃ (u0 u1 u2 v1 v2 v3 q2 q3 x0 x1 x2 x3 : Fin 15),
      ({u0, u1, u2} : Set (Fin 15)) = {2, 3, 4} ∧
      ({v1, v2, v3} : Set (Fin 15)) = {5, 6, 7} ∧
      ({q2, q3} : Set (Fin 15)) = {8, 9} ∧
      ({x0, x1, x2, x3} : Set (Fin 15)) = {11, 12, 13, 14} ∧
      I4 0 1 u2 x3 ∧ I4 0 u1 v3 x2 ∧ I4 u0 v2 q3 x1 ∧ I4 x0 v1 q2 10

/-- **Companion Direct-Sum Certificate (`Insertion144_16el`, 16 elements,
27,818 pure-RUP LRAT lemmas, 0 RAT):** -/
def Insertion14416elUnsat : Prop :=
  ∀ (I2 : Fin 16 → Fin 16 → Prop)
    (I3 : Fin 16 → Fin 16 → Fin 16 → Prop)
    (I4 : Fin 16 → Fin 16 → Fin 16 → Fin 16 → Prop),
    LooplessRank4Axioms 16 I2 I3 I4 →
    I4 0 2 5 8 → I4 1 4 7 10 → I4 3 6 9 11 → I4 12 13 14 15 →
    I2 1 2 → I3 3 4 5 → I3 6 7 8 → I2 9 10 →
    ∃ (m0 m1 u0 u1 u2 v0 v1 v2 q0 q1 p0 p1 p2 p3 : Fin 16),
      ({m0, m1} : Set (Fin 16)) = {1, 2} ∧
      ({u0, u1, u2} : Set (Fin 16)) = {3, 4, 5} ∧
      ({v0, v1, v2} : Set (Fin 16)) = {6, 7, 8} ∧
      ({q0, q1} : Set (Fin 16)) = {9, 10} ∧
      ({p0, p1, p2, p3} : Set (Fin 16)) = {12, 13, 14, 15} ∧
      I4 0 m1 u2 p3 ∧ I4 m0 u1 v2 p2 ∧ I4 u0 v1 q1 p1 ∧ I4 v0 q0 11 p0

/-- **Companion Direct-Sum Kernel-Verified Certificate (`Cyclic3_12el`, 12 elements,
780-lemma kernel refutation):** -/
def Cyclic312elUnsat : Prop :=
  ∀ (I2 : Fin 12 → Fin 12 → Prop)
    (I3 : Fin 12 → Fin 12 → Fin 12 → Prop)
    (I4 : Fin 12 → Fin 12 → Fin 12 → Fin 12 → Prop),
    LooplessRank4Axioms 12 I2 I3 I4 →
    I4 0 1 2 3 → I4 4 5 6 7 → I4 8 9 10 11 →
    ∃ (p0 a0 b0 q0 p1 a1 b1 q1 p2 a2 b2 q2 : Fin 12),
      ({p0, a0, b0, q0} : Set (Fin 12)) = {0, 1, 2, 3} ∧
      ({p1, a1, b1, q1} : Set (Fin 12)) = {4, 5, 6, 7} ∧
      ({p2, a2, b2, q2} : Set (Fin 12)) = {8, 9, 10, 11} ∧
      I4 p0 q0 a1 b2 ∧ I4 p1 q1 a2 b0 ∧ I4 p2 q2 a0 b1

/-- Clean `Prop`-typed bundle of the 5 finite rank-4 LRAT/kernel-verified refutations
(ZERO custom axioms!). -/
structure Rank4LratBundle : Prop where
  hP1 : P114el24swapUnsat
  hP2 : P215el72RpUnsat
  hP3 : P311elK3m2Unsat
  hIns : Insertion14416elUnsat
  hC3 : Cyclic312elUnsat

/-! #### Matroid-Level Predicates & Formal Pullback Proofs -/

/-- Matroid-level P1 pinned 24-swap insertion predicate for a rank-4 matroid `M`. -/
def Rank4P1Pinned24Swap (M : Matroid α) : Prop :=
  ∀ (p a1 u1 u2 v1 v2 v3 q2 q3 a9 : α) (B : Set α),
    M.IsBase {p, a1, u2, v3} →
    M.IsBase {p, u1, v2, q3} →
    M.IsBase {p, v1, q2, a9} →
    M.IsBase B →
    M.IsBase {p, v1, v2, v3} →
    Indep3 M p u1 u2 →
    Indep3 M p q2 q3 →
    ∃ (u1' u2' v1' v2' v3' q2' q3' x0 x1 x2 x3 : α),
      ({u1', u2'} : Set α) = {u1, u2} ∧
      ({v1', v2', v3'} : Set α) = {v1, v2, v3} ∧
      ({q2', q3'} : Set α) = {q2, q3} ∧
      ({x0, x1, x2, x3} : Set α) = B ∧
      M.IsBase {p, a1, u2', x3} ∧
      M.IsBase {p, u1', v3', x2} ∧
      M.IsBase {p, v2', q3', x1} ∧
      M.IsBase {x0, v1', q2', a9}

/-- Matroid-level P3 base-case predicate (`k = 3, m = 2`) for a rank-4 matroid `M`. -/
def Rank4P3BaseK3M2 (M : Matroid α) : Prop :=
  ∀ (p : α) (B0 B1 B2 : Set α),
    M.IsBase B0 → M.IsBase B1 → M.IsBase B2 → p ∈ B0 → p ∈ B1 →
    ∃ (a1 a2 a3 b1 b2 b3 c0 c1 c2 c3 : α),
      ({p, a1, a2, a3} : Set α) = B0 ∧
      ({p, b1, b2, b3} : Set α) = B1 ∧
      ({c0, c1, c2, c3} : Set α) = B2 ∧
      M.IsBase {p, b1, c2, a3} ∧
      M.IsBase {p, c1, a2, b3} ∧
      M.IsBase {c0, a1, b2, c3}

/-- Matroid-level P2 pinned 72-swap insertion predicate for a rank-4 matroid `M`. -/
def Rank4P2Pinned72Swap (M : Matroid α) : Prop :=
  ∀ (p a1 u0 u1 u2 v1 v2 v3 q2 q3 a10 : α) (B : Set α),
    M.IsBase {p, a1, u2, v3} →
    M.IsBase {p, u1, v2, q3} →
    M.IsBase {u0, v1, q2, a10} →
    M.IsBase B →
    M.IsBase {p, v1, v2, v3} →
    Indep3 M u0 u1 u2 →
    Indep3 M p q2 q3 →
    ∃ (u0' u1' u2' v1' v2' v3' q2' q3' x0 x1 x2 x3 : α),
      ({u0', u1', u2'} : Set α) = {u0, u1, u2} ∧
      ({v1', v2', v3'} : Set α) = {v1, v2, v3} ∧
      ({q2', q3'} : Set α) = {q2, q3} ∧
      ({x0, x1, x2, x3} : Set α) = B ∧
      M.IsBase {p, a1, u2', x3} ∧
      M.IsBase {p, u1', v3', x2} ∧
      M.IsBase {u0', v2', q3', x1} ∧
      M.IsBase {x0, v1', q2', a10}

/-- Matroid-level unpinned basis-insertion predicate for a rank-4 matroid `M`. -/
def Rank4BasisInsertion (M : Matroid α) : Prop :=
  ∀ (dm2 m0 m1 u0 u1 u2 v0 v1 v2 q0 q1 a3 : α) (B : Set α),
    M.IsBase {dm2, m1, u2, v2} →
    M.IsBase {m0, u1, v1, q1} →
    M.IsBase {u0, v0, q0, a3} →
    M.IsBase B →
    Indep2 M m0 m1 →
    Indep3 M u0 u1 u2 →
    Indep3 M v0 v1 v2 →
    Indep2 M q0 q1 →
    ∃ (m0' m1' u0' u1' u2' v0' v1' v2' q0' q1' p0 p1 p2 p3 : α),
      ({m0', m1'} : Set α) = {m0, m1} ∧
      ({u0', u1', u2'} : Set α) = {u0, u1, u2} ∧
      ({v0', v1', v2'} : Set α) = {v0, v1, v2} ∧
      ({q0', q1'} : Set α) = {q0, q1} ∧
      ({p0, p1, p2, p3} : Set α) = B ∧
      M.IsBase {dm2, m1', u2', p3} ∧
      M.IsBase {m0', u1', v2', p2} ∧
      M.IsBase {u0', v1', q1', p1} ∧
      M.IsBase {v0', q0', a3, p0}

private lemma image_pair {β γ : Type*} (φ : β → γ) (a b : β) :
    φ '' ({a, b} : Set β) = {φ a, φ b} := by simp only [Set.image_insert_eq, Set.image_singleton]

private lemma image_triple {β γ : Type*} (φ : β → γ) (a b c : β) :
    φ '' ({a, b, c} : Set β) = {φ a, φ b, φ c} := by
  simp only [Set.image_insert_eq, Set.image_singleton]

private lemma image_quad {β γ : Type*} (φ : β → γ) (a b c d : β) :
    φ '' ({a, b, c, d} : Set β) = {φ a, φ b, φ c, φ d} := by
  simp only [Set.image_insert_eq, Set.image_singleton]

/-- Pullback of `P114el24swapUnsat` to ANY rank-4 matroid `M`. -/
theorem rank4_p1_of_unsat (hP1 : P114el24swapUnsat) {M : Matroid α} (hM : M.eRank = 4) :
    Rank4P1Pinned24Swap M := by
  intro p a1 u1 u2 v1 v2 v3 q2 q3 a9 B hD1 hD2 hD3 hB hB0 hu hq
  obtain ⟨b0, b1, b2, b3, _, _, _, _, _, _, hBeq⟩ := isBase_rank4_exists hM hB
  have hB' : M.IsBase {b0, b1, b2, b3} := hBeq ▸ hB
  let φ : Fin 14 → α := fun i =>
    match i.val with
    | 0 => p | 1 => a1 | 2 => u1 | 3 => u2
    | 4 => v1 | 5 => v2 | 6 => v3 | 7 => q2 | 8 => q3 | 9 => a9
    | 10 => b0 | 11 => b1 | 12 => b2 | _ => b3
  have hnl : ∀ i : Fin 14, M.Indep {φ i} := fun i => by
    fin_cases i
    · exact indep_singleton_of_isBase_mem hD1 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD1 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD2 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD1 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB0 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB0 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB0 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD3 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD2 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD3 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB' (by simp [φ])
  have hax := comap_satisfies_looplessRank4Axioms M φ hnl
  obtain ⟨u1', u2', v1', v2', v3', q2', q3', x0, x1, x2, x3,
    hu_eq, hv_eq, hq_eq, hx_eq, hN1, hN2, hN3, hN4⟩ :=
    hP1 (comapI2 M φ) (comapI3 M φ) (comapI4 M φ) hax
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hD1)
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hD2)
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hD3)
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hB')
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hB0)
      (comapI3_of_indep3 φ (by decide) (by decide) (by decide) hu)
      (comapI3_of_indep3 φ (by decide) (by decide) (by decide) hq)
  refine ⟨φ u1', φ u2', φ v1', φ v2', φ v3', φ q2', φ q3', φ x0, φ x1, φ x2, φ x3, ?_, ?_, ?_, ?_,
    isBase_of_comapI4 hM φ hN1, isBase_of_comapI4 hM φ hN2,
    isBase_of_comapI4 hM φ hN3, isBase_of_comapI4 hM φ hN4⟩
  · rw [← image_pair φ, hu_eq, image_pair]; rfl
  · rw [← image_triple φ, hv_eq, image_triple]; rfl
  · rw [← image_pair φ, hq_eq, image_pair]; rfl
  · rw [← image_quad φ, hx_eq, image_quad]; exact hBeq.symm

/-- Pullback of `P311elK3m2Unsat` to ANY rank-4 matroid `M`. -/
theorem rank4_p3_of_unsat (hP3 : P311elK3m2Unsat) {M : Matroid α} (hM : M.eRank = 4) :
    Rank4P3BaseK3M2 M := by
  intro p B0 B1 B2 hB0 hB1 hB2 hp0 hp1
  have hsplit : ∀ B, M.IsBase B → p ∈ B → ∃ a1 a2 a3, B = {p, a1, a2, a3} := by
    intro B hB hp
    have hc : (B \ {p}).encard = 3 := by
      have h1 := Set.encard_insert_of_notMem (a := p) (s := B \ {p}) (by simp)
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hp, hB.encard_eq_eRank, hM] at h1
      cases h : (B \ {p}).encard with
      | top => rw [h] at h1; simp at h1
      | coe k =>
        rw [h] at h1
        have : k + 1 = 4 := by exact_mod_cast h1.symm
        have : k = 3 := by omega
        subst this; rfl
    obtain ⟨a1, a2, a3, _, _, _, hdiff⟩ := Set.encard_eq_three.mp hc
    exact ⟨a1, a2, a3, by rw [← Set.insert_eq_of_mem hp, ← Set.insert_sdiff_singleton, hdiff]⟩
  obtain ⟨a1, a2, a3, hB0eq⟩ := hsplit B0 hB0 hp0
  obtain ⟨b1, b2, b3, hB1eq⟩ := hsplit B1 hB1 hp1
  obtain ⟨c0, c1, c2, c3, _, _, _, _, _, _, hB2eq⟩ := isBase_rank4_exists hM hB2
  have hB0' : M.IsBase {p, a1, a2, a3} := hB0eq ▸ hB0
  have hB1' : M.IsBase {p, b1, b2, b3} := hB1eq ▸ hB1
  have hB2' : M.IsBase {c0, c1, c2, c3} := hB2eq ▸ hB2
  let φ : Fin 11 → α := fun i =>
    match i.val with
    | 0 => p | 1 => a1 | 2 => a2 | 3 => a3
    | 4 => b1 | 5 => b2 | 6 => b3
    | 7 => c0 | 8 => c1 | 9 => c2 | _ => c3
  have hnl : ∀ i : Fin 11, M.Indep {φ i} := fun i => by
    fin_cases i
    · exact indep_singleton_of_isBase_mem hB0' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB0' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB0' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB0' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB1' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB1' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB1' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB2' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB2' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB2' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB2' (by simp [φ])
  have hax := comap_satisfies_looplessRank4Axioms M φ hnl
  obtain ⟨a1', a2', a3', b1', b2', b3', c0', c1', c2', c3', ha_eq, hb_eq, hc_eq, hN0, hN1, hN2⟩ :=
    hP3 (comapI2 M φ) (comapI3 M φ) (comapI4 M φ) hax
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hB0')
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hB1')
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hB2')
  refine ⟨φ a1', φ a2', φ a3', φ b1', φ b2', φ b3', φ c0', φ c1', φ c2', φ c3', ?_, ?_, ?_,
    isBase_of_comapI4 hM φ hN0, isBase_of_comapI4 hM φ hN1, isBase_of_comapI4 hM φ hN2⟩
  · rw [quad_union13, ← image_triple φ, ha_eq, image_triple, ← quad_union13]; exact hB0eq.symm
  · rw [quad_union13, ← image_triple φ, hb_eq, image_triple, ← quad_union13]; exact hB1eq.symm
  · rw [← image_quad φ, hc_eq, image_quad]; exact hB2eq.symm

/-- Pullback of `P215el72RpUnsat` to ANY rank-4 matroid `M` (explicitly allowing `a10 ∥ p`!). -/
theorem rank4_p2_of_unsat (hP2 : P215el72RpUnsat) {M : Matroid α} (hM : M.eRank = 4) :
    Rank4P2Pinned72Swap M := by
  intro p a1 u0 u1 u2 v1 v2 v3 q2 q3 a10 B hD1 hD2 hD3 hB hB0 hu hq
  obtain ⟨b0, b1, b2, b3, _, _, _, _, _, _, hBeq⟩ := isBase_rank4_exists hM hB
  have hB' : M.IsBase {b0, b1, b2, b3} := hBeq ▸ hB
  let φ : Fin 15 → α := fun i =>
    match i.val with
    | 0 => p | 1 => a1 | 2 => u0 | 3 => u1 | 4 => u2
    | 5 => v1 | 6 => v2 | 7 => v3 | 8 => q2 | 9 => q3 | 10 => a10
    | 11 => b0 | 12 => b1 | 13 => b2 | _ => b3
  have hnl : ∀ i : Fin 15, M.Indep {φ i} := fun i => by
    fin_cases i
    · exact indep_singleton_of_isBase_mem hD1 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD1 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD3 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD2 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD1 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB0 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB0 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB0 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD3 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD2 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD3 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB' (by simp [φ])
  have hax := comap_satisfies_looplessRank4Axioms M φ hnl
  obtain ⟨u0', u1', u2', v1', v2', v3', q2', q3', x0, x1, x2, x3,
    hu_eq, hv_eq, hq_eq, hx_eq, hN1, hN2, hN3, hN4⟩ :=
    hP2 (comapI2 M φ) (comapI3 M φ) (comapI4 M φ) hax
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hD1)
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hD2)
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hD3)
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hB')
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hB0)
      (comapI3_of_indep3 φ (by decide) (by decide) (by decide) hu)
      (comapI3_of_indep3 φ (by decide) (by decide) (by decide) hq)
  refine ⟨φ u0', φ u1', φ u2', φ v1', φ v2', φ v3', φ q2', φ q3', φ x0, φ x1, φ x2, φ x3,
    ?_, ?_, ?_, ?_,
    isBase_of_comapI4 hM φ hN1, isBase_of_comapI4 hM φ hN2,
    isBase_of_comapI4 hM φ hN3, isBase_of_comapI4 hM φ hN4⟩
  · rw [← image_triple φ, hu_eq, image_triple]; rfl
  · rw [← image_triple φ, hv_eq, image_triple]; rfl
  · rw [← image_pair φ, hq_eq, image_pair]; rfl
  · rw [← image_quad φ, hx_eq, image_quad]; exact hBeq.symm

/-- Pullback of `Insertion14416elUnsat` to ANY rank-4 matroid `M`. -/
theorem rank4_insertion_of_unsat (hIns : Insertion14416elUnsat)
    {M : Matroid α} (hM : M.eRank = 4) :
    Rank4BasisInsertion M := by
  intro dm2 m0 m1 u0 u1 u2 v0 v1 v2 q0 q1 a3 B hD1 hD2 hD3 hB hm hu hv hq
  obtain ⟨b0, b1, b2, b3, _, _, _, _, _, _, hBeq⟩ := isBase_rank4_exists hM hB
  have hB' : M.IsBase {b0, b1, b2, b3} := hBeq ▸ hB
  let φ : Fin 16 → α := fun i =>
    match i.val with
    | 0 => dm2 | 1 => m0 | 2 => m1 | 3 => u0 | 4 => u1 | 5 => u2
    | 6 => v0 | 7 => v1 | 8 => v2 | 9 => q0 | 10 => q1 | 11 => a3
    | 12 => b0 | 13 => b1 | 14 => b2 | _ => b3
  have hnl : ∀ i : Fin 16, M.Indep {φ i} := fun i => by
    fin_cases i
    · exact indep_singleton_of_isBase_mem hD1 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD2 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD1 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD3 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD2 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD1 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD3 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD2 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD1 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD3 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD2 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hD3 (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB' (by simp [φ])
  have hax := comap_satisfies_looplessRank4Axioms M φ hnl
  obtain ⟨m0', m1', u0', u1', u2', v0', v1', v2', q0', q1', p0, p1, p2, p3,
    hm_eq, hu_eq, hv_eq, hq_eq, hp_eq, hN0, hN1, hN2, hN3⟩ :=
    hIns (comapI2 M φ) (comapI3 M φ) (comapI4 M φ) hax
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hD1)
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hD2)
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hD3)
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hB')
      (comapI2_of_indep2 φ (by decide) hm)
      (comapI3_of_indep3 φ (by decide) (by decide) (by decide) hu)
      (comapI3_of_indep3 φ (by decide) (by decide) (by decide) hv)
      (comapI2_of_indep2 φ (by decide) hq)
  refine ⟨φ m0', φ m1', φ u0', φ u1', φ u2', φ v0', φ v1', φ v2', φ q0', φ q1',
    φ p0, φ p1, φ p2, φ p3, ?_, ?_, ?_, ?_, ?_,
    isBase_of_comapI4 hM φ hN0, isBase_of_comapI4 hM φ hN1,
    isBase_of_comapI4 hM φ hN2, isBase_of_comapI4 hM φ hN3⟩
  · rw [← image_pair φ, hm_eq, image_pair]; rfl
  · rw [← image_triple φ, hu_eq, image_triple]; rfl
  · rw [← image_triple φ, hv_eq, image_triple]; rfl
  · rw [← image_pair φ, hq_eq, image_pair]; rfl
  · rw [← image_quad φ, hp_eq, image_quad]; exact hBeq.symm

/-- Pullback of `Cyclic312elUnsat` to `HasCyclicBand M 4 3` for ANY rank-4 matroid `M`. -/
theorem rank4_cyclic3_of_unsat (hC3 : Cyclic312elUnsat) {M : Matroid α} (hM : M.eRank = 4) :
    HasCyclicBand M 4 3 := by
  apply hasCyclicBand_of_range hM
  intro B hB
  obtain ⟨a0, a1, a2, a3, _, _, _, _, _, _, hB0⟩ := isBase_rank4_exists hM (hB 0)
  obtain ⟨b0, b1, b2, b3, _, _, _, _, _, _, hB1⟩ := isBase_rank4_exists hM (hB 1)
  obtain ⟨c0, c1, c2, c3, _, _, _, _, _, _, hB2⟩ := isBase_rank4_exists hM (hB 2)
  have hB0' : M.IsBase {a0, a1, a2, a3} := hB0 ▸ hB 0
  have hB1' : M.IsBase {b0, b1, b2, b3} := hB1 ▸ hB 1
  have hB2' : M.IsBase {c0, c1, c2, c3} := hB2 ▸ hB 2
  let φ : Fin 12 → α := fun i =>
    match i.val with
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3
    | 4 => b0 | 5 => b1 | 6 => b2 | 7 => b3
    | 8 => c0 | 9 => c1 | 10 => c2 | _ => c3
  have hnl : ∀ i : Fin 12, M.Indep {φ i} := fun i => by
    fin_cases i
    · exact indep_singleton_of_isBase_mem hB0' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB0' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB0' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB0' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB1' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB1' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB1' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB1' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB2' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB2' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB2' (by simp [φ])
    · exact indep_singleton_of_isBase_mem hB2' (by simp [φ])
  have hax := comap_satisfies_looplessRank4Axioms M φ hnl
  obtain ⟨p0, x0, y0, q0, p1, x1, y1, q1, p2, x2, y2, q2, he0, he1, he2, hN0, hN1, hN2⟩ :=
    hC3 (comapI2 M φ) (comapI3 M φ) (comapI4 M φ) hax
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hB0')
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hB1')
      (comapI4_of_isBase hM φ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hB2')
  let f : Fin 3 → Fin 4 → α := fun i d =>
    match i.val, d.val with
    | 0, 0 => φ p0 | 0, 1 => φ x0 | 0, 2 => φ y0 | 0, _ => φ q0
    | 1, 0 => φ p1 | 1, 1 => φ x1 | 1, 2 => φ y1 | 1, _ => φ q1
    | _, 0 => φ p2 | _, 1 => φ x2 | _, 2 => φ y2 | _, _ => φ q2
  refine ⟨f, fun i => ?_, fun j => ?_⟩
  · rw [range_fin4_eq]; fin_cases i
    · change ({φ p0, φ x0, φ y0, φ q0} : Set α) = B 0
      rw [← image_quad φ, he0, image_quad]; exact hB0.symm
    · change ({φ p1, φ x1, φ y1, φ q1} : Set α) = B 1
      rw [← image_quad φ, he1, image_quad]; exact hB1.symm
    · change ({φ p2, φ x2, φ y2, φ q2} : Set α) = B 2
      rw [← image_quad φ, he2, image_quad]; exact hB2.symm
  · rw [range_diag4 (by decide)]; fin_cases j
    · change M.IsBase {φ p0, φ x1, φ y2, φ q0}
      rw [quad_perm_1423]; exact isBase_of_comapI4 hM φ hN0
    · change M.IsBase {φ p1, φ x2, φ y0, φ q1}
      rw [quad_perm_1423]; exact isBase_of_comapI4 hM φ hN1
    · change M.IsBase {φ p2, φ x0, φ y1, φ q2}
      rw [quad_perm_1423]; exact isBase_of_comapI4 hM φ hN2

end Rank4Pullback

end Rota2Sum

end

end Papers.rota_2sum_rank5
