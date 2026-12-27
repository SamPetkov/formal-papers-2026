module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "The Herzog-Schonheim Conjecture (Erdos Problem #274) for Arbitrary-Length
Compositional Towers, Affine Classical Matrix Groups, Minimal-Normal-Abelian Extensions,
O'Nan-Scott Socle-S^2 / Wreath Products, and Three-Fold Quasisimple Central Products",
Hexagon 2612.01630v1 (2026), https://hexagonmath.org/2612.01630v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/hs-towers-and-extensions-lean/tree/67b4284d4c25f3f5fc6ed291734a1332bcbe57bd
-/

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

/-!
# Herzog-Schonheim Core Engines (Part 1)
-/

namespace Papers.hs_towers_and_extensions

@[expose] public section

/-
Copyright (c) 2026 Samuil Petkov. Released under CC BY 4.0 / Apache-2.0.
Author: Samuil Petkov (ENS / Universite PSL, Paris).

# Herzog–Schönheim Conjecture (Erdős Problem #274):
# Module 1 (`Wave4CoreEngines`) — Core Structural Engines & Twisted-Swap Factorization

100% self-contained against Mathlib v4.37.0:
  - ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms.
  - Strictly standard axioms `⊆ [propext, Classical.choice, Quot.sound]`.

Formally proved declarations in this module:
  0. **Verbatim Erdős #274 Equivalence (`FormalConjectures/ErdosProblems/274.lean`):**
     - `ExactCovering`, `ErdosExactCovering`, `SatisfiesHS`
     - `equiv_erdos_274_herzog_schonheim`, `equiv_erdos_274_card`, `equiv_erdos_274`
     - `satisfiesHS_of_mulEquiv`, `exactCovering_sum_inv_index`, `index_eq_quotient_mul_inter`
  1. **Engine 1 (Minimal-Normal Abelian Extension & Affine `Σ`-Lifting):**
     - `inter_normal_of_sup_eq_top_of_abelian`
     - `index_eq_card_of_minimal_normal_abelian`
     - `minimal_normal_abelian_HS`
     - `minimal_normal_abelian_index_mem`, `minimal_normal_abelian_sigma_lifting`
  2. **Engine 2 (Extension-Dichotomy, Index-2 Removal, & Deduplicated Coset-Fiber):**
     - `extension_dichotomy_HS`, `normal_of_index_two`, `index_two_removal`
     - `IsUncoveredComplement`, `allowedFiberSizes`, `dedupFiberSet`, `restrictedFiberSet`
     - `dedup_coset_fiber_restricted`, `dedup_coset_fiber_criterion`
  3. **Engine 3 (Arbitrary `p`-Group Quotient Lifting — ZERO Menon dependence):**
     - `p_group_tail_density_lt`, `p_group_quotient_lifting_HS`
  4. **Engine 4 (Pair Bans, Universal Order-6 `r=4` Ban, & Twisted Swap-Invariant Socle):**
     - `mul_univ_of_card_inf_le`, `coprime_index_mul_univ`, `coprime_index_coset_inter`
     - `order6_r4_geometry_ban`
     - `swap_invariant_index_prod_twisted` (arbitrary `(α β : S ≃* S)`)
     - `swap_invariant_index_prod` (untwisted corollary)
  5. **Engine 5 (Compositional Monoid Index Factorization & Arbitrary-Length Towers):**
     - `MulClosure`, `mulClosure_mono`, `mulClosure_index_of_normal_ext`
     - `properIndexSum_lt_of_mulClosure`, `satisfiesHS_of_mulClosure_lt_one`
-/

open scoped Pointwise BigOperators Cardinal

namespace Wave4HS

/-! ## Section 0: Core Definitions, Verbatim Erdős #274 Equivalence, & Lagrange Helpers -/

/-- An exact covering of a group `G` by left cosets of finitely many subgroups. -/
structure ExactCovering (G : Type*) [Group G] (ι : Type*) [Fintype ι] where
  /-- Field `parts`. -/
  parts : ι → Subgroup G
  /-- Field `reps`. -/
  reps : ι → G
  /-- Field `disjoint`. -/
  disjoint : (Set.univ : Set ι).PairwiseDisjoint fun i => reps i • (parts i : Set G)
  /-- Field `covers`. -/
  covers : ⋃ i, reps i • (parts i : Set G) = Set.univ

/-- Verbatim match to `Erdos274.Group.ExactCovering` in `FormalConjectures/ErdosProblems/274.lean`.
-/
structure ErdosExactCovering (G : Type*) [Group G] (ι : Type*) [Fintype ι] where
  /-- Field `parts`. -/
  parts : ι → Subgroup G
  /-- Field `reps`. -/
  reps : ι → G
  nonempty (i : ι) : (parts i : Set G).Nonempty
  /-- Field `disjoint`. -/
  disjoint : (Set.univ (α := ι)).PairwiseDisjoint fun i => reps i • (parts i : Set G)
  /-- Field `covers`. -/
  covers : ⋃ i, reps i • (parts i : Set G) = Set.univ

/-- Universe-polymorphic Herzog–Schönheim property for a group `G`. -/
def SatisfiesHS.{u, v} (G : Type u) [Group G] : Prop :=
  ∀ (ι : Type v) [Fintype ι] (P : ExactCovering G ι),
    1 < Fintype.card ι → ∃ i j : ι, i ≠ j ∧ (P.parts i).index = (P.parts j).index

/-- Implication to the verbatim `Erdos274.herzog_schonheim` index formulation. -/
theorem equiv_erdos_274_herzog_schonheim.{u, v} {G : Type u} [Group G]
    (h : SatisfiesHS.{u, v} G) (_hG : 1 < ENat.card G) {ι : Type v} [Fintype ι]
    (hι : 1 < Fintype.card ι) (P : ErdosExactCovering G ι) :
    ∃ i j : ι, i ≠ j ∧ (P.parts i).index = (P.parts j).index :=
  h ι ⟨P.parts, P.reps, P.disjoint, P.covers⟩ hι

/-- Implication to the verbatim `Erdos274.erdos_274` cardinality formulation. -/
theorem equiv_erdos_274_card.{u, v} {G : Type u} [Group G] [Finite G]
    (h : SatisfiesHS.{u, v} G) (_hG : 1 < ENat.card G) {ι : Type v} [Fintype ι]
    (hι : 1 < Fintype.card ι) (P : ErdosExactCovering G ι) :
    ∃ i j : ι, i ≠ j ∧ #(P.parts i) = #(P.parts j) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨i, j, hij, heq⟩ := h ι ⟨P.parts, P.reps, P.disjoint, P.covers⟩ hι
  refine ⟨i, j, hij, ?_⟩
  have hi := Subgroup.index_mul_card (P.parts i)
  have hj := Subgroup.index_mul_card (P.parts j)
  have hpos : 0 < (P.parts i).index :=
    Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := P.parts i))
  have hcard_eq : Nat.card (P.parts i) = Nat.card (P.parts j) := by
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [hi, ← hj, heq]
  rw [Cardinal.mk_fintype, Cardinal.mk_fintype, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, hcard_eq]

/-- Bidirectional equivalence between `SatisfiesHS G` and the verbatim `Erdos274.herzog_schonheim`
formulation for finite groups of cardinality `> 1`. -/
theorem equiv_erdos_274.{u, v} {G : Type u} [Group G] (hG : 1 < ENat.card G) :
    SatisfiesHS.{u, v} G ↔
      ∀ (ι : Type v) [Fintype ι] (P : ErdosExactCovering G ι),
        1 < Fintype.card ι → ∃ i j : ι, i ≠ j ∧ (P.parts i).index = (P.parts j).index := by
  constructor
  · intro h ι _ P hι
    exact equiv_erdos_274_herzog_schonheim h hG hι P
  · intro h ι _ P hι
    exact h ι ⟨P.parts, P.reps, fun i => ⟨1, (P.parts i).one_mem⟩, P.disjoint, P.covers⟩ hι

/-- Transport `SatisfiesHS` along a group isomorphism `e : G ≃* H`. -/
theorem satisfiesHS_of_mulEquiv.{u, w, v} {G : Type u} {H : Type w} [Group G] [Group H]
    (e : G ≃* H) (hH : SatisfiesHS.{w, v} H) : SatisfiesHS.{u, v} G := by
  intro ι _ P hcard
  let P' : ExactCovering H ι :=
    { parts := fun i => (P.parts i).map e.toMonoidHom
      reps := fun i => e (P.reps i)
      disjoint := by
        intro i _ j _ hij
        rw [Function.onFun, Set.disjoint_left]
        intro y hyi hyj
        rcases hyi with ⟨_, ⟨x₁, hx₁, rfl⟩, rfl⟩
        rcases hyj with ⟨_, ⟨x₂, hx₂, rfl⟩, hyb⟩
        have h1 : P.reps i * x₁ ∈ P.reps i • (P.parts i : Set G) := ⟨x₁, hx₁, rfl⟩
        have heq : P.reps j * x₂ = P.reps i * x₁ := by
          apply e.injective
          simpa [map_mul] using hyb
        have h2 : P.reps i * x₁ ∈ P.reps j • (P.parts j : Set G) := ⟨x₂, hx₂, heq⟩
        exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i) (Set.mem_univ j) hij) h1 h2
      covers := by
        ext y
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        have hg : e.symm y ∈ ⋃ i, P.reps i • (P.parts i : Set G) := by rw [P.covers]; trivial
        rcases Set.mem_iUnion.mp hg with ⟨i, x, hx, hgx⟩
        refine ⟨i, e x, ⟨x, hx, rfl⟩, ?_⟩
        change e (P.reps i) * e x = y
        change P.reps i * x = e.symm y at hgx
        rw [← map_mul, hgx, e.apply_symm_apply] }
  obtain ⟨i, j, hij, heq⟩ := hH ι P' hcard
  refine ⟨i, j, hij, ?_⟩
  have hidx : ∀ k : ι, ((P.parts k).map e.toMonoidHom).index = (P.parts k).index := fun k =>
    Subgroup.index_map_equiv (P.parts k) e
  rw [← hidx i, ← hidx j]
  exact heq

/-- The finite set `Ind*(G) = { [G : H] | H < G }` of proper subgroup indices of a finite group. -/
noncomputable def properIndices (G : Type*) [Group G] : Finset ℕ :=
  @Finset.filter ℕ (fun d => ∃ H : Subgroup G, H ≠ ⊤ ∧ H.index = d)
    (fun _ => Classical.propDecidable _) (Finset.range (Nat.card G + 1))

/-- The reciprocal proper-index sum `Σ(G) = ∑_{d ∈ Ind*(G)} 1 / d`. -/
noncomputable def properIndexSum (G : Type*) [Group G] : ℚ :=
  ∑ d ∈ properIndices G, (1 : ℚ) / (d : ℚ)

lemma index_pos_of_finite {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    0 < H.index :=
  Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := H))

lemma mem_properIndices {G : Type*} [Group G] [Finite G] (H : Subgroup G) (hH : H ≠ ⊤) :
    H.index ∈ properIndices G := by
  classical
  rw [properIndices, Finset.mem_filter, Finset.mem_range]
  refine ⟨?_, H, hH, rfl⟩
  have hle : H.index ≤ Nat.card G := by
    have := Subgroup.index_mul_card H
    have hpos : 0 < Nat.card H := Nat.card_pos
    nlinarith
  omega

lemma mem_properIndices_iff {G : Type*} [Group G] [Finite G] {d : ℕ} :
    d ∈ properIndices G ↔ ∃ H : Subgroup G, H ≠ ⊤ ∧ H.index = d := by
  classical
  constructor
  · intro hd
    exact (Finset.mem_filter.mp hd).2
  · rintro ⟨H, hH, rfl⟩
    exact mem_properIndices H hH

lemma inv_nat_nonneg (n : ℕ) : (0 : ℚ) ≤ (1 : ℚ) / (n : ℚ) :=
  div_nonneg zero_le_one (Nat.cast_nonneg n)

lemma properIndexSum_nonneg (G : Type*) [Group G] : 0 ≤ properIndexSum G :=
  Finset.sum_nonneg fun d _ => inv_nat_nonneg d

lemma properIndexSum_le_of_subset {G : Type*} [Group G] [Finite G] (S : Finset ℕ)
    (hS : ∀ H : Subgroup G, H ≠ ⊤ → H.index ∈ S) :
    properIndexSum G ≤ ∑ d ∈ S, (1 : ℚ) / (d : ℚ) := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ => inv_nat_nonneg d)
  intro d hd
  rcases mem_properIndices_iff.mp hd with ⟨H, hH, rfl⟩
  exact hS H hH

/-- Exact-covering reciprocal-index identity: `∑ i, 1 / [G : H_i] = 1`. -/
lemma exactCovering_sum_inv_index {G : Type*} [Group G] [Finite G]
    {ι : Type*} [Fintype ι] (P : ExactCovering G ι) :
    ∑ i : ι, (1 : ℚ) / ((P.parts i).index : ℚ) = 1 := by
  classical
  have : Fintype G := Fintype.ofFinite G
  let f : ι → Finset G := fun i => Finset.univ.filter fun g => g ∈ P.reps i • (P.parts i : Set G)
  have hdisj : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint f := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro g hgi hgj
    exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i) (Set.mem_univ j) hij)
      (Finset.mem_filter.mp hgi).2 (Finset.mem_filter.mp hgj).2
  have hunion : Finset.univ.biUnion f = Finset.univ := by
    ext g
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, f, Finset.mem_filter, iff_true]
    have hg : g ∈ ⋃ i, P.reps i • (P.parts i : Set G) := by rw [P.covers]; exact Set.mem_univ g
    exact Set.mem_iUnion.mp hg
  have hcard_f : ∀ i : ι, (f i).card = Nat.card (P.parts i) := by
    intro i
    have hcard_sub : (Finset.univ.filter fun x : G => x ∈ P.parts i).card =
      Nat.card (P.parts i) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← hcard_sub]
    refine Finset.card_bij (fun g _ => (P.reps i)⁻¹ * g) ?_ ?_ ?_
    · intro g hg
      rcases (Finset.mem_filter.mp hg).2 with ⟨x, hx, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [smul_eq_mul] using hx⟩
    · intro g₁ _ g₂ _ heq
      exact mul_left_cancel heq
    · intro x hx
      refine ⟨P.reps i * x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨x, (Finset.mem_filter.mp hx).2, by simp [smul_eq_mul]⟩⟩, by group⟩
  have hsum_nat : ∑ i : ι, Nat.card (P.parts i) = Nat.card G := by
    calc ∑ i : ι, Nat.card (P.parts i)
        = ∑ i : ι, (f i).card := Finset.sum_congr rfl fun i _ => (hcard_f i).symm
      _ = (Finset.univ.biUnion f).card := (Finset.card_biUnion hdisj).symm
      _ = (Finset.univ : Finset G).card := by rw [hunion]
      _ = Nat.card G := (Nat.card_eq_fintype_card).symm
  have hGpos : (0 : ℚ) < (Nat.card G : ℚ) := Nat.cast_pos.mpr Nat.card_pos
  have hterm : ∀ i : ι, (1 : ℚ) / ((P.parts i).index : ℚ) =
    (Nat.card (P.parts i) : ℚ) / (Nat.card G : ℚ) := by
    intro i
    have hidx : (0 : ℚ) < ((P.parts i).index : ℚ) := Nat.cast_pos.mpr (index_pos_of_finite
      (P.parts i))
    have hlag : ((P.parts i).index : ℚ) * (Nat.card (P.parts i) : ℚ) = (Nat.card G : ℚ) := by
      exact_mod_cast Subgroup.index_mul_card (P.parts i)
    field_simp
    linarith
  calc ∑ i : ι, (1 : ℚ) / ((P.parts i).index : ℚ)
      = ∑ i : ι,
        (Nat.card (P.parts i) : ℚ) / (Nat.card G : ℚ) := Finset.sum_congr rfl fun i _ => hterm i
    _ = (∑ i : ι, (Nat.card (P.parts i) : ℚ)) / (Nat.card G : ℚ) := (Finset.sum_div _ _ _).symm
    _ = (Nat.card G : ℚ) / (Nat.card G : ℚ) := by congr 1; exact_mod_cast hsum_nat
    _ = 1 := div_self (ne_of_gt hGpos)

/-- Lagrange index factorization along a normal subgroup `N ◁ G`:
`[G : H] = [G/N : HN/N] * [N : H ∩ N]`. -/
lemma index_eq_quotient_mul_inter {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (H : Subgroup G) :
    H.index = (H.map (QuotientGroup.mk' N)).index * (H.subgroupOf N).index := by
  classical
  have hker : (QuotientGroup.mk' N).ker = N := QuotientGroup.ker_mk' N
  have hcard_H : Nat.card H = Nat.card (H.map (QuotientGroup.mk' N)) *
    Nat.card (H.subgroupOf N) := by
    let φ : H →* G ⧸ N := (QuotientGroup.mk' N).comp H.subtype
    have hrange : φ.range = H.map (QuotientGroup.mk' N) := by
      ext y; simp [φ, Subgroup.mem_map]
    have hcard_ker : Nat.card φ.ker = Nat.card (H.subgroupOf N) := by
      refine Nat.card_congr ?_
      refine
        { toFun := fun x => ⟨⟨x.val.val, by
            have hx : QuotientGroup.mk' N x.val.val = 1 := x.property
            have hxker : x.val.val ∈ (QuotientGroup.mk' N).ker := hx
            rw [hker] at hxker; exact hxker⟩, x.val.property⟩
          invFun := fun y => ⟨⟨y.val.val, y.property⟩, by
            change QuotientGroup.mk' N y.val.val = 1
            rw [← MonoidHom.mem_ker, hker]; exact y.val.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hfirst := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    have heq_quot : Nat.card (H ⧸ φ.ker) = Nat.card φ.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
    rw [heq_quot, hrange, hcard_ker] at hfirst
    exact hfirst
  have hcard_G : Nat.card G = Nat.card (G ⧸ N) * Nat.card N :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup N
  have h1 := Subgroup.index_mul_card H
  have h2 := Subgroup.index_mul_card (H.map (QuotientGroup.mk' N))
  have h3 := Subgroup.index_mul_card (H.subgroupOf N)
  have hpos : 0 < Nat.card H := Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc H.index * Nat.card H = Nat.card G := h1
    _ = Nat.card (G ⧸ N) * Nat.card N := hcard_G
    _ = ((H.map (QuotientGroup.mk' N)).index * Nat.card (H.map (QuotientGroup.mk' N))) *
        ((H.subgroupOf N).index * Nat.card (H.subgroupOf N)) := by rw [h2, h3]
    _ = ((H.map (QuotientGroup.mk' N)).index * (H.subgroupOf N).index) *
        (Nat.card (H.map (QuotientGroup.mk' N)) * Nat.card (H.subgroupOf N)) := by ring
    _ = ((H.map (QuotientGroup.mk' N)).index * (H.subgroupOf N).index) * Nat.card H := by
      rw [hcard_H]

/-- Sum of `1 / idx i` over a subset `S` whose values are injective and lie in `A`. -/
lemma sum_inv_le_of_injOn_mem {ι : Type*} (S : Finset ι) (idx : ι → ℕ) (A : Finset ℕ)
    (hinj : Set.InjOn idx S) (hmem : ∀ i ∈ S, idx i ∈ A) :
    ∑ i ∈ S, (1 : ℚ) / (idx i : ℚ) ≤ ∑ d ∈ A, (1 : ℚ) / (d : ℚ) := by
  classical
  have hsub : S.image idx ⊆ A := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
    exact hmem i hi
  calc ∑ i ∈ S, (1 : ℚ) / (idx i : ℚ)
      = ∑ d ∈ S.image idx, (1 : ℚ) / (d : ℚ) :=
        (Finset.sum_image (f := fun d : ℕ => (1 : ℚ) / (d : ℚ)) hinj).symm
    _ ≤ ∑ d ∈ A, (1 : ℚ) / (d : ℚ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => inv_nat_nonneg d

/-- Product-set reciprocal sum inequality: `∑_{x ∈ A * B} 1/x ≤ (∑_{a ∈ A} 1/a) * (∑_{b ∈ B} 1/b)`.
-/
lemma sum_inv_mul_set_le (A B : Finset ℕ) :
    ∑ x ∈ (A ×ˢ B).image (fun p : ℕ × ℕ => p.1 * p.2), (1 : ℚ) / (x : ℚ) ≤
      (∑ a ∈ A, (1 : ℚ) / (a : ℚ)) * (∑ b ∈ B, (1 : ℚ) / (b : ℚ)) := by
  classical
  calc ∑ x ∈ (A ×ˢ B).image (fun p : ℕ × ℕ => p.1 * p.2), (1 : ℚ) / (x : ℚ)
      ≤ ∑ p ∈ A ×ˢ B, (1 : ℚ) / (((p.1 * p.2 : ℕ) : ℚ)) :=
        Finset.sum_image_le_of_nonneg (f := fun x : ℕ => (1 : ℚ) / (x : ℚ))
          fun x _ => inv_nat_nonneg x
    _ = ∑ p ∈ A ×ˢ B, ((1 : ℚ) / (p.1 : ℚ)) * ((1 : ℚ) / (p.2 : ℚ)) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        push_cast; ring
    _ = (∑ a ∈ A, (1 : ℚ) / (a : ℚ)) * (∑ b ∈ B, (1 : ℚ) / (b : ℚ)) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]

lemma subgroupOf_ne_top_of_not_le {G : Type*} [Group G] (N H : Subgroup G) (h : ¬ N ≤ H) :
    H.subgroupOf N ≠ ⊤ := by
  intro htop
  apply h
  intro x hx
  have : (⟨x, hx⟩ : N) ∈ H.subgroupOf N := by rw [htop]; trivial
  exact this

lemma quotient_exactCovering_of_all_le {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] {ι : Type*} [Fintype ι]
    (P : ExactCovering G ι) (hle : ∀ i, N ≤ P.parts i) :
    ∃ Q : ExactCovering (G ⧸ N) ι, ∀ i, (Q.parts i).index = (P.parts i).index := by
  classical
  let π := QuotientGroup.mk' N
  have hmem_map : ∀ i (g : G), π g ∈ π (P.reps i) • ((P.parts i).map π : Set (G ⧸ N)) ↔
      g ∈ P.reps i • (P.parts i : Set G) := by
    intro i g
    constructor
    · rintro ⟨_, ⟨h, hh, rfl⟩, heq⟩
      have heq' : π (P.reps i) * π h = π g := by simpa [π, smul_eq_mul] using heq
      have hdiv : (P.reps i * h)⁻¹ * g ∈ N := by
        rw [← QuotientGroup.ker_mk' N, MonoidHom.mem_ker, map_mul, map_inv, map_mul]
        change (π (P.reps i) * π h)⁻¹ * π g = 1
        rw [heq', inv_mul_cancel]
      refine ⟨h * ((P.reps i * h)⁻¹ * g), (P.parts i).mul_mem hh (hle i hdiv), ?_⟩
      simp only [smul_eq_mul]; group
    · rintro ⟨h, hh, rfl⟩
      exact ⟨π h, ⟨h, hh, rfl⟩, by simp [π, smul_eq_mul, map_mul]⟩
  refine ⟨⟨fun i => (P.parts i).map π, fun i => π (P.reps i), ?_, ?_⟩, ?_⟩
  · intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro y hyi hyj
    rcases QuotientGroup.mk'_surjective N y with ⟨g, rfl⟩
    exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i) (Set.mem_univ j) hij)
      ((hmem_map i g).mp hyi) ((hmem_map j g).mp hyj)
  · ext y
    rcases QuotientGroup.mk'_surjective N y with ⟨g, rfl⟩
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hg : g ∈ ⋃ i, P.reps i • (P.parts i : Set G) := by rw [P.covers]; trivial
    rcases Set.mem_iUnion.mp hg with ⟨i, hi⟩
    exact ⟨i, (hmem_map i g).mpr hi⟩
  · intro i
    have hsub : (P.parts i).subgroupOf N = ⊤ := by
      ext ⟨x, hx⟩; simp [Subgroup.mem_subgroupOf, hle i hx]
    have hfac := index_eq_quotient_mul_inter N (P.parts i)
    rw [hsub, Subgroup.index_top, mul_one] at hfac
    exact hfac.symm

lemma map_ne_top_of_disjoint_normal_part {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] {ι : Type*} [Fintype ι]
    (P : ExactCovering G ι) {i₁ i₂ : ι} (hle : N ≤ P.parts i₁) (hnle : ¬ N ≤ P.parts i₂) :
    (P.parts i₂).map (QuotientGroup.mk' N) ≠ ⊤ := by
  intro htop
  have hne : i₁ ≠ i₂ := fun heq => hnle (heq ▸ hle)
  have hmem : QuotientGroup.mk' N ((P.reps i₂)⁻¹ * P.reps i₁) ∈
      (P.parts i₂).map (QuotientGroup.mk' N) := by rw [htop]; trivial
  rcases hmem with ⟨h₂, hh₂, heq⟩
  have hdiv : h₂⁻¹ * ((P.reps i₂)⁻¹ * P.reps i₁) ∈ N := by
    rw [← QuotientGroup.ker_mk' N, MonoidHom.mem_ker, map_mul, map_inv, heq, inv_mul_cancel]
  have hn : (h₂⁻¹ * ((P.reps i₂)⁻¹ * P.reps i₁))⁻¹ ∈ P.parts i₁ :=
    hle (N.inv_mem hdiv)
  have hpt1 : P.reps i₂ * h₂ ∈ P.reps i₁ • (P.parts i₁ : Set G) :=
    ⟨(h₂⁻¹ * ((P.reps i₂)⁻¹ * P.reps i₁))⁻¹, hn, by simp only [smul_eq_mul]; group⟩
  have hpt2 : P.reps i₂ * h₂ ∈ P.reps i₂ • (P.parts i₂ : Set G) :=
    ⟨h₂, hh₂, by simp [smul_eq_mul]⟩
  exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i₁) (Set.mem_univ i₂) hne) hpt1 hpt2

lemma part_ne_top_of_card_gt_one {G : Type*} [Group G] {ι : Type*} [Fintype ι]
    (P : ExactCovering G ι) (hcard : 1 < Fintype.card ι) (i : ι) : P.parts i ≠ ⊤ := by
  classical
  intro htop
  obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp (show 1 <
    (Finset.univ : Finset ι).card from hcard)
  have hex : ∃ j : ι, j ≠ i := if ha : a = i then ⟨b, ha ▸ hab.symm⟩ else ⟨a, ha⟩
  rcases hex with ⟨j, hji⟩
  have hpt1 : P.reps j ∈ P.reps i • (P.parts i : Set G) :=
    ⟨(P.reps i)⁻¹ * P.reps j, by rw [htop]; trivial, by simp only [smul_eq_mul]; group⟩
  have hpt2 : P.reps j ∈ P.reps j • (P.parts j : Set G) :=
    ⟨1, (P.parts j).one_mem, by simp [smul_eq_mul]⟩
  exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i) (Set.mem_univ j) hji.symm) hpt1 hpt2

lemma satisfiesHS_of_properIndexSum_lt_one.{u, v} {G : Type u} [Group G] [Finite G]
    (h : properIndexSum G < 1) : SatisfiesHS.{u, v} G := by
  classical
  intro ι _ P hcard
  by_contra hno
  push Not at hno
  have hinj : Set.InjOn (fun i => (P.parts i).index) (Finset.univ : Finset ι) := by
    intro i _ j _ heq; by_contra hij; exact hno i j hij heq
  have hsum := exactCovering_sum_inv_index P
  have hle := sum_inv_le_of_injOn_mem Finset.univ (fun i => (P.parts i).index) (properIndices G)
    hinj (fun i _ => mem_properIndices (P.parts i) (part_ne_top_of_card_gt_one P hcard i))
  linarith [show properIndexSum G = ∑ d ∈ properIndices G, (1 : ℚ) / (d : ℚ) from rfl]

lemma satisfiesHS_of_index_sum_lt_one.{u, v} {G : Type u} [Group G] [Finite G]
    (S : Finset ℕ) (hS : ∀ H : Subgroup G, H ≠ ⊤ → H.index ∈ S)
    (hlt : ∑ d ∈ S, (1 : ℚ) / (d : ℚ) < 1) : SatisfiesHS.{u, v} G :=
  satisfiesHS_of_properIndexSum_lt_one (lt_of_le_of_lt (properIndexSum_le_of_subset S hS) hlt)

/-! ## Section 1: ENGINE 1 — Minimal-Normal Abelian Extension & Affine `Σ`-Lifting -/

/-- If `V ◁ G` is abelian and `H` projects onto `G ⧸ V`, then `H ⊓ V ◁ G`. -/
theorem inter_normal_of_sup_eq_top_of_abelian {G : Type*} [Group G]
    (V : Subgroup G) [V.Normal] (hVab : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x)
    (H : Subgroup G) (hsurj : H.map (QuotientGroup.mk' V) = ⊤) :
    (H ⊓ V).Normal := by
  constructor
  intro x hx g
  have hmem : QuotientGroup.mk' V g ∈ H.map (QuotientGroup.mk' V) := by rw [hsurj]; trivial
  rcases hmem with ⟨h, hh, heq⟩
  have hv : h⁻¹ * g ∈ V := by
    rw [← QuotientGroup.ker_mk' V, MonoidHom.mem_ker, map_mul, map_inv, heq, inv_mul_cancel]
  have hg : g = h * (h⁻¹ * g) := by group
  have hcomm : (h⁻¹ * g) * x * (h⁻¹ * g)⁻¹ = x := by
    have := hVab (h⁻¹ * g) hv x hx.2
    calc (h⁻¹ * g) * x * (h⁻¹ * g)⁻¹ = x * (h⁻¹ * g) * (h⁻¹ * g)⁻¹ := by rw [this]
      _ = x := by group
  have hconj : g * x * g⁻¹ = h * x * h⁻¹ := by
    calc g * x * g⁻¹ = h * ((h⁻¹ * g) * x * (h⁻¹ * g)⁻¹) * h⁻¹ := by rw [hg]; group
      _ = h * x * h⁻¹ := by rw [hcomm]
  rw [hconj]
  exact ⟨H.mul_mem (H.mul_mem hh hx.1) (H.inv_mem hh), ‹V.Normal›.conj_mem x hx.2 h⟩

/-- If `V ◁ G` is an abelian minimal normal subgroup, `H` projects onto `G ⧸ V`,
and `¬ V ≤ H`, then `H ⊓ V = ⊥` and `[G : H] = |V|`. -/
theorem index_eq_card_of_minimal_normal_abelian {G : Type*} [Group G] [Finite G]
    (V : Subgroup G) [V.Normal]
    (hVab : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x)
    (hVmin : ∀ K : Subgroup G, K.Normal → K ≤ V → K = ⊥ ∨ K = V)
    (H : Subgroup G) (hsurj : H.map (QuotientGroup.mk' V) = ⊤) (hnle : ¬ V ≤ H) :
    H.index = Nat.card V := by
  have hnorm := inter_normal_of_sup_eq_top_of_abelian V hVab H hsurj
  rcases hVmin (H ⊓ V) hnorm inf_le_right with hbot | htop
  · have hsub_bot : H.subgroupOf V = ⊥ := by
      ext ⟨x, hx⟩
      simp only [Subgroup.mem_subgroupOf, Subgroup.mem_bot]
      constructor
      · intro hxH
        have hxbot : x ∈ (⊥ : Subgroup G) := hbot ▸ (⟨hxH, hx⟩ : x ∈ H ⊓ V)
        exact Subtype.ext (Subgroup.mem_bot.mp hxbot)
      · intro hx1
        have hx1' : x = 1 := congrArg Subtype.val hx1
        rw [hx1']; exact H.one_mem
    have hfac := index_eq_quotient_mul_inter V H
    rw [hsurj, Subgroup.index_top, one_mul, hsub_bot, Subgroup.index_bot] at hfac
    exact hfac
  · exfalso; apply hnle
    rw [← htop]; exact inf_le_left

lemma sum_inv_prime_pows_le (p : ℕ) (hp : p.Prime) (d : ℕ) :
    ∑ k ∈ Finset.Icc 1 d, (1 : ℚ) / ((p ^ k : ℕ) : ℚ) =
      (1 - (1 : ℚ) / ((p ^ d : ℕ) : ℚ)) / ((p : ℚ) - 1) := by
  have hp1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
  have hpm1 : (p : ℚ) - 1 ≠ 0 := by linarith
  have hpp : (p : ℚ) ≠ 0 := by linarith
  induction d with
  | zero => simp
  | succ n ih =>
    rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp), ih]
    push_cast
    field_simp
    ring

/-- Index-set classification for a minimal-normal abelian `p`-subgroup `V ◁ G` (`|V| = p^d`):
every proper subgroup `H < G` has index in `{p^d} ∪ Ind*(G/V) ∪ (Ind*(G/V) * {p^1, ..., p^d})`. -/
theorem minimal_normal_abelian_index_mem {G : Type*} [Group G] [Finite G]
    (V : Subgroup G) [V.Normal]
    (hVab : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x)
    (hVmin : ∀ K : Subgroup G, K.Normal → K ≤ V → K = ⊥ ∨ K = V)
    (p d : ℕ) (hp : p.Prime) (hVcard : Nat.card V = p ^ d)
    (H : Subgroup G) (hH : H ≠ ⊤) :
    H.index ∈ insert (p ^ d)
      (properIndices (G ⧸ V) ∪
        ((properIndices (G ⧸ V) ×ˢ ((Finset.Icc 1 d).image (fun k => p ^ k))).image
          (fun x : ℕ × ℕ => x.1 * x.2))) := by
  classical
  by_cases hVle : V ≤ H
  · apply Finset.mem_insert_of_mem
    apply Finset.mem_union_left
    have hsub : H.subgroupOf V = ⊤ := by
      ext ⟨x, hx⟩; simp [Subgroup.mem_subgroupOf, hVle hx]
    have hfac := index_eq_quotient_mul_inter V H
    rw [hsub, Subgroup.index_top, mul_one] at hfac
    rw [hfac]
    apply mem_properIndices
    intro htop
    exact hH (Subgroup.index_eq_one.mp (by rw [hfac, htop, Subgroup.index_top]))
  · by_cases hsurj : H.map (QuotientGroup.mk' V) = ⊤
    · rw [index_eq_card_of_minimal_normal_abelian V hVab hVmin H hsurj hVle, hVcard]
      exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_union_right
      have hsub_ne : H.subgroupOf V ≠ ⊤ := subgroupOf_ne_top_of_not_le V H hVle
      have hdvd : (H.subgroupOf V).index ∣ p ^ d := hVcard ▸ Subgroup.index_dvd_card _
      rcases (Nat.dvd_prime_pow hp).mp hdvd with ⟨k, hkd, hk⟩
      have hk1 : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, pow_zero] at hk
        exact hsub_ne (Subgroup.index_eq_one.mp hk)
      refine Finset.mem_image.mpr ⟨((H.map (QuotientGroup.mk' V)).index, (H.subgroupOf V).index),
        Finset.mem_product.mpr ⟨mem_properIndices _ hsurj,
          Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkd⟩, hk.symm⟩⟩,
        (index_eq_quotient_mul_inter V H).symm⟩

/-- **Affine `Σ`-Lifting Inequality (Engine 1B — powers Theorem II!):**
If `V ◁ G` is an abelian minimal normal `p`-subgroup (`|V| = p^d`), then
`Σ(G) ≤ 1 / p^d + (p / (p - 1)) * Σ(G/V)`. -/
theorem minimal_normal_abelian_sigma_lifting {G : Type*} [Group G] [Finite G]
    (V : Subgroup G) [V.Normal]
    (hVab : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x)
    (hVmin : ∀ K : Subgroup G, K.Normal → K ≤ V → K = ⊥ ∨ K = V)
    (p d : ℕ) (hp : p.Prime) (hVcard : Nat.card V = p ^ d) :
    properIndexSum G ≤
      (1 : ℚ) / ((p ^ d : ℕ) : ℚ) + ((p : ℚ) / ((p : ℚ) - 1)) * properIndexSum (G ⧸ V) := by
  classical
  have hp1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
  have hpm1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  let Pset : Finset ℕ := (Finset.Icc 1 d).image (fun k => p ^ k)
  let ProdSet : Finset ℕ := (properIndices (G ⧸ V) ×ˢ Pset).image (fun x : ℕ × ℕ => x.1 * x.2)
  have hle_sup := properIndexSum_le_of_subset
    (insert (p ^ d) (properIndices (G ⧸ V) ∪ ProdSet))
    (fun H hH => minimal_normal_abelian_index_mem V hVab hVmin p d hp hVcard H hH)
  have hPset_sum : ∑ x ∈ Pset, (1 : ℚ) / (x : ℚ) =
      (1 - (1 : ℚ) / ((p ^ d : ℕ) : ℚ)) / ((p : ℚ) - 1) := by
    rw [Finset.sum_image]
    · exact sum_inv_prime_pows_le p hp d
    · intro a _ b _ heq; exact Nat.pow_right_injective hp.two_le heq
  have hPset_le : ∑ x ∈ Pset, (1 : ℚ) / (x : ℚ) ≤ 1 / ((p : ℚ) - 1) := by
    rw [hPset_sum]
    apply div_le_div_of_nonneg_right _ (le_of_lt hpm1)
    have : (0 : ℚ) ≤ (1 : ℚ) / ((p ^ d : ℕ) : ℚ) := inv_nat_nonneg (p ^ d)
    linarith
  have hins : ∑ x ∈ insert (p ^ d) (properIndices (G ⧸ V) ∪ ProdSet), (1 : ℚ) / (x : ℚ) ≤
      (1 : ℚ) / ((p ^ d : ℕ) : ℚ) +
        ∑ x ∈ properIndices (G ⧸ V) ∪ ProdSet, (1 : ℚ) / (x : ℚ) := by
    by_cases hmem : p ^ d ∈ properIndices (G ⧸ V) ∪ ProdSet
    · rw [Finset.insert_eq_of_mem hmem]
      linarith [inv_nat_nonneg (p ^ d)]
    · rw [Finset.sum_insert hmem]
  have hunion : ∑ x ∈ properIndices (G ⧸ V) ∪ ProdSet, (1 : ℚ) / (x : ℚ) ≤
      properIndexSum (G ⧸ V) + ∑ x ∈ ProdSet, (1 : ℚ) / (x : ℚ) := by
    have h1 := Finset.sum_union_inter (s₁ := properIndices (G ⧸ V)) (s₂ := ProdSet)
      (f := fun x : ℕ => (1 : ℚ) / (x : ℚ))
    have h2 : (0 : ℚ) ≤ ∑ x ∈ properIndices (G ⧸ V) ∩ ProdSet, (1 : ℚ) / (x : ℚ) :=
      Finset.sum_nonneg fun x _ => inv_nat_nonneg x
    change ∑ x ∈ properIndices (G ⧸ V) ∪ ProdSet, (1 : ℚ) / (x : ℚ) ≤
      ∑ x ∈ properIndices (G ⧸ V), (1 : ℚ) / (x : ℚ) + ∑ x ∈ ProdSet, (1 : ℚ) / (x : ℚ)
    linarith
  have hprod : ∑ x ∈ ProdSet, (1 : ℚ) / (x : ℚ) ≤
      properIndexSum (G ⧸ V) * (1 / ((p : ℚ) - 1)) := by
    calc ∑ x ∈ ProdSet, (1 : ℚ) / (x : ℚ)
        ≤ properIndexSum (G ⧸ V) * ∑ x ∈ Pset, (1 : ℚ) / (x : ℚ) :=
          sum_inv_mul_set_le (properIndices (G ⧸ V)) Pset
      _ ≤ properIndexSum (G ⧸ V) * (1 / ((p : ℚ) - 1)) :=
          mul_le_mul_of_nonneg_left hPset_le (properIndexSum_nonneg _)
  have hcomb : properIndexSum (G ⧸ V) + properIndexSum (G ⧸ V) * (1 / ((p : ℚ) - 1)) =
      ((p : ℚ) / ((p : ℚ) - 1)) * properIndexSum (G ⧸ V) := by
    have hpm1_ne : (p : ℚ) - 1 ≠ 0 := ne_of_gt hpm1
    field_simp; ring
  linarith

/-- **ENGINE 1 MASTER THEOREM (Minimal-Normal Abelian Extension Theorem):**
Let `V ◁ G` be an abelian minimal normal `p`-subgroup (`|V| = p^d`, `p` prime, `d ≥ 1`).
If `Σ(G/V) ≤ (p - 1) / p`, then `G` satisfies the Herzog–Schönheim Conjecture! -/
theorem minimal_normal_abelian_HS.{u, v} {G : Type u} [Group G] [Finite G]
    (V : Subgroup G) [V.Normal]
    (hVab : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x)
    (hVmin : ∀ K : Subgroup G, K.Normal → K ≤ V → K = ⊥ ∨ K = V)
    (p d : ℕ) (hp : p.Prime) (hd : 1 ≤ d) (hVcard : Nat.card V = p ^ d)
    (hSig : properIndexSum (G ⧸ V) ≤ ((p : ℚ) - 1) / (p : ℚ)) :
    SatisfiesHS.{u, v} G := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hp1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
  have hSig_lt1 : properIndexSum (G ⧸ V) < 1 := by
    have hlt : ((p : ℚ) - 1) / (p : ℚ) < 1 := by
      have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
      rw [div_lt_iff₀ hp_pos]; linarith
    linarith
  let Pset : Finset ℕ := (Finset.Icc 1 d).image (fun k => p ^ k)
  have hV_mem_Pset : ∀ L : Subgroup V, L ≠ ⊤ → L.index ∈ Pset := by
    intro L hL
    have hdvd : L.index ∣ p ^ d := hVcard ▸ Subgroup.index_dvd_card L
    rcases (Nat.dvd_prime_pow hp).mp hdvd with ⟨k, hkd, hk⟩
    have hk1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero] at hk
      exact hL (Subgroup.index_eq_one.mp hk)
    exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkd⟩, hk.symm⟩
  have hPset_sum : ∑ x ∈ Pset, (1 : ℚ) / (x : ℚ) =
      (1 - (1 : ℚ) / ((p ^ d : ℕ) : ℚ)) / ((p : ℚ) - 1) := by
    rw [Finset.sum_image]
    · exact sum_inv_prime_pows_le p hp d
    · intro a _ b _ heq
      exact Nat.pow_right_injective hp.two_le heq
  intro ι _ P hcard
  by_contra hno
  push Not at hno
  have hinj : Set.InjOn (fun i => (P.parts i).index) (Finset.univ : Finset ι) := by
    intro i _ j _ heq; by_contra hij; exact hno i j hij heq
  have hprop : ∀ i : ι, P.parts i ≠ ⊤ := part_ne_top_of_card_gt_one P hcard
  let I₁ : Finset ι := Finset.univ.filter fun i => V ≤ P.parts i
  let I₂ : Finset ι := Finset.univ.filter fun i => ¬ V ≤ P.parts i
  have hsum_split : ∑ i ∈ I₁, (1 : ℚ) / ((P.parts i).index : ℚ) +
      ∑ j ∈ I₂, (1 : ℚ) / ((P.parts j).index : ℚ) = 1 := by
    have h1 := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset ι))
      (p := fun i => V ≤ P.parts i) (f := fun i => (1 : ℚ) / ((P.parts i).index : ℚ))
    rw [exactCovering_sum_inv_index P] at h1
    exact h1
  by_cases hI₁ : I₁ = ∅
  · let I₂full := I₂.filter fun j => (P.parts j).map (QuotientGroup.mk' V) = ⊤
    let I₂prop := I₂.filter fun j => (P.parts j).map (QuotientGroup.mk' V) ≠ ⊤
    have hsum2 : ∑ j ∈ I₂full, (1 : ℚ) / ((P.parts j).index : ℚ) +
        ∑ j ∈ I₂prop, (1 : ℚ) / ((P.parts j).index : ℚ) = 1 := by
      have h1 := Finset.sum_filter_add_sum_filter_not (s := I₂)
        (p := fun j => (P.parts j).map (QuotientGroup.mk' V) = ⊤)
        (f := fun j => (1 : ℚ) / ((P.parts j).index : ℚ))
      rw [hI₁, Finset.sum_empty, zero_add] at hsum_split
      linarith
    have hfull_le : ∑ j ∈ I₂full, (1 : ℚ) / ((P.parts j).index : ℚ) ≤
      (1 : ℚ) / ((p ^ d : ℕ) : ℚ) := by
      have hle := sum_inv_le_of_injOn_mem I₂full (fun j => (P.parts j).index) {p ^ d}
        (hinj.mono (by simp)) (by
          intro j hj
          rw [Finset.mem_singleton]
          have h1 := (Finset.mem_filter.mp hj).1
          have h2 := (Finset.mem_filter.mp hj).2
          have hnle := (Finset.mem_filter.mp h1).2
          rw [index_eq_card_of_minimal_normal_abelian V hVab hVmin (P.parts j) h2 hnle, hVcard])
      simpa using hle
    have hprop_le : ∑ j ∈ I₂prop, (1 : ℚ) / ((P.parts j).index : ℚ) ≤
        properIndexSum (G ⧸ V) * ((1 - (1 : ℚ) / ((p ^ d : ℕ) : ℚ)) / ((p : ℚ) - 1)) := by
      have hle := sum_inv_le_of_injOn_mem I₂prop (fun j => (P.parts j).index)
        ((properIndices (G ⧸ V) ×ˢ Pset).image fun x : ℕ × ℕ => x.1 * x.2)
        (hinj.mono (by simp)) (by
          intro j hj
          have h1 := (Finset.mem_filter.mp hj).1
          have h2 := (Finset.mem_filter.mp hj).2
          have hnle := (Finset.mem_filter.mp h1).2
          refine Finset.mem_image.mpr ⟨(((P.parts j).map (QuotientGroup.mk' V)).index,
            ((P.parts j).subgroupOf V).index), Finset.mem_product.mpr ⟨?_, ?_⟩,
            (index_eq_quotient_mul_inter V (P.parts j)).symm⟩
          · exact mem_properIndices _ h2
          · exact hV_mem_Pset _ (subgroupOf_ne_top_of_not_le V (P.parts j) hnle))
      calc ∑ j ∈ I₂prop, (1 : ℚ) / ((P.parts j).index : ℚ)
          ≤ ∑ x ∈ (properIndices (G ⧸ V) ×ˢ Pset).image (fun x : ℕ × ℕ => x.1 * x.2),
            (1 : ℚ) / (x : ℚ) := hle
        _ ≤ properIndexSum (G ⧸ V) * ∑ x ∈ Pset, (1 : ℚ) / (x : ℚ) :=
            sum_inv_mul_set_le (properIndices (G ⧸ V)) Pset
        _ = properIndexSum (G ⧸ V) * ((1 - (1 : ℚ) / ((p ^ d : ℕ) : ℚ)) / ((p : ℚ) - 1)) := by
          rw [hPset_sum]
    have hpd_gt1 : (1 : ℚ) < ((p ^ d : ℕ) : ℚ) := by
      have : 1 < p ^ d := one_lt_pow₀ hp.one_lt (by omega)
      exact_mod_cast this
    have hrem_pos : 0 < 1 - (1 : ℚ) / ((p ^ d : ℕ) : ℚ) := by
      have : (1 : ℚ) / ((p ^ d : ℕ) : ℚ) < 1 := by rw [div_lt_iff₀ (by linarith)]; linarith
      linarith
    have hdiv_le : (1 - (1 : ℚ) / ((p ^ d : ℕ) : ℚ)) / ((p : ℚ) - 1) ≤
        1 - (1 : ℚ) / ((p ^ d : ℕ) : ℚ) := by
      have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hSig_nonneg : 0 ≤ properIndexSum (G ⧸ V) := properIndexSum_nonneg _
    have hprod_lt : properIndexSum (G ⧸ V) * ((1 - (1 : ℚ) / ((p ^ d : ℕ) : ℚ)) / ((p : ℚ) - 1)) <
        1 - (1 : ℚ) / ((p ^ d : ℕ) : ℚ) := by
      calc properIndexSum (G ⧸ V) * ((1 - (1 : ℚ) / ((p ^ d : ℕ) : ℚ)) / ((p : ℚ) - 1))
          ≤ properIndexSum (G ⧸ V) * (1 - (1 : ℚ) / ((p ^ d : ℕ) : ℚ)) :=
            mul_le_mul_of_nonneg_left hdiv_le hSig_nonneg
        _ < 1 * (1 - (1 : ℚ) / ((p ^ d : ℕ) : ℚ)) :=
            mul_lt_mul_of_pos_right hSig_lt1 hrem_pos
        _ = 1 - (1 : ℚ) / ((p ^ d : ℕ) : ℚ) := one_mul _
    linarith
  · obtain ⟨i₁, hi₁⟩ := Finset.ne_empty_iff_nonempty.mp hI₁
    have hVle1 : V ≤ P.parts i₁ := (Finset.mem_filter.mp hi₁).2
    have hsum1_le : ∑ i ∈ I₁, (1 : ℚ) / ((P.parts i).index : ℚ) ≤ properIndexSum (G ⧸ V) := by
      refine sum_inv_le_of_injOn_mem I₁ (fun i => (P.parts i).index) (properIndices (G ⧸ V))
        (hinj.mono (by simp)) (by
          intro i hi
          have hVi : V ≤ P.parts i := (Finset.mem_filter.mp hi).2
          have hsub : (P.parts i).subgroupOf V = ⊤ := by
            ext ⟨x, hx⟩; simp [Subgroup.mem_subgroupOf, hVi hx]
          have hfac := index_eq_quotient_mul_inter V (P.parts i)
          rw [hsub, Subgroup.index_top, mul_one] at hfac
          rw [hfac]
          apply mem_properIndices
          intro hmap_top
          exact hprop i (Subgroup.index_eq_one.mp (by rw [hfac, hmap_top, Subgroup.index_top])))
    have hsum2_le : ∑ j ∈ I₂, (1 : ℚ) / ((P.parts j).index : ℚ) ≤
        properIndexSum (G ⧸ V) * ((1 - (1 : ℚ) / ((p ^ d : ℕ) : ℚ)) / ((p : ℚ) - 1)) := by
      have hle := sum_inv_le_of_injOn_mem I₂ (fun j => (P.parts j).index)
        ((properIndices (G ⧸ V) ×ˢ Pset).image fun x : ℕ × ℕ => x.1 * x.2)
        (hinj.mono (by simp)) (by
          intro j hj
          have hnle := (Finset.mem_filter.mp hj).2
          refine Finset.mem_image.mpr ⟨(((P.parts j).map (QuotientGroup.mk' V)).index,
            ((P.parts j).subgroupOf V).index), Finset.mem_product.mpr ⟨?_, ?_⟩,
            (index_eq_quotient_mul_inter V (P.parts j)).symm⟩
          · exact mem_properIndices _ (map_ne_top_of_disjoint_normal_part V P hVle1 hnle)
          · exact hV_mem_Pset _ (subgroupOf_ne_top_of_not_le V (P.parts j) hnle))
      calc ∑ j ∈ I₂, (1 : ℚ) / ((P.parts j).index : ℚ)
          ≤ ∑ x ∈ (properIndices (G ⧸ V) ×ˢ Pset).image (fun x : ℕ × ℕ => x.1 * x.2),
            (1 : ℚ) / (x : ℚ) := hle
        _ ≤ properIndexSum (G ⧸ V) * ∑ x ∈ Pset, (1 : ℚ) / (x : ℚ) :=
            sum_inv_mul_set_le (properIndices (G ⧸ V)) Pset
        _ = properIndexSum (G ⧸ V) * ((1 - (1 : ℚ) / ((p ^ d : ℕ) : ℚ)) / ((p : ℚ) - 1)) := by
          rw [hPset_sum]
    have hpd_pos : (0 : ℚ) < ((p ^ d : ℕ) : ℚ) := by
      have : 0 < p ^ d := pow_pos hp.pos d
      exact_mod_cast this
    have hfrac_lt : (1 - (1 : ℚ) / ((p ^ d : ℕ) : ℚ)) / ((p : ℚ) - 1) < 1 / ((p : ℚ) - 1) := by
      apply div_lt_div_of_pos_right _ (by linarith)
      have : (0 : ℚ) < (1 : ℚ) / ((p ^ d : ℕ) : ℚ) := div_pos zero_lt_one hpd_pos
      linarith
    have hSig_nonneg : 0 ≤ properIndexSum (G ⧸ V) := properIndexSum_nonneg _
    by_cases hSig0 : properIndexSum (G ⧸ V) = 0
    · rw [hSig0, zero_mul] at hsum2_le; rw [hSig0] at hsum1_le; linarith
    · have hSig_pos : 0 < properIndexSum (G ⧸ V) := lt_of_le_of_ne hSig_nonneg (Ne.symm hSig0)
      have h1 : properIndexSum (G ⧸ V) * ((1 - (1 : ℚ) / ((p ^ d : ℕ) : ℚ)) / ((p : ℚ) - 1)) <
          properIndexSum (G ⧸ V) * (1 / ((p : ℚ) - 1)) :=
        mul_lt_mul_of_pos_left hfrac_lt hSig_pos
      have h2 : properIndexSum (G ⧸ V) + properIndexSum (G ⧸ V) * (1 / ((p : ℚ) - 1)) =
          properIndexSum (G ⧸ V) * ((p : ℚ) / ((p : ℚ) - 1)) := by
        have hpm1 : (p : ℚ) - 1 ≠ 0 := by linarith
        field_simp; ring
      have h3 : properIndexSum (G ⧸ V) * ((p : ℚ) / ((p : ℚ) - 1)) ≤ 1 := by
        have hpm1_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
        have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
        calc properIndexSum (G ⧸ V) * ((p : ℚ) / ((p : ℚ) - 1))
            ≤ (((p : ℚ) - 1) / (p : ℚ)) * ((p : ℚ) / ((p : ℚ) - 1)) :=
              mul_le_mul_of_nonneg_right hSig (div_nonneg (le_of_lt hp_pos) (le_of_lt hpm1_pos))
          _ = 1 := by field_simp
      linarith

/-! ## Section 2: ENGINE 2 — Extension-Dichotomy, Index-2 Removal, & Deduplicated Coset-Fiber -/

/-- **ENGINE 2A (Extension-Dichotomy Theorem — Golden Ratio Threshold):**
Let `N ◁ G`. If `Σ(N) * (1 + Σ(G/N)) < 1` AND `Σ(G/N) * (1 + Σ(N)) < 1`, then `SatisfiesHS G`. -/
theorem extension_dichotomy_HS.{u, v} {G : Type u} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal]
    (h1 : properIndexSum N * (1 + properIndexSum (G ⧸ N)) < 1)
    (h2 : properIndexSum (G ⧸ N) * (1 + properIndexSum N) < 1) :
    SatisfiesHS.{u, v} G := by
  classical
  intro ι _ P hcard
  by_contra hno
  push Not at hno
  have hinj : Set.InjOn (fun i => (P.parts i).index) (Finset.univ : Finset ι) := by
    intro i _ j _ heq; by_contra hij; exact hno i j hij heq
  have hprop : ∀ i : ι, P.parts i ≠ ⊤ := part_ne_top_of_card_gt_one P hcard
  let I₁ : Finset ι := Finset.univ.filter fun i => N ≤ P.parts i
  let I₂ : Finset ι := Finset.univ.filter fun i => ¬ N ≤ P.parts i
  have hsum_split : ∑ i ∈ I₁, (1 : ℚ) / ((P.parts i).index : ℚ) +
      ∑ j ∈ I₂, (1 : ℚ) / ((P.parts j).index : ℚ) = 1 := by
    have hs := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset ι))
      (p := fun i => N ≤ P.parts i) (f := fun i => (1 : ℚ) / ((P.parts i).index : ℚ))
    rw [exactCovering_sum_inv_index P] at hs; exact hs
  by_cases hI₁ : I₁ = ∅
  · rw [hI₁, Finset.sum_empty, zero_add] at hsum_split
    have hnot1 : 1 ∉ properIndices (G ⧸ N) := by
      intro hmem
      rcases (Finset.mem_filter.mp hmem).2 with ⟨K, hK, hK1⟩
      exact hK (Subgroup.index_eq_one.mp hK1)
    let Qall : Finset ℕ := insert 1 (properIndices (G ⧸ N))
    have hQall_sum : ∑ d ∈ Qall, (1 : ℚ) / (d : ℚ) = 1 + properIndexSum (G ⧸ N) := by
      rw [Finset.sum_insert hnot1]
      simp [properIndexSum]
    have hle := sum_inv_le_of_injOn_mem I₂ (fun j => (P.parts j).index)
      ((Qall ×ˢ properIndices N).image fun x : ℕ × ℕ => x.1 * x.2)
      (hinj.mono (by simp)) (by
        intro j hj
        have hnle := (Finset.mem_filter.mp hj).2
        refine Finset.mem_image.mpr ⟨(((P.parts j).map (QuotientGroup.mk' N)).index,
          ((P.parts j).subgroupOf N).index), Finset.mem_product.mpr ⟨?_, ?_⟩,
          (index_eq_quotient_mul_inter N (P.parts j)).symm⟩
        · by_cases htop : (P.parts j).map (QuotientGroup.mk' N) = ⊤
          · rw [htop, Subgroup.index_top]; exact Finset.mem_insert_self 1 _
          · exact Finset.mem_insert_of_mem (mem_properIndices _ htop)
        · exact mem_properIndices _ (subgroupOf_ne_top_of_not_le N (P.parts j) hnle))
    have hmul := sum_inv_mul_set_le Qall (properIndices N)
    rw [hQall_sum] at hmul
    have hprod_le : (1 : ℚ) ≤ (1 + properIndexSum (G ⧸ N)) * properIndexSum N := by
      calc (1 : ℚ) = ∑ j ∈ I₂, (1 : ℚ) / ((P.parts j).index : ℚ) := hsum_split.symm
        _ ≤ ∑ x ∈ (Qall ×ˢ properIndices N).image (fun x : ℕ × ℕ => x.1 * x.2),
          (1 : ℚ) / (x : ℚ) := hle
        _ ≤ (1 + properIndexSum (G ⧸ N)) * properIndexSum N := hmul
    linarith
  · obtain ⟨i₁, hi₁⟩ := Finset.ne_empty_iff_nonempty.mp hI₁
    have hNle1 : N ≤ P.parts i₁ := (Finset.mem_filter.mp hi₁).2
    have hsum1_le : ∑ i ∈ I₁, (1 : ℚ) / ((P.parts i).index : ℚ) ≤ properIndexSum (G ⧸ N) := by
      refine sum_inv_le_of_injOn_mem I₁ (fun i => (P.parts i).index) (properIndices (G ⧸ N))
        (hinj.mono (by simp)) (by
          intro i hi
          have hNi : N ≤ P.parts i := (Finset.mem_filter.mp hi).2
          have hsub : (P.parts i).subgroupOf N = ⊤ := by
            ext ⟨x, hx⟩; simp [Subgroup.mem_subgroupOf, hNi hx]
          have hfac := index_eq_quotient_mul_inter N (P.parts i)
          rw [hsub, Subgroup.index_top, mul_one] at hfac
          rw [hfac]
          apply mem_properIndices
          intro hmap_top
          exact hprop i (Subgroup.index_eq_one.mp (by rw [hfac, hmap_top, Subgroup.index_top])))
    have hsum2_le : ∑ j ∈ I₂, (1 : ℚ) / ((P.parts j).index : ℚ) ≤
        properIndexSum (G ⧸ N) * properIndexSum N := by
      have hle := sum_inv_le_of_injOn_mem I₂ (fun j => (P.parts j).index)
        ((properIndices (G ⧸ N) ×ˢ properIndices N).image fun x : ℕ × ℕ => x.1 * x.2)
        (hinj.mono (by simp)) (by
          intro j hj
          have hnle := (Finset.mem_filter.mp hj).2
          refine Finset.mem_image.mpr ⟨(((P.parts j).map (QuotientGroup.mk' N)).index,
            ((P.parts j).subgroupOf N).index), Finset.mem_product.mpr ⟨?_, ?_⟩,
            (index_eq_quotient_mul_inter N (P.parts j)).symm⟩
          · exact mem_properIndices _ (map_ne_top_of_disjoint_normal_part N P hNle1 hnle)
          · exact mem_properIndices _ (subgroupOf_ne_top_of_not_le N (P.parts j) hnle))
      exact le_trans hle (sum_inv_mul_set_le (properIndices (G ⧸ N)) (properIndices N))
    linarith

/-- Self-contained proof that any index-2 subgroup is normal. -/
lemma normal_of_index_two {G : Type*} [Group G] [Finite G]
    (M : Subgroup G) (hM : M.index = 2) : M.Normal := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hM_card : 2 * Nat.card M = Nat.card G := by
    have := Subgroup.index_mul_card M; rw [hM] at this; exact this
  constructor
  intro m hm g
  by_cases hg : g ∈ M
  · exact M.mul_mem (M.mul_mem hg hm) (M.inv_mem hg)
  · by_contra hnot
    have hdisj_g : Disjoint (Finset.univ.filter (· ∈ M)) ((Finset.univ.filter (· ∈ M)).image (g *
      ·)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨y, hy, rfl⟩
      apply hg
      have hyM : y ∈ M := (Finset.mem_filter.mp hy).2
      have hgyM : g * y ∈ M := (Finset.mem_filter.mp hx1).2
      have : g = (g * y) * y⁻¹ := by group
      rw [this]; exact M.mul_mem hgyM (M.inv_mem hyM)
    have hunion_g : (Finset.univ.filter (· ∈ M)) ∪ ((Finset.univ.filter (· ∈ M)).image (g * ·)) =
      Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_union_of_disjoint hdisj_g,
          Finset.card_image_of_injective _ (mul_right_injective g),
          ← Nat.card_eq_fintype_card, ← hM_card,
          show (Finset.univ.filter (· ∈ M)).card = Nat.card M by
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]]
      omega
    have hginv : g⁻¹ ∉ M := fun h => hg (by simpa using M.inv_mem h)
    have hmem_u : g * m * g⁻¹ ∈ (Finset.univ.filter (· ∈ M)) ∪
        ((Finset.univ.filter (· ∈ M)).image (g * ·)) := by rw [hunion_g]; exact Finset.mem_univ _
    rcases Finset.mem_union.mp hmem_u with h1 | h2
    · exact hnot (Finset.mem_filter.mp h1).2
    · rcases Finset.mem_image.mp h2 with ⟨y, hy, heq⟩
      have hyM : y ∈ M := (Finset.mem_filter.mp hy).2
      have hmg : m * g⁻¹ = y := by
        have h' : g * (m * g⁻¹) = g * y := by rw [← mul_assoc]; exact heq.symm
        exact mul_left_cancel h'
      apply hginv
      have : g⁻¹ = m⁻¹ * y := by rw [← hmg]; group
      rw [this]; exact M.mul_mem (M.inv_mem hm) hyM

/-- **ENGINE 2B (Index-2 Removal Lemma):**
If `M ≤ G` has index `2` and satisfies HS, then in ANY distinct-index exact covering
of `G` with `|ι| ≥ 2`, NO part can equal `M`! -/
theorem index_two_removal.{u, v} {G : Type u} [Group G] [Finite G]
    (M : Subgroup G) (hM_idx : M.index = 2) (hM_HS : SatisfiesHS.{u, v} M)
    {ι : Type v} [Fintype ι] (P : ExactCovering G ι)
    (hcard : 1 < Fintype.card ι)
    (hdist : ∀ i j : ι, i ≠ j → (P.parts i).index ≠ (P.parts j).index) :
    ∀ i₀ : ι, P.parts i₀ ≠ M := by
  classical
  have : Fintype G := Fintype.ofFinite G
  intro i₀ hMeq
  have : M.Normal := normal_of_index_two M hM_idx
  have hnot_univ : P.reps i₀ • (M : Set G) ≠ Set.univ := by
    intro huniv
    have hM_top : M = ⊤ := by
      ext g; simp only [Subgroup.mem_top, iff_true]
      have : P.reps i₀ * g ∈ P.reps i₀ • (M : Set G) := by rw [huniv]; trivial
      rcases this with ⟨m, hm, heq⟩
      have heq' : P.reps i₀ * m = P.reps i₀ * g := by simpa [smul_eq_mul] using heq
      rwa [mul_left_cancel heq'] at hm
    rw [hM_top, Subgroup.index_top] at hM_idx; omega
  have hex_out : ∃ g₀ : G, g₀ ∉ P.reps i₀ • (M : Set G) := by
    by_contra h; push Not at h
    exact hnot_univ (Set.eq_univ_iff_forall.mpr h)
  rcases hex_out with ⟨g₀, hg₀⟩
  have hcomp_eq : ∀ g : G, g ∉ P.reps i₀ • (M : Set G) ↔ g ∈ g₀ • (M : Set G) := by
    intro g
    have hquot2 : Fintype.card (G ⧸ M) = 2 := by
      rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hM_idx]
    have hneq_q : QuotientGroup.mk' M g₀ ≠ QuotientGroup.mk' M (P.reps i₀) := by
      intro heq
      apply hg₀
      have hdiv : (P.reps i₀)⁻¹ * g₀ ∈ M := by
        rw [← QuotientGroup.ker_mk' M, MonoidHom.mem_ker, map_mul, map_inv, heq, inv_mul_cancel]
      exact ⟨(P.reps i₀)⁻¹ * g₀, hdiv, by simp only [smul_eq_mul]; group⟩
    have hmem_coset : ∀ x y : G, x ∈ y • (M : Set G) ↔ QuotientGroup.mk' M x =
      QuotientGroup.mk' M y := by
      intro x y; constructor
      · rintro ⟨m, hm, rfl⟩
        simp only [smul_eq_mul, map_mul]
        have hm1 : QuotientGroup.mk' M m = 1 := by
          rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk' M]; exact hm
        rw [hm1, mul_one]
      · intro heq
        have hdiv : y⁻¹ * x ∈ M := by
          rw [← QuotientGroup.ker_mk' M, MonoidHom.mem_ker, map_mul, map_inv, heq, inv_mul_cancel]
        exact ⟨y⁻¹ * x, hdiv, by simp only [smul_eq_mul]; group⟩
    rw [hmem_coset g (P.reps i₀), hmem_coset g g₀]
    constructor
    · intro hne
      have hpair : ({QuotientGroup.mk' M g₀, QuotientGroup.mk' M (P.reps i₀)} : Finset (G ⧸ M)) =
        Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_pair hneq_q, hquot2]
      have hmem_u : QuotientGroup.mk' M g ∈ ({QuotientGroup.mk' M g₀,
        QuotientGroup.mk' M (P.reps i₀)} : Finset (G ⧸ M)) := by
        rw [hpair]; exact Finset.mem_univ _
      rcases Finset.mem_insert.mp hmem_u with h1 | h2
      · exact h1
      · exact absurd (Finset.mem_singleton.mp h2) hne
    · intro heq; rw [heq]; exact hneq_q
  let ι' : Type v := {j : ι // j ≠ i₀}
  have hsub_M : ∀ j : ι', P.parts j.val ≤ M := by
    intro ⟨j, hj⟩ x hx
    have h1 : P.reps j ∈ g₀ • (M : Set G) := (hcomp_eq _).mp fun hmem => by
      have hmem' : P.reps j ∈ P.reps i₀ • (P.parts i₀ : Set G) := by rw [hMeq]; exact hmem
      exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i₀) (Set.mem_univ j) hj.symm)
        hmem' ⟨1, (P.parts j).one_mem, by simp [smul_eq_mul]⟩
    have h2 : P.reps j * x ∈ g₀ • (M : Set G) := (hcomp_eq _).mp fun hmem => by
      have hmem' : P.reps j * x ∈ P.reps i₀ • (P.parts i₀ : Set G) := by rw [hMeq]; exact hmem
      exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i₀) (Set.mem_univ j) hj.symm)
        hmem' ⟨x, hx, by simp [smul_eq_mul]⟩
    rcases h1 with ⟨m₁, hm₁, heq1⟩
    rcases h2 with ⟨m₂, hm₂, heq2⟩
    have heq1' : g₀ * m₁ = P.reps j := by simpa [smul_eq_mul] using heq1
    have heq2' : g₀ * m₂ = P.reps j * x := by simpa [smul_eq_mul] using heq2
    have hx_eq : x = m₁⁻¹ * m₂ := by
      have : g₀ * (m₁ * x) = g₀ * m₂ := by rw [← mul_assoc, heq1', heq2']
      have : m₁ * x = m₂ := mul_left_cancel this
      calc x = m₁⁻¹ * (m₁ * x) := by group
        _ = m₁⁻¹ * m₂ := by rw [this]
    rw [hx_eq]; exact M.mul_mem (M.inv_mem hm₁) hm₂
  have hrep_M : ∀ j : ι', g₀⁻¹ * P.reps j.val ∈ M := by
    intro ⟨j, hj⟩
    have h1 : P.reps j ∈ g₀ • (M : Set G) := (hcomp_eq _).mp fun hmem => by
      have hmem' : P.reps j ∈ P.reps i₀ • (P.parts i₀ : Set G) := by rw [hMeq]; exact hmem
      exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i₀) (Set.mem_univ j) hj.symm)
        hmem' ⟨1, (P.parts j).one_mem, by simp [smul_eq_mul]⟩
    rcases h1 with ⟨m₁, hm₁, heq1⟩
    have heq1' : g₀ * m₁ = P.reps j := by simpa [smul_eq_mul] using heq1
    have : g₀⁻¹ * P.reps j = m₁ := by rw [← heq1']; group
    rw [this]; exact hm₁
  let P_M : ExactCovering M ι' :=
    { parts := fun j => (P.parts j.val).subgroupOf M
      reps := fun j => ⟨g₀⁻¹ * P.reps j.val, hrep_M j⟩
      disjoint := by
        intro j₁ _ j₂ _ hne
        rw [Function.onFun, Set.disjoint_left]
        intro m hm₁ hm₂
        rcases hm₁ with ⟨x₁, hx₁, heq1⟩
        rcases hm₂ with ⟨x₂, hx₂, heq2⟩
        have h1val : g₀⁻¹ * P.reps j₁.val * x₁.val = m.val := by
          have := congrArg Subtype.val heq1
          simpa [smul_eq_mul] using this
        have h2val : g₀⁻¹ * P.reps j₂.val * x₂.val = m.val := by
          have := congrArg Subtype.val heq2
          simpa [smul_eq_mul] using this
        have hg1 : g₀ * m.val ∈ P.reps j₁.val • (P.parts j₁.val : Set G) :=
          ⟨x₁.val, hx₁, by simp only [smul_eq_mul]; rw [← h1val]; group⟩
        have hg2 : g₀ * m.val ∈ P.reps j₂.val • (P.parts j₂.val : Set G) :=
          ⟨x₂.val, hx₂, by simp only [smul_eq_mul]; rw [← h2val]; group⟩
        exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ j₁.val) (Set.mem_univ j₂.val)
          (fun h => hne (Subtype.ext h))) hg1 hg2
      covers := by
        ext m
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        have hg : g₀ * m.val ∈ ⋃ i, P.reps i • (P.parts i : Set G) := by rw [P.covers]; trivial
        rcases Set.mem_iUnion.mp hg with ⟨j, x, hx, heq⟩
        have heq' : P.reps j * x = g₀ * m.val := by simpa [smul_eq_mul] using heq
        have hj : j ≠ i₀ := by
          intro hji; subst hji
          have hxM : x ∈ M := by rw [← hMeq]; exact hx
          have hm_in : g₀ * m.val ∈ P.reps j • (M : Set G) := ⟨x, hxM, heq⟩
          exact ((hcomp_eq (g₀ * m.val)).mpr ⟨m.val, m.property, by simp [smul_eq_mul]⟩) hm_in
        refine ⟨⟨j, hj⟩, ⟨x, hsub_M ⟨j, hj⟩ hx⟩, hx, Subtype.ext ?_⟩
        simp only [smul_eq_mul, Subgroup.coe_mul]
        calc g₀⁻¹ * P.reps j * x = g₀⁻¹ * (P.reps j * x) := by group
          _ = g₀⁻¹ * (g₀ * m.val) := by rw [heq']
          _ = m.val := by group }
  have hidx_rel : ∀ j : ι', (P.parts j.val).index = 2 * (P_M.parts j).index := by
    intro j
    have h1 := Subgroup.index_mul_card (P.parts j.val)
    have h2 := Subgroup.index_mul_card (P_M.parts j)
    have h3 := Subgroup.index_mul_card M
    have hcard_eq : Nat.card (P_M.parts j) = Nat.card (P.parts j.val) := by
      refine Nat.card_congr
        { toFun := fun x => ⟨x.val.val, x.property⟩
          invFun := fun y => ⟨⟨y.val, hsub_M j y.property⟩, y.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hpos : 0 < Nat.card (P.parts j.val) := Nat.card_pos
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc (P.parts j.val).index * Nat.card (P.parts j.val) = Nat.card G := h1
      _ = M.index * Nat.card M := h3.symm
      _ = 2 * ((P_M.parts j).index * Nat.card (P_M.parts j)) := by rw [hM_idx, h2]
      _ = (2 * (P_M.parts j).index) * Nat.card (P.parts j.val) := by rw [hcard_eq]; ring
  have hcard_i' : 1 < Fintype.card ι' := by
    have hsum_M := exactCovering_sum_inv_index P_M
    by_contra hle1
    have hcard_eq : Fintype.card ι' = Fintype.card ι - 1 := by
      have hc := Fintype.card_subtype_compl (fun j : ι => j = i₀)
      have hc1 : Fintype.card {j : ι // j = i₀} = 1 := Fintype.card_unique
      dsimp [ι']; omega
    have h1 : Fintype.card ι' = 1 := by omega
    rcases Fintype.card_eq_one_iff.mp h1 with ⟨j, hj⟩
    have hsum1 : (1 : ℚ) / ((P_M.parts j).index : ℚ) = 1 := by
      calc (1 : ℚ) / ((P_M.parts j).index : ℚ)
          = ∑ k : ι', (1 : ℚ) / ((P_M.parts k).index : ℚ) :=
            (Finset.sum_eq_single (f := fun k : ι' => (1 : ℚ) / ((P_M.parts k).index : ℚ)) j
              (fun k _ hkj => absurd (hj k) hkj)
              (fun h => absurd (Finset.mem_univ j) h)).symm
        _ = 1 := hsum_M
    have hidx1 : (P_M.parts j).index = 1 := by
      have hpos : (0 : ℚ) < ((P_M.parts j).index : ℚ) := Nat.cast_pos.mpr (index_pos_of_finite _)
      have : ((P_M.parts j).index : ℚ) = 1 := by field_simp at hsum1; linarith
      exact_mod_cast this
    have hidx2 : (P.parts j.val).index = 2 := by rw [hidx_rel j, hidx1]
    exact hdist j.val i₀ j.property (by rw [hidx2, hMeq, hM_idx])
  obtain ⟨j₁, j₂, hjne, heq⟩ := hM_HS ι' P_M hcard_i'
  exact hdist j₁.val j₂.val (fun h => hjne (Subtype.ext h)) (by rw [hidx_rel j₁, hidx_rel j₂, heq])

/-- Deduplicated Coset-Fiber set `R_d(S, m) = { (m / t) * n | n ∈ S, t | m, t ≤ d }`. -/
def dedupFiberSet (S : Finset ℕ) (m d : ℕ) : Finset ℕ :=
  (S ×ˢ (m.divisors.filter (fun t => t ≤ d))).image (fun p => (m / p.2) * p.1)

/-- Geometry-restricted Coset-Fiber set `R_T(S, m) = { (m / t) * n | n ∈ S, t ∈ T }`. -/
def restrictedFiberSet (S : Finset ℕ) (m : ℕ) (T : Finset ℕ) : Finset ℕ :=
  (S ×ˢ T).image (fun p => (m / p.2) * p.1)

/-- Predicate asserting that `UQ ⊆ Q` is a nonempty uncovered complement left by pairwise disjoint
left cosets of proper subgroups of `Q` with pairwise distinct indices. -/
def IsUncoveredComplement {Q : Type*} [Group Q] (UQ : Finset Q) : Prop :=
  UQ.Nonempty ∧
    ∃ (k : ℕ) (parts : Fin k → Subgroup Q) (reps : Fin k → Q),
      (∀ i, parts i ≠ ⊤) ∧
      (∀ i j, i ≠ j → (parts i).index ≠ (parts j).index) ∧
      (Set.univ : Set (Fin k)).PairwiseDisjoint (fun i => reps i • (parts i : Set Q)) ∧
      (∀ q : Q, q ∉ UQ ↔ ∃ i, q ∈ reps i • (parts i : Set Q))

/-- Allowed fiber sizes `T(Q, UQ) = { t | |Q| : ∃ K ≤ Q, |K| = t ∧ ∃ q, q • K ⊆ UQ }`. -/
noncomputable def allowedFiberSizes (Q : Type*) [Group Q] (UQ : Finset Q) : Finset ℕ :=
  @Finset.filter ℕ (fun t =>
    ∃ (K : Subgroup Q) (q : Q), Nat.card K = t ∧ ∀ x ∈ q • (K : Set Q), x ∈ UQ)
    (fun _ => Classical.propDecidable _) (Nat.card Q).divisors

open scoped Classical in
/-- **ENGINE 2C (Geometry-Restricted Deduplicated Coset-Fiber Criterion):**
Let `N ◁ G` with `G/N` satisfying HS, and `S` a superset of `Ind*(N)`. If for EVERY
uncovered complement `UQ ⊆ G/N`, `∑_{n ∈ R_{T(G/N, UQ)}(S, |G/N|)} 1/n < |UQ| / |G/N|`,
then `G` satisfies HS! -/
theorem dedup_coset_fiber_restricted.{u, v} {G : Type u} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (hQ_HS : SatisfiesHS.{u, v} (G ⧸ N))
    (S : Finset ℕ) (hS : ∀ K : Subgroup N, K ≠ ⊤ → K.index ∈ S)
    (hbound : ∀ UQ : Finset (G ⧸ N), IsUncoveredComplement UQ →
      ∑ n ∈ restrictedFiberSet S (Nat.card (G ⧸ N)) (allowedFiberSizes (G ⧸ N) UQ),
        (1 : ℚ) / (n : ℚ) < (UQ.card : ℚ) / (Nat.card (G ⧸ N) : ℚ)) :
    SatisfiesHS.{u, v} G := by
  classical
  have : Fintype G := Fintype.ofFinite G
  intro ι _ P hcard; by_contra hno
  push Not at hno
  have hinj : Set.InjOn (fun i => (P.parts i).index) (Finset.univ : Finset ι) := by
    intro i _ j _ heq; by_contra hij; exact hno i j hij heq
  have hprop : ∀ i : ι, P.parts i ≠ ⊤ := part_ne_top_of_card_gt_one P hcard
  let I₁ : Finset ι := Finset.univ.filter fun i => N ≤ P.parts i
  let I₂ : Finset ι := Finset.univ.filter fun i => ¬ N ≤ P.parts i
  have hI₂_ne : I₂.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hall : ∀ i : ι, N ≤ P.parts i := by
      intro i; by_contra hnle; have : i ∈ I₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnle⟩
      rw [hempty] at this; exact Finset.notMem_empty i this
    obtain ⟨Q, hQidx⟩ := quotient_exactCovering_of_all_le N P hall
    obtain ⟨i, j, hij, heq⟩ := hQ_HS ι Q hcard
    exact hno i j hij (by rw [← hQidx i, ← hQidx j, heq])
  let π := QuotientGroup.mk' N
  let covQ : Finset (G ⧸ N) := I₁.biUnion fun i =>
    Finset.univ.filter fun q => q ∈ π (P.reps i) • ((P.parts i).map π : Set (G ⧸ N))
  let UQ : Finset (G ⧸ N) := Finset.univ \ covQ
  have hdisj_Q : (I₁ : Set ι).PairwiseDisjoint fun i =>
      Finset.univ.filter fun q : G ⧸ N => q ∈ π (P.reps i) • ((P.parts i).map π : Set (G ⧸ N)) := by
    intro i hi j hj hij; rw [Function.onFun, Finset.disjoint_left]
    intro q hqi hqj
    rcases QuotientGroup.mk'_surjective N q with ⟨g, rfl⟩; have hNi := (Finset.mem_filter.mp hi).2
    have hNj := (Finset.mem_filter.mp hj).2
    have h1 : g ∈ P.reps i • (P.parts i : Set G) := by
      rcases (Finset.mem_filter.mp hqi).2 with ⟨_, ⟨h, hh, rfl⟩, heq⟩
      have heq' : π (P.reps i) * π h = π g := by simpa [π, smul_eq_mul] using heq
      have hdiv : (P.reps i * h)⁻¹ * g ∈ N := by
        rw [← QuotientGroup.ker_mk' N, MonoidHom.mem_ker, map_mul, map_inv, map_mul]
        change (π (P.reps i) * π h)⁻¹ * π g = 1; rw [heq', inv_mul_cancel]
      exact ⟨h * ((P.reps i * h)⁻¹ * g), (P.parts i).mul_mem hh (hNi hdiv),
        by simp only [smul_eq_mul]; group⟩
    have h2 : g ∈ P.reps j • (P.parts j : Set G) := by
      rcases (Finset.mem_filter.mp hqj).2 with ⟨_, ⟨h, hh, rfl⟩, heq⟩
      have heq' : π (P.reps j) * π h = π g := by simpa [π, smul_eq_mul] using heq
      have hdiv : (P.reps j * h)⁻¹ * g ∈ N := by
        rw [← QuotientGroup.ker_mk' N, MonoidHom.mem_ker, map_mul, map_inv, map_mul]
        change (π (P.reps j) * π h)⁻¹ * π g = 1; rw [heq', inv_mul_cancel]
      exact ⟨h * ((P.reps j * h)⁻¹ * g), (P.parts j).mul_mem hh (hNj hdiv),
        by simp only [smul_eq_mul]; group⟩
    exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i) (Set.mem_univ j) hij) h1 h2
  have hcovQ_card : (covQ.card : ℚ) / (Nat.card (G ⧸ N) : ℚ) =
      ∑ i ∈ I₁, (1 : ℚ) / ((P.parts i).index : ℚ) := by
    rw [Finset.card_biUnion hdisj_Q, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hNi := (Finset.mem_filter.mp hi).2
    have hcos_card : (Finset.univ.filter fun q : G ⧸ N =>
        q ∈ π (P.reps i) • ((P.parts i).map π : Set (G ⧸ N))).card =
        Nat.card ((P.parts i).map π) := by
      have hsub : (Finset.univ.filter fun q : G ⧸ N => q ∈ (P.parts i).map π).card =
          Nat.card ((P.parts i).map π) := by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [← hsub]
      refine Finset.card_bij (fun q _ => (π (P.reps i))⁻¹ * q) ?_ ?_ ?_
      · intro q hq; rcases (Finset.mem_filter.mp hq).2 with ⟨x, hx, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [smul_eq_mul] using hx⟩
      · intro q₁ _ q₂ _ heq; exact mul_left_cancel heq
      · intro x hx
        exact ⟨π (P.reps i) * x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨x, (Finset.mem_filter.mp hx).2, by simp [smul_eq_mul]⟩⟩, by group⟩
    rw [hcos_card]; have hsub_top : (P.parts i).subgroupOf N = ⊤ := by
      ext ⟨x, hx⟩; simp [Subgroup.mem_subgroupOf, hNi hx]
    have hidx_eq : (P.parts i).index = ((P.parts i).map π).index := by
      have := index_eq_quotient_mul_inter N (P.parts i)
      rw [hsub_top, Subgroup.index_top, mul_one] at this; exact this
    rw [hidx_eq]
    have hlag : (((P.parts i).map π).index : ℚ) * (Nat.card ((P.parts i).map π) : ℚ) =
        (Nat.card (G ⧸ N) : ℚ) := by exact_mod_cast Subgroup.index_mul_card ((P.parts i).map π)
    have hpos1 : (0 : ℚ) < (Nat.card (G ⧸ N) : ℚ) := Nat.cast_pos.mpr Nat.card_pos
    have hpos2 : (0 : ℚ) < (((P.parts i).map π).index : ℚ) := Nat.cast_pos.mpr
      (index_pos_of_finite _)
    field_simp; linarith
  have hUQ_eq : (UQ.card : ℚ) / (Nat.card (G ⧸ N) : ℚ) =
      ∑ j ∈ I₂, (1 : ℚ) / ((P.parts j).index : ℚ) := by
    have hsplit : ∑ i ∈ I₁, (1 : ℚ) / ((P.parts i).index : ℚ) +
        ∑ j ∈ I₂, (1 : ℚ) / ((P.parts j).index : ℚ) = 1 := by
      have hs := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset ι))
        (p := fun i => N ≤ P.parts i) (f := fun i => (1 : ℚ) / ((P.parts i).index : ℚ))
      rw [exactCovering_sum_inv_index P] at hs; exact hs
    have hUQ : UQ.card + covQ.card = Nat.card (G ⧸ N) := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ covQ)
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at this; exact this
    have hQpos : (0 : ℚ) < (Nat.card (G ⧸ N) : ℚ) := Nat.cast_pos.mpr Nat.card_pos
    have hsumQ : (UQ.card : ℚ) / (Nat.card (G ⧸ N) : ℚ) +
        (covQ.card : ℚ) / (Nat.card (G ⧸ N) : ℚ) = 1 := by
      rw [← add_div, div_eq_one_iff_eq (ne_of_gt hQpos)]
      exact_mod_cast hUQ
    linarith
  have hUQ_ne : UQ.Nonempty := by
    have hpos : (0 : ℚ) < (UQ.card : ℚ) / (Nat.card (G ⧸ N) : ℚ) := by
      rw [hUQ_eq]; exact Finset.sum_pos (fun j _ =>
        div_pos zero_lt_one (Nat.cast_pos.mpr (index_pos_of_finite (P.parts j)))) hI₂_ne
    have hQpos : (0 : ℚ) < (Nat.card (G ⧸ N) : ℚ) := Nat.cast_pos.mpr Nat.card_pos
    have hcpos : (0 : ℚ) < (UQ.card : ℚ) := by
      by_contra hle; push Not at hle; have : (UQ.card : ℚ) / (Nat.card (G ⧸ N) : ℚ) ≤
        0 := div_nonpos_of_nonpos_of_nonneg hle (le_of_lt hQpos)
      linarith
    exact Finset.card_pos.mp (by exact_mod_cast hcpos)
  have hunc : IsUncoveredComplement UQ := by
    refine ⟨hUQ_ne, I₁.card, ?_⟩
    let eI : Fin I₁.card ≃ {i : ι // i ∈ I₁} := (Fintype.equivFinOfCardEq
      (Fintype.card_coe I₁)).symm
    refine ⟨fun k => (P.parts (eI k).val).map π, fun k => π (P.reps (eI k).val), ?_, ?_, ?_, ?_⟩
    · intro k htop
      dsimp only at htop
      have hNi := (Finset.mem_filter.mp (eI k).property).2
      have hsub : (P.parts (eI k).val).subgroupOf N = ⊤ := by
        ext ⟨x, hx⟩; simp [Subgroup.mem_subgroupOf, hNi hx]
      have hfac := index_eq_quotient_mul_inter N (P.parts (eI k).val)
      rw [hsub, Subgroup.index_top, mul_one] at hfac
      change (P.parts (eI k).val).index = ((P.parts (eI k).val).map π).index at hfac
      rw [htop, Subgroup.index_top] at hfac
      exact hprop (eI k).val (Subgroup.index_eq_one.mp hfac)
    · intro k₁ k₂ hne heq
      have hne' : (eI k₁).val ≠ (eI k₂).val := fun h => hne (eI.injective (Subtype.ext h))
      have hidx : ∀ k : Fin I₁.card, (P.parts (eI k).val).index =
        ((P.parts (eI k).val).map π).index := by
        intro k; have hNi := (Finset.mem_filter.mp (eI k).property).2
        have hsub : (P.parts (eI k).val).subgroupOf N = ⊤ := by
          ext ⟨x, hx⟩; simp [Subgroup.mem_subgroupOf, hNi hx]
        have hfac := index_eq_quotient_mul_inter N (P.parts (eI k).val)
        rw [hsub, Subgroup.index_top, mul_one] at hfac; exact hfac
      exact hno (eI k₁).val (eI k₂).val hne' (by rw [hidx k₁, hidx k₂, heq])
    · intro k₁ _ k₂ _ hne
      rw [Function.onFun, Set.disjoint_left]; intro q h1 h2
      have hne' : (eI k₁).val ≠ (eI k₂).val := fun h => hne (eI.injective (Subtype.ext h))
      have hd := hdisj_Q (eI k₁).property (eI k₂).property hne'
      exact Finset.disjoint_left.mp hd
        (Finset.mem_filter.mpr ⟨Finset.mem_univ q, h1⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ q, h2⟩)
    · intro q
      simp only [UQ, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, covQ, Finset.mem_biUnion,
        Finset.mem_filter]
      constructor
      · rintro ⟨i, hi, hqi⟩
        refine ⟨eI.symm ⟨i, hi⟩, ?_⟩
        simpa using hqi
      · rintro ⟨k, hk⟩
        exact ⟨(eI k).val, (eI k).property, hk⟩
  have hmem_I₂ : ∀ j ∈ I₂, (P.parts j).index ∈
      restrictedFiberSet S (Nat.card (G ⧸ N)) (allowedFiberSizes (G ⧸ N) UQ) := by
    intro j hj
    have hnle := (Finset.mem_filter.mp hj).2
    let Kj := (P.parts j).map π
    have hKj_sub : ∀ q ∈ π (P.reps j) • (Kj : Set (G ⧸ N)), q ∈ UQ := by
      intro q hq
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ q, ?_⟩
      intro hcov
      rcases Finset.mem_biUnion.mp hcov with ⟨i, hi, hqi⟩
      have hNi := (Finset.mem_filter.mp hi).2
      have hij : i ≠ j := fun heq => hnle (heq ▸ hNi)
      rcases hq with ⟨_, ⟨h₂, hh₂, rfl⟩, hq2⟩
      have hpt2 : P.reps j * h₂ ∈ P.reps j • (P.parts j : Set G) := ⟨h₂, hh₂, by simp [smul_eq_mul]⟩
      have hq_eq : π (P.reps j * h₂) = q := by simpa [π, smul_eq_mul, map_mul] using hq2
      rcases (Finset.mem_filter.mp hqi).2 with ⟨_, ⟨h₁, hh₁, rfl⟩, hq1⟩
      have hq1' : π (P.reps i) * π h₁ = q := by simpa [smul_eq_mul] using hq1
      have hdiv : (P.reps i * h₁)⁻¹ * (P.reps j * h₂) ∈ N := by
        rw [← QuotientGroup.ker_mk' N, MonoidHom.mem_ker, map_mul, map_inv, map_mul]
        change (π (P.reps i) * π h₁)⁻¹ * π (P.reps j * h₂) = 1
        rw [hq1', hq_eq, inv_mul_cancel]
      have hpt1 : P.reps j * h₂ ∈ P.reps i • (P.parts i : Set G) :=
        ⟨h₁ * ((P.reps i * h₁)⁻¹ * (P.reps j * h₂)), (P.parts i).mul_mem hh₁ (hNi hdiv),
          by simp only [smul_eq_mul]; group⟩
      exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i) (Set.mem_univ j) hij) hpt1 hpt2
    have hT : Nat.card Kj ∈ allowedFiberSizes (G ⧸ N) UQ := by
      rw [allowedFiberSizes, Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨Subgroup.card_subgroup_dvd_card Kj, Nat.ne_of_gt Nat.card_pos⟩,
        Kj, π (P.reps j), rfl, hKj_sub⟩
    have hidx_K : Kj.index = Nat.card (G ⧸ N) / Nat.card Kj := by
      have hlag := Subgroup.index_mul_card Kj
      have hpos : 0 < Nat.card Kj := Nat.card_pos
      exact (Nat.div_eq_of_eq_mul_left hpos hlag.symm).symm
    refine Finset.mem_image.mpr ⟨(((P.parts j).subgroupOf N).index, Nat.card Kj),
      Finset.mem_product.mpr ⟨hS _ (subgroupOf_ne_top_of_not_le N (P.parts j) hnle), hT⟩, ?_⟩
    dsimp only
    rw [← hidx_K]
    exact (index_eq_quotient_mul_inter N (P.parts j)).symm
  have hle := sum_inv_le_of_injOn_mem I₂ (fun j => (P.parts j).index)
    (restrictedFiberSet S (Nat.card (G ⧸ N)) (allowedFiberSizes (G ⧸ N) UQ))
    (hinj.mono (by simp)) hmem_I₂
  have hlt := hbound UQ hunc
  linarith

open scoped Classical in
/-- **ENGINE 2D (Unrestricted Deduplicated Coset-Fiber Criterion):**
Specializes `dedup_coset_fiber_restricted` to `dedupFiberSet` using only `|K| ≤ |UQ|`,
evaluated solely at divisors `d | |G/N|`! -/
theorem dedup_coset_fiber_criterion.{u, v} {G : Type u} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (hQ_HS : SatisfiesHS.{u, v} (G ⧸ N))
    (S : Finset ℕ) (hS : ∀ K : Subgroup N, K ≠ ⊤ → K.index ∈ S)
    (hdiv : ∀ d ∈ (Nat.card (G ⧸ N)).divisors,
      ∑ n ∈ dedupFiberSet S (Nat.card (G ⧸ N)) d, (1 : ℚ) / (n : ℚ) <
        (d : ℚ) / (Nat.card (G ⧸ N) : ℚ)) :
    SatisfiesHS.{u, v} G := by
  classical
  have : Fintype G := Fintype.ofFinite G
  apply dedup_coset_fiber_restricted N hQ_HS S hS
  intro UQ hunc
  have hT_sub : allowedFiberSizes (G ⧸ N) UQ ⊆ (Nat.card (G ⧸ N)).divisors.filter (· ≤
    UQ.card) := by
    intro t ht
    rw [allowedFiberSizes, Finset.mem_filter] at ht
    rcases ht with ⟨hdvd, K, q, rfl, hsub⟩
    refine Finset.mem_filter.mpr ⟨hdvd, ?_⟩
    have hcos_card : (Finset.univ.filter fun x : G ⧸ N => x ∈ q • (K : Set (G ⧸ N))).card =
      Nat.card K := by
      have h1 : (Finset.univ.filter fun x : G ⧸ N => x ∈ K).card = Nat.card K := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [← h1]
      refine Finset.card_bij (fun x _ => q⁻¹ * x) ?_ ?_ ?_
      · intro x hx; rcases (Finset.mem_filter.mp hx).2 with ⟨k, hk, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [smul_eq_mul] using hk⟩
      · intro x₁ _ x₂ _ heq; exact mul_left_cancel heq
      · intro k hk
        exact ⟨q * k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨k, (Finset.mem_filter.mp hk).2, by simp [smul_eq_mul]⟩⟩, by group⟩
    rw [← hcos_card]
    exact Finset.card_le_card (fun x hx => hsub x (Finset.mem_filter.mp hx).2)
  have hne_div : ((Nat.card (G ⧸ N)).divisors.filter (· ≤ UQ.card)).Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr (Nat.ne_of_gt Nat.card_pos),
      Finset.card_pos.mpr hunc.1⟩⟩
  obtain ⟨d, hd_mem, hd_max⟩ := Finset.exists_max_image _ id hne_div
  have hd_div : d ∈ (Nat.card (G ⧸ N)).divisors := (Finset.mem_filter.mp hd_mem).1
  have hd_le : d ≤ UQ.card := (Finset.mem_filter.mp hd_mem).2
  have hsub_fib : restrictedFiberSet S (Nat.card (G ⧸ N)) (allowedFiberSizes (G ⧸ N) UQ) ⊆
      dedupFiberSet S (Nat.card (G ⧸ N)) d := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨⟨a, t⟩, hat, rfl⟩
    rcases Finset.mem_product.mp hat with ⟨ha, ht⟩
    have ht' := hT_sub ht
    have htd : t ≤ d := hd_max t ht'
    exact Finset.mem_image.mpr ⟨(a, t), Finset.mem_product.mpr ⟨ha,
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht').1, htd⟩⟩, rfl⟩
  have hsum_le : ∑ n ∈ restrictedFiberSet S (Nat.card (G ⧸ N)) (allowedFiberSizes (G ⧸ N) UQ),
      (1 : ℚ) / (n : ℚ) ≤ ∑ n ∈ dedupFiberSet S (Nat.card (G ⧸ N)) d, (1 : ℚ) / (n : ℚ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_fib (fun _ _ _ => inv_nat_nonneg _)
  have hQpos : (0 : ℚ) < (Nat.card (G ⧸ N) : ℚ) := Nat.cast_pos.mpr Nat.card_pos
  have hfrac_le : (d : ℚ) / (Nat.card (G ⧸ N) : ℚ) ≤ (UQ.card : ℚ) / (Nat.card (G ⧸ N) : ℚ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hd_le) (le_of_lt hQpos)
  linarith [hdiv d hd_div]

end Wave4HS

end

end Papers.hs_towers_and_extensions
