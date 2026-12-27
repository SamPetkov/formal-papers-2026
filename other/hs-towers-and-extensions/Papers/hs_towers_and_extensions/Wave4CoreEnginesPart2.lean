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

public import Papers.hs_towers_and_extensions.Wave4CoreEnginesPart1

/-!
# Wave 4 Core Engines (Part 2: p-Group Lifting, Pair Bans, Compositional Monoid)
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


/-! ## Section 3: ENGINE 3 — Arbitrary `p`-Group Quotient Lifting (ZERO Menon!) -/

/-- Exact tail-density inequality for powers of a prime `p`:
For any `p` prime, `m : ℕ`, and rational `θ > 0`,
`∑_{k ∈ [0, m], 1 ≤ θ * p^k} 1 / p^k < (p / (p - 1)) * θ`. -/
theorem p_group_tail_density_lt (p : ℕ) (hp : p.Prime) (m : ℕ) {θ : ℚ}
    (hθ_pos : 0 < θ) :
    ∑ k ∈ (Finset.range (m + 1)).filter (fun k => (1 : ℚ) ≤ θ * ((p ^ k : ℕ) : ℚ)),
        (1 : ℚ) / ((p ^ k : ℕ) : ℚ) < ((p : ℚ) / ((p : ℚ) - 1)) * θ := by
  classical
  have hp1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
  have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
  have hpm1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have hratio_pos : (0 : ℚ) < (p : ℚ) / ((p : ℚ) - 1) := div_pos hp_pos hpm1
  set S : Finset ℕ := (Finset.range (m + 1)).filter (fun k => (1 : ℚ) ≤ θ * ((p ^ k : ℕ) : ℚ))
  by_cases hS : S = ∅
  · rw [hS, Finset.sum_empty]
    exact mul_pos hratio_pos hθ_pos
  · obtain ⟨c, hc_mem, hc_min⟩ := Finset.exists_min_image S id (Finset.ne_empty_iff_nonempty.mp hS)
    have hc_cond : (1 : ℚ) ≤ θ * ((p ^ c : ℕ) : ℚ) := (Finset.mem_filter.mp hc_mem).2
    have hpc_pos : (0 : ℚ) < ((p ^ c : ℕ) : ℚ) := by
      have : 0 < p ^ c := pow_pos hp.pos c
      exact_mod_cast this
    have hinv_le : (1 : ℚ) / ((p ^ c : ℕ) : ℚ) ≤ θ := by
      rw [div_le_iff₀ hpc_pos]; linarith
    have hsub : S ⊆ Finset.Icc c m := by
      intro k hk
      rw [Finset.mem_Icc]
      exact ⟨hc_min k hk, Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)⟩
    have hsum_icc : ∑ k ∈ Finset.Icc c m, (1 : ℚ) / ((p ^ k : ℕ) : ℚ) <
        ((p : ℚ) / ((p : ℚ) - 1)) * ((1 : ℚ) / ((p ^ c : ℕ) : ℚ)) := by
      have hgeom : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), (1 : ℚ) / ((p ^ j : ℕ) : ℚ) =
          ((p : ℚ) - (1 : ℚ) / ((p ^ n : ℕ) : ℚ)) / ((p : ℚ) - 1) := by
        intro n; induction n with
        | zero =>
          have hpm1_ne : (p : ℚ) - 1 ≠ 0 := ne_of_gt hpm1
          rw [Finset.sum_range_one]
          simp only [pow_zero, Nat.cast_one, div_one]
          field_simp
        | succ r ih =>
          rw [Finset.sum_range_succ, ih]
          have hpm1_ne : (p : ℚ) - 1 ≠ 0 := ne_of_gt hpm1
          have hp_ne : (p : ℚ) ≠ 0 := ne_of_gt hp_pos
          push_cast; field_simp; ring
      have hcm : c ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hc_mem).1)
      have hshift : ∑ k ∈ Finset.Icc c m, (1 : ℚ) / ((p ^ k : ℕ) : ℚ) =
          ((1 : ℚ) / ((p ^ c : ℕ) : ℚ)) *
            ∑ j ∈ Finset.range (m - c + 1), (1 : ℚ) / ((p ^ j : ℕ) : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ => k - c) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
        · intro k₁ hk₁ k₂ hk₂ heq
          rw [Finset.mem_Icc] at hk₁ hk₂; omega
        · intro j hj
          rw [Finset.mem_range] at hj
          refine ⟨c + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          rw [Finset.mem_Icc] at hk
          have hpow : p ^ k = p ^ c * p ^ (k - c) := by
            rw [← pow_add, Nat.add_sub_of_le hk.1]
          rw [hpow]; push_cast; ring
      rw [hshift, hgeom (m - c)]
      have htail_pos : (0 : ℚ) < (1 : ℚ) / ((p ^ (m - c) : ℕ) : ℚ) :=
        div_pos zero_lt_one (Nat.cast_pos.mpr (pow_pos hp.pos (m - c)))
      have hlt : ((p : ℚ) - (1 : ℚ) / ((p ^ (m - c) : ℕ) : ℚ)) / ((p : ℚ) - 1) <
          (p : ℚ) / ((p : ℚ) - 1) := by
        apply div_lt_div_of_pos_right _ hpm1; linarith
      calc ((1 : ℚ) / ((p ^ c : ℕ) : ℚ)) *
              (((p : ℚ) - (1 : ℚ) / ((p ^ (m - c) : ℕ) : ℚ)) / ((p : ℚ) - 1))
          < ((1 : ℚ) / ((p ^ c : ℕ) : ℚ)) * ((p : ℚ) / ((p : ℚ) - 1)) :=
            mul_lt_mul_of_pos_left hlt (div_pos zero_lt_one hpc_pos)
        _ = ((p : ℚ) / ((p : ℚ) - 1)) * ((1 : ℚ) / ((p ^ c : ℕ) : ℚ)) := mul_comm _ _
    calc ∑ k ∈ S, (1 : ℚ) / ((p ^ k : ℕ) : ℚ)
        ≤ ∑ k ∈ Finset.Icc c m, (1 : ℚ) / ((p ^ k : ℕ) : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => inv_nat_nonneg (p ^ k)
      _ < ((p : ℚ) / ((p : ℚ) - 1)) * ((1 : ℚ) / ((p ^ c : ℕ) : ℚ)) := hsum_icc
      _ ≤ ((p : ℚ) / ((p : ℚ) - 1)) * θ := mul_le_mul_of_nonneg_left hinv_le (le_of_lt hratio_pos)

/-- **ENGINE 3 MASTER THEOREM (Arbitrary `p`-Group Quotient Lifting):**
Let `N ◁ G` with `G/N` a finite `p`-group (`|G/N| = p^m`, `p` prime, arbitrary `m : ℕ`)
satisfying HS (true for all finite `p`-groups by BFF 1987, ZERO dependence on Menon!).
If `Σ(N) ≤ (p - 1) / p`, then `SatisfiesHS G`! -/
theorem p_group_quotient_lifting_HS.{u, v} {G : Type u} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (p m : ℕ) (hp : p.Prime)
    (hQcard : Nat.card (G ⧸ N) = p ^ m) (hQ_HS : SatisfiesHS.{u, v} (G ⧸ N))
    (hSigN : properIndexSum N ≤ ((p : ℚ) - 1) / (p : ℚ)) :
    SatisfiesHS.{u, v} G := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hp1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
  have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
  have hpm1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  intro ι _ P hcard
  by_contra hno
  push Not at hno
  have hinj : Set.InjOn (fun i => (P.parts i).index) (Finset.univ : Finset ι) := by
    intro i _ j _ heq; by_contra hij; exact hno i j hij heq
  let I₁ : Finset ι := Finset.univ.filter fun i => N ≤ P.parts i
  let I₂ : Finset ι := Finset.univ.filter fun i => ¬ N ≤ P.parts i
  have hI₂_ne : I₂.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hall : ∀ i : ι, N ≤ P.parts i := by
      intro i; by_contra hnle
      have : i ∈ I₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnle⟩
      rw [hempty] at this; exact Finset.notMem_empty i this
    obtain ⟨Q, hQidx⟩ := quotient_exactCovering_of_all_le N P hall
    obtain ⟨i, j, hij, heq⟩ := hQ_HS ι Q hcard
    exact hno i j hij (by rw [← hQidx i, ← hQidx j, heq])
  let π := QuotientGroup.mk' N
  let covQ : Finset (G ⧸ N) := I₁.biUnion fun i =>
    Finset.univ.filter fun q => q ∈ π (P.reps i) • ((P.parts i).map π : Set (G ⧸ N))
  let UQ : Finset (G ⧸ N) := Finset.univ \ covQ
  have hcovQ_card : (covQ.card : ℚ) / (Nat.card (G ⧸ N) : ℚ) =
      ∑ i ∈ I₁, (1 : ℚ) / ((P.parts i).index : ℚ) := by
    have hdisj : (I₁ : Set ι).PairwiseDisjoint fun i =>
        Finset.univ.filter fun q : G ⧸ N => q ∈ π (P.reps i) • ((P.parts i).map π : Set
          (G ⧸ N)) := by
      intro i hi j hj hij
      rw [Function.onFun, Finset.disjoint_left]
      intro q hqi hqj
      rcases QuotientGroup.mk'_surjective N q with ⟨g, rfl⟩
      have hNi := (Finset.mem_filter.mp hi).2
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
    rw [Finset.card_biUnion hdisj, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hNi := (Finset.mem_filter.mp hi).2
    have hcos_card : (Finset.univ.filter fun q : G ⧸ N =>
        q ∈ π (P.reps i) • ((P.parts i).map π : Set (G ⧸ N))).card =
        Nat.card ((P.parts i).map π) := by
      have hsub : (Finset.univ.filter fun q : G ⧸ N => q ∈ (P.parts i).map π).card =
          Nat.card ((P.parts i).map π) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [← hsub]
      refine Finset.card_bij (fun q _ => (π (P.reps i))⁻¹ * q) ?_ ?_ ?_
      · intro q hq; rcases (Finset.mem_filter.mp hq).2 with ⟨x, hx, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [smul_eq_mul] using hx⟩
      · intro q₁ _ q₂ _ heq; exact mul_left_cancel heq
      · intro x hx
        exact ⟨π (P.reps i) * x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨x, (Finset.mem_filter.mp hx).2, by simp [smul_eq_mul]⟩⟩, by group⟩
    rw [hcos_card]
    have hsub_top : (P.parts i).subgroupOf N = ⊤ := by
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
  let θ : ℚ := (UQ.card : ℚ) / (Nat.card (G ⧸ N) : ℚ)
  have hθ_eq : θ = ∑ j ∈ I₂, (1 : ℚ) / ((P.parts j).index : ℚ) := by
    have hsplit : ∑ i ∈ I₁, (1 : ℚ) / ((P.parts i).index : ℚ) +
        ∑ j ∈ I₂, (1 : ℚ) / ((P.parts j).index : ℚ) = 1 := by
      have hs := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset ι))
        (p := fun i => N ≤ P.parts i) (f := fun i => (1 : ℚ) / ((P.parts i).index : ℚ))
      rw [exactCovering_sum_inv_index P] at hs; exact hs
    have hUQ : UQ.card + covQ.card = Nat.card (G ⧸ N) := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ covQ)
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at this
      exact this
    have hQpos : (0 : ℚ) < (Nat.card (G ⧸ N) : ℚ) := Nat.cast_pos.mpr Nat.card_pos
    have hsumQ : θ + (covQ.card : ℚ) / (Nat.card (G ⧸ N) : ℚ) = 1 := by
      dsimp [θ]; rw [← add_div, div_eq_one_iff_eq (ne_of_gt hQpos)]
      exact_mod_cast hUQ
    linarith
  have hθ_pos : 0 < θ := by
    rw [hθ_eq]
    exact Finset.sum_pos (fun j _ =>
      div_pos zero_lt_one (Nat.cast_pos.mpr (index_pos_of_finite (P.parts j)))) hI₂_ne
  have hgeom : ∀ j ∈ I₂, (1 : ℚ) ≤ θ * (((P.parts j).map π).index : ℚ) := by
    intro j hj
    have hnle := (Finset.mem_filter.mp hj).2
    let Cj : Finset (G ⧸ N) := Finset.univ.filter fun q =>
      q ∈ π (P.reps j) • ((P.parts j).map π : Set (G ⧸ N))
    have hsub : Cj ⊆ UQ := by
      intro q hq
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ q, ?_⟩
      intro hcov
      rcases Finset.mem_biUnion.mp hcov with ⟨i, hi, hqi⟩
      have hNi := (Finset.mem_filter.mp hi).2
      have hij : i ≠ j := fun heq => hnle (heq ▸ hNi)
      rcases (Finset.mem_filter.mp hq).2 with ⟨_, ⟨h₂, hh₂, rfl⟩, hq2⟩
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
    have hCj_card : Cj.card = Nat.card ((P.parts j).map π) := by
      have hsub2 : (Finset.univ.filter fun q : G ⧸ N => q ∈ (P.parts j).map π).card =
          Nat.card ((P.parts j).map π) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [← hsub2]
      refine Finset.card_bij (fun q _ => (π (P.reps j))⁻¹ * q) ?_ ?_ ?_
      · intro q hq; rcases (Finset.mem_filter.mp hq).2 with ⟨x, hx, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [smul_eq_mul] using hx⟩
      · intro q₁ _ q₂ _ heq; exact mul_left_cancel heq
      · intro x hx
        exact ⟨π (P.reps j) * x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨x, (Finset.mem_filter.mp hx).2, by simp [smul_eq_mul]⟩⟩, by group⟩
    have hle_card : Nat.card ((P.parts j).map π) ≤ UQ.card := hCj_card ▸ Finset.card_le_card hsub
    have hlag : (((P.parts j).map π).index : ℚ) * (Nat.card ((P.parts j).map π) : ℚ) =
        (Nat.card (G ⧸ N) : ℚ) := by exact_mod_cast Subgroup.index_mul_card ((P.parts j).map π)
    have hQpos : (0 : ℚ) < (Nat.card (G ⧸ N) : ℚ) := Nat.cast_pos.mpr Nat.card_pos
    have hle_q : (Nat.card ((P.parts j).map π) : ℚ) ≤ (UQ.card : ℚ) := by exact_mod_cast hle_card
    dsimp [θ]
    rw [div_mul_eq_mul_div, le_div_iff₀ hQpos, one_mul]
    have hidx_pos : (0 : ℚ) ≤ (((P.parts j).map π).index : ℚ) := Nat.cast_nonneg _
    calc (Nat.card (G ⧸ N) : ℚ)
        = (Nat.card ((P.parts j).map π) : ℚ) * (((P.parts j).map π).index : ℚ) := by
            rw [mul_comm]; exact hlag.symm
      _ ≤
        (UQ.card : ℚ) * (((P.parts j).map π).index : ℚ) := mul_le_mul_of_nonneg_right hle_q hidx_pos
  let Kset : Finset ℕ := ((Finset.range (m + 1)).filter (fun k => (1 : ℚ) ≤
    θ * ((p ^ k : ℕ) : ℚ))).image (fun k => p ^ k)
  have hKset_sum : ∑ d ∈ Kset, (1 : ℚ) / (d : ℚ) < ((p : ℚ) / ((p : ℚ) - 1)) * θ := by
    rw [Finset.sum_image]
    · exact p_group_tail_density_lt p hp m hθ_pos
    · intro a _ b _ heq; exact Nat.pow_right_injective hp.two_le heq
  have hθ_le_prod : θ ≤ (∑ d ∈ Kset, (1 : ℚ) / (d : ℚ)) * properIndexSum N := by
    rw [hθ_eq]
    have hle := sum_inv_le_of_injOn_mem I₂ (fun j => (P.parts j).index)
      ((Kset ×ˢ properIndices N).image fun x : ℕ × ℕ => x.1 * x.2)
      (hinj.mono (by simp)) (by
        intro j hj
        have hnle := (Finset.mem_filter.mp hj).2
        refine Finset.mem_image.mpr ⟨(((P.parts j).map π).index, ((P.parts j).subgroupOf N).index),
          Finset.mem_product.mpr ⟨?_, ?_⟩, (index_eq_quotient_mul_inter N (P.parts j)).symm⟩
        · have hdvd : ((P.parts j).map π).index ∣ p ^ m := hQcard ▸ Subgroup.index_dvd_card _
          rcases (Nat.dvd_prime_pow hp).mp hdvd with ⟨k, hkm, hk⟩
          refine Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            ?_⟩, hk.symm⟩
          have hg := hgeom j hj; rw [hk] at hg; exact hg
        · exact mem_properIndices _ (subgroupOf_ne_top_of_not_le N (P.parts j) hnle))
    exact le_trans hle (sum_inv_mul_set_le Kset (properIndices N))
  have hSigN_nonneg : 0 ≤ properIndexSum N := properIndexSum_nonneg _
  by_cases hN0 : properIndexSum N = 0
  · rw [hN0, mul_zero] at hθ_le_prod; linarith
  · have hNpos : 0 < properIndexSum N := lt_of_le_of_ne hSigN_nonneg (Ne.symm hN0)
    have hlt : (∑ d ∈ Kset, (1 : ℚ) / (d : ℚ)) * properIndexSum N < θ := by
      have hfactor_nonneg : (0 : ℚ) ≤ ((p : ℚ) / ((p : ℚ) - 1)) * θ :=
        mul_nonneg (div_nonneg (le_of_lt hp_pos) (le_of_lt hpm1)) (le_of_lt hθ_pos)
      calc (∑ d ∈ Kset, (1 : ℚ) / (d : ℚ)) * properIndexSum N
          < (((p : ℚ) / ((p : ℚ) - 1)) * θ) * properIndexSum N :=
            mul_lt_mul_of_pos_right hKset_sum hNpos
        _ ≤ (((p : ℚ) / ((p : ℚ) - 1)) * θ) * (((p : ℚ) - 1) / (p : ℚ)) :=
            mul_le_mul_of_nonneg_left hSigN hfactor_nonneg
        _ = θ := by
            have hp0 : (p : ℚ) ≠ 0 := ne_of_gt hp_pos
            have hpm1_ne : (p : ℚ) - 1 ≠ 0 := ne_of_gt hpm1
            field_simp
    linarith

/-! ## Section 4: ENGINE 4 — Pair Bans, Order-6 `r = 4` Ban, & Twisted Swap-Invariant Socle -/

/-- If `H, K ≤ G` in a finite group satisfy `H.index * K.index * |H ⊓ K| ≤ |G|`,
then `H * K = G`. -/
theorem mul_univ_of_card_inf_le {G : Type*} [Group G] [Finite G]
    (H K : Subgroup G)
    (hle : H.index * K.index * Nat.card (H ⊓ K : Subgroup G) ≤ Nat.card G) :
    ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, h * k = g := by
  classical
  have : Fintype G := Fintype.ofFinite G
  let dom := (Finset.univ.filter (· ∈ H)) ×ˢ (Finset.univ.filter (· ∈ K))
  let HK := dom.image fun p => p.1 * p.2
  have hfiber : ∀ g ∈ HK, (dom.filter fun p => p.1 * p.2 = g).card =
    Nat.card (H ⊓ K : Subgroup G) := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨⟨h₀, k₀⟩, hhk₀, rfl⟩
    have hh₀ : h₀ ∈ H := (Finset.mem_filter.mp (Finset.mem_product.mp hhk₀).1).2
    have hk₀ : k₀ ∈ K := (Finset.mem_filter.mp (Finset.mem_product.mp hhk₀).2).2
    have hIcard : (Finset.univ.filter (· ∈ (H ⊓ K : Subgroup G))).card =
      Nat.card (H ⊓ K : Subgroup G) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← hIcard]
    refine Finset.card_bij (fun p _ => h₀⁻¹ * p.1) ?_ ?_ ?_
    · intro p hp
      have hp1 : p.1 ∈ H := (Finset.mem_filter.mp (Finset.mem_product.mp
        (Finset.mem_filter.mp hp).1).1).2
      have hp2 : p.2 ∈ K := (Finset.mem_filter.mp (Finset.mem_product.mp
        (Finset.mem_filter.mp hp).1).2).2
      have hpeq : p.1 * p.2 = h₀ * k₀ := (Finset.mem_filter.mp hp).2
      have heq : h₀⁻¹ * p.1 = k₀ * p.2⁻¹ := by
        calc h₀⁻¹ * p.1 = h₀⁻¹ * (p.1 * p.2) * p.2⁻¹ := by group
          _ = h₀⁻¹ * (h₀ * k₀) * p.2⁻¹ := by rw [hpeq]
          _ = k₀ * p.2⁻¹ := by group
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨H.mul_mem (H.inv_mem hh₀) hp1, ?_⟩⟩
      rw [heq]; exact K.mul_mem hk₀ (K.inv_mem hp2)
    · intro p₁ hp₁ p₂ hp₂ heq
      have hf : p₁.1 = p₂.1 := mul_left_cancel heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext hf (mul_left_cancel (by rw [h1, ← h2, hf]))
    · intro z hz
      have hzHK : z ∈ (H ⊓ K : Subgroup G) := (Finset.mem_filter.mp hz).2
      refine ⟨(h₀ * z, z⁻¹ * k₀), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.mul_mem hh₀ hzHK.1⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, K.mul_mem (K.inv_mem hzHK.2) hk₀⟩⟩, by group⟩,
           by dsimp only; group⟩
  have hcount : Nat.card H * Nat.card K = HK.card * Nat.card (H ⊓ K : Subgroup G) := by
    have hdom : dom.card = Nat.card H * Nat.card K := by
      rw [Finset.card_product]; congr 1 <;> rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← hdom]
    calc dom.card = ∑ g ∈ HK, (dom.filter fun p => p.1 * p.2 = g).card :=
          Finset.card_eq_sum_card_fiberwise (f := fun p : G × G => p.1 * p.2)
            (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩)
      _ = ∑ _g ∈ HK, Nat.card (H ⊓ K : Subgroup G) := Finset.sum_congr rfl hfiber
      _ = HK.card * Nat.card (H ⊓ K : Subgroup G) := by rw [Finset.sum_const, smul_eq_mul]
  have hHK_ge : Nat.card G ≤ HK.card := by
    have h1 : HK.card * (H.index * K.index * Nat.card (H ⊓ K : Subgroup G)) =
      Nat.card G * Nat.card G := by
      calc HK.card * (H.index * K.index * Nat.card (H ⊓ K : Subgroup G))
          = H.index * K.index * (HK.card * Nat.card (H ⊓ K : Subgroup G)) := by ring
        _ = (H.index * Nat.card H) * (K.index * Nat.card K) := by rw [← hcount]; ring
        _ = Nat.card G * Nat.card G := by rw [Subgroup.index_mul_card H, Subgroup.index_mul_card K]
    have h3 : Nat.card G * Nat.card G ≤ HK.card * Nat.card G := by
      calc Nat.card G * Nat.card G
          = HK.card * (H.index * K.index * Nat.card (H ⊓ K : Subgroup G)) := h1.symm
        _ ≤ HK.card * Nat.card G := Nat.mul_le_mul_left _ hle
    exact Nat.le_of_mul_le_mul_right h3 Nat.card_pos
  have hHK_univ : HK = Finset.univ := Finset.eq_univ_of_card HK (le_antisymm
    (Finset.card_le_univ HK)
    (by rw [← Nat.card_eq_fintype_card]; exact hHK_ge))
  intro g
  have hmem : g ∈ HK := by rw [hHK_univ]; exact Finset.mem_univ g
  rcases Finset.mem_image.mp hmem with ⟨⟨h, k⟩, hhk, heq⟩
  exact ⟨h, (Finset.mem_filter.mp (Finset.mem_product.mp hhk).1).2,
         k, (Finset.mem_filter.mp (Finset.mem_product.mp hhk).2).2, heq⟩

/-- Coprime-index subgroups satisfy `H * K = G`. -/
theorem coprime_index_mul_univ {G : Type*} [Group G] [Finite G]
    (H K : Subgroup G) (hcop : Nat.Coprime H.index K.index) :
    ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, h * k = g := by
  apply mul_univ_of_card_inf_le H K
  have hmul_dvd : H.index * K.index ∣ (H ⊓ K).index :=
    hcop.mul_dvd_of_dvd_of_dvd (Subgroup.index_dvd_of_le inf_le_left) (Subgroup.index_dvd_of_le
    inf_le_right)
  have hle_idx : H.index * K.index ≤ (H ⊓ K).index :=
    Nat.le_of_dvd (index_pos_of_finite (H ⊓ K)) hmul_dvd
  calc H.index * K.index * Nat.card (H ⊓ K : Subgroup G)
      ≤ (H ⊓ K).index * Nat.card (H ⊓ K : Subgroup G) := Nat.mul_le_mul_right _ hle_idx
    _ = Nat.card G := Subgroup.index_mul_card (H ⊓ K)

/-- If `H * K = G`, then every left coset of `H` intersects every left coset of `K`. -/
lemma coset_inter_nonempty_of_mul_univ {G : Type*} [Group G]
    (H K : Subgroup G) (hmul : ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, h * k = g) (a b : G) :
    ∃ x : G, x ∈ a • (H : Set G) ∧ x ∈ b • (K : Set G) := by
  obtain ⟨h, hh, k, hk, heq⟩ := hmul (a⁻¹ * b)
  refine ⟨a * h, ⟨h, hh, by simp [smul_eq_mul]⟩, ⟨k⁻¹, K.inv_mem hk, ?_⟩⟩
  simp only [smul_eq_mul]
  calc b * k⁻¹ = a * (a⁻¹ * b) * k⁻¹ := by group
    _ = a * (h * k) * k⁻¹ := by rw [heq]
    _ = a * h := by group

lemma coprime_index_coset_inter {G : Type*} [Group G] [Finite G]
    (H K : Subgroup G) (hcop : Nat.Coprime H.index K.index) (a b : G) :
    ∃ x : G, x ∈ a • (H : Set G) ∧ x ∈ b • (K : Set G) :=
  coset_inter_nonempty_of_mul_univ H K (coprime_index_mul_univ H K hcop) a b

/-- **ENGINE 4A (Universal Order-6 `r = 4` Geometry Ban — closes `AΓL₂(4)`!):**
In ANY group `Q` of order `6`, if `Q \ UQ` is partitioned by pairwise disjoint left cosets
of proper subgroups of `Q` with pairwise distinct indices, and `|UQ| = 4`, then NO subgroup
`K ≤ Q` of order `3` has a coset `q • K ⊆ UQ`! -/
theorem order6_r4_geometry_ban {Q : Type*} [Group Q] [Fintype Q] (hQ6 : Fintype.card Q = 6)
    (UQ : Finset Q) (hUQ4 : UQ.card = 4)
    {ι : Type*} [Finite ι] (parts : ι → Subgroup Q) (reps : ι → Q)
    (_hprop : ∀ i, parts i ≠ ⊤)
    (hdist : ∀ i j, i ≠ j → (parts i).index ≠ (parts j).index)
    (hdisj : (Set.univ : Set ι).PairwiseDisjoint fun i => reps i • (parts i : Set Q))
    (hcomp : ∀ q : Q, q ∉ UQ ↔ ∃ i, q ∈ reps i • (parts i : Set Q)) :
    ∀ (K : Subgroup Q) (q : Q), Nat.card K = 3 → ¬ (∀ x ∈ q • (K : Set Q), x ∈ UQ) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let C : Finset Q := Finset.univ \ UQ
  have hC2 : C.card = 2 := by
    have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ UQ)
    rw [Finset.card_univ, hQ6, hUQ4] at hadd; dsimp [C]; omega
  let f : ι → Finset Q := fun i => Finset.univ.filter fun q => q ∈ reps i • (parts i : Set Q)
  have hf_card : ∀ i, (f i).card = Nat.card (parts i) := by
    intro i
    have hsub : (Finset.univ.filter fun x : Q => x ∈ parts i).card = Nat.card (parts i) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← hsub]
    refine Finset.card_bij (fun g _ => (reps i)⁻¹ * g) ?_ ?_ ?_
    · intro g hg; rcases (Finset.mem_filter.mp hg).2 with ⟨x, hx, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [smul_eq_mul] using hx⟩
    · intro g₁ _ g₂ _ heq; exact mul_left_cancel heq
    · intro x hx
      exact ⟨reps i * x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨x, (Finset.mem_filter.mp hx).2, by simp [smul_eq_mul]⟩⟩, by group⟩
  have hbiU : Finset.univ.biUnion f = C := by
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, f, Finset.mem_filter, C,
      Finset.mem_sdiff]
    exact (hcomp q).symm
  have hf_disj : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint f := by
    intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro q h1 h2
    exact Set.disjoint_left.mp (hdisj (Set.mem_univ i) (Set.mem_univ j) hij)
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hsum2 : ∑ i : ι, Nat.card (parts i) = 2 := by
    calc ∑ i : ι, Nat.card (parts i)
        = ∑ i : ι, (f i).card := Finset.sum_congr rfl fun i _ => (hf_card i).symm
      _ = (Finset.univ.biUnion f).card := (Finset.card_biUnion hf_disj).symm
      _ = C.card := by rw [hbiU]
      _ = 2 := hC2
  have hdist_card : ∀ i j, i ≠ j → Nat.card (parts i) ≠ Nat.card (parts j) := by
    intro i j hij heq
    apply hdist i j hij
    have h1 := Subgroup.index_mul_card (parts i)
    have h2 := Subgroup.index_mul_card (parts j)
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := parts i))
    rw [h1, ← h2, heq]
  have hex2 : ∃ i₀ : ι, Nat.card (parts i₀) = 2 := by
    by_contra hall; push Not at hall
    have hle1 : ∀ i : ι, Nat.card (parts i) = 1 := by
      intro i
      have hpos : 1 ≤ Nat.card (parts i) := Nat.card_pos
      have hle2 : Nat.card (parts i) ≤ 2 := by
        rw [← hsum2]
        exact Finset.single_le_sum (f := fun j => Nat.card (parts j)) (fun j _ => Nat.zero_le _)
          (Finset.mem_univ i)
      have hne2 := hall i
      omega
    have hcard_i : Fintype.card ι = 2 := by
      have : ∑ _i : ι, (1 : ℕ) = 2 := by rw [← hsum2]; exact Finset.sum_congr rfl fun i _ =>
        (hle1 i).symm
      simpa using this
    obtain ⟨i, _, j, _, hij⟩ := Finset.one_lt_card.mp (show 1 <
      (Finset.univ : Finset ι).card by rw [Finset.card_univ, hcard_i]; omega)
    exact hdist_card i j hij (by rw [hle1 i, hle1 j])
  rcases hex2 with ⟨i₀, hi₀_card⟩
  have hi₀_idx : (parts i₀).index = 3 := by
    have h := Subgroup.index_mul_card (parts i₀)
    rw [hi₀_card, Nat.card_eq_fintype_card, hQ6] at h; omega
  intro K q hK_card hsub_UQ
  have hK_idx : K.index = 2 := by
    have h := Subgroup.index_mul_card K
    rw [hK_card, Nat.card_eq_fintype_card, hQ6] at h; omega
  have hcop : Nat.Coprime (parts i₀).index K.index := by rw [hi₀_idx, hK_idx]; decide
  obtain ⟨x, hxL, hxK⟩ := coprime_index_coset_inter (parts i₀) K hcop (reps i₀) q
  exact ((hcomp x).mpr ⟨i₀, hxL⟩) (hsub_UQ x hxK)

/-- **ENGINE 4B (Arbitrary Twisted Swap-Invariant Socle Factorization):**
Let `S` be a finite simple group, let `α β : S ≃* S` be ANY two automorphisms of `S`
(covering arbitrary swapping elements of `Aut(S) ≀ C_2`, including order-4 twisted swaps!),
and let `H < S × S` be a proper subgroup invariant under the twisted swap `(x, y) ↦ (α y, β x)`.
Then EITHER `[S × S : H] = |S|` (twisted diagonal!), OR `[S × S : H] = a * b` with
`a, b ∈ properIndices S` (eliminating ALL single-factor indices in `Ind*(S)`!). -/
theorem swap_invariant_index_prod_twisted {S : Type*} [Group S] [Finite S]
    (hSsimple : ∀ K : Subgroup S, K.Normal → K = ⊥ ∨ K = ⊤)
    (α β : S ≃* S)
    (H : Subgroup (S × S)) (hH : H ≠ ⊤)
    (hswap : ∀ x y : S, (x, y) ∈ H → (α y, β x) ∈ H) :
    H.index = Nat.card S ∨
      ∃ a ∈ properIndices S, ∃ b ∈ properIndices S, H.index = a * b := by
  classical
  have : Fintype S := Fintype.ofFinite S
  let π₁ : S × S →* S := MonoidHom.fst S S
  let N₂ : Subgroup (S × S) := (MonoidHom.fst S S).ker
  let e₂ : N₂ ≃* S :=
    { toFun := fun p => p.val.2
      invFun := fun y => ⟨(1, y), rfl⟩
      left_inv := fun ⟨⟨x, y⟩, hx⟩ => by
        have hx1 : x = 1 := hx; subst hx1; rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  let H₁ : Subgroup S := H.map π₁
  let H₂ : Subgroup S := (H.subgroupOf N₂).map e₂.toMonoidHom
  have hfac : H.index = H₁.index * H₂.index := by
    have hcard_H : Nat.card H = Nat.card H₁ * Nat.card H₂ := by
      let φ : H →* S := π₁.comp H.subtype
      have hrange : φ.range = H₁ := by ext y; simp [φ, H₁, Subgroup.mem_map]
      have hker_card : Nat.card φ.ker = Nat.card H₂ := by
        refine Nat.card_congr
          { toFun := fun x => ⟨x.val.val.2, ⟨⟨x.val.val, x.property⟩, x.val.property, rfl⟩⟩
            invFun := fun y => ⟨⟨(1, y.val), by
              rcases y.property with ⟨⟨⟨a, b⟩, ha⟩, hab, heq⟩
              have ha1 : a = 1 := ha; subst ha1
              have hb : b = y.val := heq; subst hb; exact hab⟩, rfl⟩
            left_inv := fun ⟨⟨⟨a, b⟩, hab⟩, ha⟩ => by
              have ha1 : a = 1 := ha; subst ha1; rfl
            right_inv := fun _ => rfl }
      have hfirst := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
      have hq : Nat.card (H ⧸ φ.ker) = Nat.card φ.range :=
        Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
      rw [hq, hrange, hker_card] at hfirst; exact hfirst
    have h1 := Subgroup.index_mul_card H
    have h2 := Subgroup.index_mul_card H₁
    have h3 := Subgroup.index_mul_card H₂
    have hpos : 0 < Nat.card H := Nat.card_pos
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc H.index * Nat.card H = Nat.card (S × S) := h1
      _ = Nat.card S * Nat.card S := Nat.card_prod S S
      _ = (H₁.index * Nat.card H₁) * (H₂.index * Nat.card H₂) := by rw [h2, h3]
      _ = (H₁.index * H₂.index) * (Nat.card H₁ * Nat.card H₂) := by ring
      _ = (H₁.index * H₂.index) * Nat.card H := by rw [hcard_H]
  by_cases hH₁ : H₁ = ⊤
  · have hH₂_norm : H₂.Normal := by
      constructor
      intro y hy s
      have hs : β.symm s ∈ H₁ := by rw [hH₁]; trivial
      rcases hs with ⟨⟨a, b⟩, hab, ha_eq⟩
      have ha_eq' : a = β.symm s := ha_eq
      subst ha_eq'
      have hsw : (α b, s) ∈ H := by
        simpa [β.apply_symm_apply] using hswap (β.symm s) b hab
      rcases hy with ⟨⟨⟨u, v⟩, hu⟩, huv, rfl⟩
      have hu1 : u = 1 := hu; subst hu1
      have hconj : (α b, s) * (1, v) * (α b, s)⁻¹ ∈ H :=
        H.mul_mem (H.mul_mem hsw huv) (H.inv_mem hsw)
      have hsimpl : (α b, s) * (1, v) * (α b, s)⁻¹ = (1, s * v * s⁻¹) := by
        ext <;> simp [mul_assoc]
      rw [hsimpl] at hconj
      exact ⟨⟨(1, s * v * s⁻¹), rfl⟩, hconj, rfl⟩
    rcases hSsimple H₂ hH₂_norm with hbot | htop
    · left
      rw [hfac, hH₁, Subgroup.index_top, one_mul, hbot, Subgroup.index_bot]
    · exfalso; apply hH
      ext ⟨x, y⟩; simp only [Subgroup.mem_top, iff_true]
      have h1y : (1, y) ∈ H := by
        have hy : y ∈ H₂ := by rw [htop]; trivial
        rcases hy with ⟨⟨⟨u, v⟩, hu⟩, huv, rfl⟩
        have hu1 : u = 1 := hu; subst hu1; exact huv
      have h1ax : (1, α.symm x) ∈ H := by
        have hx : α.symm x ∈ H₂ := by rw [htop]; trivial
        rcases hx with ⟨⟨⟨u, v⟩, hu⟩, huv, rfl⟩
        have hu1 : u = 1 := hu; subst hu1; exact huv
      have hx1 : (x, 1) ∈ H := by
        simpa [α.apply_symm_apply, map_one] using hswap 1 (α.symm x) h1ax
      have hmul := H.mul_mem hx1 h1y
      simpa using hmul
  · have hH₂ : H₂ ≠ ⊤ := by
      intro htop; apply hH₁
      ext x; simp only [Subgroup.mem_top, iff_true]
      have hx : α.symm x ∈ H₂ := by rw [htop]; trivial
      rcases hx with ⟨⟨⟨u, v⟩, hu⟩, huv, hv_eq⟩
      have hu1 : u = 1 := hu; subst hu1
      have hv_eq' : v = α.symm x := hv_eq
      subst hv_eq'
      have hx1 : (x, 1) ∈ H := by
        simpa [α.apply_symm_apply, map_one] using hswap 1 (α.symm x) huv
      exact ⟨(x, 1), hx1, rfl⟩
    right
    exact ⟨H₁.index, mem_properIndices H₁ hH₁, H₂.index, mem_properIndices H₂ hH₂, hfac⟩

/-- Untwisted swap-invariant socle factorization (1-line corollary of
    `swap_invariant_index_prod_twisted`). -/
theorem swap_invariant_index_prod {S : Type*} [Group S] [Finite S]
    (hSsimple : ∀ K : Subgroup S, K.Normal → K = ⊥ ∨ K = ⊤)
    (H : Subgroup (S × S)) (hH : H ≠ ⊤)
    (hswap : ∀ x y : S, (x, y) ∈ H → (y, x) ∈ H) :
    H.index = Nat.card S ∨
      ∃ a ∈ properIndices S, ∃ b ∈ properIndices S, H.index = a * b :=
  swap_invariant_index_prod_twisted hSsimple (MulEquiv.refl S) (MulEquiv.refl S) H hH hswap

/-! ## Section 5: ENGINE 5 — Compositional Monoid Index Factorization -/

/-- Multiplicative closure of a set of natural numbers (`M(A) = {1} ∪ ⟨A⟩_mult`). -/
inductive MulClosure (A : Set ℕ) : ℕ → Prop
  | one : MulClosure A 1
  | base {n : ℕ} : n ∈ A → MulClosure A n
  | mul {a b : ℕ} : MulClosure A a → MulClosure A b → MulClosure A (a * b)

/-- Monotonicity of `MulClosure` with respect to generator inclusion. -/
lemma mulClosure_mono {A B : Set ℕ} (hAB : A ⊆ B) {n : ℕ} (h : MulClosure A n) :
    MulClosure B n := by
  induction h with
  | one => exact MulClosure.one
  | base hn => exact MulClosure.base (hAB hn)
  | mul _ _ ih1 ih2 => exact MulClosure.mul ih1 ih2

/-- **ENGINE 5A (Compositional Index Factorization Along Any Normal Extension):**
For ANY normal extension `N ◁ G` (split or non-split!), if every index of `N` lies in
`MulClosure A` and every index of `G/N` lies in `MulClosure A`, then EVERY subgroup index
of `G` lies in `MulClosure A`! -/
theorem mulClosure_index_of_normal_ext {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (A : Set ℕ)
    (hN : ∀ K : Subgroup N, MulClosure A K.index)
    (hQ : ∀ L : Subgroup (G ⧸ N), MulClosure A L.index) :
    ∀ H : Subgroup G, MulClosure A H.index := by
  intro H
  rw [index_eq_quotient_mul_inter N H]
  exact MulClosure.mul (hQ (H.map (QuotientGroup.mk' N))) (hN (H.subgroupOf N))

/-- **ENGINE 5B (Finite Reciprocal-Sum Lifting From `MulClosure`):**
If every subgroup index of `G` lies in `MulClosure A` and every finite subset of
`{n | n ≠ 1 ∧ MulClosure A n}` has reciprocal sum `< B`, then `properIndexSum G < B`. -/
theorem properIndexSum_lt_of_mulClosure {G : Type*} [Group G] [Finite G]
    (A : Set ℕ) (B : ℚ)
    (hG : ∀ H : Subgroup G, MulClosure A H.index)
    (hB : ∀ F : Finset ℕ, (∀ n ∈ F, n ≠ 1 ∧ MulClosure A n) →
      ∑ n ∈ F, (1 : ℚ) / (n : ℚ) < B) :
    properIndexSum G < B := by
  apply hB (properIndices G)
  intro n hn
  rcases mem_properIndices_iff.mp hn with ⟨H, hH, rfl⟩
  exact ⟨fun h1 => hH (Subgroup.index_eq_one.mp h1), hG H⟩

/-- **ENGINE 5C (Compositional Monoid HS Theorem):**
If every subgroup index of `G` lies in `MulClosure A` and every finite subset of nontrivial
elements of `MulClosure A` has reciprocal sum `< 1`, then `G` satisfies HS! -/
theorem satisfiesHS_of_mulClosure_lt_one.{u, v} {G : Type u} [Group G] [Finite G]
    (A : Set ℕ)
    (hG : ∀ H : Subgroup G, MulClosure A H.index)
    (hB : ∀ F : Finset ℕ, (∀ n ∈ F, n ≠ 1 ∧ MulClosure A n) →
      ∑ n ∈ F, (1 : ℚ) / (n : ℚ) < 1) :
    SatisfiesHS.{u, v} G :=
  satisfiesHS_of_properIndexSum_lt_one (properIndexSum_lt_of_mulClosure A 1 hG hB)

end Wave4HS

end

end Papers.hs_towers_and_extensions
