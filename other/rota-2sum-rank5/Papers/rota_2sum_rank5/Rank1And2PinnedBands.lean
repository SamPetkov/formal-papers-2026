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

public import Papers.rota_2sum_rank5.Matroid2SumDirectSum
public import Mathlib.Combinatorics.Hall.Finite

/-!
# Small-Rank Helpers and Rank 1-2 Arbitrary-Subset Pinned Cyclic Bands

Sections 1-2 of `Rank2And3PinnedBands`.
-/

namespace Papers.rota_2sum_rank5

@[expose] public section

open Set Matroid
open scoped BigOperators

namespace Rota2Sum

/-! ### Section 1: Elementary Rank-1/2/3 Matroid Helpers & Contraction All-Pinned Lifting -/

section SmallRankHelpers

variable {α : Type*} {M : Matroid α}

lemma triple_swap12 (a b c : α) : ({a, b, c} : Set α) = {b, a, c} := by
  ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
lemma triple_swap23 (a b c : α) : ({a, b, c} : Set α) = {a, c, b} := by
  ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
lemma triple_swap13 (a b c : α) : ({a, b, c} : Set α) = {c, b, a} := by
  ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
lemma triple_rot1 (a b c : α) : ({a, b, c} : Set α) = {b, c, a} := by
  ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
lemma triple_rot2 (a b c : α) : ({a, b, c} : Set α) = {c, a, b} := by
  ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto

lemma isBase_iff_indep_encard_eq {I : Set α} {n : ℕ} (hM : M.eRank = n) :
    M.IsBase I ↔ M.Indep I ∧ I.encard = n := by
  constructor
  · intro hB
    exact ⟨hB.indep, hB.encard_eq_eRank.trans hM⟩
  · rintro ⟨hI, hcard⟩
    have hfin : I.Finite := Set.finite_of_encard_eq_coe hcard
    exact hI.isBase_of_eRk_ge hfin (by rw [hI.eRk_eq_encard, hcard, hM])

lemma indep_singleton_of_isBase_mem {B : Set α} {a : α} (hB : M.IsBase B) (ha : a ∈ B) :
    M.Indep {a} :=
  hB.indep.subset (singleton_subset_iff.mpr ha)

/-- Two elements `a, b` form an independent 2-element set. -/
def Indep2 (M : Matroid α) (a b : α) : Prop :=
  M.Indep {a, b} ∧ a ≠ b

lemma Indep2.symm {a b : α} (h : Indep2 M a b) : Indep2 M b a :=
  ⟨by rw [pair_comm]; exact h.1, h.2.symm⟩

lemma Indep2.indep_left {a b : α} (h : Indep2 M a b) : M.Indep {a} :=
  h.1.subset (by simp)

lemma Indep2.indep_right {a b : α} (h : Indep2 M a b) : M.Indep {b} :=
  h.1.subset (by simp)

lemma Indep2.mem_ground_left {a b : α} (h : Indep2 M a b) : a ∈ M.E :=
  h.1.subset_ground (by simp)

lemma Indep2.mem_ground_right {a b : α} (h : Indep2 M a b) : b ∈ M.E :=
  h.1.subset_ground (by simp)

lemma Indep2.encard {a b : α} (h : Indep2 M a b) : ({a, b} : Set α).encard = 2 :=
  Set.encard_pair h.2

lemma Indep2.eRk {a b : α} (h : Indep2 M a b) : M.eRk {a, b} = 2 := by
  rw [h.1.eRk_eq_encard, h.encard]

lemma indep2_iff_notMem_closure {a b : α} (ha : M.Indep {a}) (hb : M.Indep {b}) :
    Indep2 M a b ↔ a ∉ M.closure {b} := by
  constructor
  · intro h hab
    have h1 : M.eRk {a, b} ≤ 1 := by
      have hsub : ({a, b} : Set α) ⊆ M.closure {b} :=
        pair_subset hab (M.mem_closure_self b (hb.subset_ground (mem_singleton b)))
      calc M.eRk {a, b} ≤ M.eRk (M.closure {b}) := M.eRk_mono hsub
        _ = M.eRk {b} := M.eRk_closure_eq {b}
        _ = 1 := by rw [hb.eRk_eq_encard, Set.encard_singleton]
    rw [h.eRk] at h1
    exact absurd h1 (by decide)
  · intro hab
    have hne : a ≠ b := fun h => hab (h ▸ M.mem_closure_self b (hb.subset_ground (mem_singleton b)))
    have hind : M.Indep (insert a {b}) :=
      ((hb.notMem_closure_iff (ha.subset_ground (mem_singleton a))).mp hab).1
    exact ⟨hind, hne⟩

/-- Parallelism for non-loops: `a` and `b` are independent singletons with `a ∈ M.closure {b}`. -/
def Par (M : Matroid α) (a b : α) : Prop :=
  M.Indep {a} ∧ M.Indep {b} ∧ a ∈ M.closure {b}

lemma Par.closure_eq {a b : α} (h : Par M a b) : M.closure {a} = M.closure {b} := by
  apply subset_antisymm
  · exact M.closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr h.2.2)
  · apply M.closure_subset_closure_of_subset_closure
    rw [singleton_subset_iff]
    by_contra hba
    have h2 : Indep2 M b a := (indep2_iff_notMem_closure h.2.1 h.1).mpr hba
    exact (indep2_iff_notMem_closure h.1 h.2.1).mp h2.symm h.2.2

lemma Par.symm {a b : α} (h : Par M a b) : Par M b a :=
  ⟨h.2.1, h.1, h.closure_eq ▸ M.mem_closure_self b (h.2.1.subset_ground (mem_singleton b))⟩

lemma Par.trans {a b c : α} (hab : Par M a b) (hbc : Par M b c) : Par M a c :=
  ⟨hab.1, hbc.2.1, hbc.closure_eq ▸ hab.2.2⟩

lemma par_or_indep2 {a b : α} (ha : M.Indep {a}) (hb : M.Indep {b}) :
    Par M a b ∨ Indep2 M a b := by
  by_cases h : a ∈ M.closure {b}
  · exact Or.inl ⟨ha, hb, h⟩
  · exact Or.inr ((indep2_iff_notMem_closure ha hb).mpr h)

lemma Par.closure_pair_eq_left {a b c : α} (hab : Par M a b) :
    M.closure {a, c} = M.closure {b, c} := by
  have h1 : M.closure {a} = M.closure {b} := hab.closure_eq
  calc M.closure {a, c} = M.closure ({a} ∪ {c}) := rfl
    _ = M.closure (M.closure {a} ∪ {c}) := (M.closure_union_closure_left_eq {a} {c}).symm
    _ = M.closure (M.closure {b} ∪ {c}) := by rw [h1]
    _ = M.closure ({b} ∪ {c}) := M.closure_union_closure_left_eq {b} {c}
    _ = M.closure {b, c} := rfl

lemma Par.closure_pair_eq_right {a b c : α} (hab : Par M a b) :
    M.closure {c, a} = M.closure {c, b} := by
  rw [pair_comm c a, pair_comm c b]
  exact hab.closure_pair_eq_left

lemma Par.indep2_left {a b c : α} (hab : Par M a b) (h : Indep2 M a c) : Indep2 M b c := by
  rw [indep2_iff_notMem_closure hab.2.1 h.indep_right]
  intro hb
  have ha : a ∈ M.closure {c} :=
    M.closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr hb) hab.2.2
  exact (indep2_iff_notMem_closure hab.1 h.indep_right).mp h ha

lemma Par.indep2_right {a b c : α} (hab : Par M a b) (h : Indep2 M c a) : Indep2 M c b :=
  (hab.indep2_left h.symm).symm

lemma isBase_rank1_exists {B : Set α} (hM : M.eRank = 1) (hB : M.IsBase B) :
    ∃ a, B = {a} :=
  Set.encard_eq_one.mp (hB.encard_eq_eRank.trans hM)

lemma isBase_rank2_exists {B : Set α} (hM : M.eRank = 2) (hB : M.IsBase B) :
    ∃ a b, a ≠ b ∧ B = {a, b} :=
  Set.encard_eq_two.mp (hB.encard_eq_eRank.trans hM)

lemma isBase_rank2_pair_iff {a b : α} (hM : M.eRank = 2)
    (ha : M.Indep {a}) (hb : M.Indep {b}) :
    M.IsBase {a, b} ↔ M.closure {a} ≠ M.closure {b} := by
  constructor
  · intro hB heq
    have h2 : Indep2 M a b := by
      refine ⟨hB.indep, ?_⟩
      intro hab
      have hc : ({a, b} : Set α).encard = 2 := hB.encard_eq_eRank.trans hM
      rw [hab, pair_eq_singleton, Set.encard_singleton] at hc
      exact absurd hc (by decide)
    have hmem : a ∈ M.closure {b} := by
      rw [← heq]; exact M.mem_closure_self a (ha.subset_ground (mem_singleton a))
    exact (indep2_iff_notMem_closure ha hb).mp h2 hmem
  · intro hne
    have hnotmem : a ∉ M.closure {b} := fun hab => hne (Par.closure_eq ⟨ha, hb, hab⟩)
    have h2 : Indep2 M a b := (indep2_iff_notMem_closure ha hb).mpr hnotmem
    exact (isBase_iff_indep_encard_eq hM).mpr ⟨h2.1, h2.encard⟩

lemma isBase_rank3_exists {B : Set α} (hM : M.eRank = 3) (hB : M.IsBase B) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ B = {a, b, c} :=
  Set.encard_eq_three.mp (hB.encard_eq_eRank.trans hM)

lemma isBase_rank3_iff {a b c : α} (hM : M.eRank = 3) (hab : Indep2 M a b) (hc : c ∈ M.E) :
    M.IsBase {a, b, c} ↔ c ∉ M.closure {a, b} := by
  have hcomm : ({a, b, c} : Set α) = insert c {a, b} := triple_rot2 a b c
  constructor
  · intro hB hmem
    have hsub : ({a, b, c} : Set α) ⊆ M.closure {a, b} := by
      intro x hx
      rcases hx with rfl | rfl | rfl
      · exact M.mem_closure_of_mem' (by simp) hab.mem_ground_left
      · exact M.mem_closure_of_mem' (by simp) hab.mem_ground_right
      · exact hmem
    have hle : M.eRk {a, b, c} ≤ 2 := by
      calc M.eRk {a, b, c} ≤ M.eRk (M.closure {a, b}) := M.eRk_mono hsub
        _ = M.eRk {a, b} := M.eRk_closure_eq {a, b}
        _ = 2 := hab.eRk
    rw [hB.eRk_eq_eRank, hM] at hle
    exact absurd hle (by decide)
  · intro hnot
    have ⟨hind, hcmem⟩ := (hab.1.notMem_closure_iff hc).mp hnot
    rw [← hcomm] at hind
    have hcard : ({a, b, c} : Set α).encard = 3 := by
      rw [hcomm, Set.encard_insert_of_notMem hcmem, hab.encard]; norm_num
    exact (isBase_iff_indep_encard_eq hM).mpr ⟨hind, hcard⟩

lemma isBase_rank3_indep2_12 {a b c : α} (hM : M.eRank = 3) (hB : M.IsBase {a, b, c}) :
    Indep2 M a b := by
  refine ⟨hB.indep.subset
    (by intro x hx; simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢; tauto), ?_⟩
  intro hab
  have hc : ({a, b, c} : Set α).encard = 3 := hB.encard_eq_eRank.trans hM
  rw [hab] at hc
  have hpair : ({b, b, c} : Set α) = {b, c} := by ext x; simp
  rw [hpair] at hc
  have hle : ({b, c} : Set α).encard ≤ 2 := by
    by_cases hbc : b = c
    · rw [hbc, pair_eq_singleton, Set.encard_singleton]; exact (by decide : (1 : ℕ∞) ≤ 2)
    · rw [Set.encard_pair hbc]
  rw [hc] at hle
  exact absurd hle (by decide)

lemma isBase_rank3_indep2_13 {a b c : α} (hM : M.eRank = 3) (hB : M.IsBase {a, b, c}) :
    Indep2 M a c :=
  isBase_rank3_indep2_12 hM (triple_swap23 a b c ▸ hB)

lemma isBase_rank3_indep2_23 {a b c : α} (hM : M.eRank = 3) (hB : M.IsBase {a, b, c}) :
    Indep2 M b c :=
  isBase_rank3_indep2_12 hM (triple_rot1 a b c ▸ hB)

lemma isBase_rank3_notMem_closure {a b c : α} (hM : M.eRank = 3) (hB : M.IsBase {a, b, c}) :
    c ∉ M.closure {a, b} :=
  (isBase_rank3_iff hM (isBase_rank3_indep2_12 hM hB) (hB.subset_ground (by simp))).mp hB

/-- **Flat Modularity at Rank 3 (Unique Line Lemma):** -/
lemma closure_pair_eq_of_mem {a b c d : α} (hM : M.eRank = 3)
    (hab : Indep2 M a b) (hcd : Indep2 M c d)
    (hc : c ∈ M.closure {a, b}) (hd : d ∈ M.closure {a, b}) :
    M.closure {c, d} = M.closure {a, b} := by
  apply subset_antisymm
  · exact M.closure_subset_closure_of_subset_closure (pair_subset hc hd)
  · apply M.closure_subset_closure_of_subset_closure
    refine pair_subset ?_ ?_
    · by_contra ha
      have hB : M.IsBase {c, d, a} := (isBase_rank3_iff hM hcd hab.mem_ground_left).mpr ha
      have hsub : ({c, d, a} : Set α) ⊆ M.closure {a, b} := by
        intro x hx; rcases hx with rfl | rfl | rfl
        · exact hc
        · exact hd
        · exact M.mem_closure_of_mem' (by simp) hab.mem_ground_left
      have hle : M.eRk {c, d, a} ≤ 2 := by
        calc M.eRk {c, d, a} ≤ M.eRk (M.closure {a, b}) := M.eRk_mono hsub
          _ = M.eRk {a, b} := M.eRk_closure_eq {a, b}
          _ = 2 := hab.eRk
      rw [hB.eRk_eq_eRank, hM] at hle
      exact absurd hle (by decide)
    · by_contra hb
      have hB : M.IsBase {c, d, b} := (isBase_rank3_iff hM hcd hab.mem_ground_right).mpr hb
      have hsub : ({c, d, b} : Set α) ⊆ M.closure {a, b} := by
        intro x hx; rcases hx with rfl | rfl | rfl
        · exact hc
        · exact hd
        · exact M.mem_closure_of_mem' (by simp) hab.mem_ground_right
      have hle : M.eRk {c, d, b} ≤ 2 := by
        calc M.eRk {c, d, b} ≤ M.eRk (M.closure {a, b}) := M.eRk_mono hsub
          _ = M.eRk {a, b} := M.eRk_closure_eq {a, b}
          _ = 2 := hab.eRk
      rw [hB.eRk_eq_eRank, hM] at hle
      exact absurd hle (by decide)

lemma par_of_mem_inter_ne {a b c d u v : α} (hM : M.eRank = 3)
    (hab : Indep2 M a b) (hcd : Indep2 M c d)
    (hne : M.closure {a, b} ≠ M.closure {c, d})
    (hu : M.Indep {u}) (hv : M.Indep {v})
    (hu1 : u ∈ M.closure {a, b}) (hu2 : u ∈ M.closure {c, d})
    (hv1 : v ∈ M.closure {a, b}) (hv2 : v ∈ M.closure {c, d}) :
    Par M u v := by
  rcases par_or_indep2 hu hv with hpar | hind
  · exact hpar
  · exfalso
    have h1 := closure_pair_eq_of_mem hM hab hind hu1 hv1
    have h2 := closure_pair_eq_of_mem hM hcd hind hu2 hv2
    exact hne (h1.symm.trans h2)

lemma not_all_mem_line {a b x y z : α} (hM : M.eRank = 3)
    (hab : Indep2 M a b) (hB : M.IsBase {x, y, z}) :
    ¬ (x ∈ M.closure {a, b} ∧ y ∈ M.closure {a, b} ∧ z ∈ M.closure {a, b}) := by
  rintro ⟨hx, hy, hz⟩
  have hxy : Indep2 M x y := isBase_rank3_indep2_12 hM hB
  have heq : M.closure {x, y} = M.closure {a, b} := closure_pair_eq_of_mem hM hab hxy hx hy
  exact isBase_rank3_notMem_closure hM hB (heq ▸ hz)

lemma Par.isBase_rank3_left {a a' b c : α} (hM : M.eRank = 3)
    (haa' : Par M a a') (hB : M.IsBase {a, b, c}) : M.IsBase {a', b, c} := by
  have hbc : Indep2 M b c := isBase_rank3_indep2_23 hM hB
  have ha_not : a ∉ M.closure {b, c} :=
    isBase_rank3_notMem_closure hM (triple_rot1 a b c ▸ hB)
  have ha'_not : a' ∉ M.closure {b, c} := by
    intro hmem
    have hsub : M.closure {a'} ⊆ M.closure {b, c} :=
      M.closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr hmem)
    exact ha_not (hsub haa'.2.2)
  have hres : M.IsBase {b, c, a'} :=
    (isBase_rank3_iff hM hbc (haa'.2.1.subset_ground (mem_singleton a'))).mpr ha'_not
  exact triple_rot2 b c a' ▸ hres

/-- Contraction of a non-loop drops `eRank` by 1. -/
theorem eRank_contract_singleton {p : α} {r : ℕ}
    (hp : M.Indep {p}) (hM : M.eRank = r) (hr : 1 ≤ r) :
    (M.contract {p}).eRank = (r - 1 : ℕ) := by
  obtain ⟨B, hB⟩ := (M.contract {p}).exists_isBase
  have ⟨hBp, hdisj⟩ := hp.contract_isBase_iff.mp hB
  have hp_not : p ∉ B := Set.disjoint_singleton_right.mp hdisj
  have hcard : (B ∪ {p}).encard = r := hBp.encard_eq_eRank.trans hM
  rw [Set.union_singleton, Set.encard_insert_of_notMem hp_not] at hcard
  rw [← hB.encard_eq_eRank]
  cases hc : B.encard with
  | top => rw [hc] at hcard; simp at hcard
  | coe m =>
    rw [hc] at hcard
    have hm : m + 1 = r := by exact_mod_cast hcard
    have : m = r - 1 := by omega
    subst this; rfl

/-- **General All-Pinned (`m = k`) Lifting Theorem via Contraction:**
If `M.contract {p}` admits cyclic `(r - 1)`-bands of length `k` whenever `{p}` is independent,
then `M` admits all-pinned (`m = k`) cyclic `r`-bands of length `k` at `p`. -/
theorem all_pinned_of_contract_cyclic_band {r k : ℕ} {p : α}
    (hM : M.eRank = r) (hr : 1 ≤ r) (hk : 1 ≤ k)
    (hcon : M.Indep {p} → HasCyclicBand (M.contract {p}) (r - 1) k) :
    HasContiguousPinnedCyclicBand M r p k k := by
  intro B hB hpin
  have hp_mem : ∀ i : Fin k, p ∈ B i := fun i => hpin i i.isLt
  have hp_ind : M.Indep {p} := indep_singleton_of_isBase_mem (hB ⟨0, hk⟩) (hp_mem ⟨0, hk⟩)
  let B' : Fin k → Set α := fun i => B i \ {p}
  have hB' : ∀ i, (M.contract {p}).IsBase (B' i) := fun i => by
    rw [hp_ind.contract_isBase_iff]
    refine ⟨?_, Set.disjoint_sdiff_left⟩
    have hunion : B i \ {p} ∪ {p} = B i :=
      Set.sdiff_union_of_subset (singleton_subset_iff.mpr (hp_mem i))
    rw [hunion]; exact hB i
  obtain ⟨g, hgrow, hgcol⟩ := hcon hp_ind B' hB'
  let f : Fin k → Fin r → α := fun i d =>
    if hd : d.val = 0 then p else g i ⟨d.val - 1, by omega⟩
  have hfrow : ∀ i, Set.range (f i) = B i := by
    intro i; ext a; simp only [mem_range]
    constructor
    · rintro ⟨d, rfl⟩; dsimp only [f]; split_ifs with hd
      · exact hp_mem i
      · have hm : g i ⟨d.val - 1, by omega⟩ ∈ Set.range (g i) := ⟨_, rfl⟩
        rw [(hgrow i).2] at hm; exact hm.1
    · intro ha
      by_cases hap : a = p
      · subst hap; exact ⟨⟨0, hr⟩, by simp [f]⟩
      · have hm : a ∈ Set.range (g i) := by
          rw [(hgrow i).2]; exact ⟨ha, hap⟩
        obtain ⟨u, rfl⟩ := hm
        refine ⟨⟨u.val + 1, by omega⟩, ?_⟩
        have hne : u.val + 1 ≠ 0 := by omega
        dsimp only [f]; rw [dite_eq_right hne]
        rfl
  refine ⟨f,
    fun i => ⟨injective_of_range_encard (hfrow i) ((hB i).encard_eq_eRank.trans hM), hfrow i⟩,
    fun _ i _ => by simp [f], fun j => ?_⟩
  have hk_pos : 0 < k := hk
  let j1 : Fin k := ⟨(j.val + 1) % k, Nat.mod_lt _ hk_pos⟩
  have hbase_con := hgcol j1
  have hdiag_eq : Set.range (fun d : Fin r =>
      f ⟨(j.val + d.val) % k, Nat.mod_lt _ hk_pos⟩ d) =
      Set.range (fun u : Fin (r - 1) =>
        g ⟨(j1.val + u.val) % k, Nat.mod_lt _ hk_pos⟩ u) ∪ {p} := by
    ext a; simp only [mem_range, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨d, rfl⟩; dsimp only [f]
      split_ifs with hd
      · exact Or.inr rfl
      · left; refine ⟨⟨d.val - 1, by omega⟩, ?_⟩
        have hival : (j1.val + (d.val - 1)) % k = (j.val + d.val) % k := by
          dsimp only [j1]; rw [Nat.mod_add_mod]; congr 1; omega
        have hfin : (⟨(j1.val + (d.val - 1)) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) =
            ⟨(j.val + d.val) % k, Nat.mod_lt _ hk_pos⟩ := Fin.ext hival
        rw [hfin]
    · rintro (⟨u, rfl⟩ | rfl)
      · refine ⟨⟨u.val + 1, by omega⟩, ?_⟩
        have hne : u.val + 1 ≠ 0 := by omega
        dsimp only [f]; rw [dite_eq_right hne]
        have hival : (j.val + (u.val + 1)) % k = (j1.val + u.val) % k := by
          dsimp only [j1]; rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 u.val]
        have hfin : (⟨(j.val + (u.val + 1)) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) =
            ⟨(j1.val + u.val) % k, Nat.mod_lt _ hk_pos⟩ := Fin.ext hival
        rw [hfin]; congr 1
      · exact ⟨⟨0, hr⟩, by simp [f]⟩
  rw [hdiag_eq]
  exact (hp_ind.contract_isBase_iff.mp hbase_con).1

end SmallRankHelpers

/-! ### Section 2: Ranks 1 & 2 — Cyclic Bands & Arbitrary-Subset Pinned Cyclic Bands -/

section Rank1And2

variable {α : Type*}

/-- Rank-1 arbitrary-subset pinned cyclic band (holds for EVERY `P : Fin k → Prop` and `k ≥ 1`). -/
theorem rank1_arbitrary_pinned_cyclic_band {M : Matroid α} (hM : M.eRank = 1)
    {k : ℕ} (hk : 1 ≤ k) (p : α) (P : Fin k → Prop) :
    HasArbitraryPinnedCyclicBand M 1 p k P := by
  classical
  intro B hB hpin
  have hex : ∀ i, ∃ a, B i = {a} := fun i => isBase_rank1_exists hM (hB i)
  choose a ha using hex
  let f : Fin k → Fin 1 → α := fun i _ => a i
  have hfrow : ∀ i, Set.range (f i) = B i := fun i => by
    rw [ha i]; ext x; simp [f]
  refine ⟨f,
    fun i => ⟨injective_of_range_encard (hfrow i) ((hB i).encard_eq_eRank.trans hM), hfrow i⟩,
    fun _ i hi => ?_, fun j => ?_⟩
  · have hpm : p ∈ B i := hpin i hi
    rw [ha i, mem_singleton_iff] at hpm
    exact hpm.symm
  · have heq : Set.range (fun d : Fin 1 =>
        f ⟨(j.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ d) = B j := by
      rw [ha j]; ext x; simp only [mem_range, mem_singleton_iff, f]
      constructor
      · rintro ⟨d, rfl⟩; fin_cases d; simp [Nat.mod_eq_of_lt j.isLt]
      · rintro rfl; exact ⟨0, by simp [Nat.mod_eq_of_lt j.isLt]⟩
    rw [heq]; exact hB j

/-- Rank-1 contiguous pinned cyclic band. -/
theorem rank1_pinned_cyclic_band {M : Matroid α} (hM : M.eRank = 1)
    {k : ℕ} (hk : 1 ≤ k) (p : α) (m : ℕ) :
    HasContiguousPinnedCyclicBand M 1 p k m :=
  rank1_arbitrary_pinned_cyclic_band hM hk p _

/-- Rank-1 ordinary cyclic band. -/
theorem rank1_cyclic_band {M : Matroid α} (hM : M.eRank = 1) {k : ℕ} (hk : 1 ≤ k) :
    HasCyclicBand M 1 k := by
  intro B hB
  obtain ⟨a, _⟩ := isBase_rank1_exists hM (hB ⟨0, hk⟩)
  obtain ⟨f, hrow, _, hcol⟩ :=
    rank1_pinned_cyclic_band hM hk a 0 B hB (fun _ h => absurd h (Nat.not_lt_zero _))
  exact ⟨f, hrow, hcol⟩

/-- Pair form of the Rank-2 Cyclic-Band Theorem (all `k ≥ 2`). -/
theorem rank2_cyclic_band_pairs {M : Matroid α} (hM : M.eRank = 2) {k : ℕ} (hk : 2 ≤ k)
    (B : Fin k → Set α) (hB : ∀ i, M.IsBase (B i)) :
    ∃ (x y : Fin k → α),
      (∀ i, {x i, y i} = B i) ∧
      (∀ j : Fin k, M.IsBase {y j, x ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩}) := by
  classical
  have hex : ∀ i, ∃ u v, u ≠ v ∧ B i = {u, v} := fun i => isBase_rank2_exists hM (hB i)
  choose u v hne huv using hex
  have hu_ind : ∀ i, M.Indep {u i} := fun i =>
    indep_singleton_of_isBase_mem (hB i) (by rw [huv i]; simp)
  have hv_ind : ∀ i, M.Indep {v i} := fun i =>
    indep_singleton_of_isBase_mem (hB i) (by rw [huv i]; simp)
  have hcl_ne : ∀ i, M.closure {u i} ≠ M.closure {v i} := fun i =>
    (isBase_rank2_pair_iff hM (hu_ind i) (hv_ind i)).mp (by rw [← huv i]; exact hB i)
  let C : Fin k → Set (Set α) := fun i => {M.closure {u i}, M.closure {v i}}
  by_cases hall : ∀ i : Fin k, C i = C ⟨0, by omega⟩
  · let i0 : Fin k := ⟨0, by omega⟩
    let c0 := M.closure {u i0}
    let c1 := M.closure {v i0}
    have hc01 : c0 ≠ c1 := hcl_ne i0
    have hchoice : ∀ i, ∃ a b, {a, b} = B i ∧ M.closure {a} = c0 ∧ M.closure {b} = c1 := by
      intro i
      have hi : C i = C i0 := hall i
      have hu_mem : M.closure {u i} ∈ ({c0, c1} : Set (Set α)) := by
        change M.closure {u i} ∈ C i0; rw [← hi]; exact mem_insert _ _
      have hv_mem : M.closure {v i} ∈ ({c0, c1} : Set (Set α)) := by
        change M.closure {v i} ∈ C i0; rw [← hi]; exact mem_insert_of_mem _ (mem_singleton _)
      rcases hu_mem with hu0 | hu1
      · rcases hv_mem with hv0 | hv1
        · exact absurd (hu0.trans hv0.symm) (hcl_ne i)
        · exact ⟨u i, v i, (huv i).symm, hu0, hv1⟩
      · rcases hv_mem with hv0 | hv1
        · exact ⟨v i, u i, by rw [pair_comm, ← huv i], hv0, hu1⟩
        · exact absurd (hu1.trans hv1.symm) (hcl_ne i)
    choose x y hxy hx hy using hchoice
    refine ⟨x, y, hxy, fun j => ?_⟩
    have hyj : M.Indep {y j} := indep_singleton_of_isBase_mem (hB j)
      (by rw [← hxy j]; exact mem_insert_of_mem _ (mem_singleton _))
    have hxj1 : M.Indep {x ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩} :=
      indep_singleton_of_isBase_mem (hB _) (by rw [← hxy _]; exact mem_insert _ _)
    rw [isBase_rank2_pair_iff hM hyj hxj1, hy j, hx _]
    exact hc01.symm
  · push Not at hall
    have hex_step : ∃ m : Fin k, C m ≠ C ⟨(m.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩ := by
      by_contra hno
      push Not at hno
      have heq0 : ∀ n (hn : n < k), C ⟨n, hn⟩ = C ⟨0, by omega⟩ := by
        intro n
        induction n with
        | zero => intro _; rfl
        | succ n ih =>
          intro hn
          have hprev := hno ⟨n + 1, hn⟩
          have hmod : (n + 1 + k - 1) % k = n := by
            rw [show n + 1 + k - 1 = n + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hfin : (⟨(n + 1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨n, by omega⟩ :=
            Fin.ext hmod
          rw [hprev, hfin]
          exact ih (by omega)
      obtain ⟨i, hi⟩ := hall
      exact hi (heq0 i.val i.isLt)
    obtain ⟨m, hm⟩ := hex_step
    let mprev : Fin k := ⟨(m.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
    have hstart : ∃ a b, {a, b} = B m ∧ M.closure {a} ∉ C mprev := by
      by_cases hu_m : M.closure {u m} ∉ C mprev
      · exact ⟨u m, v m, (huv m).symm, hu_m⟩
      · push Not at hu_m
        by_cases hv_m : M.closure {v m} ∉ C mprev
        · exact ⟨v m, u m, by rw [pair_comm, ← huv m], hv_m⟩
        · push Not at hv_m
          exfalso; apply hm
          have hsub : C m ⊆ C mprev := pair_subset hu_m hv_m
          have hc1 : (C m).encard = 2 := Set.encard_pair (hcl_ne m)
          have hc2 : (C mprev).encard = 2 := Set.encard_pair (hcl_ne mprev)
          exact Set.Finite.eq_of_subset_of_encard_le (Set.toFinite _) hsub (by rw [hc1, hc2])
    obtain ⟨xm, ym, hB_m, hxm_not⟩ := hstart
    let idx : ℕ → Fin k := fun t => ⟨(m.val + t) % k, Nat.mod_lt _ (by omega)⟩
    let step : ℕ → α × α → α × α := fun t prev =>
      let i := idx (t + 1)
      if M.closure {u i} ≠ M.closure {prev.2} then (u i, v i) else (v i, u i)
    let seq : ℕ → α × α := Nat.rec (xm, ym) step
    have hseq_B : ∀ t, {(seq t).1, (seq t).2} = B (idx t) := by
      intro t
      induction t with
      | zero =>
        have hidx0 : idx 0 = m := Fin.ext (by simp [idx, Nat.mod_eq_of_lt m.isLt])
        rw [hidx0]; exact hB_m
      | succ t _ =>
        change {(step t (seq t)).1, (step t (seq t)).2} = B (idx (t + 1))
        dsimp only [step]
        by_cases h : M.closure {u (idx (t + 1))} ≠ M.closure {(seq t).2}
        · rw [ite_eq_left h]; exact (huv _).symm
        · rw [ite_eq_right h, pair_comm]; exact (huv _).symm
    have hseq_adj : ∀ t, M.closure {(seq t).2} ≠ M.closure {(seq (t + 1)).1} := by
      intro t
      change M.closure {(seq t).2} ≠ M.closure {(step t (seq t)).1}
      dsimp only [step]
      by_cases h : M.closure {u (idx (t + 1))} ≠ M.closure {(seq t).2}
      · rw [ite_eq_left h]; exact h.symm
      · rw [ite_eq_right h]; push Not at h
        intro heq; exact hcl_ne (idx (t + 1)) (h.trans heq)
    let off : Fin k → ℕ := fun i => (i.val + k - m.val) % k
    have hoff_lt : ∀ i, off i < k := fun i => Nat.mod_lt _ (by omega)
    have hidx_off : ∀ i, idx (off i) = i := by
      intro i
      apply Fin.ext; dsimp only [idx, off]
      have h1 : (m.val + (i.val + k - m.val) % k) % k = (m.val + (i.val + k - m.val)) % k := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1, show m.val + (i.val + k - m.val) = i.val + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    let x : Fin k → α := fun i => (seq (off i)).1
    let y : Fin k → α := fun i => (seq (off i)).2
    have hxy_B : ∀ i, {x i, y i} = B i := fun i => by
      have := hseq_B (off i); rwa [hidx_off i] at this
    refine ⟨x, y, hxy_B, fun j => ?_⟩
    have hyj : M.Indep {y j} := indep_singleton_of_isBase_mem (hB j)
      (by rw [← hxy_B j]; exact mem_insert_of_mem _ (mem_singleton _))
    let j1 : Fin k := ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    have hxj1 : M.Indep {x j1} :=
      indep_singleton_of_isBase_mem (hB j1) (by rw [← hxy_B j1]; exact mem_insert _ _)
    rw [isBase_rank2_pair_iff hM hyj hxj1]
    by_cases hjm : j = mprev
    · have hj1m : j1 = m := by
        apply Fin.ext; dsimp only [j1]; rw [hjm]; dsimp only [mprev]
        have hm_lt := m.isLt
        rw [Nat.mod_add_mod, show m.val + k - 1 + 1 = m.val + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hm_lt]
      have hoff_m : off m = 0 := by
        dsimp only [off]; rw [show m.val + k - m.val = k by omega, Nat.mod_self]
      have hxm_eq : x j1 = xm := by rw [hj1m]; simp [x, hoff_m, seq]
      have hym_mem : M.closure {y j} ∈ C mprev := by
        have hmemB : y j ∈ B mprev := by
          rw [← hjm, ← hxy_B j]; exact mem_insert_of_mem _ (mem_singleton _)
        rw [huv mprev] at hmemB
        rcases hmemB with h | h
        · rw [h]; exact mem_insert _ _
        · rw [h]; exact mem_insert_of_mem _ (mem_singleton _)
      rw [hxm_eq]; intro heq; exact hxm_not (heq ▸ hym_mem)
    · have hoff_succ : off j1 = off j + 1 := by
        have hne_last : off j ≠ k - 1 := by
          intro hlast; apply hjm; rw [← hidx_off j]
          apply Fin.ext; dsimp only [idx, mprev]
          rw [hlast, show m.val + (k - 1) = m.val + k - 1 by omega]
        have hlt : off j + 1 < k := by have := hoff_lt j; omega
        have hmod : off j1 = (off j + 1) % k := by
          dsimp only [off, j1]
          have hmv := m.isLt; have hjv := j.isLt
          have h1 : ((j.val + 1) % k + k - m.val) % k = (j.val + 1 + k - m.val) % k := by
            by_cases hjk : j.val + 1 < k
            · rw [Nat.mod_eq_of_lt hjk]
            · have he : j.val + 1 = k := by omega
              rw [he, Nat.mod_self, Nat.zero_add,
                show k + k - m.val = (k - m.val) + k by omega, Nat.add_mod_right]
          rw [h1, show j.val + 1 + k - m.val = (j.val + k - m.val) + 1 by omega, Nat.mod_add_mod]
        rw [hmod, Nat.mod_eq_of_lt hlt]
      simpa [x, y, hoff_succ] using hseq_adj (off j)

/-- Rank-2 ordinary cyclic band (`HasCyclicBand M 2 k` for all `k ≥ 2`). -/
theorem rank2_cyclic_band {M : Matroid α} (hM : M.eRank = 2) {k : ℕ} (hk : 2 ≤ k) :
    HasCyclicBand M 2 k := by
  apply hasCyclicBand_of_range hM
  intro B hB
  obtain ⟨x, y, hrow, hcol⟩ := rank2_cyclic_band_pairs hM hk B hB
  let f : Fin k → Fin 2 → α := fun i d => if d.val = 0 then y i else x i
  refine ⟨f, fun i => ?_, fun j => ?_⟩
  · rw [← hrow i]; ext a; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨d, rfl⟩; fin_cases d <;> simp [f]
    · rintro (rfl | rfl)
      · exact ⟨1, by simp [f]⟩
      · exact ⟨0, by simp [f]⟩
  · have heq : Set.range (fun d : Fin 2 =>
        f ⟨(j.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ d) =
        {y j, x ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩} := by
      ext a; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨d, rfl⟩; fin_cases d
        · left; simp [f, Nat.mod_eq_of_lt j.isLt]
        · right; simp [f]
      · rintro (rfl | rfl)
        · exact ⟨0, by simp [f, Nat.mod_eq_of_lt j.isLt]⟩
        · exact ⟨1, by simp [f]⟩
    rw [heq]; exact hcol j

/-- Zero-swap insertion lemma for Rank 2: between any two elements `x, y` forming a basis `{x, y}`,
any rank-2 basis `B` can be ordered as `(a, b)` so that both `{x, b}` and `{a, y}` are bases! -/
lemma rank2_orient_between {M : Matroid α} (hM : M.eRank = 2) {x y : α} {B : Set α}
    (hxy : M.IsBase {x, y}) (hB : M.IsBase B) :
    ∃ a b, {a, b} = B ∧ M.IsBase {x, b} ∧ M.IsBase {a, y} := by
  obtain ⟨u, v, _, hBeq⟩ := isBase_rank2_exists hM hB
  have hx : M.Indep {x} := indep_singleton_of_isBase_mem hxy (by simp)
  have hy : M.Indep {y} := indep_singleton_of_isBase_mem hxy (by simp)
  have hu : M.Indep {u} := indep_singleton_of_isBase_mem hB (by rw [hBeq]; simp)
  have hv : M.Indep {v} := indep_singleton_of_isBase_mem hB (by rw [hBeq]; simp)
  have hcl_xy : M.closure {x} ≠ M.closure {y} := (isBase_rank2_pair_iff hM hx hy).mp hxy
  have hcl_uv : M.closure {u} ≠ M.closure {v} := (isBase_rank2_pair_iff hM hu hv).mp (hBeq ▸ hB)
  by_cases h1 : M.closure {x} ≠ M.closure {v} ∧ M.closure {u} ≠ M.closure {y}
  · exact ⟨u, v, hBeq.symm, (isBase_rank2_pair_iff hM hx hv).mpr h1.1,
      (isBase_rank2_pair_iff hM hu hy).mpr h1.2⟩
  · refine ⟨v, u, by rw [pair_comm, ← hBeq], ?_, ?_⟩
    · rw [isBase_rank2_pair_iff hM hx hu]
      intro hxu
      apply h1; constructor
      · intro hxv; exact hcl_uv (hxu.symm.trans hxv)
      · intro huy; exact hcl_xy (hxu.trans huy)
    · rw [isBase_rank2_pair_iff hM hv hy]
      intro hvy
      apply h1; constructor
      · intro hxv; exact hcl_xy (hxv.trans hvy)
      · intro huy; exact hcl_uv (huy.trans hvy.symm)

/-- Cyclic row-rotation invariance of `HasArbitraryPinnedCyclicBand`. -/
lemma hasArbitraryPinnedCyclicBand_rotate {M : Matroid α} {r k : ℕ} {p : α}
    (hk : 1 ≤ k) (off : ℕ) (P : Fin k → Prop)
    (hrot : HasArbitraryPinnedCyclicBand M r p k
      (fun i => P ⟨(i.val + off) % k, Nat.mod_lt _ hk⟩)) :
    HasArbitraryPinnedCyclicBand M r p k P := by
  intro B hB hpin
  let sh : Fin k → Fin k := fun i => ⟨(i.val + off % k) % k, Nat.mod_lt _ hk⟩
  let unsh : Fin k → Fin k := fun i => ⟨(i.val + k - off % k) % k, Nat.mod_lt _ hk⟩
  have ho : off % k < k := Nat.mod_lt off hk
  have hsh_eq : ∀ i : Fin k, (i.val + off) % k = (sh i).val := fun i => by
    dsimp only [sh]; rw [Nat.add_mod_mod]
  have hsh_unsh : ∀ i : Fin k, sh (unsh i) = i := fun i => Fin.ext (by
    dsimp only [sh, unsh]
    rw [Nat.mod_add_mod]
    have hi := i.isLt
    rw [show i.val + k - off % k + off % k = i.val + k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi])
  have hBsh : ∀ i, M.IsBase (B (sh i)) := fun i => hB (sh i)
  have hPsh : ∀ i, P ⟨(i.val + off) % k, Nat.mod_lt _ hk⟩ → p ∈ B (sh i) := fun i hi => by
    have : sh i = ⟨(i.val + off) % k, Nat.mod_lt _ hk⟩ := Fin.ext (hsh_eq i).symm
    rw [this]; exact hpin _ hi
  obtain ⟨f, hfrow, hfpin, hfcol⟩ := hrot (fun i => B (sh i)) hBsh hPsh
  let g : Fin k → Fin r → α := fun i d => f (unsh i) d
  refine ⟨g, fun i => ?_, fun hr i hi => ?_, fun j => ?_⟩
  · have := hfrow (unsh i); rwa [hsh_unsh i] at this
  · apply hfpin hr (unsh i)
    have hfin : (⟨((unsh i).val + off) % k, Nat.mod_lt _ hk⟩ : Fin k) = i :=
      Fin.ext ((hsh_eq (unsh i)).trans (congrArg Fin.val (hsh_unsh i)))
    rwa [hfin]
  · have hdiag : Set.range (fun d : Fin r =>
        g ⟨(j.val + d.val) % k, Nat.mod_lt _ hk⟩ d) =
        Set.range (fun d : Fin r =>
          f ⟨((unsh j).val + d.val) % k, Nat.mod_lt _ hk⟩ d) := by
      congr 1; funext d; dsimp only [g]; congr 1; apply Fin.ext; dsimp only [unsh]
      rw [Nat.mod_add_mod]
      have hdiv := (Nat.div_add_mod (j.val + d.val) k).symm
      have h1 : ((j.val + d.val) % k + k - off % k) % k = (j.val + d.val + k - off % k) % k := by
        have hsub : j.val + d.val + k - off % k =
            k * ((j.val + d.val) / k) + ((j.val + d.val) % k + k - off % k) := by omega
        rw [hsub, Nat.mul_add_mod]
      rw [h1, show j.val + d.val + k - off % k = j.val + k - off % k + d.val by omega]
    rw [hdiag]; exact hfcol (unsh j)

private lemma rank2_arbitrary_pinned_base {M : Matroid α} (hM : M.eRank = 2) (p : α)
    (P : Fin 2 → Prop) : HasArbitraryPinnedCyclicBand M 2 p 2 P := by
  intro B hB hpin
  by_cases hAll : ∀ i : Fin 2, P i
  · obtain ⟨f, hrow, hpf, hcol⟩ := all_pinned_of_contract_cyclic_band hM (by decide) (by decide)
      (fun hp => rank1_cyclic_band (eRank_contract_singleton hp hM (by decide)) (by decide))
      B hB (fun i _ => hpin i (hAll i))
    exact ⟨f, hrow, fun hr i _ => hpf hr i i.isLt, hcol⟩
  · by_cases hNone : ∀ i : Fin 2, ¬ P i
    · obtain ⟨f, hrow, hcol⟩ := rank2_cyclic_band hM le_rfl B hB
      exact ⟨f, hrow, fun _ i hi => absurd hi (hNone i), hcol⟩
    · push Not at hAll hNone
      obtain ⟨i_p, hi_p⟩ := hNone
      obtain ⟨i_u, hi_u⟩ := hAll
      have hne : i_p ≠ i_u := fun h => hi_u (h ▸ hi_p)
      obtain ⟨u, v, huv, hBp⟩ := isBase_rank2_exists hM (hB i_p)
      have hp_mem : p ∈ B i_p := hpin i_p hi_p
      have hBp_pq : ∃ q, B i_p = {p, q} := by
        rw [hBp] at hp_mem ⊢
        rcases hp_mem with rfl | rfl
        · exact ⟨v, rfl⟩
        · exact ⟨u, pair_comm u p⟩
      obtain ⟨q, hq⟩ := hBp_pq
      obtain ⟨a, b, hBu, hpb, haq⟩ := rank2_orient_between hM (hq ▸ hB i_p) (hB i_u)
      let f : Fin 2 → Fin 2 → α := fun i d =>
        if i = i_p then (if d.val = 0 then p else q)
        else (if d.val = 0 then a else b)
      have hfrow : ∀ i, Set.range (f i) = B i := by
        intro i; by_cases hi : i = i_p
        · subst hi; rw [hq]; ext z
          simp only [mem_range, mem_insert_iff, mem_singleton_iff, f, ite_true]
          constructor
          · rintro ⟨d, rfl⟩; fin_cases d <;> simp
          · rintro (rfl | rfl)
            · exact ⟨0, by simp⟩
            · exact ⟨1, by simp⟩
        · have hiu : i = i_u := by
            fin_cases i <;> fin_cases i_p <;> fin_cases i_u <;> simp_all
          subst hiu; rw [← hBu]; ext z
          simp only [mem_range, mem_insert_iff, mem_singleton_iff, f, ite_eq_right hne.symm]
          constructor
          · rintro ⟨d, rfl⟩; fin_cases d <;> simp
          · rintro (rfl | rfl)
            · exact ⟨0, by simp⟩
            · exact ⟨1, by simp⟩
      refine ⟨f,
        fun i => ⟨injective_of_range_encard (hfrow i) ((hB i).encard_eq_eRank.trans hM), hfrow i⟩,
        fun _ i hi => ?_, fun j => ?_⟩
      · have hip : i = i_p := by
          by_contra hc
          have : i = i_u := by fin_cases i <;> fin_cases i_p <;> fin_cases i_u <;> simp_all
          exact hi_u (this ▸ hi)
        simp [f, hip]
      · have hdiag : Set.range (fun d : Fin 2 =>
            f ⟨(j.val + d.val) % 2, Nat.mod_lt _ (by omega)⟩ d) =
            {f j 0, f ⟨(j.val + 1) % 2, Nat.mod_lt _ (by omega)⟩ 1} := by
          ext z; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
          constructor
          · rintro ⟨d, rfl⟩; fin_cases d
            · left; simp [Nat.mod_eq_of_lt j.isLt]
            · right; rfl
          · rintro (rfl | rfl)
            · exact ⟨0, by simp [Nat.mod_eq_of_lt j.isLt]⟩
            · exact ⟨1, rfl⟩
        rw [hdiag]
        fin_cases j <;> fin_cases i_p <;> fin_cases i_u <;> simp_all [f]

/-- **Rank-2 Arbitrary-Subset Pinned Cyclic-Band Theorem:**
For ANY rank-2 matroid `M`, ANY `k ≥ 2`, ANY element `p`, and ANY (possibly non-contiguous!)
predicate `P : Fin k → Prop`, `HasArbitraryPinnedCyclicBand M 2 p k P` holds unconditionally! -/
theorem rank2_arbitrary_pinned_cyclic_band {M : Matroid α} (hM : M.eRank = 2)
    {k : ℕ} (hk : 2 ≤ k) (p : α) :
    ∀ P : Fin k → Prop, HasArbitraryPinnedCyclicBand M 2 p k P := by
  induction k, hk using Nat.le_induction with
  | base => exact rank2_arbitrary_pinned_base hM p
  | succ k hk ih =>
    intro P
    by_cases hAll : ∀ i : Fin (k + 1), P i
    · intro B hB hpin
      obtain ⟨f, hrow, hpf, hcol⟩ := all_pinned_of_contract_cyclic_band hM (by decide) (by omega)
        (fun hp => rank1_cyclic_band (eRank_contract_singleton hp hM (by decide)) (by omega))
        B hB (fun i _ => hpin i (hAll i))
      exact ⟨f, hrow, fun hr i _ => hpf hr i i.isLt, hcol⟩
    · push Not at hAll
      obtain ⟨r_u, hr_u⟩ := hAll
      -- Cyclically rotate by `r_u + 1` so the unpinned row sits at index `k`!
      apply hasArbitraryPinnedCyclicBand_rotate (by omega) (r_u.val + 1) P
      intro B hB hpin
      let P' : Fin (k + 1) → Prop :=
        fun i => P ⟨(i.val + (r_u.val + 1)) % (k + 1), Nat.mod_lt _ (by omega)⟩
      have hnotPk : ¬ P' ⟨k, by omega⟩ := by
        dsimp only [P']
        have hmod : (k + (r_u.val + 1)) % (k + 1) = r_u.val := by
          rw [show k + (r_u.val + 1) = r_u.val + (k + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt r_u.isLt]
        have hfin :
            (⟨(k + (r_u.val + 1)) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = r_u :=
          Fin.ext hmod
        rwa [hfin]
      -- Apply IH to the first `k` rows
      let P_sub : Fin k → Prop := fun i => P' ⟨i.val, by omega⟩
      let B_sub : Fin k → Set α := fun i => B ⟨i.val, by omega⟩
      obtain ⟨f, hfrow, hfpin, hfcol⟩ :=
        ih P_sub B_sub (fun i => hB ⟨i.val, by omega⟩) (fun i hi => hpin ⟨i.val, by omega⟩ hi)
      -- Seam diagonal `k - 1` is `{f (k-1) 0, f 0 1}`
      let ik1 : Fin k := ⟨k - 1, by omega⟩
      let i0 : Fin k := ⟨0, by omega⟩
      have hseam : M.IsBase {f ik1 0, f i0 1} := by
        have h := hfcol ik1
        have heq : Set.range (fun d : Fin 2 =>
            f ⟨(ik1.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ d) = {f ik1 0, f i0 1} := by
          ext z; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
          constructor
          · rintro ⟨d, rfl⟩; fin_cases d
            · left; congr 1; exact Fin.ext (by dsimp [ik1]; exact Nat.mod_eq_of_lt (by omega))
            · right; congr 1
              exact Fin.ext (by dsimp [ik1, i0]; rw [show k - 1 + 1 = k by omega, Nat.mod_self])
          · rintro (rfl | rfl)
            · exact ⟨0, by
                congr 1; exact Fin.ext (by dsimp [ik1]; exact Nat.mod_eq_of_lt (by omega))⟩
            · exact ⟨1, by
                congr 1
                exact Fin.ext (by dsimp [ik1, i0]; rw [show k - 1 + 1 = k by omega, Nat.mod_self])⟩
        rwa [heq] at h
      obtain ⟨ak, bk, hBk, hxb, hay⟩ := rank2_orient_between hM hseam (hB ⟨k, by omega⟩)
      -- Insert `(ak, bk)` at row `k` with ZERO modifications to rows `0..k-1`!
      let f' : Fin (k + 1) → Fin 2 → α := fun i d =>
        if hi : i.val < k then f ⟨i.val, hi⟩ d
        else if d.val = 0 then ak else bk
      have hf'row : ∀ i, Set.range (f' i) = B i := by
        intro i; by_cases hi : i.val < k
        · have heq : Set.range (f' i) = Set.range (f ⟨i.val, hi⟩) := by
            congr 1; funext d; simp [f', hi]
          rw [heq, (hfrow ⟨i.val, hi⟩).2]
        · have hik : i = ⟨k, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
          rw [hik, ← hBk]; ext z
          simp only [mem_range, mem_insert_iff, mem_singleton_iff, f', lt_irrefl, dite_false]
          constructor
          · rintro ⟨d, rfl⟩; fin_cases d <;> simp
          · rintro (rfl | rfl)
            · exact ⟨0, by simp⟩
            · exact ⟨1, by simp⟩
      refine ⟨f',
        fun i => ⟨injective_of_range_encard (hf'row i) ((hB i).encard_eq_eRank.trans hM), hf'row i⟩,
        fun hr i hi => ?_, fun j => ?_⟩
      · have hilt : i.val < k := by
          by_contra hc
          have hik : i = ⟨k, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
          exact hnotPk (hik ▸ hi)
        dsimp only [f']; rw [dite_eq_left hilt]
        exact hfpin hr ⟨i.val, hilt⟩ hi
      · have hdiag_pair : Set.range (fun d : Fin 2 =>
            f' ⟨(j.val + d.val) % (k + 1), Nat.mod_lt _ (by omega)⟩ d) =
            {f' j 0, f' ⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ 1} := by
          ext z; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
          constructor
          · rintro ⟨d, rfl⟩; fin_cases d
            · left; simp [Nat.mod_eq_of_lt j.isLt]
            · right; rfl
          · rintro (rfl | rfl)
            · exact ⟨0, by simp [Nat.mod_eq_of_lt j.isLt]⟩
            · exact ⟨1, rfl⟩
        rw [hdiag_pair]
        by_cases hjlt : j.val < k - 1
        · have hm1 : (j.val + 1) % (k + 1) = j.val + 1 := Nat.mod_eq_of_lt (by omega)
          have h1 : f' j 0 = f ⟨j.val, by omega⟩ 0 := by
            dsimp only [f']; rw [dite_eq_left (by omega)]
          have h2 : f' ⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ 1 =
              f ⟨j.val + 1, by omega⟩ 1 := by
            have hfin : (⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) =
                ⟨j.val + 1, by omega⟩ := Fin.ext hm1
            rw [hfin]; dsimp only [f']; rw [dite_eq_left (by omega)]
          rw [h1, h2]
          have h := hfcol ⟨j.val, by omega⟩
          have heq : Set.range (fun d : Fin 2 =>
              f ⟨(j.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ d) =
              {f ⟨j.val, by omega⟩ 0, f ⟨j.val + 1, by omega⟩ 1} := by
            ext z; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
            constructor
            · rintro ⟨d, rfl⟩; fin_cases d
              · left; congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
              · right; congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
            · rintro (rfl | rfl)
              · exact ⟨0, by congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))⟩
              · exact ⟨1, by congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))⟩
          rwa [heq] at h
        · by_cases hjeq : j.val = k - 1
          · have h1 : f' j 0 = f ik1 0 := by
              dsimp only [f']; rw [dite_eq_left (by omega)]; congr 1; exact Fin.ext hjeq
            have h2 : f' ⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ 1 = bk := by
              have hm : (j.val + 1) % (k + 1) = k := by
                rw [hjeq, show k - 1 + 1 = k by omega]; exact Nat.mod_eq_of_lt (by omega)
              dsimp only [f']; simp [hm]
            rw [h1, h2]; exact hxb
          · have hjk : j.val = k := by omega
            have h1 : f' j 0 = ak := by dsimp only [f']; simp [hjk]
            have h2 : f' ⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ 1 = f i0 1 := by
              have hm : (j.val + 1) % (k + 1) = 0 := by rw [hjk, Nat.mod_self]
              dsimp only [f']; rw [dite_eq_left (by omega)]; congr 1; exact Fin.ext hm
            rw [h1, h2]; exact hay

/-- Rank-2 contiguous pinned cyclic band. -/
theorem rank2_pinned_cyclic_band {M : Matroid α} (hM : M.eRank = 2)
    {k : ℕ} (hk : 2 ≤ k) (p : α) (m : ℕ) :
    HasContiguousPinnedCyclicBand M 2 p k m :=
  rank2_arbitrary_pinned_cyclic_band hM hk p _

end Rank1And2

end Rota2Sum

end

end Papers.rota_2sum_rank5
