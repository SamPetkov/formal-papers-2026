module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "An Independent Universal 0-1 Dual Collapse Proof and Unconditional Lean 4
Formalization of the Wide Partition Conjecture and Wide Latin Tableau Colorability for Four
Distinct Part Sizes",
Hexagon 2612.01997v1 (2026), https://hexagonmath.org/2612.01997v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/wide-partition-q4-lean/tree/e7c3c63b73c285a745910ef339e43a94694eda03
-/

public import Papers.wide_partition_q4.DefinitionsAndUnpacking
public import Papers.wide_partition_q4.BoxCollapseAndFlow
public import Papers.wide_partition_q4.DualCollapse2
public import Papers.wide_partition_q4.FourierMotzkinH24
public import Papers.wide_partition_q4.CertSoundness2

/-!
# Latin fillings and graph colorings for suffix-wide partitions

The main theorem gives Latin fillings for suffix-wide shapes with at most four
distinct row lengths. Their rook graphs and those of their transposes have
a CDS coloring. The last part treats six specific diagrams.
-/

namespace Papers.wide_partition_q4

@[expose] public section

open Finset BigOperators

namespace WidePartitionQ4

/-! ### Part 1: Block Theorem for `q = 4` -/

/-- Complete `q = 4` block theorem: every suffix-wide `q = 4` block diagram `(d, m)` (`d u > 0`)
is Latin (`IsLatin (blockYoungDiagram d m)`). -/
theorem wide_partition_block_q4 (d m : Fin 4 → ℕ) (hd : ∀ u, 0 < d u)
    (hsw : IsSuffixWide (blockYoungDiagram d m)) :
    IsLatin (blockYoungDiagram d m) := by
  obtain ⟨hL_sym, hU_sym, hconst, hL_zero, hU_cap, hbelow_L, hbelow_U, hgale_bounds, hH24⟩ :=
    Cert.q4_certificates_imply_H24 d m hd hsw
  have hS_rat := fourier_motzkin_H24
    (L := fun u v => (Cert.lMat d m u v : ℚ))
    (U := fun u v => (Cert.uMat d m u v : ℚ))
    (r := fun u => (rVal d m u : ℚ))
    (fun u v => by exact_mod_cast hL_sym u v)
    (fun u v => by exact_mod_cast hU_sym u v)
    hH24
  obtain ⟨X, hX_zero, hX_row, hX_col, hX_cap⟩ :=
    box_collapse_q4 d m hconst (Cert.lMat d m) (Cert.uMat d m)
      hL_zero hU_cap hbelow_L hbelow_U hgale_bounds hS_rat
  exact allocation_implies_latin d m hd X hX_zero hX_row hX_col hX_cap

/-! ### Part 2: Exact Block Representation for Any Young Diagram with `distinctRowLengths μ ≤ q` -/

private lemma list_getElem_le_headD : ∀ (L : List ℕ), L.Pairwise (· > ·) →
    ∀ (k : ℕ) (hk : k < L.length), L[k] ≤ L.headD 0
  | [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | a :: rest, hpair, 0, _ => by simp
  | a :: rest, hpair, k + 1, hk => by
    have hmem : (a :: rest)[k + 1] ∈ rest := by
      simp only [List.getElem_cons_succ]; exact List.getElem_mem _
    have hgt : a > (a :: rest)[k + 1] := (List.pairwise_cons.mp hpair).1 _ hmem
    simp only [List.headD_cons]; omega

private lemma exists_strictDec_cover_list {q : ℕ} (L : List ℕ)
    (hpair : L.Pairwise (· > ·)) (hpos : ∀ x ∈ L, 0 < x) (hlen : L.length ≤ q) :
    ∃ s : Fin q → ℕ,
      (∀ i j : Fin q, i < j → s j < s i) ∧
      (∀ i : Fin q, 0 < s i) ∧
      (∀ x ∈ L, ∃ i : Fin q, s i = x) := by
  have hL_get_gt : ∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length), a < b → L[b] < L[a] := by
    intro a b ha hb hab
    exact (List.pairwise_iff_getElem.mp hpair) a b ha hb hab
  let r : ℕ := q - L.length
  let top : ℕ := L.headD 0
  let s : Fin q → ℕ := fun i =>
    if h : i.val < r then top + (r - i.val)
    else L[i.val - r]'(by omega)
  refine ⟨s, ?_, ?_, ?_⟩
  · intro i j hij
    have hv : i.val < j.val := hij
    dsimp [s]
    split_ifs with hj hi hi
    · omega
    · omega
    · have hle : L[j.val - r]'(by omega) ≤ L.headD 0 :=
        list_getElem_le_headD L hpair (j.val - r) (by omega)
      have hpos_r : 0 < r - i.val := by omega
      dsimp [top]
      exact Nat.lt_of_le_of_lt hle (Nat.lt_add_of_pos_right hpos_r)
    · exact hL_get_gt (i.val - r) (j.val - r) (by omega) (by omega) (by omega)
  · intro i
    dsimp [s]
    split_ifs with hi
    · omega
    · exact hpos _ (List.getElem_mem _)
  · intro x hx
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hx
    refine ⟨⟨r + idx, by omega⟩, ?_⟩
    dsimp [s]
    have hnot : ¬ (r + idx < r) := by omega
    simp only [hnot, ↓reduceDIte]
    have hsub : r + idx - r = idx := by omega
    simpa [hsub] using hget

private lemma list_count_flatten {α : Type*} [DecidableEq α] (ls : List (List α)) (x : α) :
    ls.flatten.count x = (ls.map fun l => l.count x).sum := by
  induction ls with
  | nil => simp
  | cons a rest ih =>
    simp [List.count_append, ih]

private lemma list_eq_of_perm_sortedGE {l₁ l₂ : List ℕ}
    (h1 : l₁.SortedGE) (h2 : l₂.SortedGE) (hp : l₁.Perm l₂) : l₁ = l₂ := by
  have hp1 : l₁.Pairwise (· ≥ ·) := List.sortedGE_iff_pairwise.mp h1
  have hp2 : l₂.Pairwise (· ≥ ·) := List.sortedGE_iff_pairwise.mp h2
  exact hp.eq_of_pairwise (fun a b _ _ h12 h21 => le_antisymm h21 h12) hp1 hp2

/-- Any Young diagram `μ` with `distinctRowLengths μ ≤ q` admits an exact `Fin q` block
representation `blockYoungDiagram d m = μ` with all block widths `d u > 0`
(unused dummy blocks have `m t = 0`). -/
theorem exists_block_rep_of_distinctRowLengths_le {q : ℕ} (μ : YoungDiagram)
    (hq : distinctRowLengths μ ≤ q) :
    ∃ (d m : Fin q → ℕ), (∀ u, 0 < d u) ∧ blockYoungDiagram d m = μ := by
  let L : List ℕ := μ.rowLens.dedup
  have hL_nodup : L.Nodup := List.nodup_dedup μ.rowLens
  have hL_ge : L.Pairwise (· ≥ ·) :=
    (List.sortedGE_iff_pairwise.mp μ.rowLens_sorted).sublist (List.dedup_sublist μ.rowLens)
  have hL_pair : L.Pairwise (· > ·) := by
    rw [List.Nodup] at hL_nodup
    rw [List.pairwise_iff_getElem] at hL_ge hL_nodup ⊢
    intro i j hi hj hij
    exact lt_of_le_of_ne (hL_ge i j hi hj hij) (Ne.symm (hL_nodup i j hi hj hij))
  have hL_pos : ∀ x ∈ L, 0 < x := fun x hx =>
    μ.pos_of_mem_rowLens x (List.mem_dedup.mp hx)
  have hL_len : L.length ≤ q := by
    have hcard : L.toFinset.card = L.length := List.toFinset_card_of_nodup hL_nodup
    have hfin : L.toFinset = μ.rowLens.toFinset := by ext x; simp [L]
    rw [hfin] at hcard
    unfold distinctRowLengths at hq
    omega
  obtain ⟨s, hs_dec, hs_pos, hs_cov⟩ := exists_strictDec_cover_list L hL_pair hL_pos hL_len
  let d : Fin q → ℕ := fun u =>
    if h : u.val + 1 < q then s u - s ⟨u.val + 1, h⟩ else s u
  let m : Fin q → ℕ := fun t => μ.rowLens.count (s t)
  have hd_pos : ∀ u : Fin q, 0 < d u := by
    intro u
    dsimp [d]
    split_ifs with h
    · have hlt : s ⟨u.val + 1, h⟩ < s u := hs_dec u ⟨u.val + 1, h⟩ (Nat.lt_succ_self _)
      omega
    · exact hs_pos u
  have hblockSize : ∀ t : Fin q, blockSize d t = s t := by
    -- Backward induction on `k := q - 1 - t.val`
    have hback : ∀ (k : ℕ) (t : Fin q), q - 1 - t.val = k → blockSize d t = s t := by
      intro k
      induction k with
      | zero =>
        intro t ht
        have ht_last : t.val + 1 = q := by omega
        have honly : ∀ u : Fin q, (if t ≤ u then d u else 0) = if u = t then d t else 0 := by
          intro u
          by_cases hut : u = t
          · subst hut; simp
          · have hnot : ¬ (t ≤ u) := by
              intro hle
              have : u.val = t.val := by
                have h1 : t.val ≤ u.val := hle
                have h2 : u.val < q := u.isLt
                omega
              exact hut (Fin.ext this)
            simp [hut, hnot]
        unfold blockSize
        simp_rw [honly]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        dsimp [d]
        have hnot : ¬ (t.val + 1 < q) := by omega
        simp [hnot]
      | succ k ih =>
        intro t ht
        have hlt_q : t.val + 1 < q := by omega
        let t' : Fin q := ⟨t.val + 1, hlt_q⟩
        have hrec : blockSize d t' = s t' := ih t' (by dsimp [t']; omega)
        have hsplit : blockSize d t = d t + blockSize d t' := by
          unfold blockSize
          have hterm : ∀ u : Fin q, (if t ≤ u then d u else 0) =
              (if u = t then d t else 0) + (if t' ≤ u then d u else 0) := by
            intro u
            by_cases hut : u = t
            · subst hut
              have hnot : ¬ (t' ≤ u) := Nat.not_le.mpr (Nat.lt_succ_self _)
              simp [hnot]
            · by_cases htu : t ≤ u
              · have ht'u : t' ≤ u := by
                  have h1 : t.val ≤ u.val := htu
                  have hne : u.val ≠ t.val := fun heq => hut (Fin.ext heq)
                  change t.val + 1 ≤ u.val; omega
                simp [hut, htu, ht'u]
              · have hnot : ¬ (t' ≤ u) := by
                  intro h; apply htu; change t.val ≤ u.val
                  have : t.val + 1 ≤ u.val := h; omega
                simp [hut, htu, hnot]
          simp_rw [hterm, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hsplit, hrec]
        have hlt_s : s t' < s t := hs_dec t t' (Nat.lt_succ_self _)
        dsimp [d]
        simp only [hlt_q, ↓reduceDIte]
        change s t - s t' + s t' = s t
        omega
    intro t
    exact hback (q - 1 - t.val) t rfl
  have hs_inj : Function.Injective s := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact absurd hij (ne_of_gt (hs_dec i j hlt))
    · exact heq
    · exact absurd hij (ne_of_lt (hs_dec j i hgt))
  have hperm : (blockRowLens d m).Perm μ.rowLens := by
    rw [List.perm_iff_count]
    intro x
    unfold blockRowLens
    rw [list_count_flatten, List.map_ofFn, List.sum_ofFn]
    dsimp only [Function.comp_apply]
    have hterm : ∀ t : Fin q, (List.replicate (m t) (blockSize d t)).count x =
        if s t = x then m t else 0 := by
      intro t
      rw [hblockSize t, List.count_replicate]
      by_cases h : s t = x
      · subst h; simp
      · have hne : (s t == x) = false := beq_false_of_ne h
        simp [h, hne]
    simp_rw [hterm]
    by_cases hx : x ∈ μ.rowLens
    · obtain ⟨t₀, ht₀⟩ := hs_cov x (List.mem_dedup.mpr hx)
      have huniq : ∀ t : Fin q, (if s t = x then m t else 0) = if t = t₀ then m t₀ else 0 := by
        intro t
        by_cases htt : t = t₀
        · subst htt; simp [ht₀]
        · have hne : s t ≠ x := fun h => htt (hs_inj (h.trans ht₀.symm))
          simp [htt, hne]
      simp_rw [huniq]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, m, ht₀]
    · have hzero : ∀ t : Fin q, (if s t = x then m t else 0) = 0 := by
        intro t
        split_ifs with hst
        · subst hst; exact List.count_eq_zero.mpr hx
        · rfl
      simp_rw [hzero]
      simp [List.count_eq_zero.mpr hx]
  have hrowLens_eq : blockRowLens d m = μ.rowLens :=
    list_eq_of_perm_sortedGE (blockRowLens_sorted d m) μ.rowLens_sorted hperm
  refine ⟨d, m, hd_pos, ?_⟩
  unfold blockYoungDiagram
  have h1 : YoungDiagram.ofRowLens (blockRowLens d m) (blockRowLens_sorted d m) =
      YoungDiagram.ofRowLens μ.rowLens μ.rowLens_sorted := by
    congr 1
  rw [h1]
  exact YoungDiagram.ofRowLens_to_rowLens_eq_self

/-! ### Part 3: Theorems for `q ≤ 4` and Analytic `q ≤ 3` -/

/-- **Main Theorem A (Wide Partition Conjecture for All Suffix-Wide Partitions with `q ≤ 4`):**
Every suffix-wide Young diagram `μ` with at most `4` distinct row lengths is Latin. -/
theorem wide_partition_conjecture_q_le_4 (μ : YoungDiagram) (hw : IsSuffixWide μ)
    (hq : distinctRowLengths μ ≤ 4) : IsLatin μ := by
  obtain ⟨d, m, hd, heq⟩ := exists_block_rep_of_distinctRowLengths_le μ hq
  rw [← heq] at hw ⊢
  exact wide_partition_block_q4 d m hd hw

/-- **Main Theorem B (Wide Partition Conjecture — Chow–Fan–Goemans–Vondrák 2003 — for `q ≤ 4`):**
Every wide Young diagram `μ` with at most `4` distinct part sizes is Latin. -/
theorem wide_partition_conjecture_wide_q_le_4 (μ : YoungDiagram) (hw : IsWide μ)
    (hq : distinctRowLengths μ ≤ 4) : IsLatin μ :=
  wide_partition_conjecture_q_le_4 μ hw.isSuffixWide hq

/-- **Main Theorem C (Latin Tableau Conjecture / `CDSColorable` for `q ≤ 4` Distinct Row Lengths):**
Every suffix-wide Young diagram `μ`
with at most `4` distinct row lengths satisfies `μ.toSimpleGraph.CDSColorable`. -/
theorem latin_tableau_conjecture_q_le_4 (μ : YoungDiagram) (hw : IsSuffixWide μ)
    (hq : distinctRowLengths μ ≤ 4) :
    SimpleGraph.CDSColorable (YoungDiagram.toSimpleGraph μ) :=
  (wide_partition_conjecture_q_le_4 μ hw hq).to_CDSColorable

/-- **Main Theorem D (`CDSColorable` for Canonical Wide Partitions with `q ≤ 4`):** -/
theorem latin_tableau_conjecture_wide_q_le_4 (μ : YoungDiagram) (hw : IsWide μ)
    (hq : distinctRowLengths μ ≤ 4) :
    SimpleGraph.CDSColorable (YoungDiagram.toSimpleGraph μ) :=
  latin_tableau_conjecture_q_le_4 μ hw.isSuffixWide hq

/-- **Main Theorem E (Transpose Symmetry — `CDSColorable` for `≤ 4` Distinct Column Lengths):**
Every Young diagram `μ` with at most `4` distinct column lengths and suffix-wide transpose
satisfies `μ.toSimpleGraph.CDSColorable`. -/
theorem latin_tableau_conjecture_col_q_le_4 (μ : YoungDiagram) (hw : IsSuffixWide μ.transpose)
    (hq : distinctColLengths μ ≤ 4) :
    SimpleGraph.CDSColorable (YoungDiagram.toSimpleGraph μ) :=
  (wide_partition_conjecture_q_le_4 μ.transpose hw hq).transpose_to_CDSColorable

/-- **Main Theorem F (Purely Analytic `q ≤ 3` — Zero Computer Certificates):**
Reproves Allsop–Kotlar–Wanless (2026) completely analytically via Theorem 5
(`wide_partition_q3_analytic`). -/
theorem wide_partition_conjecture_q_le_3_analytic (μ : YoungDiagram) (hw : IsSuffixWide μ)
    (hq : distinctRowLengths μ ≤ 3) : IsLatin μ := by
  obtain ⟨d, m, hd, heq⟩ := exists_block_rep_of_distinctRowLengths_le μ hq
  rw [← heq] at hw ⊢
  exact wide_partition_q3_analytic d m hd hw

theorem latin_tableau_conjecture_q_le_3_analytic (μ : YoungDiagram) (hw : IsSuffixWide μ)
    (hq : distinctRowLengths μ ≤ 3) :
    SimpleGraph.CDSColorable (YoungDiagram.toSimpleGraph μ) :=
  (wide_partition_conjecture_q_le_3_analytic μ hw hq).to_CDSColorable

/-! ### Part 4: Six `q = 4` Shapes from Daugherty et al. (`arXiv:2610.29291`) -/

/-- Decidable exact checker for dominance of a sorted positive row-length list over its
conjugate. -/
def checkDomList (w : List ℕ) : Bool :=
  let maxK := w.headD 0
  (List.range (maxK + 1)).all fun k =>
    let lhs := ((List.range k).map fun j => (w.filter fun r => decide (j < r)).length).sum
    let rhs := (w.take k).sum
    decide (lhs ≤ rhs)

/-- Decidable exact checker for `IsSuffixWide` of a concrete sorted positive row-length list. -/
def checkSuffixWideList (w : List ℕ) : Bool :=
  let maxM := w.headD 0
  (List.range (maxM + 1)).all fun M =>
    checkDomList (w.filter fun s => decide (s ≤ M))

private lemma sum_range_rowLen_eq_take (ν : YoungDiagram) (k : ℕ) :
    ∑ i ∈ Finset.range k, ν.rowLen i = (ν.rowLens.take k).sum := by
  have h1 : ∀ (l : List ℕ) (k : ℕ),
      (∑ i ∈ Finset.range k, l.getD i 0) = (l.take k).sum := by
    intro l
    induction l with
    | nil => intro k; simp
    | cons a t ih =>
      intro k
      cases k with
      | zero => simp
      | succ k' =>
        rw [Finset.sum_range_succ', List.take_succ_cons, List.sum_cons]
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        rw [ih k']; ring
  rw [← h1 ν.rowLens k]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i < ν.rowLens.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
      YoungDiagram.get_rowLens]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hi), Option.getD_none]
    rw [YoungDiagram.length_rowLens] at hi
    by_contra hne
    have hpos : 0 < ν.rowLen i := Nat.pos_of_ne_zero hne
    have hcell : (i, 0) ∈ ν := YoungDiagram.mem_iff_lt_rowLen.mpr hpos
    exact hi (YoungDiagram.mem_iff_lt_colLen.mp hcell)

private lemma colLen_eq_filter_length (ν : YoungDiagram) (j : ℕ) :
    ν.colLen j = (ν.rowLens.filter fun r => decide (j < r)).length := by
  have h1 : (ν.rowLens.filter fun r => decide (j < r)).length =
      ((Finset.range (ν.colLen 0)).filter fun i => j < ν.rowLen i).card := by
    have hlen : ∀ (l : List ℕ),
        (l.filter fun r => decide (j < r)).length =
        ((Finset.range l.length).filter fun i => j < l.getD i 0).card := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.filter_cons, List.length_cons]
        have hsplit : ((Finset.range (t.length + 1)).filter fun i => j < (a :: t).getD i 0).card =
            (if j < a then 1 else 0) +
            ((Finset.range t.length).filter fun i => j < t.getD i 0).card := by
          rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          ring
        rw [hsplit, ← ih]
        by_cases hja : j < a <;> simp [hja, Nat.add_comm]
    rw [hlen ν.rowLens, YoungDiagram.length_rowLens]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, hp⟩
      have hi' : i < ν.rowLens.length := by rwa [YoungDiagram.length_rowLens]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some,
          YoungDiagram.get_rowLens] at hp
      exact ⟨hi, hp⟩
    · rintro ⟨hi, hp⟩
      have hi' : i < ν.rowLens.length := by rwa [YoungDiagram.length_rowLens]
      refine ⟨hi, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some,
          YoungDiagram.get_rowLens]
      exact hp
  rw [h1]
  have hcol_le : ν.colLen j ≤ ν.colLen 0 := ν.colLen_anti 0 j (Nat.zero_le j)
  have hset : (Finset.range (ν.colLen 0)).filter (fun i => j < ν.rowLen i) =
      Finset.range (ν.colLen j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hlt⟩
      exact YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hlt)
    · intro hi
      exact ⟨lt_of_lt_of_le hi hcol_le,
        YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi)⟩
  rw [hset, Finset.card_range]

private lemma checkDomList_sound (w : List ℕ) (hsort : w.SortedGE) (hpos : ∀ x ∈ w, 0 < x)
    (hchk : checkDomList w = true) :
    Dominates (YoungDiagram.ofRowLens w hsort) (YoungDiagram.ofRowLens w hsort).transpose := by
  let ν := YoungDiagram.ofRowLens w hsort
  have hrowLens : ν.rowLens = w := YoungDiagram.rowLens_ofRowLens_eq_self hpos
  have hmax : ∀ j, w.headD 0 ≤ j → ν.colLen j = 0 := by
    intro j hj
    rw [colLen_eq_filter_length, hrowLens, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro r hr
    simp only [decide_eq_true_eq, not_lt]
    cases hw : w with
    | nil => simp [hw] at hr
    | cons a rest =>
      rw [hw] at hr hsort
      have hhead : w.headD 0 = a := by simp [hw]
      rw [hhead] at hj
      rcases List.mem_cons.mp hr with rfl | hrest
      · exact hj
      · have hle := (List.pairwise_cons.mp (List.sortedGE_iff_pairwise.mp hsort)).1 r hrest
        omega
  have hchk_le : ∀ k ≤ w.headD 0,
      ∑ j ∈ Finset.range k, ν.colLen j ≤ ∑ i ∈ Finset.range k, ν.rowLen i := by
    intro k hk
    unfold checkDomList at hchk
    rw [List.all_eq_true] at hchk
    have hmem : k ∈ List.range (w.headD 0 + 1) := List.mem_range.mpr (by omega)
    have hk_ok : ((List.range k).map fun j => (w.filter fun r => decide (j < r)).length).sum ≤
        (w.take k).sum := of_decide_eq_true (hchk k hmem)
    rw [sum_range_rowLen_eq_take, hrowLens]
    have hcol_sum : ∑ j ∈ Finset.range k, ν.colLen j =
        ((List.range k).map fun j => (w.filter fun r => decide (j < r)).length).sum := by
      have hlist : ∀ (n : ℕ) (f : ℕ → ℕ),
          ∑ j ∈ Finset.range n, f j = ((List.range n).map f).sum := by
        intro n f
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]; simp
      rw [hlist]
      congr 1; apply List.map_congr_left
      intro j _; rw [colLen_eq_filter_length, hrowLens]
    rwa [hcol_sum]
  intro k
  simp only [YoungDiagram.rowLen_transpose]
  by_cases hk : k ≤ w.headD 0
  · exact hchk_le k hk
  · have hge : w.headD 0 ≤ k := by omega
    have hcol_eq :
        ∑ j ∈ Finset.range k, ν.colLen j = ∑ j ∈ Finset.range (w.headD 0), ν.colLen j := by
      have hsplit : Finset.range k = Finset.range (w.headD 0) ∪ Finset.Ico (w.headD 0) k := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_union]
      · have hzero : ∑ j ∈ Finset.Ico (w.headD 0) k, ν.colLen j = 0 :=
          Finset.sum_eq_zero fun j hj => hmax j (Finset.mem_Ico.mp hj).1
        rw [hzero, add_zero]
      · rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    have hrow_mono :
        ∑ i ∈ Finset.range (w.headD 0), ν.rowLen i ≤ ∑ i ∈ Finset.range k, ν.rowLen i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hge) (fun _ _ _ => Nat.zero_le _)
    rw [hcol_eq]
    exact le_trans (hchk_le (w.headD 0) le_rfl) hrow_mono

theorem checkSuffixWideList_sound (w : List ℕ) (hsort : w.SortedGE) (hpos : ∀ x ∈ w, 0 < x)
    (hchk : checkSuffixWideList w = true) :
    IsSuffixWide (YoungDiagram.ofRowLens w hsort) := by
  let μ := YoungDiagram.ofRowLens w hsort
  have hrowLens : μ.rowLens = w := YoungDiagram.rowLens_ofRowLens_eq_self hpos
  intro M
  have hle_all : ∀ x ∈ w, x ≤ w.headD 0 := by
    intro x hx
    cases hw : w with
    | nil => simp [hw] at hx
    | cons a rest =>
      rw [hw] at hx hsort
      simp only [List.headD_cons]
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact le_rfl
      · exact (List.pairwise_cons.mp (List.sortedGE_iff_pairwise.mp hsort)).1 x hrest
  let M' := min M (w.headD 0)
  have hfilt_eq : μ.rowLens.filter (· ≤ M) = w.filter (fun s => decide (s ≤ M')) := by
    rw [hrowLens]
    apply List.filter_congr
    intro x hx
    have hxm := hle_all x hx
    by_cases h : x ≤ M
    · have h' : x ≤ M' := le_min h hxm
      simp [h, h']
    · have h' : ¬ (x ≤ M') := fun hm => h (le_trans hm (min_le_left _ _))
      simp [h, h']
  have hM'_ok : checkDomList (w.filter fun s => decide (s ≤ M')) = true := by
    unfold checkSuffixWideList at hchk
    rw [List.all_eq_true] at hchk
    exact hchk M' (List.mem_range.mpr (by dsimp [M']; omega))
  have hsort' : (w.filter fun s => decide (s ≤ M')).SortedGE :=
    List.sortedGE_iff_pairwise.mpr
      ((List.sortedGE_iff_pairwise.mp hsort).sublist List.filter_sublist)
  have hpos' : ∀ x ∈ w.filter (fun s => decide (s ≤ M')), 0 < x :=
    fun x hx => hpos x (List.mem_of_mem_filter hx)
  have hdom := checkDomList_sound _ hsort' hpos' hM'_ok
  dsimp only
  have hY : ∀ (h1 : (μ.rowLens.filter (· ≤ M)).SortedGE),
      YoungDiagram.ofRowLens (μ.rowLens.filter (· ≤ M)) h1 =
      YoungDiagram.ofRowLens (w.filter fun s => decide (s ≤ M')) hsort' := by
    intro h1; congr 1
  change Dominates (YoungDiagram.ofRowLens (μ.rowLens.filter (· ≤ M)) _)
    (YoungDiagram.ofRowLens (μ.rowLens.filter (· ≤ M)) _).transpose
  rw [hY]
  exact hdom

/-- Unified concrete constructor for any certified `q ≤ 4` suffix-wide shape `w`. -/
theorem concrete_shape_latin_and_CDS (w : List ℕ) (hsort : w.SortedGE) (hpos : ∀ x ∈ w, 0 < x)
    (hsw_chk : checkSuffixWideList w = true) (hq : w.toFinset.card ≤ 4) :
    IsLatin (YoungDiagram.ofRowLens w hsort) ∧
    SimpleGraph.CDSColorable (YoungDiagram.toSimpleGraph (YoungDiagram.ofRowLens w hsort)) := by
  have hsw := checkSuffixWideList_sound w hsort hpos hsw_chk
  have hq' : distinctRowLengths (YoungDiagram.ofRowLens w hsort) ≤ 4 := by
    unfold distinctRowLengths
    rw [YoungDiagram.rowLens_ofRowLens_eq_self hpos]
    exact hq
  exact ⟨wide_partition_conjecture_q_le_4 _ hsw hq',
         latin_tableau_conjecture_q_le_4 _ hsw hq'⟩

-- Six `q = 4` wide shapes from Daugherty et al. (`arXiv:2610.29291`, Oct 21, 2026, p. 12):

/-- Young diagram `(6, 5, 4, 3, 3)` (`n = 21`). -/
def shape65433 : YoungDiagram := YoungDiagram.ofRowLens [6, 5, 4, 3, 3] (by decide)
/-- Young diagram `(8, 7, 5, 4, 4, 4)`. -/
def shape875444 : YoungDiagram := YoungDiagram.ofRowLens [8, 7, 5, 4, 4, 4] (by decide)
/-- Young diagram `(8, 6, 5, 5, 4, 4)`. -/
def shape865544 : YoungDiagram := YoungDiagram.ofRowLens [8, 6, 5, 5, 4, 4] (by decide)
/-- Young diagram `(7, 6, 6, 5, 4, 4)`. -/
def shape766544 : YoungDiagram := YoungDiagram.ofRowLens [7, 6, 6, 5, 4, 4] (by decide)
/-- Young diagram `(7, 7, 6, 4, 4, 2, 2)`. -/
def shape7764422 : YoungDiagram := YoungDiagram.ofRowLens [7, 7, 6, 4, 4, 2, 2] (by decide)
/-- Young diagram `(7, 7, 5, 5, 4, 2, 2)`. -/
def shape7755422 : YoungDiagram := YoungDiagram.ofRowLens [7, 7, 5, 5, 4, 2, 2] (by decide)

/-- The benchmark shape `(6, 5, 4, 3, 3)` (`n = 21`) from `arXiv:2610.29291`. -/
theorem openShape_6_5_4_3_3_settled :
    IsLatin shape65433 ∧ SimpleGraph.CDSColorable (YoungDiagram.toSimpleGraph shape65433) :=
  concrete_shape_latin_and_CDS [6, 5, 4, 3, 3] (by decide) (by decide) rfl (by decide)

theorem openShape_8_7_5_4_4_4_settled :
    IsLatin shape875444 ∧ SimpleGraph.CDSColorable (YoungDiagram.toSimpleGraph shape875444) :=
  concrete_shape_latin_and_CDS [8, 7, 5, 4, 4, 4] (by decide) (by decide) rfl (by decide)

theorem openShape_8_6_5_5_4_4_settled :
    IsLatin shape865544 ∧ SimpleGraph.CDSColorable (YoungDiagram.toSimpleGraph shape865544) :=
  concrete_shape_latin_and_CDS [8, 6, 5, 5, 4, 4] (by decide) (by decide) rfl (by decide)

theorem openShape_7_6_6_5_4_4_settled :
    IsLatin shape766544 ∧ SimpleGraph.CDSColorable (YoungDiagram.toSimpleGraph shape766544) :=
  concrete_shape_latin_and_CDS [7, 6, 6, 5, 4, 4] (by decide) (by decide) rfl (by decide)

theorem openShape_7_7_6_4_4_2_2_settled :
    IsLatin shape7764422 ∧ SimpleGraph.CDSColorable (YoungDiagram.toSimpleGraph shape7764422) :=
  concrete_shape_latin_and_CDS [7, 7, 6, 4, 4, 2, 2] (by decide) (by decide) rfl (by decide)

theorem openShape_7_7_5_5_4_2_2_settled :
    IsLatin shape7755422 ∧ SimpleGraph.CDSColorable (YoungDiagram.toSimpleGraph shape7755422) :=
  concrete_shape_latin_and_CDS [7, 7, 5, 5, 4, 2, 2] (by decide) (by decide) rfl (by decide)

end WidePartitionQ4

end

end Papers.wide_partition_q4
