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
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.FieldSimp

/-!
# Theorem 4 (Suffix-Wide -> Rect-Wide) and Theorem 5 Part 1 (Universal 0-1 Dual Collapse)

First half of `DualCollapseAndQ3`: `rectG`, Theorem 4, and the convex-hull/staircase foundation
for Theorem 5.
-/

namespace Papers.wide_partition_q4

@[expose] public section

open Finset BigOperators

namespace WidePartitionQ4

/-! ### Rectangle Function `rectG` -/

/-- Rectangle overlap kernel `max 0 (min a s + min b s - s)`. -/
def rectG (s a b : ℚ) : ℚ := max 0 (min a s + min b s - s)

lemma rectG_nonneg (s a b : ℚ) : 0 ≤ rectG s a b := le_max_left _ _

lemma rectG_comm (s a b : ℚ) : rectG s a b = rectG s b a := by
  unfold rectG; ring_nf

lemma rectG_mono {s a₁ a₂ b₁ b₂ : ℚ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    rectG s a₁ b₁ ≤ rectG s a₂ b₂ := by
  unfold rectG
  apply max_le_max_left
  have h1 : min a₁ s ≤ min a₂ s := min_le_min_right s ha
  have h2 : min b₁ s ≤ min b₂ s := min_le_min_right s hb
  linarith

lemma rectG_eq_of_le {s a b : ℚ} (ha : a ≤ s) (hb : b ≤ s) :
    rectG s a b = max 0 (a + b - s) := by
  unfold rectG
  rw [min_eq_left ha, min_eq_left hb]

lemma rectG_zero_left {s b : ℚ} (hs : 0 ≤ s) : rectG s 0 b = 0 := by
  unfold rectG
  rw [min_eq_left hs]
  have : min b s ≤ s := min_le_right b s
  exact max_eq_left (by linarith)

lemma rectG_zero_right {s a : ℚ} (hs : 0 ≤ s) : rectG s a 0 = 0 := by
  rw [rectG_comm]; exact rectG_zero_left hs

/-! ### Theorem 4: Suffix-Wide Implies Continuous Rectangle-Wide (All `q ≥ 1`) -/

/-- Piecewise-linear cumulative profile `P_μ(x)` of a Young diagram `μ` for `0 ≤ x : ℚ`. -/
def diagProf (μ : YoungDiagram) (x : ℚ) : ℚ :=
  let k := Nat.floor x
  (∑ i ∈ Finset.range k, (μ.rowLen i : ℚ)) + (x - (k : ℚ)) * (μ.rowLen k : ℚ)

lemma diagProf_mono_of_dominates {μ ν : YoungDiagram} (hdom : Dominates μ ν)
    {x : ℚ} (hx : 0 ≤ x) :
    diagProf ν x ≤ diagProf μ x := by
  unfold diagProf
  set k := Nat.floor x
  have hθ0 : 0 ≤ x - (k : ℚ) := sub_nonneg.mpr (Nat.floor_le hx)
  have hθ1 : x - (k : ℚ) ≤ 1 := by
    have hlt := Nat.lt_floor_add_one x
    linarith
  have hk0 : (∑ i ∈ Finset.range k, (ν.rowLen i : ℚ)) ≤ ∑ i ∈ Finset.range k, (μ.rowLen i : ℚ) := by
    exact_mod_cast hdom k
  have hk1 : (∑ i ∈ Finset.range (k + 1), (ν.rowLen i : ℚ)) ≤
      ∑ i ∈ Finset.range (k + 1), (μ.rowLen i : ℚ) := by
    exact_mod_cast hdom (k + 1)
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at hk1
  set θ := x - (k : ℚ)
  have h1 : (1 - θ) * (∑ i ∈ Finset.range k, (ν.rowLen i : ℚ)) ≤
      (1 - θ) * (∑ i ∈ Finset.range k, (μ.rowLen i : ℚ)) :=
    mul_le_mul_of_nonneg_left hk0 (by linarith)
  have h2 : θ * ((∑ i ∈ Finset.range k, (ν.rowLen i : ℚ)) + (ν.rowLen k : ℚ)) ≤
      θ * ((∑ i ∈ Finset.range k, (μ.rowLen i : ℚ)) + (μ.rowLen k : ℚ)) :=
    mul_le_mul_of_nonneg_left hk1 hθ0
  linarith

/-- Double-counting identity: `∑_{j < k} μ.colLen j = ∑_{i < μ.colLen 0} min k (μ.rowLen i)`. -/
lemma sum_colLen_eq_sum_min (μ : YoungDiagram) (k : ℕ) :
    ∑ j ∈ Finset.range k, μ.colLen j =
      ∑ i ∈ Finset.range (μ.colLen 0), min k (μ.rowLen i) := by
  let S := μ.cells.filter fun c => c.2 < k
  have hL : S.card = ∑ j ∈ Finset.range k, μ.colLen j := by
    have hpart : S = (Finset.range k).biUnion (fun j => μ.col j) := by
      ext ⟨i, j⟩
      simp only [S, Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_biUnion,
        Finset.mem_range, YoungDiagram.mem_col_iff]
      exact ⟨fun ⟨h1, h2⟩ => ⟨j, h2, h1, rfl⟩, fun ⟨j', hj', h1, h2⟩ => ⟨h1, h2 ▸ hj'⟩⟩
    rw [hpart, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun j _ => (μ.colLen_eq_card).symm
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      rw [YoungDiagram.mem_col_iff] at hc₁ hc₂
      exact hne (hc₁.2.symm.trans hc₂.2)
  have hR : S.card = ∑ i ∈ Finset.range (μ.colLen 0), min k (μ.rowLen i) := by
    have hpart : S = (Finset.range (μ.colLen 0)).biUnion
        (fun i => (μ.row i).filter fun c => c.2 < k) := by
      ext ⟨i, j⟩
      simp only [S, Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_biUnion,
        Finset.mem_range, YoungDiagram.mem_row_iff]
      constructor
      · rintro ⟨h1, h2⟩
        have hi : i < μ.colLen 0 := by
          rw [← YoungDiagram.mem_iff_lt_colLen]
          exact μ.up_left_mem le_rfl (Nat.zero_le j) h1
        exact ⟨i, hi, ⟨h1, rfl⟩, h2⟩
      · rintro ⟨i', _, ⟨h1, _⟩, h2⟩
        exact ⟨h1, h2⟩
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hfilt : (μ.row i).filter (fun c => c.2 < k) =
          ({i} : Finset ℕ) ×ˢ Finset.range (min k (μ.rowLen i)) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, YoungDiagram.row_eq_prod, Finset.mem_product,
          Finset.mem_singleton, Finset.mem_range, lt_min_iff]
        tauto
      rw [hfilt, Finset.card_product, Finset.card_singleton, Finset.card_range, one_mul]
    · intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      simp only [Finset.mem_filter, YoungDiagram.mem_row_iff] at hc₁ hc₂
      exact hne (hc₁.1.2.symm.trans hc₂.1.2)
  rw [← hL, hR]

/-- Column length `μ.colLen k` counts rows of `μ` of length `> k`. -/
lemma colLen_eq_count_gt (μ : YoungDiagram) (k : ℕ) :
    μ.colLen k = ((Finset.range (μ.colLen 0)).filter fun i => k < μ.rowLen i).card := by
  have hset : (Finset.range (μ.colLen 0)).filter (fun i => k < μ.rowLen i) =
      Finset.range (μ.colLen k) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, ← YoungDiagram.mem_iff_lt_rowLen,
      YoungDiagram.mem_iff_lt_colLen]
    constructor
    · exact fun h => h.2
    · intro hi
      exact ⟨lt_of_lt_of_le hi (μ.colLen_anti 0 k (Nat.zero_le k)), hi⟩
  rw [hset, Finset.card_range]

/-- Conjugate profile identity: `diagProf μ.transpose x = ∑_{i < μ.colLen 0} min x (μ.rowLen i)`
for all `0 ≤ x : ℚ`. -/
lemma diagProf_transpose_eq_sum_min (μ : YoungDiagram) {x : ℚ} (hx : 0 ≤ x) :
    diagProf μ.transpose x = ∑ i ∈ Finset.range (μ.colLen 0), min x (μ.rowLen i : ℚ) := by
  unfold diagProf
  set k := Nat.floor x
  have hkx : (k : ℚ) ≤ x := Nat.floor_le hx
  have hxk1 : x < (k : ℚ) + 1 := Nat.lt_floor_add_one x
  simp only [YoungDiagram.rowLen_transpose]
  have h1 : (∑ j ∈ Finset.range k, (μ.colLen j : ℚ)) =
      ∑ i ∈ Finset.range (μ.colLen 0), (min k (μ.rowLen i) : ℚ) := by
    exact_mod_cast sum_colLen_eq_sum_min μ k
  have h2 : (μ.colLen k : ℚ) =
      ∑ i ∈ Finset.range (μ.colLen 0), if k < μ.rowLen i then (1 : ℚ) else 0 := by
    rw [colLen_eq_count_gt μ k, ← Finset.sum_boole]
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hlt : k < μ.rowLen i
  · rw [ite_eq_left hlt, mul_one]
    have hle1 : (k : ℚ) + 1 ≤ (μ.rowLen i : ℚ) := by exact_mod_cast hlt
    have hmin1 : min x (μ.rowLen i : ℚ) = x := min_eq_left (le_of_lt (lt_of_lt_of_le hxk1 hle1))
    have hmin2 : min (k : ℚ) (μ.rowLen i : ℚ) = (k : ℚ) :=
      min_eq_left (by exact_mod_cast le_of_lt hlt)
    rw [hmin1, hmin2]; ring
  · rw [ite_eq_right hlt, mul_zero, add_zero]
    have hle : μ.rowLen i ≤ k := not_lt.mp hlt
    have hle_q : (μ.rowLen i : ℚ) ≤ x := le_trans (by exact_mod_cast hle) hkx
    have hle_k : (μ.rowLen i : ℚ) ≤ (k : ℚ) := by exact_mod_cast hle
    rw [min_eq_right hle_q, min_eq_right hle_k]

lemma sum_range_add_Ico (f : ℕ → ℚ) {a b : ℕ} (h : a ≤ b) :
    (∑ i ∈ Finset.range a, f i) + ∑ i ∈ Finset.Ico a b, f i = ∑ i ∈ Finset.range b, f i := by
  rw [← Finset.sum_union]
  · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  · rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2; omega

/-- Concavity slope bound for `diagProf ν`: if `ν.rowLen i > b` for `i < R` and
`ν.rowLen i ≤ b` for `i ≥ R`,
then `diagProf ν a - diagProf ν R ≤ (a - R) * b` for all `0 ≤ a : ℚ`. -/
lemma diagProf_slope_bound (ν : YoungDiagram) (b : ℚ) (R : ℕ)
    (hgt : ∀ i < R, b < (ν.rowLen i : ℚ))
    (hle : ∀ i, R ≤ i → (ν.rowLen i : ℚ) ≤ b)
    {a : ℚ} (ha : 0 ≤ a) :
    diagProf ν a - diagProf ν (R : ℚ) ≤ (a - (R : ℚ)) * b := by
  have hR_prof : diagProf ν (R : ℚ) = ∑ i ∈ Finset.range R, (ν.rowLen i : ℚ) := by
    unfold diagProf
    rw [Nat.floor_natCast]
    simp
  rw [hR_prof]
  unfold diagProf
  set k := Nat.floor a
  set θ := a - (k : ℚ)
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le ha)
  have hθ1 : θ ≤ 1 := by
    have := Nat.lt_floor_add_one a; linarith
  by_cases hRk : R ≤ k
  · have hsplit : (∑ i ∈ Finset.range k, (ν.rowLen i : ℚ)) =
        (∑ i ∈ Finset.range R, (ν.rowLen i : ℚ)) + ∑ i ∈ Finset.Ico R k, (ν.rowLen i : ℚ) :=
      (sum_range_add_Ico _ hRk).symm
    have hsum_le : ∑ i ∈ Finset.Ico R k, (ν.rowLen i : ℚ) ≤ ((k : ℚ) - (R : ℚ)) * b := by
      calc ∑ i ∈ Finset.Ico R k, (ν.rowLen i : ℚ)
          ≤ ∑ _i ∈ Finset.Ico R k, b :=
            Finset.sum_le_sum fun i hi => hle i (Finset.mem_Ico.mp hi).1
        _ = ((Finset.Ico R k).card : ℚ) * b := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((k : ℚ) - (R : ℚ)) * b := by rw [Nat.card_Ico, Nat.cast_sub hRk]
    have hlast : θ * (ν.rowLen k : ℚ) ≤ θ * b :=
      mul_le_mul_of_nonneg_left (hle k hRk) hθ0
    have ha_eq : a - (R : ℚ) = ((k : ℚ) - (R : ℚ)) + θ := by dsimp [θ]; ring
    dsimp only
    rw [hsplit, ha_eq]
    linarith
  · have hk1R : k + 1 ≤ R := not_le.mp hRk
    have hsplit : (∑ i ∈ Finset.range R, (ν.rowLen i : ℚ)) =
        (∑ i ∈ Finset.range k, (ν.rowLen i : ℚ)) + (ν.rowLen k : ℚ) +
        ∑ i ∈ Finset.Ico (k + 1) R, (ν.rowLen i : ℚ) := by
      rw [← sum_range_add_Ico _ hk1R, Finset.sum_range_succ]
    have hsum_ge :
        ((R : ℚ) - ((k : ℚ) + 1)) * b ≤ ∑ i ∈ Finset.Ico (k + 1) R, (ν.rowLen i : ℚ) := by
      calc ((R : ℚ) - ((k : ℚ) + 1)) * b
          = ((Finset.Ico (k + 1) R).card : ℚ) * b := by
            rw [Nat.card_Ico, Nat.cast_sub hk1R]; push_cast; ring
        _ = ∑ _i ∈ Finset.Ico (k + 1) R, b := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Finset.Ico (k + 1) R, (ν.rowLen i : ℚ) :=
            Finset.sum_le_sum fun i hi => le_of_lt (hgt i (Finset.mem_Ico.mp hi).2)
    have hmid : (1 - θ) * b ≤ (1 - θ) * (ν.rowLen k : ℚ) :=
      mul_le_mul_of_nonneg_left (le_of_lt (hgt k (by omega))) (by linarith)
    have ha_eq : (R : ℚ) - a = (1 - θ) + ((R : ℚ) - ((k : ℚ) + 1)) := by dsimp [θ]; ring
    dsimp only
    rw [hsplit]
    linarith

/-- Helper: sum of `f` over a `List ℕ` equals sum over `Finset.range l.length`. -/
lemma list_map_sum_eq_sum_range (l : List ℕ) (f : ℕ → ℚ) :
    (l.map f).sum = ∑ i : Fin l.length, f l[i] := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, ih]
    symm
    change (∑ i : Fin (t.length + 1), f (a :: t)[i]) = f a + ∑ i : Fin t.length, f t[i]
    rw [Fin.sum_univ_succ]
    simp

lemma sum_rowLen_eq_map_sum (μ : YoungDiagram) (f : ℕ → ℚ) :
    (∑ i ∈ Finset.range (μ.colLen 0), f (μ.rowLen i)) = (μ.rowLens.map f).sum := by
  rw [list_map_sum_eq_sum_range, ← YoungDiagram.length_rowLens, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact (YoungDiagram.get_rowLens (μ := μ) (i := i.val) (h := i.isLt)).symm

/-- Helper: filtering out elements where `f x = 0` preserves `(l.map f).sum`. -/
lemma list_sum_map_filter_eq {l : List ℕ} {p : ℕ → Bool} {f : ℕ → ℚ}
    (hzero : ∀ x ∈ l, p x = false → f x = 0) :
    ((l.filter p).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons]
    have iht := ih (fun x hx => hzero x (List.mem_cons_of_mem a hx))
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hzero a List.mem_cons_self hp, zero_add, iht]
    · simp only [↓reduceIte, List.map_cons, List.sum_cons, iht]

/-- **Theorem 4 (Suffix-Wide Implies Continuous Rectangle-Wide, all `q ≥ 1`).**
For any suffix-wide Young diagram `μ` and any `a, b : ℚ` with `0 ≤ a`, `0 ≤ b`:
`∑ i < μ.colLen 0, rectG (μ.rowLen i : ℚ) a b ≤ a * b`. -/
theorem suffixWide_rectWide_diag {μ : YoungDiagram} (hsw : IsSuffixWide μ)
    (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∑ i ∈ Finset.range (μ.colLen 0), rectG (μ.rowLen i : ℚ) a b ≤ a * b := by
  suffices hmain : ∀ a b : ℚ, 0 ≤ a → 0 ≤ b → a ≤ b →
      ∑ i ∈ Finset.range (μ.colLen 0), rectG (μ.rowLen i : ℚ) a b ≤ a * b by
    rcases le_total a b with hab | hba
    · exact hmain a b ha hb hab
    · simp_rw [rectG_comm _ a b]
      rw [mul_comm]
      exact hmain b a hb ha hba
  clear a b ha hb
  intro a b ha hb hab
  let M : ℕ := if a + b = 0 then 0 else Nat.ceil (a + b) - 1
  have hM_iff : ∀ s : ℕ, 0 < s → ((s : ℚ) < a + b ↔ s ≤ M) := by
    intro s hs
    dsimp [M]
    split_ifs with h0
    · rw [h0]; constructor
      · intro h; exfalso; have : (0 : ℚ) ≤ (s : ℚ) := Nat.cast_nonneg s; linarith
      · intro h; omega
    · have hpos : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm h0)
      have hceil_pos : 0 < Nat.ceil (a + b) := Nat.ceil_pos.mpr hpos
      rw [← Nat.lt_ceil]
      omega
  let w := μ.rowLens.filter (fun s => decide (s ≤ M))
  have hsort : w.SortedGE :=
    List.sortedGE_iff_pairwise.mpr
      ((List.sortedGE_iff_pairwise.mp μ.rowLens_sorted).sublist List.filter_sublist)
  let ν := YoungDiagram.ofRowLens w hsort
  have hdom : Dominates ν ν.transpose := by
    have h := hsw M
    convert h using 2
  have hw_pos : ∀ x ∈ w, 0 < x := fun x hx =>
    μ.pos_of_mem_rowLens x (List.mem_of_mem_filter hx)
  have hν_rowLens : ν.rowLens = w := YoungDiagram.rowLens_ofRowLens_eq_self hw_pos
  -- Step 1: Restrict sum from `μ` to suffix `ν` (rows with `s > M` contribute `0`!)
  have hlhs_eq_ν :
      (∑ i ∈ Finset.range (μ.colLen 0), rectG (μ.rowLen i : ℚ) a b) =
        ∑ i ∈ Finset.range (ν.colLen 0), rectG (ν.rowLen i : ℚ) a b := by
    rw [sum_rowLen_eq_map_sum μ (fun s => rectG (s : ℚ) a b),
        sum_rowLen_eq_map_sum ν (fun s => rectG (s : ℚ) a b), hν_rowLens]
    symm
    apply list_sum_map_filter_eq (f := fun s : ℕ => rectG (s : ℚ) a b)
    intro s hs hfalse
    have hs_pos : 0 < s := μ.pos_of_mem_rowLens s hs
    have hgt : ¬ (s ≤ M) := of_decide_eq_false hfalse
    have hge : a + b ≤ (s : ℚ) := not_lt.mp (fun hlt => hgt ((hM_iff s hs_pos).mp hlt))
    unfold rectG
    have h1 : min a (s : ℚ) ≤ a := min_le_left _ _
    have h2 : min b (s : ℚ) ≤ b := min_le_left _ _
    exact max_eq_left (by linarith)
  rw [hlhs_eq_ν]
  -- Step 2: Every row of `ν` satisfies `ν.rowLen i < a + b`, so `rectG = min a + min b - rowLen`
  have hν_lt : ∀ i < ν.colLen 0, (ν.rowLen i : ℚ) < a + b := by
    intro i hi
    have hlen : i < ν.rowLens.length := by rw [YoungDiagram.length_rowLens]; exact hi
    have hmem : ν.rowLen i ∈ w := by
      rw [← hν_rowLens, ← YoungDiagram.get_rowLens (h := hlen)]
      exact List.getElem_mem hlen
    have hpos : 0 < ν.rowLen i := hw_pos _ hmem
    have hleM : ν.rowLen i ≤ M := of_decide_eq_true (List.mem_filter.mp hmem).2
    exact (hM_iff _ hpos).mpr hleM
  have hlhs_lin : (∑ i ∈ Finset.range (ν.colLen 0), rectG (ν.rowLen i : ℚ) a b) =
      diagProf ν.transpose a + diagProf ν.transpose b -
        ∑ i ∈ Finset.range (ν.colLen 0), (ν.rowLen i : ℚ) := by
    rw [diagProf_transpose_eq_sum_min ν ha, diagProf_transpose_eq_sum_min ν hb,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hlt := hν_lt i (Finset.mem_range.mp hi)
    unfold rectG
    apply max_eq_right
    rcases le_total a (ν.rowLen i : ℚ) with h1 | h1 <;>
      rcases le_total b (ν.rowLen i : ℚ) with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2]; linarith
    · rw [min_eq_left h1, min_eq_right h2]; linarith
    · rw [min_eq_right h1, min_eq_left h2]; linarith
    · rw [min_eq_right h1, min_eq_right h2]
      have : (0 : ℚ) ≤ (ν.rowLen i : ℚ) := Nat.cast_nonneg _; linarith
  rw [hlhs_lin]
  -- Step 3: Let `R := #{i < ν.colLen 0 | b < ν.rowLen i}`
  let S_R := (Finset.range (ν.colLen 0)).filter fun i => b < (ν.rowLen i : ℚ)
  let R := S_R.card
  have hSR_eq : S_R = Finset.range R := by
    -- Since `ν.rowLen` is antitone, `S_R` is a downward-closed subset of `range (ν.colLen 0)`
    have hdown : ∀ i j, j ∈ S_R → i ≤ j → i ∈ S_R := by
      intro i j hj hij
      simp only [S_R, Finset.mem_filter, Finset.mem_range] at hj ⊢
      refine ⟨lt_of_le_of_lt hij hj.1, lt_of_lt_of_le hj.2 ?_⟩
      exact_mod_cast ν.rowLen_anti i j hij
    have hsub : ∀ i, i ∈ S_R ↔ i < R := by
      intro i
      constructor
      · intro hi
        have hinc : Finset.range (i + 1) ⊆ S_R := by
          intro k hk
          exact hdown k i hi (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
        have hcard := Finset.card_le_card hinc
        rw [Finset.card_range] at hcard
        exact hcard
      · intro hi
        by_contra hnot
        have hinc : S_R ⊆ Finset.range i := by
          intro k hk
          rw [Finset.mem_range]
          by_contra hge
          exact hnot (hdown i k hk (not_lt.mp hge))
        have hcard := Finset.card_le_card hinc
        rw [Finset.card_range] at hcard
        omega
    ext i; rw [hsub i, Finset.mem_range]
  have hR_le_len : R ≤ ν.colLen 0 := by
    calc R = S_R.card := rfl
      _ ≤ (Finset.range (ν.colLen 0)).card := Finset.card_filter_le _ _
      _ = ν.colLen 0 := Finset.card_range _
  have hR_gt : ∀ i < R, b < (ν.rowLen i : ℚ) := by
    intro i hi
    have hmem : i ∈ S_R := by rw [hSR_eq, Finset.mem_range]; exact hi
    exact (Finset.mem_filter.mp hmem).2
  have hR_le : ∀ i, R ≤ i → (ν.rowLen i : ℚ) ≤ b := by
    intro i hi
    by_cases hlt : i < ν.colLen 0
    · have hnot : i ∉ S_R := by rw [hSR_eq, Finset.mem_range]; omega
      simp only [S_R, Finset.mem_filter, Finset.mem_range, hlt, true_and, not_lt] at hnot
      exact hnot
    · have h0 : ν.rowLen i = 0 := by
        by_contra hne
        have hpos : 0 < ν.rowLen i := Nat.pos_of_ne_zero hne
        have hcell : (i, 0) ∈ ν := YoungDiagram.mem_iff_lt_rowLen.mpr hpos
        exact hlt (YoungDiagram.mem_iff_lt_colLen.mp hcell)
      rw [h0]; simpa using hb
  -- Rewrite `∑ ν.rowLen i - diagProf ν.transpose b = diagProf ν R - R * b`
  have hdiff_b : (∑ i ∈ Finset.range (ν.colLen 0), (ν.rowLen i : ℚ)) - diagProf ν.transpose b =
      diagProf ν (R : ℚ) - (R : ℚ) * b := by
    rw [diagProf_transpose_eq_sum_min ν hb, ← Finset.sum_sub_distrib]
    rw [← sum_range_add_Ico _ hR_le_len]
    have hpart1 : ∑ i ∈ Finset.range R, ((ν.rowLen i : ℚ) - min b (ν.rowLen i : ℚ)) =
        (∑ i ∈ Finset.range R, (ν.rowLen i : ℚ)) - (R : ℚ) * b := by
      have : ∑ i ∈ Finset.range R, ((ν.rowLen i : ℚ) - min b (ν.rowLen i : ℚ)) =
          ∑ i ∈ Finset.range R, ((ν.rowLen i : ℚ) - b) :=
        Finset.sum_congr rfl fun i hi => by
          rw [min_eq_left (le_of_lt (hR_gt i (Finset.mem_range.mp hi)))]
      rw [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hpart2 :
        ∑ i ∈ Finset.Ico R (ν.colLen 0), ((ν.rowLen i : ℚ) - min b (ν.rowLen i : ℚ)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [min_eq_right (hR_le i (Finset.mem_Ico.mp hi).1), sub_self]
    have hR_prof : diagProf ν (R : ℚ) = ∑ i ∈ Finset.range R, (ν.rowLen i : ℚ) := by
      unfold diagProf; rw [Nat.floor_natCast]; simp
    rw [hpart1, hpart2, add_zero, hR_prof]
  have hdom_a : diagProf ν.transpose a ≤ diagProf ν a := diagProf_mono_of_dominates hdom ha
  have hslope : diagProf ν a - diagProf ν (R : ℚ) ≤ (a - (R : ℚ)) * b :=
    diagProf_slope_bound ν b R hR_gt hR_le ha
  linarith

/-- Theorem 4 specialized to `blockYoungDiagram d m`: for any suffix-wide `(d, m)` (`d u > 0`),
`∑ t : Fin q, m t * rectG (blockSize d t) a b ≤ a * b` for all `a, b ≥ 0`. -/
theorem suffixWide_implies_rectWide {q : ℕ} (d m : Fin q → ℕ) (hd : ∀ u, 0 < d u)
    (hsw : IsSuffixWide (blockYoungDiagram d m))
    (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∑ t : Fin q, (m t : ℚ) * rectG (blockSize d t : ℚ) a b ≤ a * b := by
  let μ := blockYoungDiagram d m
  have hrowLens : μ.rowLens = blockRowLens d m :=
    YoungDiagram.rowLens_ofRowLens_eq_self (blockRowLens_pos d m hd)
  have hsum_eq : (∑ t : Fin q, (m t : ℚ) * rectG (blockSize d t : ℚ) a b) =
      ∑ i ∈ Finset.range (μ.colLen 0), rectG (μ.rowLen i : ℚ) a b := by
    rw [sum_rowLen_eq_map_sum μ (fun s => rectG (s : ℚ) a b), hrowLens]
    unfold blockRowLens
    rw [List.map_flatten, List.sum_flatten, List.map_map, List.map_ofFn]
    have hcomp : (fun t : Fin q => ((List.map (fun s : ℕ => rectG (s : ℚ) a b)
        (List.replicate (m t) (blockSize d t))).sum)) =
        (fun t : Fin q => (m t : ℚ) * rectG (blockSize d t : ℚ) a b) := by
      ext t
      rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul]
    rw [show (List.sum ∘ List.map (fun s : ℕ => rectG (s : ℚ) a b)) ∘
        (fun t : Fin q => List.replicate (m t) (blockSize d t)) =
        fun t : Fin q => (m t : ℚ) * rectG (blockSize d t : ℚ) a b from hcomp]
    rw [List.sum_ofFn]
  rw [hsum_eq]
  exact suffixWide_rectWide_diag hsw a b ha hb

/-! ### Theorem 5: Universal 0-1 Dual Collapse (Steps 2–3 over `ℚ`, All `q ≥ 1`) -/

/-- A valid continuous staircase `Y : List (ℚ × ℚ)` has positive outer corners
with strictly increasing widths `A₁ < ... < Aₚ` and strictly decreasing heights
`B₁ > ... > Bₚ > 0`. -/
def ValidStair (Y : List (ℚ × ℚ)) : Prop :=
  (∀ p ∈ Y, 0 < p.1 ∧ 0 < p.2) ∧
  Y.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2)

/-- Area of a valid staircase `Y`: `A₁(B₁ - B₂) + ... + Aₚ Bₚ`. -/
def stairArea : List (ℚ × ℚ) → ℚ
  | [] => 0
  | [(A, B)] => A * B
  | (A₁, B₁) :: (A₂, B₂) :: rest => A₁ * (B₁ - B₂) + stairArea ((A₂, B₂) :: rest)

/-- Maximum of `rectG s` over corners of `Y` (and `0`). -/
def stairMaxG (s : ℚ) : List (ℚ × ℚ) → ℚ
  | [] => 0
  | (A, B) :: rest => max (rectG s A B) (stairMaxG s rest)

lemma stairMaxG_nonneg (s : ℚ) (Y : List (ℚ × ℚ)) : 0 ≤ stairMaxG s Y := by
  induction Y with
  | nil => exact le_rfl
  | cons p rest ih => exact le_trans ih (le_max_right _ _)

lemma rectG_le_stairMaxG {s : ℚ} {Y : List (ℚ × ℚ)} {p : ℚ × ℚ} (hp : p ∈ Y) :
    rectG s p.1 p.2 ≤ stairMaxG s Y := by
  induction Y with
  | nil => simp at hp
  | cons q rest ih =>
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact le_max_left _ _
    · exact le_trans (ih hrest) (le_max_right _ _)

lemma stairMaxG_le_iff {s : ℚ} {Y : List (ℚ × ℚ)} {c : ℚ} (hc : 0 ≤ c) :
    stairMaxG s Y ≤ c ↔ ∀ p ∈ Y, rectG s p.1 p.2 ≤ c := by
  induction Y with
  | nil => simp [stairMaxG, hc]
  | cons q rest ih =>
    simp only [stairMaxG, max_le_iff, ih, List.mem_cons, forall_eq_or_imp]

/-- Transpose of a staircase: `(Y.map Prod.swap).reverse`. -/
def stairTranspose (Y : List (ℚ × ℚ)) : List (ℚ × ℚ) :=
  (Y.map Prod.swap).reverse

lemma validStair_transpose {Y : List (ℚ × ℚ)} (hY : ValidStair Y) :
    ValidStair (stairTranspose Y) := by
  rcases hY with ⟨hpos, hpair⟩
  constructor
  · intro p hp
    unfold stairTranspose at hp
    rw [List.mem_reverse, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    exact ⟨(hpos q hq).2, (hpos q hq).1⟩
  · unfold stairTranspose
    rw [List.pairwise_reverse, List.pairwise_map]
    exact hpair.imp (fun h => ⟨h.2, h.1⟩)

lemma stairMaxG_transpose (s : ℚ) (Y : List (ℚ × ℚ)) :
    stairMaxG s (stairTranspose Y) = stairMaxG s Y := by
  apply le_antisymm
  · rw [stairMaxG_le_iff (stairMaxG_nonneg s Y)]
    intro p hp
    unfold stairTranspose at hp
    rw [List.mem_reverse, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    rw [Prod.fst_swap, Prod.snd_swap, rectG_comm]
    exact rectG_le_stairMaxG hq
  · rw [stairMaxG_le_iff (stairMaxG_nonneg s _)]
    intro q hq
    have hp : q.swap ∈ stairTranspose Y := by
      unfold stairTranspose
      rw [List.mem_reverse, List.mem_map]
      exact ⟨q, hq, rfl⟩
    have hle := rectG_le_stairMaxG (s := s) hp
    simpa [rectG_comm] using hle

/-- Helper: `stairArea (Y ++ [(A, B)])` formula for proving
`stairArea (stairTranspose Y) = stairArea Y`. -/
lemma stairArea_append_singleton (Y : List (ℚ × ℚ)) (hY : Y ≠ []) (A B : ℚ) :
    stairArea (Y ++ [(A, B)]) = stairArea Y + (A - (Y.getLast hY).1) * B := by
  induction Y with
  | nil => exact absurd rfl hY
  | cons p rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, stairArea, List.getLast_singleton]
      ring
    | cons q r2 =>
      simp only [List.cons_append, stairArea]
      have hrec := ih (by simp)
      simp only [List.cons_append] at hrec
      rw [hrec]
      have hlast : (p :: q :: r2).getLast hY = (q :: r2).getLast (by simp) :=
        List.getLast_cons (by simp)
      rw [hlast]
      ring

lemma stairArea_transpose (Y : List (ℚ × ℚ)) :
    stairArea (stairTranspose Y) = stairArea Y := by
  induction Y with
  | nil => simp [stairTranspose, stairArea]
  | cons p rest ih =>
    unfold stairTranspose at ih ⊢
    rw [List.map_cons, List.reverse_cons]
    cases rest with
    | nil => simp [stairArea, mul_comm]
    | cons q r2 =>
      have hne : (List.map Prod.swap (q :: r2)).reverse ≠ [] := by simp
      rw [stairArea_append_singleton _ hne, ih]
      have hlast : ((List.map Prod.swap (q :: r2)).reverse).getLast hne = q.swap := by
        simp
      rw [hlast]
      simp only [stairArea, Prod.fst_swap, Prod.snd_swap]
      ring

/-- **Key 6-case corner inequality** (Equation (5) of Theorem 5):
For `0 < A₁ < A₂`, `A₁ ≤ B₂ < B₁`, `θ = A₁ / A₂`, and ANY `s : ℚ`:
`rectG s A₁ B₁ ≤ θ * rectG s A₂ B₁ + (1 - θ) * rectG s A₂ B₂`. -/
lemma corner_elim_ineq {s A₁ A₂ B₁ B₂ : ℚ}
    (hA1_pos : 0 < A₁) (hA : A₁ < A₂) (hAB : A₁ ≤ B₂) (hB : B₂ < B₁) :
    rectG s A₁ B₁ ≤ (A₁ / A₂) * rectG s A₂ B₁ + (1 - A₁ / A₂) * rectG s A₂ B₂ := by
  have hA2_pos : 0 < A₂ := lt_trans hA1_pos hA
  have hθ_pos : 0 < A₁ / A₂ := div_pos hA1_pos hA2_pos
  have hθ_lt1 : A₁ / A₂ < 1 := (div_lt_one hA2_pos).mpr hA
  have h1mθ_pos : 0 < 1 - A₁ / A₂ := by linarith
  -- Clear denominator `A₂ > 0`: multiply both sides by `A₂`!
  suffices hmul : A₂ * rectG s A₁ B₁ ≤ A₁ * rectG s A₂ B₁ + (A₂ - A₁) * rectG s A₂ B₂ by
    have h1 : A₂ * ((A₁ / A₂) * rectG s A₂ B₁ + (1 - A₁ / A₂) * rectG s A₂ B₂) =
        A₁ * rectG s A₂ B₁ + (A₂ - A₁) * rectG s A₂ B₂ := by
      field_simp [ne_of_gt hA2_pos]
    nlinarith
  -- Case split into the 4 regimes of `s` (6 subcases total)
  by_cases hs1 : s ≤ A₁
  · -- Case 1: `s ≤ A₁`
    have h1 : rectG s A₁ B₁ = max 0 s := by
      unfold rectG; rw [min_eq_right hs1, min_eq_right (by linarith)]; ring_nf
    have h2 : rectG s A₂ B₁ = max 0 s := by
      unfold rectG; rw [min_eq_right (by linarith), min_eq_right (by linarith)]; ring_nf
    have h3 : rectG s A₂ B₂ = max 0 s := by
      unfold rectG; rw [min_eq_right (by linarith), min_eq_right (by linarith)]; ring_nf
    rw [h1, h2, h3]; linarith
  · push Not at hs1
    by_cases hs2 : s ≤ B₂
    · -- Case 2: `A₁ < s ≤ B₂`
      have h1 : rectG s A₁ B₁ = A₁ := by
        unfold rectG
        rw [min_eq_left (le_of_lt hs1), min_eq_right (by linarith), add_sub_cancel_right]
        exact max_eq_right (le_of_lt hA1_pos)
      have h2 : rectG s A₂ B₁ = min A₂ s := by
        unfold rectG
        have hB1 : min B₁ s = s := min_eq_right (by linarith)
        rw [hB1, add_sub_cancel_right]
        exact max_eq_right (le_min (le_of_lt hA2_pos) (by linarith))
      have h3 : rectG s A₂ B₂ = min A₂ s := by
        unfold rectG
        rw [min_eq_right hs2, add_sub_cancel_right]
        exact max_eq_right (le_min (le_of_lt hA2_pos) (by linarith))
      rw [h1, h2, h3]
      have hle : A₁ ≤ min A₂ s := le_min (le_of_lt hA) (le_of_lt hs1)
      nlinarith
    · push Not at hs2
      by_cases hs3 : s ≤ B₁
      · -- Case 3: `B₂ < s ≤ B₁`
        have h1 : rectG s A₁ B₁ = A₁ := by
          unfold rectG
          rw [min_eq_left (by linarith), min_eq_right hs3, add_sub_cancel_right]
          exact max_eq_right (le_of_lt hA1_pos)
        rw [h1]
        by_cases hsA2 : A₂ ≤ s
        · -- Subcase 3a: `A₂ ≤ s`
          have h2 : rectG s A₂ B₁ = A₂ := by
            unfold rectG
            rw [min_eq_left hsA2, min_eq_right hs3, add_sub_cancel_right]
            exact max_eq_right (le_of_lt hA2_pos)
          have h3 : 0 ≤ rectG s A₂ B₂ := rectG_nonneg _ _ _
          rw [h2]; nlinarith
        · -- Subcase 3b: `s < A₂`
          push Not at hsA2
          have h2 : rectG s A₂ B₁ = s := by
            unfold rectG
            rw [min_eq_right (le_of_lt hsA2), min_eq_right hs3, add_sub_cancel_right]
            exact max_eq_right (by linarith)
          have h3 : rectG s A₂ B₂ = B₂ := by
            unfold rectG
            rw [min_eq_right (le_of_lt hsA2), min_eq_left (le_of_lt hs2)]
            have : s + B₂ - s = B₂ := by ring
            rw [this]; exact max_eq_right (by linarith)
          rw [h2, h3]; nlinarith
      · -- Case 4: `B₁ < s`
        push Not at hs3
        by_cases hsum : A₁ + B₁ ≤ s
        · have h1 : rectG s A₁ B₁ = 0 := by
            unfold rectG
            rw [min_eq_left (by linarith), min_eq_left (le_of_lt hs3)]
            exact max_eq_left (by linarith)
          rw [h1]
          have h2 := rectG_nonneg s A₂ B₁
          have h3 := rectG_nonneg s A₂ B₂
          nlinarith
        · push Not at hsum
          have h1 : rectG s A₁ B₁ = A₁ + B₁ - s := by
            unfold rectG
            rw [min_eq_left (by linarith), min_eq_left (le_of_lt hs3)]
            exact max_eq_right (by linarith)
          rw [h1]
          by_cases hsA2 : A₂ ≤ s
          · -- Subcase 4a: `A₂ ≤ s`
            have h2 : A₂ + B₁ - s ≤ rectG s A₂ B₁ := by
              unfold rectG
              rw [min_eq_left hsA2, min_eq_left (le_of_lt hs3)]
              exact le_max_right _ _
            have h3 : 0 ≤ rectG s A₂ B₂ := rectG_nonneg _ _ _
            nlinarith
          · -- Subcase 4b: `s < A₂`
            push Not at hsA2
            have h2 : rectG s A₂ B₁ = B₁ := by
              unfold rectG
              rw [min_eq_right (le_of_lt hsA2), min_eq_left (le_of_lt hs3)]
              have : s + B₁ - s = B₁ := by ring
              rw [this]; exact max_eq_right (by linarith)
            have h3 : rectG s A₂ B₂ = B₂ := by
              unfold rectG
              rw [min_eq_right (le_of_lt hsA2), min_eq_left (by linarith)]
              have : s + B₂ - s = B₂ := by ring
              rw [this]; exact max_eq_right (by linarith)
            rw [h2, h3]; nlinarith

/-- **Step 3 of Theorem 5 (Convex-Hull Corner Elimination on `Y`)**:
If `∑ t, m t * rectG (s t) a b ≤ a * b` for all single rectangles `(a, b) ≥ 0`, then
`∑ t, m t * stairMaxG (s t) Y ≤ stairArea Y` for every valid staircase `Y`! -/
theorem stair_corner_elim {q : ℕ} (s m : Fin q → ℚ) (hm : ∀ t, 0 ≤ m t)
    (hrect : ∀ a b : ℚ, 0 ≤ a → 0 ≤ b → ∑ t : Fin q, m t * rectG (s t) a b ≤ a * b) :
    ∀ (n : ℕ) (Y : List (ℚ × ℚ)), Y.length = n → ValidStair Y →
      ∑ t : Fin q, m t * stairMaxG (s t) Y ≤ stairArea Y := by
  intro n
  induction n with
  | zero =>
    intro Y hlen _
    have hnil : Y = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil; simp [stairMaxG, stairArea]
  | succ n ih =>
    intro Y hlen hY
    cases n with
    | zero =>
      -- `Y.length = 1`: single rectangle!
      rcases List.length_eq_one_iff.mp hlen with ⟨⟨A, B⟩, rfl⟩
      have hpos := hY.1 (A, B) List.mem_cons_self
      simp only [stairMaxG, stairArea]
      have heq : ∀ t, max (rectG (s t) A B) 0 = rectG (s t) A B :=
        fun t => max_eq_left (rectG_nonneg _ _ _)
      simp_rw [heq]
      exact hrect A B (le_of_lt hpos.1) (le_of_lt hpos.2)
    | succ k =>
      -- `Y.length = k + 2 ≥ 2`: WLOG `A₁ ≤ B₂` via `stairTranspose`!
      suffices hmain : ∀ (Z : List (ℚ × ℚ)), Z.length = k + 2 → ValidStair Z →
          (∀ A₁ B₁ A₂ B₂ rest, Z = (A₁, B₁) :: (A₂, B₂) :: rest → A₁ ≤ B₂) →
          ∑ t : Fin q, m t * stairMaxG (s t) Z ≤ stairArea Z by
        rcases Y with _ | ⟨⟨A₁, B₁⟩, _ | ⟨⟨A₂, B₂⟩, rest⟩⟩
        · simp at hlen
        · simp at hlen
        · by_cases hAB : A₁ ≤ B₂
          · exact hmain _ hlen hY (fun _ _ _ _ _ heq => by cases heq; exact hAB)
          · push Not at hAB
            -- Transpose `Y`: first two elements of `stairTranspose Y` satisfy `A'₁ ≤ B'₂`!
            rw [← stairArea_transpose]
            simp_rw [← stairMaxG_transpose _ ((A₁, B₁) :: (A₂, B₂) :: rest)]
            apply hmain (stairTranspose ((A₁, B₁) :: (A₂, B₂) :: rest))
            · simp only [stairTranspose, List.length_reverse, List.length_map]; exact hlen
            · exact validStair_transpose hY
            · intro A₁' B₁' A₂' B₂' rest' htr
              have hrev : ((A₁, B₁) :: (A₂, B₂) :: rest).map Prod.swap =
                  ((A₁', B₁') :: (A₂', B₂') :: rest').reverse := by
                have := congrArg List.reverse htr
                simpa [stairTranspose] using this
              have hmem1 : (B₁', A₁') ∈ (A₂, B₂) :: rest := by
                have hlast : (A₁', B₁') ∈ ((A₂, B₂) :: rest).map Prod.swap := by
                  have h1 : (((A₁, B₁) :: (A₂, B₂) :: rest).map Prod.swap).getLast (by simp) =
                      (A₁', B₁') := by
                    simp [hrev]
                  rw [← h1]
                  have h2 : (((A₁, B₁) :: (A₂, B₂) :: rest).map Prod.swap).getLast (by simp) =
                      (((A₂, B₂) :: rest).map Prod.swap).getLast (by simp) := by
                    simp only [List.map_cons]
                    exact List.getLast_cons (by simp)
                  rw [h2]
                  exact List.getLast_mem _
                rcases List.mem_map.mp hlast with ⟨⟨x, y⟩, hxy, heq⟩
                simp only [Prod.swap, Prod.mk.injEq] at heq
                rcases heq with ⟨rfl, rfl⟩
                exact hxy
              have hA1'_le_B2 : A₁' ≤ B₂ := by
                rcases List.mem_cons.mp hmem1 with h | h
                · cases h; exact le_rfl
                · have hp := (List.pairwise_cons.mp (List.pairwise_cons.mp hY.2).2).1 (B₁', A₁') h
                  exact le_of_lt hp.2
              have hmem2 : (B₂', A₂') ∈ (A₁, B₁) :: (A₂, B₂) :: rest := by
                have h2 : (A₂', B₂') ∈ ((A₁, B₁) :: (A₂, B₂) :: rest).map Prod.swap := by
                  rw [hrev, List.mem_reverse]; simp
                rcases List.mem_map.mp h2 with ⟨⟨x, y⟩, hxy, heq⟩
                simp only [Prod.swap, Prod.mk.injEq] at heq
                rcases heq with ⟨rfl, rfl⟩
                exact hxy
              have hA1_le_B2' : A₁ ≤ B₂' := by
                rcases List.mem_cons.mp hmem2 with h | h
                · cases h; exact le_rfl
                · have hp := (List.pairwise_cons.mp hY.2).1 (B₂', A₂') h
                  exact le_of_lt hp.1
              linarith
      -- Now prove `hmain` assuming `Z = (A₁, B₁) :: (A₂, B₂) :: rest` with `A₁ ≤ B₂`!
      intro Z hZlen hZ hAB_cond
      rcases Z with _ | ⟨⟨A₁, B₁⟩, _ | ⟨⟨A₂, B₂⟩, rest⟩⟩
      · simp at hZlen
      · simp at hZlen
      · have hAB : A₁ ≤ B₂ := hAB_cond A₁ B₁ A₂ B₂ rest rfl
        have hpos1 := hZ.1 (A₁, B₁) List.mem_cons_self
        have hpos2 := hZ.1 (A₂, B₂) (List.mem_cons_of_mem _ List.mem_cons_self)
        have hpair1 := List.pairwise_cons.mp hZ.2
        have hpair12 := hpair1.1 (A₂, B₂) List.mem_cons_self
        have hpair2 := List.pairwise_cons.mp hpair1.2
        let Ym : List (ℚ × ℚ) := (A₂, B₂) :: rest
        let Yp : List (ℚ × ℚ) := (A₂, B₁) :: rest
        have hYm_len : Ym.length = k + 1 := by simp [Ym] at hZlen ⊢; omega
        have hYp_len : Yp.length = k + 1 := by simp [Yp] at hZlen ⊢; omega
        have hYm_valid : ValidStair Ym := by
          refine ⟨fun p hp => hZ.1 p (List.mem_cons_of_mem _ hp), hpair1.2⟩
        have hYp_valid : ValidStair Yp := by
          refine ⟨?_, ?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hrest
            · exact ⟨hpos2.1, hpos1.2⟩
            · exact hZ.1 p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest))
          · rw [List.pairwise_cons]
            refine ⟨?_, hpair2.2⟩
            intro p hp
            have hp2 := hpair2.1 p hp
            exact ⟨hp2.1, lt_trans hp2.2 hpair12.2⟩
        -- Area identity: `θ * Area(Y⁺) + (1 - θ) * Area(Y⁻) = Area(Z)` for `θ = A₁ / A₂`!
        let θ : ℚ := A₁ / A₂
        have hA2_pos : 0 < A₂ := hpos2.1
        have hθ0 : 0 ≤ θ := le_of_lt (div_pos hpos1.1 hA2_pos)
        have hθ1 : θ ≤ 1 := le_of_lt ((div_lt_one hA2_pos).mpr hpair12.1)
        have hAreaZ :
            stairArea ((A₁, B₁) :: (A₂, B₂) :: rest) = A₁ * (B₁ - B₂) + stairArea Ym := rfl
        have hAreaYp : stairArea Yp = A₂ * (B₁ - B₂) + stairArea Ym := by
          cases rest with
          | nil => simp only [Yp, Ym, stairArea]; ring
          | cons q r' => simp only [Yp, Ym, stairArea]; ring
        have hArea_conv : θ * stairArea Yp + (1 - θ) * stairArea Ym =
            stairArea ((A₁, B₁) :: (A₂, B₂) :: rest) := by
          rw [hAreaZ, hAreaYp]
          dsimp [θ]
          field_simp [ne_of_gt hA2_pos]
          ring
        -- Pointwise `stairMaxG` bound for every `t : Fin q`!
        have hG_conv : ∀ t : Fin q,
            stairMaxG (s t) ((A₁, B₁) :: (A₂, B₂) :: rest) ≤
              θ * stairMaxG (s t) Yp + (1 - θ) * stairMaxG (s t) Ym := by
          intro t
          simp only [stairMaxG]
          apply max_le
          · have h1 := corner_elim_ineq (s := s t) hpos1.1 hpair12.1 hAB hpair12.2
            have h2 : rectG (s t) A₂ B₁ ≤ stairMaxG (s t) Yp :=
              rectG_le_stairMaxG (p := (A₂, B₁)) List.mem_cons_self
            have h3 : rectG (s t) A₂ B₂ ≤ stairMaxG (s t) Ym :=
              rectG_le_stairMaxG (p := (A₂, B₂)) List.mem_cons_self
            have h4 : θ * rectG (s t) A₂ B₁ ≤ θ * stairMaxG (s t) Yp :=
              mul_le_mul_of_nonneg_left h2 hθ0
            have h5 : (1 - θ) * rectG (s t) A₂ B₂ ≤ (1 - θ) * stairMaxG (s t) Ym :=
              mul_le_mul_of_nonneg_left h3 (by linarith)
            dsimp [θ] at h4 h5 ⊢
            linarith
          · -- `stairMaxG (s t) Ym ≤ stairMaxG (s t) Yp` since `B₂ < B₁`!
            have hmono : stairMaxG (s t) Ym ≤ stairMaxG (s t) Yp := by
              rw [stairMaxG_le_iff (stairMaxG_nonneg _ _)]
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hrest
              · exact le_trans (rectG_mono le_rfl (le_of_lt hpair12.2))
                  (rectG_le_stairMaxG (p := (A₂, B₁)) List.mem_cons_self)
              · exact rectG_le_stairMaxG (List.mem_cons_of_mem _ hrest)
            have hle :
                stairMaxG (s t) Ym ≤ θ * stairMaxG (s t) Yp + (1 - θ) * stairMaxG (s t) Ym := by
              have : θ * stairMaxG (s t) Ym ≤ θ * stairMaxG (s t) Yp :=
                mul_le_mul_of_nonneg_left hmono hθ0
              linarith
            exact hle
        -- Apply IH to `Yp` and `Ym`!
        have hIHp := ih Yp hYp_len hYp_valid
        have hIHm := ih Ym hYm_len hYm_valid
        calc ∑ t : Fin q, m t * stairMaxG (s t) ((A₁, B₁) :: (A₂, B₂) :: rest)
            ≤ ∑ t : Fin q, m t * (θ * stairMaxG (s t) Yp + (1 - θ) * stairMaxG (s t) Ym) :=
              Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hG_conv t) (hm t)
          _ = θ * (∑ t : Fin q, m t * stairMaxG (s t) Yp) +
              (1 - θ) * (∑ t : Fin q, m t * stairMaxG (s t) Ym) := by
              simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              congr 1 <;> refine Finset.sum_congr rfl fun t _ => by ring
          _ ≤ θ * stairArea Yp + (1 - θ) * stairArea Ym := by
              have h1 := mul_le_mul_of_nonneg_left hIHp hθ0
              have h2 := mul_le_mul_of_nonneg_left hIHm (show 0 ≤ 1 - θ by linarith)
              linarith
          _ = stairArea ((A₁, B₁) :: (A₂, B₂) :: rest) := hArea_conv

end WidePartitionQ4

end

end Papers.wide_partition_q4
