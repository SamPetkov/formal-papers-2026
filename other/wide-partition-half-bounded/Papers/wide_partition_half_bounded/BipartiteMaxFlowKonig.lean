module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "A Purely Analytic All-q Resolution of the Wide Partition and Latin Tableau
Conjectures Under the Half-Bounded Aspect Condition lambda_1 <= 2 lambda_ell",
Hexagon 2612.01620v1 (2026), https://hexagonmath.org/2612.01620v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/wide-partition-all-q-half-bounded-lean/tree/c14a02711b030abaffffe286fa503c0ce4554f2d
-/

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Bipartite Max-Flow Min-Cut and Konig Edge Coloring

Sections 1-3 of `BipartiteColoringEngines`: prefix-sum dominance helpers, bipartite max-flow
min-cut, and Konig's edge-coloring theorem.
-/

namespace Papers.wide_partition_half_bounded

@[expose] public section

open Finset BigOperators

namespace HalfBoundedWPC

-- ============================================================================
-- SECTION 1: ANTITONE PREFIX / SUFFIX SUM EXTREMALITY
-- ============================================================================

/-- For an antitone function `f : Fin N → ℕ`, any subset `S` of size `s` has sum at most the
prefix sum over `{i : Fin N | i.val < s}`. -/
theorem sum_le_prefix_sum_of_antitone {N : ℕ} (f : Fin N → ℕ)
    (hanti : ∀ i j : Fin N, i.val ≤ j.val → f j ≤ f i)
    (S : Finset (Fin N)) :
    ∑ i ∈ S, f i ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < S.card), f i := by
  classical
  set s := S.card
  set Pref : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => i.val < s)
  have hs_le : s ≤ N := by
    have := Finset.card_le_univ S
    simpa [s] using this
  have hPref_card : Pref.card = s := by
    have hinj : Pref.card = (Pref.image Fin.val).card :=
      (Finset.card_image_of_injective Pref Fin.val_injective).symm
    have himg : Pref.image Fin.val = Finset.range s := by
      ext x
      simp only [Pref, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hx; exact ⟨⟨x, lt_of_lt_of_le hx hs_le⟩, hx, rfl⟩
    rw [hinj, himg, Finset.card_range]
  by_cases hsN : s = N
  · have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by simpa [s] using hsN)
    have hP_univ : Pref = Finset.univ :=
        Finset.eq_univ_of_card Pref (by simpa [hPref_card] using hsN)
    rw [hS_univ, hP_univ]
  · have hs_lt : s < N := lt_of_le_of_ne hs_le hsN
    let pivot : ℕ := f ⟨s, hs_lt⟩
    have hcard_eq : (S \ Pref).card = (Pref \ S).card := by
      have h1 : (S \ Pref).card + (S ∩ Pref).card = S.card :=
          Finset.card_sdiff_add_card_inter S Pref
      have h2 : (Pref \ S).card + (Pref ∩ S).card = Pref.card :=
          Finset.card_sdiff_add_card_inter Pref S
      rw [Finset.inter_comm] at h2
      omega
    have h1 : ∑ i ∈ S \ Pref, f i ≤ (S \ Pref).card * pivot := by
      calc ∑ i ∈ S \ Pref, f i
          ≤ ∑ _i ∈ S \ Pref, pivot := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hnot : ¬ i.val < s := by
              intro hlt
              exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
            exact hanti ⟨s, hs_lt⟩ i (Nat.le_of_not_lt hnot)
        _ = (S \ Pref).card * pivot := by simp
    have h2 : (Pref \ S).card * pivot ≤ ∑ i ∈ Pref \ S, f i := by
      calc (Pref \ S).card * pivot
          = ∑ _i ∈ Pref \ S, pivot := by simp
        _ ≤ ∑ i ∈ Pref \ S, f i := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hlt : i.val < s := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
            exact hanti i ⟨s, hs_lt⟩ (le_of_lt hlt)
    have hmul : (S \ Pref).card * pivot = (Pref \ S).card * pivot := by rw [hcard_eq]
    have hS_split : ∑ i ∈ S, f i = (∑ i ∈ S \ Pref, f i) + ∑ i ∈ S ∩ Pref, f i := by
      have h := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := S) (s₂ := Pref)) (f := f)
      rw [Finset.sdiff_inter_self_left] at h
      exact h.symm
    have hP_split : ∑ i ∈ Pref, f i = (∑ i ∈ Pref \ S, f i) + ∑ i ∈ Pref ∩ S, f i := by
      have h := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := Pref) (s₂ := S)) (f := f)
      rw [Finset.sdiff_inter_self_left] at h
      exact h.symm
    rw [Finset.inter_comm] at hP_split
    omega

/-- For an antitone function `f : Fin N → ℕ`, any subset `A` with complement size `a = Aᶜ.card`
has sum at least the suffix sum over `{i : Fin N | a ≤ i.val}`. -/
theorem suffix_sum_le_of_antitone {N : ℕ} (f : Fin N → ℕ)
    (hanti : ∀ i j : Fin N, i.val ≤ j.val → f j ≤ f i)
    (A : Finset (Fin N)) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin N => Aᶜ.card ≤ i.val), f i ≤ ∑ i ∈ A, f i := by
  classical
  set a := Aᶜ.card
  set Suf : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => a ≤ i.val)
  have ha_le : a ≤ N := by
    have := Finset.card_le_univ Aᶜ
    simpa [a] using this
  have hA_card : A.card + a = N := by
    have := Finset.card_add_card_compl A
    simp only [Fintype.card_fin] at this
    exact this
  have hSuf_card : Suf.card = A.card := by
    have hcompl : (Finset.univ.filter (fun i : Fin N => i.val < a)).card = a := by
      set Pref := Finset.univ.filter (fun i : Fin N => i.val < a)
      have hinj : Pref.card = (Pref.image Fin.val).card :=
        (Finset.card_image_of_injective Pref Fin.val_injective).symm
      have himg : Pref.image Fin.val = Finset.range a := by
        ext x
        simp only [Pref, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hx; exact ⟨⟨x, lt_of_lt_of_le hx ha_le⟩, hx, rfl⟩
      rw [hinj, himg, Finset.card_range]
    have hpart : (Finset.univ.filter (fun i : Fin N => i.val < a)).card + Suf.card = N := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
        (p := fun i : Fin N => i.val < a)
      have heq : Finset.univ.filter (fun i : Fin N => ¬ i.val < a) = Suf := by
        ext i; simp [Suf]
      rw [heq] at h
      simpa using h
    omega
  by_cases haN : a = N
  · have hSuf_empty : Suf = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hSuf_empty, Finset.sum_empty]
    exact Nat.zero_le _
  · have ha_lt : a < N := lt_of_le_of_ne ha_le haN
    let pivot : ℕ := f ⟨a, ha_lt⟩
    have hcard_eq : (Suf \ A).card = (A \ Suf).card := by
      have h1 : (Suf \ A).card + (Suf ∩ A).card = Suf.card := Finset.card_sdiff_add_card_inter Suf A
      have h2 : (A \ Suf).card + (A ∩ Suf).card = A.card := Finset.card_sdiff_add_card_inter A Suf
      rw [Finset.inter_comm] at h2
      omega
    have h1 : ∑ i ∈ Suf \ A, f i ≤ (Suf \ A).card * pivot := by
      calc ∑ i ∈ Suf \ A, f i
          ≤ ∑ _i ∈ Suf \ A, pivot := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hge : a ≤ i.val := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
            exact hanti ⟨a, ha_lt⟩ i hge
        _ = (Suf \ A).card * pivot := by simp
    have h2 : (A \ Suf).card * pivot ≤ ∑ i ∈ A \ Suf, f i := by
      calc (A \ Suf).card * pivot
          = ∑ _i ∈ A \ Suf, pivot := by simp
        _ ≤ ∑ i ∈ A \ Suf, f i := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hnot : ¬ a ≤ i.val := by
              intro hge
              exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hge⟩)
            exact hanti i ⟨a, ha_lt⟩ (le_of_lt (Nat.lt_of_not_ge hnot))
    have hmul : (Suf \ A).card * pivot = (A \ Suf).card * pivot := by rw [hcard_eq]
    have hSuf_split : ∑ i ∈ Suf, f i = (∑ i ∈ Suf \ A, f i) + ∑ i ∈ Suf ∩ A, f i := by
      have h := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := Suf) (s₂ := A)) (f := f)
      rw [Finset.sdiff_inter_self_left] at h
      exact h.symm
    have hA_split : ∑ i ∈ A, f i = (∑ i ∈ A \ Suf, f i) + ∑ i ∈ A ∩ Suf, f i := by
      have h := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := A) (s₂ := Suf)) (f := f)
      rw [Finset.sdiff_inter_self_left] at h
      exact h.symm
    rw [Finset.inter_comm] at hA_split
    omega

-- ============================================================================
-- SECTION 2: FINITE BIPARTITE MAX-FLOW MIN-CUT & BINARY MATRIX COMPLETION
-- ============================================================================

section BipartiteMaxFlow

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Valid integral flow on a bipartite network with source capacities `a`, sink capacities `b`,
and edge capacities `c`. -/
def ValidFlow (a : α → ℕ) (b : β → ℕ) (c : α → β → ℕ) (f : α → β → ℕ) : Prop :=
  (∀ u v, f u v ≤ c u v) ∧ (∀ u, ∑ v, f u v ≤ a u) ∧ (∀ v, ∑ u, f u v ≤ b v)

/-- Total value of a bipartite flow `f`. -/
def flowVal (f : α → β → ℕ) : ℕ := ∑ u, ∑ v, f u v

/-- A residual augmenting path from an unsaturated source to an unsaturated sink,
represented as its list of forward edges `[(u₀, v₀), ..., (uₖ, vₖ)]`, with implicit
backward edges `(u_{i+1}, v_i)` for `i < k`. -/
private def AugPath (a : α → ℕ) (b : β → ℕ) (c : α → β → ℕ) (f : α → β → ℕ)
    (p : List (α × β)) : Prop :=
  ∃ _hne : 0 < p.length,
    (∑ v, f p[0].1 v < a p[0].1) ∧
    (∑ u, f u p[p.length - 1].2 < b p[p.length - 1].2) ∧
    (∀ i (hi : i < p.length), f p[i].1 p[i].2 < c p[i].1 p[i].2) ∧
    (∀ i (hi : i + 1 < p.length), 0 < f p[i + 1].1 p[i].2)

private lemma augPath_shortcut_left {a : α → ℕ} {b : β → ℕ} {c : α → β → ℕ} {f : α → β → ℕ}
    {p : List (α × β)} (hp : AugPath a b c f p)
    {i j : ℕ} (hij : i < j) (hj : j < p.length) (heq : p[i].1 = p[j].1) :
    ∃ p' : List (α × β), p'.length < p.length ∧ AugPath a b c f p' := by
  rcases hp with ⟨hne, hstart, hend, hfwd, hbwd⟩
  let p' := p.take i ++ p.drop j
  have htake_len : (p.take i).length = i := List.length_take_of_le (le_of_lt (lt_trans hij hj))
  have hdrop_len : (p.drop j).length = p.length - j := List.length_drop
  have hlen : p'.length = i + (p.length - j) := by
    simp only [p', List.length_append, htake_len, hdrop_len]
  have hlt : p'.length < p.length := by omega
  have hpos : 0 < p'.length := by omega
  have hget : ∀ (k : ℕ) (hk : k < p'.length),
      p'[k] = if hki : k < i then p[k]'(by omega) else p[k - i + j]'(by omega) := by
    intro k hk
    dsimp [p']
    split_ifs with hki
    · rw [List.getElem_append_left (by omega), List.getElem_take]
    · rw [List.getElem_append_right (by omega), List.getElem_drop]
      congr 1; omega
  refine ⟨p', hlt, hpos, ?_, ?_, ?_, ?_⟩
  · rw [hget 0 hpos]
    split_ifs with h0
    · exact hstart
    · have hi0 : i = 0 := by omega
      have h0j : 0 - i + j = j := by omega
      simp_rw [h0j]
      rw [← heq]
      have hi_eq : p[i].1 = p[0].1 := by congr 1; simp [hi0]
      rw [hi_eq]; exact hstart
  · rw [hget (p'.length - 1) (by omega)]
    have hnot : ¬ (p'.length - 1 < i) := by omega
    rw [dite_eq_right hnot]
    have hlast : p'.length - 1 - i + j = p.length - 1 := by omega
    simp_rw [hlast]
    exact hend
  · intro k hk
    rw [hget k hk]
    split_ifs with hki
    · exact hfwd k (by omega)
    · exact hfwd (k - i + j) (by omega)
  · intro k hk
    rw [hget (k + 1) hk, hget k (by omega)]
    split_ifs with h1 h2
    · exact hbwd k (by omega)
    · omega
    · have hk_eq : k + 1 = i := by omega
      have hsub : k + 1 - i + j = j := by omega
      simp_rw [hsub]
      rw [← heq]
      convert hbwd k (by omega) using 2; simp [hk_eq]
    · have h1' : k + 1 - i + j = (k - i + j) + 1 := by omega
      simp_rw [h1']
      exact hbwd (k - i + j) (by omega)

private lemma augPath_shortcut_right {a : α → ℕ} {b : β → ℕ} {c : α → β → ℕ} {f : α → β → ℕ}
    {p : List (α × β)} (hp : AugPath a b c f p)
    {i j : ℕ} (hij : i < j) (hj : j < p.length) (heq : p[i].2 = p[j].2) :
    ∃ p' : List (α × β), p'.length < p.length ∧ AugPath a b c f p' := by
  rcases hp with ⟨hne, hstart, hend, hfwd, hbwd⟩
  let p' := p.take (i + 1) ++ p.drop (j + 1)
  have htake_len : (p.take (i + 1)).length = i + 1 := List.length_take_of_le (by omega)
  have hdrop_len : (p.drop (j + 1)).length = p.length - (j + 1) := List.length_drop
  have hlen : p'.length = (i + 1) + (p.length - (j + 1)) := by
    simp only [p', List.length_append, htake_len, hdrop_len]
  have hlt : p'.length < p.length := by omega
  have hpos : 0 < p'.length := by omega
  have hget : ∀ (k : ℕ) (hk : k < p'.length),
      p'[k] = if hki : k < i + 1 then p[k]'(by omega) else p[k - (i + 1) + (j + 1)]'(by omega) := by
    intro k hk
    dsimp [p']
    split_ifs with hki
    · rw [List.getElem_append_left (by omega), List.getElem_take]
    · rw [List.getElem_append_right (by omega), List.getElem_drop]
      congr 1; omega
  refine ⟨p', hlt, hpos, ?_, ?_, ?_, ?_⟩
  · rw [hget 0 hpos, dite_eq_left (by omega)]
    exact hstart
  · rw [hget (p'.length - 1) (by omega)]
    split_ifs with hlast
    · have hj_last : j = p.length - 1 := by omega
      have hidx : p'.length - 1 = i := by omega
      simp_rw [hidx]
      rw [heq]
      convert hend using 2 <;> simp [hj_last]
    · have hidx : p'.length - 1 - (i + 1) + (j + 1) = p.length - 1 := by omega
      simp_rw [hidx]
      exact hend
  · intro k hk
    rw [hget k hk]
    split_ifs with hki
    · exact hfwd k (by omega)
    · exact hfwd (k - (i + 1) + (j + 1)) (by omega)
  · intro k hk
    rw [hget (k + 1) hk, hget k (by omega)]
    split_ifs with h1 h2
    · exact hbwd k (by omega)
    · omega
    · have hk_eq : k = i := by omega
      have hsub : k + 1 - (i + 1) + (j + 1) = j + 1 := by omega
      simp_rw [hsub, hk_eq]
      rw [heq]
      exact hbwd j (by omega)
    · have h1' : k + 1 - (i + 1) + (j + 1) = (k - (i + 1) + (j + 1)) + 1 := by omega
      simp_rw [h1']
      exact hbwd (k - (i + 1) + (j + 1)) (by omega)

omit [Fintype α] [Fintype β] in
private noncomputable def augPathFlip (f : α → β → ℕ) (p : List (α × β)) (u : α) (v : β) : ℕ := by
  classical
  exact if (∃ i, ∃ (_ : i < p.length), p[i].1 = u ∧ p[i].2 = v) then f u v + 1
    else if (∃ i, ∃ (_ : i + 1 < p.length), p[i + 1].1 = u ∧ p[i].2 = v) then f u v - 1
    else f u v

private lemma augPath_flip_row_eq [DecidableEq α]
    {a : α → ℕ} {b : β → ℕ} {c : α → β → ℕ} {f : α → β → ℕ}
    {p : List (α × β)} (hp : AugPath a b c f p)
    (hnodupL : ∀ i j (hi : i < p.length) (hj : j < p.length), p[i].1 = p[j].1 → i = j)
    (hnodupR : ∀ i j (hi : i < p.length) (hj : j < p.length), p[i].2 = p[j].2 → i = j)
    (u : α) :
    ∑ v, augPathFlip f p u v =
      if u = (p[0]'(hp.1)).1 then (∑ v, f u v) + 1 else ∑ v, f u v := by
  classical
  rcases hp with ⟨hne, hstart, hend, hfwd, hbwd⟩
  let isFwd (u : α) (v : β) : Prop := ∃ i, ∃ (_ : i < p.length), p[i].1 = u ∧ p[i].2 = v
  let isBwd (u : α) (v : β) : Prop := ∃ i, ∃ (_ : i + 1 < p.length), p[i + 1].1 = u ∧ p[i].2 = v
  have hf'_def : ∀ u v, augPathFlip f p u v =
      if isFwd u v then f u v + 1 else if isBwd u v then f u v - 1 else f u v := by
    intro u v; simp [augPathFlip, isFwd, isBwd]
  by_cases hmem : ∃ i, ∃ (_ : i < p.length), p[i].1 = u
  · rcases hmem with ⟨i, hi, rfl⟩
    by_cases hi0 : i = 0
    · subst hi0
      rw [ite_eq_left rfl]
      have honly : ∀ v, augPathFlip f p p[0].1 v =
          if v = p[0].2 then f p[0].1 v + 1 else f p[0].1 v := by
        intro v
        rw [hf'_def]
        by_cases hv : v = p[0].2
        · subst hv; rw [ite_eq_left ⟨0, hne, rfl, rfl⟩, ite_eq_left rfl]
        · rw [ite_eq_right, ite_eq_right, ite_eq_right hv]
          · rintro ⟨j, hj, hu_eq, _⟩
            have := hnodupL (j + 1) 0 hj hne hu_eq
            omega
          · rintro ⟨j, hj, hu_eq, hv_eq⟩
            have hj0 := hnodupL j 0 hj hne hu_eq
            subst hj0; exact hv hv_eq.symm
      simp_rw [honly]
      have hsplit : ∑ v : β, (if v = p[0].2 then f p[0].1 v + 1 else f p[0].1 v) =
          (∑ v : β, f p[0].1 v) + (∑ v : β, if v = p[0].2 then 1 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => by split_ifs <;> omega
      rw [hsplit]; simp
    · have hne0 : p[i].1 ≠ p[0].1 := fun h => hi0 (hnodupL i 0 hi hne h)
      rw [ite_eq_right hne0]
      let v_add := p[i].2
      let v_sub := p[i - 1].2
      have hv_ne : v_add ≠ v_sub := fun h => by
        have := hnodupR i (i - 1) hi (by omega) h; omega
      have hpos_sub : 0 < f p[i].1 v_sub := by
        have h := hbwd (i - 1) (by omega)
        have h1 : i - 1 + 1 = i := by omega
        simpa [v_sub, h1] using h
      have hvals : ∀ v, augPathFlip f p p[i].1 v =
          if v = v_add then f p[i].1 v + 1
          else if v = v_sub then f p[i].1 v - 1 else f p[i].1 v := by
        intro v
        rw [hf'_def]
        by_cases hv1 : v = v_add
        · subst hv1; rw [ite_eq_left ⟨i, hi, rfl, rfl⟩, ite_eq_left rfl]
        · by_cases hv2 : v = v_sub
          · subst hv2
            have hnf : ¬ isFwd p[i].1 v_sub := by
              rintro ⟨j, hj, hu_eq, hv_eq⟩
              have hji := hnodupL j i hj hi hu_eq
              subst hji; exact hv1 hv_eq.symm
            have hb : isBwd p[i].1 v_sub := by
              refine ⟨i - 1, by omega, ?_, rfl⟩
              have h1 : i - 1 + 1 = i := by omega
              simp [h1]
            rw [ite_eq_right hnf, ite_eq_left hb, ite_eq_right hv1, ite_eq_left rfl]
          · have hnf : ¬ isFwd p[i].1 v := by
              rintro ⟨j, hj, hu_eq, hv_eq⟩
              have hji := hnodupL j i hj hi hu_eq
              subst hji; exact hv1 hv_eq.symm
            have hnb : ¬ isBwd p[i].1 v := by
              rintro ⟨j, hj, hu_eq, hv_eq⟩
              have hji := hnodupL (j + 1) i hj hi hu_eq
              have hjeq : j = i - 1 := by omega
              subst hjeq; exact hv2 hv_eq.symm
            rw [ite_eq_right hnf, ite_eq_right hnb, ite_eq_right hv1, ite_eq_right hv2]
      simp_rw [hvals]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v_add)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hv_ne.symm, Finset.mem_univ v_sub⟩)]
      rw [ite_eq_left rfl, ite_eq_right hv_ne.symm, ite_eq_left rfl]
      have hrest : ∑ x ∈ (Finset.univ.erase v_add).erase v_sub,
          (if x = v_add then f p[i].1 x + 1
            else if x = v_sub then f p[i].1 x - 1 else f p[i].1 x) =
          ∑ x ∈ (Finset.univ.erase v_add).erase v_sub, f p[i].1 x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hx
        rw [ite_eq_right hx.2.1, ite_eq_right hx.1]
      rw [hrest]
      have horig : ∑ v : β, f p[i].1 v =
          f p[i].1 v_add + (f p[i].1 v_sub +
            ∑ x ∈ (Finset.univ.erase v_add).erase v_sub, f p[i].1 x) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v_add)]
        congr 1
        rw [← Finset.add_sum_erase _ _
          (Finset.mem_erase.mpr ⟨hv_ne.symm, Finset.mem_univ v_sub⟩)]
      rw [horig]; omega
  · have hne0 : u ≠ p[0].1 := fun h => hmem ⟨0, hne, h.symm⟩
    rw [ite_eq_right hne0]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hf'_def]
    rw [ite_eq_right, ite_eq_right]
    · rintro ⟨j, hj, hu_eq, _⟩; exact hmem ⟨j + 1, hj, hu_eq⟩
    · rintro ⟨j, hj, hu_eq, _⟩; exact hmem ⟨j, hj, hu_eq⟩

private lemma augPath_flip_col_eq [DecidableEq β]
    {a : α → ℕ} {b : β → ℕ} {c : α → β → ℕ} {f : α → β → ℕ}
    {p : List (α × β)} (hp : AugPath a b c f p)
    (hnodupL : ∀ i j (hi : i < p.length) (hj : j < p.length), p[i].1 = p[j].1 → i = j)
    (hnodupR : ∀ i j (hi : i < p.length) (hj : j < p.length), p[i].2 = p[j].2 → i = j)
    (v : β) :
    ∑ u, augPathFlip f p u v =
      if v = (p[p.length - 1]'(Nat.sub_lt hp.1 Nat.one_pos)).2
      then (∑ u, f u v) + 1 else ∑ u, f u v := by
  classical
  rcases hp with ⟨hne, hstart, hend, hfwd, hbwd⟩
  let isFwd (u : α) (v : β) : Prop := ∃ i, ∃ (_ : i < p.length), p[i].1 = u ∧ p[i].2 = v
  let isBwd (u : α) (v : β) : Prop := ∃ i, ∃ (_ : i + 1 < p.length), p[i + 1].1 = u ∧ p[i].2 = v
  have hf'_def : ∀ u v, augPathFlip f p u v =
      if isFwd u v then f u v + 1 else if isBwd u v then f u v - 1 else f u v := by
    intro u v; simp [augPathFlip, isFwd, isBwd]
  by_cases hmem : ∃ i, ∃ (_ : i < p.length), p[i].2 = v
  · rcases hmem with ⟨i, hi, rfl⟩
    by_cases hilast : i = p.length - 1
    · subst hilast
      rw [ite_eq_left rfl]
      have honly : ∀ u, augPathFlip f p u p[p.length - 1].2 =
          if u = p[p.length - 1].1 then f u p[p.length - 1].2 + 1
          else f u p[p.length - 1].2 := by
        intro u
        rw [hf'_def]
        by_cases hu : u = p[p.length - 1].1
        · subst hu; rw [ite_eq_left ⟨p.length - 1, hi, rfl, rfl⟩, ite_eq_left rfl]
        · rw [ite_eq_right, ite_eq_right, ite_eq_right hu]
          · rintro ⟨j, hj, _, hv_eq⟩
            have := hnodupR j (p.length - 1) (by omega) hi hv_eq
            omega
          · rintro ⟨j, hj, hu_eq, hv_eq⟩
            have hjlast := hnodupR j (p.length - 1) hj hi hv_eq
            subst hjlast; exact hu hu_eq.symm
      simp_rw [honly]
      have hsplit : ∑ u : α, (if u = p[p.length - 1].1 then f u p[p.length - 1].2 + 1
            else f u p[p.length - 1].2) =
          (∑ u : α, f u p[p.length - 1].2) +
            (∑ u : α, if u = p[p.length - 1].1 then 1 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => by split_ifs <;> omega
      rw [hsplit]; simp
    · have hnelast : p[i].2 ≠ p[p.length - 1].2 :=
        fun h => hilast (hnodupR i (p.length - 1) hi (by omega) h)
      rw [ite_eq_right hnelast]
      have hi_lt : i + 1 < p.length := by omega
      let u_add := p[i].1
      let u_sub := p[i + 1].1
      have hu_ne : u_add ≠ u_sub := fun h => by
        have := hnodupL i (i + 1) hi hi_lt h; omega
      have hpos_sub : 0 < f u_sub p[i].2 := hbwd i hi_lt
      have hvals : ∀ u, augPathFlip f p u p[i].2 =
          if u = u_add then f u p[i].2 + 1
          else if u = u_sub then f u p[i].2 - 1 else f u p[i].2 := by
        intro u
        rw [hf'_def]
        by_cases hu1 : u = u_add
        · subst hu1; rw [ite_eq_left ⟨i, hi, rfl, rfl⟩, ite_eq_left rfl]
        · by_cases hu2 : u = u_sub
          · subst hu2
            have hnf : ¬ isFwd u_sub p[i].2 := by
              rintro ⟨j, hj, hu_eq, hv_eq⟩
              have hji := hnodupR j i hj hi hv_eq
              subst hji; exact hu1 hu_eq.symm
            have hb : isBwd u_sub p[i].2 := ⟨i, hi_lt, rfl, rfl⟩
            rw [ite_eq_right hnf, ite_eq_left hb, ite_eq_right hu1, ite_eq_left rfl]
          · have hnf : ¬ isFwd u p[i].2 := by
              rintro ⟨j, hj, hu_eq, hv_eq⟩
              have hji := hnodupR j i hj hi hv_eq
              subst hji; exact hu1 hu_eq.symm
            have hnb : ¬ isBwd u p[i].2 := by
              rintro ⟨j, hj, hu_eq, hv_eq⟩
              have hji := hnodupR j i (by omega) hi hv_eq
              subst hji; exact hu2 hu_eq.symm
            rw [ite_eq_right hnf, ite_eq_right hnb, ite_eq_right hu1, ite_eq_right hu2]
      simp_rw [hvals]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u_add)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hu_ne.symm, Finset.mem_univ u_sub⟩)]
      rw [ite_eq_left rfl, ite_eq_right hu_ne.symm, ite_eq_left rfl]
      have hrest : ∑ x ∈ (Finset.univ.erase u_add).erase u_sub,
          (if x = u_add then f x p[i].2 + 1
            else if x = u_sub then f x p[i].2 - 1 else f x p[i].2) =
          ∑ x ∈ (Finset.univ.erase u_add).erase u_sub, f x p[i].2 := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hx
        rw [ite_eq_right hx.2.1, ite_eq_right hx.1]
      rw [hrest]
      have horig : ∑ u : α, f u p[i].2 =
          f u_add p[i].2 + (f u_sub p[i].2 +
            ∑ x ∈ (Finset.univ.erase u_add).erase u_sub, f x p[i].2) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u_add)]
        congr 1
        rw [← Finset.add_sum_erase _ _
          (Finset.mem_erase.mpr ⟨hu_ne.symm, Finset.mem_univ u_sub⟩)]
      rw [horig]; omega
  · have hnelast : v ≠ p[p.length - 1].2 := fun h => hmem ⟨p.length - 1, by omega, h.symm⟩
    rw [ite_eq_right hnelast]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hf'_def]
    rw [ite_eq_right, ite_eq_right]
    · rintro ⟨j, hj, _, hv_eq⟩; exact hmem ⟨j, by omega, hv_eq⟩
    · rintro ⟨j, hj, _, hv_eq⟩; exact hmem ⟨j, hj, hv_eq⟩

private lemma no_augPath_of_max {a : α → ℕ} {b : β → ℕ} {c : α → β → ℕ} {f : α → β → ℕ}
    (hvalid : ValidFlow a b c f)
    (hmax : ∀ f', ValidFlow a b c f' → flowVal f' ≤ flowVal f) :
    ¬ ∃ p : List (α × β), AugPath a b c f p := by
  classical
  rintro ⟨p₀, hp₀⟩
  have hexLen : ∃ n : ℕ, ∃ p : List (α × β), p.length = n ∧ AugPath a b c f p :=
    ⟨p₀.length, p₀, rfl, hp₀⟩
  obtain ⟨p, hplen, hp⟩ := Nat.find_spec hexLen
  have hmin : ∀ p', AugPath a b c f p' → p.length ≤ p'.length := by
    intro p' hp'
    rw [hplen]
    exact Nat.find_min' hexLen ⟨p', rfl, hp'⟩
  have hnodupL : ∀ i j (hi : i < p.length) (hj : j < p.length), p[i].1 = p[j].1 → i = j := by
    intro i j hi hj heq
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · obtain ⟨p', hlt', hp'⟩ := augPath_shortcut_left hp hlt hj heq
      have := hmin p' hp'; omega
    · rfl
    · obtain ⟨p', hlt', hp'⟩ := augPath_shortcut_left hp hgt hi heq.symm
      have := hmin p' hp'; omega
  have hnodupR : ∀ i j (hi : i < p.length) (hj : j < p.length), p[i].2 = p[j].2 → i = j := by
    intro i j hi hj heq
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · obtain ⟨p', hlt', hp'⟩ := augPath_shortcut_right hp hlt hj heq
      have := hmin p' hp'; omega
    · rfl
    · obtain ⟨p', hlt', hp'⟩ := augPath_shortcut_right hp hgt hi heq.symm
      have := hmin p' hp'; omega
  let f' : α → β → ℕ := augPathFlip f p
  have hf'_cap : ∀ u v, f' u v ≤ c u v := by
    intro u v
    dsimp [f', augPathFlip]
    split_ifs with hf hb
    · rcases hf with ⟨i, hi, rfl, rfl⟩; exact hp.2.2.2.1 i hi
    · exact le_trans (Nat.sub_le _ _) (hvalid.1 u v)
    · exact hvalid.1 u v
  have hf'_row_eq : ∀ u, ∑ v, f' u v =
      if u = (p[0]'(hp.1)).1 then (∑ v, f u v) + 1 else ∑ v, f u v :=
    fun u => augPath_flip_row_eq hp hnodupL hnodupR u
  have hf'_col_eq : ∀ v, ∑ u, f' u v =
      if v = (p[p.length - 1]'(Nat.sub_lt hp.1 Nat.one_pos)).2
      then (∑ u, f u v) + 1 else ∑ u, f u v :=
    fun v => augPath_flip_col_eq hp hnodupL hnodupR v
  have hf'_valid : ValidFlow a b c f' := by
    refine ⟨hf'_cap, ?_, ?_⟩
    · intro u; rw [hf'_row_eq u]; split_ifs with h
      · subst h; have := hp.2.1; omega
      · exact hvalid.2.1 u
    · intro v; rw [hf'_col_eq v]; split_ifs with h
      · subst h; have := hp.2.2.1; omega
      · exact hvalid.2.2 v
  have hf'_val : flowVal f' = flowVal f + 1 := by
    unfold flowVal
    simp_rw [hf'_row_eq]
    have hsplit : ∑ u : α, (if u = (p[0]'(hp.1)).1 then (∑ v, f u v) + 1 else ∑ v, f u v) =
        (∑ u : α, ∑ v, f u v) + ∑ u : α, if u = (p[0]'(hp.1)).1 then 1 else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> omega
    rw [hsplit]; simp
  have hle := hmax f' hf'_valid
  omega

/-- Residual reachability from unsaturated sources. -/
private inductive ResReach (a : α → ℕ) (c : α → β → ℕ) (f : α → β → ℕ) : α ⊕ β → Prop
  | start (u : α) : ∑ v, f u v < a u → ResReach a c f (Sum.inl u)
  | fwd (u : α) (v : β) : ResReach a c f (Sum.inl u) → f u v < c u v → ResReach a c f (Sum.inr v)
  | bwd (u : α) (v : β) : ResReach a c f (Sum.inr v) → 0 < f u v → ResReach a c f (Sum.inl u)

omit [Fintype α] in
private lemma resReach_to_prefix {a : α → ℕ} {c : α → β → ℕ} {f : α → β → ℕ}
    {x : α ⊕ β} (hr : ResReach a c f x) :
    match x with
    | Sum.inl u =>
        (∑ v, f u v < a u) ∨
        ∃ p : List (α × β), ∃ _hne : 0 < p.length,
          (∑ v, f p[0].1 v < a p[0].1) ∧
          (∀ i (hi : i < p.length), f p[i].1 p[i].2 < c p[i].1 p[i].2) ∧
          (∀ i (hi : i + 1 < p.length), 0 < f p[i + 1].1 p[i].2) ∧
          0 < f u p[p.length - 1].2
    | Sum.inr v =>
        ∃ p : List (α × β), ∃ _hne : 0 < p.length,
          (∑ w, f p[0].1 w < a p[0].1) ∧
          (∀ i (hi : i < p.length), f p[i].1 p[i].2 < c p[i].1 p[i].2) ∧
          (∀ i (hi : i + 1 < p.length), 0 < f p[i + 1].1 p[i].2) ∧
          p[p.length - 1].2 = v := by
  induction hr with
  | start u hu => exact Or.inl hu
  | fwd u v _ hfc ih =>
    rcases ih with hu | ⟨p, hne, hst, hfw, hbw, hback⟩
    · refine ⟨[(u, v)], by simp, hu, ?_, ?_, by simp⟩
      · intro i hi; have hi0 : i = 0 := by simp at hi; omega
        subst hi0; exact hfc
      · intro i hi; simp at hi
    · refine ⟨p ++ [(u, v)], by simp, ?_, ?_, ?_, ?_⟩
      · rw [List.getElem_append_left hne]; exact hst
      · intro i hi
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < p.length
        · rw [List.getElem_append_left hlt]; exact hfw i hlt
        · have heq : i = p.length := by omega
          subst heq
          rw [List.getElem_append_right le_rfl]; simp [hfc]
      · intro i hi
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i + 1 < p.length
        · rw [List.getElem_append_left hlt, List.getElem_append_left (by omega)]
          exact hbw i hlt
        · have heq : i + 1 = p.length := by omega
          have hi' : i = p.length - 1 := by omega
          have hlt1 : i < p.length := by omega
          have hge1 : p.length ≤ i + 1 := by omega
          rw [List.getElem_append_left hlt1, List.getElem_append_right hge1]
          have h0 : i + 1 - p.length = 0 := by omega
          have hget0 : [(u, v)][i + 1 - p.length]'(by simp [h0]) = (u, v) := by simp [h0]
          rw [hget0]
          simpa [hi'] using hback
      · have hlen : (p ++ [(u, v)]).length - 1 = p.length := by simp
        simp_rw [hlen]
        rw [List.getElem_append_right le_rfl]; simp
  | bwd u v _ hpos ih =>
    rcases ih with ⟨p, hne, hst, hfw, hbw, hv⟩
    exact Or.inr ⟨p, hne, hst, hfw, hbw, by rw [hv]; exact hpos⟩

/-- **Finite Bipartite Max-Flow Min-Cut Theorem (General Form over `ℕ`):**
For any finite bipartite network with integer source capacities `a`, sink capacities `b`, and
edge capacities `c`, there exists a valid integral flow `f` and a cut `(A, B)` whose value
matches `flowVal f` with exact equality:
`flowVal f = (∑ u ∈ Aᶜ, a u) + (∑ v ∈ Bᶜ, b v) + (∑ u ∈ A, ∑ v ∈ B, c u v)`. -/
theorem bipartite_max_flow_min_cut [DecidableEq α] [DecidableEq β]
    (a : α → ℕ) (b : β → ℕ) (c : α → β → ℕ) :
    ∃ (f : α → β → ℕ) (A : Finset α) (B : Finset β),
      ValidFlow a b c f ∧
      flowVal f = (∑ u ∈ Aᶜ, a u) + (∑ v ∈ Bᶜ, b v) + ∑ u ∈ A, ∑ v ∈ B, c u v := by
  classical
  let P : ℕ → Prop := fun k => ∃ f, ValidFlow a b c f ∧ flowVal f = k
  let N := ∑ u, a u
  have hP0 : P 0 := ⟨fun _ _ => 0, ⟨fun _ _ => Nat.zero_le _, fun _ => by simp, fun _ => by simp⟩,
    by simp [flowVal]⟩
  have hbound : ∀ f, ValidFlow a b c f → flowVal f ≤ N := fun f hf =>
    Finset.sum_le_sum fun u _ => hf.2.1 u
  let kmax := Nat.findGreatest P N
  have hkmax : P kmax := Nat.findGreatest_spec (Nat.zero_le N) hP0
  rcases hkmax with ⟨f, hvalid, hfval⟩
  have hmax : ∀ f', ValidFlow a b c f' → flowVal f' ≤ flowVal f := by
    intro f' hf'
    rw [hfval]
    exact Nat.le_findGreatest (hbound f' hf') ⟨f', hf', rfl⟩
  have hnoaug := no_augPath_of_max hvalid hmax
  let A : Finset α := Finset.univ.filter fun u => ResReach a c f (Sum.inl u)
  let B : Finset β := Finset.univ.filter fun v => ¬ ResReach a c f (Sum.inr v)
  have houtA : ∀ u, u ∈ Aᶜ → ∑ v, f u v = a u := by
    intro u hu
    have hnr : ¬ ResReach a c f (Sum.inl u) := by
      simp only [A, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hu; exact hu
    have hge : a u ≤ ∑ v, f u v := by
      by_contra hlt'; push Not at hlt'; exact hnr (ResReach.start u hlt')
    exact le_antisymm (hvalid.2.1 u) hge
  have hinBc : ∀ v, v ∈ Bᶜ → ∑ u, f u v = b v := by
    intro v hv
    have hr : ResReach a c f (Sum.inr v) := by
      simp only [B, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hv
      exact hv
    have hge : b v ≤ ∑ u, f u v := by
      by_contra hlt'; push Not at hlt'
      obtain ⟨p, hne', hst, hfw, hbw, hv_end⟩ := resReach_to_prefix hr
      exact hnoaug ⟨p, hne', hst, by rw [hv_end]; exact hlt', hfw, hbw⟩
    exact le_antisymm (hvalid.2.2 v) hge
  have hAB_cap : ∀ u ∈ A, ∀ v ∈ B, f u v = c u v := by
    intro u hu v hv
    have hru : ResReach a c f (Sum.inl u) := (Finset.mem_filter.mp hu).2
    have hnrv : ¬ ResReach a c f (Sum.inr v) := (Finset.mem_filter.mp hv).2
    have hge : c u v ≤ f u v := by
      by_contra hlt'; push Not at hlt'; exact hnrv (ResReach.fwd u v hru hlt')
    exact le_antisymm (hvalid.1 u v) hge
  have hAcBc_zero : ∀ u ∈ Aᶜ, ∀ v ∈ Bᶜ, f u v = 0 := by
    intro u hu v hv
    have hnru : ¬ ResReach a c f (Sum.inl u) := by
      simp only [A, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hu; exact hu
    have hrv : ResReach a c f (Sum.inr v) := by
      simp only [B, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hv
      exact hv
    by_contra hne0
    exact hnru (ResReach.bwd u v hrv (Nat.pos_of_ne_zero hne0))
  refine ⟨f, A, B, hvalid, ?_⟩
  have h1 : flowVal f = (∑ u ∈ A, ∑ v, f u v) + ∑ u ∈ Aᶜ, ∑ v, f u v := by
    unfold flowVal; exact (Finset.sum_add_sum_compl A _).symm
  have hAc : ∑ u ∈ Aᶜ, ∑ v, f u v = ∑ u ∈ Aᶜ, a u :=
    Finset.sum_congr rfl fun u hu => houtA u hu
  have hA : ∑ u ∈ A, ∑ v, f u v = (∑ u ∈ A, ∑ v ∈ B, c u v) + ∑ v ∈ Bᶜ, b v := by
    have hsplit : ∑ u ∈ A, ∑ v, f u v =
        (∑ u ∈ A, ∑ v ∈ B, f u v) + ∑ u ∈ A, ∑ v ∈ Bᶜ, f u v := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => (Finset.sum_add_sum_compl B (f u)).symm
    rw [hsplit]
    congr 1
    · exact Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hAB_cap u hu v hv
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [← hinBc v hv]
      have hzero_c : ∑ u ∈ Aᶜ, f u v = 0 :=
        Finset.sum_eq_zero fun u hu => hAcBc_zero u hu v hv
      have := (Finset.sum_add_sum_compl A (fun u => f u v)).symm
      omega
  omega

/-- Step-1 greedy binary matrix completion: given a binary flow `A₀` on `Fin p × Fin p` with
row sums `≤ d_row t ≤ p` and column sums `≤ d_col u ≤ p`, flipping zeros greedily produces a
edge set `A ⊆ Fin p × Fin p` with row degrees `≥ d_row t`, column degrees `≥ d_col u`, and
`A.card + flowVal A₀ ≤ (∑ t, d_row t) + (∑ u, d_col u)`. -/
theorem complete_binary_matrix_degrees {p : ℕ}
    (d_row d_col : Fin p → ℕ)
    (hrow_le : ∀ t, d_row t ≤ p) (hcol_le : ∀ u, d_col u ≤ p)
    (A₀ : Fin p → Fin p → ℕ)
    (hvalid : ValidFlow d_row d_col (fun _ _ => 1) A₀) :
    ∃ A : Finset (Fin p × Fin p),
      (∀ t, d_row t ≤ (A.filter (fun e => e.1 = t)).card) ∧
      (∀ u, d_col u ≤ (A.filter (fun e => e.2 = u)).card) ∧
      A.card + flowVal A₀ ≤ (∑ t, d_row t) + ∑ u, d_col u := by
  classical
  -- Base edge set from `A₀`
  let E₀ : Finset (Fin p × Fin p) := Finset.univ.filter fun e => A₀ e.1 e.2 = 1
  have hrow0 : ∀ t, (E₀.filter (fun e => e.1 = t)).card = ∑ u, A₀ t u := by
    intro t
    have h1 : (E₀.filter (fun e => e.1 = t)).card =
        (Finset.univ.filter fun u : Fin p => A₀ t u = 1).card := by
      refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
      · intro e he
        simp only [E₀, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        rw [← he.2]; exact he.1
      · intro e₁ he₁ e₂ he₂ h2
        simp only [E₀, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
        exact Prod.ext (he₁.2.trans he₂.2.symm) h2
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact ⟨(t, u), by simp [E₀, hu], rfl⟩
    rw [h1, Finset.card_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hle : A₀ t u ≤ 1 := hvalid.1 t u
    split_ifs with h <;> omega
  have hcol0 : ∀ u, (E₀.filter (fun e => e.2 = u)).card = ∑ t, A₀ t u := by
    intro u
    have h1 : (E₀.filter (fun e => e.2 = u)).card =
        (Finset.univ.filter fun t : Fin p => A₀ t u = 1).card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he
        simp only [E₀, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        rw [← he.2]; exact he.1
      · intro e₁ he₁ e₂ he₂ h1'
        simp only [E₀, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
        exact Prod.ext h1' (he₁.2.trans he₂.2.symm)
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        exact ⟨(t, u), by simp [E₀, ht], rfl⟩
    rw [h1, Finset.card_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hle : A₀ t u ≤ 1 := hvalid.1 t u
    split_ifs with h <;> omega
  -- Phase 1: flip `d_row t - ∑ u, A₀ t u` zeros in each row `t`
  have hpickR : ∀ t : Fin p, ∃ Z : Finset (Fin p),
      Z ⊆ Finset.univ.filter (fun u => A₀ t u ≠ 1) ∧ Z.card = d_row t - ∑ u, A₀ t u := by
    intro t
    apply Finset.exists_subset_card_eq
    have hcard_zeros : (Finset.univ.filter fun u : Fin p => A₀ t u ≠ 1).card = p - ∑ u, A₀ t u := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin p))) (p := fun u : Fin p => A₀ t u = 1)
      have h1 : (Finset.univ.filter fun u : Fin p => A₀ t u = 1).card = ∑ u, A₀ t u := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hle : A₀ t u ≤ 1 := hvalid.1 t u
        split_ifs <;> omega
      simp only [Finset.card_univ, Fintype.card_fin] at hpart
      have h2 : (Finset.univ.filter fun u : Fin p => A₀ t u ≠ 1) =
          (Finset.univ.filter fun u : Fin p => ¬ A₀ t u = 1) := rfl
      rw [h2]; omega
    have := hrow_le t; have := hvalid.2.1 t; omega
  choose ZR hZR_sub hZR_card using hpickR
  let E₁ : Finset (Fin p × Fin p) := E₀ ∪ Finset.univ.biUnion fun t => (ZR t).image fun u => (t, u)
  have hE₀_sub_E₁ : E₀ ⊆ E₁ := Finset.subset_union_left
  have hE₁_row : ∀ t, (E₁.filter (fun e => e.1 = t)).card = d_row t := by
    intro t
    have hfilt : E₁.filter (fun e => e.1 = t) =
        E₀.filter (fun e => e.1 = t) ∪ (ZR t).image (fun u => (t, u)) := by
      ext ⟨t', u'⟩
      simp only [E₁, Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
        true_and, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨h0 | ⟨t₀, u₀, hu₀, rfl, rfl⟩, rfl⟩
        · exact Or.inl ⟨h0, rfl⟩
        · exact Or.inr ⟨u₀, hu₀, rfl, rfl⟩
      · rintro (⟨h0, rfl⟩ | ⟨u₀, hu₀, rfl, rfl⟩)
        · exact ⟨Or.inl h0, rfl⟩
        · exact ⟨Or.inr ⟨t, u₀, hu₀, rfl, rfl⟩, rfl⟩
    rw [hfilt, Finset.card_union_of_disjoint]
    · have hinj : Function.Injective (fun u : Fin p => (t, u)) := fun _ _ h => (Prod.mk.inj h).2
      rw [hrow0 t, Finset.card_image_of_injective _ hinj, hZR_card t]
      exact Nat.add_sub_of_le (hvalid.2.1 t)
    · rw [Finset.disjoint_left]
      intro e he₀ hez
      rcases Finset.mem_image.mp hez with ⟨u, hu, rfl⟩
      have hne : A₀ t u ≠ 1 := (Finset.mem_filter.mp (hZR_sub t hu)).2
      have heq : A₀ t u = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp he₀).1).2
      exact hne heq
  have hE₁_card : E₁.card = ∑ t, d_row t := by
    have hpart : E₁ = Finset.univ.biUnion fun t : Fin p => E₁.filter (fun e => e.1 = t) := by
      ext e; simp
    rw [hpart, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun t _ => hE₁_row t
    · intro t₁ _ t₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  -- Phase 2: flip `d_col u - col_u(E₁)` zeros in each column `u`
  have hpickC : ∀ u : Fin p, ∃ W : Finset (Fin p),
      W ⊆ Finset.univ.filter (fun t => (t, u) ∉ E₁) ∧
      W.card = d_col u - (E₁.filter (fun e => e.2 = u)).card := by
    intro u
    apply Finset.exists_subset_card_eq
    have hcard_zeros : (Finset.univ.filter fun t : Fin p => (t, u) ∉ E₁).card =
        p - (E₁.filter (fun e => e.2 = u)).card := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin p))) (p := fun t : Fin p => (t, u) ∈ E₁)
      have h1 : (Finset.univ.filter fun t : Fin p => (t, u) ∈ E₁).card =
          (E₁.filter (fun e => e.2 = u)).card := by
        refine Finset.card_bij (fun t _ => (t, u)) ?_ ?_ ?_
        · intro t ht; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).2, rfl⟩
        · intro t₁ _ t₂ _ h; exact (Prod.mk.inj h).1
        · intro e he; simp only [Finset.mem_filter] at he
          exact ⟨e.1, by simp [← he.2, he.1], Prod.ext rfl he.2.symm⟩
      simp only [Finset.card_univ, Fintype.card_fin] at hpart
      omega
    have := hcol_le u; omega
  choose WC hWC_sub hWC_card using hpickC
  let W_edges : Finset (Fin p × Fin p) := Finset.univ.biUnion fun u => (WC u).image fun t => (t, u)
  let A : Finset (Fin p × Fin p) := E₁ ∪ W_edges
  refine ⟨A, ?_, ?_, ?_⟩
  · intro t
    calc d_row t = (E₁.filter (fun e => e.1 = t)).card := (hE₁_row t).symm
      _ ≤ (A.filter (fun e => e.1 = t)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left)
  · intro u
    have hfilt : A.filter (fun e => e.2 = u) =
        E₁.filter (fun e => e.2 = u) ∪ (WC u).image (fun t => (t, u)) := by
      ext ⟨t', u'⟩
      simp only [A, W_edges, Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨h1 | ⟨u₀, t₀, ht₀, rfl, rfl⟩, rfl⟩
        · exact Or.inl ⟨h1, rfl⟩
        · exact Or.inr ⟨t₀, ht₀, rfl, rfl⟩
      · rintro (⟨h1, rfl⟩ | ⟨t₀, ht₀, rfl, rfl⟩)
        · exact ⟨Or.inl h1, rfl⟩
        · exact ⟨Or.inr ⟨u, t₀, ht₀, rfl, rfl⟩, rfl⟩
    rw [hfilt, Finset.card_union_of_disjoint]
    · have hinj : Function.Injective (fun t : Fin p => (t, u)) := fun _ _ h => (Prod.mk.inj h).1
      rw [Finset.card_image_of_injective _ hinj, hWC_card u]
      omega
    · rw [Finset.disjoint_left]
      intro e he1 hew
      rcases Finset.mem_image.mp hew with ⟨t, ht, rfl⟩
      exact (Finset.mem_filter.mp (hWC_sub u ht)).2 (Finset.mem_filter.mp he1).1
  · have hW_le : W_edges.card ≤ ∑ u : Fin p, (d_col u - ∑ t, A₀ t u) := by
      calc W_edges.card
          ≤ ∑ u : Fin p, ((WC u).image fun t => (t, u)).card := Finset.card_biUnion_le
        _ = ∑ u : Fin p, (WC u).card := by
            refine Finset.sum_congr rfl fun u _ =>
              Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
        _ = ∑ u : Fin p, (d_col u - (E₁.filter (fun e => e.2 = u)).card) :=
            Finset.sum_congr rfl fun u _ => hWC_card u
        _ ≤ ∑ u : Fin p, (d_col u - ∑ t, A₀ t u) := by
            refine Finset.sum_le_sum fun u _ => ?_
            have hge : ∑ t, A₀ t u ≤ (E₁.filter (fun e => e.2 = u)).card := by
              rw [← hcol0 u]
              exact Finset.card_le_card (Finset.filter_subset_filter _ hE₀_sub_E₁)
            omega
    have hsum_col : (∑ u : Fin p, (d_col u - ∑ t, A₀ t u)) + flowVal A₀ = ∑ u : Fin p, d_col u := by
      have hf : flowVal A₀ = ∑ u : Fin p, ∑ t : Fin p, A₀ t u := by
        unfold flowVal; exact Finset.sum_comm
      rw [hf, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => Nat.sub_add_cancel (hvalid.2.2 u)
    have hA_le : A.card ≤ E₁.card + W_edges.card := Finset.card_union_le E₁ W_edges
    omega

end BipartiteMaxFlow

-- ============================================================================
-- SECTION 3: KŐNIG'S LINE-COLORING THEOREM (1916)
-- ============================================================================

section Konig

/-- A `Δ`-regular bipartite multigraph `R : γ → δ → ℕ` decomposes into `Δ` perfect matchings. -/
theorem konig_regular {γ δ : Type*} [Fintype γ] [Fintype δ] :
    ∀ (Δ : ℕ) (R : γ → δ → ℕ),
      (∀ x, ∑ y, R x y = Δ) →
      (∀ y, ∑ x, R x y = Δ) →
      ∃ P : Fin Δ → γ → δ → ℕ,
        (∀ x y, ∑ c, P c x y = R x y) ∧
        (∀ c x, ∑ y, P c x y = 1) ∧
        (∀ c y, ∑ x, P c x y = 1) := by
  classical
  intro Δ
  induction Δ with
  | zero =>
    intro R hrow _
    refine ⟨fun c => Fin.elim0 c, ?_, fun c => Fin.elim0 c, fun c => Fin.elim0 c⟩
    intro x y
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact (Finset.sum_eq_zero_iff.mp (hrow x) y (Finset.mem_univ y)).symm
  | succ Δ ih =>
    intro R hrow hcol
    let t : γ → Finset δ := fun x => Finset.univ.filter fun y => 0 < R x y
    have hHall : ∀ s : Finset γ, s.card ≤ (s.biUnion t).card := by
      intro s
      have h1 : (Δ + 1) * s.card ≤ (Δ + 1) * (s.biUnion t).card := by
        calc (Δ + 1) * s.card
            = ∑ x ∈ s, (Δ + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ = ∑ x ∈ s, ∑ y, R x y := Finset.sum_congr rfl fun x _ => (hrow x).symm
          _ = ∑ x ∈ s, ∑ y ∈ s.biUnion t, R x y := by
              refine Finset.sum_congr rfl fun x hx => ?_
              symm
              refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
              by_contra hne
              exact hy (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr
                ⟨Finset.mem_univ y, Nat.pos_of_ne_zero hne⟩⟩)
          _ = ∑ y ∈ s.biUnion t, ∑ x ∈ s, R x y := Finset.sum_comm
          _ ≤ ∑ y ∈ s.biUnion t, ∑ x, R x y :=
              Finset.sum_le_sum fun y _ =>
                Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          _ = ∑ y ∈ s.biUnion t, (Δ + 1) := Finset.sum_congr rfl fun y _ => hcol y
          _ = (Δ + 1) * (s.biUnion t).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      exact Nat.le_of_mul_le_mul_left h1 (Nat.succ_pos Δ)
    obtain ⟨f, hfinj, hfmem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
    have hfpos : ∀ x, 0 < R x (f x) := fun x => (Finset.mem_filter.mp (hfmem x)).2
    have hcard_eq : Fintype.card γ = Fintype.card δ := by
      have htot : (Δ + 1) * Fintype.card γ = (Δ + 1) * Fintype.card δ := by
        calc (Δ + 1) * Fintype.card γ
            = ∑ x : γ, (Δ + 1) := by
                rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
          _ = ∑ x : γ, ∑ y : δ, R x y := Finset.sum_congr rfl fun x _ => (hrow x).symm
          _ = ∑ y : δ, ∑ x : γ, R x y := Finset.sum_comm
          _ = ∑ y : δ, (Δ + 1) := Finset.sum_congr rfl fun y _ => hcol y
          _ = (Δ + 1) * Fintype.card δ := by
                rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos Δ) htot
    have hfbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard_eq⟩
    let e : γ ≃ δ := Equiv.ofBijective f hfbij
    let M₀ : γ → δ → ℕ := fun x y => if y = f x then 1 else 0
    let R' : γ → δ → ℕ := fun x y => R x y - M₀ x y
    have hM₀_le : ∀ x y, M₀ x y ≤ R x y := by
      intro x y; dsimp [M₀]; split_ifs with h
      · subst h; exact hfpos x
      · exact Nat.zero_le _
    have hM₀_row : ∀ x, ∑ y, M₀ x y = 1 := fun x => by simp [M₀]
    have hM₀_col : ∀ y, ∑ x, M₀ x y = 1 := by
      intro y
      have : ∀ x, M₀ x y = if x = e.symm y then 1 else 0 := by
        intro x; dsimp [M₀]
        have hiff : y = f x ↔ x = e.symm y := by
          constructor
          · intro h; apply e.injective; simpa [e] using h.symm
          · intro h; subst h; symm; exact e.apply_symm_apply y
        simp [hiff]
      simp_rw [this]; simp
    have hR'_row : ∀ x, ∑ y, R' x y = Δ := by
      intro x
      have hadd : ∑ y, R' x y + ∑ y, M₀ x y = ∑ y, R x y := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ => Nat.sub_add_cancel (hM₀_le x y)
      rw [hM₀_row x, hrow x] at hadd; omega
    have hR'_col : ∀ y, ∑ x, R' x y = Δ := by
      intro y
      have hadd : ∑ x, R' x y + ∑ x, M₀ x y = ∑ x, R x y := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => Nat.sub_add_cancel (hM₀_le x y)
      rw [hM₀_col y, hcol y] at hadd; omega
    obtain ⟨P', hP'_sum, hP'_row, hP'_col⟩ := ih R' hR'_row hR'_col
    refine ⟨Fin.cons M₀ P', ?_, ?_, ?_⟩
    · intro x y
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      rw [hP'_sum x y]
      exact Nat.add_sub_cancel' (hM₀_le x y)
    · intro c x
      refine Fin.cases (hM₀_row x) (fun i => hP'_row i x) c
    · intro c y
      refine Fin.cases (hM₀_col y) (fun i => hP'_col i y) c

/-- Kőnig's Line-Coloring Theorem for arbitrary bipartite multigraphs of maximum degree `≤ Δ`
(via the Mendelsohn–Dulmage double-copy `Δ`-regularization). -/
theorem konig_multigraph {α β : Type*} [Fintype α] [Fintype β]
    (Δ : ℕ) (M : α → β → ℕ)
    (hrow : ∀ u, ∑ v, M u v ≤ Δ)
    (hcol : ∀ v, ∑ u, M u v ≤ Δ) :
    ∃ P : Fin Δ → α → β → ℕ,
      (∀ u v, ∑ c, P c u v = M u v) ∧
      (∀ c u, ∑ v, P c u v ≤ 1) ∧
      (∀ c v, ∑ u, P c u v ≤ 1) := by
  classical
  let R : (α ⊕ β) → (β ⊕ α) → ℕ := fun x y =>
    match x, y with
    | Sum.inl u, Sum.inl v => M u v
    | Sum.inl u, Sum.inr u' => if u = u' then Δ - ∑ v, M u v else 0
    | Sum.inr v, Sum.inl v' => if v = v' then Δ - ∑ u, M u v else 0
    | Sum.inr v, Sum.inr u => M u v
  have hR_row : ∀ x, ∑ y, R x y = Δ := by
    rintro (u | v)
    · rw [Fintype.sum_sum_type]
      simp only [R, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact Nat.add_sub_of_le (hrow u)
    · rw [Fintype.sum_sum_type]
      simp only [R, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact Nat.sub_add_cancel (hcol v)
  have hR_col : ∀ y, ∑ x, R x y = Δ := by
    rintro (v | u)
    · rw [Fintype.sum_sum_type]
      simp only [R, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Nat.add_sub_of_le (hcol v)
    · rw [Fintype.sum_sum_type]
      simp only [R, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Nat.sub_add_cancel (hrow u)
  obtain ⟨Q, hQ_sum, hQ_row, hQ_col⟩ := konig_regular Δ R hR_row hR_col
  refine ⟨fun c u v => Q c (Sum.inl u) (Sum.inl v), ?_, ?_, ?_⟩
  · intro u v; exact hQ_sum (Sum.inl u) (Sum.inl v)
  · intro c u
    have h := hQ_row c (Sum.inl u)
    rw [Fintype.sum_sum_type] at h
    exact le_trans (Nat.le_add_right _ _) h.le
  · intro c v
    have h := hQ_col c (Sum.inl v)
    rw [Fintype.sum_sum_type] at h
    exact le_trans (Nat.le_add_right _ _) h.le

/-- Proper `k`-edge-coloring predicate for a simple bipartite graph `E ⊆ α × β`. -/
def IsProperEdgeColoring {α β : Type*} (E : Finset (α × β)) (k : ℕ) (c : α × β → ℕ) : Prop :=
  (∀ e ∈ E, c e < k) ∧
  (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁.1 = e₂.1 → c e₁ = c e₂ → e₁ = e₂) ∧
  (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁.2 = e₂.2 → c e₁ = c e₂ → e₁ = e₂)

/-- **Kőnig's Line-Coloring Theorem for Simple Bipartite Graphs:**
Every simple bipartite graph `E ⊆ α × β` of maximum degree `≤ Δ` admits a proper edge-coloring
using colors in `{0, ..., Δ - 1}`. -/
theorem konig_edge_coloring {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : Finset (α × β)) (Δ : ℕ)
    (hrow : ∀ u, (E.filter fun e => e.1 = u).card ≤ Δ)
    (hcol : ∀ v, (E.filter fun e => e.2 = v).card ≤ Δ) :
    ∃ c : α × β → ℕ, IsProperEdgeColoring E Δ c := by
  classical
  let U : Finset α := E.image Prod.fst
  let V : Finset β := E.image Prod.snd
  let M : U → V → ℕ := fun u v => if (u.val, v.val) ∈ E then 1 else 0
  have hM_row : ∀ u : U, ∑ v : V, M u v ≤ Δ := by
    intro u
    have h : ∑ v : V, M u v = (E.filter fun e => e.1 = u.val).card := by
      have h1 : ∑ v : V, M u v = (Finset.univ.filter fun v : V => (u.val, v.val) ∈ E).card := by
        rw [Finset.card_filter]
      rw [h1]
      refine Finset.card_bij (fun v _ => (u.val, v.val)) ?_ ?_ ?_
      · intro v hv; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).2, rfl⟩
      · intro v₁ _ v₂ _ h; exact Subtype.ext (Prod.mk.inj h).2
      · intro e he; simp only [Finset.mem_filter] at he
        have hvV : e.2 ∈ V := Finset.mem_image.mpr ⟨e, he.1, rfl⟩
        exact ⟨⟨e.2, hvV⟩, by simp [← he.2, he.1], Prod.ext he.2.symm rfl⟩
    rw [h]; exact hrow u.val
  have hM_col : ∀ v : V, ∑ u : U, M u v ≤ Δ := by
    intro v
    have h : ∑ u : U, M u v = (E.filter fun e => e.2 = v.val).card := by
      have h1 : ∑ u : U, M u v = (Finset.univ.filter fun u : U => (u.val, v.val) ∈ E).card := by
        rw [Finset.card_filter]
      rw [h1]
      refine Finset.card_bij (fun u _ => (u.val, v.val)) ?_ ?_ ?_
      · intro u hu; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, rfl⟩
      · intro u₁ _ u₂ _ h; exact Subtype.ext (Prod.mk.inj h).1
      · intro e he; simp only [Finset.mem_filter] at he
        have huU : e.1 ∈ U := Finset.mem_image.mpr ⟨e, he.1, rfl⟩
        exact ⟨⟨e.1, huU⟩, by simp [← he.2, he.1], Prod.ext rfl he.2.symm⟩
    rw [h]; exact hcol v.val
  obtain ⟨P, hP_sum, hP_row, hP_col⟩ := konig_multigraph Δ M hM_row hM_col
  have hex : ∀ e : α × β, (he : e ∈ E) →
      ∃ i : Fin Δ, P i ⟨e.1, Finset.mem_image.mpr ⟨e, he, rfl⟩⟩
        ⟨e.2, Finset.mem_image.mpr ⟨e, he, rfl⟩⟩ = 1 := by
    intro ⟨u, v⟩ huv
    let u' : U := ⟨u, Finset.mem_image.mpr ⟨(u, v), huv, rfl⟩⟩
    let v' : V := ⟨v, Finset.mem_image.mpr ⟨(u, v), huv, rfl⟩⟩
    have hsum : ∑ i : Fin Δ, P i u' v' = 1 := by simpa [M, u', v', huv] using hP_sum u' v'
    by_contra hnone
    push Not at hnone
    have hzero : ∀ i : Fin Δ, P i u' v' = 0 := by
      intro i
      have hle : P i u' v' ≤ 1 := by
        rw [← hsum]
        exact Finset.single_le_sum (f := fun j => P j u' v')
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hne : P i u' v' ≠ 1 := hnone i
      omega
    have h0 : ∑ i : Fin Δ, P i u' v' = 0 := Finset.sum_eq_zero fun i _ => hzero i
    omega
  let c : α × β → ℕ := fun e => if h : e ∈ E then (Classical.choose (hex e h)).val else 0
  have hc_lt : ∀ e ∈ E, c e < Δ := by
    intro e he
    simp only [c, dite_eq_left he]
    exact (Classical.choose (hex e he)).isLt
  have hc_one : ∀ e (he : e ∈ E),
      P ⟨c e, hc_lt e he⟩ ⟨e.1, Finset.mem_image.mpr ⟨e, he, rfl⟩⟩
        ⟨e.2, Finset.mem_image.mpr ⟨e, he, rfl⟩⟩ = 1 := by
    intro e he
    have hspec := Classical.choose_spec (hex e he)
    have hfin : (⟨c e, hc_lt e he⟩ : Fin Δ) = Classical.choose (hex e he) := by
      apply Fin.ext; simp [c, dite_eq_left he]
    rw [hfin]; exact hspec
  refine ⟨c, hc_lt, ?_, ?_⟩
  · intro e₁ he₁ e₂ he₂ h1 hceq
    by_contra hne
    have h2ne : e₁.2 ≠ e₂.2 := fun h2 => hne (Prod.ext h1 h2)
    let u₁ : U := ⟨e₁.1, Finset.mem_image.mpr ⟨e₁, he₁, rfl⟩⟩
    let v₁ : V := ⟨e₁.2, Finset.mem_image.mpr ⟨e₁, he₁, rfl⟩⟩
    let v₂ : V := ⟨e₂.2, Finset.mem_image.mpr ⟨e₂, he₂, rfl⟩⟩
    have hvne : v₁ ≠ v₂ := fun h => h2ne (congrArg Subtype.val h)
    let ci : Fin Δ := ⟨c e₁, hc_lt e₁ he₁⟩
    have hp1 : P ci u₁ v₁ = 1 := hc_one e₁ he₁
    have hp2 : P ci u₁ v₂ = 1 := by
      have hu_eq : u₁ = ⟨e₂.1, Finset.mem_image.mpr ⟨e₂, he₂, rfl⟩⟩ := Subtype.ext h1
      have hfin : ci = ⟨c e₂, hc_lt e₂ he₂⟩ := Fin.ext hceq
      rw [hu_eq, hfin]; exact hc_one e₂ he₂
    have hle := hP_row ci u₁
    have hpair : P ci u₁ v₁ + P ci u₁ v₂ ≤ ∑ v : V, P ci u₁ v := by
      rw [← Finset.sum_pair hvne]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  · intro e₁ he₁ e₂ he₂ h2 hceq
    by_contra hne
    have h1ne : e₁.1 ≠ e₂.1 := fun h1 => hne (Prod.ext h1 h2)
    let u₁ : U := ⟨e₁.1, Finset.mem_image.mpr ⟨e₁, he₁, rfl⟩⟩
    let u₂ : U := ⟨e₂.1, Finset.mem_image.mpr ⟨e₂, he₂, rfl⟩⟩
    let v₁ : V := ⟨e₁.2, Finset.mem_image.mpr ⟨e₁, he₁, rfl⟩⟩
    have hune : u₁ ≠ u₂ := fun h => h1ne (congrArg Subtype.val h)
    let ci : Fin Δ := ⟨c e₁, hc_lt e₁ he₁⟩
    have hp1 : P ci u₁ v₁ = 1 := hc_one e₁ he₁
    have hp2 : P ci u₂ v₁ = 1 := by
      have hv_eq : v₁ = ⟨e₂.2, Finset.mem_image.mpr ⟨e₂, he₂, rfl⟩⟩ := Subtype.ext h2
      have hfin : ci = ⟨c e₂, hc_lt e₂ he₂⟩ := Fin.ext hceq
      rw [hv_eq, hfin]; exact hc_one e₂ he₂
    have hle := hP_col ci v₁
    have hpair : P ci u₁ v₁ + P ci u₂ v₁ ≤ ∑ u : U, P ci u v₁ := by
      have h1 : P ci u₁ v₁ + P ci u₂ v₁ = ∑ u ∈ ({u₁, u₂} : Finset U), P ci u v₁ :=
        (Finset.sum_pair (f := fun u => P ci u v₁) hune).symm
      rw [h1]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega

end Konig

end HalfBoundedWPC

end

end Papers.wide_partition_half_bounded
