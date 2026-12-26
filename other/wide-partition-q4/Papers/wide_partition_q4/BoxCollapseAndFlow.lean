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

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Module 2: Integer Gale Feasibility (Bipartite Max-Flow Min-Cut) and Theorem 2
($q = 4$ Box-Collapse & Integrality)

Contains:
1. `gale_feasibility_nat`: Completely elementary, zero-external-hypothesis proof of
   integer bipartite circulation/transportation feasibility via maximal sub-flows and
   minimum-length augmenting paths `List (α × β)`.
2. `box_transport_int_of_rat`: Exact integrality of box-constrained transportation
   polytopes (Theorem 2(c)) proved directly in ~25 lines via `gale_feasibility_nat`
   (no general TU library or cycle-canceling required!).
3. Theorem 2(a) (`below_layer_decomp`) and Theorem 2(b) (`above_layer_X1`),
   combining into `box_collapse_q4`: rational `S₂` feasibility + constant `X₁` cuts
   ⇒ exact `ℕ` 4-layer block allocation `X : Fin 4 → Fin 4 → Fin 4 → ℕ`.
-/

namespace Papers.wide_partition_q4

@[expose] public section

open Finset BigOperators

namespace WidePartitionQ4

section GaleFeasibility

variable {α β : Type*} [Fintype α] [Fintype β]

private def ValidFlow (a : α → ℕ) (b : β → ℕ) (c : α → β → ℕ) (f : α → β → ℕ) : Prop :=
  (∀ u v, f u v ≤ c u v) ∧ (∀ u, ∑ v, f u v ≤ a u) ∧ (∀ v, ∑ u, f u v ≤ b v)

private def flowVal (f : α → β → ℕ) : ℕ := ∑ u, ∑ v, f u v

/-- A residual augmenting path from an unsaturated source to an unsaturated sink,
represented as its list of forward edges `[(u₀, v₀), ..., (uₖ, vₖ)]`, with implicit
backward edges `(u_{i+1}, v_i)` for `i < k`. -/
private def AugPath (a : α → ℕ) (b : β → ℕ) (c : α → β → ℕ) (f : α → β → ℕ)
    (p : List (α × β)) : Prop :=
  ∃ hne : 0 < p.length,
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
  · -- start
    rw [hget 0 hpos]
    split_ifs with h0
    · exact hstart
    · have hi0 : i = 0 := by omega
      have h0j : 0 - i + j = j := by omega
      simp_rw [h0j]
      rw [← heq]
      have hi_eq : p[i].1 = p[0].1 := by congr 1; simp [hi0]
      rw [hi_eq]; exact hstart
  · -- end
    rw [hget (p'.length - 1) (by omega)]
    have hnot : ¬ (p'.length - 1 < i) := by omega
    rw [dite_eq_right hnot]
    have hlast : p'.length - 1 - i + j = p.length - 1 := by omega
    simp_rw [hlast]
    exact hend
  · -- fwd
    intro k hk
    rw [hget k hk]
    split_ifs with hki
    · exact hfwd k (by omega)
    · exact hfwd (k - i + j) (by omega)
  · -- bwd
    intro k hk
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
  · -- start
    rw [hget 0 hpos, dite_eq_left (by omega)]
    exact hstart
  · -- end
    rw [hget (p'.length - 1) (by omega)]
    split_ifs with hlast
    · have hj_last : j = p.length - 1 := by omega
      have hidx : p'.length - 1 = i := by omega
      simp_rw [hidx]
      rw [heq]
      convert hend using 2 <;> simp [hj_last]
    · have hidx : p'.length - 1 - (i + 1) + (j + 1) = p.length - 1 := by omega
      simp_rw [hidx]
      exact hend
  · -- fwd
    intro k hk
    rw [hget k hk]
    split_ifs with hki
    · exact hfwd k (by omega)
    · exact hfwd (k - (i + 1) + (j + 1)) (by omega)
  · -- bwd
    intro k hk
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

omit [Fintype α] in
private lemma augPath_row_sum {f : α → β → ℕ} {p : List (α × β)} (hne : 0 < p.length)
    (hbwd : ∀ i (hi : i + 1 < p.length), 0 < f p[i + 1].1 p[i].2)
    (hnodupL : ∀ i j (hi : i < p.length) (hj : j < p.length), p[i].1 = p[j].1 → i = j)
    (hnodupR : ∀ i j (hi : i < p.length) (hj : j < p.length), p[i].2 = p[j].2 → i = j) :
    let isFwd (u : α) (v : β) : Prop := ∃ i, ∃ (_ : i < p.length), p[i].1 = u ∧ p[i].2 = v
    let isBwd (u : α) (v : β) : Prop := ∃ i, ∃ (_ : i + 1 < p.length), p[i + 1].1 = u ∧ p[i].2 = v
    let f' : α → β → ℕ :=
      open Classical in fun u v =>
        if isFwd u v then f u v + 1 else if isBwd u v then f u v - 1 else f u v
    ∀ u, ∑ v, f' u v =
      open Classical in if u = p[0].1 then (∑ v, f u v) + 1 else ∑ v, f u v := by
  classical
  intro isFwd isBwd f' u
  by_cases hmem : ∃ i, ∃ (_ : i < p.length), p[i].1 = u
  · rcases hmem with ⟨i, hi, rfl⟩
    by_cases hi0 : i = 0
    · subst hi0
      rw [ite_eq_left rfl]
      have honly : ∀ v, f' p[0].1 v = if v = p[0].2 then f p[0].1 v + 1 else f p[0].1 v := by
        intro v
        dsimp [f']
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
      have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
      let v_add := p[i].2
      let v_sub := p[i - 1].2
      have hv_ne : v_add ≠ v_sub := fun h => by
        have := hnodupR i (i - 1) hi (by omega) h; omega
      have hpos_sub : 0 < f p[i].1 v_sub := by
        have h := hbwd (i - 1) (by omega)
        have h1 : i - 1 + 1 = i := by omega
        simpa [v_sub, h1] using h
      have hvals : ∀ v, f' p[i].1 v =
          if v = v_add then f p[i].1 v + 1
          else if v = v_sub then f p[i].1 v - 1 else f p[i].1 v := by
        intro v
        dsimp [f']
        by_cases hv1 : v = v_add
        · subst hv1
          rw [ite_eq_left ⟨i, hi, rfl, rfl⟩, ite_eq_left rfl]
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
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hv_ne.symm, Finset.mem_univ v_sub⟩)]
      rw [horig]; omega
  · have hne0 : u ≠ p[0].1 := fun h => hmem ⟨0, hne, h.symm⟩
    rw [ite_eq_right hne0]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp [f']
    rw [ite_eq_right, ite_eq_right]
    · rintro ⟨j, hj, hu_eq, _⟩; exact hmem ⟨j + 1, hj, hu_eq⟩
    · rintro ⟨j, hj, hu_eq, _⟩; exact hmem ⟨j, hj, hu_eq⟩

private lemma no_augPath_of_max {a : α → ℕ} {b : β → ℕ} {c : α → β → ℕ} {f : α → β → ℕ}
    (hvalid : ValidFlow a b c f)
    (hmax : ∀ f', ValidFlow a b c f' → flowVal f' ≤ flowVal f) :
    ¬ ∃ p : List (α × β), AugPath a b c f p := by
  classical
  rintro ⟨p₀, hp₀⟩
  -- Pick minimum-length augmenting path
  have hexLen : ∃ n : ℕ, ∃ p : List (α × β), p.length = n ∧ AugPath a b c f p :=
    ⟨p₀.length, p₀, rfl, hp₀⟩
  let n := Nat.find hexLen
  obtain ⟨p, hplen, hp⟩ := Nat.find_spec hexLen
  have hmin : ∀ p', AugPath a b c f p' → p.length ≤ p'.length := by
    intro p' hp'
    rw [hplen]
    exact Nat.find_min' hexLen ⟨p', rfl, hp'⟩
  -- Uniqueness of left and right endpoints along `p`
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
  rcases hp with ⟨hne, hstart, hend, hfwd, hbwd⟩
  let isFwd (u : α) (v : β) : Prop := ∃ i, ∃ (_ : i < p.length), p[i].1 = u ∧ p[i].2 = v
  let isBwd (u : α) (v : β) : Prop := ∃ i, ∃ (_ : i + 1 < p.length), p[i + 1].1 = u ∧ p[i].2 = v
  have hdisj : ∀ u v, ¬ (isFwd u v ∧ isBwd u v) := by
    rintro u v ⟨⟨i, hi, hui, hvi⟩, ⟨j, hj, huj, hvj⟩⟩
    have h1 : i = j + 1 := hnodupL i (j + 1) hi hj (hui.trans huj.symm)
    have h2 : i = j := hnodupR i j hi (by omega) (hvi.trans hvj.symm)
    omega
  let f' : α → β → ℕ := fun u v =>
    if isFwd u v then f u v + 1 else if isBwd u v then f u v - 1 else f u v
  have hf'_cap : ∀ u v, f' u v ≤ c u v := by
    intro u v
    dsimp [f']
    split_ifs with hf hb
    · rcases hf with ⟨i, hi, rfl, rfl⟩; exact hfwd i hi
    · exact le_trans (Nat.sub_le _ _) (hvalid.1 u v)
    · exact hvalid.1 u v
  -- Exact row sums of `f'`
  have hf'_row_eq : ∀ u, ∑ v, f' u v =
      if u = p[0].1 then (∑ v, f u v) + 1 else ∑ v, f u v :=
    augPath_row_sum hne hbwd hnodupL hnodupR
  -- Exact column sums of `f'`
  have hf'_col_eq : ∀ v, ∑ u, f' u v =
      if v = p[p.length - 1].2 then (∑ u, f u v) + 1 else ∑ u, f u v := by
    intro v
    by_cases hmem : ∃ i, ∃ (_ : i < p.length), p[i].2 = v
    · rcases hmem with ⟨i, hi, rfl⟩
      by_cases hilast : i = p.length - 1
      · subst hilast
        rw [ite_eq_left rfl]
        have honly : ∀ u, f' u p[p.length - 1].2 =
            if u = p[p.length - 1].1 then f u p[p.length - 1].2 + 1 else f u p[p.length - 1].2 := by
          intro u
          dsimp [f']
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
        have hsplit :
            ∑ u : α, (if u = p[p.length - 1].1 then f u p[p.length - 1].2 + 1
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
        have hvals : ∀ u, f' u p[i].2 =
            if u = u_add then f u p[i].2 + 1
            else if u = u_sub then f u p[i].2 - 1 else f u p[i].2 := by
          intro u
          dsimp [f']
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
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hu_ne.symm, Finset.mem_univ u_sub⟩)]
        rw [horig]; omega
    · have hnelast : v ≠ p[p.length - 1].2 := fun h => hmem ⟨p.length - 1, by omega, h.symm⟩
      rw [ite_eq_right hnelast]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp [f']
      rw [ite_eq_right, ite_eq_right]
      · rintro ⟨j, hj, _, hv_eq⟩; exact hmem ⟨j, by omega, hv_eq⟩
      · rintro ⟨j, hj, _, hv_eq⟩; exact hmem ⟨j, hj, hv_eq⟩
  have hf'_valid : ValidFlow a b c f' := by
    refine ⟨hf'_cap, ?_, ?_⟩
    · intro u; rw [hf'_row_eq u]; split_ifs with h
      · subst h; omega
      · exact hvalid.2.1 u
    · intro v; rw [hf'_col_eq v]; split_ifs with h
      · subst h; omega
      · exact hvalid.2.2 v
  have hf'_val : flowVal f' = flowVal f + 1 := by
    unfold flowVal
    simp_rw [hf'_row_eq]
    have hsplit : ∑ u : α, (if u = p[0].1 then (∑ v, f u v) + 1 else ∑ v, f u v) =
        (∑ u : α, ∑ v, f u v) + ∑ u : α, if u = p[0].1 then 1 else 0 := by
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
        ∃ p : List (α × β), ∃ hne : 0 < p.length,
          (∑ v, f p[0].1 v < a p[0].1) ∧
          (∀ i (hi : i < p.length), f p[i].1 p[i].2 < c p[i].1 p[i].2) ∧
          (∀ i (hi : i + 1 < p.length), 0 < f p[i + 1].1 p[i].2) ∧
          0 < f u p[p.length - 1].2
    | Sum.inr v =>
        ∃ p : List (α × β), ∃ hne : 0 < p.length,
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
          rw [List.getElem_append_left hlt1]
          rw [List.getElem_append_right hge1]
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

/-- **Integer Gale Feasibility Theorem (Bipartite Max-Flow Min-Cut over `ℕ`).**
For any finite bipartite network with integer row supplies `a`, column demands `b`
(`∑ a = ∑ b`), and edge capacities `c`, an exact integer flow exists if and only if
every subset cut `(A, B)` satisfies `∑_{u ∈ A} a u ≤ ∑_{u ∈ A, v ∈ B} c u v + ∑_{v ∉ B} b v`. -/
theorem gale_feasibility_nat [DecidableEq β]
    (a : α → ℕ) (b : β → ℕ) (c : α → β → ℕ)
    (hsum : ∑ u, a u = ∑ v, b v)
    (hcut : ∀ (A : Finset α) (B : Finset β),
      ∑ u ∈ A, a u ≤ (∑ u ∈ A, ∑ v ∈ B, c u v) + ∑ v ∈ Bᶜ, b v) :
    ∃ f : α → β → ℕ,
      (∀ u v, f u v ≤ c u v) ∧
      (∀ u, ∑ v, f u v = a u) ∧
      (∀ v, ∑ u, f u v = b v) := by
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
  -- Show `flowVal f = N`
  have hfull : flowVal f = N := by
    by_contra hne
    have hlt : flowVal f < N := lt_of_le_of_ne (hbound f hvalid) hne
    let A : Finset α := Finset.univ.filter fun u => ResReach a c f (Sum.inl u)
    let B : Finset β := Finset.univ.filter fun v => ¬ ResReach a c f (Sum.inr v)
    -- Every `u ∉ A` is saturated
    have houtA : ∀ u, u ∉ A → ∑ v, f u v = a u := by
      intro u hu
      have hnr : ¬ ResReach a c f (Sum.inl u) := by simpa [A] using hu
      have hge : a u ≤ ∑ v, f u v := by
        by_contra hlt'; push Not at hlt'; exact hnr (ResReach.start u hlt')
      exact le_antisymm (hvalid.2.1 u) hge
    -- Every `v ∈ Bᶜ` (i.e. `ResReach (inr v)`) is saturated (otherwise augmenting path exists)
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
    -- Every `(u, v) ∈ A × B` is saturated at capacity `c u v`
    have hAB_cap : ∀ u ∈ A, ∀ v ∈ B, f u v = c u v := by
      intro u hu v hv
      have hru : ResReach a c f (Sum.inl u) := (Finset.mem_filter.mp hu).2
      have hnrv : ¬ ResReach a c f (Sum.inr v) := (Finset.mem_filter.mp hv).2
      have hge : c u v ≤ f u v := by
        by_contra hlt'; push Not at hlt'; exact hnrv (ResReach.fwd u v hru hlt')
      exact le_antisymm (hvalid.1 u v) hge
    -- Every `(u, v) ∈ Aᶜ × Bᶜ` carries zero flow
    have hAcBc_zero : ∀ u ∈ Aᶜ, ∀ v ∈ Bᶜ, f u v = 0 := by
      intro u hu v hv
      have hnru : ¬ ResReach a c f (Sum.inl u) := by
        simp only [A, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact hu
      have hrv : ResReach a c f (Sum.inr v) := by
        simp only [B, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hv
        exact hv
      by_contra hne0
      exact hnru (ResReach.bwd u v hrv (Nat.pos_of_ne_zero hne0))
    -- Strict inequality on `A`: `∑_{u ∈ A} ∑_v f u v < ∑_{u ∈ A} a u`
    have hstrictA : ∑ u ∈ A, ∑ v, f u v < ∑ u ∈ A, a u := by
      have h1 : flowVal f = (∑ u ∈ A, ∑ v, f u v) + ∑ u ∈ Aᶜ, ∑ v, f u v := by
        unfold flowVal; exact (Finset.sum_add_sum_compl A _).symm
      have h2 : N = (∑ u ∈ A, a u) + ∑ u ∈ Aᶜ, a u := (Finset.sum_add_sum_compl A a).symm
      have h3 : ∑ u ∈ Aᶜ, ∑ v, f u v = ∑ u ∈ Aᶜ, a u :=
        Finset.sum_congr rfl fun u hu => houtA u (Finset.mem_compl.mp hu)
      omega
    -- Rewrite `∑_{u ∈ A} ∑_v f u v = ∑_{u ∈ A} ∑_{v ∈ B} c u v + ∑_{v ∈ Bᶜ} b v`
    have hcut_eq : ∑ u ∈ A, ∑ v, f u v = (∑ u ∈ A, ∑ v ∈ B, c u v) + ∑ v ∈ Bᶜ, b v := by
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
    have hcontra := hcut A B
    omega
  -- From `flowVal f = ∑ a = ∑ b`, every row and column achieves equality!
  refine ⟨f, hvalid.1, ?_, ?_⟩
  · intro u
    by_contra hne
    have hlt : ∑ v, f u v < a u := lt_of_le_of_ne (hvalid.2.1 u) hne
    have hstrict : flowVal f < N :=
      Finset.sum_lt_sum (fun x _ => hvalid.2.1 x) ⟨u, Finset.mem_univ u, hlt⟩
    omega
  · intro v
    by_contra hne
    have hlt : ∑ u, f u v < b v := lt_of_le_of_ne (hvalid.2.2 v) hne
    have hstrict : ∑ w, ∑ u, f u w < ∑ w, b w :=
      Finset.sum_lt_sum (fun w _ => hvalid.2.2 w) ⟨v, Finset.mem_univ v, hlt⟩
    have hcomm : ∑ w, ∑ u, f u w = flowVal f := Finset.sum_comm
    omega

end GaleFeasibility

/-! ### Theorem 2(c): Exact Integrality of Box-Constrained Transportation Polytopes via Gale -/

/-- If a box-constrained transportation system with integer row/column sums `r` and
integer bounds `L ≤ S ≤ U` has a rational solution `S : Fin n → Fin n → ℚ`, then it
has an **integer** solution `Sℤ : Fin n → Fin n → ℤ`. -/
theorem box_transport_int_of_rat {n : ℕ}
    (r : Fin n → ℤ) (L U : Fin n → Fin n → ℤ)
    (hS : ∃ S : Fin n → Fin n → ℚ,
      (∀ u, ∑ v, S u v = r u) ∧
      (∀ v, ∑ u, S u v = r v) ∧
      (∀ u v, (L u v : ℚ) ≤ S u v ∧ S u v ≤ (U u v : ℚ))) :
    ∃ Sℤ : Fin n → Fin n → ℤ,
      (∀ u, ∑ v, Sℤ u v = r u) ∧
      (∀ v, ∑ u, Sℤ u v = r v) ∧
      (∀ u v, L u v ≤ Sℤ u v ∧ Sℤ u v ≤ U u v) := by
  rcases hS with ⟨S, hrow, hcol, hbox⟩
  have hC_nn : ∀ u v, 0 ≤ U u v - L u v := by
    intro u v
    have hq : (L u v : ℚ) ≤ (U u v : ℚ) := le_trans (hbox u v).1 (hbox u v).2
    have hz : L u v ≤ U u v := Int.cast_le.mp hq
    omega
  have ha_nn : ∀ u, 0 ≤ r u - ∑ v, L u v := by
    intro u
    have hq : (∑ v, (L u v : ℚ)) ≤ (r u : ℚ) := by
      rw [← hrow u]
      exact Finset.sum_le_sum fun v _ => (hbox u v).1
    have hz : ∑ v, L u v ≤ r u := by
      have : ((∑ v, L u v : ℤ) : ℚ) ≤ (r u : ℚ) := by simpa using hq
      exact Int.cast_le.mp this
    omega
  have hb_nn : ∀ v, 0 ≤ r v - ∑ u, L u v := by
    intro v
    have hq : (∑ u, (L u v : ℚ)) ≤ (r v : ℚ) := by
      rw [← hcol v]
      exact Finset.sum_le_sum fun u _ => (hbox u v).1
    have hz : ∑ u, L u v ≤ r v := by
      have : ((∑ u, L u v : ℤ) : ℚ) ≤ (r v : ℚ) := by simpa using hq
      exact Int.cast_le.mp this
    omega
  let a : Fin n → ℕ := fun u => (r u - ∑ v, L u v).toNat
  let b : Fin n → ℕ := fun v => (r v - ∑ u, L u v).toNat
  let c : Fin n → Fin n → ℕ := fun u v => (U u v - L u v).toNat
  have ha_cast : ∀ u, (a u : ℤ) = r u - ∑ v, L u v := fun u => Int.toNat_of_nonneg (ha_nn u)
  have hb_cast : ∀ v, (b v : ℤ) = r v - ∑ u, L u v := fun v => Int.toNat_of_nonneg (hb_nn v)
  have hc_cast : ∀ u v, (c u v : ℤ) = U u v - L u v := fun u v => Int.toNat_of_nonneg (hC_nn u v)
  have hsum : ∑ u, a u = ∑ v, b v := by
    zify
    simp_rw [ha_cast, hb_cast, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun u v => L u v)]
  have hcut : ∀ (A B : Finset (Fin n)),
      ∑ u ∈ A, a u ≤ (∑ u ∈ A, ∑ v ∈ B, c u v) + ∑ v ∈ Bᶜ, b v := by
    intro A B
    -- Verify in `ℚ` using the feasible point `S`!
    suffices hq : ((∑ u ∈ A, a u : ℕ) : ℚ) ≤
        (((∑ u ∈ A, ∑ v ∈ B, c u v) + ∑ v ∈ Bᶜ, b v : ℕ) : ℚ) by
      exact Nat.cast_le.mp hq
    have hA_eq : ((∑ u ∈ A, a u : ℕ) : ℚ) = ∑ u ∈ A, ∑ v : Fin n, (S u v - L u v) := by
      push_cast
      refine Finset.sum_congr rfl fun u _ => ?_
      have hz : (a u : ℚ) = ((a u : ℤ) : ℚ) := by norm_cast
      rw [hz, ha_cast u]; push_cast
      rw [Finset.sum_sub_distrib, hrow u]
    have hBc_eq : ((∑ v ∈ Bᶜ, b v : ℕ) : ℚ) = ∑ v ∈ Bᶜ, ∑ u : Fin n, (S u v - L u v) := by
      push_cast
      refine Finset.sum_congr rfl fun v _ => ?_
      have hz : (b v : ℚ) = ((b v : ℤ) : ℚ) := by norm_cast
      rw [hz, hb_cast v]; push_cast
      rw [Finset.sum_sub_distrib, hcol v]
    have hC_eq : ((∑ u ∈ A, ∑ v ∈ B, c u v : ℕ) : ℚ) = ∑ u ∈ A, ∑ v ∈ B, ((U u v : ℚ) - L u v) := by
      push_cast
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      have hz : (c u v : ℚ) = ((c u v : ℤ) : ℚ) := by norm_cast
      rw [hz, hc_cast u v]; push_cast; rfl
    rw [Nat.cast_add, hA_eq, hC_eq, hBc_eq]
    have hsplitA : ∑ u ∈ A, ∑ v : Fin n, (S u v - L u v) =
        (∑ u ∈ A, ∑ v ∈ B, (S u v - L u v)) + ∑ u ∈ A, ∑ v ∈ Bᶜ, (S u v - L u v) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => (Finset.sum_add_sum_compl B _).symm
    have hsplitBc : ∑ v ∈ Bᶜ, ∑ u : Fin n, (S u v - L u v) =
        (∑ v ∈ Bᶜ, ∑ u ∈ A, (S u v - L u v)) + ∑ v ∈ Bᶜ, ∑ u ∈ Aᶜ, (S u v - L u v) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => (Finset.sum_add_sum_compl A _).symm
    rw [hsplitA, hsplitBc]
    have hcomm : ∑ u ∈ A, ∑ v ∈ Bᶜ, (S u v - L u v) = ∑ v ∈ Bᶜ, ∑ u ∈ A, (S u v - L u v) :=
      Finset.sum_comm
    have hle1 : ∑ u ∈ A, ∑ v ∈ B, (S u v - L u v) ≤ ∑ u ∈ A, ∑ v ∈ B, ((U u v : ℚ) - L u v) :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => by linarith [(hbox u v).2]
    have hnn2 : 0 ≤ ∑ v ∈ Bᶜ, ∑ u ∈ Aᶜ, (S u v - L u v) :=
      Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun u _ => by linarith [(hbox u v).1]
    linarith
  obtain ⟨Y, hYcap, hYrow, hYcol⟩ := gale_feasibility_nat a b c hsum hcut
  refine ⟨fun u v => L u v + (Y u v : ℤ), ?_, ?_, ?_⟩
  · intro u
    rw [Finset.sum_add_distrib]
    have hy : ∑ v, (Y u v : ℤ) = (a u : ℤ) := by exact_mod_cast hYrow u
    rw [hy, ha_cast u]; omega
  · intro v
    rw [Finset.sum_add_distrib]
    have hy : ∑ u, (Y u v : ℤ) = (b v : ℤ) := by exact_mod_cast hYcol v
    rw [hy, hb_cast v]; omega
  · intro u v
    dsimp
    have hy : (Y u v : ℤ) ≤ (c u v : ℤ) := by exact_mod_cast hYcap u v
    rw [hc_cast u v] at hy
    omega

/-! ### Theorem 2(a)–(b): $q = 4$ Middle-Layer $S_2$ Box-Collapse -/

/-- Row/column sums `r_2, r_3, r_4` of the `3 × 3` middle-layer matrix `S₂` on `{1, 2, 3}²`. -/
def rVal (d m : Fin 4 → ℕ) : Fin 3 → ℤ
  | ⟨0, _⟩ => (m 1 : ℤ) * d 1
  | ⟨1, _⟩ => ((m 1 : ℤ) + m 2) * d 2
  | ⟨2, _⟩ => ((m 1 : ℤ) + m 2 + m 3) * d 3

/-- Total sum `r_2 + r_3 + r_4` of the `3 × 3` middle-layer matrix `S₂`. -/
def TVal (d m : Fin 4 → ℕ) : ℤ :=
  rVal d m 0 + rVal d m 1 + rVal d m 2

/-- Gale cut RHS `W_{A,B} + M_{A,B}` for layer `X₁` on `Fin 4 × Fin 4`. -/
def galeRHS (d m : Fin 4 → ℕ) (A B : Finset (Fin 4)) : ℤ :=
  (∑ u ∈ A, ∑ v ∈ B, (d u : ℤ) * d v) +
    (m 0 : ℤ) * (∑ v ∈ Bᶜ, (d v : ℤ)) -
    (m 0 : ℤ) * (∑ u ∈ A, (d u : ℤ))

/-- Helper: restrict `A ⊆ Fin 4` to `A' ⊆ Fin 3` via `Fin.succ` (`u ∈ A' ↔ u.succ ∈ A`). -/
def restrictFin3 (A : Finset (Fin 4)) : Finset (Fin 3) :=
  Finset.univ.filter fun u : Fin 3 => u.succ ∈ A

/-- **Theorem 2(b) (`above_layer_X0`)**: Extract integer layer-0 matrix `X0 : Fin 4 → Fin 4 → ℕ`
from any integer `S2 : Fin 3 → Fin 3 → ℤ` satisfying box bounds and constant Gale cuts. -/
theorem above_layer_X0 (d m : Fin 4 → ℕ)
    (hconst : ∀ (A B : Finset (Fin 4)),
      let A' := restrictFin3 A
      let B' := restrictFin3 B
      (A'.card = 0 ∨ B'.card = 0 → 0 ≤ galeRHS d m A B) ∧
      (A'.card = 3 → ∑ v ∈ B', rVal d m v ≤ galeRHS d m A B) ∧
      (B'.card = 3 → ∑ u ∈ A', rVal d m u ≤ galeRHS d m A B))
    (L U : Fin 3 → Fin 3 → ℤ)
    (_hL_zero : ∀ u v, 0 ≤ L u v)
    (hU_cap : ∀ u v, U u v ≤ (d u.succ : ℤ) * d v.succ)
    (hgale_bounds : ∀ (A B : Finset (Fin 4)),
      let A' := restrictFin3 A
      let B' := restrictFin3 B
      (∀ u v, A' = {u} → B' = {v} → U u v ≤ galeRHS d m A B) ∧
      (∀ u v3, A' = {u} → B' = ({v3} : Finset (Fin 3))ᶜ → rVal d m u - galeRHS d m A B ≤ L u v3) ∧
      (∀ u3 v, A' = ({u3} : Finset (Fin 3))ᶜ → B' = {v} → rVal d m v - galeRHS d m A B ≤ L u3 v) ∧
      (∀ u3 v3, A' = ({u3} : Finset (Fin 3))ᶜ → B' = ({v3} : Finset (Fin 3))ᶜ →
        U u3 v3 ≤ galeRHS d m A B - TVal d m + rVal d m u3 + rVal d m v3))
    (S2 : Fin 3 → Fin 3 → ℤ)
    (hS2_row : ∀ u, ∑ v, S2 u v = rVal d m u)
    (hS2_col : ∀ v, ∑ u, S2 u v = rVal d m v)
    (hS2_box : ∀ u v, L u v ≤ S2 u v ∧ S2 u v ≤ U u v) :
    ∃ X0 : Fin 4 → Fin 4 → ℕ,
      (∀ u v, (X0 u v : ℤ) +
        (Fin.cases 0 (fun u' => Fin.cases 0 (fun v' => S2 u' v') v) u) ≤ (d u : ℤ) * d v) ∧
      (∀ u, ∑ v, X0 u v = m 0 * d u) ∧
      (∀ v, ∑ u, X0 u v = m 0 * d v) := by
  have hS2_le_d : ∀ u v, S2 u v ≤ (d u.succ : ℤ) * d v.succ :=
    fun u v => le_trans (hS2_box u v).2 (hU_cap u v)
  let S2_ext : Fin 4 → Fin 4 → ℤ := fun u v =>
    Fin.cases 0 (fun u' => Fin.cases 0 (fun v' => S2 u' v') v) u
  have hS2_ext_le : ∀ u v, S2_ext u v ≤ (d u : ℤ) * d v := fun u v =>
    Fin.cases (by positivity) (fun u' => Fin.cases (by positivity) (fun v' => hS2_le_d u' v') v) u
  let a0 : Fin 4 → ℕ := fun u => m 0 * d u
  let c0 : Fin 4 → Fin 4 → ℕ := fun u v => ((d u : ℤ) * d v - S2_ext u v).toNat
  have hc0_cast : ∀ u v, (c0 u v : ℤ) = (d u : ℤ) * d v - S2_ext u v :=
    fun u v => Int.toNat_of_nonneg (by linarith [hS2_ext_le u v])
  have hgale_X0 : ∀ (A B : Finset (Fin 4)),
      ∑ u ∈ A, a0 u ≤ (∑ u ∈ A, ∑ v ∈ B, c0 u v) + ∑ v ∈ Bᶜ, a0 v := by
    intro A B
    suffices hZ : (∑ u ∈ A, ∑ v ∈ B, S2_ext u v) ≤ galeRHS d m A B by
      zify
      simp_rw [hc0_cast, a0, Nat.cast_mul, Finset.sum_sub_distrib]
      have hA_mul : ∑ u ∈ A, (m 0 : ℤ) * d u = (m 0 : ℤ) * ∑ u ∈ A, (d u : ℤ) :=
        (Finset.mul_sum A (fun u => (d u : ℤ)) (m 0 : ℤ)).symm
      have hB_mul : ∑ v ∈ Bᶜ, (m 0 : ℤ) * d v = (m 0 : ℤ) * ∑ v ∈ Bᶜ, (d v : ℤ) :=
        (Finset.mul_sum Bᶜ (fun v => (d v : ℤ)) (m 0 : ℤ)).symm
      rw [hA_mul, hB_mul]
      unfold galeRHS at hZ
      linarith
    let A' := restrictFin3 A
    let B' := restrictFin3 B
    have hsum_eq : ∑ u ∈ A, ∑ v ∈ B, S2_ext u v = ∑ u ∈ A', ∑ v ∈ B', S2 u v := by
      have h1 : ∀ u : Fin 4, ∑ v ∈ B, S2_ext u v =
          Fin.cases 0 (fun u' => ∑ v' ∈ B', S2 u' v') u := by
        intro u
        refine Fin.cases (by simp [S2_ext]) (fun u' => ?_) u
        have hB_filt : B = Finset.univ.filter (fun v : Fin 4 => v ∈ B) := by simp
        conv_lhs => rw [hB_filt, Finset.sum_filter, Fin.sum_univ_succ]
        simp only [S2_ext, Fin.cases_zero, Fin.cases_succ, ite_self, zero_add]
        rw [← Finset.sum_filter]
        rfl
      simp_rw [h1]
      have hA_filt : A = Finset.univ.filter (fun u : Fin 4 => u ∈ A) := by simp
      conv_lhs => rw [hA_filt, Finset.sum_filter, Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ, ite_self, zero_add]
      rw [← Finset.sum_filter]
      rfl
    rw [hsum_eq]
    have hA_le : A'.card ≤ 3 := by
      calc A'.card ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_univ _
        _ = 3 := by simp
    have hB_le : B'.card ≤ 3 := by
      calc B'.card ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_univ _
        _ = 3 := by simp
    by_cases hA0 : A'.card = 0
    · rw [Finset.card_eq_zero.mp hA0]; simp only [Finset.sum_empty]
      exact (hconst A B).1 (Or.inl hA0)
    by_cases hB0 : B'.card = 0
    · rw [Finset.card_eq_zero.mp hB0]; simp only [Finset.sum_empty, Finset.sum_const_zero]
      exact (hconst A B).1 (Or.inr hB0)
    by_cases hA3 : A'.card = 3
    · have hAu : A' = Finset.univ := Finset.eq_univ_of_card A' (by simpa using hA3)
      rw [hAu, Finset.sum_comm]; simp_rw [hS2_col]; exact (hconst A B).2.1 hA3
    by_cases hB3 : B'.card = 3
    · have hBu : B' = Finset.univ := Finset.eq_univ_of_card B' (by simpa using hB3)
      rw [hBu]; simp_rw [hS2_row]; exact (hconst A B).2.2 hB3
    have hcard2_compl :
        ∀ (S : Finset (Fin 3)), S.card = 2 → ∃ x : Fin 3, S = ({x} : Finset (Fin 3))ᶜ := by
      intro S hS
      have hc1 : Sᶜ.card = 1 := by
        have hsumc := Finset.card_add_card_compl S
        rw [Fintype.card_fin] at hsumc
        omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1
      exact ⟨x, by rw [← compl_compl S, hx]⟩
    by_cases hA1 : A'.card = 1
    · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hA1
      by_cases hB1 : B'.card = 1
      · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hB1
        rw [hu, hv]; simp only [Finset.sum_singleton]
        exact le_trans (hS2_box u v).2 ((hgale_bounds A B).1 u v hu hv)
      · have hB2 : B'.card = 2 := by omega
        obtain ⟨v3, hv3⟩ := hcard2_compl B' hB2
        rw [hu, hv3]; simp only [Finset.sum_singleton]
        have hsumB : (∑ v ∈ ({v3} : Finset (Fin 3))ᶜ, S2 u v) + S2 u v3 = rVal d m u := by
          have := Finset.sum_add_sum_compl ({v3} : Finset (Fin 3)) (S2 u)
          simp only [Finset.sum_singleton] at this
          linarith [hS2_row u]
        have hL := (hgale_bounds A B).2.1 u v3 hu hv3
        linarith [(hS2_box u v3).1]
    · have hA2 : A'.card = 2 := by omega
      obtain ⟨u3, hu3⟩ := hcard2_compl A' hA2
      by_cases hB1 : B'.card = 1
      · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hB1
        rw [hu3, hv]; simp only [Finset.sum_singleton]
        have hsumA : (∑ u ∈ ({u3} : Finset (Fin 3))ᶜ, S2 u v) + S2 u3 v = rVal d m v := by
          have := Finset.sum_add_sum_compl ({u3} : Finset (Fin 3)) (fun u => S2 u v)
          simp only [Finset.sum_singleton] at this
          linarith [hS2_col v]
        have hL := (hgale_bounds A B).2.2.1 u3 v hu3 hv
        linarith [(hS2_box u3 v).1]
      · have hB2 : B'.card = 2 := by omega
        obtain ⟨v3, hv3⟩ := hcard2_compl B' hB2
        rw [hu3, hv3]
        have hie : ∑ u ∈ ({u3} : Finset (Fin 3))ᶜ, ∑ v ∈ ({v3} : Finset (Fin 3))ᶜ, S2 u v =
            TVal d m - rVal d m u3 - rVal d m v3 + S2 u3 v3 := by
          have hrow_u :
              ∀ u : Fin 3, ∑ v ∈ ({v3} : Finset (Fin 3))ᶜ, S2 u v = rVal d m u - S2 u v3 := by
            intro u
            have := Finset.sum_add_sum_compl ({v3} : Finset (Fin 3)) (S2 u)
            simp only [Finset.sum_singleton] at this
            linarith [hS2_row u]
          simp_rw [hrow_u, Finset.sum_sub_distrib]
          have h1 : (∑ u ∈ ({u3} : Finset (Fin 3))ᶜ, rVal d m u) + rVal d m u3 = TVal d m := by
            have := Finset.sum_add_sum_compl ({u3} : Finset (Fin 3)) (rVal d m)
            simp only [Finset.sum_singleton, Fin.sum_univ_three, TVal] at this ⊢
            linarith
          have h2 : (∑ u ∈ ({u3} : Finset (Fin 3))ᶜ, S2 u v3) + S2 u3 v3 = rVal d m v3 := by
            have := Finset.sum_add_sum_compl ({u3} : Finset (Fin 3)) (fun u => S2 u v3)
            simp only [Finset.sum_singleton] at this
            linarith [hS2_col v3]
          linarith
        rw [hie]
        have hU := (hgale_bounds A B).2.2.2 u3 v3 hu3 hv3
        linarith [(hS2_box u3 v3).2]
  obtain ⟨X0, hX0_cap, hX0_row, hX0_col⟩ := gale_feasibility_nat a0 a0 c0 rfl hgale_X0
  refine ⟨X0, fun u v => ?_, hX0_row, hX0_col⟩
  have h1 : (X0 u v : ℤ) ≤ (c0 u v : ℤ) := by exact_mod_cast hX0_cap u v
  rw [hc0_cast u v] at h1
  dsimp [S2_ext] at h1
  linarith

private lemma below_layer_decomp_q4 (d m : Fin 4 → ℕ)
    (S2 : Fin 3 → Fin 3 → ℤ)
    (hS2_row : ∀ u, ∑ v, S2 u v = rVal d m u)
    (hS2_col : ∀ v, ∑ u, S2 u v = rVal d m v)
    (hS2_nn : ∀ u v, 0 ≤ S2 u v)
    (X0 : Fin 4 → Fin 4 → ℕ)
    (hX0_cap : ∀ u v : Fin 4,
      (X0 u v : ℤ) + Fin.cases 0 (fun u' => Fin.cases 0 (fun v' => S2 u' v') v) u ≤
        (d u : ℤ) * d v)
    (hX0_row : ∀ u, ∑ v, X0 u v = m 0 * d u)
    (hX0_col : ∀ v, ∑ u, X0 u v = m 0 * d v)
    (hS2_22_ge1 : (m 3 : ℤ) * d 3 ≤ S2 2 2)
    (hS2_22_ge2 : (m 3 : ℤ) * d 3 + (m 2 : ℤ) * ((d 3 : ℤ) - d 2) ≤ S2 2 2)
    (hS2_11_ge : (m 2 : ℤ) * ((d 2 : ℤ) - d 3) ≤ S2 1 1)
    (hS2_10_le : S2 1 0 ≤ (m 1 : ℤ) * d 2)
    (hS2_01_le : S2 0 1 ≤ (m 1 : ℤ) * d 2)
    (hS2_02_le : S2 0 2 ≤ (m 1 : ℤ) * d 3)
    (hS2_20_le : S2 2 0 ≤ (m 1 : ℤ) * d 3) :
    ∃ X : Fin 4 → Fin 4 → Fin 4 → ℕ,
      (∀ t u v, u < t ∨ v < t → X t u v = 0) ∧
      (∀ t u, t ≤ u → ∑ v, X t u v = m t * d u) ∧
      (∀ t v, t ≤ v → ∑ u, X t u v = m t * d v) ∧
      (∀ u v, ∑ t, X t u v ≤ d u * d v) := by
  obtain ⟨z, hz_def⟩ : ∃ z : ℤ, z = max (max 0 ((m 2 : ℤ) * ((d 3 : ℤ) - d 2)))
      (max ((m 2 : ℤ) * d 3 - S2 2 1) ((m 2 : ℤ) * d 3 - S2 1 2)) := ⟨_, rfl⟩
  have hr0 : S2 0 0 + S2 0 1 + S2 0 2 = (m 1 : ℤ) * d 1 := by
    have h := hS2_row 0; rw [Fin.sum_univ_three] at h; exact h
  have hc0 : S2 0 0 + S2 1 0 + S2 2 0 = (m 1 : ℤ) * d 1 := by
    have h := hS2_col 0; rw [Fin.sum_univ_three] at h; exact h
  have hr1 : S2 1 0 + S2 1 1 + S2 1 2 = ((m 1 : ℤ) + m 2) * d 2 := by
    have h := hS2_row 1; rw [Fin.sum_univ_three] at h; exact h
  have hc1 : S2 0 1 + S2 1 1 + S2 2 1 = ((m 1 : ℤ) + m 2) * d 2 := by
    have h := hS2_col 1; rw [Fin.sum_univ_three] at h; exact h
  have hr2 : S2 2 0 + S2 2 1 + S2 2 2 = ((m 1 : ℤ) + m 2 + m 3) * d 3 := by
    have h := hS2_row 2; rw [Fin.sum_univ_three] at h; exact h
  have hc2 : S2 0 2 + S2 1 2 + S2 2 2 = ((m 1 : ℤ) + m 2 + m 3) * d 3 := by
    have h := hS2_col 2; rw [Fin.sum_univ_three] at h; exact h
  have hz_ge0 : 0 ≤ z := hz_def ▸ le_trans (le_max_left _ _) (le_max_left _ _)
  have hz_ge_diff : (m 2 : ℤ) * ((d 3 : ℤ) - d 2) ≤ z :=
    hz_def ▸ le_trans (le_max_right _ _) (le_max_left _ _)
  have hz_ge_21 : (m 2 : ℤ) * d 3 - S2 2 1 ≤ z :=
    hz_def ▸ le_trans (le_max_left _ _) (le_max_right _ _)
  have hz_ge_12 : (m 2 : ℤ) * d 3 - S2 1 2 ≤ z :=
    hz_def ▸ le_trans (le_max_right _ _) (le_max_right _ _)
  have hz_le_m2d3 : z ≤ (m 2 : ℤ) * d 3 := by
    rw [hz_def]; apply max_le <;> apply max_le
    · positivity
    · nlinarith
    · linarith only [hS2_nn 2 1]
    · linarith only [hS2_nn 1 2]
  have hz_le_11 : z ≤ S2 1 1 - (m 2 : ℤ) * ((d 2 : ℤ) - d 3) := by
    rw [hz_def]; apply max_le <;> apply max_le
    · linarith only [hS2_11_ge]
    · linarith only [hS2_nn 1 1]
    · linarith only [hc1, hS2_01_le]
    · linarith only [hr1, hS2_10_le]
  have hz_le_22 : z ≤ S2 2 2 - (m 3 : ℤ) * d 3 := by
    rw [hz_def]; apply max_le <;> apply max_le
    · linarith only [hS2_22_ge1]
    · linarith only [hS2_22_ge2]
    · linarith only [hr2, hS2_20_le]
    · linarith only [hc2, hS2_02_le]
  clear hz_def hS2_22_ge1 hS2_22_ge2 hS2_11_ge hS2_10_le hS2_01_le hS2_02_le hS2_20_le
  let X3Z : Fin 3 → Fin 3 → ℤ := fun u v =>
    if u = 2 ∧ v = 2 then (m 3 : ℤ) * d 3 else 0
  let X2Z : Fin 3 → Fin 3 → ℤ := fun u v =>
    if u = 2 ∧ v = 2 then z
    else if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then (m 2 : ℤ) * d 3 - z
    else if u = 1 ∧ v = 1 then (m 2 : ℤ) * ((d 2 : ℤ) - d 3) + z
    else 0
  let X1Z : Fin 3 → Fin 3 → ℤ := fun u v => S2 u v - X2Z u v - X3Z u v
  have hX3Z_nn : ∀ u v, 0 ≤ X3Z u v := by
    intro u v; dsimp only [X3Z]; split_ifs <;> positivity
  have hX2Z_nn : ∀ u v, 0 ≤ X2Z u v := by
    intro u v; dsimp only [X2Z]; split_ifs <;> linarith
  have hX1Z_nn : ∀ u v, 0 ≤ X1Z u v := by
    intro u v; dsimp only [X1Z, X2Z, X3Z]
    by_cases h22 : u = 2 ∧ v = 2
    · rcases h22 with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]; linarith
    · rw [ite_eq_right h22, ite_eq_right h22]
      by_cases h12 : (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
      · rw [ite_eq_left h12]; rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
      · rw [ite_eq_right h12]
        by_cases h11 : u = 1 ∧ v = 1
        · rcases h11 with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]; linarith
        · rw [ite_eq_right h11]; linarith [hS2_nn u v]
  let lift3 (M : Fin 3 → Fin 3 → ℤ) (u v : Fin 4) : ℕ :=
    match u, v with
    | ⟨u' + 1, _⟩, ⟨v' + 1, _⟩ => (M ⟨u', by omega⟩ ⟨v', by omega⟩).toNat
    | _, _ => 0
  let X : Fin 4 → Fin 4 → Fin 4 → ℕ := fun t u v =>
    match t with
    | ⟨0, _⟩ => X0 u v
    | ⟨1, _⟩ => lift3 X1Z u v
    | ⟨2, _⟩ => lift3 X2Z u v
    | ⟨3, _⟩ => lift3 X3Z u v
  have hlift_row : ∀ (M : Fin 3 → Fin 3 → ℤ), (∀ u v, 0 ≤ M u v) →
      ∀ u : Fin 3, ((∑ v : Fin 4, lift3 M u.succ v : ℕ) : ℤ) = ∑ v : Fin 3, M u v := by
    intro M hnn u
    rw [Fin.sum_univ_succ]
    have h0 : lift3 M u.succ 0 = 0 := by cases u; rfl
    rw [h0, zero_add, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h1 : lift3 M u.succ v.succ = (M u v).toNat := by cases u; cases v; rfl
    rw [h1, Int.toNat_of_nonneg (hnn u v)]
  have hlift_col : ∀ (M : Fin 3 → Fin 3 → ℤ), (∀ u v, 0 ≤ M u v) →
      ∀ v : Fin 3, ((∑ u : Fin 4, lift3 M u v.succ : ℕ) : ℤ) = ∑ u : Fin 3, M u v := by
    intro M hnn v
    rw [Fin.sum_univ_succ]
    have h0 : lift3 M 0 v.succ = 0 := by cases v; rfl
    rw [h0, zero_add, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h1 : lift3 M u.succ v.succ = (M u v).toNat := by cases u; cases v; rfl
    rw [h1, Int.toNat_of_nonneg (hnn u v)]
  refine ⟨X, ?_, ?_, ?_, ?_⟩
  · intro t u v huv
    fin_cases t <;> fin_cases u <;> fin_cases v <;>
      first | exact absurd huv (by decide) | rfl
  · intro t u htu
    have hX1_row : ∀ u' : Fin 3, ∑ v : Fin 3, X1Z u' v = (m 1 : ℤ) * d u'.succ := by
      intro u'; rw [Fin.sum_univ_three]
      match u' with
      | ⟨0, _⟩ =>
        change S2 0 0 - 0 - 0 + (S2 0 1 - 0 - 0) + (S2 0 2 - 0 - 0) = (m 1 : ℤ) * d 1
        linarith only [hr0]
      | ⟨1, _⟩ => change S2 1 0 - 0 - 0 + (S2 1 1 - ((m 2 : ℤ) * ((d 2 : ℤ) - d 3) + z) - 0) +
          (S2 1 2 - ((m 2 : ℤ) * d 3 - z) - 0) = (m 1 : ℤ) * d 2; linarith only [hr1]
      | ⟨2, _⟩ => change S2 2 0 - 0 - 0 + (S2 2 1 - ((m 2 : ℤ) * d 3 - z) - 0) +
          (S2 2 2 - z - (m 3 : ℤ) * d 3) = (m 1 : ℤ) * d 3; linarith only [hr2]
    have hX2_row :
        ∀ u' : Fin 3, (1 : Fin 3) ≤ u' → ∑ v : Fin 3, X2Z u' v = (m 2 : ℤ) * d u'.succ := by
      intro u' hu'; rw [Fin.sum_univ_three]
      match u' with
      | ⟨0, _⟩ => simp at hu'
      | ⟨1, _⟩ =>
        change 0 + ((m 2 : ℤ) * ((d 2 : ℤ) - d 3) + z) + ((m 2 : ℤ) * d 3 - z) = (m 2 : ℤ) * d 2
        ring
      | ⟨2, _⟩ => change 0 + ((m 2 : ℤ) * d 3 - z) + z = (m 2 : ℤ) * d 3; ring
    have hX3_row : ∑ v : Fin 3, X3Z 2 v = (m 3 : ℤ) * d 3 := by
      rw [Fin.sum_univ_three]; change 0 + 0 + (m 3 : ℤ) * d 3 = (m 3 : ℤ) * d 3; ring
    refine Fin.cases (fun _ => hX0_row u) (fun t' htu' => ?_) t htu
    refine Fin.cases (fun h0 => absurd h0 (by simp)) (fun u' htu'' => ?_) u htu'
    have hle3 : t' ≤ u' := Fin.succ_le_succ_iff.mp htu''
    match t' with
    | ⟨0, _⟩ => exact_mod_cast (hlift_row X1Z hX1Z_nn u').trans (hX1_row u')
    | ⟨1, _⟩ => exact_mod_cast (hlift_row X2Z hX2Z_nn u').trans (hX2_row u' hle3)
    | ⟨2, _⟩ =>
      have hu2 : u' = 2 := by rcases u' with ⟨k, hk⟩; have : 2 ≤ k := hle3; ext; dsimp; omega
      subst hu2; exact_mod_cast (hlift_row X3Z hX3Z_nn 2).trans hX3_row
  · intro t v htv
    have hX1_col : ∀ v' : Fin 3, ∑ u : Fin 3, X1Z u v' = (m 1 : ℤ) * d v'.succ := by
      intro v'; rw [Fin.sum_univ_three]
      match v' with
      | ⟨0, _⟩ =>
        change S2 0 0 - 0 - 0 + (S2 1 0 - 0 - 0) + (S2 2 0 - 0 - 0) = (m 1 : ℤ) * d 1
        linarith only [hc0]
      | ⟨1, _⟩ => change S2 0 1 - 0 - 0 + (S2 1 1 - ((m 2 : ℤ) * ((d 2 : ℤ) - d 3) + z) - 0) +
          (S2 2 1 - ((m 2 : ℤ) * d 3 - z) - 0) = (m 1 : ℤ) * d 2; linarith only [hc1]
      | ⟨2, _⟩ => change S2 0 2 - 0 - 0 + (S2 1 2 - ((m 2 : ℤ) * d 3 - z) - 0) +
          (S2 2 2 - z - (m 3 : ℤ) * d 3) = (m 1 : ℤ) * d 3; linarith only [hc2]
    have hX2_col :
        ∀ v' : Fin 3, (1 : Fin 3) ≤ v' → ∑ u : Fin 3, X2Z u v' = (m 2 : ℤ) * d v'.succ := by
      intro v' hv'; rw [Fin.sum_univ_three]
      match v' with
      | ⟨0, _⟩ => simp at hv'
      | ⟨1, _⟩ =>
        change 0 + ((m 2 : ℤ) * ((d 2 : ℤ) - d 3) + z) + ((m 2 : ℤ) * d 3 - z) = (m 2 : ℤ) * d 2
        ring
      | ⟨2, _⟩ => change 0 + ((m 2 : ℤ) * d 3 - z) + z = (m 2 : ℤ) * d 3; ring
    have hX3_col : ∑ u : Fin 3, X3Z u 2 = (m 3 : ℤ) * d 3 := by
      rw [Fin.sum_univ_three]; change 0 + 0 + (m 3 : ℤ) * d 3 = (m 3 : ℤ) * d 3; ring
    refine Fin.cases (fun _ => hX0_col v) (fun t' htv' => ?_) t htv
    refine Fin.cases (fun h0 => absurd h0 (by simp)) (fun v' htv'' => ?_) v htv'
    have hle3 : t' ≤ v' := Fin.succ_le_succ_iff.mp htv''
    match t' with
    | ⟨0, _⟩ => exact_mod_cast (hlift_col X1Z hX1Z_nn v').trans (hX1_col v')
    | ⟨1, _⟩ => exact_mod_cast (hlift_col X2Z hX2Z_nn v').trans (hX2_col v' hle3)
    | ⟨2, _⟩ =>
      have hv2 : v' = 2 := by rcases v' with ⟨k, hk⟩; have : 2 ≤ k := hle3; ext; dsimp; omega
      subst hv2; exact_mod_cast (hlift_col X3Z hX3Z_nn 2).trans hX3_col
  · intro u v
    zify; rw [Fin.sum_univ_four]
    have hcap0 := hX0_cap u v
    rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
    cases u with
    | zero =>
      change (X0 ⟨0, hu⟩ ⟨v, hv⟩ : ℤ) + 0 ≤ _ at hcap0
      simp only [X, lift3, Nat.cast_zero]; linarith
    | succ u' =>
      cases v with
      | zero =>
        change (X0 ⟨u' + 1, hu⟩ ⟨0, hv⟩ : ℤ) + 0 ≤ _ at hcap0
        simp only [X, lift3, Nat.cast_zero]; linarith
      | succ v' =>
        change (X0 ⟨u' + 1, hu⟩ ⟨v' + 1, hv⟩ : ℤ) + S2 ⟨u', by omega⟩ ⟨v', by omega⟩ ≤ _ at hcap0
        simp only [X, lift3]
        rw [Int.toNat_of_nonneg (hX1Z_nn ⟨u', by omega⟩ ⟨v', by omega⟩),
            Int.toNat_of_nonneg (hX2Z_nn ⟨u', by omega⟩ ⟨v', by omega⟩),
            Int.toNat_of_nonneg (hX3Z_nn ⟨u', by omega⟩ ⟨v', by omega⟩)]
        dsimp [X1Z]; linarith

/-- **Theorem 2(a) & 2(b) & 2(c) combined (`box_collapse_q4`):**
Given `d m : Fin 4 → ℕ`, rational `S₂` feasibility + constant `X₁` cuts ⇒ exact `ℕ` 4-layer
allocation `X`. -/
theorem box_collapse_q4 (d m : Fin 4 → ℕ)
    (hconst : ∀ (A B : Finset (Fin 4)),
      let A' := restrictFin3 A
      let B' := restrictFin3 B
      (A'.card = 0 ∨ B'.card = 0 → 0 ≤ galeRHS d m A B) ∧
      (A'.card = 3 → ∑ v ∈ B', rVal d m v ≤ galeRHS d m A B) ∧
      (B'.card = 3 → ∑ u ∈ A', rVal d m u ≤ galeRHS d m A B))
    (L U : Fin 3 → Fin 3 → ℤ)
    (hL_zero : ∀ u v, 0 ≤ L u v)
    (hU_cap : ∀ u v, U u v ≤ (d u.succ : ℤ) * d v.succ)
    (hbelow_L :
      (m 3 : ℤ) * d 3 ≤ L 2 2 ∧
      (m 3 : ℤ) * d 3 + (m 2 : ℤ) * ((d 3 : ℤ) - d 2) ≤ L 2 2 ∧
      (m 2 : ℤ) * ((d 2 : ℤ) - d 3) ≤ L 1 1)
    (hbelow_U :
      U 1 0 ≤ (m 1 : ℤ) * d 2 ∧ U 0 1 ≤ (m 1 : ℤ) * d 2 ∧
      U 0 2 ≤ (m 1 : ℤ) * d 3 ∧ U 2 0 ≤ (m 1 : ℤ) * d 3)
    (hgale_bounds : ∀ (A B : Finset (Fin 4)),
      let A' := restrictFin3 A
      let B' := restrictFin3 B
      (∀ u v, A' = {u} → B' = {v} → U u v ≤ galeRHS d m A B) ∧
      (∀ u v3, A' = {u} → B' = ({v3} : Finset (Fin 3))ᶜ → rVal d m u - galeRHS d m A B ≤ L u v3) ∧
      (∀ u3 v, A' = ({u3} : Finset (Fin 3))ᶜ → B' = {v} → rVal d m v - galeRHS d m A B ≤ L u3 v) ∧
      (∀ u3 v3, A' = ({u3} : Finset (Fin 3))ᶜ → B' = ({v3} : Finset (Fin 3))ᶜ →
        U u3 v3 ≤ galeRHS d m A B - TVal d m + rVal d m u3 + rVal d m v3))
    (hS_rat : ∃ S : Fin 3 → Fin 3 → ℚ,
      (∀ u, ∑ v, S u v = rVal d m u) ∧
      (∀ v, ∑ u, S u v = rVal d m v) ∧
      (∀ u v, (L u v : ℚ) ≤ S u v ∧ S u v ≤ (U u v : ℚ))) :
    ∃ X : Fin 4 → Fin 4 → Fin 4 → ℕ,
      (∀ t u v, u < t ∨ v < t → X t u v = 0) ∧
      (∀ t u, t ≤ u → ∑ v, X t u v = m t * d u) ∧
      (∀ t v, t ≤ v → ∑ u, X t u v = m t * d v) ∧
      (∀ u v, ∑ t, X t u v ≤ d u * d v) := by
  obtain ⟨S2, hS2_row, hS2_col, hS2_box⟩ := box_transport_int_of_rat (rVal d m) L U hS_rat
  obtain ⟨X0, hX0_cap, hX0_row, hX0_col⟩ :=
    above_layer_X0 d m hconst L U hL_zero hU_cap hgale_bounds S2 hS2_row hS2_col hS2_box
  exact below_layer_decomp_q4 d m S2 hS2_row hS2_col
    (fun u v => le_trans (hL_zero u v) (hS2_box u v).1)
    X0 hX0_cap hX0_row hX0_col
    (le_trans hbelow_L.1 (hS2_box 2 2).1)
    (le_trans hbelow_L.2.1 (hS2_box 2 2).1)
    (le_trans hbelow_L.2.2 (hS2_box 1 1).1)
    (le_trans (hS2_box 1 0).2 hbelow_U.1)
    (le_trans (hS2_box 0 1).2 hbelow_U.2.1)
    (le_trans (hS2_box 0 2).2 hbelow_U.2.2.1)
    (le_trans (hS2_box 2 0).2 hbelow_U.2.2.2)

end WidePartitionQ4

end

end Papers.wide_partition_q4
