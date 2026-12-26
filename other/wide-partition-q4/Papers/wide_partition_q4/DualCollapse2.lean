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

public import Papers.wide_partition_q4.DualCollapse1

/-!
# Theorem 5 Part 2 (Pareto Layer-Cake Collapse) and Analytic `q = 3` Wide Partition Proof

Second half of `DualCollapseAndQ3`: Pareto frontier construction, `dual_collapse_01`, and
Corollary 5A (`q = 3`).
-/

namespace Papers.wide_partition_q4

@[expose] public section

open Finset BigOperators

namespace WidePartitionQ4

/-! ### Step 2 of Theorem 5: Pareto Frontier Construction and Finite-Sum Layer-Cake Inequality -/

/-- Insert a positive point `p = (a, b)` into a sorted Pareto staircase `Y`. -/
def insertSorted (p : ℚ × ℚ) : List (ℚ × ℚ) → List (ℚ × ℚ)
  | [] => [p]
  | q :: rest => if p.1 < q.1 then p :: q :: rest else q :: insertSorted p rest

/-- Insert `p` into a Pareto staircase `Y`, removing points dominated by `p`. -/
def insertPareto (p : ℚ × ℚ) (Y : List (ℚ × ℚ)) : List (ℚ × ℚ) :=
  if Y.any (fun q => decide (p.1 ≤ q.1 ∧ p.2 ≤ q.2)) then Y
  else insertSorted p (Y.filter (fun q => !decide (q.1 ≤ p.1 ∧ q.2 ≤ p.2)))

lemma mem_insertSorted {p x : ℚ × ℚ} {L : List (ℚ × ℚ)} :
    x ∈ insertSorted p L ↔ x = p ∨ x ∈ L := by
  induction L with
  | nil => simp [insertSorted]
  | cons q rest ih =>
    unfold insertSorted
    split_ifs
    · simp [List.mem_cons]
    · simp [List.mem_cons, ih]; tauto

lemma validStair_insertPareto {p : ℚ × ℚ} {Y : List (ℚ × ℚ)}
    (hp : 0 < p.1 ∧ 0 < p.2) (hY : ValidStair Y) :
    ValidStair (insertPareto p Y) ∧
    (∀ q ∈ insertPareto p Y, q = p ∨ q ∈ Y) ∧
    (∃ q ∈ insertPareto p Y, p.1 ≤ q.1 ∧ p.2 ≤ q.2) ∧
    (∀ r ∈ Y, ∃ q ∈ insertPareto p Y, r.1 ≤ q.1 ∧ r.2 ≤ q.2) := by
  unfold insertPareto
  by_cases hdom : Y.any (fun q => decide (p.1 ≤ q.1 ∧ p.2 ≤ q.2)) = true
  · rw [ite_eq_left hdom]
    rw [List.any_eq_true] at hdom
    rcases hdom with ⟨q, hq, hle⟩
    have hle' := of_decide_eq_true hle
    exact ⟨hY, fun r hr => Or.inr hr, ⟨q, hq, hle'⟩, fun r hr => ⟨r, hr, le_rfl, le_rfl⟩⟩
  · rw [ite_eq_right hdom]
    have hnotdom : ∀ q ∈ Y, ¬ (p.1 ≤ q.1 ∧ p.2 ≤ q.2) := by
      intro q hq hle
      apply hdom
      exact List.any_eq_true.mpr ⟨q, hq, decide_eq_true hle⟩
    let Yf := Y.filter (fun q => !decide (q.1 ≤ p.1 ∧ q.2 ≤ p.2))
    have hYf_sub : ∀ q ∈ Yf, q ∈ Y := fun q hq => (List.mem_filter.mp hq).1
    have hYf_ndom : ∀ q ∈ Yf, ¬ (q.1 ≤ p.1 ∧ q.2 ≤ p.2) := by
      intro q hq hle
      have hfl := (List.mem_filter.mp hq).2
      simp [hle] at hfl
    have hYf_pair : Yf.Pairwise (fun a b => a.1 < b.1 ∧ b.2 < a.2) := hY.2.filter _
    -- Prove `insertSorted p Yf` preserves `Pairwise`
    have hins_pair : ∀ (L : List (ℚ × ℚ)),
        L.Pairwise (fun a b => a.1 < b.1 ∧ b.2 < a.2) →
        (∀ q ∈ L, ¬ (p.1 ≤ q.1 ∧ p.2 ≤ q.2)) →
        (∀ q ∈ L, ¬ (q.1 ≤ p.1 ∧ q.2 ≤ p.2)) →
        (insertSorted p L).Pairwise (fun a b => a.1 < b.1 ∧ b.2 < a.2) := by
      intro L
      induction L with
      | nil => intro _ _ _; simp [insertSorted]
      | cons q rest ih =>
        intro hL h1 h2
        unfold insertSorted
        have hq1 := h1 q List.mem_cons_self
        have hq2 := h2 q List.mem_cons_self
        have hL' := List.pairwise_cons.mp hL
        split_ifs with hlt
        · -- `p.1 < q.1`, so `q.2 < p.2`!
          have hq2_lt : q.2 < p.2 := by
            by_contra hge; exact hq1 ⟨le_of_lt hlt, not_lt.mp hge⟩
          rw [List.pairwise_cons]
          refine ⟨?_, hL⟩
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hrest
          · exact ⟨hlt, hq2_lt⟩
          · have hqr := hL'.1 r hrest
            exact ⟨lt_trans hlt hqr.1, lt_trans hqr.2 hq2_lt⟩
        · -- `q.1 ≤ p.1`, so `q.1 < p.1` and `p.2 < q.2`!
          have hq_le : q.1 ≤ p.1 := not_lt.mp hlt
          have hp2_lt : p.2 < q.2 := by
            by_contra hge; exact hq2 ⟨hq_le, not_lt.mp hge⟩
          have hq1_lt : q.1 < p.1 := by
            apply lt_of_le_of_ne hq_le
            intro heq; exact hq1 ⟨heq.ge, le_of_lt hp2_lt⟩
          rw [List.pairwise_cons]
          refine ⟨?_, ih hL'.2 (fun r hr => h1 r (List.mem_cons_of_mem _ hr))
            (fun r hr => h2 r (List.mem_cons_of_mem _ hr))⟩
          intro r hr
          rcases mem_insertSorted.mp hr with rfl | hrest
          · exact ⟨hq1_lt, hp2_lt⟩
          · exact hL'.1 r hrest
    refine ⟨⟨?_, hins_pair Yf hYf_pair (fun q hq => hnotdom q (hYf_sub q hq)) hYf_ndom⟩, ?_, ?_, ?_⟩
    · intro q hq
      rcases mem_insertSorted.mp hq with rfl | hrest
      · exact hp
      · exact hY.1 q (hYf_sub q hrest)
    · intro q hq
      rcases mem_insertSorted.mp hq with rfl | hrest
      · exact Or.inl rfl
      · exact Or.inr (hYf_sub q hrest)
    · exact ⟨p, mem_insertSorted.mpr (Or.inl rfl), le_rfl, le_rfl⟩
    · intro r hr
      by_cases hrd : r.1 ≤ p.1 ∧ r.2 ≤ p.2
      · exact ⟨p, mem_insertSorted.mpr (Or.inl rfl), hrd⟩
      · refine ⟨r, mem_insertSorted.mpr (Or.inr ?_), le_rfl, le_rfl⟩
        exact List.mem_filter.mpr ⟨hr, by simp [hrd]⟩

/-- Layer-cake telescoping inequality for any staircase `Y` and any `x ≥ 0`. -/
def layerSum (x : ℚ) : List (ℚ × ℚ) → ℚ
  | [] => 0
  | [(_, B)] => if B ≤ x then B else 0
  | (_, B₁) :: (A₂, B₂) :: rest =>
      (if B₁ ≤ x then B₁ - B₂ else 0) + layerSum x ((A₂, B₂) :: rest)

lemma layerSum_le (x : ℚ) (hx : 0 ≤ x) : ∀ Y : List (ℚ × ℚ), ValidStair Y → layerSum x Y ≤ x := by
  intro Y
  induction Y with
  | nil => intro _; simp [layerSum, hx]
  | cons p rest ih =>
    intro hY
    rcases p with ⟨A₁, B₁⟩
    cases rest with
    | nil =>
      simp only [layerSum]
      split_ifs with h
      · exact h
      · exact hx
    | cons q r2 =>
      rcases q with ⟨A₂, B₂⟩
      have hpair := List.pairwise_cons.mp hY.2
      have hB2_lt_B1 : B₂ < B₁ := (hpair.1 (A₂, B₂) List.mem_cons_self).2
      have hrest_valid : ValidStair ((A₂, B₂) :: r2) :=
        ⟨fun z hz => hY.1 z (List.mem_cons_of_mem _ hz), hpair.2⟩
      simp only [layerSum]
      by_cases h1 : B₁ ≤ x
      · -- If `B₁ ≤ x`, then ALL subsequent `B_j ≤ B₁ ≤ x`, so `layerSum x ((A₂, B₂) :: r2) = B₂`!
        have hall : ∀ (L : List (ℚ × ℚ)), ValidStair L →
            (∀ z ∈ L, z.2 ≤ x) →
            match L with
            | [] => layerSum x L = 0
            | (_, B) :: _ => layerSum x L = B := by
          intro L
          induction L with
          | nil => intro _ _; rfl
          | cons a t iht =>
            intro hL hle
            rcases a with ⟨aa, bb⟩
            cases t with
            | nil =>
              simp only [layerSum, ite_eq_left (hle (aa, bb) List.mem_cons_self)]
            | cons c t2 =>
              rcases c with ⟨cc, dd⟩
              simp only [layerSum, ite_eq_left (hle (aa, bb) List.mem_cons_self)]
              have ht_valid : ValidStair ((cc, dd) :: t2) :=
                ⟨fun z hz => hL.1 z (List.mem_cons_of_mem _ hz), (List.pairwise_cons.mp hL.2).2⟩
              have hrec := iht ht_valid (fun z hz => hle z (List.mem_cons_of_mem _ hz))
              simp only at hrec
              rw [hrec]; ring
        have hle_rest : ∀ z ∈ (A₂, B₂) :: r2, z.2 ≤ x := by
          intro z hz
          have hz_lt : z.2 < B₁ := (hpair.1 z hz).2
          linarith
        have heq := hall ((A₂, B₂) :: r2) hrest_valid hle_rest
        simp only at heq
        rw [ite_eq_left h1, heq]; linarith
      · rw [ite_eq_right h1, zero_add]
        exact ih hrest_valid

lemma sum_layerSum_ge_stairArea {q : ℕ} (d : Fin q → ℚ) (hd : ∀ u, 0 < d u)
    (f : Fin q → ℚ) :
    ∀ (Y : List (ℚ × ℚ)), ValidStair Y →
      (∀ p ∈ Y, ∃ S : Finset (Fin q), (∑ u ∈ S, d u) = p.1 ∧ ∀ u ∈ S, p.2 ≤ f u) →
      stairArea Y ≤ ∑ u : Fin q, d u * layerSum (f u) Y := by
  intro Y
  induction Y with
  | nil => intro _ _; simp [stairArea, layerSum]
  | cons p rest ih =>
    intro hY hex
    rcases p with ⟨A₁, B₁⟩
    obtain ⟨S₁, hS1_sum, hS1_f⟩ := hex (A₁, B₁) List.mem_cons_self
    cases rest with
    | nil =>
      simp only [stairArea, layerSum]
      have hB1_pos : 0 < B₁ := (hY.1 (A₁, B₁) List.mem_cons_self).2
      calc A₁ * B₁ = (∑ u ∈ S₁, d u) * B₁ := by rw [hS1_sum]
        _ = ∑ u ∈ S₁, d u * B₁ := by rw [Finset.sum_mul]
        _ = ∑ u ∈ S₁, d u * (if B₁ ≤ f u then B₁ else 0) :=
            Finset.sum_congr rfl fun u hu => by rw [ite_eq_left (hS1_f u hu)]
        _ ≤ ∑ u : Fin q, d u * (if B₁ ≤ f u then B₁ else 0) :=
            Finset.sum_le_univ_sum_of_nonneg fun u => by
              split_ifs
              · exact mul_nonneg (le_of_lt (hd u)) (le_of_lt hB1_pos)
              · simp
    | cons q2 r2 =>
      rcases q2 with ⟨A₂, B₂⟩
      have hpair := List.pairwise_cons.mp hY.2
      have hB_diff : 0 ≤ B₁ - B₂ := le_of_lt (sub_pos.mpr (hpair.1 (A₂, B₂) List.mem_cons_self).2)
      have hrest_valid : ValidStair ((A₂, B₂) :: r2) :=
        ⟨fun z hz => hY.1 z (List.mem_cons_of_mem _ hz), hpair.2⟩
      have hrec := ih hrest_valid (fun z hz => hex z (List.mem_cons_of_mem _ hz))
      simp only [stairArea, layerSum, mul_add, Finset.sum_add_distrib]
      have hfirst : A₁ * (B₁ - B₂) ≤ ∑ u : Fin q, d u * (if B₁ ≤ f u then B₁ - B₂ else 0) := by
        calc A₁ * (B₁ - B₂) = (∑ u ∈ S₁, d u) * (B₁ - B₂) := by rw [hS1_sum]
          _ = ∑ u ∈ S₁, d u * (B₁ - B₂) := by rw [Finset.sum_mul]
          _ = ∑ u ∈ S₁, d u * (if B₁ ≤ f u then B₁ - B₂ else 0) :=
              Finset.sum_congr rfl fun u hu => by rw [ite_eq_left (hS1_f u hu)]
          _ ≤ ∑ u : Fin q, d u * (if B₁ ≤ f u then B₁ - B₂ else 0) :=
              Finset.sum_le_univ_sum_of_nonneg fun u => by
                split_ifs
                · exact mul_nonneg (le_of_lt (hd u)) hB_diff
                · simp
      linarith

/-- **Theorem 5 (Universal 0-1 Dual Collapse, direct rational proof of Steps 2–3 over `ℚ`).**
For any `q`, positive `d : Fin q → ℚ`, nonnegative `m : Fin q → ℚ` satisfying the
continuous rectangle-wide inequality `hrect`, any 0-1 matrix `E : Fin q → Fin q → Bool`,
and explicit sub-rectangles `A t × B t ⊆ E|_{{t..q-1}²}`:
`∑ t, m t * max 0 (d(A t) + d(B t) - s t) ≤ ∑ u, ∑ v, if E u v then d u * d v else 0`. -/
theorem dual_collapse_01 {q : ℕ} (d m : Fin q → ℚ)
    (hd : ∀ u, 0 < d u) (hm : ∀ t, 0 ≤ m t)
    (hrect : ∀ a b : ℚ, 0 ≤ a → 0 ≤ b →
      ∑ t : Fin q, m t * rectG (∑ u : Fin q, if t ≤ u then d u else 0) a b ≤ a * b)
    (E : Fin q → Fin q → Bool)
    (A B : Fin q → Finset (Fin q))
    (hA : ∀ t, ∀ u ∈ A t, t ≤ u) (hB : ∀ t, ∀ v ∈ B t, t ≤ v)
    (hsub : ∀ t, ∀ u ∈ A t, ∀ v ∈ B t, E u v = true) :
    ∑ t : Fin q, m t * max 0 ((∑ u ∈ A t, d u) + (∑ v ∈ B t, d v) -
        (∑ u : Fin q, if t ≤ u then d u else 0)) ≤
      ∑ u : Fin q, ∑ v : Fin q, if E u v then d u * d v else 0 := by
  let s : Fin q → ℚ := fun t => ∑ u : Fin q, if t ≤ u then d u else 0
  let a : Fin q → ℚ := fun t => ∑ u ∈ A t, d u
  let b : Fin q → ℚ := fun t => ∑ v ∈ B t, d v
  have hs_nn : ∀ t, 0 ≤ s t := fun t =>
    Finset.sum_nonneg fun u _ => by split_ifs <;> first | exact le_of_lt (hd u) | exact le_rfl
  have ha_le : ∀ t, a t ≤ s t := fun t => by
    calc ∑ u ∈ A t, d u = ∑ u ∈ A t, (if t ≤ u then d u else 0) :=
          Finset.sum_congr rfl fun u hu => by rw [ite_eq_left (hA t u hu)]
      _ ≤ ∑ u : Fin q, if t ≤ u then d u else 0 :=
          Finset.sum_le_univ_sum_of_nonneg fun u => by
            split_ifs <;> first | exact le_of_lt (hd u) | exact le_rfl
  have hb_le : ∀ t, b t ≤ s t := fun t => by
    calc ∑ v ∈ B t, d v = ∑ v ∈ B t, (if t ≤ v then d v else 0) :=
          Finset.sum_congr rfl fun v hv => by rw [ite_eq_left (hB t v hv)]
      _ ≤ ∑ v : Fin q, if t ≤ v then d v else 0 :=
          Finset.sum_le_univ_sum_of_nonneg fun v => by
            split_ifs <;> first | exact le_of_lt (hd v) | exact le_rfl
  -- Build Pareto staircase `Y` by folding `insertPareto` over all positive `(a t, b t)`!
  let posPts : List (ℚ × ℚ) :=
    ((List.finRange q).map fun t => (a t, b t)).filter fun p => decide (0 < p.1 ∧ 0 < p.2)
  have hfold : ∀ (L : List (ℚ × ℚ)), (∀ p ∈ L, 0 < p.1 ∧ 0 < p.2) →
      ∃ Y : List (ℚ × ℚ), ValidStair Y ∧ (∀ p ∈ Y, p ∈ L) ∧
        (∀ p ∈ L, ∃ r ∈ Y, p.1 ≤ r.1 ∧ p.2 ≤ r.2) := by
    intro L
    induction L with
    | nil =>
      intro _; exact ⟨[], ⟨by simp, by simp⟩, by simp, by simp⟩
    | cons p rest ih =>
      intro hpos
      obtain ⟨Y, hY, hsubY, hdomY⟩ := ih (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
      obtain ⟨hY', hsub', hpdom', hYdom'⟩ :=
        validStair_insertPareto (hpos p List.mem_cons_self) hY
      refine ⟨insertPareto p Y, hY', ?_, ?_⟩
      · intro r hr
        rcases hsub' r hr with rfl | hmemY
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsubY r hmemY)
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hrest
        · exact hpdom'
        · obtain ⟨y, hy, h1, h2⟩ := hdomY r hrest
          obtain ⟨y', hy', h3, h4⟩ := hYdom' y hy
          exact ⟨y', hy', le_trans h1 h3, le_trans h2 h4⟩
  obtain ⟨Y, hY_valid, hY_sub, hY_dom⟩ :=
    hfold posPts (fun p hp => of_decide_eq_true (List.mem_filter.mp hp).2)
  -- Step 2a: Bound each layer `max 0 (a t + b t - s t) ≤ stairMaxG (s t) Y`
  have hlayer_le : ∀ t : Fin q, max 0 (a t + b t - s t) ≤ stairMaxG (s t) Y := by
    intro t
    rw [← rectG_eq_of_le (ha_le t) (hb_le t)]
    have ha_nn : 0 ≤ a t := Finset.sum_nonneg fun u _ => le_of_lt (hd u)
    have hb_nn : 0 ≤ b t := Finset.sum_nonneg fun v _ => le_of_lt (hd v)
    by_cases hpos : 0 < a t ∧ 0 < b t
    · have hmem : (a t, b t) ∈ posPts := by
        refine List.mem_filter.mpr
          ⟨List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩, decide_eq_true hpos⟩
      obtain ⟨r, hr, h1, h2⟩ := hY_dom (a t, b t) hmem
      exact le_trans (rectG_mono h1 h2) (rectG_le_stairMaxG hr)
    · have h0 : a t = 0 ∨ b t = 0 := by
        by_contra hne; push Not at hne
        exact hpos ⟨lt_of_le_of_ne ha_nn (Ne.symm hne.1), lt_of_le_of_ne hb_nn (Ne.symm hne.2)⟩
      rcases h0 with ha0 | hb0
      · rw [ha0, rectG_zero_left (hs_nn t)]; exact stairMaxG_nonneg _ _
      · rw [hb0, rectG_zero_right (hs_nn t)]; exact stairMaxG_nonneg _ _
  -- Step 2b: Bound `stairArea Y ≤ Area(E)` via `layerSum` on `f u`
  let f : Fin q → ℚ := fun u =>
    ∑ v : Fin q, if (∃ t : Fin q, u ∈ A t ∧ v ∈ B t) then d v else 0
  have hf_nn : ∀ u, 0 ≤ f u := fun u =>
    Finset.sum_nonneg fun v _ => by split_ifs <;> first | exact le_of_lt (hd v) | exact le_rfl
  have hY_wit : ∀ p ∈ Y, ∃ S : Finset (Fin q), (∑ u ∈ S, d u) = p.1 ∧ ∀ u ∈ S, p.2 ≤ f u := by
    intro p hp
    have hmem := (List.mem_filter.mp (hY_sub p hp)).1
    rcases List.mem_map.mp hmem with ⟨t, _, rfl⟩
    refine ⟨A t, rfl, fun u hu => ?_⟩
    dsimp [f, b]
    calc ∑ v ∈ B t, d v
        = ∑ v ∈ B t, if (∃ t' : Fin q, u ∈ A t' ∧ v ∈ B t') then d v else 0 :=
          Finset.sum_congr rfl fun v hv => by rw [ite_eq_left ⟨t, hu, hv⟩]
      _ ≤ ∑ v : Fin q, if (∃ t' : Fin q, u ∈ A t' ∧ v ∈ B t') then d v else 0 :=
          Finset.sum_le_univ_sum_of_nonneg fun v => by
            split_ifs <;> first | exact le_of_lt (hd v) | exact le_rfl
  have hArea_le : stairArea Y ≤ ∑ u : Fin q, ∑ v : Fin q, if E u v then d u * d v else 0 := by
    calc stairArea Y
        ≤ ∑ u : Fin q, d u * layerSum (f u) Y := sum_layerSum_ge_stairArea d hd f Y hY_valid hY_wit
      _ ≤ ∑ u : Fin q, d u * f u :=
          Finset.sum_le_sum fun u _ =>
            mul_le_mul_of_nonneg_left (layerSum_le (f u) (hf_nn u) Y hY_valid) (le_of_lt (hd u))
      _ = ∑ u : Fin q, ∑ v : Fin q, if (∃ t : Fin q, u ∈ A t ∧ v ∈ B t) then d u * d v else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          dsimp [f]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      _ ≤ ∑ u : Fin q, ∑ v : Fin q, if E u v then d u * d v else 0 := by
          refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
          split_ifs with h1 h2
          · exact le_rfl
          · rcases h1 with ⟨t, hu, hv⟩; exact absurd (hsub t u hu v hv) h2
          · exact mul_nonneg (le_of_lt (hd u)) (le_of_lt (hd v))
          · exact le_rfl
  -- Combine Step 2 and Step 3!
  calc ∑ t : Fin q, m t * max 0 (a t + b t - s t)
      ≤ ∑ t : Fin q, m t * stairMaxG (s t) Y :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hlayer_le t) (hm t)
    _ ≤ stairArea Y := stair_corner_elim s m hm hrect Y.length Y rfl hY_valid
    _ ≤ ∑ u : Fin q, ∑ v : Fin q, if E u v then d u * d v else 0 := hArea_le

/-! ### Corollary 5A: Purely Analytic 12-Line Proof of the Wide Partition Conjecture for `q = 3` -/

private def pick3 {α : Type*} (x0 x1 x2 : α) : Fin 3 → α
  | ⟨0, _⟩ => x0
  | ⟨1, _⟩ => x1
  | ⟨2, _⟩ => x2

private lemma q3_apply_T5 (dq mq : Fin 3 → ℚ) (hdq : ∀ u, 0 < dq u) (hmq : ∀ t, 0 ≤ mq t)
    (hrect_q : ∀ a b : ℚ, 0 ≤ a → 0 ≤ b →
      ∑ t : Fin 3, mq t * rectG (∑ u : Fin 3, if t ≤ u then dq u else 0) a b ≤ a * b)
    (E : Fin 3 → Fin 3 → Bool) (A0 A1 A2 B0 B1 B2 : Finset (Fin 3))
    (hA1 : ∀ u ∈ A1, (1 : Fin 3) ≤ u) (hA2 : ∀ u ∈ A2, (2 : Fin 3) ≤ u)
    (hB1 : ∀ v ∈ B1, (1 : Fin 3) ≤ v) (hB2 : ∀ v ∈ B2, (2 : Fin 3) ≤ v)
    (hsub0 : ∀ u ∈ A0, ∀ v ∈ B0, E u v = true)
    (hsub1 : ∀ u ∈ A1, ∀ v ∈ B1, E u v = true)
    (hsub2 : ∀ u ∈ A2, ∀ v ∈ B2, E u v = true) :
    mq 0 * ((∑ u ∈ A0, dq u) + (∑ v ∈ B0, dq v) - (dq 0 + dq 1 + dq 2)) +
    mq 1 * ((∑ u ∈ A1, dq u) + (∑ v ∈ B1, dq v) - (dq 1 + dq 2)) +
    mq 2 * ((∑ u ∈ A2, dq u) + (∑ v ∈ B2, dq v) - dq 2) ≤
      ∑ u : Fin 3, ∑ v : Fin 3, if E u v then dq u * dq v else 0 := by
  have h := dual_collapse_01 dq mq hdq hmq hrect_q E (pick3 A0 A1 A2) (pick3 B0 B1 B2)
    (fun t u hu => match t with
      | ⟨0, _⟩ => Fin.zero_le u
      | ⟨1, _⟩ => hA1 u hu
      | ⟨2, _⟩ => hA2 u hu)
    (fun t v hv => match t with
      | ⟨0, _⟩ => Fin.zero_le v
      | ⟨1, _⟩ => hB1 v hv
      | ⟨2, _⟩ => hB2 v hv)
    (fun t u hu v hv => match t with
      | ⟨0, _⟩ => hsub0 u hu v hv
      | ⟨1, _⟩ => hsub1 u hu v hv
      | ⟨2, _⟩ => hsub2 u hu v hv)
  rw [Fin.sum_univ_three] at h
  change
    mq 0 * max 0 ((∑ u ∈ A0, dq u) + (∑ v ∈ B0, dq v) -
      ∑ u : Fin 3, if (0 : Fin 3) ≤ u then dq u else 0) +
    mq 1 * max 0 ((∑ u ∈ A1, dq u) + (∑ v ∈ B1, dq v) -
      ∑ u : Fin 3, if (1 : Fin 3) ≤ u then dq u else 0) +
    mq 2 * max 0 ((∑ u ∈ A2, dq u) + (∑ v ∈ B2, dq v) -
      ∑ u : Fin 3, if (2 : Fin 3) ≤ u then dq u else 0) ≤ _ at h
  have hs0' : (∑ u : Fin 3, if (0 : Fin 3) ≤ u then dq u else 0) = dq 0 + dq 1 + dq 2 := by
    simp [Fin.sum_univ_three]
  have hs1' : (∑ u : Fin 3, if (1 : Fin 3) ≤ u then dq u else 0) = dq 1 + dq 2 := by
    simp [Fin.sum_univ_three]
  have hs2' : (∑ u : Fin 3, if (2 : Fin 3) ≤ u then dq u else 0) = dq 2 := by
    simp [Fin.sum_univ_three]
  rw [hs0', hs1', hs2'] at h
  have h0 := mul_le_mul_of_nonneg_left
    (le_max_right (0 : ℚ) ((∑ u ∈ A0, dq u) + (∑ v ∈ B0, dq v) - (dq 0 + dq 1 + dq 2))) (hmq 0)
  have h1 := mul_le_mul_of_nonneg_left
    (le_max_right (0 : ℚ) ((∑ u ∈ A1, dq u) + (∑ v ∈ B1, dq v) - (dq 1 + dq 2))) (hmq 1)
  have h2 := mul_le_mul_of_nonneg_left
    (le_max_right (0 : ℚ) ((∑ u ∈ A2, dq u) + (∑ v ∈ B2, dq v) - dq 2)) (hmq 2)
  linarith only [h, h0, h1, h2]

private lemma fin3_sum_subset (A : Finset (Fin 3)) (f : Fin 3 → ℚ) :
    ∑ u ∈ A, f u = (if (0 : Fin 3) ∈ A then f 0 else 0) +
      (if (1 : Fin 3) ∈ A then f 1 else 0) + (if (2 : Fin 3) ∈ A then f 2 else 0) := by
  have h : A = Finset.univ.filter (fun u : Fin 3 => u ∈ A) := by ext u; simp
  conv_lhs => rw [h]
  rw [Finset.sum_filter, Fin.sum_univ_three]

private lemma q3_gale_X0_Q (dq mq : Fin 3 → ℚ) (hdq : ∀ u, 0 < dq u) (hmq : ∀ t, 0 ≤ mq t)
    (hrect_q : ∀ a b : ℚ, 0 ≤ a → 0 ≤ b →
      ∑ t : Fin 3, mq t * rectG (∑ u : Fin 3, if t ≤ u then dq u else 0) a b ≤ a * b)
    (hm0_q : mq 0 ≤ dq 0 + dq 1 + dq 2)
    (zq : ℚ)
    (hz_cases : zq = 0 ∨ zq = mq 1 * (dq 2 - dq 1) ∨ zq = mq 1 * dq 2 - dq 1 * dq 2)
    (hz_ge_d12 : mq 1 * dq 2 - dq 1 * dq 2 ≤ zq)
    (A B : Finset (Fin 3)) :
    ((if (1 : Fin 3) ∈ A ∧ (1 : Fin 3) ∈ B then mq 1 * (dq 1 - dq 2) + zq else 0) +
     (if (1 : Fin 3) ∈ A ∧ (2 : Fin 3) ∈ B then mq 1 * dq 2 - zq else 0) +
     (if (2 : Fin 3) ∈ A ∧ (1 : Fin 3) ∈ B then mq 1 * dq 2 - zq else 0) +
     (if (2 : Fin 3) ∈ A ∧ (2 : Fin 3) ∈ B then zq + mq 2 * dq 2 else 0)) +
    mq 0 * ((∑ u ∈ A, dq u) + (∑ v ∈ B, dq v) - (dq 0 + dq 1 + dq 2)) ≤
      ∑ u ∈ A, ∑ v ∈ B, dq u * dq v := by
  let E0 : Fin 3 → Fin 3 → Bool := fun u v => decide (u ∈ A ∧ v ∈ B)
  have hE0_area : (∑ u : Fin 3, ∑ v : Fin 3, if E0 u v then dq u * dq v else 0) =
      ∑ u ∈ A, ∑ v ∈ B, dq u * dq v := by
    have h1 : ∀ u : Fin 3, (∑ v : Fin 3, if E0 u v then dq u * dq v else 0) =
        if u ∈ A then ∑ v ∈ B, dq u * dq v else 0 := by
      intro u
      by_cases hu : u ∈ A
      · rw [ite_eq_left hu]
        have : ∀ v : Fin 3,
            (if E0 u v then dq u * dq v else 0) = if v ∈ B then dq u * dq v else 0 :=
          fun v => by simp [E0, hu]
        simp_rw [this, ← Finset.sum_filter]; congr 1; ext v; simp
      · rw [ite_eq_right hu]
        exact Finset.sum_eq_zero fun v _ => by simp [E0, hu]
    simp_rw [h1, ← Finset.sum_filter]; congr 1; ext u; simp
  let A1 := A.filter (fun u : Fin 3 => 1 ≤ u)
  let B1 := B.filter (fun v : Fin 3 => 1 ≤ v)
  let A2 := A.filter (fun u : Fin 3 => 2 ≤ u)
  let B2 := B.filter (fun v : Fin 3 => 2 ≤ v)
  have hA1_ge : ∀ u ∈ A1, (1 : Fin 3) ≤ u := fun _ hu => (Finset.mem_filter.mp hu).2
  have hB1_ge : ∀ v ∈ B1, (1 : Fin 3) ≤ v := fun _ hv => (Finset.mem_filter.mp hv).2
  have hA2_ge : ∀ u ∈ A2, (2 : Fin 3) ≤ u := fun _ hu => (Finset.mem_filter.mp hu).2
  have hB2_ge : ∀ v ∈ B2, (2 : Fin 3) ≤ v := fun _ hv => (Finset.mem_filter.mp hv).2
  have hA1_sum : ∑ u ∈ A1, dq u =
      (if (1 : Fin 3) ∈ A then dq 1 else 0) + (if (2 : Fin 3) ∈ A then dq 2 else 0) := by
    rw [fin3_sum_subset]; simp [A1]
  have hB1_sum : ∑ v ∈ B1, dq v =
      (if (1 : Fin 3) ∈ B then dq 1 else 0) + (if (2 : Fin 3) ∈ B then dq 2 else 0) := by
    rw [fin3_sum_subset]; simp [B1]
  have hA2_sum : ∑ u ∈ A2, dq u = if (2 : Fin 3) ∈ A then dq 2 else 0 := by
    rw [fin3_sum_subset]; simp [A2]
  have hB2_sum : ∑ v ∈ B2, dq v = if (2 : Fin 3) ∈ B then dq 2 else 0 := by
    rw [fin3_sum_subset]; simp [B2]
  have h12s : ∑ v ∈ ({1, 2} : Finset (Fin 3)), dq v = dq 1 + dq 2 := Finset.sum_pair (by decide)
  have hT5_0 : mq 0 * ((∑ u ∈ A, dq u) + (∑ v ∈ B, dq v) - (dq 0 + dq 1 + dq 2)) ≤
      ∑ u ∈ A, ∑ v ∈ B, dq u * dq v := by
    have h := q3_apply_T5 dq mq hdq hmq hrect_q E0 A ∅ ∅ B {1, 2} {2}
      (by simp) (by simp) (by intro v hv; fin_cases v <;> simp_all) (by simp)
      (fun u hu v hv => by simp [E0, hu, hv]) (by simp) (by simp)
    rw [hE0_area] at h
    simpa only [Finset.sum_empty, Finset.sum_singleton, h12s, zero_add, sub_self, mul_zero,
      add_zero] using h
  have hT5_01 : mq 0 * ((∑ u ∈ A, dq u) + (∑ v ∈ B, dq v) - (dq 0 + dq 1 + dq 2)) +
      mq 1 * ((if (1 : Fin 3) ∈ A then dq 1 else 0) + (if (2 : Fin 3) ∈ A then dq 2 else 0) +
        ((if (1 : Fin 3) ∈ B then dq 1 else 0) + (if (2 : Fin 3) ∈ B then dq 2 else 0)) -
        (dq 1 + dq 2)) ≤
      ∑ u ∈ A, ∑ v ∈ B, dq u * dq v := by
    have h := q3_apply_T5 dq mq hdq hmq hrect_q E0 A A1 ∅ B B1 {2}
      hA1_ge (by simp) hB1_ge (by simp)
      (fun u hu v hv => by simp [E0, hu, hv])
      (fun u hu v hv => by simp [E0, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hv).1])
      (by simp)
    rw [hE0_area, hA1_sum, hB1_sum] at h
    simp only [Finset.sum_empty, Finset.sum_singleton, zero_add, sub_self, mul_zero, add_zero] at h
    exact h
  have hT5_012 : mq 0 * ((∑ u ∈ A, dq u) + (∑ v ∈ B, dq v) - (dq 0 + dq 1 + dq 2)) +
      mq 1 * ((if (1 : Fin 3) ∈ A then dq 1 else 0) + (if (2 : Fin 3) ∈ A then dq 2 else 0) +
        ((if (1 : Fin 3) ∈ B then dq 1 else 0) + (if (2 : Fin 3) ∈ B then dq 2 else 0)) -
        (dq 1 + dq 2)) +
      mq 2 * ((if (2 : Fin 3) ∈ A then dq 2 else 0) +
        (if (2 : Fin 3) ∈ B then dq 2 else 0) - dq 2) ≤
        ∑ u ∈ A, ∑ v ∈ B, dq u * dq v := by
    have h := q3_apply_T5 dq mq hdq hmq hrect_q E0 A A1 A2 B B1 B2
      hA1_ge hA2_ge hB1_ge hB2_ge
      (fun u hu v hv => by simp [E0, hu, hv])
      (fun u hu v hv => by simp [E0, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hv).1])
      (fun u hu v hv => by simp [E0, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hv).1])
    rwa [hE0_area, hA1_sum, hB1_sum, hA2_sum, hB2_sum] at h
  let E1 : Fin 3 → Fin 3 → Bool := fun u v => E0 u v || decide (u = 1 ∧ v = 2)
  have hE1_area_disj : ¬ ((1 : Fin 3) ∈ A ∧ (2 : Fin 3) ∈ B) →
      (∑ u : Fin 3, ∑ v : Fin 3, if E1 u v then dq u * dq v else 0) =
      (∑ u ∈ A, ∑ v ∈ B, dq u * dq v) + dq 1 * dq 2 := by
    intro hdisj
    rw [← hE0_area]
    have hterm : ∀ u v : Fin 3, (if E1 u v then dq u * dq v else 0) =
        (if E0 u v then dq u * dq v else 0) + (if u = 1 ∧ v = 2 then dq u * dq v else 0) := by
      intro u v
      by_cases h12 : u = 1 ∧ v = 2
      · rcases h12 with ⟨rfl, rfl⟩
        have hE0_f : E0 1 2 = false := decide_eq_false hdisj
        simp [E1, hE0_f]
      · simp [E1, h12]
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    rw [Fin.sum_univ_three]
    simp
  by_cases h1A : (1 : Fin 3) ∈ A <;> by_cases h2A : (2 : Fin 3) ∈ A <;>
    by_cases h1B : (1 : Fin 3) ∈ B <;> by_cases h2B : (2 : Fin 3) ∈ B
  · simp only [h1A, h2A, h1B, h2B, and_self, ↓reduceIte] at hT5_012 ⊢; linarith only [hT5_012]
  · simp only [h1A, h2A, h1B, h2B, and_self, and_false, ↓reduceIte, add_zero] at hT5_01 ⊢
    linarith only [hT5_01]
  · simp only [h1A, h2A, h1B, h2B, and_self, and_false, ↓reduceIte, add_zero, zero_add] at hT5_012 ⊢
    linarith only [hT5_012]
  · simp only [h1A, h2A, h1B, h2B, and_false, ↓reduceIte, add_zero, zero_add]; exact hT5_0
  · simp only [h1A, h2A, h1B, h2B, and_self, false_and, ↓reduceIte, add_zero] at hT5_01 ⊢
    linarith only [hT5_01]
  · -- T F T F
    simp only [h1A, h2A, h1B, h2B, and_self, and_false, false_and, ↓reduceIte, add_zero] at hT5_01 ⊢
    have hT5_e1 := q3_apply_T5 dq mq hdq hmq hrect_q E1 A {1} ∅ B {1, 2} {2}
      (by simp) (by simp)
      (by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> decide)
      (by simp)
      (fun u hu v hv => by simp [E1, E0, hu, hv])
      (fun u hu v hv => by
        simp only [Finset.mem_singleton, Finset.mem_insert] at hu hv
        subst hu; rcases hv with rfl | rfl <;> simp [E1, E0, h1A, h1B])
      (by simp)
    rw [hE1_area_disj (by simp [h2B])] at hT5_e1
    simp only [Finset.sum_empty, Finset.sum_singleton, h12s, zero_add, sub_self, mul_zero,
      add_zero] at hT5_e1
    rcases hz_cases with rfl | rfl | rfl
    · linarith only [hT5_01]
    · linarith only [hT5_0]
    · linarith only [hT5_e1]
  · -- T F F T
    simp only [h1A, h2A, h1B, h2B, and_self, and_false, false_and, ↓reduceIte, add_zero, zero_add]
    have hA_sum : ∑ u ∈ A, dq u = (if (0 : Fin 3) ∈ A then dq 0 else 0) + dq 1 := by
      rw [fin3_sum_subset]; simp [h1A, h2A]
    have hB_sum : ∑ v ∈ B, dq v = (if (0 : Fin 3) ∈ B then dq 0 else 0) + dq 2 := by
      rw [fin3_sum_subset]; simp [h1B, h2B]
    have hAB_sum : ∑ u ∈ A, ∑ v ∈ B, dq u * dq v = (∑ u ∈ A, dq u) * (∑ v ∈ B, dq v) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
    rw [hAB_sum, hA_sum, hB_sum]
    by_cases h0A : (0 : Fin 3) ∈ A <;> by_cases h0B : (0 : Fin 3) ∈ B <;>
      simp only [h0A, h0B, ↓reduceIte, zero_add] <;>
      nlinarith only [hdq 0, hdq 1, hdq 2, hmq 0, hm0_q, hz_ge_d12]
  · simp only [h1A, h2A, h1B, h2B, and_false, ↓reduceIte, add_zero, zero_add]; exact hT5_0
  · simp only [h1A, h2A, h1B, h2B, and_self, false_and, ↓reduceIte, add_zero, zero_add] at hT5_012 ⊢
    linarith only [hT5_012]
  · -- F T T F
    simp only [h1A, h2A, h1B, h2B, and_self, and_false, false_and, ↓reduceIte, add_zero, zero_add]
    have hA_sum : ∑ u ∈ A, dq u = (if (0 : Fin 3) ∈ A then dq 0 else 0) + dq 2 := by
      rw [fin3_sum_subset]; simp [h1A, h2A]
    have hB_sum : ∑ v ∈ B, dq v = (if (0 : Fin 3) ∈ B then dq 0 else 0) + dq 1 := by
      rw [fin3_sum_subset]; simp [h1B, h2B]
    have hAB_sum : ∑ u ∈ A, ∑ v ∈ B, dq u * dq v = (∑ u ∈ A, dq u) * (∑ v ∈ B, dq v) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
    rw [hAB_sum, hA_sum, hB_sum]
    by_cases h0A : (0 : Fin 3) ∈ A <;> by_cases h0B : (0 : Fin 3) ∈ B <;>
      simp only [h0A, h0B, ↓reduceIte, zero_add] <;>
      nlinarith only [hdq 0, hdq 1, hdq 2, hmq 0, hm0_q, hz_ge_d12]
  · -- F T F T
    simp only [h1A, h2A, h1B, h2B, and_self, and_false, false_and, ↓reduceIte, add_zero,
      zero_add] at hT5_012 ⊢
    have hT5_02 := q3_apply_T5 dq mq hdq hmq hrect_q E0 A ∅ {2} B {1, 2} {2}
      (by simp) (by simp)
      (by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> decide)
      (by simp)
      (fun u hu v hv => by simp [E0, hu, hv]) (by simp)
      (fun u hu v hv => by
        simp only [Finset.mem_singleton] at hu hv; subst hu; subst hv; simp [E0, h2A, h2B])
    rw [hE0_area] at hT5_02
    simp only [Finset.sum_empty, Finset.sum_singleton, h12s, zero_add, sub_self, mul_zero,
      add_zero] at hT5_02
    have hT5_e1 := q3_apply_T5 dq mq hdq hmq hrect_q E1 A {1, 2} {2} B {2} {2}
      (by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> decide)
      (by simp) (by simp) (by simp)
      (fun u hu v hv => by simp [E1, E0, hu, hv])
      (fun u hu v hv => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        subst hv; rcases hu with rfl | rfl <;> simp [E1, E0, h2A, h2B])
      (fun u hu v hv => by
        simp only [Finset.mem_singleton] at hu hv; subst hu; subst hv; simp [E1, E0, h2A, h2B])
    rw [hE1_area_disj (by simp [h1A])] at hT5_e1
    simp only [Finset.sum_singleton, h12s] at hT5_e1
    rcases hz_cases with rfl | rfl | rfl
    · linarith only [hT5_02]
    · linarith only [hT5_012]
    · linarith only [hT5_e1]
  · simp only [h1A, h2A, h1B, h2B, and_false, ↓reduceIte, add_zero, zero_add]; exact hT5_0
  · simp only [h1A, h2A, h1B, h2B, false_and, ↓reduceIte, add_zero, zero_add]; exact hT5_0
  · simp only [h1A, h2A, h1B, h2B, false_and, ↓reduceIte, add_zero, zero_add]; exact hT5_0
  · simp only [h1A, h2A, h1B, h2B, false_and, ↓reduceIte, add_zero, zero_add]; exact hT5_0
  · simp only [h1A, h2A, h1B, h2B, false_and, ↓reduceIte, add_zero, zero_add]; exact hT5_0

private lemma q3_analytic_assemble (d m : Fin 3 → ℕ) (hd : ∀ u, 0 < d u)
    (hrect_q : ∀ a b : ℚ, 0 ≤ a → 0 ≤ b →
      ∑ t : Fin 3, (m t : ℚ) * rectG (∑ u : Fin 3, if t ≤ u then (d u : ℚ) else 0) a b ≤ a * b)
    (hm0_le : (m 0 : ℤ) ≤ (d 0 : ℤ) + d 1 + d 2)
    (z : ℤ)
    (hz_def : z = max (max 0 ((m 1 : ℤ) * ((d 2 : ℤ) - d 1)))
      ((m 1 : ℤ) * d 2 - (d 1 : ℤ) * d 2))
    (hz_ge0 : 0 ≤ z) (hz_ge_diff : (m 1 : ℤ) * ((d 2 : ℤ) - d 1) ≤ z)
    (hz_ge_d12 : (m 1 : ℤ) * d 2 - (d 1 : ℤ) * d 2 ≤ z)
    (hz_le_m1d2 : z ≤ (m 1 : ℤ) * d 2)
    (hz_le_22 : z ≤ (d 2 : ℤ) * d 2 - (m 2 : ℤ) * d 2)
    (hz_le_11 : z ≤ (d 1 : ℤ) * d 1 - (m 1 : ℤ) * ((d 1 : ℤ) - d 2)) :
    IsLatin (blockYoungDiagram d m) := by
  let dq : Fin 3 → ℚ := fun u => (d u : ℚ)
  let mq : Fin 3 → ℚ := fun t => (m t : ℚ)
  have hdq : ∀ u, 0 < dq u := fun u => Nat.cast_pos.mpr (hd u)
  have hmq : ∀ t, 0 ≤ mq t := fun t => Nat.cast_nonneg (m t)
  let X2Z : Fin 3 → Fin 3 → ℤ := fun u v =>
    match u.val, v.val with | 2, 2 => (m 2 : ℤ) * d 2 | _, _ => 0
  let X1Z : Fin 3 → Fin 3 → ℤ := fun u v =>
    match u.val, v.val with
    | 2, 2 => z
    | 1, 2 => (m 1 : ℤ) * d 2 - z
    | 2, 1 => (m 1 : ℤ) * d 2 - z
    | 1, 1 => (m 1 : ℤ) * ((d 1 : ℤ) - d 2) + z
    | _, _ => 0
  let S1Z : Fin 3 → Fin 3 → ℤ := fun u v => X1Z u v + X2Z u v
  have hX2_nn : ∀ u v, 0 ≤ X2Z u v := by
    intro u v
    fin_cases u <;> fin_cases v <;>
      first | exact le_rfl | (change 0 ≤ (m 2 : ℤ) * d 2; positivity)
  have hX1_nn : ∀ u v, 0 ≤ X1Z u v := by
    intro u v
    fin_cases u <;> fin_cases v
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · change 0 ≤ (m 1 : ℤ) * ((d 1 : ℤ) - d 2) + z; linarith only [hz_ge_diff]
    · change 0 ≤ (m 1 : ℤ) * d 2 - z; linarith only [hz_le_m1d2]
    · exact le_rfl
    · change 0 ≤ (m 1 : ℤ) * d 2 - z; linarith only [hz_le_m1d2]
    · exact hz_ge0
  have hS1_le : ∀ u v, S1Z u v ≤ (d u : ℤ) * d v := by
    intro u v
    fin_cases u <;> fin_cases v
    · change (0 : ℤ) + 0 ≤ (d 0 : ℤ) * d 0; positivity
    · change (0 : ℤ) + 0 ≤ (d 0 : ℤ) * d 1; positivity
    · change (0 : ℤ) + 0 ≤ (d 0 : ℤ) * d 2; positivity
    · change (0 : ℤ) + 0 ≤ (d 1 : ℤ) * d 0; positivity
    · change (m 1 : ℤ) * ((d 1 : ℤ) - d 2) + z + 0 ≤ (d 1 : ℤ) * d 1; linarith only [hz_le_11]
    · change (m 1 : ℤ) * d 2 - z + 0 ≤ (d 1 : ℤ) * d 2; linarith only [hz_ge_d12]
    · change (0 : ℤ) + 0 ≤ (d 2 : ℤ) * d 0; positivity
    · change (m 1 : ℤ) * d 2 - z + 0 ≤ (d 2 : ℤ) * d 1; nlinarith only [hz_ge_d12]
    · change z + (m 2 : ℤ) * d 2 ≤ (d 2 : ℤ) * d 2; linarith only [hz_le_22]
  let a0 : Fin 3 → ℕ := fun u => m 0 * d u
  let c0 : Fin 3 → Fin 3 → ℕ := fun u v => ((d u : ℤ) * d v - S1Z u v).toNat
  have hc0_cast : ∀ u v, (c0 u v : ℤ) = (d u : ℤ) * d v - S1Z u v :=
    fun u v => Int.toNat_of_nonneg (by linarith [hS1_le u v])
  have hgale_X0 : ∀ (A B : Finset (Fin 3)),
      ∑ u ∈ A, a0 u ≤ (∑ u ∈ A, ∑ v ∈ B, c0 u v) + ∑ v ∈ Bᶜ, a0 v := by
    intro A B
    suffices hZ : (∑ u ∈ A, ∑ v ∈ B, S1Z u v) ≤
        (∑ u ∈ A, ∑ v ∈ B, (d u : ℤ) * d v) +
        (m 0 : ℤ) * (∑ v ∈ Bᶜ, (d v : ℤ)) - (m 0 : ℤ) * (∑ u ∈ A, (d u : ℤ)) by
      zify
      simp_rw [hc0_cast, Finset.sum_sub_distrib]
      have hA_a0 : (∑ u ∈ A, (a0 u : ℤ)) = (m 0 : ℤ) * ∑ u ∈ A, (d u : ℤ) := by
        simp only [a0, Nat.cast_mul, ← Finset.mul_sum]
      have hBc_a0 : (∑ v ∈ Bᶜ, (a0 v : ℤ)) = (m 0 : ℤ) * ∑ v ∈ Bᶜ, (d v : ℤ) := by
        simp only [a0, Nat.cast_mul, ← Finset.mul_sum]
      rw [hA_a0, hBc_a0]
      linarith
    suffices hQ : (∑ u ∈ A, ∑ v ∈ B, (S1Z u v : ℚ)) +
        mq 0 * ((∑ u ∈ A, dq u) + (∑ v ∈ B, dq v) - (dq 0 + dq 1 + dq 2)) ≤
        ∑ u ∈ A, ∑ v ∈ B, dq u * dq v by
      have hBc : (∑ v ∈ Bᶜ, dq v) = (dq 0 + dq 1 + dq 2) - ∑ v ∈ B, dq v := by
        have := Finset.sum_add_sum_compl B dq
        simp only [Fin.sum_univ_three] at this; linarith
      have hQ' : (∑ u ∈ A, ∑ v ∈ B, (S1Z u v : ℚ)) ≤
          (∑ u ∈ A, ∑ v ∈ B, dq u * dq v) + mq 0 * (∑ v ∈ Bᶜ, dq v) -
          mq 0 * (∑ u ∈ A, dq u) := by
        rw [hBc]; linarith
      dsimp [mq, dq] at hQ'
      exact_mod_cast hQ'
    have hS1_expand : (∑ u ∈ A, ∑ v ∈ B, (S1Z u v : ℚ)) =
        (if (1 : Fin 3) ∈ A ∧ (1 : Fin 3) ∈ B then mq 1 * (dq 1 - dq 2) + (z : ℚ) else 0) +
        (if (1 : Fin 3) ∈ A ∧ (2 : Fin 3) ∈ B then mq 1 * dq 2 - (z : ℚ) else 0) +
        (if (2 : Fin 3) ∈ A ∧ (1 : Fin 3) ∈ B then mq 1 * dq 2 - (z : ℚ) else 0) +
        (if (2 : Fin 3) ∈ A ∧ (2 : Fin 3) ∈ B then (z : ℚ) + mq 2 * dq 2 else 0) := by
      have hite_and : ∀ (P Q : Prop) [Decidable P] [Decidable Q] (x : ℚ),
          (if P then (if Q then x else 0) else 0) = if P ∧ Q then x else 0 := by
        intro P Q _ _ x; by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
      have hite_add : ∀ (P : Prop) [Decidable P] (x y : ℚ),
          (if P then x + y else 0) = (if P then x else 0) + (if P then y else 0) := by
        intro P _ x y; by_cases hP : P <;> simp [hP]
      rw [fin3_sum_subset A]
      simp_rw [fin3_sum_subset B]
      have hs00 : (S1Z 0 0 : ℚ) = 0 := by dsimp [S1Z, X1Z, X2Z]; norm_num
      have hs01 : (S1Z 0 1 : ℚ) = 0 := by dsimp [S1Z, X1Z, X2Z]; norm_num
      have hs02 : (S1Z 0 2 : ℚ) = 0 := by dsimp [S1Z, X1Z, X2Z]; norm_num
      have hs10 : (S1Z 1 0 : ℚ) = 0 := by dsimp [S1Z, X1Z, X2Z]; norm_num
      have hs20 : (S1Z 2 0 : ℚ) = 0 := by dsimp [S1Z, X1Z, X2Z]; norm_num
      have hs11 : (S1Z 1 1 : ℚ) = mq 1 * (dq 1 - dq 2) + (z : ℚ) := by
        dsimp [S1Z, X1Z, X2Z, mq, dq]; push_cast; ring
      have hs12 : (S1Z 1 2 : ℚ) = mq 1 * dq 2 - (z : ℚ) := by
        dsimp [S1Z, X1Z, X2Z, mq, dq]; push_cast; ring
      have hs21 : (S1Z 2 1 : ℚ) = mq 1 * dq 2 - (z : ℚ) := by
        dsimp [S1Z, X1Z, X2Z, mq, dq]; push_cast; ring
      have hs22 : (S1Z 2 2 : ℚ) = (z : ℚ) + mq 2 * dq 2 := by
        dsimp [S1Z, X1Z, X2Z, mq, dq]; push_cast; ring
      rw [hs00, hs01, hs02, hs10, hs20, hs11, hs12, hs21, hs22]
      simp only [ite_self, add_zero, zero_add, hite_add, hite_and]
      ring
    rw [hS1_expand]
    have hm0_q : mq 0 ≤ dq 0 + dq 1 + dq 2 := by dsimp [mq, dq]; exact_mod_cast hm0_le
    have hz_ge_d12_q : mq 1 * dq 2 - dq 1 * dq 2 ≤ (z : ℚ) := by
      dsimp [mq, dq]; exact_mod_cast hz_ge_d12
    have hz_cases : (z : ℚ) = 0 ∨ (z : ℚ) = mq 1 * (dq 2 - dq 1) ∨
        (z : ℚ) = mq 1 * dq 2 - dq 1 * dq 2 := by
      rcases max_choice (max 0 ((m 1 : ℤ) * ((d 2 : ℤ) - d 1)))
          ((m 1 : ℤ) * d 2 - (d 1 : ℤ) * d 2) with hz1 | hz3
      · rcases max_choice (0 : ℤ) ((m 1 : ℤ) * ((d 2 : ℤ) - d 1)) with hz0 | hz2
        · left; rw [hz_def, hz1, hz0]; simp
        · right; left; rw [hz_def, hz1, hz2]; dsimp [mq, dq]; push_cast; ring
      · right; right; rw [hz_def, hz3]; dsimp [mq, dq]; push_cast; ring
    exact q3_gale_X0_Q dq mq hdq hmq hrect_q hm0_q (z : ℚ) hz_cases hz_ge_d12_q A B
  obtain ⟨X0, hX0_cap, hX0_row, hX0_col⟩ := gale_feasibility_nat a0 a0 c0 rfl hgale_X0
  let X : Fin 3 → Fin 3 → Fin 3 → ℕ := fun t u v =>
    if t = 0 then X0 u v else if t = 1 then (X1Z u v).toNat else (X2Z u v).toNat
  have hX0_eq : ∀ u v, X 0 u v = X0 u v := fun _ _ => rfl
  have hX1_eq : ∀ u v, X 1 u v = (X1Z u v).toNat := fun _ _ => rfl
  have hX2_eq : ∀ u v, X 2 u v = (X2Z u v).toNat := fun _ _ => rfl
  apply allocation_implies_latin d m hd X
  · intro t u v huv
    fin_cases t <;> fin_cases u <;> fin_cases v <;>
      first | exact absurd huv (by decide) | rfl
  · intro t u htu
    fin_cases t
    · exact hX0_row u
    · fin_cases u
      · exact absurd htu (by decide)
      · change ∑ v : Fin 3, X 1 1 v = m 1 * d 1
        zify; simp only [Fin.sum_univ_three, hX1_eq]
        simp_rw [Int.toNat_of_nonneg (hX1_nn _ _)]
        change 0 + ((m 1 : ℤ) * ((d 1 : ℤ) - d 2) + z) + ((m 1 : ℤ) * d 2 - z) = _; ring
      · change ∑ v : Fin 3, X 1 2 v = m 1 * d 2
        zify; simp only [Fin.sum_univ_three, hX1_eq]
        simp_rw [Int.toNat_of_nonneg (hX1_nn _ _)]
        change 0 + ((m 1 : ℤ) * d 2 - z) + z = _; ring
    · fin_cases u
      · exact absurd htu (by decide)
      · exact absurd htu (by decide)
      · change ∑ v : Fin 3, X 2 2 v = m 2 * d 2
        zify; simp only [Fin.sum_univ_three, hX2_eq]
        simp_rw [Int.toNat_of_nonneg (hX2_nn _ _)]
        change 0 + 0 + (m 2 : ℤ) * d 2 = _; ring
  · intro t v htv
    fin_cases t
    · exact hX0_col v
    · fin_cases v
      · exact absurd htv (by decide)
      · change ∑ u : Fin 3, X 1 u 1 = m 1 * d 1
        zify; simp only [Fin.sum_univ_three, hX1_eq]
        simp_rw [Int.toNat_of_nonneg (hX1_nn _ _)]
        change 0 + ((m 1 : ℤ) * ((d 1 : ℤ) - d 2) + z) + ((m 1 : ℤ) * d 2 - z) = _; ring
      · change ∑ u : Fin 3, X 1 u 2 = m 1 * d 2
        zify; simp only [Fin.sum_univ_three, hX1_eq]
        simp_rw [Int.toNat_of_nonneg (hX1_nn _ _)]
        change 0 + ((m 1 : ℤ) * d 2 - z) + z = _; ring
    · fin_cases v
      · exact absurd htv (by decide)
      · exact absurd htv (by decide)
      · change ∑ u : Fin 3, X 2 u 2 = m 2 * d 2
        zify; simp only [Fin.sum_univ_three, hX2_eq]
        simp_rw [Int.toNat_of_nonneg (hX2_nn _ _)]
        change 0 + 0 + (m 2 : ℤ) * d 2 = _; ring
  · intro u v
    zify
    rw [Fin.sum_univ_three, hX0_eq, hX1_eq, hX2_eq]
    have hcap0 : (X0 u v : ℤ) ≤ (d u : ℤ) * d v - S1Z u v := by
      have h1 : (X0 u v : ℤ) ≤ (c0 u v : ℤ) := by exact_mod_cast hX0_cap u v
      rwa [hc0_cast u v] at h1
    rw [Int.toNat_of_nonneg (hX1_nn u v), Int.toNat_of_nonneg (hX2_nn u v)]
    dsimp [S1Z] at hcap0; linarith

/-- **Corollary 5A (`wide_partition_q3_analytic`)**:
Purely analytic, zero-certificate proof that every suffix-wide `q = 3` block partition
admits an exact integer block allocation and is therefore Latin (reproving
Allsop–Kotlar–Wanless 2026). -/
theorem wide_partition_q3_analytic (d m : Fin 3 → ℕ) (hd : ∀ u, 0 < d u)
    (hsw : IsSuffixWide (blockYoungDiagram d m)) :
    IsLatin (blockYoungDiagram d m) := by
  have hrect := suffixWide_implies_rectWide d m hd hsw
  let dq : Fin 3 → ℚ := fun u => (d u : ℚ)
  let mq : Fin 3 → ℚ := fun t => (m t : ℚ)
  have hdq : ∀ u, 0 < dq u := fun u => Nat.cast_pos.mpr (hd u)
  have hmq : ∀ t, 0 ≤ mq t := fun t => Nat.cast_nonneg (m t)
  have hrect_q : ∀ a b : ℚ, 0 ≤ a → 0 ≤ b →
      ∑ t : Fin 3, mq t * rectG (∑ u : Fin 3, if t ≤ u then dq u else 0) a b ≤ a * b := by
    intro a b ha hb
    have h := hrect a b ha hb
    have hcast : ∀ t : Fin 3,
        (blockSize d t : ℚ) = ∑ u : Fin 3, if t ≤ u then dq u else 0 := by
      intro t; unfold blockSize; push_cast
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp [dq]
    simpa only [hcast] using h
  have hs0 : (blockSize d 0 : ℚ) = dq 0 + dq 1 + dq 2 := by
    simp [blockSize, Fin.sum_univ_three, dq]
  have hs1 : (blockSize d 1 : ℚ) = dq 1 + dq 2 := by
    simp [blockSize, Fin.sum_univ_three, dq]
  have hs2 : (blockSize d 2 : ℚ) = dq 2 := by
    simp [blockSize, Fin.sum_univ_three, dq]
  have hrect_eval : ∀ a b : ℚ, 0 ≤ a → 0 ≤ b →
      mq 0 * rectG (dq 0 + dq 1 + dq 2) a b +
      mq 1 * rectG (dq 1 + dq 2) a b +
      mq 2 * rectG (dq 2) a b ≤ a * b := by
    intro a b ha hb
    have h := hrect a b ha hb
    rw [Fin.sum_univ_three, hs0, hs1, hs2] at h
    exact h
  have hm0_le : (m 0 : ℤ) ≤ (d 0 : ℤ) + d 1 + d 2 := by
    have h := hrect_eval (dq 0 + dq 1 + dq 2) (dq 0 + dq 1 + dq 2) (by positivity) (by positivity)
    have h0 : rectG (dq 0 + dq 1 + dq 2) (dq 0 + dq 1 + dq 2) (dq 0 + dq 1 + dq 2) =
        dq 0 + dq 1 + dq 2 := by
      unfold rectG; rw [min_self, add_sub_cancel_right]; exact max_eq_right (by positivity)
    have h1 := rectG_nonneg (dq 1 + dq 2) (dq 0 + dq 1 + dq 2) (dq 0 + dq 1 + dq 2)
    have h2 := rectG_nonneg (dq 2) (dq 0 + dq 1 + dq 2) (dq 0 + dq 1 + dq 2)
    have hpos : 0 < dq 0 + dq 1 + dq 2 := by linarith [hdq 0, hdq 1, hdq 2]
    have hq : mq 0 ≤ dq 0 + dq 1 + dq 2 := by
      nlinarith only [h, h0, h1, h2, hpos, hmq 0, hmq 1, hmq 2]
    dsimp [mq, dq] at hq
    exact_mod_cast hq
  obtain ⟨z, hz_def⟩ : ∃ z : ℤ,
      z = max (max 0 ((m 1 : ℤ) * ((d 2 : ℤ) - d 1)))
        ((m 1 : ℤ) * d 2 - (d 1 : ℤ) * d 2) := ⟨_, rfl⟩
  have hz_ge0 : 0 ≤ z := by rw [hz_def]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hz_ge_diff : (m 1 : ℤ) * ((d 2 : ℤ) - d 1) ≤ z := by
    rw [hz_def]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hz_ge_d12 : (m 1 : ℤ) * d 2 - (d 1 : ℤ) * d 2 ≤ z := by
    rw [hz_def]; exact le_max_right _ _
  have hz_le_m1d2 : z ≤ (m 1 : ℤ) * d 2 := by
    rw [hz_def]
    refine max_le (max_le ?_ ?_) ?_
    · positivity
    · have : (0 : ℤ) ≤ (m 1 : ℤ) * d 1 := by positivity
      linarith only [this]
    · have : (0 : ℤ) ≤ (d 1 : ℤ) * d 2 := by positivity
      linarith only [this]
  have hz_le_22 : z ≤ (d 2 : ℤ) * d 2 - (m 2 : ℤ) * d 2 := by
    have h_d2_d2 := hrect_eval (dq 2) (dq 2) (by positivity) (by positivity)
    have hg2 : rectG (dq 2) (dq 2) (dq 2) = dq 2 := by
      unfold rectG; rw [min_self, add_sub_cancel_right]; exact max_eq_right (by positivity)
    have hg1 : dq 2 - dq 1 ≤ rectG (dq 1 + dq 2) (dq 2) (dq 2) := by
      unfold rectG
      rw [min_eq_left (by linarith [hdq 1])]
      have : dq 2 + dq 2 - (dq 1 + dq 2) = dq 2 - dq 1 := by ring
      rw [this]; exact le_max_right _ _
    have hg0 := rectG_nonneg (dq 0 + dq 1 + dq 2) (dq 2) (dq 2)
    have h_d2_s1 := hrect_eval (dq 2) (dq 1 + dq 2) (by positivity) (by positivity)
    have hg2' : rectG (dq 2) (dq 2) (dq 1 + dq 2) = dq 2 := by
      unfold rectG; rw [min_self, min_eq_right (by linarith [hdq 1]), add_sub_cancel_right]
      exact max_eq_right (by positivity)
    have hg1' : rectG (dq 1 + dq 2) (dq 2) (dq 1 + dq 2) = dq 2 := by
      unfold rectG; rw [min_eq_left (by linarith [hdq 1]), min_self, add_sub_cancel_right]
      exact max_eq_right (by positivity)
    have hg0' := rectG_nonneg (dq 0 + dq 1 + dq 2) (dq 2) (dq 1 + dq 2)
    rw [hz_def]
    refine max_le (max_le ?_ ?_) ?_
    · have hq : mq 2 * dq 2 ≤ dq 2 * dq 2 := by
        nlinarith only [h_d2_d2, hg2, hg0,
          rectG_nonneg (dq 1 + dq 2) (dq 2) (dq 2), hmq 0, hmq 1, hmq 2]
      dsimp [mq, dq] at hq
      have hz : (m 2 : ℤ) * d 2 ≤ (d 2 : ℤ) * d 2 := by exact_mod_cast hq
      linarith only [hz]
    · have hq : mq 1 * (dq 2 - dq 1) + mq 2 * dq 2 ≤ dq 2 * dq 2 := by
        nlinarith only [h_d2_d2, hg2, hg1, hg0, hmq 0, hmq 1, hmq 2]
      dsimp [mq, dq] at hq
      have hz : (m 1 : ℤ) * ((d 2 : ℤ) - d 1) + (m 2 : ℤ) * d 2 ≤ (d 2 : ℤ) * d 2 := by
        exact_mod_cast hq
      linarith only [hz]
    · have hq : mq 1 * dq 2 + mq 2 * dq 2 ≤ dq 2 * (dq 1 + dq 2) := by
        nlinarith only [h_d2_s1, hg2', hg1', hg0', hmq 0, hmq 1, hmq 2]
      dsimp [mq, dq] at hq
      have hz : (m 1 : ℤ) * d 2 + (m 2 : ℤ) * d 2 ≤ (d 2 : ℤ) * ((d 1 : ℤ) + d 2) := by
        exact_mod_cast hq
      linarith only [hz]
  have hz_le_11 : z ≤ (d 1 : ℤ) * d 1 - (m 1 : ℤ) * ((d 1 : ℤ) - d 2) := by
    have h_d1_d1 := hrect_eval (dq 1) (dq 1) (by positivity) (by positivity)
    have hg1 : dq 1 - dq 2 ≤ rectG (dq 1 + dq 2) (dq 1) (dq 1) := by
      unfold rectG
      rw [min_eq_left (by linarith [hdq 2])]
      have : dq 1 + dq 1 - (dq 1 + dq 2) = dq 1 - dq 2 := by ring
      rw [this]; exact le_max_right _ _
    have hg0 := rectG_nonneg (dq 0 + dq 1 + dq 2) (dq 1) (dq 1)
    have hg2 := rectG_nonneg (dq 2) (dq 1) (dq 1)
    have h_d1_s1 := hrect_eval (dq 1) (dq 1 + dq 2) (by positivity) (by positivity)
    have hg1' : rectG (dq 1 + dq 2) (dq 1) (dq 1 + dq 2) = dq 1 := by
      unfold rectG; rw [min_eq_left (by linarith [hdq 2]), min_self, add_sub_cancel_right]
      exact max_eq_right (by positivity)
    have hg0' := rectG_nonneg (dq 0 + dq 1 + dq 2) (dq 1) (dq 1 + dq 2)
    have hg2' := rectG_nonneg (dq 2) (dq 1) (dq 1 + dq 2)
    rw [hz_def]
    refine max_le (max_le ?_ ?_) ?_
    · have hq : mq 1 * (dq 1 - dq 2) ≤ dq 1 * dq 1 := by
        nlinarith only [h_d1_d1, hg1, hg0, hg2, hmq 0, hmq 1, hmq 2]
      dsimp [mq, dq] at hq
      have hz : (m 1 : ℤ) * ((d 1 : ℤ) - d 2) ≤ (d 1 : ℤ) * d 1 := by exact_mod_cast hq
      linarith only [hz]
    · have : (0 : ℤ) ≤ (d 1 : ℤ) * d 1 := by positivity
      linarith only [this]
    · have hq : mq 1 * dq 1 ≤ dq 1 * (dq 1 + dq 2) := by
        nlinarith only [h_d1_s1, hg1', hg0', hg2', hmq 0, hmq 1, hmq 2]
      dsimp [mq, dq] at hq
      have hz : (m 1 : ℤ) * d 1 ≤ (d 1 : ℤ) * ((d 1 : ℤ) + d 2) := by exact_mod_cast hq
      linarith only [hz]
  exact q3_analytic_assemble d m hd hrect_q hm0_le z hz_def
    hz_ge0 hz_ge_diff hz_ge_d12 hz_le_m1d2 hz_le_22 hz_le_11

end WidePartitionQ4

end

end Papers.wide_partition_q4
