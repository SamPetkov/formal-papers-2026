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

public import Papers.wide_partition_half_bounded.HalfBoundedCore

/-!
# Main-Case Budget Cancellation and Galvin List-Size Helpers

Section 4 (`MainCaseHelpers`) of `HalfBoundedWidePartition`.
-/

namespace Papers.wide_partition_half_bounded

@[expose] public section

open Finset BigOperators

namespace HalfBoundedWPC

-- ============================================================================
-- SECTION 4: THEOREM A1 — ALL-q HALF-BOUNDED WIDE PARTITION & LATIN TABLEAU
-- ============================================================================

section MainCaseHelpers

/-- Helper: prefix characterization of `{t : Fin p | p < r t.val}` for antitone `r`. -/
private lemma antitone_gt_prefix {p : ℕ} (r : ℕ → ℕ)
    (hanti : ∀ t₁ t₂ : Fin p, t₁.val ≤ t₂.val → r t₂.val ≤ r t₁.val) :
    ∀ t : Fin p, p < r t.val ↔ t.val < (Finset.univ.filter fun t : Fin p => p < r t.val).card := by
  classical
  set Q := Finset.univ.filter fun t : Fin p => p < r t.val
  set q1 := Q.card
  have hq1_le_p : q1 ≤ p := by have := Finset.card_le_univ Q; simpa [q1] using this
  have hQ_eq : Q = Finset.univ.filter fun t : Fin p => t.val < q1 := by
    apply Finset.eq_of_subset_of_card_le
    · intro b hb
      have hsub : (Finset.univ.filter fun a : Fin p => a.val ≤ b.val) ⊆ Q := by
        intro a ha
        have hrb : p < r b.val := (Finset.mem_filter.mp hb).2
        have hle := hanti a b (Finset.mem_filter.mp ha).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, by omega⟩
      have h1 : (Finset.univ.filter fun a : Fin p => a.val ≤ b.val).card = b.val + 1 := by
        have hbij : (Finset.univ.filter fun a : Fin p => a.val ≤ b.val).card =
            (Finset.range (b.val + 1)).card := by
          refine Finset.card_bij (fun a _ => a.val) ?_ ?_ ?_
          · intro a ha; rw [Finset.mem_range]; have := (Finset.mem_filter.mp ha).2; omega
          · intro a₁ _ a₂ _ heq; exact Fin.ext heq
          · intro x hx
            rw [Finset.mem_range] at hx
            exact ⟨⟨x, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by dsimp only; omega⟩, rfl⟩
        rw [hbij, Finset.card_range]
      have hle := Finset.card_le_card hsub
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, by change b.val < Q.card; omega⟩
    · have hcard_pref : (Finset.univ.filter fun t : Fin p => t.val < q1).card = q1 := by
        have hbij : (Finset.univ.filter fun t : Fin p => t.val < q1).card =
            (Finset.range q1).card := by
          refine Finset.card_bij (fun t _ => t.val) ?_ ?_ ?_
          · intro t ht; exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
          · intro t₁ _ t₂ _ heq; exact Fin.ext heq
          · intro x hx
            rw [Finset.mem_range] at hx
            exact ⟨⟨x, lt_of_lt_of_le hx hq1_le_p⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                hx⟩, rfl⟩
        rw [hbij, Finset.card_range]
      rw [hcard_pref]
  intro t
  have hmem : t ∈ Q ↔ t ∈ Finset.univ.filter fun t : Fin p => t.val < q1 := by rw [hQ_eq]
  simpa [Q, q1] using hmem

/-- Step 1: Core binary matrix `A ⊆ Fin p × Fin p` via bipartite Max-Flow Min-Cut and greedy
zero-flip completion, with antitone prefix cut witness `s1, s2 ≤ p`. -/
private lemma step1_core_matrix {p : ℕ} (r_tilde : Fin p → ℕ)
    (hanti : ∀ t₁ t₂ : Fin p, t₁.val ≤ t₂.val → r_tilde t₂ ≤ r_tilde t₁)
    (hle : ∀ t : Fin p, r_tilde t ≤ p) :
    ∃ (A : Finset (Fin p × Fin p)) (s1 s2 : ℕ),
      s1 ≤ p ∧ s2 ≤ p ∧
      (∀ t : Fin p, r_tilde t ≤ (A.filter fun e => e.1 = t).card) ∧
      (∀ u : Fin p, r_tilde u ≤ (A.filter fun e => e.2 = u).card) ∧
      A.card + s1 * s2 ≤
        (∑ t ∈ Finset.univ.filter (fun t : Fin p => t.val < s1), r_tilde t) +
        (∑ u ∈ Finset.univ.filter (fun u : Fin p => u.val < s2), r_tilde u) := by
  classical
  obtain ⟨A₀, S, T, hvalid, hcut⟩ := bipartite_max_flow_min_cut r_tilde r_tilde (fun _ _ => 1)
  obtain ⟨A, hrowA, hcolA, hcardA⟩ :=
      complete_binary_matrix_degrees r_tilde r_tilde hle hle A₀ hvalid
  have hS_le : S.card ≤ p := by have := Finset.card_le_univ S; simpa using this
  have hT_le : T.card ≤ p := by have := Finset.card_le_univ T; simpa using this
  have hones : ∑ t ∈ S, ∑ _u ∈ T, (1 : ℕ) = S.card * T.card := by simp
  rw [hones] at hcut
  have hS_tot : (∑ t ∈ S, r_tilde t) + (∑ t ∈ Sᶜ, r_tilde t) = ∑ t : Fin p, r_tilde t :=
    Finset.sum_add_sum_compl S r_tilde
  have hT_tot : (∑ u ∈ T, r_tilde u) + (∑ u ∈ Tᶜ, r_tilde u) = ∑ u : Fin p, r_tilde u :=
    Finset.sum_add_sum_compl T r_tilde
  have hprefS := sum_le_prefix_sum_of_antitone r_tilde hanti S
  have hprefT := sum_le_prefix_sum_of_antitone r_tilde hanti T
  refine ⟨A, S.card, T.card, hS_le, hT_le, hrowA, hcolA, ?_⟩
  omega

/-- Claim 2.1 flow lower bound for Step 2: any min-cut on `H_full` has value `≥ q1 * e1`. -/
private lemma step2_flow_ge (μ : YoungDiagram) (ell n k m p q1 e1 : ℕ)
    (hell_eq : ell = μ.colLen 0) (hn_eq : n = μ.rowLen 0)
    (hk_eq : k = μ.rowLen (ell - 1)) (hm_eq : m = n - k)
    (hdom : Dominates μ μ.transpose) (hhalf : n ≤ 2 * k)
    (hq1_le_p : q1 ≤ p) (hp_pos : 0 < p) (hp_le_m : p ≤ m)
    (hpe1_le : p + e1 ≤ n - k - 1) (hpe1_ell : k + p + e1 + 1 ≤ ell)
    (F₀ : Fin k → Fin (m - p) → ℕ)
    (A_cut : Finset (Fin k)) (B_cut : Finset (Fin (m - p)))
    (hFcut : flowVal F₀ =
      (∑ _i ∈ A_cutᶜ, q1) + (∑ _u ∈ B_cutᶜ, q1) +
        ∑ i ∈ A_cut, ∑ u ∈ B_cut, (if i.val < μ.colLen (k + (p + u.val)) then 1 else 0)) :
    q1 * e1 ≤ flowVal F₀ := by
  classical
  let h : ℕ → ℕ := fun t => μ.colLen (k + t)
  let cH : Fin k → Fin (m - p) → ℕ := fun i u => if i.val < h (p + u.val) then 1 else 0
  set a := A_cutᶜ.card
  set b := B_cutᶜ.card
  have ha_le : a ≤ k := by have := Finset.card_le_univ A_cutᶜ; simpa [a] using this
  have hcut_simp : flowVal F₀ = q1 * (a + b) + ∑ i ∈ A_cut, ∑ u ∈ B_cut, cH i u := by
    rw [hFcut]
    simp only [Finset.sum_const, smul_eq_mul, a, b, cH, h]
    ring
  by_cases hab : e1 ≤ a + b
  · rw [hcut_simp]
    exact le_trans (Nat.mul_le_mul_left q1 hab) (Nat.le_add_right _ _)
  · push Not at hab
    have hanti_u : ∀ i : Fin k, ∀ u₁ u₂ : Fin (m - p), u₁.val ≤ u₂.val → cH i u₂ ≤ cH i u₁ := by
      intro i u₁ u₂ hle
      dsimp [cH]
      have hh : h (p + u₂.val) ≤ h (p + u₁.val) := colLen_le_of_le μ (by omega)
      split_ifs <;> omega
    have hinner : ∀ i : Fin k,
        ∑ u ∈ Finset.univ.filter (fun u : Fin (m - p) => b ≤ u.val), cH i u ≤
          ∑ u ∈ B_cut, cH i u := fun i => suffix_sum_le_of_antitone (cH i) (hanti_u i) B_cut
    have hinner_eq : ∀ i : Fin k,
        ∑ u ∈ Finset.univ.filter (fun u : Fin (m - p) => b ≤ u.val), cH i u =
          μ.rowLen i.val - (k + p + b) := by
      intro i
      let S_u := (Finset.univ.filter (fun u : Fin (m - p) => b ≤ u.val)).filter
        fun u => i.val < h (p + u.val)
      have hsum_card : (∑ u ∈ Finset.univ.filter (fun u : Fin (m - p) => b ≤
          u.val), cH i u) = S_u.card := by
        rw [Finset.card_filter]
      rw [hsum_card]
      have hrow_le_n : μ.rowLen i.val ≤ n := hn_eq ▸ rowLen_le_of_le μ (Nat.zero_le _)
      have hbij : S_u.card = (Finset.range (μ.rowLen i.val - (k + p + b))).card := by
        refine Finset.card_bij (fun u _ => u.val - b) ?_ ?_ ?_
        · intro u hu
          rcases Finset.mem_filter.mp hu with ⟨huB, hlt_h⟩
          have hbu : b ≤ u.val := (Finset.mem_filter.mp huB).2
          have hlt_r : k + (p + u.val) < μ.rowLen i.val := by
            rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]; exact hlt_h
          rw [Finset.mem_range]; omega
        · intro u₁ h1 u₂ h2 heq
          have hb1 : b ≤ u₁.val := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
          have hb2 : b ≤ u₂.val := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
          exact Fin.ext (by omega)
        · intro x hx
          rw [Finset.mem_range] at hx
          have hxb : b + x < m - p := by omega
          refine ⟨⟨b + x, hxb⟩, ?_, by dsimp only; omega⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by dsimp only; omega⟩, ?_⟩
          dsimp only [h]
          rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]; omega
      rw [hbij, Finset.card_range]
    let S_rem : ℕ :=
        ∑ i ∈ Finset.univ.filter (fun i : Fin k => a ≤ i.val), (μ.rowLen i.val - (k + p + b))
    have hSrem_le : S_rem ≤ ∑ i ∈ A_cut, ∑ u ∈ B_cut, cH i u := by
      have hanti_row : ∀ i₁ i₂ : Fin k, i₁.val ≤ i₂.val →
          μ.rowLen i₂.val - (k + p + b) ≤ μ.rowLen i₁.val - (k + p + b) := fun i₁ i₂ hle =>
        Nat.sub_le_sub_right (rowLen_le_of_le μ hle) _
      calc S_rem
          ≤ ∑ i ∈ A_cut, (μ.rowLen i.val - (k + p + b)) :=
            suffix_sum_le_of_antitone (fun i : Fin k => μ.rowLen i.val - (k + p +
                b)) hanti_row A_cut
        _ = ∑ i ∈ A_cut, ∑ u ∈ Finset.univ.filter (fun u : Fin (m - p) => b ≤ u.val), cH i u :=
            Finset.sum_congr rfl fun i _ => (hinner_eq i).symm
        _ ≤ ∑ i ∈ A_cut, ∑ u ∈ B_cut, cH i u := Finset.sum_le_sum fun i _ => hinner i
    have hdom_k : k * ell ≤ ∑ i : Fin k, μ.rowLen i.val := by
      have hd := hdom k
      have hlhs : ∑ j ∈ Finset.range k, μ.transpose.rowLen j = k * ell := by
        have heq : ∀ j ∈ Finset.range k, μ.transpose.rowLen j = ell := by
          intro j hj
          rw [YoungDiagram.rowLen_transpose]
          apply le_antisymm (hell_eq ▸ colLen_le_of_le μ (Nat.zero_le j))
          have hmem : (ell - 1, j) ∈ μ :=
            YoungDiagram.mem_iff_lt_rowLen.mpr (hk_eq ▸ Finset.mem_range.mp hj)
          have hlt : ell - 1 < μ.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hmem
          omega
        rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_range, smul_eq_mul]
      have hrhs : ∑ i ∈ Finset.range k, μ.rowLen i = ∑ i : Fin k, μ.rowLen i.val :=
        (Fin.sum_univ_eq_sum_range (fun i => μ.rowLen i) k).symm
      rw [hlhs, hrhs] at hd; exact hd
    have hS_int : (k : ℤ) * ((k : ℤ) + (p : ℤ) + (e1 : ℤ) + 1) - (a : ℤ) * (n : ℤ) -
        ((k : ℤ) - (a : ℤ)) * ((k : ℤ) + (p : ℤ) + (b : ℤ)) ≤ (S_rem : ℤ) := by
      let PrefA : Finset (Fin k) := Finset.univ.filter fun i : Fin k => i.val < a
      let SufA : Finset (Fin k) := Finset.univ.filter fun i : Fin k => a ≤ i.val
      have hsplit : ∑ i : Fin k, μ.rowLen i.val =
          (∑ i ∈ PrefA, μ.rowLen i.val) + ∑ i ∈ SufA, μ.rowLen i.val := by
        have h := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => i.val < a)
          (fun i : Fin k => μ.rowLen i.val)).symm
        have hsuf_eq : Finset.univ.filter (fun i : Fin k => ¬ i.val < a) = SufA := by
          ext i; simp [SufA]
        rw [hsuf_eq] at h; exact h
      have hPrefA_card : PrefA.card = a := by
        have hbij : PrefA.card = (Finset.range a).card := by
          refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
          · intro i₁ _ i₂ _ heq; exact Fin.ext heq
          · intro x hx
            rw [Finset.mem_range] at hx
            exact ⟨⟨x, lt_of_lt_of_le hx ha_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                hx⟩, rfl⟩
        rw [hbij, Finset.card_range]
      have hSufA_card : SufA.card = k - a := by
        have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
          (p := fun i : Fin k => i.val < a)
        have hsuf_eq : Finset.univ.filter (fun i : Fin k => ¬ i.val < a) = SufA := by
          ext i; simp [SufA]
        rw [hsuf_eq] at h
        simp only [Finset.card_univ, Fintype.card_fin] at h
        change PrefA.card + SufA.card = k at h
        omega
      have hPrefA_le : ∑ i ∈ PrefA, μ.rowLen i.val ≤ a * n := by
        calc ∑ i ∈ PrefA, μ.rowLen i.val
            ≤ ∑ _i ∈ PrefA, n :=
                Finset.sum_le_sum fun i _ => hn_eq ▸ rowLen_le_of_le μ (Nat.zero_le _)
          _ = PrefA.card * n := by simp
          _ = a * n := by rw [hPrefA_card]
      have hSrem_lb : (∑ i ∈ SufA, (μ.rowLen i.val : ℤ)) - ((k : ℤ) - (a : ℤ)) * ((k : ℤ) +
          (p : ℤ) + (b : ℤ)) ≤ (S_rem : ℤ) := by
        have hcast : (S_rem : ℤ) = ∑ i ∈ SufA, ((μ.rowLen i.val - (k + p + b) : ℕ) : ℤ) := by
          simp [S_rem, SufA]
        rw [hcast]
        have hterm : ∑ i ∈ SufA, ((μ.rowLen i.val : ℤ) - ((k : ℤ) + (p : ℤ) + (b : ℤ))) ≤
            ∑ i ∈ SufA, ((μ.rowLen i.val - (k + p + b) : ℕ) : ℤ) :=
          Finset.sum_le_sum fun i _ => by omega
        have hsub_sum : ∑ i ∈ SufA, ((μ.rowLen i.val : ℤ) - ((k : ℤ) + (p : ℤ) + (b : ℤ))) =
            (∑ i ∈ SufA, (μ.rowLen i.val : ℤ)) - (SufA.card : ℤ) * ((k : ℤ) + (p : ℤ) +
                (b : ℤ)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        rw [hsub_sum, hSufA_card, Nat.cast_sub ha_le] at hterm
        exact hterm
      have hdom_k_int : (k : ℤ) * ((k : ℤ) + (p : ℤ) + (e1 : ℤ) + 1) ≤
          (∑ i : Fin k, (μ.rowLen i.val : ℤ)) := by
        have h1 : k * (k + p + e1 + 1) ≤ ∑ i : Fin k, μ.rowLen i.val :=
          le_trans (Nat.mul_le_mul_left k hpe1_ell) hdom_k
        exact_mod_cast h1
      have hsplit_int : (∑ i : Fin k, (μ.rowLen i.val : ℤ)) =
          (∑ i ∈ PrefA, (μ.rowLen i.val : ℤ)) + ∑ i ∈ SufA, (μ.rowLen i.val : ℤ) := by
        exact_mod_cast hsplit
      have hPrefA_int : (∑ i ∈ PrefA, (μ.rowLen i.val : ℤ)) ≤ (a : ℤ) * (n : ℤ) := by
        exact_mod_cast hPrefA_le
      linarith
    have hcore :=
        overflow_alpha_q1_e1_core (k : ℤ) (n : ℤ) (p : ℤ) (q1 : ℤ) (e1 : ℤ) (a : ℤ) (b : ℤ)
            (S_rem : ℤ)
      (by exact_mod_cast hhalf) (by omega) (by exact_mod_cast hq1_le_p)
      (by omega) (by omega) (by omega) (by exact_mod_cast hab) hS_int
    have hstrict_nat : q1 * e1 + k < q1 * (a + b) + S_rem := by exact_mod_cast hcore
    rw [hcut_simp]; omega

/-- Step 2: Overflow matchings `M' : Fin p → Finset (Fin k × Fin (m - p))` on `H_full`,
via Max-Flow Min-Cut + Claim 2.1 (`overflow_alpha_q1_e1_core`) + de Werra exact matchings. -/
private lemma step2_overflow_matchings (μ : YoungDiagram) (ell n k m p : ℕ)
    (hell_eq : ell = μ.colLen 0) (hn_eq : n = μ.rowLen 0)
    (hk_eq : k = μ.rowLen (ell - 1)) (hm_eq : m = n - k) (hp_eq : p = μ.rowLen k - k)
    (hdom : Dominates μ μ.transpose)
    (hk_lt_ell : k < ell)
    (hhalf : n ≤ 2 * k) :
    ∃ M' : Fin p → Finset (Fin k × Fin (m - p)),
      (∀ t : Fin p, (M' t).card = (μ.colLen (k + t.val) - k) - p) ∧
      (∀ t : Fin p, IsBipartiteMatching (M' t)) ∧
      (∀ t₁ t₂ : Fin p, t₁ ≠ t₂ → Disjoint (M' t₁) (M' t₂)) ∧
      (∀ t : Fin p, ∀ x ∈ M' t, x.1.val < μ.colLen (k + (p + x.2.val))) := by
  classical
  let h : ℕ → ℕ := fun t => μ.colLen (k + t)
  let r : ℕ → ℕ := fun t => h t - k
  let e : Fin p → ℕ := fun t => r t.val - p
  let q1 := (Finset.univ.filter fun t : Fin p => p < r t.val).card
  have hell_le_n : ell ≤ n := by
    have h1 := hdom 1
    simpa [← hell_eq, ← hn_eq, YoungDiagram.rowLen_transpose] using h1
  have hanti_r : ∀ t₁ t₂ : Fin p, t₁.val ≤ t₂.val → r t₂.val ≤ r t₁.val := fun t₁ t₂ hle =>
    Nat.sub_le_sub_right (colLen_le_of_le μ (by omega)) k
  have hq1_iff : ∀ t : Fin p, p < r t.val ↔ t.val < q1 := antitone_gt_prefix r hanti_r
  by_cases hq1_zero : q1 = 0
  · refine ⟨fun _ => ∅, ?_, fun _ => ⟨fun _ h => absurd h (Finset.notMem_empty _),
      fun _ h => absurd h (Finset.notMem_empty _)⟩,
      fun _ _ _ => Finset.disjoint_empty_left _, fun _ _ h => absurd h (Finset.notMem_empty _)⟩
    intro t
    have hnot : ¬ p < r t.val := by rw [hq1_iff t, hq1_zero]; omega
    change 0 = r t.val - p; omega
  · have hq1_pos : 0 < q1 := Nat.pos_of_ne_zero hq1_zero
    have hq1_le_p : q1 ≤ p := by
      have := Finset.card_le_univ (Finset.univ.filter fun t : Fin p => p < r t.val)
      simpa [q1] using this
    have hp_pos : 0 < p := lt_of_lt_of_le hq1_pos hq1_le_p
    have hp_le_m : p ≤ m := by
      have : μ.rowLen k ≤ n := hn_eq ▸ rowLen_le_of_le μ (Nat.zero_le k)
      omega
    have hh0_lt_ell : h 0 ≤ ell - 1 := by
      have hnot : ¬ (ell - 1, k) ∈ μ := by
        rw [YoungDiagram.mem_iff_lt_rowLen, ← hk_eq]; omega
      rw [YoungDiagram.mem_iff_lt_colLen] at hnot
      change μ.colLen (k + 0) ≤ ell - 1
      rw [Nat.add_zero]; omega
    let e1 : ℕ := e ⟨0, hp_pos⟩
    have hr0_gt_p : p < r 0 := (hq1_iff ⟨0, hp_pos⟩).mpr hq1_pos
    have hpe1_eq : p + e1 = r 0 := by dsimp [e1, e]; omega
    have hr0_le : r 0 ≤ ell - 1 - k := by dsimp [r]; omega
    have hpe1_le : p + e1 ≤ n - k - 1 := by omega
    have hpe1_ell : k + p + e1 + 1 ≤ ell := by
      have hpos_r0 : 0 < h 0 - k := by change 0 < r 0; omega
      have : k + r 0 = h 0 := by dsimp [r]; omega
      omega
    let cH : Fin k → Fin (m - p) → ℕ := fun i u => if i.val < h (p + u.val) then 1 else 0
    obtain ⟨F₀, A_cut, B_cut, hFvalid, hFcut⟩ :=
      bipartite_max_flow_min_cut (fun _ : Fin k => q1) (fun _ : Fin (m - p) => q1) cH
    have hflow_ge : q1 * e1 ≤ flowVal F₀ :=
      step2_flow_ge μ ell n k m p q1 e1 hell_eq hn_eq hk_eq hm_eq hdom hhalf
        hq1_le_p hp_pos hp_le_m hpe1_le hpe1_ell F₀ A_cut B_cut hFcut
    let F_all : Finset (Fin k × Fin (m - p)) := Finset.univ.filter fun x => F₀ x.1 x.2 = 1
    have hFall_sub : ∀ x ∈ F_all, x.1.val < h (p + x.2.val) := by
      intro x hx
      have h1 : F₀ x.1 x.2 = 1 := (Finset.mem_filter.mp hx).2
      have hle : F₀ x.1 x.2 ≤ cH x.1 x.2 := hFvalid.1 x.1 x.2
      dsimp [cH] at hle
      by_contra hnot; rw [ite_eq_right hnot] at hle; omega
    have hFall_card : F_all.card = flowVal F₀ := by
      unfold flowVal
      rw [← Fintype.sum_prod_type', Finset.card_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hle : F₀ x.1 x.2 ≤ cH x.1 x.2 := hFvalid.1 x.1 x.2
      have hc1 : cH x.1 x.2 ≤ 1 := by dsimp [cH]; split_ifs <;> omega
      split_ifs <;> omega
    obtain ⟨F, hF_sub, hF_card⟩ :=
      Finset.exists_subset_card_eq (s := F_all) (n := q1 * e1) (by omega)
    have hF_row : ∀ i : Fin k, (F.filter fun x => x.1 = i).card ≤ q1 := by
      intro i
      calc (F.filter fun x => x.1 = i).card
          ≤ (F_all.filter fun x => x.1 = i).card :=
              Finset.card_le_card (Finset.filter_subset_filter _ hF_sub)
        _ = ∑ u : Fin (m - p), F₀ i u := by
            have hbij : (F_all.filter fun x => x.1 = i).card =
                (Finset.univ.filter fun u : Fin (m - p) => F₀ i u = 1).card := by
              refine Finset.card_bij (fun x _ => x.2) ?_ ?_ ?_
              · intro x hx
                rcases Finset.mem_filter.mp hx with ⟨hxA, hxi⟩
                have h1 := (Finset.mem_filter.mp hxA).2
                rw [hxi] at h1; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
              · intro x₁ h1 x₂ h2 h2eq
                exact Prod.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp
                    h2).2.symm) h2eq
              · intro u hu
                exact ⟨(i, u), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    (Finset.mem_filter.mp hu).2⟩, rfl⟩, rfl⟩
            rw [hbij, Finset.card_filter]
            refine Finset.sum_congr rfl fun u _ => ?_
            have hle : F₀ i u ≤ cH i u := hFvalid.1 i u
            have hc1 : cH i u ≤ 1 := by dsimp [cH]; split_ifs <;> omega
            split_ifs <;> omega
        _ ≤ q1 := hFvalid.2.1 i
    have hF_col : ∀ u : Fin (m - p), (F.filter fun x => x.2 = u).card ≤ q1 := by
      intro u
      calc (F.filter fun x => x.2 = u).card
          ≤ (F_all.filter fun x => x.2 = u).card :=
              Finset.card_le_card (Finset.filter_subset_filter _ hF_sub)
        _ = ∑ i : Fin k, F₀ i u := by
            have hbij : (F_all.filter fun x => x.2 = u).card =
                (Finset.univ.filter fun i : Fin k => F₀ i u = 1).card := by
              refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
              · intro x hx
                rcases Finset.mem_filter.mp hx with ⟨hxA, hxu⟩
                have h1 := (Finset.mem_filter.mp hxA).2
                rw [hxu] at h1; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
              · intro x₁ h1 x₂ h2 h1eq
                exact Prod.ext h1eq ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp
                    h2).2.symm)
              · intro i hi
                exact ⟨(i, u), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    (Finset.mem_filter.mp hi).2⟩, rfl⟩, rfl⟩
            rw [hbij, Finset.card_filter]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hle : F₀ i u ≤ cH i u := hFvalid.1 i u
            have hc1 : cH i u ≤ 1 := by dsimp [cH]; split_ifs <;> omega
            split_ifs <;> omega
        _ ≤ q1 := hFvalid.2.2 u
    obtain ⟨cF, hcF_prop, hcF_exact⟩ :=
        de_werra_exact_matchings F q1 e1 hq1_pos hF_card hF_row hF_col
    have hpickM : ∀ t : Fin p, ∃ S : Finset (Fin k × Fin (m - p)),
        S ⊆ F.filter (fun x => cF x = t.val) ∧ S.card = e t := by
      intro t
      by_cases ht : t.val < q1
      · have het_le : e t ≤ e1 := Nat.sub_le_sub_right (hanti_r ⟨0, hp_pos⟩ t (Nat.zero_le _)) p
        exact Finset.exists_subset_card_eq (s := F.filter (fun x => cF x = t.val)) (n := e t)
          (by rw [hcF_exact t.val ht]; exact het_le)
      · have het0 : e t = 0 := by
          have hnot : ¬ p < r t.val := by rw [hq1_iff t]; exact ht
          dsimp [e]; omega
        exact ⟨∅, Finset.empty_subset _, by simp [het0]⟩
    choose M' hM'_sub hM'_card using hpickM
    refine ⟨M', hM'_card, ?_, ?_, ?_⟩
    · intro t
      refine ⟨fun x₁ h1 x₂ h2 hrow => ?_, fun x₁ h1 x₂ h2 hcol => ?_⟩
      · have h1' := Finset.mem_filter.mp (hM'_sub t h1)
        have h2' := Finset.mem_filter.mp (hM'_sub t h2)
        exact hcF_prop.2.1 x₁ h1'.1 x₂ h2'.1 hrow (h1'.2.trans h2'.2.symm)
      · have h1' := Finset.mem_filter.mp (hM'_sub t h1)
        have h2' := Finset.mem_filter.mp (hM'_sub t h2)
        exact hcF_prop.2.2 x₁ h1'.1 x₂ h2'.1 hcol (h1'.2.trans h2'.2.symm)
    · intro t₁ t₂ hne
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp (hM'_sub t₁ hx1)).2
      have h2 := (Finset.mem_filter.mp (hM'_sub t₂ hx2)).2
      exact hne (Fin.ext (h1.symm.trans h2))
    · intro t x hx
      exact hFall_sub x (hF_sub (Finset.mem_filter.mp (hM'_sub t hx)).1)

/-- Step 3: Galvin (1995) list-edge-coloring on core `A ⊆ Fin p × Fin p` avoiding `U t ∪ U u`. -/
private lemma step3_galvin_core {k p : ℕ}
    (r : ℕ → ℕ) (U : Fin p → Finset (Fin k)) (A : Finset (Fin p × Fin p))
    (hp_le_k : p ≤ k)
    (hr_pos : ∀ t : Fin p, 1 ≤ r t.val)
    (hr_lt_k : ∀ t : Fin p, r t.val ≤ k - 1)
    (hU_card : ∀ t : Fin p, (U t).card = r t.val - p) :
    ∃ cA : Fin p × Fin p → ℕ,
      (∀ e ∈ A, cA e < k + min (r e.1.val) (r e.2.val)) ∧
      (∀ e ∈ A, ∀ i : Fin k, i ∈ U e.1 → cA e ≠ i.val) ∧
      (∀ e ∈ A, ∀ i : Fin k, i ∈ U e.2 → cA e ≠ i.val) ∧
      (∀ e₁ ∈ A, ∀ e₂ ∈ A, e₁.1 = e₂.1 → cA e₁ = cA e₂ → e₁ = e₂) ∧
      (∀ e₁ ∈ A, ∀ e₂ ∈ A, e₁.2 = e₂.2 → cA e₁ = cA e₂ → e₁ = e₂) := by
  classical
  let L : Fin p × Fin p → Finset ℕ := fun e =>
    (Finset.range (k + min (r e.1.val) (r e.2.val))) \
      ((U e.1).image Fin.val ∪ (U e.2).image Fin.val)
  have hL_ge : ∀ e ∈ A, p ≤ (L e).card := by
    intro ⟨t, u⟩ _
    have hcases := galvin_list_size_gt_p (k : ℤ) (p : ℤ) (r t.val : ℤ) (r u.val : ℤ)
      (by exact_mod_cast hp_le_k) (by exact_mod_cast hr_pos t) (by exact_mod_cast hr_pos u)
      (by have := hr_lt_k t; have := hr_pos t; omega)
      (by have := hr_lt_k u; have := hr_pos u; omega)
    have hUt_card : ((U t).image Fin.val).card = r t.val - p := by
      rw [Finset.card_image_of_injective _ Fin.val_injective, hU_card t]
    have hUu_card : ((U u).image Fin.val).card = r u.val - p := by
      rw [Finset.card_image_of_injective _ Fin.val_injective, hU_card u]
    have hUt_sub : (U t).image Fin.val ⊆ Finset.range k := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact Finset.mem_range.mpr i.isLt
    have hUu_sub : (U u).image Fin.val ⊆ Finset.range k := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact Finset.mem_range.mpr i.isLt
    by_cases ht : p < r t.val <;> by_cases hu : p < r u.val
    · let hi := (Finset.range (k + min (r t.val) (r u.val))).filter fun x => k ≤ x
      have hhi_sub : hi ⊆ L (t, u) := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxr, hxk⟩
        refine Finset.mem_sdiff.mpr ⟨hxr, fun hmem => ?_⟩
        rcases Finset.mem_union.mp hmem with h1 | h2
        · have := Finset.mem_range.mp (hUt_sub h1); omega
        · have := Finset.mem_range.mp (hUu_sub h2); omega
      have hhi_card : hi.card = min (r t.val) (r u.val) := by
        have hbij : hi.card = (Finset.range (min (r t.val) (r u.val))).card := by
          refine Finset.card_bij (fun x _ => x - k) ?_ ?_ ?_
          · intro x hx
            rcases Finset.mem_filter.mp hx with ⟨hxr, hxk⟩
            rw [Finset.mem_range] at hxr ⊢; omega
          · intro x₁ h1 x₂ h2 heq
            have h1' := (Finset.mem_filter.mp h1).2
            have h2' := (Finset.mem_filter.mp h2).2
            omega
          · intro y hy
            rw [Finset.mem_range] at hy
            exact ⟨k +
                y, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
        rw [hbij, Finset.card_range]
      have hge1 := hcases.1 ⟨by exact_mod_cast ht, by exact_mod_cast hu⟩
      have hle_c := Finset.card_le_card hhi_sub
      omega
    · have hUu_emp : U u = ∅ := Finset.card_eq_zero.mp (by rw [hU_card u]; omega)
      have hsub_rng : (U t).image Fin.val ⊆ Finset.range (k + min (r t.val) (r u.val)) :=
        hUt_sub.trans (Finset.range_mono (Nat.le_add_right _ _))
      have hcardL : (L (t, u)).card = k + min (r t.val) (r u.val) - (r t.val - p) := by
        simp only [L, hUu_emp, Finset.image_empty, Finset.union_empty]
        rw [Finset.card_sdiff_of_subset hsub_rng, Finset.card_range, hUt_card]
      have hge2 := hcases.2.1 ⟨by exact_mod_cast ht, by omega⟩
      have hmin_eq : min (r t.val) (r u.val) = r u.val := min_eq_right (by omega)
      rw [hcardL, hmin_eq]; omega
    · have hUt_emp : U t = ∅ := Finset.card_eq_zero.mp (by rw [hU_card t]; omega)
      have hsub_rng : (U u).image Fin.val ⊆ Finset.range (k + min (r t.val) (r u.val)) :=
        hUu_sub.trans (Finset.range_mono (Nat.le_add_right _ _))
      have hcardL : (L (t, u)).card = k + min (r t.val) (r u.val) - (r u.val - p) := by
        simp only [L, hUt_emp, Finset.image_empty, Finset.empty_union]
        rw [Finset.card_sdiff_of_subset hsub_rng, Finset.card_range, hUu_card]
      have hge3 := hcases.2.2.1 ⟨by omega, by exact_mod_cast hu⟩
      have hmin_eq : min (r t.val) (r u.val) = r t.val := min_eq_left (by omega)
      rw [hcardL, hmin_eq]; omega
    · have hUt_emp : U t = ∅ := Finset.card_eq_zero.mp (by rw [hU_card t]; omega)
      have hUu_emp : U u = ∅ := Finset.card_eq_zero.mp (by rw [hU_card u]; omega)
      have hcardL : (L (t, u)).card = k + min (r t.val) (r u.val) := by
        simp only [L, hUt_emp, hUu_emp, Finset.image_empty, Finset.union_empty, Finset.sdiff_empty,
          Finset.card_range]
      have hge4 := hcases.2.2.2 ⟨by omega, by omega⟩
      rw [hcardL]; omega
  have hrow_A : ∀ t : Fin p, (A.filter fun e => e.1 = t).card ≤ p := by
    intro t
    calc (A.filter fun e => e.1 = t).card
        ≤ (Finset.univ.filter fun e : Fin p × Fin p => e.1 = t).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      _ = p := by
          have hbij : (Finset.univ.filter fun e : Fin p × Fin p => e.1 = t).card =
              (Finset.univ : Finset (Fin p)).card := by
            refine Finset.card_bij (fun e _ => e.2) (fun _ _ => Finset.mem_univ _) ?_ ?_
            · intro e₁ h1 e₂ h2 h2eq
              exact Prod.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
                  h2eq
            · intro u _; exact ⟨(t, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
          rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hcol_A : ∀ u : Fin p, (A.filter fun e => e.2 = u).card ≤ p := by
    intro u
    calc (A.filter fun e => e.2 = u).card
        ≤ (Finset.univ.filter fun e : Fin p × Fin p => e.2 = u).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      _ = p := by
          have hbij : (Finset.univ.filter fun e : Fin p × Fin p => e.2 = u).card =
              (Finset.univ : Finset (Fin p)).card := by
            refine Finset.card_bij (fun e _ => e.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
            · intro e₁ h1 e₂ h2 h1eq
              exact Prod.ext h1eq ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp
                  h2).2.symm)
            · intro t _; exact ⟨(t, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
          rw [hbij, Finset.card_univ, Fintype.card_fin]
  obtain ⟨cA, hcA_mem, hcA_row, hcA_col⟩ := galvin_list_edge_coloring A p L hrow_A hcol_A hL_ge
  refine ⟨cA, ?_, ?_, ?_, hcA_row, hcA_col⟩
  · intro e he; exact Finset.mem_range.mp (Finset.mem_sdiff.mp (hcA_mem e he)).1
  · intro e he i hi heq
    have hnot := (Finset.mem_sdiff.mp (hcA_mem e he)).2
    exact hnot (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hi, heq.symm⟩))
  · intro e he i hi heq
    have hnot := (Finset.mem_sdiff.mp (hcA_mem e he)).2
    exact hnot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi, heq.symm⟩))

/-- Step 4 prefix-shift identity for truncated and overflow remainders. -/
private lemma step4_shift_sum {p : ℕ} (r : ℕ → ℕ)
    (hanti_r : ∀ t₁ t₂ : Fin p, t₁.val ≤ t₂.val → r t₂.val ≤ r t₁.val)
    (s : ℕ) :
    let q1 := (Finset.univ.filter fun t : Fin p => p < r t.val).card
    (∑ t ∈ Finset.univ.filter (fun t : Fin p => t.val < s), min (r t.val) p) +
    (∑ t : Fin p, (r t.val - p)) + (max s q1 - s) * p =
    ∑ t ∈ Finset.univ.filter (fun t : Fin p => t.val < max s q1), r t.val := by
  classical
  intro q1
  let r_tilde : Fin p → ℕ := fun t => min (r t.val) p
  let e : Fin p → ℕ := fun t => r t.val - p
  have hq1_le_p : q1 ≤ p := by
    have := Finset.card_le_univ (Finset.univ.filter fun t : Fin p => p < r t.val)
    simpa [q1] using this
  have hq1_iff : ∀ t : Fin p, p < r t.val ↔ t.val < q1 := antitone_gt_prefix r hanti_r
  have he_eq : ∑ t : Fin p, e t =
      ∑ t ∈ Finset.univ.filter (fun t : Fin p => t.val < q1), e t := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
    have hnot : ¬ p < r t.val := by rw [hq1_iff t]; simpa using ht
    dsimp [e]; omega
  change (∑ t ∈ Finset.univ.filter (fun t : Fin p => t.val < s), r_tilde t) +
    (∑ t : Fin p, e t) + (max s q1 - s) * p =
    ∑ t ∈ Finset.univ.filter (fun t : Fin p => t.val < max s q1), r t.val
  rw [he_eq]
  by_cases hsq : s ≤ q1
  · rw [max_eq_right hsq]
    let P1 := Finset.univ.filter fun t : Fin p => t.val < s
    let P2 := Finset.univ.filter fun t : Fin p => s ≤ t.val ∧ t.val < q1
    let PQ := Finset.univ.filter fun t : Fin p => t.val < q1
    have hPQ_union : PQ = P1 ∪ P2 := by
      ext t
      simp only [PQ, P1, P2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hdisj : Disjoint P1 P2 := by
      rw [Finset.disjoint_left]; intro t h1 h2
      simp only [P1, P2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hP2_card : P2.card = q1 - s := by
      have hbij : P2.card = (Finset.range (q1 - s)).card := by
        refine Finset.card_bij (fun t _ => t.val - s) ?_ ?_ ?_
        · intro t ht; simp only [P2, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          rw [Finset.mem_range]; omega
        · intro t₁ h1 t₂ h2 heq
          simp only [P2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact Fin.ext (by omega)
        · intro x hx
          rw [Finset.mem_range] at hx
          exact ⟨⟨s + x, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by dsimp only; omega⟩, by dsimp only; omega⟩
      rw [hbij, Finset.card_range]
    have hmul : (q1 - s) * p = ∑ _t ∈ P2, p := by rw [Finset.sum_const, smul_eq_mul, hP2_card]
    change (∑ t ∈ P1, r_tilde t) + (∑ t ∈ PQ, e t) + (q1 - s) * p = ∑ t ∈ PQ, r t.val
    rw [hmul, hPQ_union, Finset.sum_union hdisj, Finset.sum_union hdisj]
    have h1 : (∑ t ∈ P1, r_tilde t) + (∑ t ∈ P1, e t) = ∑ t ∈ P1, r t.val := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by dsimp [r_tilde, e]; omega
    have h2 : (∑ t ∈ P2, e t) + (∑ _t ∈ P2, p) = ∑ t ∈ P2, r t.val := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hlt : t.val < q1 := (Finset.mem_filter.mp ht).2.2
      have hgt : p < r t.val := (hq1_iff t).mpr hlt
      dsimp [e]; omega
    omega
  · have hqs : q1 ≤ s := Nat.le_of_not_le hsq
    rw [max_eq_left hqs, Nat.sub_self, zero_mul, add_zero]
    let P1 := Finset.univ.filter fun t : Fin p => t.val < q1
    let P2 := Finset.univ.filter fun t : Fin p => q1 ≤ t.val ∧ t.val < s
    let PS := Finset.univ.filter fun t : Fin p => t.val < s
    have hPS_union : PS = P1 ∪ P2 := by
      ext t
      simp only [PS, P1, P2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hdisj : Disjoint P1 P2 := by
      rw [Finset.disjoint_left]; intro t h1 h2
      simp only [P1, P2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    change (∑ t ∈ PS, r_tilde t) + ∑ t ∈ P1, e t = ∑ t ∈ PS, r t.val
    rw [hPS_union, Finset.sum_union hdisj, Finset.sum_union hdisj]
    have h1 : (∑ t ∈ P1, r_tilde t) + (∑ t ∈ P1, e t) = ∑ t ∈ P1, r t.val := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by dsimp [r_tilde, e]; omega
    have h2 : ∑ t ∈ P2, r_tilde t = ∑ t ∈ P2, r t.val := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have hge : q1 ≤ t.val := (Finset.mem_filter.mp ht).2.1
      have hnot : ¬ p < r t.val := by rw [hq1_iff t]; omega
      dsimp [r_tilde]; omega
    omega

/-- Step 4: Exact Red-cell budget `A_card + 2 * ∑ e + k * (ell - k) ≤ |R(μ)|`. -/
private lemma step4_red_budget (μ : YoungDiagram) (ell k p A_card s1 s2 : ℕ)
    (hell_eq : ell = μ.colLen 0) (hk_eq : k = μ.rowLen (ell - 1)) (hp_eq : p = μ.rowLen k - k)
    (hdom : Dominates μ μ.transpose)
    (hk_lt_ell : k < ell)
    (hs1 : s1 ≤ p) (hs2 : s2 ≤ p)
    (hA_bound : A_card + s1 * s2 ≤
      (∑ t ∈ Finset.univ.filter (fun t : Fin p => t.val < s1), min (μ.colLen (k + t.val) - k) p) +
      (∑ u ∈ Finset.univ.filter (fun u : Fin p => u.val < s2), min (μ.colLen (k + u.val) - k) p)) :
    A_card + 2 * (∑ t : Fin p, ((μ.colLen (k + t.val) - k) - p)) + k * (ell - k) ≤
      (∑ i ∈ Finset.range ell, μ.rowLen i) - k * ell := by
  classical
  let h : ℕ → ℕ := fun t => μ.colLen (k + t)
  let r : ℕ → ℕ := fun t => h t - k
  let r_tilde : Fin p → ℕ := fun t => min (r t.val) p
  let e : Fin p → ℕ := fun t => r t.val - p
  let q1 := (Finset.univ.filter fun t : Fin p => p < r t.val).card
  have hq1_le_p : q1 ≤ p := by
    have := Finset.card_le_univ (Finset.univ.filter fun t : Fin p => p < r t.val)
    simpa [q1] using this
  have hanti_r : ∀ t₁ t₂ : Fin p, t₁.val ≤ t₂.val → r t₂.val ≤ r t₁.val := fun t₁ t₂ hle =>
    Nat.sub_le_sub_right (colLen_le_of_le μ (by omega)) k
  have hshift : ∀ s : ℕ, s ≤ p →
      (∑ t ∈ Finset.univ.filter (fun t : Fin p => t.val < s), r_tilde t) +
      (∑ t : Fin p, e t) + (max s q1 - s) * p =
      ∑ t ∈ Finset.univ.filter (fun t : Fin p => t.val < max s q1), r t.val := fun s _ =>
    step4_shift_sum r hanti_r s
  set s1' := max s1 q1
  set s2' := max s2 q1
  have hs1'_le : s1' ≤ p := max_le hs1 hq1_le_p
  have hs2'_le : s2' ≤ p := max_le hs2 hq1_le_p
  have hr_sum_eq : ∀ s' : ℕ, s' ≤ p →
      (∑ t ∈ Finset.univ.filter (fun t : Fin p => t.val < s'), r t.val) + k * ell + k * s' =
        ∑ i ∈ Finset.range ell, min (μ.rowLen i) (k + s') := by
    intro s' hs'
    have hcol_sum : ∑ j ∈ Finset.range (k + s'), μ.colLen j =
        ∑ i ∈ Finset.range ell, min (μ.rowLen i) (k + s') := by
      rw [hell_eq]; exact sum_colLen_eq_sum_min_rowLen μ (k + s')
    rw [← hcol_sum, Finset.sum_range_add]
    have hfirst : ∑ j ∈ Finset.range k, μ.colLen j = k * ell := by
      have heq : ∀ j ∈ Finset.range k, μ.colLen j = ell := by
        intro j hj
        apply le_antisymm (hell_eq ▸ colLen_le_of_le μ (Nat.zero_le j))
        have hmem : (ell - 1, j) ∈ μ :=
            YoungDiagram.mem_iff_lt_rowLen.mpr (hk_eq ▸ Finset.mem_range.mp hj)
        have hlt : ell - 1 < μ.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hmem
        omega
      rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hsecond : (∑ t ∈ Finset.univ.filter (fun t : Fin p => t.val < s'), r t.val) + k * s' =
        ∑ j ∈ Finset.range s', μ.colLen (k + j) := by
      have hbij : ∑ t ∈ Finset.univ.filter (fun t : Fin p => t.val < s'), r t.val =
          ∑ j ∈ Finset.range s', r j := by
        refine Finset.sum_bij (fun t _ => t.val) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro t ht; exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
        · intro t₁ _ t₂ _ heq; exact Fin.ext heq
        · intro j hj; exact ⟨⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hs'⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩
      rw [hbij]
      have hks : k * s' = ∑ _j ∈ Finset.range s', k := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
      rw [hks, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjp : j < p := lt_of_lt_of_le (Finset.mem_range.mp hj) hs'
      have hkj : k + j < μ.rowLen k := by omega
      have hlt_col : k < μ.colLen (k + j) := by
        rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]; exact hkj
      dsimp [r, h]; omega
    omega
  let lam : Fin ell → ℕ := fun i => μ.rowLen i.val
  have hdom_a : (∑ i : Fin ell, min (lam i) (k + s1')) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin ell => i.val < k + s1'), lam i := by
    have hd := hdom (k + s1')
    have hlhs : ∑ j ∈ Finset.range (k + s1'), μ.transpose.rowLen j =
        ∑ i : Fin ell, min (lam i) (k + s1') := by
      simp_rw [YoungDiagram.rowLen_transpose]
      rw [sum_colLen_eq_sum_min_rowLen, ← hell_eq, ← Fin.sum_univ_eq_sum_range]
    have hrhs : ∑ i ∈ Finset.range (k + s1'), μ.rowLen i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin ell => i.val < k + s1'), lam i := by
      have hsub_sum : ∑ i ∈ Finset.range (k + s1'), μ.rowLen i =
          ∑ i ∈ Finset.range (min ell (k + s1')), μ.rowLen i := by
        by_cases hle : k + s1' ≤ ell
        · rw [min_eq_right hle]
        · rw [min_eq_left (Nat.le_of_not_le hle)]
          symm
          refine Finset.sum_subset (Finset.range_mono (Nat.le_of_not_le hle)) fun i _ hi => ?_
          rw [Finset.mem_range] at hi
          exact rowLen_eq_zero_of_ge_colLen μ (hell_eq ▸ Nat.le_of_not_lt hi)
      rw [hsub_sum]
      refine Finset.sum_bij (fun i hi => ⟨i,
          lt_of_lt_of_le (Finset.mem_range.mp hi) (min_le_left _ _)⟩) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            lt_of_lt_of_le (Finset.mem_range.mp hi) (min_le_right _ _)⟩
      · intro i₁ _ i₂ _ heq; exact congrArg Fin.val heq
      · intro i hi
        exact ⟨i.val, Finset.mem_range.mpr (lt_min i.isLt (Finset.mem_filter.mp hi).2), Fin.ext rfl⟩
    rw [hlhs, hrhs] at hd; exact hd
  have htwo := dominance_two_prefix_bound lam (k + s1') (k + s2') hdom_a
  -- Assemble the integer chain cleanly using named `ℕ` totals (zero `push_cast` sum-expansion
  -- mismatch!)
  set S_rt1 : ℕ := ∑ t ∈ Finset.univ.filter (fun t : Fin p => t.val < s1), r_tilde t
  set S_rt2 : ℕ := ∑ u ∈ Finset.univ.filter (fun u : Fin p => u.val < s2), r_tilde u
  set S_e : ℕ := ∑ t : Fin p, e t
  set S_r1' : ℕ := ∑ t ∈ Finset.univ.filter (fun t : Fin p => t.val < s1'), r t.val
  set S_r2' : ℕ := ∑ t ∈ Finset.univ.filter (fun t : Fin p => t.val < s2'), r t.val
  set Pa : ℕ := ∑ i ∈ Finset.range ell, min (μ.rowLen i) (k + s1')
  set Pb : ℕ := ∑ i ∈ Finset.range ell, min (μ.rowLen i) (k + s2')
  set tot : ℕ := ∑ i ∈ Finset.range ell, μ.rowLen i
  have hPa_eq : ∑ i : Fin ell, min (lam i) (k + s1') = Pa :=
    Fin.sum_univ_eq_sum_range (fun i => min (μ.rowLen i) (k + s1')) ell
  have hPb_eq : ∑ i : Fin ell, min (lam i) (k + s2') = Pb :=
    Fin.sum_univ_eq_sum_range (fun i => min (μ.rowLen i) (k + s2')) ell
  have htot_eq : ∑ i : Fin ell, lam i = tot :=
    Fin.sum_univ_eq_sum_range (fun i => μ.rowLen i) ell
  have htwo' : Pa + Pb ≤ tot + (k + s1') * (k + s2') := by rwa [hPa_eq, hPb_eq, htot_eq] at htwo
  have hsh1 : S_rt1 + S_e + (s1' - s1) * p = S_r1' := hshift s1 hs1
  have hsh2 : S_rt2 + S_e + (s2' - s2) * p = S_r2' := hshift s2 hs2
  have hrs1 : S_r1' + k * ell + k * s1' = Pa := hr_sum_eq s1' hs1'_le
  have hrs2 : S_r2' + k * ell + k * s2' = Pb := hr_sum_eq s2' hs2'_le
  have htot_ge : k * ell ≤ tot := by
    calc k * ell = ∑ _i ∈ Finset.range ell, k := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
      _ ≤ tot := Finset.sum_le_sum fun i hi =>
          hk_eq ▸ rowLen_le_of_le μ (by rw [Finset.mem_range] at hi; omega)
  have hbud := budget_cap_sub_ge (p : ℤ) (q1 : ℤ) (s1 : ℤ) (s2 : ℤ)
    (by exact_mod_cast hs1) (by exact_mod_cast hs2) (by exact_mod_cast hq1_le_p)
  have hcancel := budget_cancellation_step4 (k : ℤ) (ell : ℤ) (s1' : ℤ) (s2' : ℤ)
    (Pa : ℤ) (Pb : ℤ) (tot : ℤ) (by exact_mod_cast htwo')
  have hA_z : (A_card : ℤ) + (s1 : ℤ) * (s2 : ℤ) ≤ (S_rt1 : ℤ) + (S_rt2 : ℤ) := by
    exact_mod_cast hA_bound
  have hsh1_z : (S_rt1 : ℤ) + (S_e : ℤ) + ((s1' : ℤ) - (s1 : ℤ)) * (p : ℤ) = (S_r1' : ℤ) := by
    have hle : s1 ≤ s1' := le_max_left s1 q1
    zify [hle] at hsh1; exact hsh1
  have hsh2_z : (S_rt2 : ℤ) + (S_e : ℤ) + ((s2' : ℤ) - (s2 : ℤ)) * (p : ℤ) = (S_r2' : ℤ) := by
    have hle : s2 ≤ s2' := le_max_left s2 q1
    zify [hle] at hsh2; exact hsh2
  have hrs1_z : (S_r1' : ℤ) + (k : ℤ) * (ell : ℤ) + (k : ℤ) * (s1' : ℤ) = (Pa : ℤ) := by
    exact_mod_cast hrs1
  have hrs2_z : (S_r2' : ℤ) + (k : ℤ) * (ell : ℤ) + (k : ℤ) * (s2' : ℤ) = (Pb : ℤ) := by
    exact_mod_cast hrs2
  have hmax1 : max (s1 : ℤ) (q1 : ℤ) = (s1' : ℤ) := by exact_mod_cast rfl
  have hmax2 : max (s2 : ℤ) (q1 : ℤ) = (s2' : ℤ) := by exact_mod_cast rfl
  dsimp only at hbud
  rw [hmax1, hmax2] at hbud
  have hgoal_z : (A_card : ℤ) + 2 * (S_e : ℤ) + (k : ℤ) * ((ell : ℤ) - (k : ℤ)) ≤
      (tot : ℤ) - (k : ℤ) * (ell : ℤ) := by
    linarith
  have hkle : k ≤ ell := le_of_lt hk_lt_ell
  change A_card + 2 * S_e + k * (ell - k) ≤ tot - k * ell
  zify [hkle, htot_ge]
  exact hgoal_z

/-- Exact cardinality of the right-block edge set `R_edges`. -/
private lemma rightEdges_card (μ : YoungDiagram) (ell n k m : ℕ)
    (hn_eq : n = μ.rowLen 0) (hk_eq : k = μ.rowLen (ell - 1)) (hm_eq : m = n - k) :
    (Finset.univ.filter fun e : Fin ell × Fin m => k + e.2.val < μ.rowLen e.1.val).card =
      (∑ i ∈ Finset.range ell, μ.rowLen i) - k * ell := by
  classical
  let R_edges : Finset (Fin ell × Fin m) :=
    Finset.univ.filter fun e => k + e.2.val < μ.rowLen e.1.val
  have hpart : R_edges =
      Finset.univ.biUnion fun i : Fin ell => R_edges.filter fun e => e.1 = i := by
    ext e; simp
  change R_edges.card = (∑ i ∈ Finset.range ell, μ.rowLen i) - k * ell
  rw [hpart, Finset.card_biUnion]
  · have hrow_c : ∀ i : Fin ell, (R_edges.filter fun e => e.1 = i).card = μ.rowLen i.val - k := by
      intro i
      have hbij : (R_edges.filter fun e => e.1 = i).card =
          (Finset.range (μ.rowLen i.val - k)).card := by
        refine Finset.card_bij (fun e _ => e.2.val) ?_ ?_ ?_
        · intro e he
          rcases Finset.mem_filter.mp he with ⟨heR, hei⟩
          have hlt : k + e.2.val < μ.rowLen e.1.val := (Finset.mem_filter.mp heR).2
          rw [hei] at hlt
          rw [Finset.mem_range]; omega
        · intro e₁ h1 e₂ h2 h2eq
          exact Prod.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
            (Fin.ext h2eq)
        · intro x hx
          rw [Finset.mem_range] at hx
          have hxm : x < m := by
            have : μ.rowLen i.val ≤ n := hn_eq ▸ rowLen_le_of_le μ (Nat.zero_le _); omega
          exact ⟨(i, ⟨x, hxm⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by dsimp only; omega⟩, rfl⟩, rfl⟩
      rw [hbij, Finset.card_range]
    simp_rw [hrow_c]
    have hadd : (∑ i : Fin ell, (μ.rowLen i.val - k)) + k * ell =
        ∑ i ∈ Finset.range ell, μ.rowLen i := by
      have hkell : k * ell = ∑ _i : Fin ell, k := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      rw [hkell, ← Finset.sum_add_distrib, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ =>
        Nat.sub_add_cancel (hk_eq ▸ rowLen_le_of_le μ (by omega))
    omega
  · intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro e h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-- Cardinality, pairwise disjointness, and right-block containment of `ZA`, `ZB`, `ZC`. -/
private lemma redSet_Z_props (μ : YoungDiagram) (ell k m p : ℕ)
    (hk_lt_ell : k < ell) (hp_le_m : p ≤ m)
    (A : Finset (Fin p × Fin p))
    (M' : Fin p → Finset (Fin k × Fin (m - p)))
    (cA : Fin p × Fin p → ℕ)
    (mkCellA : (x : Fin p × Fin p) → x ∈ A → Fin ell × Fin m)
    (hmk1 : ∀ x hx, (mkCellA x hx).1.val = cA x)
    (hmk2 : ∀ x hx, (mkCellA x hx).2.val = x.2.val)
    (hcA_lt : ∀ x ∈ A, cA x < k + min (μ.colLen (k + x.1.val) - k) (μ.colLen (k + x.2.val) - k))
    (hcA_notUu : ∀ x ∈ A, ∀ i ∈ (M' x.2).image Prod.fst, cA x ≠ i.val)
    (hcA_col : ∀ e₁ ∈ A, ∀ e₂ ∈ A, e₁.2 = e₂.2 → cA e₁ = cA e₂ → e₁ = e₂)
    (hM'_card : ∀ t : Fin p, (M' t).card = (μ.colLen (k + t.val) - k) - p)
    (hM'_match : ∀ t : Fin p, IsBipartiteMatching (M' t))
    (hM'_disj : ∀ t₁ t₂ : Fin p, t₁ ≠ t₂ → Disjoint (M' t₁) (M' t₂))
    (hM'_Hfull : ∀ t : Fin p, ∀ x ∈ M' t, x.1.val < μ.colLen (k + (p + x.2.val)))
    (hr_pos : ∀ t : Fin p, 1 ≤ μ.colLen (k + t.val) - k)
    (hh_eq_kr : ∀ t : Fin p, μ.colLen (k + t.val) = k + (μ.colLen (k + t.val) - k)) :
    let ZA : Finset (Fin ell × Fin m) := A.attach.image fun x => mkCellA x.val x.property
    let ZB : Finset (Fin ell × Fin m) :=
      Finset.univ.biUnion fun t : Fin p => (M' t).image fun x =>
        (⟨x.1.val, lt_trans x.1.isLt hk_lt_ell⟩, ⟨p + x.2.val, by omega⟩)
    let ZC : Finset (Fin ell × Fin m) :=
      Finset.univ.biUnion fun t : Fin p => (M' t).image fun x =>
        (⟨x.1.val, lt_trans x.1.isLt hk_lt_ell⟩, ⟨t.val, lt_of_lt_of_le t.isLt hp_le_m⟩)
    let R_edges : Finset (Fin ell × Fin m) :=
      Finset.univ.filter fun e => k + e.2.val < μ.rowLen e.1.val
    ZA.card = A.card ∧
    ZB.card = ∑ t : Fin p, ((μ.colLen (k + t.val) - k) - p) ∧
    ZC.card = ∑ t : Fin p, ((μ.colLen (k + t.val) - k) - p) ∧
    Disjoint ZA ZB ∧ Disjoint ZC ZB ∧ Disjoint ZA ZC ∧
    ((ZA ∪ ZB) ∪ ZC) ⊆ R_edges := by
  classical
  intro ZA ZB ZC R_edges
  have hZA_card : ZA.card = A.card := by
    have hinj : Function.Injective (fun x : {x // x ∈ A} => mkCellA x.val x.property) := by
      intro ⟨x₁, h1⟩ ⟨x₂, h2⟩ hEq
      have hfst : cA x₁ = cA x₂ := by
        rw [← hmk1 x₁ h1, ← hmk1 x₂ h2]; exact congrArg (fun z : Fin ell × Fin m => z.1.val) hEq
      have hsnd : x₁.2 = x₂.2 := Fin.ext (by
        rw [← hmk2 x₁ h1, ← hmk2 x₂ h2]; exact congrArg (fun z : Fin ell × Fin m => z.2.val) hEq)
      exact Subtype.ext (hcA_col x₁ h1 x₂ h2 hsnd hfst)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
  have hZB_card : ZB.card = ∑ t : Fin p, ((μ.colLen (k + t.val) - k) - p) := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun t _ => ?_
      have hinj : Function.Injective (fun x : Fin k × Fin (m - p) =>
          ((⟨x.1.val, lt_trans x.1.isLt hk_lt_ell⟩ : Fin ell),
           (⟨p + x.2.val, by omega⟩ : Fin m))) := by
        intro x₁ x₂ hEq
        have h1 : x₁.1 = x₂.1 := Fin.ext (congrArg (fun z : Fin ell × Fin m => z.1.val) hEq)
        have h2v := congrArg (fun z : Fin ell × Fin m => z.2.val) hEq
        dsimp only at h2v
        exact Prod.ext h1 (Fin.ext (by omega))
      rw [Finset.card_image_of_injective _ hinj, hM'_card t]
    · intro t₁ _ t₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨x₁, hx1, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨x₂, hx2, hEq⟩
      have h1 : x₁.1 = x₂.1 := Fin.ext (congrArg (fun w : Fin ell × Fin m => w.1.val) hEq).symm
      have h2v := congrArg (fun w : Fin ell × Fin m => w.2.val) hEq
      dsimp only at h2v
      exact Finset.disjoint_left.mp (hM'_disj t₁ t₂ hne) hx1
        (Prod.ext h1 (Fin.ext (by omega)) ▸ hx2)
  have hZC_card : ZC.card = ∑ t : Fin p, ((μ.colLen (k + t.val) - k) - p) := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun t _ => ?_
      have hinj : Set.InjOn (fun x : Fin k × Fin (m - p) =>
          ((⟨x.1.val, lt_trans x.1.isLt hk_lt_ell⟩ : Fin ell),
           (⟨t.val, lt_of_lt_of_le t.isLt hp_le_m⟩ : Fin m))) (M' t) := by
        intro x₁ h1 x₂ h2 hEq
        exact (hM'_match t).1 x₁ h1 x₂ h2
          (Fin.ext (congrArg (fun z : Fin ell × Fin m => z.1.val) hEq))
      rw [Finset.card_image_of_injOn hinj, hM'_card t]
    · intro t₁ _ t₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨_, _, hEq⟩
      exact hne (Fin.ext (congrArg (fun w : Fin ell × Fin m => w.2.val) hEq).symm)
  have hdisj_AB : Disjoint ZA ZB := by
    rw [Finset.disjoint_left]; intro z hzA hzB
    rcases Finset.mem_image.mp hzA with ⟨⟨x, hx⟩, _, rfl⟩
    rcases Finset.mem_biUnion.mp hzB with ⟨t, _, hzt⟩
    rcases Finset.mem_image.mp hzt with ⟨y, _, hEq⟩
    have hsnd := congrArg (fun w : Fin ell × Fin m => w.2.val) hEq
    rw [hmk2 x hx] at hsnd; dsimp only at hsnd; omega
  have hdisj_CB : Disjoint ZC ZB := by
    rw [Finset.disjoint_left]; intro z hzC hzB
    rcases Finset.mem_biUnion.mp hzC with ⟨t₁, _, hz1⟩
    rcases Finset.mem_image.mp hz1 with ⟨_, _, rfl⟩
    rcases Finset.mem_biUnion.mp hzB with ⟨t₂, _, hz2⟩
    rcases Finset.mem_image.mp hz2 with ⟨_, _, hEq⟩
    have hsnd := congrArg (fun w : Fin ell × Fin m => w.2.val) hEq
    dsimp only at hsnd; omega
  have hdisj_AC : Disjoint ZA ZC := by
    rw [Finset.disjoint_left]; intro z hzA hzC
    rcases Finset.mem_image.mp hzA with ⟨⟨x, hx⟩, _, rfl⟩
    rcases Finset.mem_biUnion.mp hzC with ⟨t, _, hzt⟩
    rcases Finset.mem_image.mp hzt with ⟨y, hy, hEq⟩
    have hfst : y.1.val = cA x := by
      have h := congrArg (fun w : Fin ell × Fin m => w.1.val) hEq
      rw [hmk1 x hx] at h; exact h
    have hsnd : t = x.2 := Fin.ext (by
      have h := congrArg (fun w : Fin ell × Fin m => w.2.val) hEq
      rw [hmk2 x hx] at h; exact h)
    subst hsnd
    exact hcA_notUu x hx y.1 (Finset.mem_image.mpr ⟨y, hy, rfl⟩) hfst.symm
  have hZ_sub_R : (ZA ∪ ZB) ∪ ZC ⊆ R_edges := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzAB | hzC
    · rcases Finset.mem_union.mp hzAB with hzA | hzB
      · rcases Finset.mem_image.mp hzA with ⟨⟨x, hx⟩, _, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen, hmk1 x hx, hmk2 x hx]
        have h1 := hcA_lt x hx; have h2 := min_le_right (μ.colLen (k + x.1.val) - k)
          (μ.colLen (k + x.2.val) - k)
        have h3 := hh_eq_kr x.2; omega
      · rcases Finset.mem_biUnion.mp hzB with ⟨t, _, hzt⟩
        rcases Finset.mem_image.mp hzt with ⟨y, hy, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only
        rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]
        exact hM'_Hfull t y hy
    · rcases Finset.mem_biUnion.mp hzC with ⟨t, _, hzt⟩
      rcases Finset.mem_image.mp hzt with ⟨y, hy, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only
      rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]
      have h1 := y.1.isLt; have h2 := hr_pos t; have h3 := hh_eq_kr t; omega
  exact ⟨hZA_card, hZB_card, hZC_card, hdisj_AB, hdisj_CB, hdisj_AC, hZ_sub_R⟩

/-- Row- and column-injectivity of `redSym` on `Z_edges = (ZA ∪ ZB) ∪ ZC`. -/
private lemma redSym_inj {ell k m p : ℕ}
    (hk_lt_ell : k < ell) (hp_le_m : p ≤ m)
    (A : Finset (Fin p × Fin p))
    (M' : Fin p → Finset (Fin k × Fin (m - p)))
    (cA : Fin p × Fin p → ℕ)
    (mkCellA : (x : Fin p × Fin p) → x ∈ A → Fin ell × Fin m)
    (hmk1 : ∀ x hx, (mkCellA x hx).1.val = cA x)
    (hmk2 : ∀ x hx, (mkCellA x hx).2.val = x.2.val)
    (hcA_notUt : ∀ x ∈ A, ∀ i ∈ (M' x.1).image Prod.fst, cA x ≠ i.val)
    (hcA_row : ∀ e₁ ∈ A, ∀ e₂ ∈ A, e₁.1 = e₂.1 → cA e₁ = cA e₂ → e₁ = e₂)
    (hM'_match : ∀ t : Fin p, IsBipartiteMatching (M' t))
    (hM'_disj : ∀ t₁ t₂ : Fin p, t₁ ≠ t₂ → Disjoint (M' t₁) (M' t₂))
    (redSym : Fin ell × Fin m → ℕ)
    (hredA_eq : ∀ x hx, redSym (mkCellA x hx) = k + x.1.val)
    (hredB_eq : ∀ (t : Fin p) (y : Fin k × Fin (m - p)), y ∈ M' t →
      redSym (⟨y.1.val, lt_trans y.1.isLt hk_lt_ell⟩, ⟨p + y.2.val, by omega⟩) = k + t.val)
    (hredC_eq : ∀ (t : Fin p) (y : Fin k × Fin (m - p)), y ∈ M' t →
      redSym (⟨y.1.val, lt_trans y.1.isLt hk_lt_ell⟩, ⟨t.val, lt_of_lt_of_le t.isLt hp_le_m⟩) =
        k + p + y.2.val) :
    let ZA : Finset (Fin ell × Fin m) := A.attach.image fun x => mkCellA x.val x.property
    let ZB : Finset (Fin ell × Fin m) :=
      Finset.univ.biUnion fun t : Fin p => (M' t).image fun x =>
        (⟨x.1.val, lt_trans x.1.isLt hk_lt_ell⟩, ⟨p + x.2.val, by omega⟩)
    let ZC : Finset (Fin ell × Fin m) :=
      Finset.univ.biUnion fun t : Fin p => (M' t).image fun x =>
        (⟨x.1.val, lt_trans x.1.isLt hk_lt_ell⟩, ⟨t.val, lt_of_lt_of_le t.isLt hp_le_m⟩)
    let Z_edges := (ZA ∪ ZB) ∪ ZC
    (∀ z₁ ∈ Z_edges, ∀ z₂ ∈ Z_edges, z₁.1 = z₂.1 → redSym z₁ = redSym z₂ → z₁ = z₂) ∧
    (∀ z₁ ∈ Z_edges, ∀ z₂ ∈ Z_edges, z₁.2 = z₂.2 → redSym z₁ = redSym z₂ → z₁ = z₂) := by
  classical
  intro ZA ZB ZC Z_edges
  constructor
  · intro z₁ hz1 z₂ hz2 hr hseq
    rcases Finset.mem_union.mp hz1 with h1AB | h1C <;>
      rcases Finset.mem_union.mp hz2 with h2AB | h2C
    · rcases Finset.mem_union.mp h1AB with h1A | h1B <;>
        rcases Finset.mem_union.mp h2AB with h2A | h2B
      · rcases Finset.mem_image.mp h1A with ⟨⟨x₁, hx1⟩, _, rfl⟩
        rcases Finset.mem_image.mp h2A with ⟨⟨x₂, hx2⟩, _, rfl⟩
        rw [hredA_eq x₁ hx1, hredA_eq x₂ hx2] at hseq
        have ht : x₁.1 = x₂.1 := Fin.ext (by omega)
        have hca : cA x₁ = cA x₂ := by
          rw [← hmk1 x₁ hx1, ← hmk1 x₂ hx2]; exact congrArg (Fin.val (n := ell)) hr
        have hx : x₁ = x₂ := hcA_row x₁ hx1 x₂ hx2 ht hca
        subst hx; rfl
      · rcases Finset.mem_image.mp h1A with ⟨⟨x₁, hx1⟩, _, rfl⟩
        rcases Finset.mem_biUnion.mp h2B with ⟨t₂, _, hz2'⟩
        rcases Finset.mem_image.mp hz2' with ⟨y₂, hy2, rfl⟩
        rw [hredA_eq x₁ hx1, hredB_eq t₂ y₂ hy2] at hseq
        have ht : t₂ = x₁.1 := Fin.ext (by omega)
        subst ht
        have hca : cA x₁ = y₂.1.val := by
          rw [← hmk1 x₁ hx1]; exact congrArg (Fin.val (n := ell)) hr
        exact absurd hca (hcA_notUt x₁ hx1 y₂.1 (Finset.mem_image.mpr ⟨y₂, hy2, rfl⟩))
      · rcases Finset.mem_biUnion.mp h1B with ⟨t₁, _, hz1'⟩
        rcases Finset.mem_image.mp hz1' with ⟨y₁, hy1, rfl⟩
        rcases Finset.mem_image.mp h2A with ⟨⟨x₂, hx2⟩, _, rfl⟩
        rw [hredB_eq t₁ y₁ hy1, hredA_eq x₂ hx2] at hseq
        have ht : t₁ = x₂.1 := Fin.ext (by omega)
        subst ht
        have hca : cA x₂ = y₁.1.val := by
          rw [← hmk1 x₂ hx2]; exact (congrArg (Fin.val (n := ell)) hr).symm
        exact absurd hca (hcA_notUt x₂ hx2 y₁.1 (Finset.mem_image.mpr ⟨y₁, hy1, rfl⟩))
      · rcases Finset.mem_biUnion.mp h1B with ⟨t₁, _, hz1'⟩
        rcases Finset.mem_image.mp hz1' with ⟨y₁, hy1, rfl⟩
        rcases Finset.mem_biUnion.mp h2B with ⟨t₂, _, hz2'⟩
        rcases Finset.mem_image.mp hz2' with ⟨y₂, hy2, rfl⟩
        rw [hredB_eq t₁ y₁ hy1, hredB_eq t₂ y₂ hy2] at hseq
        have ht : t₁ = t₂ := Fin.ext (by omega)
        subst ht
        have hy : y₁ = y₂ :=
          (hM'_match t₁).1 y₁ hy1 y₂ hy2 (Fin.ext (congrArg (Fin.val (n := ell)) hr))
        subst hy; rfl
    · rcases Finset.mem_biUnion.mp h2C with ⟨t₂, _, hz2'⟩
      rcases Finset.mem_image.mp hz2' with ⟨y₂, hy2, rfl⟩
      rw [hredC_eq t₂ y₂ hy2] at hseq
      rcases Finset.mem_union.mp h1AB with h1A | h1B
      · rcases Finset.mem_image.mp h1A with ⟨⟨x₁, hx1⟩, _, rfl⟩
        rw [hredA_eq x₁ hx1] at hseq; omega
      · rcases Finset.mem_biUnion.mp h1B with ⟨t₁, _, hz1'⟩
        rcases Finset.mem_image.mp hz1' with ⟨y₁, hy1, rfl⟩
        rw [hredB_eq t₁ y₁ hy1] at hseq; omega
    · rcases Finset.mem_biUnion.mp h1C with ⟨t₁, _, hz1'⟩
      rcases Finset.mem_image.mp hz1' with ⟨y₁, hy1, rfl⟩
      rw [hredC_eq t₁ y₁ hy1] at hseq
      rcases Finset.mem_union.mp h2AB with h2A | h2B
      · rcases Finset.mem_image.mp h2A with ⟨⟨x₂, hx2⟩, _, rfl⟩
        rw [hredA_eq x₂ hx2] at hseq; omega
      · rcases Finset.mem_biUnion.mp h2B with ⟨t₂, _, hz2'⟩
        rcases Finset.mem_image.mp hz2' with ⟨y₂, hy2, rfl⟩
        rw [hredB_eq t₂ y₂ hy2] at hseq; omega
    · rcases Finset.mem_biUnion.mp h1C with ⟨t₁, _, hz1'⟩
      rcases Finset.mem_image.mp hz1' with ⟨y₁, hy1, rfl⟩
      rcases Finset.mem_biUnion.mp h2C with ⟨t₂, _, hz2'⟩
      rcases Finset.mem_image.mp hz2' with ⟨y₂, hy2, rfl⟩
      rw [hredC_eq t₁ y₁ hy1, hredC_eq t₂ y₂ hy2] at hseq
      have hy1eq : y₁.1 = y₂.1 := Fin.ext (congrArg (Fin.val (n := ell)) hr)
      have hy : y₁ = y₂ := Prod.ext hy1eq (Fin.ext (by omega))
      have ht : t₁ = t₂ := by
        by_contra hne
        exact Finset.disjoint_left.mp (hM'_disj t₁ t₂ hne) hy1 (hy ▸ hy2)
      subst hy; subst ht; rfl
  · intro z₁ hz1 z₂ hz2 hc hseq
    rcases Finset.mem_union.mp hz1 with h1AB | h1C <;>
      rcases Finset.mem_union.mp hz2 with h2AB | h2C
    · rcases Finset.mem_union.mp h1AB with h1A | h1B <;>
        rcases Finset.mem_union.mp h2AB with h2A | h2B
      · rcases Finset.mem_image.mp h1A with ⟨⟨x₁, hx1⟩, _, rfl⟩
        rcases Finset.mem_image.mp h2A with ⟨⟨x₂, hx2⟩, _, rfl⟩
        rw [hredA_eq x₁ hx1, hredA_eq x₂ hx2] at hseq
        have hcol_val : x₁.2.val = x₂.2.val := by
          rw [← hmk2 x₁ hx1, ← hmk2 x₂ hx2]; exact congrArg (Fin.val (n := m)) hc
        have hx : x₁ = x₂ := Prod.ext (Fin.ext (by omega)) (Fin.ext hcol_val)
        subst hx; rfl
      · rcases Finset.mem_image.mp h1A with ⟨⟨x₁, hx1⟩, _, rfl⟩
        rcases Finset.mem_biUnion.mp h2B with ⟨t₂, _, hz2'⟩
        rcases Finset.mem_image.mp hz2' with ⟨y₂, _, rfl⟩
        have hv := congrArg (Fin.val (n := m)) hc; rw [hmk2 x₁ hx1] at hv; dsimp only at hv; omega
      · rcases Finset.mem_biUnion.mp h1B with ⟨t₁, _, hz1'⟩
        rcases Finset.mem_image.mp hz1' with ⟨y₁, _, rfl⟩
        rcases Finset.mem_image.mp h2A with ⟨⟨x₂, hx2⟩, _, rfl⟩
        have hv := congrArg (Fin.val (n := m)) hc; rw [hmk2 x₂ hx2] at hv; dsimp only at hv; omega
      · rcases Finset.mem_biUnion.mp h1B with ⟨t₁, _, hz1'⟩
        rcases Finset.mem_image.mp hz1' with ⟨y₁, hy1, rfl⟩
        rcases Finset.mem_biUnion.mp h2B with ⟨t₂, _, hz2'⟩
        rcases Finset.mem_image.mp hz2' with ⟨y₂, hy2, rfl⟩
        rw [hredB_eq t₁ y₁ hy1, hredB_eq t₂ y₂ hy2] at hseq
        have ht : t₁ = t₂ := Fin.ext (by omega)
        subst ht
        have hv := congrArg (Fin.val (n := m)) hc; dsimp only at hv
        have hy : y₁ = y₂ := (hM'_match t₁).2 y₁ hy1 y₂ hy2 (Fin.ext (by omega))
        subst hy; rfl
    · rcases Finset.mem_biUnion.mp h2C with ⟨t₂, _, hz2'⟩
      rcases Finset.mem_image.mp hz2' with ⟨y₂, hy2, rfl⟩
      rw [hredC_eq t₂ y₂ hy2] at hseq
      rcases Finset.mem_union.mp h1AB with h1A | h1B
      · rcases Finset.mem_image.mp h1A with ⟨⟨x₁, hx1⟩, _, rfl⟩
        rw [hredA_eq x₁ hx1] at hseq; omega
      · rcases Finset.mem_biUnion.mp h1B with ⟨t₁, _, hz1'⟩
        rcases Finset.mem_image.mp hz1' with ⟨y₁, hy1, rfl⟩
        rw [hredB_eq t₁ y₁ hy1] at hseq; omega
    · rcases Finset.mem_biUnion.mp h1C with ⟨t₁, _, hz1'⟩
      rcases Finset.mem_image.mp hz1' with ⟨y₁, hy1, rfl⟩
      rw [hredC_eq t₁ y₁ hy1] at hseq
      rcases Finset.mem_union.mp h2AB with h2A | h2B
      · rcases Finset.mem_image.mp h2A with ⟨⟨x₂, hx2⟩, _, rfl⟩
        rw [hredA_eq x₂ hx2] at hseq; omega
      · rcases Finset.mem_biUnion.mp h2B with ⟨t₂, _, hz2'⟩
        rcases Finset.mem_image.mp hz2' with ⟨y₂, hy2, rfl⟩
        rw [hredB_eq t₂ y₂ hy2] at hseq; omega
    · rcases Finset.mem_biUnion.mp h1C with ⟨t₁, _, hz1'⟩
      rcases Finset.mem_image.mp hz1' with ⟨y₁, hy1, rfl⟩
      rcases Finset.mem_biUnion.mp h2C with ⟨t₂, _, hz2'⟩
      rcases Finset.mem_image.mp hz2' with ⟨y₂, hy2, rfl⟩
      rw [hredC_eq t₁ y₁ hy1, hredC_eq t₂ y₂ hy2] at hseq
      have ht : t₁ = t₂ := Fin.ext (congrArg (Fin.val (n := m)) hc)
      subst ht
      have hy : y₁ = y₂ := (hM'_match t₁).2 y₁ hy1 y₂ hy2 (Fin.ext (by omega))
      subst hy; rfl

/-- Column and symbol red-cell lower bounds `≥ μ.colLen (k + u) - k` on `Z_edges`. -/
private lemma redSet_counts (μ : YoungDiagram) (ell k m p : ℕ)
    (hk_lt_ell : k < ell) (hp_le_m : p ≤ m)
    (A : Finset (Fin p × Fin p))
    (M' : Fin p → Finset (Fin k × Fin (m - p)))
    (cA : Fin p × Fin p → ℕ)
    (mkCellA : (x : Fin p × Fin p) → x ∈ A → Fin ell × Fin m)
    (hmk1 : ∀ x hx, (mkCellA x hx).1.val = cA x)
    (hmk2 : ∀ x hx, (mkCellA x hx).2.val = x.2.val)
    (hA_row : ∀ t : Fin p, min (μ.colLen (k + t.val) - k) p ≤ (A.filter fun e => e.1 = t).card)
    (hA_col : ∀ u : Fin p, min (μ.colLen (k + u.val) - k) p ≤ (A.filter fun e => e.2 = u).card)
    (hcA_row : ∀ e₁ ∈ A, ∀ e₂ ∈ A, e₁.1 = e₂.1 → cA e₁ = cA e₂ → e₁ = e₂)
    (hcA_col : ∀ e₁ ∈ A, ∀ e₂ ∈ A, e₁.2 = e₂.2 → cA e₁ = cA e₂ → e₁ = e₂)
    (hM'_card : ∀ t : Fin p, (M' t).card = (μ.colLen (k + t.val) - k) - p)
    (hM'_match : ∀ t : Fin p, IsBipartiteMatching (M' t))
    (redSym : Fin ell × Fin m → ℕ)
    (hredA_eq : ∀ x hx, redSym (mkCellA x hx) = k + x.1.val)
    (hredB_eq : ∀ (t : Fin p) (y : Fin k × Fin (m - p)), y ∈ M' t →
      redSym (⟨y.1.val, lt_trans y.1.isLt hk_lt_ell⟩, ⟨p + y.2.val, by omega⟩) = k + t.val)
    (hdisj_AB : Disjoint (A.attach.image fun x => mkCellA x.val x.property)
      (Finset.univ.biUnion fun t : Fin p => (M' t).image fun x =>
        (⟨x.1.val, lt_trans x.1.isLt hk_lt_ell⟩, ⟨p + x.2.val, by omega⟩)))
    (hdisj_AC : Disjoint (A.attach.image fun x => mkCellA x.val x.property)
      (Finset.univ.biUnion fun t : Fin p => (M' t).image fun x =>
        (⟨x.1.val, lt_trans x.1.isLt hk_lt_ell⟩, ⟨t.val, lt_of_lt_of_le t.isLt hp_le_m⟩))) :
    let ZA : Finset (Fin ell × Fin m) := A.attach.image fun x => mkCellA x.val x.property
    let ZB : Finset (Fin ell × Fin m) :=
      Finset.univ.biUnion fun t : Fin p => (M' t).image fun x =>
        (⟨x.1.val, lt_trans x.1.isLt hk_lt_ell⟩, ⟨p + x.2.val, by omega⟩)
    let ZC : Finset (Fin ell × Fin m) :=
      Finset.univ.biUnion fun t : Fin p => (M' t).image fun x =>
        (⟨x.1.val, lt_trans x.1.isLt hk_lt_ell⟩, ⟨t.val, lt_of_lt_of_le t.isLt hp_le_m⟩)
    let Z_edges := (ZA ∪ ZB) ∪ ZC
    (∀ u : Fin p, μ.colLen (k + u.val) - k ≤ (Z_edges.filter fun z => z.2.val = u.val).card) ∧
    (∀ t : Fin p, μ.colLen (k + t.val) - k ≤
      (Z_edges.filter fun z => redSym z = k + t.val).card) := by
  classical
  intro ZA ZB ZC Z_edges
  constructor
  · intro u
    have hZA_u : (A.filter fun x => x.2 = u).card ≤ (ZA.filter fun z => z.2.val = u.val).card := by
      refine Finset.card_le_card_of_injOn (fun x => if hx : x ∈ A then mkCellA x hx else (⟨0,
          by omega⟩, ⟨u.val, lt_of_lt_of_le u.isLt hp_le_m⟩)) ?_ ?_
      · intro x hx
        have hxA := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
        have hxu := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
        simp only [Finset.mem_coe, dite_eq_left hxA, Finset.mem_filter]
        exact ⟨Finset.mem_image.mpr ⟨⟨x, hxA⟩, Finset.mem_attach _ _, rfl⟩,
          by rw [hmk2 x hxA, hxu]⟩
      · intro x₁ h1 x₂ h2 hEq
        have hx1 := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).1
        have hx2 := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).1
        simp only [dite_eq_left hx1, dite_eq_left hx2] at hEq
        have hca : cA x₁ = cA x₂ := by
          rw [← hmk1 x₁ hx1, ← hmk1 x₂ hx2]
          exact congrArg (fun z : Fin ell × Fin m => z.1.val) hEq
        exact hcA_col x₁ hx1 x₂ hx2
          ((Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2.trans
            (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2.symm) hca
    have hZC_u : (M' u).card ≤ (ZC.filter fun z => z.2.val = u.val).card := by
      refine Finset.card_le_card_of_injOn (fun y => (⟨y.1.val, lt_trans y.1.isLt hk_lt_ell⟩,
          ⟨u.val, lt_of_lt_of_le u.isLt hp_le_m⟩)) ?_ ?_
      · intro y hy
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, Finset.mem_image.mpr ⟨y,
              Finset.mem_coe.mp hy, rfl⟩⟩, rfl⟩)
      · intro y₁ h1 y₂ h2 hEq
        exact (hM'_match u).1 y₁ (Finset.mem_coe.mp h1) y₂ (Finset.mem_coe.mp h2)
          (Fin.ext (congrArg (fun z : Fin ell × Fin m => z.1.val) hEq))
    have hsub : (ZA.filter fun z => z.2.val = u.val) ∪ (ZC.filter fun z => z.2.val = u.val) ⊆
        Z_edges.filter fun z => z.2.val = u.val := by
      intro z hz
      rcases Finset.mem_union.mp hz with h1 | h2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mp h1).1), (Finset.mem_filter.mp h1).2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_filter.mp h2).1,
            (Finset.mem_filter.mp h2).2⟩
    have hcard_u : (ZA.filter fun z => z.2.val = u.val).card +
        (ZC.filter fun z => z.2.val = u.val).card ≤
        (Z_edges.filter fun z => z.2.val = u.val).card := by
      rw [← Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _)
          (Finset.filter_subset _ _) hdisj_AC)]
      exact Finset.card_le_card hsub
    have h1 := hA_col u
    have h2 := hM'_card u
    omega
  · intro t
    have hZA_t : (A.filter fun x => x.1 = t).card ≤
        (ZA.filter fun z => redSym z = k + t.val).card := by
      refine Finset.card_le_card_of_injOn (fun x => if hx : x ∈ A then mkCellA x hx else (⟨0,
          by omega⟩, ⟨t.val, lt_of_lt_of_le t.isLt hp_le_m⟩)) ?_ ?_
      · intro x hx
        have hxA := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
        have hxt := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
        simp only [Finset.mem_coe, dite_eq_left hxA, Finset.mem_filter]
        exact ⟨Finset.mem_image.mpr ⟨⟨x, hxA⟩, Finset.mem_attach _ _, rfl⟩,
            by rw [hredA_eq x hxA, hxt]⟩
      · intro x₁ h1 x₂ h2 hEq
        have hx1 := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).1
        have hx2 := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).1
        simp only [dite_eq_left hx1, dite_eq_left hx2] at hEq
        have hca : cA x₁ = cA x₂ := by
          rw [← hmk1 x₁ hx1, ← hmk1 x₂ hx2]
          exact congrArg (fun z : Fin ell × Fin m => z.1.val) hEq
        exact hcA_row x₁ hx1 x₂ hx2
          ((Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2.trans
            (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2.symm) hca
    have hZB_t : (M' t).card ≤ (ZB.filter fun z => redSym z = k + t.val).card := by
      refine Finset.card_le_card_of_injOn (fun y => (⟨y.1.val, lt_trans y.1.isLt hk_lt_ell⟩,
          ⟨p + y.2.val, by omega⟩)) ?_ ?_
      · intro y hy
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_image.mpr ⟨y,
              Finset.mem_coe.mp hy, rfl⟩⟩,
            hredB_eq t y (Finset.mem_coe.mp hy)⟩)
      · intro y₁ _ y₂ _ hEq
        have hv := congrArg (fun z : Fin ell × Fin m => z.2.val) hEq; dsimp only at hv
        exact Prod.ext (Fin.ext (congrArg (fun z : Fin ell × Fin m => z.1.val) hEq))
          (Fin.ext (by omega))
    have hsub : (ZA.filter fun z => redSym z = k + t.val) ∪
        (ZB.filter fun z => redSym z = k + t.val) ⊆
        Z_edges.filter fun z => redSym z = k + t.val := by
      intro z hz
      rcases Finset.mem_union.mp hz with h1 | h2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mp h1).1), (Finset.mem_filter.mp h1).2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mp h2).1), (Finset.mem_filter.mp h2).2⟩
    have hcard_t : (ZA.filter fun z => redSym z = k + t.val).card +
        (ZB.filter fun z => redSym z = k + t.val).card ≤
        (Z_edges.filter fun z => redSym z = k + t.val).card := by
      rw [← Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _)
          (Finset.filter_subset _ _) hdisj_AB)]
      exact Finset.card_le_card hsub
    have h1 := hA_row t
    have h2 := hM'_card t
    omega

/-- Steps 1–3 Red Set Assembly (Exact Literal Text Orientation):
Produces `Z_edges ⊆ R_edges` and `redSym : Fin ell × Fin m → ℕ` satisfying all Red validity,
collision-freedom, degree, and cardinality invariants. -/
lemma assemble_red_set (μ : YoungDiagram) (ell n k m p : ℕ)
    (hell_eq : ell = μ.colLen 0) (hn_eq : n = μ.rowLen 0)
    (hk_eq : k = μ.rowLen (ell - 1)) (hm_eq : m = n - k) (hp_eq : p = μ.rowLen k - k)
    (hdom : Dominates μ μ.transpose)
    (hk_lt_ell : k < ell) (hhalf : n ≤ 2 * k) :
    let R_edges : Finset (Fin ell × Fin m) :=
      Finset.univ.filter fun e => k + e.2.val < μ.rowLen e.1.val
    ∃ (Z_edges : Finset (Fin ell × Fin m)) (redSym : Fin ell × Fin m → ℕ),
      Z_edges ⊆ R_edges ∧
      Z_edges.card + k * (ell - k) ≤ R_edges.card ∧
      (∀ z ∈ Z_edges, k ≤ redSym z ∧ redSym z < μ.rowLen z.1.val) ∧
      (∀ z₁ ∈ Z_edges, ∀ z₂ ∈ Z_edges, z₁.1 = z₂.1 → redSym z₁ = redSym z₂ → z₁ = z₂) ∧
      (∀ z₁ ∈ Z_edges, ∀ z₂ ∈ Z_edges, z₁.2 = z₂.2 → redSym z₁ = redSym z₂ → z₁ = z₂) ∧
      (∀ u : Fin p, μ.colLen (k + u.val) - k ≤ (Z_edges.filter fun z => z.2.val = u.val).card) ∧
      (∀ t : Fin p, μ.colLen (k + t.val) - k ≤ (Z_edges.filter fun z => redSym z =
          k + t.val).card) := by
  classical
  intro R_edges
  let h : ℕ → ℕ := fun t => μ.colLen (k + t)
  let r : ℕ → ℕ := fun t => h t - k
  let r_tilde : Fin p → ℕ := fun t => min (r t.val) p
  let e : Fin p → ℕ := fun t => r t.val - p
  have hell_le_n : ell ≤ n := by
    have h1 := hdom 1
    simpa [← hell_eq, ← hn_eq, YoungDiagram.rowLen_transpose] using h1
  have hm_le_k : m ≤ k := by omega
  have hp_le_m : p ≤ m := by
    have : μ.rowLen k ≤ n := hn_eq ▸ rowLen_le_of_le μ (Nat.zero_le k)
    omega
  have hp_le_k : p ≤ k := le_trans hp_le_m hm_le_k
  have hh0_le : h 0 ≤ ell - 1 := by
    have hnot : ¬ (ell - 1, k) ∈ μ := by rw [YoungDiagram.mem_iff_lt_rowLen, ← hk_eq]; omega
    rw [YoungDiagram.mem_iff_lt_colLen] at hnot
    change μ.colLen (k + 0) ≤ ell - 1; rw [Nat.add_zero]; omega
  have hr_pos : ∀ t : Fin p, 1 ≤ r t.val := by
    intro t
    have hmem : (k, k + t.val) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    have hlt : k < h t.val := YoungDiagram.mem_iff_lt_colLen.mp hmem
    dsimp [r]; omega
  have hr_lt_k : ∀ t : Fin p, r t.val ≤ k - 1 := by
    intro t; have hle : h t.val ≤ h 0 := colLen_le_of_le μ (by omega); dsimp [r]; omega
  have hh_eq_kr : ∀ t : Fin p, h t.val = k + r t.val := by
    intro t; have := hr_pos t; dsimp [r] at this ⊢; omega
  -- Steps 1–3
  have hanti_rt : ∀ t₁ t₂ : Fin p, t₁.val ≤ t₂.val → r_tilde t₂ ≤ r_tilde t₁ := fun t₁ t₂ hle =>
    min_le_min_right p (Nat.sub_le_sub_right (colLen_le_of_le μ (by omega)) k)
  obtain ⟨A, s1, s2, hs1, hs2, hA_row, hA_col, hA_card⟩ :=
    step1_core_matrix r_tilde hanti_rt (fun t => min_le_right _ _)
  obtain ⟨M', hM'_card, hM'_match, hM'_disj, hM'_Hfull⟩ :=
    step2_overflow_matchings μ ell n k m p hell_eq hn_eq hk_eq hm_eq hp_eq hdom hk_lt_ell hhalf
  let U : Fin p → Finset (Fin k) := fun t => (M' t).image Prod.fst
  have hU_card : ∀ t : Fin p, (U t).card = e t := fun t => by
    rw [Finset.card_image_of_injOn (fun x₁ h1 x₂ h2 h1eq => (hM'_match t).1 x₁ h1 x₂ h2 h1eq),
        hM'_card t]
  obtain ⟨cA, hcA_lt, hcA_notUt, hcA_notUu, hcA_row, hcA_col⟩ :=
    step3_galvin_core r U A hp_le_k hr_pos hr_lt_k hU_card
  -- Assemble `ZA`, `ZB`, `ZC`
  let mkCellA : (x : Fin p × Fin p) → x ∈ A → Fin ell × Fin m := fun x hx =>
    have hlt_ell : cA x < ell := by
      have h1 := hcA_lt x hx; have h2 := min_le_right (r x.1.val) (r x.2.val)
      have h3 := hh_eq_kr x.2
      have h4 : h x.2.val ≤ ell := hell_eq ▸ colLen_le_of_le μ (Nat.zero_le _); omega
    (⟨cA x, hlt_ell⟩, ⟨x.2.val, lt_of_lt_of_le x.2.isLt hp_le_m⟩)
  let ZA : Finset (Fin ell × Fin m) := A.attach.image fun x => mkCellA x.val x.property
  let ZB : Finset (Fin ell × Fin m) :=
    Finset.univ.biUnion fun t : Fin p => (M' t).image fun x =>
      (⟨x.1.val, lt_trans x.1.isLt hk_lt_ell⟩, ⟨p + x.2.val, by omega⟩)
  let ZC : Finset (Fin ell × Fin m) :=
    Finset.univ.biUnion fun t : Fin p => (M' t).image fun x =>
      (⟨x.1.val, lt_trans x.1.isLt hk_lt_ell⟩, ⟨t.val, lt_of_lt_of_le t.isLt hp_le_m⟩)
  obtain ⟨hZA_card, hZB_card, hZC_card, hdisj_AB, hdisj_CB, hdisj_AC, hZ_sub_R⟩ :=
    redSet_Z_props μ ell k m p hk_lt_ell hp_le_m A M' cA mkCellA (fun _ _ => rfl) (fun _ _ => rfl)
      hcA_lt hcA_notUu hcA_col hM'_card hM'_match hM'_disj hM'_Hfull hr_pos hh_eq_kr
  change ZA.card = A.card at hZA_card
  change ZB.card = ∑ t : Fin p, e t at hZB_card
  change ZC.card = ∑ t : Fin p, e t at hZC_card
  change Disjoint ZA ZB at hdisj_AB
  change Disjoint ZC ZB at hdisj_CB
  change Disjoint ZA ZC at hdisj_AC
  let Z_edges : Finset (Fin ell × Fin m) := (ZA ∪ ZB) ∪ ZC
  have hZ_card : Z_edges.card = A.card + 2 * ∑ t : Fin p, e t := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_AC, hdisj_CB.symm⟩),
      Finset.card_union_of_disjoint hdisj_AB, hZA_card, hZB_card, hZC_card]
    omega
  -- Red symbol map `redSym`
  have hZA_wit : ∀ z ∈ ZA, ∃ x : Fin p × Fin p, x ∈ A ∧ z.1.val = cA x ∧ z.2.val = x.2.val := by
    intro z hz; rcases Finset.mem_image.mp hz with ⟨⟨x, hx⟩, _, rfl⟩; exact ⟨x, hx, rfl, rfl⟩
  have hZB_wit : ∀ z ∈ ZB, ∃ t : Fin p, ∃ y : Fin k × Fin (m - p),
      y ∈ M' t ∧ z.1.val = y.1.val ∧ z.2.val = p + y.2.val := by
    intro z hz; rcases Finset.mem_biUnion.mp hz with ⟨t, _, hzt⟩
    rcases Finset.mem_image.mp hzt with ⟨y, hy, rfl⟩; exact ⟨t, y, hy, rfl, rfl⟩
  have hZC_wit : ∀ z ∈ ZC, ∃ t : Fin p, ∃ y : Fin k × Fin (m - p),
      y ∈ M' t ∧ z.1.val = y.1.val ∧ z.2.val = t.val := by
    intro z hz; rcases Finset.mem_biUnion.mp hz with ⟨t, _, hzt⟩
    rcases Finset.mem_image.mp hzt with ⟨y, hy, rfl⟩; exact ⟨t, y, hy, rfl, rfl⟩
  let redSym : Fin ell × Fin m → ℕ := fun z =>
    if hA : z ∈ ZA then k + (Classical.choose (hZA_wit z hA)).1.val
    else if hB : z ∈ ZB then k + (Classical.choose (hZB_wit z hB)).val
    else if hC : z ∈ ZC then k + p + (Classical.choose (Classical.choose_spec (hZC_wit z hC))).2.val
    else k
  have hredA_eq : ∀ (x : Fin p × Fin p) (hx : x ∈ A), redSym (mkCellA x hx) = k + x.1.val := by
    intro x hx
    have hmem : mkCellA x hx ∈ ZA := Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
    simp only [redSym, dite_eq_left hmem]
    obtain ⟨hx', h1, h2⟩ := Classical.choose_spec (hZA_wit _ hmem)
    dsimp only [mkCellA] at h1 h2
    rw [hcA_col _ hx' x hx (Fin.ext h2.symm) h1.symm]
  have hredB_eq : ∀ (t : Fin p) (y : Fin k × Fin (m - p)) (hy : y ∈ M' t),
      redSym (⟨y.1.val, lt_trans y.1.isLt hk_lt_ell⟩, ⟨p + y.2.val, by omega⟩) = k + t.val := by
    intro t y hy
    set z : Fin ell × Fin m := (⟨y.1.val, lt_trans y.1.isLt hk_lt_ell⟩, ⟨p + y.2.val, by omega⟩)
    have hmemB : z ∈ ZB :=
      Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩
    have hnotA : z ∉ ZA := Finset.disjoint_right.mp hdisj_AB hmemB
    simp only [redSym, dite_eq_right hnotA, dite_eq_left hmemB]
    obtain ⟨y', hy', h1, h2⟩ := Classical.choose_spec (hZB_wit z hmemB)
    have hyeq : y' = y := Prod.ext (Fin.ext h1.symm) (Fin.ext (by dsimp only [z] at h2; omega))
    have hteq : Classical.choose (hZB_wit z hmemB) = t := by
      by_contra hne; exact Finset.disjoint_left.mp (hM'_disj _ t hne) hy' (hyeq ▸ hy)
    rw [hteq]
  have hredC_eq : ∀ (t : Fin p) (y : Fin k × Fin (m - p)) (hy : y ∈ M' t),
      redSym (⟨y.1.val, lt_trans y.1.isLt hk_lt_ell⟩, ⟨t.val, lt_of_lt_of_le t.isLt hp_le_m⟩) =
        k + p + y.2.val := by
    intro t y hy
    set z : Fin ell × Fin m :=
      (⟨y.1.val, lt_trans y.1.isLt hk_lt_ell⟩, ⟨t.val, lt_of_lt_of_le t.isLt hp_le_m⟩)
    have hmemC : z ∈ ZC :=
      Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩
    have hnotA : z ∉ ZA := Finset.disjoint_right.mp hdisj_AC hmemC
    have hnotB : z ∉ ZB := Finset.disjoint_left.mp hdisj_CB hmemC
    simp only [redSym, dite_eq_right hnotA, dite_eq_right hnotB, dite_eq_left hmemC]
    obtain ⟨hy', h1, h2⟩ := Classical.choose_spec (Classical.choose_spec (hZC_wit z hmemC))
    have hteq : Classical.choose (hZC_wit z hmemC) = t := Fin.ext h2.symm
    have hyeq : Classical.choose (Classical.choose_spec (hZC_wit z hmemC)) = y :=
      (hM'_match t).1 _ (hteq ▸ hy') y hy (Fin.ext h1.symm)
    rw [hyeq]
  have hbudget : Z_edges.card + k * (ell - k) ≤ R_edges.card := by
    rw [hZ_card, rightEdges_card μ ell n k m hn_eq hk_eq hm_eq]
    exact step4_red_budget μ ell k p A.card s1 s2 hell_eq hk_eq hp_eq hdom hk_lt_ell hs1 hs2 hA_card
  obtain ⟨hrow_inj, hcol_inj⟩ :=
    redSym_inj hk_lt_ell hp_le_m A M' cA mkCellA (fun _ _ => rfl) (fun _ _ => rfl)
      hcA_notUt hcA_row hM'_match hM'_disj redSym hredA_eq hredB_eq hredC_eq
  obtain ⟨hcol_cnt, hsym_cnt⟩ :=
    redSet_counts μ ell k m p hk_lt_ell hp_le_m A M' cA mkCellA (fun _ _ => rfl) (fun _ _ => rfl)
      hA_row hA_col hcA_row hcA_col hM'_card hM'_match redSym hredA_eq hredB_eq hdisj_AB hdisj_AC
  refine ⟨Z_edges, redSym, hZ_sub_R, hbudget, ?_, hrow_inj, hcol_inj, hcol_cnt, hsym_cnt⟩
  intro z hz
  rcases Finset.mem_union.mp hz with hzAB | hzC
  · rcases Finset.mem_union.mp hzAB with hzA | hzB
    · rcases Finset.mem_image.mp hzA with ⟨⟨x, hx⟩, _, rfl⟩
      rw [hredA_eq x hx]; refine ⟨Nat.le_add_right _ _, ?_⟩
      dsimp only [mkCellA]; rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]
      have h1 := hcA_lt x hx; have h2 := min_le_left (r x.1.val) (r x.2.val)
      have h3 := hh_eq_kr x.1; change cA x < h x.1.val; omega
    · rcases Finset.mem_biUnion.mp hzB with ⟨t, _, hzt⟩
      rcases Finset.mem_image.mp hzt with ⟨y, hy, rfl⟩
      rw [hredB_eq t y hy]; refine ⟨Nat.le_add_right _ _, ?_⟩
      dsimp only; rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]
      have h1 := y.1.isLt; have h2 := hr_pos t; have h3 := hh_eq_kr t; change y.1.val < h t.val
      omega
  · rcases Finset.mem_biUnion.mp hzC with ⟨t, _, hzt⟩
    rcases Finset.mem_image.mp hzt with ⟨y, hy, rfl⟩
    rw [hredC_eq t y hy]; refine ⟨by omega, ?_⟩
    dsimp only; rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]
    have := hM'_Hfull t y hy; change y.1.val < μ.colLen (k + p + y.2.val)
    simpa [Nat.add_assoc] using this

end MainCaseHelpers

end HalfBoundedWPC

end

end Papers.wide_partition_half_bounded
