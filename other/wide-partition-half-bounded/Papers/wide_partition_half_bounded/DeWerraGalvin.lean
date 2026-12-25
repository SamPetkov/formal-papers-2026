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

public import Papers.wide_partition_half_bounded.BipartiteMaxFlowKonig

/-!
# de Werra Equitable Edge Coloring and Galvin List Edge Coloring

Sections 4-5 of `BipartiteColoringEngines`: de Werra's equitable edge-coloring theorem and Galvin's
list edge-coloring theorem.
-/

namespace Papers.wide_partition_half_bounded

@[expose] public section

open Finset BigOperators

namespace HalfBoundedWPC

-- ============================================================================
-- SECTION 4: DE WERRA'S EQUITABLE EDGE-COLORING THEOREM (1971)
-- ============================================================================

section DeWerra

/-- A bipartite matching: distinct edges share neither left nor right endpoint. -/
def IsBipartiteMatching {α β : Type*} (M : Finset (α × β)) : Prop :=
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁ = e₂) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁ = e₂)

/-- Inductive odd alternating Kempe-component swap lemma:
Given two disjoint matchings `M_a, M_b` with `M_b.card < M_a.card`, there exist subsets
`A' ⊆ M_a`, `B' ⊆ M_b` with `A'.card = B'.card + 1` that are completely isolated from
`(M_a \ A')` and `(M_b \ B')` (no shared left or right endpoints). -/
theorem exists_odd_alternating_swap {α β : Type*} [DecidableEq α] [DecidableEq β] :
    ∀ n : ℕ, ∀ (M_a M_b : Finset (α × β)),
      M_a.card = n →
      IsBipartiteMatching M_a →
      IsBipartiteMatching M_b →
      Disjoint M_a M_b →
      M_b.card < M_a.card →
      ∃ (A' B' : Finset (α × β)),
        A' ⊆ M_a ∧ B' ⊆ M_b ∧
        A'.card = B'.card + 1 ∧
        (∀ ea ∈ A', ∀ eb ∈ M_b \ B', ea.1 ≠ eb.1 ∧ ea.2 ≠ eb.2) ∧
        (∀ eb ∈ B', ∀ ea ∈ M_a \ A', eb.1 ≠ ea.1 ∧ eb.2 ≠ ea.2) := by
  intro n
  induction n with
  | zero =>
    intro M_a M_b hcard _ _ _ hlt
    omega
  | succ n ih =>
    intro M_a M_b hcard hMa hMb hdisj hlt
    -- Pigeonhole on left endpoints: `|L_b| = |M_b| < |M_a| = |L_a|`
    have hLa_card : (M_a.image Prod.fst).card = M_a.card :=
      Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ h => hMa.1 e₁ he₁ e₂ he₂ h
    have hLb_card : (M_b.image Prod.fst).card = M_b.card :=
      Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ h => hMb.1 e₁ he₁ e₂ he₂ h
    have hlt_L : (M_b.image Prod.fst).card < (M_a.image Prod.fst).card := by omega
    obtain ⟨u₀, hu₀a, hu₀b⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_L
    rcases Finset.mem_image.mp hu₀a with ⟨⟨u₀', v₀⟩, he₀_mem, rfl⟩
    have hu₀_not_Mb : ∀ eb ∈ M_b, eb.1 ≠ u₀' := by
      intro eb heb h1
      exact hu₀b (Finset.mem_image.mpr ⟨eb, heb, h1⟩)
    by_cases hv₀ : ∃ eb ∈ M_b, eb.2 = v₀
    · rcases hv₀ with ⟨⟨u₁, v₁⟩, heb_mem, hv₀_eq⟩
      dsimp only at hv₀_eq
      rw [hv₀_eq] at heb_mem
      let M_a' := M_a.erase (u₀', v₀)
      let M_b' := M_b.erase (u₁, v₀)
      have hMa'_card : M_a'.card = n := by
        rw [Finset.card_erase_of_mem he₀_mem]; omega
      have hMb'_card : M_b'.card + 1 = M_b.card := by
        have h1 : M_b'.card = M_b.card - 1 := Finset.card_erase_of_mem heb_mem
        have hpos : 0 < M_b.card := Finset.card_pos.mpr ⟨(u₁, v₀), heb_mem⟩
        omega
      have hMa' : IsBipartiteMatching M_a' :=
        ⟨fun e₁ h1 e₂ h2 => hMa.1 e₁ (Finset.mem_of_mem_erase h1) e₂ (Finset.mem_of_mem_erase h2),
         fun e₁ h1 e₂ h2 => hMa.2 e₁ (Finset.mem_of_mem_erase h1) e₂ (Finset.mem_of_mem_erase h2)⟩
      have hMb' : IsBipartiteMatching M_b' :=
        ⟨fun e₁ h1 e₂ h2 => hMb.1 e₁ (Finset.mem_of_mem_erase h1) e₂ (Finset.mem_of_mem_erase h2),
         fun e₁ h1 e₂ h2 => hMb.2 e₁ (Finset.mem_of_mem_erase h1) e₂ (Finset.mem_of_mem_erase h2)⟩
      have hdisj' : Disjoint M_a' M_b' :=
        Disjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _) hdisj
      obtain ⟨A', B', hA'sub, hB'sub, hcard', hisoA, hisoB⟩ :=
        ih M_a' M_b' hMa'_card hMa' hMb' hdisj' (by omega)
      have hA'sub_full : A' ⊆ M_a := hA'sub.trans (Finset.erase_subset _ _)
      have hB'sub_full : B' ⊆ M_b := hB'sub.trans (Finset.erase_subset _ _)
      have he₀_notA' : (u₀', v₀) ∉ A' := fun h => (Finset.mem_erase.mp (hA'sub h)).1 rfl
      have heb_notB' : (u₁, v₀) ∉ B' := fun h => (Finset.mem_erase.mp (hB'sub h)).1 rfl
      by_cases hu₁ : ∃ ea ∈ A', ea.1 = u₁
      · -- Extend `(A', B')` with `(u₀', v₀)` and `(u₁, v₀)`!
        refine ⟨insert (u₀', v₀) A', insert (u₁, v₀) B', ?_, ?_, ?_, ?_, ?_⟩
        · exact Finset.insert_subset he₀_mem hA'sub_full
        · exact Finset.insert_subset heb_mem hB'sub_full
        · rw [Finset.card_insert_of_notMem he₀_notA', Finset.card_insert_of_notMem heb_notB']
          omega
        · intro ea hea eb heb
          have heb' : eb ∈ M_b' \ B' := by
            rw [Finset.mem_sdiff] at heb ⊢
            refine ⟨Finset.mem_erase.mpr ⟨?_, heb.1⟩, fun h => heb.2 (Finset.mem_insert_of_mem h)⟩
            intro heq; exact heb.2 (heq ▸ Finset.mem_insert_self _ _)
          rcases Finset.mem_insert.mp hea with rfl | hea'
          · refine ⟨(hu₀_not_Mb eb (Finset.mem_sdiff.mp heb).1).symm, ?_⟩
            intro hv
            have hne : eb ≠ (u₁, v₀) := (Finset.mem_erase.mp (Finset.mem_sdiff.mp heb').1).1
            exact hne (hMb.2 eb (Finset.mem_sdiff.mp heb).1 (u₁, v₀) heb_mem hv.symm)
          · exact hisoA ea hea' eb heb'
        · intro eb heb ea hea
          have hea' : ea ∈ M_a' \ A' := by
            rw [Finset.mem_sdiff] at hea ⊢
            refine ⟨Finset.mem_erase.mpr ⟨?_, hea.1⟩, fun h => hea.2 (Finset.mem_insert_of_mem h)⟩
            intro heq; exact hea.2 (heq ▸ Finset.mem_insert_self _ _)
          rcases Finset.mem_insert.mp heb with rfl | heb'
          · refine ⟨?_, ?_⟩
            · intro h1
              rcases hu₁ with ⟨ea₀, hea₀, hea₀1⟩
              have heq : ea = ea₀ :=
                hMa.1 ea (Finset.mem_sdiff.mp hea).1 ea₀ (hA'sub_full hea₀) (h1.symm.trans
                    hea₀1.symm)
              exact (Finset.mem_sdiff.mp hea').2 (heq ▸ hea₀)
            · intro h2
              have hne : ea ≠ (u₀', v₀) := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hea').1).1
              exact hne (hMa.2 ea (Finset.mem_sdiff.mp hea).1 (u₀', v₀) he₀_mem h2.symm)
          · exact hisoB eb heb' ea hea'
      · -- Keep `(A', B')` directly!
        push Not at hu₁
        refine ⟨A', B', hA'sub_full, hB'sub_full, hcard', ?_, ?_⟩
        · intro ea hea eb heb
          by_cases hbe : eb = (u₁, v₀)
          · subst hbe
            refine ⟨hu₁ ea hea, ?_⟩
            intro h2
            have hne : ea ≠ (u₀', v₀) := (Finset.mem_erase.mp (hA'sub hea)).1
            exact hne (hMa.2 ea (hA'sub_full hea) (u₀', v₀) he₀_mem h2)
          · exact hisoA ea hea eb (Finset.mem_sdiff.mpr
              ⟨Finset.mem_erase.mpr ⟨hbe, (Finset.mem_sdiff.mp heb).1⟩,
                  (Finset.mem_sdiff.mp heb).2⟩)
        · intro eb heb ea hea
          by_cases hae : ea = (u₀', v₀)
          · subst hae
            refine ⟨hu₀_not_Mb eb (hB'sub_full heb), ?_⟩
            intro h2
            have hne : eb ≠ (u₁, v₀) := (Finset.mem_erase.mp (hB'sub heb)).1
            exact hne (hMb.2 eb (hB'sub_full heb) (u₁, v₀) heb_mem h2)
          · exact hisoB eb heb ea (Finset.mem_sdiff.mpr
              ⟨Finset.mem_erase.mpr ⟨hae, (Finset.mem_sdiff.mp hea).1⟩,
                  (Finset.mem_sdiff.mp hea).2⟩)
    · -- Case 1: `v₀` is not touched by `M_b` at all!
      push Not at hv₀
      refine ⟨{(u₀', v₀)}, ∅, Finset.singleton_subset_iff.mpr he₀_mem, Finset.empty_subset _,
          by simp, ?_, ?_⟩
      · intro ea hea eb heb
        rw [Finset.mem_singleton] at hea; subst hea
        have heb_mem := (Finset.mem_sdiff.mp heb).1
        exact ⟨(hu₀_not_Mb eb heb_mem).symm, (hv₀ eb heb_mem).symm⟩
      · intro eb heb; exact absurd heb (Finset.notMem_empty _)

/-- Quadratic color-class balance potential `∑_{i < k} |C_i|^2`. -/
private def colorPotential {α β : Type*}
    (E : Finset (α × β)) (k : ℕ) (c : α × β → ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, ((E.filter fun e => c e = i).card) ^ 2

private lemma equitable_card_div_le {α β : Type*}
    (E : Finset (α × β)) (k : ℕ) (c : α × β → ℕ)
    (hc_prop : IsProperEdgeColoring E k c)
    (heq_diff : ∀ a < k, ∀ b < k,
      (E.filter fun e => c e = a).card ≤ (E.filter fun e => c e = b).card + 1) :
    ∀ a < k, E.card / k ≤ (E.filter fun e => c e = a).card := by
  classical
  intro a ha
  have hsum_all : ∑ i ∈ Finset.range k, (E.filter fun e => c e = i).card = E.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext e
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      exact ⟨fun ⟨_, _, he, _⟩ => he, fun he => ⟨c e, hc_prop.1 e he, he, rfl⟩⟩
    · intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hlt_bound : E.card < k * ((E.filter fun e => c e = a).card + 1) := by
    set ca := (E.filter fun e => c e = a).card
    have hsplit : ca + ∑ i ∈ (Finset.range k).erase a, (E.filter fun e => c e = i).card =
        E.card := by
      have h := Finset.add_sum_erase (Finset.range k)
        (fun i => (E.filter fun e => c e = i).card) (Finset.mem_range.mpr ha)
      rw [hsum_all] at h
      exact h
    have hrest : ∑ i ∈ (Finset.range k).erase a, (E.filter fun e => c e = i).card ≤
        (k - 1) * (ca + 1) := by
      calc ∑ i ∈ (Finset.range k).erase a, (E.filter fun e => c e = i).card
          ≤ ∑ _i ∈ (Finset.range k).erase a, (ca + 1) := by
            refine Finset.sum_le_sum fun i hi => ?_
            exact heq_diff i (Finset.mem_range.mp (Finset.mem_erase.mp hi).2) a ha
        _ = ((Finset.range k).erase a).card * (ca + 1) := by simp
        _ = (k - 1) * (ca + 1) := by
            rw [Finset.card_erase_of_mem (Finset.mem_range.mpr ha), Finset.card_range]
    have hmul : k * (ca + 1) = (ca + 1) + (k - 1) * (ca + 1) := by
      cases k with
      | zero => omega
      | succ k' => simp [Nat.add_mul, Nat.add_comm]
    omega
  have hdiv : k * (E.card / k) ≤ E.card := Nat.mul_div_le E.card k
  have hlt2 : k * (E.card / k) < k * ((E.filter fun e => c e = a).card + 1) :=
      lt_of_le_of_lt hdiv hlt_bound
  have hlt3 : E.card / k < (E.filter fun e => c e = a).card + 1 := Nat.lt_of_mul_lt_mul_left hlt2
  omega

/-- **de Werra's Equitable Edge-Coloring Theorem (1971):**
Every simple bipartite graph `E ⊆ α × β` of maximum degree `≤ k` admits a proper
`k`-edge-coloring in which any two color classes differ in size by at most `1`, and therefore
every color class has size at least `E.card / k`. -/
theorem de_werra_equitable_edge_coloring
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : Finset (α × β)) (k : ℕ)
    (hrow : ∀ u, (E.filter fun e => e.1 = u).card ≤ k)
    (hcol : ∀ v, (E.filter fun e => e.2 = v).card ≤ k) :
    ∃ c : α × β → ℕ,
      IsProperEdgeColoring E k c ∧
      (∀ a < k, ∀ b < k,
        (E.filter fun e => c e = a).card ≤ (E.filter fun e => c e = b).card + 1) ∧
      (∀ a < k, E.card / k ≤ (E.filter fun e => c e = a).card) := by
  classical
  let P : ℕ → Prop := fun n => ∃ c, IsProperEdgeColoring E k c ∧ colorPotential E k c = n
  have hex : ∃ n, P n := by
    obtain ⟨c₀, hc₀⟩ := konig_edge_coloring E k hrow hcol
    exact ⟨colorPotential E k c₀, c₀, hc₀, rfl⟩
  obtain ⟨c, hc_prop, hc_pot⟩ := Nat.find_spec hex
  have hmin : ∀ c', IsProperEdgeColoring E k c' → colorPotential E k c ≤ colorPotential E k c' := by
    intro c' hc'
    rw [hc_pot]
    exact Nat.find_min' hex ⟨c', hc', rfl⟩
  have heq_diff : ∀ a < k, ∀ b < k,
      (E.filter fun e => c e = a).card ≤ (E.filter fun e => c e = b).card + 1 := by
    intro a ha b hb
    by_contra hgt
    push Not at hgt
    have hab : a ≠ b := by
      intro heq; subst heq; omega
    set M_a := E.filter fun e => c e = a
    set M_b := E.filter fun e => c e = b
    have hMa : IsBipartiteMatching M_a :=
      ⟨fun e₁ h1 e₂ h2 hrow1 =>
        hc_prop.2.1 e₁ (Finset.mem_filter.mp h1).1 e₂ (Finset.mem_filter.mp h2).1 hrow1
          ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm),
       fun e₁ h1 e₂ h2 hcol1 =>
        hc_prop.2.2 e₁ (Finset.mem_filter.mp h1).1 e₂ (Finset.mem_filter.mp h2).1 hcol1
          ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)⟩
    have hMb : IsBipartiteMatching M_b :=
      ⟨fun e₁ h1 e₂ h2 hrow1 =>
        hc_prop.2.1 e₁ (Finset.mem_filter.mp h1).1 e₂ (Finset.mem_filter.mp h2).1 hrow1
          ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm),
       fun e₁ h1 e₂ h2 hcol1 =>
        hc_prop.2.2 e₁ (Finset.mem_filter.mp h1).1 e₂ (Finset.mem_filter.mp h2).1 hcol1
          ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)⟩
    have hdisj : Disjoint M_a M_b := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    obtain ⟨A', B', hA'sub, hB'sub, hcard', hisoA, hisoB⟩ :=
      exists_odd_alternating_swap M_a.card M_a M_b rfl hMa hMb hdisj (by omega)
    have hA'_disj_B' : Disjoint A' B' := Disjoint.mono hA'sub hB'sub hdisj
    let c' : α × β → ℕ := fun e => if e ∈ A' then b else if e ∈ B' then a else c e
    have hclass_a : E.filter (fun e => c' e = a) = (M_a \ A') ∪ B' := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, M_a, c']
      by_cases hA : e ∈ A'
      · have hnotB : e ∉ B' := Finset.disjoint_left.mp hA'_disj_B' hA
        simp [hA, hnotB, hab.symm]
      · by_cases hB : e ∈ B'
        · have heE : e ∈ E := (Finset.mem_filter.mp (hB'sub hB)).1
          simp [hA, hB, heE]
        · simp [hA, hB]
    have hclass_b : E.filter (fun e => c' e = b) = (M_b \ B') ∪ A' := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, M_b, c']
      by_cases hA : e ∈ A'
      · have heE : e ∈ E := (Finset.mem_filter.mp (hA'sub hA)).1
        simp [hA, heE]
      · by_cases hB : e ∈ B'
        · simp [hA, hB, hab]
        · simp [hA, hB]
    have hclass_other : ∀ i, i ≠ a → i ≠ b →
        E.filter (fun e => c' e = i) = E.filter (fun e => c e = i) := by
      intro i hia hib
      ext e
      simp only [Finset.mem_filter, c']
      by_cases hA : e ∈ A'
      · simp [hA, hib.symm, (Finset.mem_filter.mp (hA'sub hA)).2, hia.symm]
      · by_cases hB : e ∈ B'
        · simp [hA, hB, hia.symm, (Finset.mem_filter.mp (hB'sub hB)).2, hib.symm]
        · simp [hA, hB]
    have hc'_prop : IsProperEdgeColoring E k c' := by
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        dsimp [c']; split_ifs
        · exact hb
        · exact ha
        · exact hc_prop.1 e he
      · intro e₁ he₁ e₂ he₂ h1 heq
        by_cases hca : c' e₁ = a
        · have h1m : e₁ ∈ (M_a \ A') ∪ B' := by
            rw [← hclass_a]; exact Finset.mem_filter.mpr ⟨he₁, hca⟩
          have h2m : e₂ ∈ (M_a \ A') ∪ B' := by
            rw [← hclass_a]; exact Finset.mem_filter.mpr ⟨he₂, heq.symm.trans hca⟩
          rcases Finset.mem_union.mp h1m with h1' | h1' <;> rcases Finset.mem_union.mp h2m with
              h2' | h2'
          · exact hMa.1 e₁ (Finset.mem_sdiff.mp h1').1 e₂ (Finset.mem_sdiff.mp h2').1 h1
          · exact absurd h1.symm (hisoB e₂ h2' e₁ h1').1
          · exact absurd h1 (hisoB e₁ h1' e₂ h2').1
          · exact hMb.1 e₁ (hB'sub h1') e₂ (hB'sub h2') h1
        · by_cases hcb : c' e₁ = b
          · have h1m : e₁ ∈ (M_b \ B') ∪ A' := by
              rw [← hclass_b]; exact Finset.mem_filter.mpr ⟨he₁, hcb⟩
            have h2m : e₂ ∈ (M_b \ B') ∪ A' := by
              rw [← hclass_b]; exact Finset.mem_filter.mpr ⟨he₂, heq.symm.trans hcb⟩
            rcases Finset.mem_union.mp h1m with h1' | h1' <;> rcases Finset.mem_union.mp h2m with
                h2' | h2'
            · exact hMb.1 e₁ (Finset.mem_sdiff.mp h1').1 e₂ (Finset.mem_sdiff.mp h2').1 h1
            · exact absurd h1.symm (hisoA e₂ h2' e₁ h1').1
            · exact absurd h1 (hisoA e₁ h1' e₂ h2').1
            · exact hMa.1 e₁ (hA'sub h1') e₂ (hA'sub h2') h1
          · have h1' : e₁ ∈ E.filter (fun e => c e = c' e₁) := by
              rw [← hclass_other (c' e₁) hca hcb]; exact Finset.mem_filter.mpr ⟨he₁, rfl⟩
            have h2' : e₂ ∈ E.filter (fun e => c e = c' e₁) := by
              rw [← hclass_other (c' e₁) hca hcb]; exact Finset.mem_filter.mpr ⟨he₂, heq.symm⟩
            exact hc_prop.2.1 e₁ he₁ e₂ he₂ h1
              ((Finset.mem_filter.mp h1').2.trans (Finset.mem_filter.mp h2').2.symm)
      · intro e₁ he₁ e₂ he₂ h2 heq
        by_cases hca : c' e₁ = a
        · have h1m : e₁ ∈ (M_a \ A') ∪ B' := by
            rw [← hclass_a]; exact Finset.mem_filter.mpr ⟨he₁, hca⟩
          have h2m : e₂ ∈ (M_a \ A') ∪ B' := by
            rw [← hclass_a]; exact Finset.mem_filter.mpr ⟨he₂, heq.symm.trans hca⟩
          rcases Finset.mem_union.mp h1m with h1' | h1' <;> rcases Finset.mem_union.mp h2m with
              h2' | h2'
          · exact hMa.2 e₁ (Finset.mem_sdiff.mp h1').1 e₂ (Finset.mem_sdiff.mp h2').1 h2
          · exact absurd h2.symm (hisoB e₂ h2' e₁ h1').2
          · exact absurd h2 (hisoB e₁ h1' e₂ h2').2
          · exact hMb.2 e₁ (hB'sub h1') e₂ (hB'sub h2') h2
        · by_cases hcb : c' e₁ = b
          · have h1m : e₁ ∈ (M_b \ B') ∪ A' := by
              rw [← hclass_b]; exact Finset.mem_filter.mpr ⟨he₁, hcb⟩
            have h2m : e₂ ∈ (M_b \ B') ∪ A' := by
              rw [← hclass_b]; exact Finset.mem_filter.mpr ⟨he₂, heq.symm.trans hcb⟩
            rcases Finset.mem_union.mp h1m with h1' | h1' <;> rcases Finset.mem_union.mp h2m with
                h2' | h2'
            · exact hMb.2 e₁ (Finset.mem_sdiff.mp h1').1 e₂ (Finset.mem_sdiff.mp h2').1 h2
            · exact absurd h2.symm (hisoA e₂ h2' e₁ h1').2
            · exact absurd h2 (hisoA e₁ h1' e₂ h2').2
            · exact hMa.2 e₁ (hA'sub h1') e₂ (hA'sub h2') h2
          · have h1' : e₁ ∈ E.filter (fun e => c e = c' e₁) := by
              rw [← hclass_other (c' e₁) hca hcb]; exact Finset.mem_filter.mpr ⟨he₁, rfl⟩
            have h2' : e₂ ∈ E.filter (fun e => c e = c' e₁) := by
              rw [← hclass_other (c' e₁) hca hcb]; exact Finset.mem_filter.mpr ⟨he₂, heq.symm⟩
            exact hc_prop.2.2 e₁ he₁ e₂ he₂ h2
              ((Finset.mem_filter.mp h1').2.trans (Finset.mem_filter.mp h2').2.symm)
    have hcard_a' : (E.filter fun e => c' e = a).card = M_a.card - 1 := by
      rw [hclass_a, Finset.card_union_of_disjoint (Disjoint.mono Finset.sdiff_subset hB'sub hdisj),
        Finset.card_sdiff_of_subset hA'sub]
      have hle := Finset.card_le_card hA'sub
      omega
    have hcard_b' : (E.filter fun e => c' e = b).card = M_b.card + 1 := by
      rw [hclass_b,
          Finset.card_union_of_disjoint (Disjoint.mono Finset.sdiff_subset hA'sub hdisj.symm),
        Finset.card_sdiff_of_subset hB'sub]
      have hle := Finset.card_le_card hB'sub
      omega
    have hpot_lt : colorPotential E k c' < colorPotential E k c := by
      unfold colorPotential
      have ha_mem : a ∈ Finset.range k := Finset.mem_range.mpr ha
      have hb_mem : b ∈ (Finset.range k).erase a :=
          Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_range.mpr hb⟩
      rw [← Finset.add_sum_erase _ _ ha_mem, ← Finset.add_sum_erase _ _ hb_mem]
      rw [← Finset.add_sum_erase (Finset.range k) (fun i => ((E.filter fun e => c e =
          i).card) ^ 2) ha_mem]
      rw [← Finset.add_sum_erase ((Finset.range k).erase a) (fun i => ((E.filter fun e => c e =
          i).card) ^ 2) hb_mem]
      have hrest : ∑ i ∈ ((Finset.range k).erase a).erase b, ((E.filter fun e => c' e =
          i).card) ^ 2 =
          ∑ i ∈ ((Finset.range k).erase a).erase b, ((E.filter fun e => c e = i).card) ^ 2 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hi
        rw [hclass_other i hi.2.1 hi.1]
      rw [hrest, hcard_a', hcard_b']
      change (M_a.card - 1) ^ 2 + ((M_b.card + 1) ^ 2 + _) < M_a.card ^ 2 + (M_b.card ^ 2 + _)
      have hdrop : (M_a.card - 1) ^ 2 + (M_b.card + 1) ^ 2 < M_a.card ^ 2 + M_b.card ^ 2 := by
        zify [show 1 ≤ M_a.card by omega]
        nlinarith
      omega
    have := hmin c' hc'_prop
    omega
  exact ⟨c, hc_prop, heq_diff, equitable_card_div_le E k c hc_prop heq_diff⟩

/-- Corollary of de Werra's Theorem: if `E.card = k * d` (`k > 0`) and max degree `≤ k`, then
`E` decomposes into `k` pairwise edge-disjoint matchings of exact size `d`. -/
theorem de_werra_exact_matchings
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : Finset (α × β)) (k d : ℕ) (hk : 0 < k)
    (hcard : E.card = k * d)
    (hrow : ∀ u, (E.filter fun e => e.1 = u).card ≤ k)
    (hcol : ∀ v, (E.filter fun e => e.2 = v).card ≤ k) :
    ∃ c : α × β → ℕ,
      IsProperEdgeColoring E k c ∧
      (∀ a < k, (E.filter fun e => c e = a).card = d) := by
  obtain ⟨c, hc_prop, _, hge⟩ := de_werra_equitable_edge_coloring E k hrow hcol
  have hge_d : ∀ a < k, d ≤ (E.filter fun e => c e = a).card := by
    intro a ha
    have h1 := hge a ha
    rwa [hcard, Nat.mul_div_cancel_left d hk] at h1
  have hsum_all : ∑ i ∈ Finset.range k, (E.filter fun e => c e = i).card =
      ∑ _i ∈ Finset.range k, d := by
    have h1 : ∑ i ∈ Finset.range k, (E.filter fun e => c e = i).card = E.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext e
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        exact ⟨fun ⟨_, _, he, _⟩ => he, fun he => ⟨c e, hc_prop.1 e he, he, rfl⟩⟩
      · intro i₁ _ i₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro e h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [h1, hcard, Finset.sum_const, Finset.card_range, smul_eq_mul]
  refine ⟨c, hc_prop, fun a ha => ?_⟩
  by_contra hne
  have hgt : d < (E.filter fun e => c e = a).card := lt_of_le_of_ne (hge_d a ha) (Ne.symm hne)
  have hstrict : ∑ _i ∈ Finset.range k, d < ∑ i ∈ Finset.range k, (E.filter fun e => c e =
      i).card :=
    Finset.sum_lt_sum (fun i hi => hge_d i (Finset.mem_range.mp hi)) ⟨a, Finset.mem_range.mpr ha,
        hgt⟩
  omega

end DeWerra

-- ============================================================================
-- SECTION 5: GALVIN'S LIST-EDGE-COLORING THEOREM (1995)
-- ============================================================================

section Galvin

/-- Canonical Galvin line-graph orientation induced by a proper edge-coloring `κ`:
left vertices prefer higher `κ`, right vertices prefer lower `κ`. -/
def GalvinDom {α β : Type*} (κ : α × β → ℕ) (e₁ e₂ : α × β) : Prop :=
  (e₁.1 = e₂.1 ∧ κ e₁ < κ e₂) ∨ (e₁.2 = e₂.2 ∧ κ e₂ < κ e₁)

instance {α β : Type*} [DecidableEq α] [DecidableEq β] (κ : α × β → ℕ) (e₁ e₂ : α × β) :
    Decidable (GalvinDom κ e₁ e₂) := by
  unfold GalvinDom; infer_instance

/-- **Galvin's Kernel Lemma (1995, Lemma 2.1):**
For any finite bipartite edge set `H` and row/column-injective ranking `κ`, the oriented line
graph `(H, GalvinDom κ)` has a kernel `K ⊆ H` (a matching dominating every edge in `H \ K`). -/
theorem exists_kernel_of_bipartite_prefs {α β : Type*} [DecidableEq α] [DecidableEq β]
    (κ : α × β → ℕ) :
    ∀ n : ℕ, ∀ H : Finset (α × β), H.card = n →
      (∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁.1 = e₂.1 → κ e₁ = κ e₂ → e₁ = e₂) →
      (∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁.2 = e₂.2 → κ e₁ = κ e₂ → e₁ = e₂) →
      ∃ K : Finset (α × β),
        K ⊆ H ∧
        IsBipartiteMatching K ∧
        (∀ e ∈ H \ K, ∃ e' ∈ K, GalvinDom κ e e') := by
  classical
  intro n
  induction n with
  | zero =>
    intro H hcard _ _
    have hH : H = ∅ := Finset.card_eq_zero.mp hcard
    subst hH
    exact ⟨∅, Finset.Subset.refl _, ⟨fun _ h => absurd h (Finset.notMem_empty _),
      fun _ h => absurd h (Finset.notMem_empty _)⟩, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | succ n ih =>
    intro H hcard hrow hcol
    -- For each active left vertex `u ∈ H.image Prod.fst`, choose its max-`κ` edge `best u ∈ H`
    have hbest_ex : ∀ u : α, u ∈ H.image Prod.fst →
        ∃ e ∈ H, e.1 = u ∧ ∀ e' ∈ H, e'.1 = u → κ e' ≤ κ e := by
      intro u hu
      have hne : (H.filter fun e => e.1 = u).Nonempty := by
        rcases Finset.mem_image.mp hu with ⟨e, he, rfl⟩
        exact ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
      obtain ⟨e, he, hmax⟩ := Finset.exists_max_image (H.filter fun e => e.1 = u) κ hne
      rcases Finset.mem_filter.mp he with ⟨heH, he1⟩
      exact ⟨e, heH, he1, fun e' he'H he'1 => hmax e' (Finset.mem_filter.mpr ⟨he'H, he'1⟩)⟩
    let best : (u : α) → u ∈ H.image Prod.fst → α × β :=
        fun u hu => Classical.choose (hbest_ex u hu)
    have hbest_mem : ∀ u hu, best u hu ∈ H := fun u hu => (Classical.choose_spec (hbest_ex u hu)).1
    have hbest_fst : ∀ u hu, (best u hu).1 = u :=
        fun u hu => (Classical.choose_spec (hbest_ex u hu)).2.1
    have hbest_max : ∀ u hu, ∀ e' ∈ H, e'.1 = u → κ e' ≤ κ (best u hu) :=
      fun u hu => (Classical.choose_spec (hbest_ex u hu)).2.2
    let S : Finset (α × β) := (H.image Prod.fst).attach.image fun x => best x.val x.property
    have hS_sub : S ⊆ H := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨⟨u, hu⟩, _, rfl⟩
      exact hbest_mem u hu
    have hS_row : ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁.1 = e₂.1 → e₁ = e₂ := by
      intro e₁ h1 e₂ h2 hfst
      rcases Finset.mem_image.mp h1 with ⟨⟨u₁, hu₁⟩, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨⟨u₂, hu₂⟩, _, rfl⟩
      rw [hbest_fst u₁ hu₁, hbest_fst u₂ hu₂] at hfst
      subst hfst; rfl
    by_cases hS_col : ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁.2 = e₂.2 → e₁ = e₂
    · -- Case 1: `S` is a matching, hence already a kernel!
      refine ⟨S, hS_sub, ⟨hS_row, hS_col⟩, ?_⟩
      intro e he
      rcases Finset.mem_sdiff.mp he with ⟨heH, heNotS⟩
      have hu : e.1 ∈ H.image Prod.fst := Finset.mem_image.mpr ⟨e, heH, rfl⟩
      let e' := best e.1 hu
      have he'S : e' ∈ S := Finset.mem_image.mpr ⟨⟨e.1, hu⟩, Finset.mem_attach _ _, rfl⟩
      have hne : e ≠ e' := fun h => heNotS (h ▸ he'S)
      have hfst : e.1 = e'.1 := (hbest_fst e.1 hu).symm
      have hle : κ e ≤ κ e' := hbest_max e.1 hu e heH rfl
      have hkne : κ e ≠ κ e' := fun h => hne (hrow e heH e' (hS_sub he'S) hfst h)
      exact ⟨e', he'S, Or.inl ⟨hfst, lt_of_le_of_ne hle hkne⟩⟩
    · -- Case 2: Two distinct edges `e₁, e₂ ∈ S` share a right endpoint; drop the worse one!
      push Not at hS_col
      rcases hS_col with ⟨a₁, ha₁, a₂, ha₂, hcol_eq, hne_a⟩
      have hkne : κ a₁ ≠ κ a₂ := fun h => hne_a (hcol a₁ (hS_sub ha₁) a₂ (hS_sub ha₂) hcol_eq h)
      -- Orient so `κ e₁ < κ e₂`
      have hex_ord : ∃ e₁ ∈ S, ∃ e₂ ∈ S, e₁.2 = e₂.2 ∧ e₁ ≠ e₂ ∧ κ e₁ < κ e₂ := by
        rcases lt_or_gt_of_ne hkne with hlt | hgt
        · exact ⟨a₁, ha₁, a₂, ha₂, hcol_eq, hne_a, hlt⟩
        · exact ⟨a₂, ha₂, a₁, ha₁, hcol_eq.symm, hne_a.symm, hgt⟩
      rcases hex_ord with ⟨e₁, he₁S, e₂, he₂S, hcol12, hne12, hklt⟩
      have he₁_max : ∀ e' ∈ H, e'.1 = e₁.1 → κ e' ≤ κ e₁ := by
        rcases Finset.mem_image.mp he₁S with ⟨⟨u₁, hu₁⟩, _, rfl⟩
        rw [hbest_fst u₁ hu₁]
        exact hbest_max u₁ hu₁
      let H' := H.erase e₂
      have hH'_card : H'.card = n := by
        rw [Finset.card_erase_of_mem (hS_sub he₂S)]; omega
      obtain ⟨K, hKsub, hKmatch, hKdom⟩ := ih H' hH'_card
        (fun x hx y hy => hrow x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
        (fun x hx y hy => hcol x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
      refine ⟨K, hKsub.trans (Finset.erase_subset _ _), hKmatch, ?_⟩
      intro e he
      rcases Finset.mem_sdiff.mp he with ⟨heH, heNotK⟩
      by_cases hee₂ : e = e₂
      · subst hee₂
        by_cases he₁K : e₁ ∈ K
        · exact ⟨e₁, he₁K, Or.inr ⟨hcol12.symm, hklt⟩⟩
        · have he₁H' : e₁ ∈ H' \ K :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne12, hS_sub he₁S⟩, he₁K⟩
          obtain ⟨e', he'K, hdom'⟩ := hKdom e₁ he₁H'
          rcases hdom' with ⟨hfst, hkgt⟩ | ⟨hsnd, hklt'⟩
          · have hle := he₁_max e' (Finset.mem_of_mem_erase (hKsub he'K)) hfst.symm
            omega
          · exact ⟨e', he'K, Or.inr ⟨hcol12.symm.trans hsnd, lt_trans hklt' hklt⟩⟩
      · exact hKdom e (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hee₂, heH⟩, heNotK⟩)

/-- **Bondy–Boppana–Siegel Kernel List-Coloring Induction:**
If every edge `e ∈ E` has list size strictly exceeding its out-degree under `GalvinDom κ`,
then `E` admits a proper list-edge-coloring from `L`. -/
theorem list_edge_coloring_of_dom_outdeg {α β : Type*} [DecidableEq α] [DecidableEq β]
    (κ : α × β → ℕ) :
    ∀ n : ℕ, ∀ (E : Finset (α × β)) (L : α × β → Finset ℕ),
      E.card = n →
      (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁.1 = e₂.1 → κ e₁ = κ e₂ → e₁ = e₂) →
      (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁.2 = e₂.2 → κ e₁ = κ e₂ → e₁ = e₂) →
      (∀ e ∈ E, (E.filter fun e' => GalvinDom κ e e').card < (L e).card) →
      ∃ c : α × β → ℕ,
        (∀ e ∈ E, c e ∈ L e) ∧
        (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁.1 = e₂.1 → c e₁ = c e₂ → e₁ = e₂) ∧
        (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁.2 = e₂.2 → c e₁ = c e₂ → e₁ = e₂) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E L hcard hrow hcol hout
    by_cases hE : E = ∅
    · subst hE
      exact ⟨fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _),
        fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩
    · obtain ⟨e₀, he₀⟩ := Finset.ne_empty_iff_nonempty.mp hE
      have hL₀_pos : 0 < (L e₀).card := Nat.lt_of_le_of_lt (Nat.zero_le _) (hout e₀ he₀)
      obtain ⟨col, hcol_mem⟩ := Finset.card_pos.mp hL₀_pos
      let H := E.filter fun e => col ∈ L e
      have he₀H : e₀ ∈ H := Finset.mem_filter.mpr ⟨he₀, hcol_mem⟩
      obtain ⟨K, hKsub, hKmatch, hKdom⟩ := exists_kernel_of_bipartite_prefs κ H.card H rfl
        (fun x hx y hy => hrow x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)
        (fun x hx y hy => hcol x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)
      have hK_nonempty : K.Nonempty := by
        by_contra hKemp
        rw [Finset.not_nonempty_iff_eq_empty] at hKemp
        subst hKemp
        obtain ⟨e', he'K, _⟩ := hKdom e₀ (Finset.mem_sdiff.mpr ⟨he₀H, Finset.notMem_empty _⟩)
        exact Finset.notMem_empty _ he'K
      have hK_sub_E : K ⊆ E := hKsub.trans (Finset.filter_subset _ E)
      let E' := E \ K
      let L' : α × β → Finset ℕ := fun e => (L e).erase col
      have hE'_lt : E'.card < n := by
        rw [Finset.card_sdiff_of_subset hK_sub_E]
        have hpos : 0 < K.card := Finset.card_pos.mpr hK_nonempty
        have hle : K.card ≤ E.card := Finset.card_le_card hK_sub_E
        omega
      have hout' : ∀ e ∈ E', (E'.filter fun e' => GalvinDom κ e e').card < (L' e).card := by
        intro e he
        rcases Finset.mem_sdiff.mp he with ⟨heE, heNotK⟩
        by_cases hmem : col ∈ L e
        · have heH : e ∈ H \ K := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨heE, hmem⟩, heNotK⟩
          obtain ⟨e', he'K, hdom⟩ := hKdom e heH
          have hssub : E'.filter (fun x => GalvinDom κ e x) ⊂ E.filter (fun x => GalvinDom κ e x)
              := by
            rw [Finset.ssubset_iff_of_subset (Finset.filter_subset_filter _ Finset.sdiff_subset)]
            refine ⟨e', Finset.mem_filter.mpr ⟨hK_sub_E he'K, hdom⟩, ?_⟩
            intro h
            exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 he'K
          have hlt1 := Finset.card_lt_card hssub
          have hlt2 := hout e heE
          have hcardL' : (L' e).card + 1 = (L e).card := by
            have h1 : (L' e).card = (L e).card - 1 := Finset.card_erase_of_mem hmem
            have hpos := Finset.card_pos.mpr ⟨col, hmem⟩
            omega
          omega
        · have hL'eq : L' e = L e := Finset.erase_eq_of_notMem hmem
          rw [hL'eq]
          exact lt_of_le_of_lt
            (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset))
            (hout e heE)
      obtain ⟨c', hc'_mem, hc'_row, hc'_col⟩ := ih E'.card hE'_lt E' L' rfl
        (fun x hx y hy => hrow x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1)
        (fun x hx y hy => hcol x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1)
        hout'
      let c : α × β → ℕ := fun e => if e ∈ K then col else c' e
      have hc'_ne_col : ∀ e ∈ E', c' e ≠ col := fun e he =>
        (Finset.mem_erase.mp (hc'_mem e he)).1
      refine ⟨c, ?_, ?_, ?_⟩
      · intro e he
        dsimp [c]; split_ifs with hK
        · exact (Finset.mem_filter.mp (hKsub hK)).2
        · exact Finset.mem_of_mem_erase (hc'_mem e (Finset.mem_sdiff.mpr ⟨he, hK⟩))
      · intro e₁ he₁ e₂ he₂ h1 heq
        dsimp [c] at heq
        by_cases hK1 : e₁ ∈ K <;> by_cases hK2 : e₂ ∈ K <;> simp only [hK1, hK2, ↓reduceIte] at heq
        · exact hKmatch.1 e₁ hK1 e₂ hK2 h1
        · exact absurd heq.symm (hc'_ne_col e₂ (Finset.mem_sdiff.mpr ⟨he₂, hK2⟩))
        · exact absurd heq (hc'_ne_col e₁ (Finset.mem_sdiff.mpr ⟨he₁, hK1⟩))
        · exact hc'_row e₁ (Finset.mem_sdiff.mpr ⟨he₁, hK1⟩) e₂ (Finset.mem_sdiff.mpr ⟨he₂,
              hK2⟩) h1 heq
      · intro e₁ he₁ e₂ he₂ h2 heq
        dsimp [c] at heq
        by_cases hK1 : e₁ ∈ K <;> by_cases hK2 : e₂ ∈ K <;> simp only [hK1, hK2, ↓reduceIte] at heq
        · exact hKmatch.2 e₁ hK1 e₂ hK2 h2
        · exact absurd heq.symm (hc'_ne_col e₂ (Finset.mem_sdiff.mpr ⟨he₂, hK2⟩))
        · exact absurd heq (hc'_ne_col e₁ (Finset.mem_sdiff.mpr ⟨he₁, hK1⟩))
        · exact hc'_col e₁ (Finset.mem_sdiff.mpr ⟨he₁, hK1⟩) e₂ (Finset.mem_sdiff.mpr ⟨he₂,
              hK2⟩) h2 heq

/-- **Galvin's List-Edge-Coloring Theorem for Bipartite Graphs (1995):**
Every simple bipartite graph `E ⊆ α × β` of maximum degree `≤ p` with edge color lists `L e`
of size `≥ p` admits a proper edge-coloring `c` with `c e ∈ L e` for every `e ∈ E`. -/
theorem galvin_list_edge_coloring
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : Finset (α × β)) (p : ℕ) (L : α × β → Finset ℕ)
    (hrow : ∀ u, (E.filter fun e => e.1 = u).card ≤ p)
    (hcol : ∀ v, (E.filter fun e => e.2 = v).card ≤ p)
    (hL : ∀ e ∈ E, p ≤ (L e).card) :
    ∃ c : α × β → ℕ,
      (∀ e ∈ E, c e ∈ L e) ∧
      (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁.1 = e₂.1 → c e₁ = c e₂ → e₁ = e₂) ∧
      (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁.2 = e₂.2 → c e₁ = c e₂ → e₁ = e₂) := by
  classical
  obtain ⟨κ, hκ_lt, hκ_row, hκ_col⟩ := konig_edge_coloring E p hrow hcol
  apply list_edge_coloring_of_dom_outdeg κ E.card E L rfl hκ_row hκ_col
  intro e he
  have hκe_lt : κ e < p := hκ_lt e he
  let S₁ := E.filter fun e' => e'.1 = e.1 ∧ κ e < κ e'
  let S₂ := E.filter fun e' => e'.2 = e.2 ∧ κ e' < κ e
  have hsub : E.filter (fun e' => GalvinDom κ e e') ⊆ S₁ ∪ S₂ := by
    intro e' he'
    rcases Finset.mem_filter.mp he' with ⟨he'E, (⟨h1, hlt⟩ | ⟨h2, hlt⟩)⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he'E, h1.symm, hlt⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he'E, h2.symm, hlt⟩)
  have hS₁_le : S₁.card ≤ p - 1 - κ e := by
    have hinj : Set.InjOn κ S₁ := by
      intro x hx y hy hxy
      rcases Finset.mem_filter.mp hx with ⟨hxE, hx1, _⟩
      rcases Finset.mem_filter.mp hy with ⟨hyE, hy1, _⟩
      exact hκ_row x hxE y hyE (hx1.trans hy1.symm) hxy
    rw [← Finset.card_image_of_injOn hinj]
    have himg : S₁.image κ ⊆ (Finset.range p).filter (fun c => κ e < c) := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
      rcases Finset.mem_filter.mp hx with ⟨hxE, _, hgt⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hκ_lt x hxE), hgt⟩
    have hcard_rhs : ((Finset.range p).filter (fun c => κ e < c)).card = p - 1 - κ e := by
      have hbij : ((Finset.range p).filter (fun c => κ e < c)).card =
          (Finset.range (p - 1 - κ e)).card := by
        refine Finset.card_bij (fun c _ => c - (κ e + 1)) ?_ ?_ ?_
        · intro c hc
          rcases Finset.mem_filter.mp hc with ⟨hcr, hgt⟩
          rw [Finset.mem_range] at hcr ⊢
          omega
        · intro c₁ h1 c₂ h2 heq
          have hgt1 := (Finset.mem_filter.mp h1).2
          have hgt2 := (Finset.mem_filter.mp h2).2
          omega
        · intro x hx
          rw [Finset.mem_range] at hx
          refine ⟨x + (κ e +
              1), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
      rw [hbij, Finset.card_range]
    exact le_trans (Finset.card_le_card himg) hcard_rhs.le
  have hS₂_le : S₂.card ≤ κ e := by
    have hinj : Set.InjOn κ S₂ := by
      intro x hx y hy hxy
      rcases Finset.mem_filter.mp hx with ⟨hxE, hx2, _⟩
      rcases Finset.mem_filter.mp hy with ⟨hyE, hy2, _⟩
      exact hκ_col x hxE y hyE (hx2.trans hy2.symm) hxy
    rw [← Finset.card_image_of_injOn hinj]
    have himg : S₂.image κ ⊆ Finset.range (κ e) := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2.2
    exact le_trans (Finset.card_le_card himg) (Finset.card_range (κ e)).le
  have htot : (E.filter fun e' => GalvinDom κ e e').card ≤ S₁.card + S₂.card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le S₁ S₂)
  have hLe := hL e he
  omega

end Galvin

end HalfBoundedWPC

end

end Papers.wide_partition_half_bounded
