module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Extremal Permutations and Good-Slope Gap Bounds over Residue Rings: Fibre-Join
Classifications and Infinite Families for n = 3pq (q ≥ 2p − 3) and n = 25q",
Hexagon 2612.01054v1 (9 December 2026), https://hexagonmath.org/2612.01054v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/bhunia-good-slopes-lean/tree/2da45f83e8fbb7cee53b56520a127a8d45643c07
-/

public import Papers.bhunia_good_slopes.Part10

/-!
# Extremal Permutations and Good-Slope Gap Bounds over Residue Rings: Fibre-Join Classifications
and Infinite Families for n = 3pq (q ≥ 2p − 3) and n = 25q (Part 11)

Part 11 of 12 of the Lean 4 formalization of Hexagon `2612.01054v1`.
-/

namespace Papers.bhunia_good_slopes

@[expose] public section

namespace BhuniaGoodSlopes
open Finset

/-- Lemma 5.5 (Case 3A — `n = 175 = 25 * 7`, `M = C_r ×ˢ B`, `B.card = 3`):
    Eliminates the final Case 3A configuration via Sublemma 5.5a + Rédei over `F_5` +
    global double-counting `25 ≥ 9 * m + k ≥ 29`. -/
lemma case3A_175 (g₁ : ZMod 25 × ZMod 7 → ZMod 25) (g₂ : ZMod 25 × ZMod 7 → ZMod 7)
    (r : (ZMod 5)ˣ) (B : Finset (ZMod 7)ˣ) (hBcard : B.card = 3)
    (hM : MissingUnits g₁ g₂ = z25Coset r ×ˢ B) : False := by
  have h5p : Nat.Prime 5 := by decide
  have h7p : Nat.Prime 7 := by decide
  have : Fact (Nat.Prime 5) := ⟨h5p⟩
  have : Fact (Nat.Prime 7) := ⟨h7p⟩
  -- Pick one fixed α := cosetUnit h5p r 0 ∈ z25Coset r
  set α : (ZMod 25)ˣ := cosetUnit h5p r 0
  have hαC : α ∈ z25Coset r := Finset.mem_image_of_mem _ (Finset.mem_univ 0)
  have hrow_eq : missingRow g₁ g₂ α = B := by
    ext γ; rw [mem_missingRow, hM, Finset.mem_product]
    exact ⟨And.right, fun h => ⟨hαC, h⟩⟩
  have hcol_eq : ∀ γ ∈ B, missingCol g₁ g₂ γ = z25Coset r := by
    intro γ hγ; ext β; rw [mem_missingCol, hM, Finset.mem_product]
    exact ⟨And.left, fun h => ⟨h, hγ⟩⟩
  -- Extract the 3 good columns Γ = univ \ B
  let Γ : Finset (ZMod 7)ˣ := Finset.univ \ B
  have hΓ_card : Γ.card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_units_zmod,
      totient_prime h7p, hBcard]
  obtain ⟨g₁', g₂', g₃', hg12, hg13, hg23, hΓ_eq⟩ := Finset.card_eq_three.mp hΓ_card
  have hγ_good : ∀ γ ∈ ({g₁', g₂', g₃'} : Finset (ZMod 7)ˣ), γ ∉ missingRow g₁ g₂ α := by
    intro γ hγ
    rw [hrow_eq]
    have hmem : γ ∈ Γ := by rw [hΓ_eq]; exact hγ
    exact (Finset.mem_sdiff.mp hmem).2
  obtain ⟨hr1, hr2, _, hr4, _⟩ := row_projection g₁ g₂ α ⟨g₁', hγ_good g₁' (by simp)⟩
  -- Step 1: Apply Sublemma 5.5a to every rowSet g₁ g₂ α z (z : ZMod 25) and γ ∈ B!
  have hS_profile : ∀ (z : ZMod 25) (γ : (ZMod 7)ˣ), γ ∈ B →
      (∀ c : ZMod 7,
        let k := ((rowFibre g₁ α z) ∩ (colFibre g₂ γ c)).card
        k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 7) ∧
      (¬ IsCollinear (rowSet g₁ g₂ α z) →
        (∀ c : ZMod 7,
          let k := ((rowFibre g₁ α z) ∩ (colFibre g₂ γ c)).card
          k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 4) ∧
        ((∃ c : ZMod 7, ((rowFibre g₁ α z) ∩ (colFibre g₂ γ c)).card = 4) ∨
         (Finset.univ.filter (fun c : ZMod 7 =>
           ((rowFibre g₁ α z) ∩ (colFibre g₂ γ c)).card = 2)).card = 3)) := by
    intro z γ hγB
    have hne_g : ∀ g ∈ ({g₁', g₂', g₃'} : Finset (ZMod 7)ˣ),
      some (-(γ : ZMod 7)) ≠ some (-(g : ZMod 7)) := by
      intro g hg heq
      injection heq with h'
      have : γ = g := Units.ext (neg_inj.mp h')
      rw [← this] at hg
      exact hγ_good γ hg (by rw [hrow_eq]; exact hγB)
    have hne12 : some (-(g₁' : ZMod 7)) ≠ some (-(g₂' : ZMod 7)) := fun h => by
      injection h with h'; exact hg12 (Units.ext (neg_inj.mp h'))
    have hne13 : some (-(g₁' : ZMod 7)) ≠ some (-(g₃' : ZMod 7)) := fun h => by
      injection h with h'; exact hg13 (Units.ext (neg_inj.mp h'))
    have hne23 : some (-(g₂' : ZMod 7)) ≠ some (-(g₃' : ZMod 7)) := fun h => by
      injection h with h'; exact hg23 (Units.ext (neg_inj.mp h'))
    have hnc_part : ¬ IsCollinear (rowSet g₁ g₂ α z) →
        (∀ c : ZMod 7,
          let k := ((rowFibre g₁ α z) ∩ (colFibre g₂ γ c)).card
          k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 4) ∧
        ((∃ c : ZMod 7, ((rowFibre g₁ α z) ∩ (colFibre g₂ γ c)).card = 4) ∨
         (Finset.univ.filter (fun c : ZMod 7 =>
           ((rowFibre g₁ α z) ∩ (colFibre g₂ γ c)).card = 2)).card = 3) := by
      intro hnc
      have hf7 := f7_three_avoided_dirs (rowSet g₁ g₂ α z) (hr1 z).2.2
        hne12 hne13 hne23
        (hr2 z g₁' (hγ_good g₁' (by simp)))
        (hr2 z g₂' (hγ_good g₂' (by simp)))
        (hr2 z g₃' (hγ_good g₃' (by simp)))
        (γ : ZMod 7) (hne_g g₁' (by simp)) (hne_g g₂' (by simp)) (hne_g g₃' (by simp)) hnc
      simpa only [hr4 γ z] using hf7
    refine ⟨?_, hnc_part⟩
    intro c
    by_cases hcol : IsCollinear (rowSet g₁ g₂ α z)
    · rw [hr4 γ z c]
      rcases collinear_slope_trichotomy (hr1 z).2.2 hcol (γ : ZMod 7) c with h0 | h1 | h7
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inr (Or.inr h7)))
    · rcases (hnc_part hcol).1 c with h0 | h1 | h2 | h4
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  -- Steps 2–5: For every γ ∈ B and c : ZMod 7 where α fails on P := colSet g₁ g₂ γ c,
  -- the fibre-size profile of F_α on Ψ_{γ, c} is UNIQUELY (7, 7, 7, 2, 2)!
  -- Namely: #{z | |Φ_{α,z} ∩ Ψ_{γ,c}| = 7} = 3, #{z | = 2} = 2, and NO z has size 4!
  have hcol_good : ∀ γ ∈ B, ∃ α₀ : (ZMod 25)ˣ, α₀ ∉ missingCol g₁ g₂ γ := by
    intro γ hγ
    have hlt : (missingCol g₁ g₂ γ).card < (Finset.univ : Finset (ZMod 25)ˣ).card := by
      rw [hcol_eq γ hγ, card_z25Coset, Finset.card_univ, card_units_zmod,
        show (25 : ℕ) = 5 ^ 2 by norm_num, totient_prime_pow h5p (by omega)]
      norm_num
    obtain ⟨α₀, _, hα₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨α₀, hα₀⟩
  have hbad_fibre_profile : ∀ γ ∈ B, ∀ c : ZMod 7,
      (∀ z : ZMod 25, ((rowFibre g₁ α z) ∩ (colFibre g₂ γ c)).card ≠ 4) ∧
      (α ∉ GoodUnitsOfSet (colSet g₁ g₂ γ c) →
        (Finset.univ.filter (fun z : ZMod 25 =>
          ((rowFibre g₁ α z) ∩ (colFibre g₂ γ c)).card = 7)).card = 3 ∧
        (Finset.univ.filter (fun z : ZMod 25 =>
          ((rowFibre g₁ α z) ∩ (colFibre g₂ γ c)).card = 2)).card = 2) ∧
      (α ∈ GoodUnitsOfSet (colSet g₁ g₂ γ c) →
        ∀ z : ZMod 25, ((rowFibre g₁ α z) ∩ (colFibre g₂ γ c)).card = 1) := by
    intro γ hγB c
    obtain ⟨hc1, hc2, hc3⟩ := col_projection g₁ g₂ γ (hcol_good γ hγB)
    set P := colSet g₁ g₂ γ c
    have hPcard : P.card = 25 := (hc1 c).2.2
    -- Every good unit α' ∈ univ \ z25Coset r is good on P
    have hother_good : ∀ r' : (ZMod 5)ˣ, r' ≠ r → cosetMissing h5p P r' = ∅ := by
      intro r' hr'
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      rw [mem_cosetMissing] at hj
      have hnot : cosetUnit h5p r' j ∉ missingCol g₁ g₂ γ := by
        rw [hcol_eq γ hγB, mem_z25Coset_iff]
        change (splitUnitPrimeSq h5p ((splitUnitPrimeSq h5p).symm (r', j))).1 ≠ r
        rw [Equiv.apply_symm_apply]; exact hr'
      exact hj ((hc2 _).mp hnot c)
    -- If α is good on P, every fibre of F_α on P has size 1!
    have hgood_case : α ∈ GoodUnitsOfSet P →
        ∀ z : ZMod 25, ((rowFibre g₁ α z) ∩ (colFibre g₂ γ c)).card = 1 := by
      intro hgood z
      rw [hc3 α z c]
      rw [mem_GoodUnitsOfSet] at hgood
      have himg : P.image (fun sy => sy.2 + (α : ZMod 25) * sy.1) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
          rw [Finset.card_image_of_injOn hgood, hPcard, Finset.card_univ, ZMod.card])
      have hmem : z ∈ P.image (fun sy => sy.2 + (α : ZMod 25) * sy.1) := by
        rw [himg]; exact Finset.mem_univ _
      rw [Finset.mem_image] at hmem
      obtain ⟨sy₀, hsy₀, hval₀⟩ := hmem
      have hsing : P.filter (fun sy => sy.2 + (α : ZMod 25) * sy.1 = z) = {sy₀} := by
        ext sy
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hsy, hval⟩; exact hgood hsy hsy₀ (hval.trans hval₀.symm)
        · rintro rfl; exact ⟨hsy₀, hval₀⟩
      rw [hsing, Finset.card_singleton]
    -- Now analyze the bad case: α ∉ GoodUnitsOfSet P!
    have hbad_case : α ∉ GoodUnitsOfSet P →
        (∀ z : ZMod 25, ((rowFibre g₁ α z) ∩ (colFibre g₂ γ c)).card ≠ 4) ∧
        (Finset.univ.filter (fun z : ZMod 25 =>
          ((rowFibre g₁ α z) ∩ (colFibre g₂ γ c)).card = 7)).card = 3 ∧
        (Finset.univ.filter (fun z : ZMod 25 =>
          ((rowFibre g₁ α z) ∩ (colFibre g₂ γ c)).card = 2)).card = 2 := by
      intro hbad
      -- Pick the 3 other cosets r₁, r₂, r₃ ≠ r in (ZMod 5)ˣ
      have hother3 : (Finset.univ.erase r : Finset (ZMod 5)ˣ).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_units_zmod,
          totient_prime h5p]
      obtain ⟨r₁, r₂, r₃, hr12, hr13, hr23, herase⟩ := Finset.card_eq_three.mp hother3
      have hr1_ne : r₁ ≠ r := (Finset.mem_erase.mp (by rw [herase]; simp)).1
      have hr2_ne : r₂ ≠ r := (Finset.mem_erase.mp (by rw [herase]; simp)).1
      have hr3_ne : r₃ ≠ r := (Finset.mem_erase.mp (by rw [herase]; simp)).1
      -- By full_coset_rigidity (using good coset r₁), X = P mod 5 has |X| = 5 with uniform mult 5!
      obtain ⟨_, hX_card, hX_mult, _⟩ := full_coset_rigidity h5p P hPcard r₁ (hother_good r₁ hr1_ne)
      let X : Finset (ZMod 5 × ZMod 5) :=
        P.image (fun sy => ((splitPrimeSq 5 h5p sy.1).1, (splitPrimeSq 5 h5p sy.2).1))
      -- Helper: any 5-point subset S₅ ⊆ (ZMod 5)² avoiding -r₁, -r₂, -r₃ is a line of direction
      -- none, some 0, or some (-r)!
      have hf5_line_3 : ∀ S₅ : Finset (ZMod 5 × ZMod 5), S₅.card = 5 →
          some (-(r₁ : ZMod 5)) ∉ determinedDirs S₅ →
          some (-(r₂ : ZMod 5)) ∉ determinedDirs S₅ →
          some (-(r₃ : ZMod 5)) ∉ determinedDirs S₅ →
          (∃ c₀ : ZMod 5, ∀ pt ∈ S₅, pt.1 = c₀) ∨
          (∃ c₀ : ZMod 5, ∀ pt ∈ S₅, pt.2 = c₀) ∨
          (∃ u₀ : ZMod 5, ∀ pt ∈ S₅, pt.2 + (r : ZMod 5) * pt.1 = u₀) := by
        intro S₅ hS5 hav1 hav2 hav3
        have hcol : IsCollinear S₅ := by
          by_contra hnc
          let av : Finset (Option (ZMod 5)) :=
            {some (-(r₁ : ZMod 5)), some (-(r₂ : ZMod 5)), some (-(r₃ : ZMod 5))}
          have hav_c : av.card = 3 := by
            have h12' : some (-(r₁ : ZMod 5)) ≠ some (-(r₂ : ZMod 5)) := fun h => by
              injection h with h'; exact hr12 (Units.ext (neg_inj.mp h'))
            have h13' : some (-(r₁ : ZMod 5)) ≠ some (-(r₃ : ZMod 5)) := fun h => by
              injection h with h'; exact hr13 (Units.ext (neg_inj.mp h'))
            have h23' : some (-(r₂ : ZMod 5)) ≠ some (-(r₃ : ZMod 5)) := fun h => by
              injection h with h'; exact hr23 (Units.ext (neg_inj.mp h'))
            rw [Finset.card_insert_of_notMem (by simp [h12', h13']), Finset.card_pair h23']
          have hdisj : Disjoint (determinedDirs S₅) av := by
            rw [Finset.disjoint_left]
            intro δ hδ ha
            simp only [av, Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl | rfl
            · exact hav1 hδ
            · exact hav2 hδ
            · exact hav3 hδ
          have hunion : (determinedDirs S₅ ∪ av).card ≤ 6 :=
            (Finset.card_le_univ _).trans (by rw [Fintype.card_option, ZMod.card])
          rw [Finset.card_union_of_disjoint hdisj, hav_c] at hunion
          have hred := redei_direction_theorem h5p (by omega) S₅ hS5 hnc
          omega
        classical
        obtain ⟨δ, c₀, hEq⟩ := eq_line_of_collinear_card hS5 hcol
        cases δ with
        | none =>
          left
          refine ⟨c₀, fun pt hpt => ?_⟩
          rw [hEq] at hpt
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, OnLine] at hpt
          exact hpt
        | some d =>
          by_cases hd0 : d = 0
          · subst hd0
            right; left
            refine ⟨c₀, fun pt hpt => ?_⟩
            rw [hEq] at hpt
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, OnLine] at hpt
            linear_combination hpt
          · -- d ≠ 0: d = -(w : ZMod 5) for some unit w : (ZMod 5)ˣ; must equal r!
            set w : (ZMod 5)ˣ := Units.mk0 (-d) (neg_ne_zero.mpr hd0)
            have hwr : w = r := by
              by_contra hne_r
              have hw_in : w ∈ ({r₁, r₂, r₃} : Finset (ZMod 5)ˣ) := by
                rw [← herase]; exact Finset.mem_erase.mpr ⟨hne_r, Finset.mem_univ _⟩
              have hmem_dir : some d ∈ determinedDirs S₅ := by
                rw [mem_determinedDirs]
                have h0 : (0, c₀) ∈ S₅ := by rw [hEq]; simp [OnLine]
                have h1 : (1, d + c₀) ∈ S₅ := by rw [hEq]; simp [OnLine]
                exact ⟨(0, c₀), h0, (1, d + c₀), h1, by simp, by ring⟩
              have hdw : -(w : ZMod 5) = d := neg_neg d
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
              rcases hw_in with rfl | rfl | rfl
              · exact hav1 (hdw.symm ▸ hmem_dir)
              · exact hav2 (hdw.symm ▸ hmem_dir)
              · exact hav3 (hdw.symm ▸ hmem_dir)
            right; right
            refine ⟨c₀, fun pt hpt => ?_⟩
            rw [hEq] at hpt
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, OnLine] at hpt
            have hr_eq : (r : ZMod 5) = -d := by rw [← hwr]; rfl
            rw [hr_eq]; linear_combination hpt
      -- X avoids -r₁, -r₂, -r₃ (because each good coset r' has |modPFibre P r' u| = 5, so each
      -- line meets X in ≤ 1 point!)
      have hX_av : ∀ r' : (ZMod 5)ˣ, r' ≠ r → some (-(r' : ZMod 5)) ∉ determinedDirs X := by
        intro r' hr' hmem
        have hr'_good : cosetUnit h5p r' 0 ∈ GoodUnitsOfSet P := by
          by_contra hnot
          have hm : (0 : ZMod 5) ∈ cosetMissing h5p P r' := (mem_cosetMissing h5p).mpr hnot
          rw [hother_good r' hr'] at hm; exact Finset.notMem_empty _ hm
        have hfib5 := ((modP_coset_proj h5p P hPcard r' ⟨0, hr'_good⟩).1)
        rw [mem_determinedDirs] at hmem
        obtain ⟨a, ha, b, hb, hab, hslope⟩ := hmem
        set u := a.2 + (r' : ZMod 5) * a.1
        have hu_b : b.2 + (r' : ZMod 5) * b.1 = u := by dsimp [u]; linear_combination -hslope
        let Fa :=
          P.filter (fun sy => ((splitPrimeSq 5 h5p sy.1).1, (splitPrimeSq 5 h5p sy.2).1) = a)
        let Fb :=
          P.filter (fun sy => ((splitPrimeSq 5 h5p sy.1).1, (splitPrimeSq 5 h5p sy.2).1) = b)
        have hdisj : Disjoint Fa Fb := by
          rw [Finset.disjoint_left]; intro sy h1 h2
          exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hsub : Fa ∪ Fb ⊆ modPFibre h5p P r' u := by
          intro sy hsy
          rcases Finset.mem_union.mp hsy with h1 | h2
          · simp only [Fa, Finset.mem_filter] at h1
            refine Finset.mem_filter.mpr ⟨h1.1, ?_⟩
            rw [(Prod.mk.inj h1.2).1, (Prod.mk.inj h1.2).2]
          · simp only [Fb, Finset.mem_filter] at h2
            refine Finset.mem_filter.mpr ⟨h2.1, ?_⟩
            rw [(Prod.mk.inj h2.2).1, (Prod.mk.inj h2.2).2, hu_b]
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, (hfib5 u).1] at hle
        have hFa5 : Fa.card = 5 := hX_mult a ha
        have hFb5 : Fb.card = 5 := hX_mult b hb
        omega
      -- For every pt ∈ X, its lift Q_pt = {(S, Y)} ⊆ (ZMod 5)² has card 5 and avoids -r₁, -r₂, -r₃!
      let Qpt (pt : ZMod 5 × ZMod 5) : Finset (ZMod 5 × ZMod 5) :=
        (P.filter (fun sy => ((splitPrimeSq 5 h5p sy.1).1, (splitPrimeSq 5 h5p sy.2).1) = pt)).image
          (fun sy => ((splitPrimeSq 5 h5p sy.1).2, (splitPrimeSq 5 h5p sy.2).2))
      have hQpt_props : ∀ pt ∈ X,
          (Qpt pt).card = 5 ∧
          ((∃ c₀ : ZMod 5, ∀ qv ∈ Qpt pt, qv.1 = c₀) ∨
           (∃ c₀ : ZMod 5, ∀ qv ∈ Qpt pt, qv.2 = c₀) ∨
           (∃ v₀ : ZMod 5, ∀ qv ∈ Qpt pt, qv.2 + (r : ZMod 5) * qv.1 = v₀)) := by
        intro pt hpt
        have hinj : Set.InjOn (fun sy : ZMod 25 × ZMod 25 =>
            ((splitPrimeSq 5 h5p sy.1).2, (splitPrimeSq 5 h5p sy.2).2))
            ((P.filter (fun sy =>
              ((splitPrimeSq 5 h5p sy.1).1, (splitPrimeSq 5 h5p sy.2).1) = pt)) : Set _) := by
          intro x hx y hy hxy
          simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
          dsimp only at hxy
          apply Prod.ext
          · apply (splitPrimeSq 5 h5p).injective
            exact Prod.ext (((Prod.mk.inj hx.2).1).trans ((Prod.mk.inj hy.2).1).symm)
              (Prod.mk.inj hxy).1
          · apply (splitPrimeSq 5 h5p).injective
            exact Prod.ext (((Prod.mk.inj hx.2).2).trans ((Prod.mk.inj hy.2).2).symm)
              (Prod.mk.inj hxy).2
        have hcard5 : (Qpt pt).card = 5 := by
          rw [Finset.card_image_of_injOn hinj]; exact hX_mult pt hpt
        have hav_r' : ∀ r' : (ZMod 5)ˣ, r' ≠ r → some (-(r' : ZMod 5)) ∉ determinedDirs (Qpt pt) :=
          by
          intro r' hr' hmem
          have hr'_good : cosetUnit h5p r' 0 ∈ GoodUnitsOfSet P := by
            by_contra hnot
            have hm : (0 : ZMod 5) ∈ cosetMissing h5p P r' := (mem_cosetMissing h5p).mpr hnot
            rw [hother_good r' hr'] at hm; exact Finset.notMem_empty _ hm
          rw [mem_GoodUnitsOfSet] at hr'_good
          rw [mem_determinedDirs] at hmem
          obtain ⟨a, ha, b, hb, hab, hslope⟩ := hmem
          rw [Finset.mem_image] at ha hb
          obtain ⟨x, hx, rfl⟩ := ha; obtain ⟨y, hy, rfl⟩ := hb
          simp only [Finset.mem_filter] at hx hy
          have hxy : x = y := by
            apply hr'_good hx.1 hy.1
            apply (splitPrimeSq 5 h5p).injective
            rw [splitPrimeSq_add_coset_mul, splitPrimeSq_add_coset_mul]
            have h1x := (Prod.mk.inj hx.2).1; have h2x := (Prod.mk.inj hx.2).2
            have h1y := (Prod.mk.inj hy.2).1; have h2y := (Prod.mk.inj hy.2).2
            rw [h1x, h2x, h1y, h2y]
            refine Prod.ext rfl ?_
            dsimp only at hslope
            linear_combination hslope
          exact hab (by rw [hxy])
        exact ⟨hcard5,
          hf5_line_3 (Qpt pt) hcard5 (hav_r' r₁ hr1_ne) (hav_r' r₂ hr2_ne) (hav_r' r₃ hr3_ne)⟩
      -- Helper: for any pt ∈ X, the high-digit map qv ↦ qv.2 + r * qv.1 on Qpt pt either takes
      -- ONE value 5 times (slope -r)
      -- or takes ALL 5 values once each (H/V)!
      have hQpt_fib : ∀ pt ∈ X,
          (∃ v₀ : ZMod 5, ∀ i : ZMod 5,
            ((Qpt pt).filter (fun qv => qv.2 + (r : ZMod 5) * qv.1 = i)).card = if i =
              v₀ then 5 else 0) ∨
          (∀ i : ZMod 5, ((Qpt pt).filter (fun qv => qv.2 + (r : ZMod 5) * qv.1 = i)).card = 1) :=
            by
        intro pt hpt
        obtain ⟨hcard5, hV | hH | hSl⟩ := hQpt_props pt hpt
        · right
          obtain ⟨c₀, hc₀⟩ := hV
          have hcol : IsCollinear (Qpt pt) := Or.inl ⟨c₀, hc₀⟩
          intro i
          rcases collinear_slope_trichotomy hcard5 hcol (r : ZMod 5) i with h0 | h1 | h5
          · exfalso
            obtain ⟨δ, c', hEq⟩ := eq_line_of_collinear_card hcard5 hcol
            have hδ : δ = none := by
              cases δ with
              | none => rfl
              | some d =>
                exfalso
                have h0m : (0, c') ∈ Qpt pt := by rw [hEq]; simp [OnLine]
                have h1m : (1, d + c') ∈ Qpt pt := by rw [hEq]; simp [OnLine]
                exact zero_ne_one ((hc₀ _ h0m).trans (hc₀ _ h1m).symm)
            subst hδ
            have hm :
              (c', i - (r : ZMod 5) * c') ∈ (Qpt pt).filter (fun qv =>
              qv.2 + (r : ZMod 5) * qv.1 = i) := by
              rw [Finset.mem_filter, hEq]; simp [OnLine]
            have hpos := Finset.card_pos.mpr ⟨_, hm⟩; omega
          · exact h1
          · exfalso
            have hheq : (Qpt pt).filter (fun qv => qv.2 + (r : ZMod 5) * qv.1 = i) = Qpt pt :=
              Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [h5, hcard5])
            have hinj : ∀ a ∈ Qpt pt, ∀ b ∈ Qpt pt, a = b := by
              intro a ha b hb
              rw [← hheq, Finset.mem_filter] at ha hb
              have h1 : a.1 = b.1 := (hc₀ a ha.1).trans (hc₀ b hb.1).symm
              exact Prod.ext h1 (by linear_combination ha.2 - hb.2 - (r : ZMod 5) * h1)
            have hle1 := Finset.card_le_one.mpr hinj; omega
        · right
          obtain ⟨c₀, hc₀⟩ := hH
          have hcol : IsCollinear (Qpt pt) := Or.inr ⟨0, c₀, fun qv hqv => by simp [hc₀ qv hqv]⟩
          intro i
          rcases collinear_slope_trichotomy hcard5 hcol (r : ZMod 5) i with h0 | h1 | h5
          · exfalso
            have heq : Qpt pt = Finset.univ.image (fun x : ZMod 5 => (x, c₀)) :=
              Finset.eq_of_subset_of_card_le
                (fun qv hqv =>
                  Finset.mem_image.mpr ⟨qv.1, Finset.mem_univ _, Prod.ext rfl (hc₀ qv hqv).symm⟩)
                (by rw [Finset.card_image_of_injective _ (fun a b h => congr_arg Prod.fst h),
                  Finset.card_univ, ZMod.card, hcard5])
            set x₀ : ZMod 5 := (i - c₀) * (r : ZMod 5)⁻¹
            have hm : (x₀, c₀) ∈ (Qpt pt).filter (fun qv => qv.2 + (r : ZMod 5) * qv.1 = i) := by
              rw [Finset.mem_filter, heq]
              refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
              dsimp [x₀]
              have hmul : (r : ZMod 5) * ((i - c₀) * (r : ZMod 5)⁻¹) = i - c₀ := by
                rw [mul_comm (r : ZMod 5), mul_assoc, inv_mul_cancel₀ r.ne_zero, mul_one]
              linear_combination hmul
            have hpos := Finset.card_pos.mpr ⟨_, hm⟩; omega
          · exact h1
          · exfalso
            have hheq : (Qpt pt).filter (fun qv => qv.2 + (r : ZMod 5) * qv.1 = i) = Qpt pt :=
              Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [h5, hcard5])
            have hinj : ∀ a ∈ Qpt pt, ∀ b ∈ Qpt pt, a = b := by
              intro a ha b hb
              rw [← hheq, Finset.mem_filter] at ha hb
              have h2 : a.2 = b.2 := (hc₀ a ha.1).trans (hc₀ b hb.1).symm
              have h1mul : (r : ZMod 5) * (a.1 - b.1) = 0 := by linear_combination ha.2 - hb.2 - h2
              exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h1mul).resolve_left r.ne_zero)) h2
            have hle1 := Finset.card_le_one.mpr hinj; omega
        · left
          obtain ⟨v₀, hv₀⟩ := hSl
          refine ⟨v₀, fun i => ?_⟩
          by_cases hi : i = v₀
          · subst hi; rw [ite_eq_left rfl]
            have heq : (Qpt pt).filter (fun qv => qv.2 + (r : ZMod 5) * qv.1 = i) = Qpt pt :=
              Finset.filter_true_of_mem hv₀
            rw [heq, hcard5]
          · rw [ite_eq_right hi, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro qv hqv hval; exact hi (hval.symm.trans (hv₀ qv hqv))
      -- Step 4: X CANNOT be vertical or horizontal (else some fibre of F_α on P has size 5 ∉
      -- {0,1,2,4,7}!)
      have hX_slope_r : ∃ u₀ : ZMod 5, ∀ pt ∈ X, pt.2 + (r : ZMod 5) * pt.1 = u₀ := by
        rcases hf5_line_3 X hX_card (hX_av r₁ hr1_ne) (hX_av r₂ hr2_ne) (hX_av r₃ hr3_ne) with hV |
          hH | hSl
        · -- Vertical X: y₀ + r * s₀ is injective on X!
          exfalso
          obtain ⟨c₀, hc₀⟩ := hV
          have hX_inj :
            Set.InjOn (fun pt : ZMod 5 × ZMod 5 => pt.2 + (r : ZMod 5) * pt.1) (X : Set _) := by
            intro a ha b hb hab
            have h1 : a.1 = b.1 := (hc₀ a ha).trans (hc₀ b hb).symm
            exact Prod.ext h1 (by linear_combination hab - (r : ZMod 5) * h1)
          -- Since α fails on P, some pt ∈ X must fail to have all-1 Qpt_fib, so it has a 5-fibre!
          have hex_5 : ∃ pt ∈ X, ∃ v₀ : ZMod 5, ∀ i : ZMod 5,
              ((Qpt pt).filter (fun qv => qv.2 + (r : ZMod 5) * qv.1 = i)).card = if i =
                v₀ then 5 else 0 := by
            by_contra hall
            push Not at hall
            apply hbad
            rw [mem_GoodUnitsOfSet]
            intro x hx y hy hxy
            have hsp := congr_arg (splitPrimeSq 5 h5p) hxy
            rw [splitPrimeSq_add_coset_mul, splitPrimeSq_add_coset_mul] at hsp
            have h1 := congr_arg Prod.fst hsp
            have h2 := congr_arg Prod.snd hsp
            set ptx := ((splitPrimeSq 5 h5p x.1).1, (splitPrimeSq 5 h5p x.2).1)
            set pty := ((splitPrimeSq 5 h5p y.1).1, (splitPrimeSq 5 h5p y.2).1)
            have hpt_eq : ptx = pty := hX_inj (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
              (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy)) h1
            have hall1 : ∀ i : ZMod 5,
              ((Qpt ptx).filter (fun qv => qv.2 + (r : ZMod 5) * qv.1 = i)).card = 1 :=
              (hQpt_fib ptx (Finset.mem_image_of_mem _ hx)).resolve_left (fun ⟨v₀, hv₀⟩ => by
                obtain ⟨i, hi⟩ := hall ptx (Finset.mem_image_of_mem _ hx) v₀
                exact hi (hv₀ i))
            set qx := ((splitPrimeSq 5 h5p x.1).2, (splitPrimeSq 5 h5p x.2).2)
            set qy := ((splitPrimeSq 5 h5p y.1).2, (splitPrimeSq 5 h5p y.2).2)
            set i := qx.2 + (r : ZMod 5) * qx.1
            have hqx_m : qx ∈ (Qpt ptx).filter (fun qv => qv.2 + (r : ZMod 5) * qv.1 = i) :=
              Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, rfl⟩),
                rfl⟩
            have hqy_m : qy ∈ (Qpt ptx).filter (fun qv => qv.2 + (r : ZMod 5) * qv.1 = i) := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hy,
                hpt_eq.symm⟩), ?_⟩
              have h1x : (splitPrimeSq 5 h5p x.1).1 = (splitPrimeSq 5 h5p y.1).1 :=
                (Prod.mk.inj hpt_eq).1
              have h2x : (splitPrimeSq 5 h5p x.2).1 = (splitPrimeSq 5 h5p y.2).1 :=
                (Prod.mk.inj hpt_eq).2
              rw [h1x, h2x] at h2
              dsimp [qx, qy, i]; linear_combination -h2
            have hq_eq : qx = qy := Finset.card_le_one.mp (by rw [hall1 i]) qx hqx_m qy hqy_m
            exact Prod.ext
              ((splitPrimeSq 5 h5p).injective
                (Prod.ext (Prod.mk.inj hpt_eq).1 (Prod.mk.inj hq_eq).1))
              ((splitPrimeSq 5 h5p).injective
                (Prod.ext (Prod.mk.inj hpt_eq).2 (Prod.mk.inj hq_eq).2))
          obtain ⟨pt, hpt, v₀, hv₀⟩ := hex_5
          set u := pt.2 + (r : ZMod 5) * pt.1
          set z := (splitPrimeSq 5 h5p).symm (u, v₀ + qCarry 5 (r : ZMod 5) pt.1 pt.2)
          have hsymm_z : splitPrimeSq 5 h5p z = (u, v₀ + qCarry 5 (r : ZMod 5) pt.1 pt.2) :=
            (splitPrimeSq 5 h5p).apply_symm_apply _
          have hcard5 : ((rowFibre g₁ α z) ∩ (colFibre g₂ γ c)).card = 5 := by
            rw [hc3 α z c]
            have heq_f : (P.filter (fun sy => sy.2 + (α : ZMod 25) * sy.1 = z)).card =
                ((Qpt pt).filter (fun qv => qv.2 + (r : ZMod 5) * qv.1 = v₀)).card := by
              refine Finset.card_bij (fun sy _ =>
                ((splitPrimeSq 5 h5p sy.1).2, (splitPrimeSq 5 h5p sy.2).2)) ?_ ?_ ?_
              · intro sy hsy
                simp only [Finset.mem_filter] at hsy
                have hsp := congr_arg (splitPrimeSq 5 h5p) hsy.2
                rw [splitPrimeSq_add_coset_mul, hsymm_z] at hsp
                have hmod_eq : ((splitPrimeSq 5 h5p sy.1).1, (splitPrimeSq 5 h5p sy.2).1) = pt :=
                  hX_inj (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hsy.1))
                    (Finset.mem_coe.mpr hpt) (Prod.mk.inj hsp).1
                refine Finset.mem_filter.mpr
                  ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hsy.1, hmod_eq⟩), ?_⟩
                have h2 := (Prod.mk.inj hsp).2
                rw [(Prod.mk.inj hmod_eq).1, (Prod.mk.inj hmod_eq).2] at h2
                linear_combination h2
              · intro x hx y hy hxy
                simp only [Finset.mem_filter] at hx hy
                have hsp1 := congr_arg (splitPrimeSq 5 h5p) hx.2
                have hsp2 := congr_arg (splitPrimeSq 5 h5p) hy.2
                rw [splitPrimeSq_add_coset_mul, hsymm_z] at hsp1 hsp2
                have hm1 := hX_inj (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx.1))
                  (Finset.mem_coe.mpr hpt) (Prod.mk.inj hsp1).1
                have hm2 := hX_inj (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy.1))
                  (Finset.mem_coe.mpr hpt) (Prod.mk.inj hsp2).1
                exact Prod.ext
                  ((splitPrimeSq 5 h5p).injective
                    (Prod.ext (((Prod.mk.inj hm1).1).trans ((Prod.mk.inj hm2).1).symm)
                    (Prod.mk.inj hxy).1))
                  ((splitPrimeSq 5 h5p).injective
                    (Prod.ext (((Prod.mk.inj hm1).2).trans ((Prod.mk.inj hm2).2).symm)
                    (Prod.mk.inj hxy).2))
              · intro qv hqv
                simp only [Qpt, Finset.mem_filter, Finset.mem_image] at hqv
                obtain ⟨⟨sy, ⟨hsy, hmod⟩, rfl⟩, hv⟩ := hqv
                refine ⟨sy, Finset.mem_filter.mpr ⟨hsy, (splitPrimeSq 5 h5p).injective ?_⟩, rfl⟩
                rw [splitPrimeSq_add_coset_mul, hsymm_z,
                  (Prod.mk.inj hmod).1, (Prod.mk.inj hmod).2]
                exact Prod.ext rfl (by linear_combination hv)
            rw [heq_f, hv₀ v₀, ite_eq_left rfl]
          rcases (hS_profile z γ hγB).1 c with h0 | h1 | h2 | h4 | h7 <;> omega
        · -- Horizontal X: y₀ + r * s₀ is ALSO injective on X! Exact same contradiction!
          exfalso
          obtain ⟨c₀, hc₀⟩ := hH
          have hX_inj :
            Set.InjOn (fun pt : ZMod 5 × ZMod 5 => pt.2 + (r : ZMod 5) * pt.1) (X : Set _) := by
            intro a ha b hb hab
            have h2 : a.2 = b.2 := (hc₀ a ha).trans (hc₀ b hb).symm
            have h1mul : (r : ZMod 5) * (a.1 - b.1) = 0 := by linear_combination hab - h2
            exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h1mul).resolve_left r.ne_zero)) h2
          have hex_5 : ∃ pt ∈ X, ∃ v₀ : ZMod 5, ∀ i : ZMod 5,
              ((Qpt pt).filter (fun qv => qv.2 + (r : ZMod 5) * qv.1 = i)).card = if i =
                v₀ then 5 else 0 := by
            by_contra hall
            push Not at hall
            apply hbad
            rw [mem_GoodUnitsOfSet]
            intro x hx y hy hxy
            have hsp := congr_arg (splitPrimeSq 5 h5p) hxy
            rw [splitPrimeSq_add_coset_mul, splitPrimeSq_add_coset_mul] at hsp
            have h1 := congr_arg Prod.fst hsp
            have h2 := congr_arg Prod.snd hsp
            set ptx := ((splitPrimeSq 5 h5p x.1).1, (splitPrimeSq 5 h5p x.2).1)
            set pty := ((splitPrimeSq 5 h5p y.1).1, (splitPrimeSq 5 h5p y.2).1)
            have hpt_eq : ptx = pty := hX_inj (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
              (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy)) h1
            have hall1 : ∀ i : ZMod 5,
              ((Qpt ptx).filter (fun qv => qv.2 + (r : ZMod 5) * qv.1 = i)).card = 1 :=
              (hQpt_fib ptx (Finset.mem_image_of_mem _ hx)).resolve_left (fun ⟨v₀, hv₀⟩ => by
                obtain ⟨i, hi⟩ := hall ptx (Finset.mem_image_of_mem _ hx) v₀
                exact hi (hv₀ i))
            set qx := ((splitPrimeSq 5 h5p x.1).2, (splitPrimeSq 5 h5p x.2).2)
            set qy := ((splitPrimeSq 5 h5p y.1).2, (splitPrimeSq 5 h5p y.2).2)
            set i := qx.2 + (r : ZMod 5) * qx.1
            have hqx_m : qx ∈ (Qpt ptx).filter (fun qv => qv.2 + (r : ZMod 5) * qv.1 = i) :=
              Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, rfl⟩),
                rfl⟩
            have hqy_m : qy ∈ (Qpt ptx).filter (fun qv => qv.2 + (r : ZMod 5) * qv.1 = i) := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hy,
                hpt_eq.symm⟩), ?_⟩
              have h1x : (splitPrimeSq 5 h5p x.1).1 = (splitPrimeSq 5 h5p y.1).1 :=
                (Prod.mk.inj hpt_eq).1
              have h2x : (splitPrimeSq 5 h5p x.2).1 = (splitPrimeSq 5 h5p y.2).1 :=
                (Prod.mk.inj hpt_eq).2
              rw [h1x, h2x] at h2
              dsimp [qx, qy, i]; linear_combination -h2
            have hq_eq : qx = qy := Finset.card_le_one.mp (by rw [hall1 i]) qx hqx_m qy hqy_m
            exact Prod.ext
              ((splitPrimeSq 5 h5p).injective
                (Prod.ext (Prod.mk.inj hpt_eq).1 (Prod.mk.inj hq_eq).1))
              ((splitPrimeSq 5 h5p).injective
                (Prod.ext (Prod.mk.inj hpt_eq).2 (Prod.mk.inj hq_eq).2))
          obtain ⟨pt, hpt, v₀, hv₀⟩ := hex_5
          set u := pt.2 + (r : ZMod 5) * pt.1
          set z := (splitPrimeSq 5 h5p).symm (u, v₀ + qCarry 5 (r : ZMod 5) pt.1 pt.2)
          have hsymm_z : splitPrimeSq 5 h5p z = (u, v₀ + qCarry 5 (r : ZMod 5) pt.1 pt.2) :=
            (splitPrimeSq 5 h5p).apply_symm_apply _
          have hcard5 : ((rowFibre g₁ α z) ∩ (colFibre g₂ γ c)).card = 5 := by
            rw [hc3 α z c]
            have heq_f : (P.filter (fun sy => sy.2 + (α : ZMod 25) * sy.1 = z)).card =
                ((Qpt pt).filter (fun qv => qv.2 + (r : ZMod 5) * qv.1 = v₀)).card := by
              refine Finset.card_bij (fun sy _ =>
                ((splitPrimeSq 5 h5p sy.1).2, (splitPrimeSq 5 h5p sy.2).2)) ?_ ?_ ?_
              · intro sy hsy
                simp only [Finset.mem_filter] at hsy
                have hsp := congr_arg (splitPrimeSq 5 h5p) hsy.2
                rw [splitPrimeSq_add_coset_mul, hsymm_z] at hsp
                have hmod_eq : ((splitPrimeSq 5 h5p sy.1).1, (splitPrimeSq 5 h5p sy.2).1) = pt :=
                  hX_inj (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hsy.1))
                    (Finset.mem_coe.mpr hpt) (Prod.mk.inj hsp).1
                refine Finset.mem_filter.mpr
                  ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hsy.1, hmod_eq⟩), ?_⟩
                have h2 := (Prod.mk.inj hsp).2
                rw [(Prod.mk.inj hmod_eq).1, (Prod.mk.inj hmod_eq).2] at h2
                linear_combination h2
              · intro x hx y hy hxy
                simp only [Finset.mem_filter] at hx hy
                have hsp1 := congr_arg (splitPrimeSq 5 h5p) hx.2
                have hsp2 := congr_arg (splitPrimeSq 5 h5p) hy.2
                rw [splitPrimeSq_add_coset_mul, hsymm_z] at hsp1 hsp2
                have hm1 := hX_inj (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx.1))
                  (Finset.mem_coe.mpr hpt) (Prod.mk.inj hsp1).1
                have hm2 := hX_inj (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy.1))
                  (Finset.mem_coe.mpr hpt) (Prod.mk.inj hsp2).1
                exact Prod.ext
                  ((splitPrimeSq 5 h5p).injective
                    (Prod.ext (((Prod.mk.inj hm1).1).trans ((Prod.mk.inj hm2).1).symm)
                    (Prod.mk.inj hxy).1))
                  ((splitPrimeSq 5 h5p).injective
                    (Prod.ext (((Prod.mk.inj hm1).2).trans ((Prod.mk.inj hm2).2).symm)
                    (Prod.mk.inj hxy).2))
              · intro qv hqv
                simp only [Qpt, Finset.mem_filter, Finset.mem_image] at hqv
                obtain ⟨⟨sy, ⟨hsy, hmod⟩, rfl⟩, hv⟩ := hqv
                refine ⟨sy, Finset.mem_filter.mpr ⟨hsy, (splitPrimeSq 5 h5p).injective ?_⟩, rfl⟩
                rw [splitPrimeSq_add_coset_mul, hsymm_z,
                  (Prod.mk.inj hmod).1, (Prod.mk.inj hmod).2]
                exact Prod.ext rfl (by linear_combination hv)
            rw [heq_f, hv₀ v₀, ite_eq_left rfl]
          rcases (hS_profile z γ hγB).1 c with h0 | h1 | h2 | h4 | h7 <;> omega
        · exact hSl
      -- Step 5: X has slope -r (y₀ + r * s₀ = u₀ on ALL of P), forcing fibre sizes 5 * k_i + b =
      -- (7, 7, 7, 2, 2)!
      obtain ⟨u₀, hu₀⟩ := hX_slope_r
      -- Every z with (splitPrimeSq 5 h5p z).1 ≠ u₀ has fibre size 0!
      have hzero_off : ∀ z : ZMod 25, (splitPrimeSq 5 h5p z).1 ≠ u₀ →
          ((rowFibre g₁ α z) ∩ (colFibre g₂ γ c)).card = 0 := by
        intro z hz
        rw [hc3 α z c, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro sy hsy hval
        have hsp := congr_arg (fun w => (splitPrimeSq 5 h5p w).1) hval
        rw [splitPrimeSq_add_coset_mul] at hsp
        exact hz (hsp.symm.trans (hu₀ _ (Finset.mem_image_of_mem _ hsy)))
      -- Classify pt ∈ X into X_sl (Qpt has slope -r) and X_hv (Qpt is H/V)
      classical
      let Xsl : Finset (ZMod 5 × ZMod 5) :=
        X.filter (fun pt => ∃ v₀ : ZMod 5, ∀ i : ZMod 5,
          ((Qpt pt).filter (fun qv => qv.2 + (r : ZMod 5) * qv.1 = i)).card = if i =
            v₀ then 5 else 0)
      let Xhv : Finset (ZMod 5 × ZMod 5) := X \ Xsl
      set b := Xhv.card
      have hab_sum : Xsl.card + b = 5 := by
        have hXc : X.card = 5 := hX_card
        have hsub : Xsl ⊆ X := Finset.filter_subset _ _
        dsimp [b, Xhv]
        rw [Finset.card_sdiff_of_subset hsub, hXc]
        have hle : Xsl.card ≤ 5 := (Finset.card_le_card hsub).trans hXc.le
        omega
      -- For each i : ZMod 5, fibre size at z_i := (splitPrimeSq 5 h5p).symm (u₀, i) is 5 * k i + b!
      let ki (i : ZMod 5) : ℕ :=
        (Xsl.filter (fun pt =>
          ((Qpt pt).filter (fun qv =>
            qv.2 + (r : ZMod 5) * qv.1 + qCarry 5 (r : ZMod 5) pt.1 pt.2 = i)).card = 5)).card
      have hfib_5kb : ∀ i : ZMod 5,
          ((rowFibre g₁ α ((splitPrimeSq 5 h5p).symm (u₀, i))) ∩ (colFibre g₂ γ c)).card =
            5 * ki i + b := by
        intro i
        set z := (splitPrimeSq 5 h5p).symm (u₀, i)
        have hsymm_z : splitPrimeSq 5 h5p z = (u₀, i) :=
          (splitPrimeSq 5 h5p).apply_symm_apply (u₀, i)
        rw [hc3 α z c]
        -- Partition the fibre by mod-5 projection pt ∈ X
        have hpart := Finset.card_eq_sum_card_fiberwise
          (s := P.filter (fun sy => sy.2 + (α : ZMod 25) * sy.1 = z))
          (t := X)
          (f := fun sy => ((splitPrimeSq 5 h5p sy.1).1, (splitPrimeSq 5 h5p sy.2).1))
          (fun sy hsy =>
            Finset.mem_coe.mpr
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mp (Finset.mem_coe.mp hsy)).1))
        rw [hpart]
        have hterm_eq : ∀ pt ∈ X,
            ((P.filter (fun sy => sy.2 + (α : ZMod 25) * sy.1 = z)).filter
              (fun sy => ((splitPrimeSq 5 h5p sy.1).1, (splitPrimeSq 5 h5p sy.2).1) = pt)).card =
            ((Qpt pt).filter (fun qv =>
              qv.2 + (r : ZMod 5) * qv.1 + qCarry 5 (r : ZMod 5) pt.1 pt.2 = i)).card := by
          intro pt hpt
          refine Finset.card_bij (fun sy _ =>
            ((splitPrimeSq 5 h5p sy.1).2, (splitPrimeSq 5 h5p sy.2).2)) ?_ ?_ ?_
          · intro sy hsy
            simp only [Finset.mem_filter] at hsy
            have hsp := congr_arg (splitPrimeSq 5 h5p) hsy.1.2
            rw [splitPrimeSq_add_coset_mul, hsymm_z] at hsp
            refine Finset.mem_filter.mpr
              ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hsy.1.1, hsy.2⟩), ?_⟩
            have h2 := (Prod.mk.inj hsp).2
            rw [(Prod.mk.inj hsy.2).1, (Prod.mk.inj hsy.2).2] at h2
            linear_combination h2
          · intro x hx y hy hxy
            simp only [Finset.mem_filter] at hx hy
            exact Prod.ext
              ((splitPrimeSq 5 h5p).injective
                (Prod.ext (((Prod.mk.inj hx.2).1).trans ((Prod.mk.inj hy.2).1).symm)
                (Prod.mk.inj hxy).1))
              ((splitPrimeSq 5 h5p).injective
                (Prod.ext (((Prod.mk.inj hx.2).2).trans ((Prod.mk.inj hy.2).2).symm)
                (Prod.mk.inj hxy).2))
          · intro qv hqv
            simp only [Qpt, Finset.mem_filter, Finset.mem_image] at hqv
            obtain ⟨⟨sy, ⟨hsy, hmod⟩, rfl⟩, hv⟩ := hqv
            refine ⟨sy,
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hsy,
              (splitPrimeSq 5 h5p).injective ?_⟩, hmod⟩, rfl⟩
            rw [splitPrimeSq_add_coset_mul, hsymm_z,
              (Prod.mk.inj hmod).1, (Prod.mk.inj hmod).2]
            exact Prod.ext (hu₀ pt hpt) (by linear_combination hv)
        rw [Finset.sum_congr rfl hterm_eq]
        have hsplit : ∑ pt ∈ X,
          ((Qpt pt).filter (fun qv =>
          qv.2 + (r : ZMod 5) * qv.1 + qCarry 5 (r : ZMod 5) pt.1 pt.2 = i)).card =
            (∑ pt ∈ Xsl,
              ((Qpt pt).filter (fun qv =>
              qv.2 + (r : ZMod 5) * qv.1 + qCarry 5 (r : ZMod 5) pt.1 pt.2 = i)).card) +
            (∑ pt ∈ Xhv,
              ((Qpt pt).filter (fun qv =>
              qv.2 + (r : ZMod 5) * qv.1 + qCarry 5 (r : ZMod 5) pt.1 pt.2 = i)).card) := by
          rw [← Finset.sum_union Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
        have h1 : ∑ pt ∈ Xsl,
          ((Qpt pt).filter (fun qv =>
          qv.2 + (r : ZMod 5) * qv.1 + qCarry 5 (r : ZMod 5) pt.1 pt.2 = i)).card = 5 * ki i := by
          have hval : ∀ pt ∈ Xsl,
              ((Qpt pt).filter (fun qv =>
                qv.2 + (r : ZMod 5) * qv.1 + qCarry 5 (r : ZMod 5) pt.1 pt.2 = i)).card =
              if ((Qpt pt).filter (fun qv =>
                qv.2 + (r : ZMod 5) * qv.1 + qCarry 5 (r : ZMod 5) pt.1 pt.2 = i)).card =
                5 then 5 else 0 := by
            intro pt hpt
            obtain ⟨v₀, hv₀⟩ := (Finset.mem_filter.mp hpt).2
            have heq_f :
              ((Qpt pt).filter (fun qv =>
              qv.2 + (r : ZMod 5) * qv.1 + qCarry 5 (r : ZMod 5) pt.1 pt.2 = i)).card =
                ((Qpt pt).filter (fun qv =>
                  qv.2 + (r : ZMod 5) * qv.1 = i - qCarry 5 (r : ZMod 5) pt.1 pt.2)).card := by
              apply congr_arg Finset.card
              apply Finset.filter_congr
              intro qv _
              exact ⟨fun e => by linear_combination e, fun e => by linear_combination e⟩
            rw [heq_f, hv₀]
            by_cases hcond : i - qCarry 5 (r : ZMod 5) pt.1 pt.2 = v₀ <;> simp [hcond]
          rw [Finset.sum_congr rfl hval, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
            add_zero, smul_eq_mul, mul_comm]
        have h2 : ∑ pt ∈ Xhv,
          ((Qpt pt).filter (fun qv =>
          qv.2 + (r : ZMod 5) * qv.1 + qCarry 5 (r : ZMod 5) pt.1 pt.2 = i)).card = b := by
          have hall1 : ∀ pt ∈ Xhv,
              ((Qpt pt).filter (fun qv =>
                qv.2 + (r : ZMod 5) * qv.1 + qCarry 5 (r : ZMod 5) pt.1 pt.2 = i)).card = 1 := by
            intro pt hpt
            have hptX : pt ∈ X := (Finset.mem_sdiff.mp hpt).1
            have hnotSl : pt ∉ Xsl := (Finset.mem_sdiff.mp hpt).2
            have hhv : ∀ j : ZMod 5,
              ((Qpt pt).filter (fun qv => qv.2 + (r : ZMod 5) * qv.1 = j)).card = 1 :=
              (hQpt_fib pt hptX).resolve_left (fun hex =>
                hnotSl (Finset.mem_filter.mpr ⟨hptX, hex⟩))
            rw [← hhv (i - qCarry 5 (r : ZMod 5) pt.1 pt.2)]
            apply congr_arg Finset.card
            apply Finset.filter_congr
            intro qv _
            exact ⟨fun e => by linear_combination e, fun e => by linear_combination e⟩
          rw [Finset.sum_congr rfl hall1, Finset.sum_const, smul_eq_mul, mul_one]
        rw [hsplit, h1, h2]
      have hki_sum : ∑ i : ZMod 5, ki i = Xsl.card := by
        have htot : ∑ i : ZMod 5, (5 * ki i + b) = 25 := by
          have hsum_P : P.card = ∑ z : ZMod 25,
            (P.filter (fun sy => sy.2 + (α : ZMod 25) * sy.1 = z)).card :=
            Finset.card_eq_sum_card_fiberwise (t :=
              Finset.univ) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
          rw [hPcard] at hsum_P
          have h5sum : ∑ z : ZMod 25, (P.filter (fun sy => sy.2 + (α : ZMod 25) * sy.1 = z)).card =
              ∑ i : ZMod 5,
                ((rowFibre g₁ α ((splitPrimeSq 5 h5p).symm (u₀, i))) ∩ (colFibre g₂ γ c)).card := by
            let img5 : Finset (ZMod 25) :=
              Finset.univ.image (fun i : ZMod 5 => (splitPrimeSq 5 h5p).symm (u₀, i))
            have hsub_sum : ∑ z ∈ img5,
              (P.filter (fun sy => sy.2 + (α : ZMod 25) * sy.1 = z)).card =
                ∑ z : ZMod 25, (P.filter (fun sy => sy.2 + (α : ZMod 25) * sy.1 = z)).card := by
              refine Finset.sum_subset (Finset.subset_univ img5) (fun z _ hnot => ?_)
              rw [← hc3 α z c]
              apply hzero_off z
              intro hu
              apply hnot
              exact Finset.mem_image.mpr ⟨(splitPrimeSq 5 h5p z).2, Finset.mem_univ _, by
                rw [← hu]; exact (splitPrimeSq 5 h5p).symm_apply_apply z⟩
            rw [← hsub_sum]
            symm
            refine Finset.sum_bij (fun i _ => (splitPrimeSq 5 h5p).symm (u₀, i))
              (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i))
              (fun a _ b _ h => (Prod.mk.inj ((splitPrimeSq 5 h5p).symm.injective h)).2)
              (fun z hz => by
                rw [Finset.mem_image] at hz
                obtain ⟨i, _, rfl⟩ := hz
                exact ⟨i, Finset.mem_univ i, rfl⟩)
              (fun i _ => hc3 α _ c)
          rw [h5sum] at hsum_P
          rw [Finset.sum_congr rfl (fun i _ => hfib_5kb i)] at hsum_P
          exact hsum_P.symm
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          ZMod.card, smul_eq_mul] at htot
        omega
      -- Every 5 * ki i + b lies in {0, 1, 2, 4, 7} (by hS_profile)!
      have h5kb_mem : ∀ i : ZMod 5,
          5 * ki i + b = 0 ∨ 5 * ki i + b = 1 ∨ 5 * ki i + b = 2 ∨ 5 * ki i + b = 4 ∨
            5 * ki i + b = 7 := fun i => by
        rw [← hfib_5kb i]; exact (hS_profile _ γ hγB).1 c
      -- This forces b = 2, Xsl.card = 3, and ki i ∈ {0, 1} for all i!
      have hb2 : b = 2 := by
        have hble5 : b ≤ 5 := by omega
        interval_cases b
        · have hex : ∃ i : ZMod 5, 1 ≤ ki i := by
            by_contra hall; push Not at hall
            have : ∑ i : ZMod 5, ki i = 0 :=
              Finset.sum_eq_zero (fun i _ => by have := hall i; omega)
            omega
          obtain ⟨i, hi⟩ := hex
          rcases h5kb_mem i with h | h | h | h | h <;> omega
        · have hex : ∃ i : ZMod 5, 1 ≤ ki i := by
            by_contra hall; push Not at hall
            have : ∑ i : ZMod 5, ki i = 0 :=
              Finset.sum_eq_zero (fun i _ => by have := hall i; omega)
            omega
          obtain ⟨i, hi⟩ := hex
          rcases h5kb_mem i with h | h | h | h | h <;> omega
        · rfl
        · have hex : ∃ i : ZMod 5, 1 ≤ ki i := by
            by_contra hall; push Not at hall
            have : ∑ i : ZMod 5, ki i = 0 :=
              Finset.sum_eq_zero (fun i _ => by have := hall i; omega)
            omega
          obtain ⟨i, hi⟩ := hex
          rcases h5kb_mem i with h | h | h | h | h <;> omega
        · have hex : ∃ i : ZMod 5, 1 ≤ ki i := by
            by_contra hall; push Not at hall
            have : ∑ i : ZMod 5, ki i = 0 :=
              Finset.sum_eq_zero (fun i _ => by have := hall i; omega)
            omega
          obtain ⟨i, hi⟩ := hex
          rcases h5kb_mem i with h | h | h | h | h <;> omega
        · rcases h5kb_mem 0 with h | h | h | h | h <;> omega
      have hki_01 : ∀ i : ZMod 5, ki i = 0 ∨ ki i = 1 := fun i => by
        rcases h5kb_mem i with h | h | h | h | h <;> omega
      have hno4 : ∀ z : ZMod 25, ((rowFibre g₁ α z) ∩ (colFibre g₂ γ c)).card ≠ 4 := by
        intro z
        by_cases hu : (splitPrimeSq 5 h5p z).1 = u₀
        · have hz_eq : z = (splitPrimeSq 5 h5p).symm (u₀, (splitPrimeSq 5 h5p z).2) := by
            rw [← hu]; exact ((splitPrimeSq 5 h5p).symm_apply_apply z).symm
          rw [hz_eq, hfib_5kb]
          rcases hki_01 (splitPrimeSq 5 h5p z).2 with h0 | h1 <;> omega
        · rw [hzero_off z hu]; omega
      -- Count z with size 7 (those with z = symm (u₀, i) and ki i = 1, count = ∑ ki i = 3)
      -- and size 2 (those with z = symm (u₀, i) and ki i = 0, count = 5 - 3 = 2)!
      have hcard7 :
        (Finset.univ.filter (fun z : ZMod 25 =>
        ((rowFibre g₁ α z) ∩ (colFibre g₂ γ c)).card = 7)).card = 3 := by
        have hbij :
          (Finset.univ.filter (fun z : ZMod 25 =>
          ((rowFibre g₁ α z) ∩ (colFibre g₂ γ c)).card = 7)).card =
            (Finset.univ.filter (fun i : ZMod 5 => ki i = 1)).card := by
          refine Finset.card_bij (fun z _ => (splitPrimeSq 5 h5p z).2) ?_ ?_ ?_
          · intro z hz
            have h7 := (Finset.mem_filter.mp hz).2
            have hu : (splitPrimeSq 5 h5p z).1 = u₀ := by
              by_contra hne; rw [hzero_off z hne] at h7; omega
            have hz_eq : z = (splitPrimeSq 5 h5p).symm (u₀, (splitPrimeSq 5 h5p z).2) := by
              rw [← hu]; exact ((splitPrimeSq 5 h5p).symm_apply_apply z).symm
            rw [hz_eq, hfib_5kb] at h7
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          · intro z₁ hz₁ z₂ hz₂ h2
            have h71 := (Finset.mem_filter.mp hz₁).2
            have h72 := (Finset.mem_filter.mp hz₂).2
            have hu1 : (splitPrimeSq 5 h5p z₁).1 = u₀ := by
              by_contra hne; rw [hzero_off z₁ hne] at h71; omega
            have hu2 : (splitPrimeSq 5 h5p z₂).1 = u₀ := by
              by_contra hne; rw [hzero_off z₂ hne] at h72; omega
            exact (splitPrimeSq 5 h5p).injective (Prod.ext (hu1.trans hu2.symm) h2)
          · intro i hi
            have hi1 := (Finset.mem_filter.mp hi).2
            refine ⟨(splitPrimeSq 5 h5p).symm (u₀, i),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · rw [hfib_5kb]; omega
            · exact congr_arg Prod.snd ((splitPrimeSq 5 h5p).apply_symm_apply (u₀, i))
        rw [hbij]
        have hsum_filt : ∑ i : ZMod 5,
          ki i = (Finset.univ.filter (fun i : ZMod 5 => ki i = 1)).card := by
          have hite : ∀ i : ZMod 5, ki i = if ki i = 1 then 1 else 0 := fun i => by
            rcases hki_01 i with h0 | h1
            · simp [h0]
            · simp [h1]
          rw [Finset.sum_congr rfl (fun i _ => hite i), Finset.sum_ite, Finset.sum_const,
            Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one]
        omega
      have hcard2 :
        (Finset.univ.filter (fun z : ZMod 25 =>
        ((rowFibre g₁ α z) ∩ (colFibre g₂ γ c)).card = 2)).card = 2 := by
        have hbij :
          (Finset.univ.filter (fun z : ZMod 25 =>
          ((rowFibre g₁ α z) ∩ (colFibre g₂ γ c)).card = 2)).card =
            (Finset.univ.filter (fun i : ZMod 5 => ki i = 0)).card := by
          refine Finset.card_bij (fun z _ => (splitPrimeSq 5 h5p z).2) ?_ ?_ ?_
          · intro z hz
            have h2 := (Finset.mem_filter.mp hz).2
            have hu : (splitPrimeSq 5 h5p z).1 = u₀ := by
              by_contra hne; rw [hzero_off z hne] at h2; omega
            have hz_eq : z = (splitPrimeSq 5 h5p).symm (u₀, (splitPrimeSq 5 h5p z).2) := by
              rw [← hu]; exact ((splitPrimeSq 5 h5p).symm_apply_apply z).symm
            rw [hz_eq, hfib_5kb] at h2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          · intro z₁ hz₁ z₂ hz₂ h2
            have h21 := (Finset.mem_filter.mp hz₁).2
            have h22 := (Finset.mem_filter.mp hz₂).2
            have hu1 : (splitPrimeSq 5 h5p z₁).1 = u₀ := by
              by_contra hne; rw [hzero_off z₁ hne] at h21; omega
            have hu2 : (splitPrimeSq 5 h5p z₂).1 = u₀ := by
              by_contra hne; rw [hzero_off z₂ hne] at h22; omega
            exact (splitPrimeSq 5 h5p).injective (Prod.ext (hu1.trans hu2.symm) h2)
          · intro i hi
            have hi0 := (Finset.mem_filter.mp hi).2
            refine ⟨(splitPrimeSq 5 h5p).symm (u₀, i),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · rw [hfib_5kb]; omega
            · exact congr_arg Prod.snd ((splitPrimeSq 5 h5p).apply_symm_apply (u₀, i))
        rw [hbij]
        have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod 5)))
          (p := fun i : ZMod 5 => ki i = 1)
        have hcompl : Finset.univ.filter (fun i : ZMod 5 => ¬ ki i = 1) =
            Finset.univ.filter (fun i : ZMod 5 => ki i = 0) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hki_01 i with h0 | h1
          · simp [h0]
          · simp [h1]
        have hsum_filt : ∑ i : ZMod 5,
          ki i = (Finset.univ.filter (fun i : ZMod 5 => ki i = 1)).card := by
          have hite : ∀ i : ZMod 5, ki i = if ki i = 1 then 1 else 0 := fun i => by
            rcases hki_01 i with h0 | h1
            · simp [h0]
            · simp [h1]
          rw [Finset.sum_congr rfl (fun i _ => hite i), Finset.sum_ite, Finset.sum_const,
            Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one]
        rw [hcompl, Finset.card_univ, ZMod.card] at hpart
        omega
      exact ⟨hno4, hcard7, hcard2⟩
    refine ⟨?_, fun hb => (hbad_case hb).2, hgood_case⟩
    intro z
    by_cases hg : α ∈ GoodUnitsOfSet P
    · rw [hgood_case hg z]; omega
    · exact (hbad_case hg).1 z
  -- Step 6: Global Double-Counting Contradiction: 25 ≥ 9 * m + k ≥ 29!
  classical
  let noncolZ : Finset (ZMod 25) := Finset.univ.filter (fun z => ¬ IsCollinear (rowSet g₁ g₂ α z))
  let badC (γ : (ZMod 7)ˣ) : Finset (ZMod 7) :=
    Finset.univ.filter (fun c => α ∉ GoodUnitsOfSet (colSet g₁ g₂ γ c))
  let slopeZ (γ : (ZMod 7)ˣ) : Finset (ZMod 25) :=
    Finset.univ.filter (fun z => ∃ c : ZMod 7, ((rowFibre g₁ α z) ∩ (colFibre g₂ γ c)).card = 7)
  -- For every γ ∈ B: badC γ is nonempty, and double-counting size-2 intersections gives 3 *
  -- |noncolZ| = 2 * |badC γ|!
  have hdouble2 : ∀ γ ∈ B, 1 ≤ (badC γ).card ∧ 3 * noncolZ.card = 2 * (badC γ).card := by
    intro γ hγB
    obtain ⟨_, hc2, _⟩ := col_projection g₁ g₂ γ (hcol_good γ hγB)
    have hα_miss : α ∈ missingCol g₁ g₂ γ := by rw [hcol_eq γ hγB]; exact hαC
    have hbad_pos : 1 ≤ (badC γ).card := by
      have hex : ∃ c : ZMod 7, α ∉ GoodUnitsOfSet (colSet g₁ g₂ γ c) := by
        by_contra hall; push Not at hall; exact ((hc2 α).mpr hall) hα_miss
      obtain ⟨c, hc⟩ := hex
      exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
    refine ⟨hbad_pos, ?_⟩
    -- Count pairs (z, c) with |Φ_{α,z} ∩ Ψ_{γ,c}| = 2 both ways
    have hby_z : ∑ z : ZMod 25, (Finset.univ.filter (fun c : ZMod 7 =>
        ((rowFibre g₁ α z) ∩ (colFibre g₂ γ c)).card = 2)).card = 3 * noncolZ.card := by
      rw [← Finset.sum_subset (Finset.subset_univ noncolZ)]
      · have heach3 : ∀ z ∈ noncolZ, (Finset.univ.filter (fun c : ZMod 7 =>
            ((rowFibre g₁ α z) ∩ (colFibre g₂ γ c)).card = 2)).card = 3 := by
          intro z hz
          have hnc : ¬ IsCollinear (rowSet g₁ g₂ α z) := (Finset.mem_filter.mp hz).2
          have hprof := ((hS_profile z γ hγB).2 hnc).2
          exact hprof.resolve_left (fun ⟨c, hc4⟩ => (hbad_fibre_profile γ hγB c).1 z hc4)
        rw [Finset.sum_congr rfl heach3, Finset.sum_const, smul_eq_mul, mul_comm]
      · intro z _ hnot
        have hcol : IsCollinear (rowSet g₁ g₂ α z) := by
          by_contra hnc; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnc⟩)
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c _ h2
        rw [hr4 γ z c] at h2
        rcases collinear_slope_trichotomy (hr1 z).2.2 hcol (γ :
          ZMod 7) c with h0 | h1 | h7 <;> omega
    have hby_c : ∑ c : ZMod 7, (Finset.univ.filter (fun z : ZMod 25 =>
        ((rowFibre g₁ α z) ∩ (colFibre g₂ γ c)).card = 2)).card = 2 * (badC γ).card := by
      rw [← Finset.sum_subset (Finset.subset_univ (badC γ))]
      · have heach2 : ∀ c ∈ badC γ, (Finset.univ.filter (fun z : ZMod 25 =>
            ((rowFibre g₁ α z) ∩ (colFibre g₂ γ c)).card = 2)).card = 2 := fun c hc =>
          ((hbad_fibre_profile γ hγB c).2.1 (Finset.mem_filter.mp hc).2).2
        rw [Finset.sum_congr rfl heach2, Finset.sum_const, smul_eq_mul, mul_comm]
      · intro c _ hnot
        have hgood : α ∈ GoodUnitsOfSet (colSet g₁ g₂ γ c) := by
          by_contra hb; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro z _ h2
        have h1 := (hbad_fibre_profile γ hγB c).2.2 hgood z
        omega
    have hswap : ∑ z : ZMod 25, (Finset.univ.filter (fun c : ZMod 7 =>
        ((rowFibre g₁ α z) ∩ (colFibre g₂ γ c)).card = 2)).card =
        ∑ c : ZMod 7, (Finset.univ.filter (fun z : ZMod 25 =>
        ((rowFibre g₁ α z) ∩ (colFibre g₂ γ c)).card = 2)).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    rw [← hby_z, ← hby_c, hswap]
  -- Double-counting size-7 intersections: for each γ ∈ B, (slopeZ γ).card = 3 * (badC γ).card ≥ 9!
  have hslope_card : ∀ γ ∈ B, (slopeZ γ).card = 3 * (badC γ).card := by
    intro γ hγB
    have huniq_c : ∀ z : ZMod 25, (Finset.univ.filter (fun c : ZMod 7 =>
        ((rowFibre g₁ α z) ∩ (colFibre g₂ γ c)).card = 7)).card = if z ∈ slopeZ γ then 1 else 0 :=
          by
      intro z
      split_ifs with hz
      · obtain ⟨c₀, hc₀⟩ := (Finset.mem_filter.mp hz).2
        have hsing :
          Finset.univ.filter (fun c : ZMod 7 => ((rowFibre g₁ α z) ∩ (colFibre g₂ γ c)).card = 7) =
          {c₀} := by
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hc
            have hsub0 : rowFibre g₁ α z ⊆ colFibre g₂ γ c₀ := by
              have heq := Finset.eq_of_subset_of_card_le
                (s := rowFibre g₁ α z ∩ colFibre g₂ γ c₀) (t := rowFibre g₁ α z)
                Finset.inter_subset_left (by rw [hc₀, (hr1 z).1])
              rw [← heq]; exact Finset.inter_subset_right
            have hsub1 : rowFibre g₁ α z ⊆ colFibre g₂ γ c := by
              have heq := Finset.eq_of_subset_of_card_le
                (s := rowFibre g₁ α z ∩ colFibre g₂ γ c) (t := rowFibre g₁ α z)
                Finset.inter_subset_left (by rw [hc, (hr1 z).1])
              rw [← heq]; exact Finset.inter_subset_right
            obtain ⟨st, hst⟩ := Finset.card_pos.mp (by
              rw [(hr1 z).1]; omega : 0 < (rowFibre g₁ α z).card)
            exact (Finset.mem_filter.mp (hsub1 hst)).2.symm.trans
              (Finset.mem_filter.mp (hsub0 hst)).2
          · rintro rfl; exact hc₀
        rw [hsing, Finset.card_singleton]
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c _ hc7; exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c, hc7⟩⟩)
    have hby_z : ∑ z : ZMod 25, (Finset.univ.filter (fun c : ZMod 7 =>
        ((rowFibre g₁ α z) ∩ (colFibre g₂ γ c)).card = 7)).card = (slopeZ γ).card := by
      rw [Finset.sum_congr rfl (fun z _ => huniq_c z), Finset.sum_ite, Finset.sum_const,
        Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hby_c : ∑ c : ZMod 7, (Finset.univ.filter (fun z : ZMod 25 =>
        ((rowFibre g₁ α z) ∩ (colFibre g₂ γ c)).card = 7)).card = 3 * (badC γ).card := by
      rw [← Finset.sum_subset (Finset.subset_univ (badC γ))]
      · have heach3 : ∀ c ∈ badC γ, (Finset.univ.filter (fun z : ZMod 25 =>
            ((rowFibre g₁ α z) ∩ (colFibre g₂ γ c)).card = 7)).card = 3 := fun c hc =>
          ((hbad_fibre_profile γ hγB c).2.1 (Finset.mem_filter.mp hc).2).1
        rw [Finset.sum_congr rfl heach3, Finset.sum_const, smul_eq_mul, mul_comm]
      · intro c _ hnot
        have hgood : α ∈ GoodUnitsOfSet (colSet g₁ g₂ γ c) := by
          by_contra hb; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro z _ h7; have h1 := (hbad_fibre_profile γ hγB c).2.2 hgood z; omega
    have hswap : ∑ z : ZMod 25, (Finset.univ.filter (fun c : ZMod 7 =>
        ((rowFibre g₁ α z) ∩ (colFibre g₂ γ c)).card = 7)).card =
        ∑ c : ZMod 7, (Finset.univ.filter (fun z : ZMod 25 =>
        ((rowFibre g₁ α z) ∩ (colFibre g₂ γ c)).card = 7)).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    rw [← hby_z, ← hby_c, hswap]
  -- Pairwise disjointness: slopeZ γ₁ ∩ slopeZ γ₂ = ∅ (for γ₁ ≠ γ₂ ∈ B) AND slopeZ γ ∩ noncolZ = ∅!
  have hdisj_slope : (B : Set (ZMod 7)ˣ).PairwiseDisjoint slopeZ := by
    intro γ₁ hγ₁ γ₂ hγ₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨c₁, hc₁⟩ := (Finset.mem_filter.mp hz1).2
    obtain ⟨c₂, hc₂⟩ := (Finset.mem_filter.mp hz2).2
    have hsub1 : rowFibre g₁ α z ⊆ colFibre g₂ γ₁ c₁ := by
      have heq := Finset.eq_of_subset_of_card_le
        (s := rowFibre g₁ α z ∩ colFibre g₂ γ₁ c₁) (t := rowFibre g₁ α z)
        Finset.inter_subset_left (by rw [hc₁, (hr1 z).1])
      rw [← heq]; exact Finset.inter_subset_right
    have hsub2 : rowFibre g₁ α z ⊆ colFibre g₂ γ₂ c₂ := by
      have heq := Finset.eq_of_subset_of_card_le
        (s := rowFibre g₁ α z ∩ colFibre g₂ γ₂ c₂) (t := rowFibre g₁ α z)
        Finset.inter_subset_left (by rw [hc₂, (hr1 z).1])
      rw [← heq]; exact Finset.inter_subset_right
    -- All 7 points of rowSet g₁ g₂ α z satisfy BOTH y + γ₁ x = c₁ AND y + γ₂ x = c₂ ⇒ at most 1
    -- point!
    have hsub0 : (γ₁ : ZMod 7) - (γ₂ : ZMod 7) ≠ 0 := sub_ne_zero.mpr (fun h => hne (Units.ext h))
    have hle1 : (rowSet g₁ g₂ α z).card ≤ 1 := by
      refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
      rw [rowSet, Finset.mem_image] at ha hb
      obtain ⟨x, hx, rfl⟩ := ha; obtain ⟨y, hy, rfl⟩ := hb
      have hx1 := (Finset.mem_filter.mp (hsub1 hx)).2
      have hx2 := (Finset.mem_filter.mp (hsub2 hx)).2
      have hy1 := (Finset.mem_filter.mp (hsub1 hy)).2
      have hy2 := (Finset.mem_filter.mp (hsub2 hy)).2
      have hmul : ((γ₁ : ZMod 7) - (γ₂ : ZMod 7)) * (x.2 - y.2) = 0 := by
        linear_combination (hx1 - hx2) - (hy1 - hy2)
      have ht : x.2 = y.2 := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hsub0)
      exact Prod.ext ht (by linear_combination hx1 - hy1 - (γ₁ : ZMod 7) * ht)
    have h7 := (hr1 z).2.2
    omega
  have hdisj_nc : Disjoint (B.biUnion slopeZ) noncolZ := by
    rw [Finset.disjoint_left]
    intro z hzb hnc
    rw [Finset.mem_biUnion] at hzb
    obtain ⟨γ, hγB, hzγ⟩ := hzb
    obtain ⟨c, hc7⟩ := (Finset.mem_filter.mp hzγ).2
    rcases ((hS_profile z γ hγB).2 (Finset.mem_filter.mp hnc).2).1 c with h0 | h1 | h2 | h4 <;>
      omega
  -- Final arithmetic: pick γ₀ ∈ B ⇒ 3 * k = 2 * m with m ≥ 1 ⇒ m ≥ 3, k ≥ 2 ⇒ 25 ≥ 3 * (3 * m) +
  -- k ≥ 29!
  obtain ⟨γ₀, hγ₀⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  have h2_0 := hdouble2 γ₀ hγ₀
  have hm_ge3 : 3 ≤ (badC γ₀).card := by omega
  have hk_ge2 : 2 ≤ noncolZ.card := by omega
  have hbad_eq : ∀ γ ∈ B, (badC γ).card = (badC γ₀).card := fun γ hγ => by
    have := (hdouble2 γ hγ).2; omega
  have h25 : (B.biUnion slopeZ ∪ noncolZ).card ≤ 25 :=
    (Finset.card_le_univ _).trans (by rw [ZMod.card])
  rw [Finset.card_union_of_disjoint hdisj_nc, Finset.card_biUnion hdisj_slope] at h25
  have hsum_sl : ∑ γ ∈ B, (slopeZ γ).card = 9 * (badC γ₀).card := by
    calc ∑ γ ∈ B, (slopeZ γ).card
        = ∑ γ ∈ B, 3 * (badC γ₀).card :=
          Finset.sum_congr rfl (fun γ hγ => by rw [hslope_card γ hγ, hbad_eq γ hγ])
      _ = B.card * (3 * (badC γ₀).card) := by rw [Finset.sum_const, smul_eq_mul]
      _ = 9 * (badC γ₀).card := by rw [hBcard]; ring
  rw [hsum_sl] at h25
  omega


end BhuniaGoodSlopes

end

end Papers.bhunia_good_slopes
