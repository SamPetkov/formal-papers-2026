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

public import Papers.bhunia_good_slopes.Part07

/-!
# Extremal Permutations and Good-Slope Gap Bounds over Residue Rings: Fibre-Join Classifications
and Infinite Families for n = 3pq (q ≥ 2p − 3) and n = 25q (Part 8)

Part 8 of 12 of the Lean 4 formalization of Hexagon `2612.01054v1`.
-/

namespace Papers.bhunia_good_slopes

@[expose] public section

namespace BhuniaGoodSlopes
open Finset

/-- Lemma 4.4: Unified Elimination of Case B (`q = 2 * p - 3`, `M = {α₁, α₂} ×ˢ B`, `B.card = p -
2`)
    for ALL primes `p ≥ 5`. -/
lemma elim_caseB_3pq {p q : ℕ} [NeZero (3 * p)] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p)
    (hq_eq : q = 2 * p - 3)
    (g₁ : ZMod (3 * p) × ZMod q → ZMod (3 * p)) (g₂ : ZMod (3 * p) × ZMod q → ZMod q)
    {α₁ α₂ : (ZMod (3 * p))ˣ} {B : Finset (ZMod q)ˣ}
    (hne : α₁ ≠ α₂) (hBcard : B.card = p - 2)
    (hM : MissingUnits g₁ g₂ = ({α₁, α₂} : Finset (ZMod (3 * p))ˣ) ×ˢ B) : False := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have h3p : Nat.Prime 3 := by decide
  have hcop3p : Nat.Coprime 3 p := (Nat.coprime_primes h3p hp).mpr (by omega)
  let e3p := ZMod.chineseRemainder hcop3p
  have hq7 : 7 ≤ q := by omega
  have hlt : p < q := by omega
  -- Helper descriptions of missingCol and missingRow under hM
  have hcol_eq : ∀ γ ∈ B, missingCol g₁ g₂ γ = {α₁, α₂} := by
    intro γ hγ
    ext α
    rw [mem_missingCol, hM, Finset.mem_product]
    exact ⟨And.left, fun h => ⟨h, hγ⟩⟩
  have hrow_eq_B : ∀ α, (α = α₁ ∨ α = α₂) → missingRow g₁ g₂ α = B := by
    intro α hα
    ext γ
    rw [mem_missingRow, hM, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨And.right, fun h => ⟨hα, h⟩⟩
  have hrow_empty : ∀ α, α ≠ α₁ → α ≠ α₂ → missingRow g₁ g₂ α = ∅ := by
    intro α h1 h2
    rw [Finset.eq_empty_iff_forall_notMem]
    intro γ hγ
    rw [mem_missingRow, hM, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hγ
    rcases hγ.1 with rfl | rfl
    · exact h1 rfl
    · exact h2 rfl
  -- Every column γ ∈ B has a good row (since 2 < 2*(p-1))
  have hcol_has_good : ∀ γ ∈ B, ∃ α₀ : (ZMod (3 * p))ˣ, α₀ ∉ missingCol g₁ g₂ γ := by
    intro γ hγ
    have hlt_c : (missingCol g₁ g₂ γ).card < (Finset.univ : Finset (ZMod (3 * p))ˣ).card := by
      rw [hcol_eq γ hγ, Finset.card_pair hne, Finset.card_univ, card_units_zmod,
        totient_mul hcop3p, totient_prime h3p, totient_prime hp]
      omega
    obtain ⟨α₀, _, hα₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_c
    exact ⟨α₀, hα₀⟩
  -- Pick γ₁ ∈ B and c₁ : ZMod q such that colSet g₁ g₂ γ₁ c₁ misses exactly {α₁, α₂}
  obtain ⟨γ₁, hγ₁⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  obtain ⟨hc1_1, hc1_2, hc1_3⟩ := col_projection g₁ g₂ γ₁ (hcol_has_good γ₁ hγ₁)
  have hex_c₁ : ∃ c₁ : ZMod q, Finset.univ \ GoodUnitsOfSet (colSet g₁ g₂ γ₁ c₁) = {α₁, α₂} := by
    have hα1_mem : α₁ ∈ missingCol g₁ g₂ γ₁ := by rw [hcol_eq γ₁ hγ₁]; simp
    have hex : ∃ c₁ : ZMod q, α₁ ∉ GoodUnitsOfSet (colSet g₁ g₂ γ₁ c₁) := by
      by_contra hall; push Not at hall; exact ((hc1_2 α₁).mpr hall) hα1_mem
    obtain ⟨c₁, hc₁⟩ := hex
    refine ⟨c₁, ?_⟩
    have hsub : Finset.univ \ GoodUnitsOfSet (colSet g₁ g₂ γ₁ c₁) ⊆ {α₁, α₂} := by
      intro β hβ
      rw [← hcol_eq γ₁ hγ₁]
      by_contra hgood
      exact (Finset.mem_sdiff.mp hβ).2 ((hc1_2 β).mp hgood c₁)
    have hne_u : GoodUnitsOfSet (colSet g₁ g₂ γ₁ c₁) ≠ Finset.univ := by
      intro hu; rw [hu] at hc₁; exact hc₁ (Finset.mem_univ _)
    have hge2 := z3p_card_missing_ge_two hp hp5 (colSet g₁ g₂ γ₁ c₁) (hc1_1 c₁).2.2 hne_u
    exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne]; exact hge2)
  obtain ⟨c₁, hc₁_miss⟩ := hex_c₁
  have hstruct :=
    z3p_two_missing_structure hp hp5 hcop3p (colSet g₁ g₂ γ₁ c₁) (hc1_1 c₁).2.2 hne hc₁_miss
  -- Split into Orbit 2 (a₁ₚ = a₂ₚ) vs Orbit 1 (a₁₃ = a₂₃ ∧ a₁ₚ ≠ a₂ₚ); Orbit 3 already ruled out
  -- by hstruct.1!
  by_cases hp_eq : (unitsCRT hcop3p α₁).2 = (unitsCRT hcop3p α₂).2
  · -- SUBCASE B2 (Orbit 2): External-point direction bound on rowSet g₁ g₂ α₁ r₁
    obtain ⟨r₁, hr₁⟩ := hstruct.2 hp_eq
    have hlt_row1 : (missingRow g₁ g₂ α₁).card < (Finset.univ : Finset (ZMod q)ˣ).card := by
      rw [hrow_eq_B α₁ (Or.inl rfl), hBcard, Finset.card_univ, card_units_zmod, totient_prime hq];
        omega
    obtain ⟨γs, _, hγs⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_row1
    obtain ⟨hr1_1, hr1_2, _, hr1_4, _⟩ := row_projection g₁ g₂ α₁ ⟨γs, hγs⟩
    set S := rowSet g₁ g₂ α₁ r₁
    have hS_card : S.card = q := (hr1_1 r₁).2.2
    have hline_card : (S.filter (fun tz => tz.2 + (γ₁ : ZMod q) * tz.1 = c₁)).card = p := by
      rw [← hr1_4 γ₁ r₁ c₁, hc1_3 α₁ r₁ c₁, hr₁]
    have hnc : ¬ IsCollinear S := by
      intro hcol
      rcases collinear_slope_trichotomy hS_card hcol (γ₁ : ZMod q) c₁ with h0 | h1 | hq'
      · omega
      · omega
      · omega
    have hline_eq : (letI := Classical.decPred (OnLine (some (-(γ₁ : ZMod q))) c₁);
        (S.filter (fun tz => OnLine (some (-(γ₁ : ZMod q))) c₁ tz)).card) = p := by
      classical
      rw [← hline_card]
      congr 1; ext tz
      simp only [Finset.mem_filter]; simp only [OnLine]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linear_combination h2⟩
    have hbound := card_determinedDirs_sdiff_ge_of_line hnc (some (-(γ₁ : ZMod q))) c₁
    rw [hline_eq] at hbound
    -- Count avoided directions: {some (-γ₁)} ∪ {-γ | γ ∈ univ \ B} has size 1 + (p - 2) = p - 1
    classical
    let Γ : Finset (ZMod q)ˣ := Finset.univ \ B
    let forb : Finset (Option (ZMod q)) :=
      insert (some (-(γ₁ : ZMod q))) (Γ.image (fun γ : (ZMod q)ˣ => some (-(γ : ZMod q))))
    have hinj_av : Function.Injective (fun γ : (ZMod q)ˣ => some (-(γ : ZMod q))) := by
      intro x y h; injection h with h'; exact Units.ext (neg_inj.mp h')
    have hγ1_not : some (-(γ₁ : ZMod q)) ∉ Γ.image (fun γ : (ZMod q)ˣ => some (-(γ : ZMod q))) := by
      intro hm
      rw [Finset.mem_image] at hm
      obtain ⟨γ, hγ, heq⟩ := hm
      have : γ = γ₁ := hinj_av heq
      rw [this] at hγ
      exact (Finset.mem_sdiff.mp hγ).2 hγ₁
    have hforb_card : forb.card = p - 1 := by
      rw [Finset.card_insert_of_notMem hγ1_not, Finset.card_image_of_injective _ hinj_av,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_units_zmod,
        totient_prime hq, hBcard]
      omega
    have hdisj : Disjoint (determinedDirs S \ {some (-(γ₁ : ZMod q))}) forb := by
      rw [Finset.disjoint_left]
      intro δ hδ hf
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hδ
      simp only [forb, Finset.mem_insert, Finset.mem_image] at hf
      rcases hf with rfl | ⟨γ, hγ, rfl⟩
      · exact hδ.2 rfl
      · have hnotB : γ ∉ missingRow g₁ g₂ α₁ := by
          rw [hrow_eq_B α₁ (Or.inl rfl)]
          exact (Finset.mem_sdiff.mp hγ).2
        exact hr1_2 r₁ γ hnotB hδ.1
    have hunion : ((determinedDirs S \ {some (-(γ₁ : ZMod q))}) ∪ forb).card ≤ q + 1 := by
      calc ((determinedDirs S \ {some (-(γ₁ : ZMod q))}) ∪ forb).card
          ≤ (Finset.univ : Finset (Option (ZMod q))).card := Finset.card_le_univ _
        _ = q + 1 := by rw [Finset.card_univ, Fintype.card_option, ZMod.card]
    rw [Finset.card_union_of_disjoint hdisj, hforb_card] at hunion
    omega
  · -- SUBCASE B1 (Orbit 1): a₁₃ = a₂₃ = a₀ and a₁ₚ ≠ a₂ₚ
    have h3_eq : (unitsCRT hcop3p α₁).1 = (unitsCRT hcop3p α₂).1 :=
      hstruct.1.resolve_right hp_eq
    set a₀ := (unitsCRT hcop3p α₁).1
    set a₁ₚ := (unitsCRT hcop3p α₁).2
    set a₂ₚ := (unitsCRT hcop3p α₂).2
    set b₀ : (ZMod 3)ˣ := -a₀
    have hb₀_ne : b₀ ≠ a₀ := (zmod3_unit_ne_neg a₀).symm
    have hα1_eq : (unitsCRT hcop3p).symm (a₀, a₁ₚ) = α₁ := by simp [a₀, a₁ₚ]
    have hα2_eq : (unitsCRT hcop3p).symm (a₀, a₂ₚ) = α₂ := by
      have : (a₀, a₂ₚ) = unitsCRT hcop3p α₂ := Prod.ext h3_eq rfl
      rw [this, Equiv.symm_apply_apply]
    let U : Finset (ZMod (3 * p))ˣ := Finset.univ \ {α₁, α₂}
    have hU_good : ∀ α ∈ U, missingRow g₁ g₂ α = ∅ := by
      intro α hα
      simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hα
      exact hrow_empty α hα.1 hα.2
    -- Step 1: Good-row H/V structure via Lemma 2.1 (coord_lemma)
    have hU_HV : ∀ α ∈ U, ∀ r : ZMod (3 * p),
        (∃ t₀ : ZMod q, ∀ st ∈ rowFibre g₁ α r, st.2 = t₀) ∨
        (∃ z₀ : ZMod q, ∀ st ∈ rowFibre g₁ α r, g₂ st = z₀) := by
      intro α hα r
      have h1_not : (1 : (ZMod q)ˣ) ∉ missingRow g₁ g₂ α := by rw [hU_good α hα]; simp
      obtain ⟨_, hr2, _, _, _⟩ := row_projection g₁ g₂ α ⟨1, h1_not⟩
      have hinj : ∀ w : ZMod q, w ≠ 0 →
          Set.InjOn (fun tz : ZMod q × ZMod q => tz.2 + w * tz.1) (rowSet g₁ g₂ α r : Set _) := by
        intro w hw a ha b hb hab
        by_contra hne_ab
        set wu : (ZMod q)ˣ := Units.mk0 w hw
        have hnot : wu ∉ missingRow g₁ g₂ α := by rw [hU_good α hα]; simp
        exact hr2 r wu hnot (mem_determinedDirs.mpr ⟨a, ha, b, hb, hne_ab, by
          change a.2 - b.2 = -w * (a.1 - b.1)
          linear_combination hab⟩)
      rcases coord_lemma (rowSet g₁ g₂ α r) hinj with ⟨t₀, ht₀⟩ | ⟨z₀, hz₀⟩
      · left; exact ⟨t₀, fun st hst => ht₀ (st.2, g₂ st) (Finset.mem_image_of_mem _ hst)⟩
      · right; exact ⟨z₀, fun st hst => hz₀ (st.2, g₂ st) (Finset.mem_image_of_mem _ hst)⟩
    -- Slice fibre size for α ∈ U is in {0, 1, q}, and #vertical fibres v(α, t) is independent of t
    let slFibre (α : (ZMod (3 * p))ˣ) (t : ZMod q) (r : ZMod (3 * p)) : Finset (ZMod (3 * p)) :=
      Finset.univ.filter (fun s => g₁ (s, t) + (α : ZMod (3 * p)) * s = r)
    have hslFibre_card : ∀ α ∈ U, ∀ (t : ZMod q) (r : ZMod (3 * p)),
        ((∃ t₀ : ZMod q, ∀ st ∈ rowFibre g₁ α r, st.2 = t₀) →
          (slFibre α t r).card = if (∀ st ∈ rowFibre g₁ α r, st.2 = t) then q else 0) ∧
        ((∃ z₀ : ZMod q, ∀ st ∈ rowFibre g₁ α r, g₂ st = z₀) →
          (slFibre α t r).card = 1) := by
      intro α hα t r
      have h1_not : (1 : (ZMod q)ˣ) ∉ missingRow g₁ g₂ α := by rw [hU_good α hα]; simp
      obtain ⟨hr1, _, _, _, _⟩ := row_projection g₁ g₂ α ⟨1, h1_not⟩
      constructor
      · rintro ⟨t₀, ht₀⟩
        by_cases htt : t₀ = t
        · subst htt
          rw [ite_eq_left ht₀]
          rw [← (hr1 r).1]
          refine Finset.card_bij (fun s _ => (s, t₀)) ?_ (fun _ _ _ _ h => congr_arg Prod.fst h) ?_
          · intro s hs; simp only [slFibre, Finset.mem_filter, Finset.mem_univ, true_and] at hs
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
          · intro st hst
            refine ⟨st.1, ?_, Prod.ext rfl (ht₀ st hst).symm⟩
            simp only [slFibre, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [show (st.1, t₀) = st from Prod.ext rfl (ht₀ st hst).symm]
            exact (Finset.mem_filter.mp hst).2
        · have hnot : ¬ ∀ st ∈ rowFibre g₁ α r, st.2 = t := by
            intro hall
            obtain ⟨st, hst⟩ := Finset.card_pos.mp (by
              rw [(hr1 r).1]; omega : 0 < (rowFibre g₁ α r).card)
            exact htt ((ht₀ st hst).symm.trans (hall st hst))
          rw [ite_eq_right hnot, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro s _ hs
          have hmem : (s, t) ∈ rowFibre g₁ α r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
          exact htt (ht₀ (s, t) hmem).symm
      · rintro ⟨z₀, hz₀⟩
        have hcol : IsCollinear (rowSet g₁ g₂ α r) :=
          Or.inr ⟨0, z₀, fun tz htz => by
            rw [rowSet, Finset.mem_image] at htz
            obtain ⟨st, hst, rfl⟩ := htz
            simp [hz₀ st hst]⟩
        obtain ⟨δ, c₀, hS_eq⟩ := eq_line_of_collinear_card (hr1 r).2.2 hcol
        have hline_horiz : ∀ x : ZMod q, (x, z₀) ∈ rowSet g₁ g₂ α r := by
          have hsub : rowSet g₁ g₂ α r ⊆ Finset.univ.image (fun x : ZMod q => (x, z₀)) := by
            intro tz htz
            rw [rowSet, Finset.mem_image] at htz
            obtain ⟨st, hst, rfl⟩ := htz
            exact Finset.mem_image.mpr ⟨st.2, Finset.mem_univ _, Prod.ext rfl (hz₀ st hst).symm⟩
          have heq : rowSet g₁ g₂ α r = Finset.univ.image (fun x : ZMod q => (x, z₀)) :=
            Finset.eq_of_subset_of_card_le hsub (by
              rw [Finset.card_image_of_injective _ (fun a b h => congr_arg Prod.fst h),
                Finset.card_univ, ZMod.card, (hr1 r).2.2])
          intro x; rw [heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have hmem_t := hline_horiz t
        rw [rowSet, Finset.mem_image] at hmem_t
        obtain ⟨st₀, hst₀, hst₀_eq⟩ := hmem_t
        have hst₀_t : st₀.2 = t := congr_arg Prod.fst hst₀_eq
        have heq_sing : slFibre α t r = {st₀.1} := by
          ext s
          simp only [slFibre, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hs
            have hm : (s, t) ∈ rowFibre g₁ α r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
            have hz1 : g₂ (s, t) = z₀ := hz₀ (s, t) hm
            have hz2 : g₂ st₀ = z₀ := hz₀ st₀ hst₀
            have hst_eq := (hr1 r).2.1 hm hst₀ (Prod.ext hst₀_t.symm (hz1.trans hz2.symm))
            exact congr_arg Prod.fst hst_eq
          · rintro rfl
            have : (st₀.1, t) = st₀ := Prod.ext rfl hst₀_t.symm
            rw [this]
            exact (Finset.mem_filter.mp hst₀).2
        rw [heq_sing, Finset.card_singleton]
    -- Define vCount α t = #{r | (slFibre α t r).card = q} and prove it is independent of t
    let vCount (α : (ZMod (3 * p))ˣ) (t : ZMod q) : ℕ :=
      (Finset.univ.filter (fun r : ZMod (3 * p) => (slFibre α t r).card = q)).card
    have hvCount_const : ∀ α ∈ U, ∀ t : ZMod q, vCount α t = vCount α 0 := by
      intro α hα t
      classical
      let Hset : Finset (ZMod (3 * p)) :=
        Finset.univ.filter (fun r => ∃ z₀ : ZMod q, ∀ st ∈ rowFibre g₁ α r, g₂ st = z₀)
      have hsum_eq : ∀ t' : ZMod q, Hset.card + q * vCount α t' = 3 * p := by
        intro t'
        have htot : (Finset.univ : Finset (ZMod (3 * p))).card =
            ∑ r : ZMod (3 * p), (slFibre α t' r).card :=
          Finset.card_eq_sum_card_fiberwise (f := fun s => g₁ (s, t') + (α : ZMod (3 * p)) * s)
            (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
        rw [Finset.card_univ, ZMod.card] at htot
        -- Partition univ into Hset, V_t', and rest (card 0)
        let Vt' : Finset (ZMod (3 * p)) := Finset.univ.filter (fun r => (slFibre α t' r).card = q)
        have hdisj : Disjoint Hset Vt' := by
          rw [Finset.disjoint_left]
          intro r hrH hrV
          have h1 := (hslFibre_card α hα t' r).2 (Finset.mem_filter.mp hrH).2
          have hq' := (Finset.mem_filter.mp hrV).2
          omega
        have hrest0 : ∀ r : ZMod (3 * p), r ∉ Hset ∪ Vt' → (slFibre α t' r).card = 0 := by
          intro r hr
          rw [Finset.mem_union, not_or] at hr
          rcases hU_HV α hα r with hv | hh
          · have h1 := (hslFibre_card α hα t' r).1 hv
            split_ifs at h1 with hcond
            · exfalso; exact hr.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
            · exact h1
          · exfalso; exact hr.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
        rw [← Finset.sum_subset (Finset.subset_univ (Hset ∪ Vt')) (fun r _ hr => hrest0 r hr),
          Finset.sum_union hdisj] at htot
        have hsumH : ∑ r ∈ Hset, (slFibre α t' r).card = Hset.card := by
          calc ∑ r ∈ Hset, (slFibre α t' r).card
              = ∑ _r ∈ Hset, 1 :=
                Finset.sum_congr rfl (fun r hr =>
                (hslFibre_card α hα t' r).2 (Finset.mem_filter.mp hr).2)
            _ = Hset.card := by simp
        have hsumV : ∑ r ∈ Vt', (slFibre α t' r).card = q * vCount α t' := by
          calc ∑ r ∈ Vt', (slFibre α t' r).card
              = ∑ _r ∈ Vt', q := Finset.sum_congr rfl (fun r hr => (Finset.mem_filter.mp hr).2)
            _ = Vt'.card * q := by simp
            _ = q * vCount α t' := by rw [mul_comm]
        rw [hsumH, hsumV] at htot
        exact htot.symm
      have h1 := hsum_eq t
      have h0 := hsum_eq 0
      have hmul : q * vCount α t = q * vCount α 0 := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) hmul
    -- Helper: vCount α t = 0 ↔ s ↦ g₁ (s, t) + α * s is bijective
    have hvCount_zero_iff : ∀ α ∈ U, ∀ t : ZMod q,
        vCount α t = 0 ↔
          Function.Bijective (fun s : ZMod (3 * p) => g₁ (s, t) + (α : ZMod (3 * p)) * s) := by
      intro α hα t
      rw [← Finite.injective_iff_bijective]
      constructor
      · intro hv0 s₁ s₂ hs
        set r := g₁ (s₁, t) + (α : ZMod (3 * p)) * s₁
        have hcard_le1 : (slFibre α t r).card ≤ 1 := by
          rcases hU_HV α hα r with hv | hh
          · have h1 := (hslFibre_card α hα t r).1 hv
            split_ifs at h1 with hc
            · exfalso
              have hmem : r ∈ Finset.univ.filter (fun r' => (slFibre α t r').card = q) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
              have hpos : 0 < vCount α t := Finset.card_pos.mpr ⟨r, hmem⟩
              omega
            · omega
          · have h1 := (hslFibre_card α hα t r).2 hh; omega
        have h1m : s₁ ∈ slFibre α t r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have h2m : s₂ ∈ slFibre α t r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.symm⟩
        exact Finset.card_le_one.mp hcard_le1 s₁ h1m s₂ h2m
      · intro hinj
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro r _ hcard
        have hle1 : (slFibre α t r).card ≤ 1 :=
          Finset.card_le_one.mpr (fun a ha b hb =>
            hinj ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))
        omega
    -- Step 2: Good-row connectivity dichotomy (either vCount α 0 = 0 for ALL α ∈ U, or ≥ 1 for
    -- ALL α ∈ U)
    have hconn : ∀ α ∈ U, ∀ β ∈ U,
        ((unitsCRT hcop3p α).1 = (unitsCRT hcop3p β).1 ∨
          (unitsCRT hcop3p α).2 = (unitsCRT hcop3p β).2) →
        vCount α 0 = 0 → vCount β 0 = 0 := by
      intro α hα β hβ hshare hvα
      have hα_bij := (hvCount_zero_iff α hα 0).mp hvα
      by_contra hvβ
      obtain ⟨r, hr⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hvβ)
      have hcardV : (slFibre β 0 r).card = q := (Finset.mem_filter.mp hr).2
      have hcrt_eval : ∀ (u : (ZMod (3 * p))ˣ) (s : ZMod (3 * p)),
          e3p (g₁ (s, 0) + (u : ZMod (3 * p)) * s) =
            ((e3p (g₁ (s, 0))).1 + ((unitsCRT hcop3p u).1 : ZMod 3) * (e3p s).1,
             (e3p (g₁ (s, 0))).2 + ((unitsCRT hcop3p u).2 : ZMod p) * (e3p s).2) := by
        intro u s
        rw [map_add, map_mul]
        rfl
      rcases hshare with hsh3 | hshp
      · have hltp : (Finset.univ : Finset (ZMod p)).card < (slFibre β 0 r).card := by
          rw [Finset.card_univ, ZMod.card, hcardV]; exact hlt
        obtain ⟨x, hx, y, hy, hxy, h2eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hltp
          (f := fun s => (e3p (g₁ (s, 0))).2 + ((unitsCRT hcop3p α).2 : ZMod p) * (e3p s).2)
          (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
        have h1eq : (e3p (g₁ (x, 0))).1 + ((unitsCRT hcop3p α).1 : ZMod 3) * (e3p x).1 =
            (e3p (g₁ (y, 0))).1 + ((unitsCRT hcop3p α).1 : ZMod 3) * (e3p y).1 := by
          rw [hsh3]
          have hx' := congr_arg (fun z => (e3p z).1) (Finset.mem_filter.mp hx).2
          have hy' := congr_arg (fun z => (e3p z).1) (Finset.mem_filter.mp hy).2
          rw [hcrt_eval] at hx' hy'
          exact hx'.trans hy'.symm
        have hF : g₁ (x, 0) + (α : ZMod (3 * p)) * x = g₁ (y, 0) + (α : ZMod (3 * p)) * y := by
          apply e3p.injective; rw [hcrt_eval, hcrt_eval]; exact Prod.ext h1eq h2eq
        exact hxy (hα_bij.1 hF)
      · have hlt3 : (Finset.univ : Finset (ZMod 3)).card < (slFibre β 0 r).card := by
          rw [Finset.card_univ, ZMod.card, hcardV]; omega
        obtain ⟨x, hx, y, hy, hxy, h1eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt3
          (f := fun s => (e3p (g₁ (s, 0))).1 + ((unitsCRT hcop3p α).1 : ZMod 3) * (e3p s).1)
          (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
        have h2eq : (e3p (g₁ (x, 0))).2 + ((unitsCRT hcop3p α).2 : ZMod p) * (e3p x).2 =
            (e3p (g₁ (y, 0))).2 + ((unitsCRT hcop3p α).2 : ZMod p) * (e3p y).2 := by
          rw [hshp]
          have hx' := congr_arg (fun z => (e3p z).2) (Finset.mem_filter.mp hx).2
          have hy' := congr_arg (fun z => (e3p z).2) (Finset.mem_filter.mp hy).2
          rw [hcrt_eval] at hx' hy'
          exact hx'.trans hy'.symm
        have hF : g₁ (x, 0) + (α : ZMod (3 * p)) * x = g₁ (y, 0) + (α : ZMod (3 * p)) * y := by
          apply e3p.injective; rw [hcrt_eval, hcrt_eval]; exact Prod.ext h1eq h2eq
        exact hxy (hα_bij.1 hF)
    have hrow_b₀_in_U : ∀ u : (ZMod p)ˣ, (unitsCRT hcop3p).symm (b₀, u) ∈ U := by
      intro u
      simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      constructor
      · intro h; exact hb₀_ne (by
          have := congr_arg (fun x => (unitsCRT hcop3p x).1) h; simpa [a₀] using this)
      · intro h; exact hb₀_ne (by
          have := congr_arg (fun x => (unitsCRT hcop3p x).1) h; simpa [a₀, h3_eq] using this)
    -- Split into Case I (∃ α ∈ U, vCount α 0 = 0 ⇒ ∀ α ∈ U, vCount α 0 = 0) vs Case II (∀ α ∈ U,
    -- 1 ≤ vCount α 0)
    by_cases hCaseI : ∃ α ∈ U, vCount α 0 = 0
    -- STEP 3 (CASE I): Every α ∈ U has vCount α t = 0 ⇒ every slice t is extremal ⇒ α₁ avoids ∞ ⇒
    -- Rédei ⇒ Cross-Pigeonhole!
    · obtain ⟨α₀, hα₀U, hvα₀⟩ := hCaseI
      have hv_all_zero : ∀ α ∈ U, vCount α 0 = 0 := by
        -- First propagate α₀ → (b₀, (unitsCRT α₀).2) → all (b₀, u) → all α ∈ U
        set β₀ := (unitsCRT hcop3p).symm (b₀, (unitsCRT hcop3p α₀).2)
        have hvβ₀ : vCount β₀ 0 = 0 :=
          hconn α₀ hα₀U β₀ (hrow_b₀_in_U _) (Or.inr (by simp [β₀])) hvα₀
        have hv_b₀ : ∀ u : (ZMod p)ˣ, vCount ((unitsCRT hcop3p).symm (b₀, u)) 0 = 0 := fun u =>
          hconn β₀ (hrow_b₀_in_U _) _ (hrow_b₀_in_U u) (Or.inl (by simp [β₀])) hvβ₀
        intro α hα
        exact hconn _ (hrow_b₀_in_U (unitsCRT hcop3p α).2) α hα (Or.inr (by simp)) (hv_b₀ _)
      -- Every slice t has graph P_t extremal (cannot miss 1 unit by Cor 4.2a(1), nor {α₁, α₂} by
      -- no_orbit1_function_z3p)
      have hslice_ext : ∀ t : ZMod q,
          Function.Bijective (fun s : ZMod (3 * p) => g₁ (s, t) + (α₁ : ZMod (3 * p)) * s) := by
        intro t
        let Pt : Finset (ZMod (3 * p) × ZMod (3 * p)) :=
          Finset.univ.image (fun s : ZMod (3 * p) => (s, g₁ (s, t)))
        have hPt_card : Pt.card = 3 * p := by
          rw [Finset.card_image_of_injective _ (fun x y h => congr_arg Prod.fst h),
            Finset.card_univ, ZMod.card]
        have hgood_iff_bij : ∀ α : (ZMod (3 * p))ˣ,
            α ∈ GoodUnitsOfSet Pt ↔
            Function.Bijective (fun s : ZMod (3 * p) => g₁ (s, t) + (α : ZMod (3 * p)) * s) := by
          intro α
          rw [mem_GoodUnitsOfSet, ← Finite.injective_iff_bijective]
          constructor
          · intro hinj x y hxy
            exact congr_arg Prod.fst
              (hinj (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
              (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ y))) hxy)
          · intro hinj a ha b hb hab
            rw [Finset.mem_coe, Finset.mem_image] at ha hb
            obtain ⟨x, _, rfl⟩ := ha; obtain ⟨y, _, rfl⟩ := hb
            have : x = y := hinj hab
            rw [this]
        have hmiss_sub : Finset.univ \ GoodUnitsOfSet Pt ⊆ {α₁, α₂} := by
          intro α hα
          by_contra hnot
          have hαU : α ∈ U := by
            simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and]
            exact hnot
          have hbij :=
            (hvCount_zero_iff α hαU t).mp ((hvCount_const α hαU t).trans (hv_all_zero α hαU))
          exact (Finset.mem_sdiff.mp hα).2 ((hgood_iff_bij α).mpr hbij)
        have hPt_univ : GoodUnitsOfSet Pt = Finset.univ := by
          by_contra hne_u
          have hge2 := z3p_card_missing_ge_two hp hp5 Pt hPt_card hne_u
          have hmiss_eq : Finset.univ \ GoodUnitsOfSet Pt = {α₁, α₂} :=
            Finset.eq_of_subset_of_card_le hmiss_sub (by rw [Finset.card_pair hne]; exact hge2)
          have hno :=
            no_orbit1_function_z3p hp hp5 hcop3p (fun s => g₁ (s, t)) (a₀ := a₀) (a₁ₚ :=
            a₁ₚ) (a₂ₚ := a₂ₚ) hp_eq
          rw [hα1_eq, hα2_eq] at hno
          exact hno hmiss_eq
        rw [← hgood_iff_bij, hPt_univ]
        exact Finset.mem_univ _
      -- Therefore every rowSet g₁ g₂ α₁ r avoids none AND all -γ (γ ∈ univ \ B), so is collinear
      -- by Rédei!
      have hlt_row1 : (missingRow g₁ g₂ α₁).card < (Finset.univ : Finset (ZMod q)ˣ).card := by
        rw [hrow_eq_B α₁ (Or.inl rfl), hBcard, Finset.card_univ, card_units_zmod,
          totient_prime hq]; omega
      obtain ⟨γs, _, hγs⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_row1
      obtain ⟨hr1_1, hr1_2, _, _, hr1_5⟩ := row_projection g₁ g₂ α₁ ⟨γs, hγs⟩
      have hrow1_col : ∀ r : ZMod (3 * p), IsCollinear (rowSet g₁ g₂ α₁ r) := by
        intro r
        have hnone : none ∉ determinedDirs (rowSet g₁ g₂ α₁ r) := by
          rw [mem_determinedDirs]
          rintro ⟨a, ha, b, hb, hab, h1⟩
          rw [rowSet, Finset.mem_image] at ha hb
          obtain ⟨x, hx, rfl⟩ := ha; obtain ⟨y, hy, rfl⟩ := hb
          simp only [rowFibre, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          have ht : x.2 = y.2 := h1
          have hs : x.1 = y.1 := (hslice_ext x.2).1 (by
            have hx' : g₁ (x.1, x.2) + (α₁ : ZMod (3 * p)) * x.1 = r := hx
            have hy' : g₁ (y.1, x.2) + (α₁ : ZMod (3 * p)) * y.1 = r := by rw [ht]; exact hy
            exact hx'.trans hy'.symm)
          have hxy : x = y := Prod.ext hs ht
          exact hab (by rw [hxy])
        classical
        let Γ : Finset (ZMod q)ˣ := Finset.univ \ B
        let avoided : Finset (Option (ZMod q)) :=
          insert none (Γ.image (fun γ : (ZMod q)ˣ => some (-(γ : ZMod q))))
        have hinj_av : Function.Injective (fun γ : (ZMod q)ˣ => some (-(γ : ZMod q))) := by
          intro x y h; injection h with h'; exact Units.ext (neg_inj.mp h')
        have hav_card : avoided.card = p - 1 := by
          rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ hinj_av,
            Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_units_zmod,
            totient_prime hq, hBcard]
          omega
        have hdisj : Disjoint (determinedDirs (rowSet g₁ g₂ α₁ r)) avoided := by
          rw [Finset.disjoint_left]
          intro δ hδ hav
          simp only [avoided, Finset.mem_insert, Finset.mem_image] at hav
          rcases hav with rfl | ⟨γ, hγ, rfl⟩
          · exact hnone hδ
          · have hnot : γ ∉ missingRow g₁ g₂ α₁ := by
              rw [hrow_eq_B α₁ (Or.inl rfl)]
              exact (Finset.mem_sdiff.mp hγ).2
            exact hr1_2 r γ hnot hδ
        have hdir_le : (determinedDirs (rowSet g₁ g₂ α₁ r)).card ≤ p - 1 := by
          have hunion : (determinedDirs (rowSet g₁ g₂ α₁ r) ∪ avoided).card ≤ q + 1 := by
            calc (determinedDirs (rowSet g₁ g₂ α₁ r) ∪ avoided).card
                ≤ (Finset.univ : Finset (Option (ZMod q))).card := Finset.card_le_univ _
              _ = q + 1 := by rw [Finset.card_univ, Fintype.card_option, ZMod.card]
          rw [Finset.card_union_of_disjoint hdisj, hav_card] at hunion
          omega
        by_contra hnc
        have hred := redei_direction_theorem hq (by omega) (rowSet g₁ g₂ α₁ r) (hr1_1 r).2.2 hnc
        omega
      -- Now γ₁ ∈ missingRow g₁ g₂ α₁ forces some q-fibre rowFibre g₁ α₁ r₀ ⊆ colFibre g₂ γ₁ c₀
      have hγ1_row : γ₁ ∈ missingRow g₁ g₂ α₁ := by rw [hrow_eq_B α₁ (Or.inl rfl)]; exact hγ₁
      obtain ⟨r₀, hninj⟩ := hr1_5 γ₁ hγ1_row
      obtain ⟨c₀, hc₀⟩ :=
        collinear_const_of_not_injOn (hr1_1 r₀).2.2 (hrow1_col r₀) (γ₁ : ZMod q) hninj
      -- Pigeonhole on rowFibre g₁ α₁ r₀ (card q > 3) forces (b₀, a₁ₚ) ∈ missingCol g₁ g₂ γ₁ =
      -- {α₁, α₂}!
      set β := (unitsCRT hcop3p).symm (b₀, a₁ₚ)
      have hβ_miss : β ∈ missingCol g₁ g₂ γ₁ := by
        rw [mem_missingCol, mem_MissingUnits]
        intro hbij
        have hlt3 : (Finset.univ : Finset (ZMod 3)).card < (rowFibre g₁ α₁ r₀).card := by
          rw [Finset.card_univ, ZMod.card, (hr1_1 r₀).1]; omega
        obtain ⟨x, hx, y, hy, hxy, h1eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt3
          (f := fun st => (e3p (g₁ st)).1 + (b₀ : ZMod 3) * (e3p st.1).1) (fun _ _ =>
            Finset.mem_coe.mpr (Finset.mem_univ _))
        have hcx : g₂ x + (γ₁ : ZMod q) * x.2 = c₀ := hc₀ (x.2, g₂ x) (Finset.mem_image_of_mem _ hx)
        have hcy : g₂ y + (γ₁ : ZMod q) * y.2 = c₀ := hc₀ (y.2, g₂ y) (Finset.mem_image_of_mem _ hy)
        have h2eq : (e3p (g₁ x)).2 + (a₁ₚ : ZMod p) * (e3p x.1).2 =
            (e3p (g₁ y)).2 + (a₁ₚ : ZMod p) * (e3p y.1).2 := by
          have hx' := congr_arg (fun z => (e3p z).2) (Finset.mem_filter.mp hx).2
          have hy' := congr_arg (fun z => (e3p z).2) (Finset.mem_filter.mp hy).2
          rw [← hα1_eq, map_add, map_mul, crt_unitsCRT_symm_val] at hx' hy'
          exact hx'.trans hy'.symm
        have hF : g₁ x + (β : ZMod (3 * p)) * x.1 = g₁ y + (β : ZMod (3 * p)) * y.1 := by
          apply e3p.injective
          rw [map_add, map_mul, map_add, map_mul, crt_unitsCRT_symm_val]
          exact Prod.ext h1eq h2eq
        exact hxy (hbij.1 (Prod.ext hF (hcx.trans hcy.symm)))
      rw [hcol_eq γ₁ hγ₁, Finset.mem_insert, Finset.mem_singleton] at hβ_miss
      rcases hβ_miss with h1 | h2
      · exact hb₀_ne (by
          have := congr_arg (fun u => (unitsCRT hcop3p u).1) h1; simpa [β, a₀] using this)
      · exact hb₀_ne (by
          have := congr_arg (fun u => (unitsCRT hcop3p u).1) h2; simpa [β, a₀, h3_eq] using this)
    · -- STEP 4 (CASE II): ∀ α ∈ U, 1 ≤ vCount α 0 — Unified Proof on slice t = 0 for ALL p ≥ 5!
      push Not at hCaseI
      -- Restrict to Row b₀ = {(b₀, u) | u ∈ (ZMod p)ˣ} ⊆ U on slice 0
      let h₃ : ZMod 3 × ZMod p → ZMod 3 := fun s => (e3p (g₁ (e3p.symm s, 0))).1
      let hₚ : ZMod 3 × ZMod p → ZMod p := fun s => (e3p (g₁ (e3p.symm s, 0))).2
      let fib (u : (ZMod p)ˣ) (r : ZMod 3 × ZMod p) : Finset (ZMod 3 × ZMod p) :=
        Finset.univ.filter (fun s =>
          h₃ s + (b₀ : ZMod 3) * s.1 = r.1 ∧ hₚ s + (u : ZMod p) * s.2 = r.2)
      -- Transfer fibre sizes from slFibre ((b₀, u)) 0 (e3p.symm r) to fib u r
      have hfib_eq_card : ∀ (u : (ZMod p)ˣ) (r : ZMod 3 × ZMod p),
          (fib u r).card = (slFibre ((unitsCRT hcop3p).symm (b₀, u)) 0 (e3p.symm r)).card := by
        intro u r
        refine Finset.card_bij (fun s _ => e3p.symm s) ?_ (fun _ _ _ _ h => e3p.symm.injective h) ?_
        · intro s hs
          simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hs
          simp only [slFibre, Finset.mem_filter, Finset.mem_univ, true_and]
          apply e3p.injective
          rw [map_add, map_mul, crt_unitsCRT_symm_val, e3p.apply_symm_apply, e3p.apply_symm_apply]
          exact Prod.ext hs.1 hs.2
        · intro s hs
          simp only [slFibre, Finset.mem_filter, Finset.mem_univ, true_and] at hs
          refine ⟨e3p s, ?_, e3p.symm_apply_apply s⟩
          simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
          have h' := congr_arg e3p hs
          rw [map_add, map_mul, crt_unitsCRT_symm_val, e3p.apply_symm_apply] at h'
          exact ⟨by simpa [h₃] using congr_arg Prod.fst h',
            by simpa [hₚ] using congr_arg Prod.snd h'⟩
      have hfib_size : ∀ (u : (ZMod p)ˣ) (r : ZMod 3 × ZMod p),
          (fib u r).card = 0 ∨ (fib u r).card = 1 ∨ (fib u r).card = q := by
        intro u r
        rw [hfib_eq_card]
        set α := (unitsCRT hcop3p).symm (b₀, u)
        have hαU := hrow_b₀_in_U u
        rcases hU_HV α hαU (e3p.symm r) with hv | hh
        · have h1 := (hslFibre_card α hαU 0 (e3p.symm r)).1 hv
          split_ifs at h1 <;> [exact Or.inr (Or.inr h1); exact Or.inl h1]
        · exact Or.inr (Or.inl ((hslFibre_card α hαU 0 (e3p.symm r)).2 hh))
      -- Every u : (ZMod p)ˣ has at least one q-fibre
      have hex_qfib : ∀ u : (ZMod p)ˣ, ∃ r : ZMod 3 × ZMod p, (fib u r).card = q := by
        intro u
        set α := (unitsCRT hcop3p).symm (b₀, u)
        have hne0 := hCaseI α (hrow_b₀_in_U u)
        obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
        refine ⟨e3p r₀, ?_⟩
        rw [hfib_eq_card, e3p.symm_apply_apply]
        exact (Finset.mem_filter.mp hr₀).2
      -- Key intersection bound: for u ≠ u', fib u r ∩ fib u' r' lies in a single column {s | s.2
      -- = c}, card ≤ 3
      have hinter_col : ∀ {u u' : (ZMod p)ˣ} (_ : u ≠ u') (r r' : ZMod 3 × ZMod p),
          ∃ c : ZMod p, (fib u r ∩ fib u' r') ⊆ (Finset.univ : Finset (ZMod 3)) ×ˢ {c} := by
        intro u u' huu' r r'
        have hsub0 : (u : ZMod p) - (u' : ZMod p) ≠ 0 :=
          sub_ne_zero.mpr (fun h => huu' (Units.ext h))
        refine ⟨(r.2 - r'.2) * ((u : ZMod p) - (u' : ZMod p))⁻¹, ?_⟩
        intro s hs
        rw [Finset.mem_inter] at hs
        have h1 := (Finset.mem_filter.mp hs.1).2.2
        have h2 := (Finset.mem_filter.mp hs.2).2.2
        rw [Finset.mem_product, Finset.mem_singleton]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hmul : ((u : ZMod p) - (u' : ZMod p)) * s.2 = r.2 - r'.2 := by
          linear_combination h1 - h2
        rw [← hmul, mul_comm ((u : ZMod p) - (u' : ZMod p)) s.2, mul_assoc, mul_inv_cancel₀ hsub0,
          mul_one]
      have hinter_le3 : ∀ {u u' : (ZMod p)ˣ} (_ : u ≠ u') (r r' : ZMod 3 × ZMod p),
          (fib u r ∩ fib u' r').card ≤ 3 := by
        intro u u' huu' r r'
        obtain ⟨c, hc⟩ := hinter_col huu' r r'
        calc (fib u r ∩ fib u' r').card
            ≤ ((Finset.univ : Finset (ZMod 3)) ×ˢ {c}).card := Finset.card_le_card hc
          _ = 3 := by rw [Finset.card_product, Finset.card_univ, ZMod.card, Finset.card_singleton,
            mul_one]
      -- Split into Subcase II.1 (some u₀ has ≥ 2 distinct q-fibres) vs Subcase II.2 (every u has
      -- unique q-fibre)
      by_cases hTwo : ∃ (u₀ : (ZMod p)ˣ) (r₁ r₂ : ZMod 3 × ZMod p),
          r₁ ≠ r₂ ∧ (fib u₀ r₁).card = q ∧ (fib u₀ r₂).card = q
      · -- SUBCASE II.1: Forces p = 5, q = 7, Z₁₅ = V₁ ⊔ V₂ ⊔ {s*}, 18 ≤ 14!
        obtain ⟨u₀, r₁, r₂, hr12, hV1, hV2⟩ := hTwo
        set V₁ := fib u₀ r₁
        set V₂ := fib u₀ r₂
        have hdisj12 : Disjoint V₁ V₂ := by
          rw [Finset.disjoint_left]
          intro s hs1 hs2
          have h1 := (Finset.mem_filter.mp hs1).2
          have h2 := (Finset.mem_filter.mp hs2).2
          exact hr12 (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
        have hle_tot : (V₁ ∪ V₂).card ≤ 3 * p := by
          calc (V₁ ∪ V₂).card ≤ (Finset.univ : Finset (ZMod 3 × ZMod p)).card :=
            Finset.card_le_univ _
            _ = 3 * p := by rw [Finset.card_univ, Fintype.card_prod, ZMod.card, ZMod.card]
        rw [Finset.card_union_of_disjoint hdisj12, hV1, hV2] at hle_tot
        have hp6 : p ≠ 6 := fun h => by rw [h] at hp; exact (by decide : ¬ Nat.Prime 6) hp
        have hp5_eq : p = 5 := by omega
        have hq7_eq : q = 7 := by omega
        have hsdiff_card : ((Finset.univ : Finset (ZMod 3 × ZMod p)) \ (V₁ ∪ V₂)).card = 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_prod,
            ZMod.card, ZMod.card, Finset.card_union_of_disjoint hdisj12, hV1, hV2]
          omega
        obtain ⟨sStar, hsStar_eq⟩ := Finset.card_eq_one.mp hsdiff_card
        have hsStar_not : sStar ∉ V₁ ∧ sStar ∉ V₂ := by
          have hm : sStar ∈ Finset.univ \ (V₁ ∪ V₂) := by rw [hsStar_eq]; simp
          rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hm
          exact hm.2
        have huniv_part : ∀ s : ZMod 3 × ZMod p, s ∈ V₁ ∨ s ∈ V₂ ∨ s = sStar := by
          intro s
          by_cases h12 : s ∈ V₁ ∪ V₂
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
          · right; right
            have hm : s ∈ Finset.univ \ (V₁ ∪ V₂) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h12⟩
            rw [hsStar_eq, Finset.mem_singleton] at hm
            exact hm
        -- Choose a 7-fibre W u for each u ≠ u₀
        choose rw_u hrw_u using hex_qfib
        let W (u : (ZMod p)ˣ) : Finset (ZMod 3 × ZMod p) := fib u (rw_u u)
        let TStar : Finset (ZMod 3 × ZMod p) := (Finset.univ : Finset (ZMod 3)) ×ˢ {sStar.2}
        have hW_props : ∀ u : (ZMod p)ˣ, u ≠ u₀ →
            sStar ∈ W u ∧ W u ∩ TStar = {sStar} := by
          intro u hu
          have hpart_W : W u = (W u ∩ V₁) ∪ (W u ∩ V₂) ∪ (W u ∩ {sStar}) := by
            ext s
            simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_singleton]
            constructor
            · intro hs
              rcases huniv_part s with h1 | h2 | rfl
              · exact Or.inl (Or.inl ⟨hs, h1⟩)
              · exact Or.inl (Or.inr ⟨hs, h2⟩)
              · exact Or.inr ⟨hs, rfl⟩
            · rintro ((⟨hs, _⟩ | ⟨hs, _⟩) | ⟨hs, _⟩) <;> exact hs
          have hcard_le_sum : (W u).card ≤
            (W u ∩ V₁).card + (W u ∩ V₂).card + (W u ∩ {sStar}).card := by
            conv_lhs => rw [hpart_W]
            exact (Finset.card_union_le _ _).trans
              (Nat.add_le_add_right (Finset.card_union_le _ _) _)
          have hW_card : (W u).card = 7 := by rw [hrw_u u, hq7_eq]
          have h1le : (W u ∩ V₁).card ≤ 3 := hinter_le3 hu (rw_u u) r₁
          have h2le : (W u ∩ V₂).card ≤ 3 := hinter_le3 hu (rw_u u) r₂
          have h3le : (W u ∩ {sStar}).card ≤ 1 :=
            (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
          have h1eq : (W u ∩ V₁).card = 3 := by omega
          have h2eq : (W u ∩ V₂).card = 3 := by omega
          have h3eq : (W u ∩ {sStar}).card = 1 := by omega
          have hs_mem : sStar ∈ W u := by
            obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (W u ∩ {sStar}).card)
            rw [Finset.mem_inter, Finset.mem_singleton] at hx
            exact hx.2 ▸ hx.1
          -- Show W u ∩ V₁ ∩ TStar = ∅ and W u ∩ V₂ ∩ TStar = ∅
          have hdisj_T : ∀ (r_i : ZMod 3 × ZMod p), sStar ∉ fib u₀ r_i →
            (W u ∩ fib u₀ r_i).card = 3 →
              ∀ s ∈ W u ∩ fib u₀ r_i, s ∉ TStar := by
            intro r_i hsnot hcard3 s hs hsT
            obtain ⟨c, hc⟩ := hinter_col hu (rw_u u) r_i
            have hs_c : s.2 = c := Finset.mem_singleton.mp (Finset.mem_product.mp (hc hs)).2
            have hs_s : s.2 = sStar.2 := Finset.mem_singleton.mp (Finset.mem_product.mp hsT).2
            have hc_eq : c = sStar.2 := hs_c.symm.trans hs_s
            have hsub_erase : W u ∩ fib u₀ r_i ⊆ TStar.erase sStar := by
              intro x hx
              rw [Finset.mem_erase]
              refine ⟨fun h => hsnot (h ▸ (Finset.mem_inter.mp hx).2), ?_⟩
              have hx' := hc hx
              rwa [hc_eq] at hx'
            have hle := Finset.card_le_card hsub_erase
            have hT_card : TStar.card = 3 := by
              rw [Finset.card_product, Finset.card_univ, ZMod.card, Finset.card_singleton, mul_one]
            have hs_in_T : sStar ∈ TStar :=
              Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self _⟩
            rw [hcard3, Finset.card_erase_of_mem hs_in_T, hT_card] at hle
            omega
          refine ⟨hs_mem, ?_⟩
          ext s
          simp only [Finset.mem_inter, Finset.mem_singleton]
          constructor
          · rintro ⟨hsW, hsT⟩
            rcases huniv_part s with h1 | h2 | h3
            · exact absurd hsT (hdisj_T r₁ hsStar_not.1 h1eq s (Finset.mem_inter.mpr ⟨hsW, h1⟩))
            · exact absurd hsT (hdisj_T r₂ hsStar_not.2 h2eq s (Finset.mem_inter.mpr ⟨hsW, h2⟩))
            · exact h3
          · rintro rfl
            exact ⟨hs_mem, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self _⟩⟩
        -- For distinct u ≠ u' in univ.erase u₀, W u \ {s*} and W u' \ {s*} are disjoint of card 6
        -- inside univ \ {s*} (card 14)!
        let others : Finset (ZMod p)ˣ := Finset.univ.erase u₀
        have hothers_card : others.card = 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_units_zmod,
            totient_prime hp, hp5_eq]
        have hdisj_others :
          (others : Set (ZMod p)ˣ).PairwiseDisjoint (fun u => (W u).erase sStar) := by
          intro u hu u' hu' huu'
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro s hs1 hs2
          rw [Finset.mem_erase] at hs1 hs2
          obtain ⟨c, hc⟩ := hinter_col huu' (rw_u u) (rw_u u')
          have hu_ne : u ≠ u₀ := (Finset.mem_erase.mp hu).1
          have hu'_ne : u' ≠ u₀ := (Finset.mem_erase.mp hu').1
          have hsStar_in : sStar ∈ W u ∩ W u' :=
            Finset.mem_inter.mpr ⟨(hW_props u hu_ne).1, (hW_props u' hu'_ne).1⟩
          have hc_eq : sStar.2 = c :=
            Finset.mem_singleton.mp (Finset.mem_product.mp (hc hsStar_in)).2
          have hs_in_T : s ∈ TStar := by
            have := hc (Finset.mem_inter.mpr ⟨hs1.2, hs2.2⟩)
            rwa [← hc_eq] at this
          have hs_in_inter : s ∈ W u ∩ TStar := Finset.mem_inter.mpr ⟨hs1.2, hs_in_T⟩
          rw [(hW_props u hu_ne).2, Finset.mem_singleton] at hs_in_inter
          exact hs1.1 hs_in_inter
        have hbi_sub : others.biUnion (fun u => (W u).erase sStar) ⊆ Finset.univ.erase sStar := by
          intro s hs
          rw [Finset.mem_biUnion] at hs
          obtain ⟨u, _, hsu⟩ := hs
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hsu).1, Finset.mem_univ _⟩
        have hcard_bi : (others.biUnion (fun u => (W u).erase sStar)).card = 18 := by
          rw [Finset.card_biUnion hdisj_others]
          calc ∑ u ∈ others, ((W u).erase sStar).card
              = ∑ _u ∈ others, 6 := Finset.sum_congr rfl (fun u hu => by
                  have hu_ne : u ≠ u₀ := (Finset.mem_erase.mp hu).1
                  rw [Finset.card_erase_of_mem (hW_props u hu_ne).1, hrw_u u, hq7_eq])
            _ = others.card * 6 := by simp
            _ = 18 := by rw [hothers_card]
        have hle14 : 18 ≤ 14 := by
          calc 18 = (others.biUnion (fun u => (W u).erase sStar)).card := hcard_bi.symm
            _ ≤ (Finset.univ.erase sStar : Finset (ZMod 3 × ZMod p)).card :=
              Finset.card_le_card hbi_sub
            _ = 14 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                  Fintype.card_prod, ZMod.card, ZMod.card, hp5_eq]
        omega
      · -- SUBCASE II.2: Every u : (ZMod p)ˣ has a UNIQUE q-fibre V u! Handles ALL p ≥ 5 uniformly!
        push Not at hTwo
        choose rv hrv using hex_qfib
        let Rslice (r₃ : ZMod 3) : Finset (ZMod 3 × ZMod p) :=
          Finset.univ.filter (fun s => h₃ s + (b₀ : ZMod 3) * s.1 = r₃)
        -- For every u, Rslice (rv u).1 has card ≤ 3p - 4, and other Rslice r' have card ≤ p
        have hRslice_bounds : ∀ u : (ZMod p)ˣ,
            (Rslice (rv u).1).card ≤ 3 * p - 4 ∧
            ∀ r₃' : ZMod 3, r₃' ≠ (rv u).1 → (Rslice r₃').card ≤ p := by
          intro u
          have huniq_fib : ∀ r : ZMod 3 × ZMod p, r ≠ rv u → (fib u r).card ≤ 1 := by
            intro r hne_r
            rcases hfib_size u r with h0 | h1 | hq'
            · omega
            · omega
            · exact absurd hq' (hTwo u (rv u) r hne_r.symm (hrv u))
          constructor
          · have hpart : (Rslice (rv u).1).card =
                ∑ rₚ : ZMod p, (fib u ((rv u).1, rₚ)).card := by
              rw [Finset.card_eq_sum_card_fiberwise (f := fun s => hₚ s + (u : ZMod p) * s.2)
                (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
              refine Finset.sum_congr rfl (fun rₚ _ => ?_)
              congr 1; ext s; simp [Rslice, fib]
            rw [hpart, ← Finset.add_sum_erase _ _ (Finset.mem_univ (rv u).2)]
            have h1 : (fib u ((rv u).1, (rv u).2)).card = q := hrv u
            have h2 : ∑ rₚ ∈ Finset.univ.erase (rv u).2, (fib u ((rv u).1, rₚ)).card ≤ p - 1 := by
              calc ∑ rₚ ∈ Finset.univ.erase (rv u).2, (fib u ((rv u).1, rₚ)).card
                  ≤ ∑ _rₚ ∈ Finset.univ.erase (rv u).2, 1 := Finset.sum_le_sum (fun rₚ hrₚ =>
                      huniq_fib _ (fun heq => (Finset.mem_erase.mp hrₚ).1 (congr_arg Prod.snd heq)))
                _ = (Finset.univ.erase (rv u).2 : Finset (ZMod p)).card := by simp
                _ = p - 1 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
            omega
          · intro r₃' hr₃'
            have hpart : (Rslice r₃').card = ∑ rₚ : ZMod p, (fib u (r₃', rₚ)).card := by
              rw [Finset.card_eq_sum_card_fiberwise (f := fun s => hₚ s + (u : ZMod p) * s.2)
                (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
              refine Finset.sum_congr rfl (fun rₚ _ => ?_)
              congr 1; ext s; simp [Rslice, fib]
            rw [hpart]
            calc ∑ rₚ : ZMod p, (fib u (r₃', rₚ)).card
                ≤ ∑ _rₚ : ZMod p, 1 := Finset.sum_le_sum (fun rₚ _ =>
                    huniq_fib _ (fun heq => hr₃' (congr_arg Prod.fst heq)))
              _ = p := by simp [ZMod.card]
        -- Since |Rslice (rv u).1| ≥ q = 2p - 3 > p, all (rv u).1 equal rStar := (rv 1).1!
        set rStar := (rv 1).1
        have hV_sub_R : ∀ u : (ZMod p)ˣ, fib u (rv u) ⊆ Rslice rStar := by
          intro u
          have hr_eq : (rv u).1 = rStar := by
            by_contra hne_r
            have hge : q ≤ (Rslice (rv u).1).card := by
              rw [← hrv u]
              exact Finset.card_le_card (fun s hs =>
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2.1⟩)
            have hle := (hRslice_bounds 1).2 (rv u).1 hne_r
            omega
          intro s hs
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2.1.trans hr_eq⟩
        have hR_le : (Rslice rStar).card ≤ 3 * p - 4 := (hRslice_bounds 1).1
        -- Pick a 4-element subset T ⊆ (ZMod p)ˣ (since card = p - 1 ≥ 4)
        have hUcard : 4 ≤ (Finset.univ : Finset (ZMod p)ˣ).card := by
          rw [Finset.card_univ, card_units_zmod, totient_prime hp]; omega
        obtain ⟨T, _, hTcard⟩ := Finset.exists_subset_card_eq hUcard
        let deg (x : ZMod 3 × ZMod p) : ℕ := (T.filter (fun u => x ∈ fib u (rv u))).card
        -- Double counting: ∑_{x ∈ R} deg x = 4 * q
        have hsum_deg : ∑ x ∈ Rslice rStar, deg x = 4 * q := by
          have hswap : ∑ x ∈ Rslice rStar, (T.filter (fun u => x ∈ fib u (rv u))).card =
              ∑ u ∈ T, ((Rslice rStar).filter (fun x => x ∈ fib u (rv u))).card := by
            simp_rw [Finset.card_filter]
            exact Finset.sum_comm
          rw [show (∑ x ∈ Rslice rStar, deg x) = ∑ u ∈ T,
            ((Rslice rStar).filter (fun x => x ∈ fib u (rv u))).card from hswap]
          calc ∑ u ∈ T, ((Rslice rStar).filter (fun x => x ∈ fib u (rv u))).card
              = ∑ u ∈ T, (fib u (rv u)).card := Finset.sum_congr rfl (fun u _ => by
                  congr 1; ext x; simp only [Finset.mem_filter, and_iff_right_iff_imp]
                  exact fun hx => hV_sub_R u hx)
            _ = ∑ _u ∈ T, q := Finset.sum_congr rfl (fun u _ => hrv u)
            _ = 4 * q := by rw [Finset.sum_const, smul_eq_mul, hTcard]
        -- Double counting ordered pairs: ∑_{x ∈ R} deg x * (deg x - 1) = ∑_{u ∈ T} ∑_{v ∈ T.erase
        -- u} |V_u ∩ V_v| ≤ 36
        have hsum_pairs : ∑ x ∈ Rslice rStar, deg x * (deg x - 1) ≤ 36 := by
          have hpair_eq : ∀ x : ZMod 3 × ZMod p,
              deg x * (deg x - 1) =
                ∑ u ∈ T, ∑ v ∈ T.erase u, if x ∈ fib u (rv u) ∩ fib v (rv v) then 1 else 0 := by
            intro x
            set Sx := T.filter (fun u => x ∈ fib u (rv u))
            have h1 : ∑ u ∈ T, ∑ v ∈ T.erase u, (if x ∈ fib u (rv u) ∩ fib v (rv v) then 1 else 0) =
                ∑ u ∈ Sx, (Sx.erase u).card := by
              rw [← Finset.sum_subset (Finset.filter_subset (fun u => x ∈ fib u (rv u)) T)]
              · refine Finset.sum_congr rfl (fun u hu => ?_)
                have hxu : x ∈ fib u (rv u) := (Finset.mem_filter.mp hu).2
                have hfilt : (T.erase u).filter (fun v => x ∈ fib u (rv u) ∩ fib v (rv v)) =
                  Sx.erase u := by
                  ext v
                  simp only [Sx, Finset.mem_filter, Finset.mem_erase, Finset.mem_inter]
                  exact ⟨fun ⟨⟨hne, hvT⟩, _, hxv⟩ => ⟨hne, hvT, hxv⟩,
                         fun ⟨hne, hvT, hxv⟩ => ⟨⟨hne, hvT⟩, hxu, hxv⟩⟩
                rw [← hfilt, Finset.card_filter]
              · intro u huT huNot
                have hxu : x ∉ fib u (rv u) := fun hx => huNot (Finset.mem_filter.mpr ⟨huT, hx⟩)
                refine Finset.sum_eq_zero (fun v _ => ?_)
                rw [ite_eq_right (fun hm => hxu (Finset.mem_inter.mp hm).1)]
            rw [h1]
            calc deg x * (deg x - 1)
                = Sx.card * (Sx.card - 1) := rfl
              _ = ∑ _u ∈ Sx, (Sx.card - 1) := by rw [Finset.sum_const, smul_eq_mul]
              _ = ∑ u ∈ Sx, (Sx.erase u).card :=
                Finset.sum_congr rfl (fun u hu => (Finset.card_erase_of_mem hu).symm)
          calc ∑ x ∈ Rslice rStar, deg x * (deg x - 1)
              = ∑ x ∈ Rslice rStar, ∑ u ∈ T, ∑ v ∈ T.erase u,
                  if x ∈ fib u (rv u) ∩ fib v (rv v) then 1 else 0 :=
                Finset.sum_congr rfl (fun x _ => hpair_eq x)
            _ = ∑ u ∈ T, ∑ x ∈ Rslice rStar, ∑ v ∈ T.erase u,
                  if x ∈ fib u (rv u) ∩ fib v (rv v) then 1 else 0 := Finset.sum_comm
            _ = ∑ u ∈ T, ∑ v ∈ T.erase u,
                  ∑ x ∈ Rslice rStar, if x ∈ fib u (rv u) ∩ fib v (rv v) then 1 else 0 :=
                Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
            _ ≤ ∑ u ∈ T, ∑ v ∈ T.erase u, 3 := by
                refine Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v hv => ?_))
                rw [← Finset.card_filter]
                have hsub : (Rslice rStar).filter (fun x => x ∈ fib u (rv u) ∩ fib v (rv v)) ⊆
                    fib u (rv u) ∩ fib v (rv v) := fun x hx => (Finset.mem_filter.mp hx).2
                exact (Finset.card_le_card hsub).trans
                  (hinter_le3 (Finset.mem_erase.mp hv).1.symm (rv u) (rv v))
            _ = 36 := by
                have hinner : ∀ u ∈ T, ∑ _v ∈ T.erase u, 3 = 9 := by
                  intro u hu
                  rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hu, hTcard]
                rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hTcard]
        -- Combine with universal ℕ inequality 4 * deg x ≤ deg x * (deg x - 1) + 6
        have hlower : 4 * (∑ x ∈ Rslice rStar, deg x) ≤
            (∑ x ∈ Rslice rStar, deg x * (deg x - 1)) + 6 * (Rslice rStar).card := by
          calc 4 * (∑ x ∈ Rslice rStar, deg x)
              = ∑ x ∈ Rslice rStar, 4 * deg x := Finset.mul_sum _ _ _
            _ ≤ ∑ x ∈ Rslice rStar, (deg x * (deg x - 1) + 6) :=
                Finset.sum_le_sum (fun x _ => four_mul_le_mul_pred_add_six (deg x))
            _ = (∑ x ∈ Rslice rStar, deg x * (deg x - 1)) + ∑ _x ∈ Rslice rStar, 6 :=
                Finset.sum_add_distrib
            _ = (∑ x ∈ Rslice rStar, deg x * (deg x - 1)) + 6 * (Rslice rStar).card := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
        rw [hsum_deg] at hlower
        omega

/-! ## Theorem 4.5: Question 11.2 for ALL `n = 3 * p * q` (`3 < p < q` odd primes, `q ≥ 2 * p -
3`) -/

/-- Theorem 4.5 (Question 11.2 for ALL `n = 3 * p * q`, `3 < p < q` odd primes, `q ≥ 2 * p - 3`):
    Every non-extremal permutation `f` of `ZMod (3 * p * q)` satisfies
    `|D_{3pq}(f)| ≤ 2 * (p - 1) * (q - 2)` AND `(q - 1) * |D_{3pq}(f)| ≤ φ(3pq) * (q - 2)`. -/
theorem gap_bound_3pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : 3 < p) (hlt : p < q) (hqge : 2 * p - 3 ≤ q) :
    haveI : NeZero (3 * p * q) := ⟨mul_ne_zero (mul_ne_zero (by omega) hp.ne_zero) hq.ne_zero⟩
    (q - 1) ∣ totient (3 * p * q) ∧
    ∀ f : Equiv.Perm (ZMod (3 * p * q)),
      (GoodSlopes (3 * p * q) f).card ≠ totient (3 * p * q) →
      (GoodSlopes (3 * p * q) f).card ≤ 2 * (p - 1) * (q - 2) ∧
      (q - 1) * (GoodSlopes (3 * p * q) f).card ≤ totient (3 * p * q) * (q - 2) := by
  have : NeZero (3 * p * q) := ⟨mul_ne_zero (mul_ne_zero (by omega) hp.ne_zero) hq.ne_zero⟩
  have : NeZero (3 * p) := ⟨mul_ne_zero (by omega) hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have h3p : Nat.Prime 3 := by decide
  have hp5 : 5 ≤ p := by
    have h4 : p ≠ 4 := fun h => by rw [h] at hp; exact (by decide : ¬ Nat.Prime 4) hp
    omega
  have hcop3p : Nat.Coprime 3 p := (Nat.coprime_primes h3p hp).mpr (by omega)
  have hcop3pq : Nat.Coprime (3 * p) q :=
    Nat.Coprime.mul_left ((Nat.coprime_primes h3p hq).mpr (by omega))
      ((Nat.coprime_primes hp hq).mpr (by omega))
  have htot3p : totient (3 * p) = 2 * (p - 1) := by
    rw [totient_mul hcop3p, totient_prime h3p, totient_prime hp]
  have htot3pq : totient (3 * p * q) = 2 * (p - 1) * (q - 1) := by
    rw [totient_mul hcop3pq, htot3p, totient_prime hq]
  refine ⟨⟨2 * (p - 1), by rw [htot3pq, mul_comm]⟩, ?_⟩
  intro f hne
  have hle : (GoodSlopes (3 * p * q) f).card ≤ 2 * (p - 1) * (q - 2) := by
    by_contra hgt
    push Not at hgt
    have hgt' : totient (3 * p) * (q - 2) < (GoodSlopes (3 * p * q) f).card := by
      rwa [htot3p]
    obtain ⟨g₁, g₂, hMpos, hMle⟩ := crt_reduction_mq (by omega : 2 ≤ 3 * p) hq hcop3pq f hne hgt'
    rw [htot3p] at hMle
    have hMle' : (MissingUnits g₁ g₂).card ≤ 2 * p - 3 := by omega
    obtain ⟨hq_eq, α₁, α₂, B, hαne, hBcard, hM⟩ :=
      reduce_to_caseB_3pq hp hq hp5 hlt hqge g₁ g₂ hMpos hMle'
    exact elim_caseB_3pq hp hq hp5 hq_eq g₁ g₂ hαne hBcard hM
  refine ⟨hle, ?_⟩
  rw [htot3pq]
  have h1 : (q - 1) * (GoodSlopes (3 * p * q) f).card ≤ (q - 1) * (2 * (p - 1) * (q - 2)) :=
    Nat.mul_le_mul_left (q - 1) hle
  calc (q - 1) * (GoodSlopes (3 * p * q) f).card
      ≤ (q - 1) * (2 * (p - 1) * (q - 2)) := h1
    _ = 2 * (p - 1) * (q - 1) * (q - 2) := by ring

/-- Explicit Corollary: Question 11.2 for `n = 105 = 3 * 5 * 7` (`G(105) = 40`). -/
theorem gap_bound_105 (f : Equiv.Perm (ZMod 105))
    (hne : (GoodSlopes 105 f).card ≠ totient 105) :
    (GoodSlopes 105 f).card ≤ 40 := by
  have h :=
    (gap_bound_3pq (p := 5) (q := 7) (by decide) (by decide) (by omega) (by omega) (by
    omega)).2 f hne
  exact h.1

/-- Explicit Corollary: Question 11.2 for `n = 165 = 3 * 5 * 11` (`G(165) = 72`). -/
theorem gap_bound_165 (f : Equiv.Perm (ZMod 165))
    (hne : (GoodSlopes 165 f).card ≠ totient 165) :
    (GoodSlopes 165 f).card ≤ 72 := by
  have h :=
    (gap_bound_3pq (p := 5) (q := 11) (by decide) (by decide) (by omega) (by omega) (by
    omega)).2 f hne
  exact h.1

/-- Explicit Corollary: Question 11.2 for `n = 231 = 3 * 7 * 11` (`G(231) = 108`). -/
theorem gap_bound_231 (f : Equiv.Perm (ZMod 231))
    (hne : (GoodSlopes 231 f).card ≠ totient 231) :
    (GoodSlopes 231 f).card ≤ 108 := by
  have h :=
    (gap_bound_3pq (p := 7) (q := 11) (by decide) (by decide) (by omega) (by omega) (by
    omega)).2 f hne
  exact h.1

end BhuniaGoodSlopes

/-!
# Part V: Question 11.2 for ALL `n = 25 * q` (`q ≥ 7` prime)

Proves:
- Mod-`p` digit carry identity on `ZMod (p ^ 2)` using `splitPrimeSq`
- Lemma 5.1: Full-Coset Rigidity on `(ZMod (p ^ 2))²` (any prime `p`)
- Lemma 5.2: `(ZMod 25)²` Dichotomy via Explicit 3-Factor Dual Polynomial `W` (kernel `decide`)
- Lemma 5.3: Elimination of Type-II Columns for ALL `n = 25 * q` (`q ≥ 7` prime)
- Lemma 5.4: Case 3B Sum-of-Squares / Shift-Sum Elimination (all `q ≥ 11` & non-Case-3A `q = 7`)
- Lemma 5.5: Case 3A Elimination at `n = 175 = 25 * 7` via Sublemma 5.5a (141-node pure kernel
  `decide`
  on `F_7²` 3-avoided-directions) + global double-counting `25 ≥ 9*m + k ≥ 29`
- Theorem 5.6: Gap Bound for ALL `n = 25 * q` (`q ≥ 7` prime), plus explicit corollary for `n = 175`
-/

namespace BhuniaGoodSlopes

open Finset

/-! ## Mod-`p` Carry Machinery on `ZMod (p ^ 2)` -/

/-- Carry digit `q_r(s₀, y₀) = ⌊(y₀.val + r.val * s₀.val) / p⌋ mod p`. -/
def qCarry (p : ℕ) (r s₀ y₀ : ZMod p) : ZMod p :=
  (((y₀.val + r.val * s₀.val) / p : ℕ) : ZMod p)

/-- Unit in `ZMod (p ^ 2)` with low digit `r ∈ (ZMod p)ˣ` and high digit `j ∈ ZMod p`. -/
def cosetUnit {p : ℕ} (hp : p.Prime) (r : (ZMod p)ˣ) (j : ZMod p) : (ZMod (p ^ 2))ˣ :=
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have hcop : Nat.Coprime ((r : ZMod p).val + p * j.val) (p ^ 2) := by
    apply Nat.Coprime.pow_right 2
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hdvd
    have h1 : p ∣ (r : ZMod p).val := by
      have h2 : p ∣ p * j.val := dvd_mul_right p j.val
      exact (Nat.dvd_add_left h2).mp hdvd
    have h0 : (r : ZMod p) = 0 := by
      rw [← ZMod.natCast_zmod_val (r : ZMod p), ZMod.natCast_eq_zero_iff]
      exact h1
    exact r.ne_zero h0
  ZMod.unitOfCoprime ((r : ZMod p).val + p * j.val) hcop

lemma cosetUnit_val {p : ℕ} (hp : p.Prime) (r : (ZMod p)ˣ) (j : ZMod p) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    (cosetUnit hp r j : ZMod (p ^ 2)) = (splitPrimeSq p hp).symm ((r : ZMod p), j) := rfl

/-- Canonical equivalence `(ZMod (p ^ 2))ˣ ≃ (ZMod p)ˣ × ZMod p`. -/
def splitUnitPrimeSq {p : ℕ} (hp : p.Prime) : (ZMod (p ^ 2))ˣ ≃ (ZMod p)ˣ × ZMod p :=
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  haveI : Fact p.Prime := ⟨hp⟩
  { toFun := fun u =>
      (Units.mk0 (splitPrimeSq p hp (u : ZMod (p ^ 2))).1 (by
        intro h0
        have hg : Nat.gcd ((u : ZMod (p ^ 2)) - 0).val (p ^ 2) = 1 := by
          rw [sub_zero, ← Nat.coprime_iff_gcd_eq_one]
          exact ZMod.val_coe_unit_coprime u
        have hne := (gcd_sub_prime_sq_eq_one_iff hp (u : ZMod (p ^ 2)) 0).mp hg
        have hzero : (splitPrimeSq p hp (0 : ZMod (p ^ 2))).1 = 0 := by
          simp [splitPrimeSq]
        exact hne (h0.trans hzero.symm)),
       (splitPrimeSq p hp (u : ZMod (p ^ 2))).2)
    invFun := fun rj => cosetUnit hp rj.1 rj.2
    left_inv := fun u => by
      apply Units.ext
      dsimp only
      rw [cosetUnit_val]
      exact (splitPrimeSq p hp).symm_apply_apply (u : ZMod (p ^ 2))
    right_inv := fun ⟨r, j⟩ => by
      apply Prod.ext
      · apply Units.ext
        change (splitPrimeSq p hp (cosetUnit hp r j : ZMod (p ^ 2))).1 = (r : ZMod p)
        rw [cosetUnit_val, Equiv.apply_symm_apply]
      · dsimp only
        rw [cosetUnit_val, Equiv.apply_symm_apply] }

/-- Exact mod-`p` digit carry identity for `y + cosetUnit hp r j * s` in `ZMod (p ^ 2)`. -/
lemma splitPrimeSq_add_coset_mul {p : ℕ} (hp : p.Prime)
    (r : (ZMod p)ˣ) (j : ZMod p) (s y : ZMod (p ^ 2)) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    splitPrimeSq p hp (y + (cosetUnit hp r j : ZMod (p ^ 2)) * s) =
      ((splitPrimeSq p hp y).1 + (r : ZMod p) * (splitPrimeSq p hp s).1,
       (splitPrimeSq p hp y).2 + (r : ZMod p) * (splitPrimeSq p hp s).2 +
         qCarry p (r : ZMod p) (splitPrimeSq p hp s).1 (splitPrimeSq p hp y).1 +
         j * (splitPrimeSq p hp s).1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  set s₀ := (splitPrimeSq p hp s).1
  set S := (splitPrimeSq p hp s).2
  set y₀ := (splitPrimeSq p hp y).1
  set Y := (splitPrimeSq p hp y).2
  set r₀ : ZMod p := (r : ZMod p)
  set u₀ : ZMod p := y₀ + r₀ * s₀
  set h : ZMod p := Y + r₀ * S + qCarry p r₀ s₀ y₀ + j * s₀
  apply (splitPrimeSq p hp).symm.injective
  rw [Equiv.symm_apply_apply]
  have hs : s = ((s₀.val + p * S.val : ℕ) : ZMod (p ^ 2)) := by
    have := (splitPrimeSq p hp).symm_apply_apply s
    exact this.symm
  have hy : y = ((y₀.val + p * Y.val : ℕ) : ZMod (p ^ 2)) := by
    have := (splitPrimeSq p hp).symm_apply_apply y
    exact this.symm
  have hα : (cosetUnit hp r j : ZMod (p ^ 2)) = ((r₀.val + p * j.val : ℕ) : ZMod (p ^ 2)) := rfl
  have hrhs : (splitPrimeSq p hp).symm (u₀, h) = ((u₀.val + p * h.val : ℕ) : ZMod (p ^ 2)) := rfl
  rw [hs, hy, hα, hrhs]
  rw [← Nat.cast_mul, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff]
  have hu₀_val : u₀.val = (y₀.val + r₀.val * s₀.val) % p := by
    dsimp [u₀]
    have hcast : y₀ + r₀ * s₀ = ((y₀.val + r₀.val * s₀.val : ℕ) : ZMod p) := by
      push_cast; simp
    rw [hcast, ZMod.val_natCast]
  have hh_mod : h.val ≡ Y.val + r₀.val * S.val + (y₀.val + r₀.val * s₀.val) / p +
    j.val * s₀.val [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    rw [ZMod.natCast_zmod_val]
    dsimp [h, qCarry]
    push_cast
    simp
  have hph_mod : p * h.val ≡ p *
    (Y.val + r₀.val * S.val + (y₀.val + r₀.val * s₀.val) / p + j.val * s₀.val) [MOD p ^ 2] := by
    rw [sq, Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
    rw [Nat.ModEq] at hh_mod
    rw [hh_mod]
  have hsum_mod : u₀.val + p * h.val ≡
      (y₀.val + r₀.val * s₀.val) % p +
        p * (Y.val + r₀.val * S.val + (y₀.val + r₀.val * s₀.val) / p +
          j.val * s₀.val) [MOD p ^ 2] := by
    rw [hu₀_val]
    exact Nat.ModEq.add_left _ hph_mod
  have hdiv_add :
      (y₀.val + r₀.val * s₀.val) % p +
        p * (Y.val + r₀.val * S.val + (y₀.val + r₀.val * s₀.val) / p + j.val * s₀.val) =
      (y₀.val + r₀.val * s₀.val) + p * (Y.val + r₀.val * S.val + j.val * s₀.val) := by
    have hdm := Nat.mod_add_div (y₀.val + r₀.val * s₀.val) p
    linarith
  have hsq_mod :
      (y₀.val + p * Y.val) + (r₀.val + p * j.val) * (s₀.val + p * S.val) ≡
      (y₀.val + r₀.val * s₀.val) + p * (Y.val + r₀.val * S.val + j.val * s₀.val) [MOD p ^ 2] := by
    have hexp : (y₀.val + p * Y.val) + (r₀.val + p * j.val) * (s₀.val + p * S.val) =
        ((y₀.val + r₀.val * s₀.val) + p * (Y.val + r₀.val * S.val + j.val * s₀.val)) +
          p ^ 2 * (j.val * S.val) := by ring
    rw [hexp]
    exact Nat.ModEq.symm (by
      rw [Nat.ModEq]
      simp [Nat.add_mul_mod_self_left])
  rw [hdiv_add] at hsum_mod
  exact hsq_mod.trans hsum_mod.symm

/-! ## Lemma 5.1: Full-Coset Rigidity on `(ZMod (p ^ 2))²` -/

/-- Mod-`p` fibre `P_{r, u} = {(s, y) ∈ P | y₀ + r * s₀ = u}`. -/
def modPFibre {p : ℕ} (hp : p.Prime) (P : Finset (ZMod (p ^ 2) × ZMod (p ^ 2)))
    (r : (ZMod p)ˣ) (u : ZMod p) : Finset (ZMod (p ^ 2) × ZMod (p ^ 2)) :=
  P.filter (fun sy => (splitPrimeSq p hp sy.2).1 + (r : ZMod p) * (splitPrimeSq p hp sy.1).1 = u)

/-- Projected mod-`p` fibre `Q_{r, u} ⊆ (ZMod p)²` via `(s, y) ↦ (s₀, Y + r * S + q_r(s₀, y₀))`. -/
def modPProj {p : ℕ} (hp : p.Prime) (P : Finset (ZMod (p ^ 2) × ZMod (p ^ 2)))
    (r : (ZMod p)ˣ) (u : ZMod p) : Finset (ZMod p × ZMod p) :=
  haveI : NeZero p := ⟨hp.ne_zero⟩
  (modPFibre hp P r u).image (fun sy =>
    ((splitPrimeSq p hp sy.1).1,
     (splitPrimeSq p hp sy.2).2 + (r : ZMod p) * (splitPrimeSq p hp sy.1).2 +
       qCarry p (r : ZMod p) (splitPrimeSq p hp sy.1).1 (splitPrimeSq p hp sy.2).1))

/-- Multiplicity `m(s₀, y₀)` of `(s₀, y₀) ∈ (ZMod p)²` under `P ↦ P mod p`. -/
def modPMult {p : ℕ} (hp : p.Prime) (P : Finset (ZMod (p ^ 2) × ZMod (p ^ 2)))
    (pt : ZMod p × ZMod p) : ℕ :=
  (P.filter (fun sy => ((splitPrimeSq p hp sy.1).1, (splitPrimeSq p hp sy.2).1) = pt)).card

/-- Coset missing set `K_r = {j ∈ ZMod p | cosetUnit hp r j ∉ GoodUnitsOfSet P}`. -/
noncomputable def cosetMissing {p : ℕ} (hp : p.Prime) (P : Finset (ZMod (p ^ 2) × ZMod (p ^ 2)))
    (r : (ZMod p)ˣ) : Finset (ZMod p) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  classical
  exact Finset.univ.filter (fun j : ZMod p => cosetUnit hp r j ∉ GoodUnitsOfSet P)


end BhuniaGoodSlopes

end

end Papers.bhunia_good_slopes
