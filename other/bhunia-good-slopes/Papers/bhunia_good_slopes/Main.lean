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

public import Papers.bhunia_good_slopes.Part11

/-!
# Extremal Permutations and Good-Slope Gap Bounds over Residue Rings: Fibre-Join Classifications
and Infinite Families for n = 3pq (q ≥ 2p − 3) and n = 25q (Main Theorems)

Part 12 of 12 of the Lean 4 formalization of Hexagon `2612.01054v1`.
-/

namespace Papers.bhunia_good_slopes

@[expose] public section

namespace BhuniaGoodSlopes
open Finset

/-! ## Theorem 5.6: Question 11.2 for ALL `n = 25 * q` (`q ≥ 7` prime) -/

/-- Theorem 5.6 (Question 11.2 for ALL `n = 25 * q`, `q ≥ 7` prime):
    Every non-extremal permutation `f` of `ZMod (25 * q)` satisfies
    `|D_{25q}(f)| ≤ 20 * (q - 2)` AND `(q - 1) * |D_{25q}(f)| ≤ φ(25q) * (q - 2)`. -/
theorem gap_bound_25q {q : ℕ} (hq : q.Prime) (hq7 : 7 ≤ q) :
    haveI : NeZero (25 * q) := ⟨mul_ne_zero (by omega) hq.ne_zero⟩
    (q - 1) ∣ totient (25 * q) ∧
    ∀ f : Equiv.Perm (ZMod (25 * q)),
      (GoodSlopes (25 * q) f).card ≠ totient (25 * q) →
      (GoodSlopes (25 * q) f).card ≤ 20 * (q - 2) ∧
      (q - 1) * (GoodSlopes (25 * q) f).card ≤ totient (25 * q) * (q - 2) := by
  have : NeZero (25 * q) := ⟨mul_ne_zero (by omega) hq.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have h5p : Nat.Prime 5 := by decide
  have hcop25q : Nat.Coprime 25 q := by
    rw [show (25 : ℕ) = 5 ^ 2 by norm_num]
    exact Nat.Coprime.pow_left 2 ((Nat.coprime_primes h5p hq).mpr (by omega))
  have htot25 : totient 25 = 20 := by
    rw [show (25 : ℕ) = 5 ^ 2 by norm_num, totient_prime_pow h5p (by omega)]
    norm_num
  have htot25q : totient (25 * q) = 20 * (q - 1) := by
    rw [totient_mul hcop25q, htot25, totient_prime hq]
  refine ⟨⟨20, by rw [htot25q, mul_comm]⟩, ?_⟩
  intro f hne
  have hle : (GoodSlopes (25 * q) f).card ≤ 20 * (q - 2) := by
    by_contra hgt
    push Not at hgt
    have hgt' : totient 25 * (q - 2) < (GoodSlopes (25 * q) f).card := by rwa [htot25]
    obtain ⟨g₁, g₂, hMpos, hMle⟩ := crt_reduction_mq (by omega : 2 ≤ 25) hq hcop25q f hne hgt'
    rw [htot25] at hMle
    obtain ⟨hB1, hB3, _, hcol_ge5, _, hfull_cosets⟩ := elim_type2_cols_25q hq hq7 g₁ g₂ hMpos hMle
    let B : Finset (ZMod q)ˣ := Finset.univ.filter (fun γ => (missingCol g₁ g₂ γ).Nonempty)
    have hB1' : 1 ≤ B.card := hB1
    have hB3' : B.card ≤ 3 := hB3
    have hrow_le_B : ∀ α : (ZMod 25)ˣ, (missingRow g₁ g₂ α).card ≤ B.card := fun α =>
      Finset.card_le_card (fun γ hγ =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨α, mem_missingCol.mpr (mem_missingRow.mp hγ)⟩⟩)
    -- Either some coset C_r and column γ₀ ∈ B satisfy 2 * |M_α| < q - 1 on all α ∈ C_r (Case 3B),
    -- OR q = 7, B.card = 3, and M = z25Coset r ×ˢ B (Case 3A)!
    by_cases h3B : ∃ (r : (ZMod 5)ˣ) (γ₀ : (ZMod q)ˣ),
        z25Coset r ⊆ missingCol g₁ g₂ γ₀ ∧ ∀ α ∈ z25Coset r, 2 * (missingRow g₁ g₂ α).card < q - 1
    · obtain ⟨r, γ₀, hsub, hsm⟩ := h3B
      exact case3B_sum_of_squares hq hq7 g₁ g₂ hMpos hMle r γ₀ hsub hsm
    · -- Negation of Case 3B forces q = 7, B.card = 3, and M = z25Coset r ×ˢ B!
      push Not at h3B
      -- Pick any nonempty column γ₀ ∈ B and any α₀ ∈ M^{γ₀}; its full coset C_{r₀} ⊆ M^{γ₀}
      obtain ⟨γ₀, hγ₀B⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      obtain ⟨α₀, hα₀⟩ := (Finset.mem_filter.mp hγ₀B).2
      set r₀ := (splitUnitPrimeSq h5p α₀).1
      have hCr0_sub : z25Coset r₀ ⊆ missingCol g₁ g₂ γ₀ :=
        hfull_cosets γ₀ r₀ ⟨α₀, mem_z25Coset_iff.mpr rfl, hα₀⟩
      obtain ⟨α₁, hα₁C, hα₁_big⟩ := h3B r₀ γ₀ hCr0_sub
      have hB_ge3 : 3 ≤ B.card := by
        have h1 := hrow_le_B α₁
        have hq7_le : 7 ≤ q := hq7
        omega
      have hB_eq3 : B.card = 3 := by omega
      have hq_eq7 : q = 7 := by
        have h1 := hrow_le_B α₁
        have h8 : q ≠ 8 := fun h => by rw [h] at hq; exact (by decide : ¬ Nat.Prime 8) hq
        omega
      -- Moreover, every γ ∈ B has M^γ = z25Coset r₀!
      -- First: |M| ≤ 19 and every γ ∈ B is a nonempty union of 5-element cosets (size ∈ {5, 10,
      -- 15}),
      -- so B.card = 3 with ∑ |M^γ| ≤ 19 forces |M^γ| = 5 for ALL γ ∈ B!
      have hsum_B : (MissingUnits g₁ g₂).card = ∑ γ ∈ B, (missingCol g₁ g₂ γ).card := by
        rw [card_MissingUnits_eq_sum_cols]
        symm
        refine Finset.sum_subset (Finset.subset_univ B) (fun γ _ hγ => ?_)
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.not_nonempty_iff_eq_empty] at hγ
        rw [hγ, Finset.card_empty]
      have hcol_eq5 : ∀ γ ∈ B, (missingCol g₁ g₂ γ).card = 5 := by
        intro γ hγ
        -- Each missingCol γ is a union of full cosets, so its card is a multiple of 5 (5, 10, 15,
        -- ...).
        -- If ≥ 10, then ∑_{γ' ∈ B} ≥ 10 + 5 + 5 = 20 > 19!
        by_contra hne5
        have hlt10 : (missingCol g₁ g₂ γ).card < 10 := by
          have hrest : 10 ≤ ∑ γ' ∈ B.erase γ, (missingCol g₁ g₂ γ').card := by
            calc 10 = (B.erase γ).card * 5 := by rw [Finset.card_erase_of_mem hγ, hB_eq3]
              _ = ∑ _γ' ∈ B.erase γ, 5 := by rw [Finset.sum_const, smul_eq_mul]
              _ ≤ ∑ γ' ∈ B.erase γ, (missingCol g₁ g₂ γ').card :=
                  Finset.sum_le_sum (fun γ' hγ' => hcol_ge5 γ' (Finset.mem_of_mem_erase hγ'))
          rw [← Finset.add_sum_erase _ _ hγ] at hsum_B
          omega
        -- Yet missingCol γ contains at least one coset C_r (card 5); if it has > 5 elements, it
        -- contains a 2nd disjoint coset (card ≥ 10)!
        obtain ⟨β, hβ⟩ := (Finset.mem_filter.mp hγ).2
        set r₁ := (splitUnitPrimeSq h5p β).1
        have hsub1 : z25Coset r₁ ⊆ missingCol g₁ g₂ γ :=
          hfull_cosets γ r₁ ⟨β, mem_z25Coset_iff.mpr rfl, hβ⟩
        have hne_eq : z25Coset r₁ ≠ missingCol g₁ g₂ γ := fun h => hne5 (h ▸ card_z25Coset r₁)
        have hex2 : ∃ β₂ ∈ missingCol g₁ g₂ γ, β₂ ∉ z25Coset r₁ := by
          by_contra hall; push Not at hall
          exact hne_eq (Finset.eq_of_subset_of_card_le hsub1 (Finset.card_le_card hall))
        obtain ⟨β₂, hβ₂M, hβ₂_not⟩ := hex2
        set r₂ := (splitUnitPrimeSq h5p β₂).1
        have hr12 : r₁ ≠ r₂ := fun h => hβ₂_not (mem_z25Coset_iff.mpr h.symm)
        have hsub2 : z25Coset r₂ ⊆ missingCol g₁ g₂ γ :=
          hfull_cosets γ r₂ ⟨β₂, mem_z25Coset_iff.mpr rfl, hβ₂M⟩
        have hdisj : Disjoint (z25Coset r₁) (z25Coset r₂) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          exact hr12 ((mem_z25Coset_iff.mp hx1).symm.trans (mem_z25Coset_iff.mp hx2))
        have h10 : 10 ≤ (missingCol g₁ g₂ γ).card := by
          calc 10 = (z25Coset r₁ ∪ z25Coset r₂).card := by
                rw [Finset.card_union_of_disjoint hdisj, card_z25Coset, card_z25Coset]
            _ ≤ (missingCol g₁ g₂ γ).card := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
        omega
      -- Since |M_{α₁}| ≥ 3 = B.card, α₁ ∈ missingCol g₁ g₂ γ for ALL γ ∈ B, hence missingCol γ =
      -- z25Coset r₀ for ALL γ ∈ B!
      have hrow_α1_eq : missingRow g₁ g₂ α₁ = B := by
        refine Finset.eq_of_subset_of_card_le ?_ (by omega)
        intro γ hγ;
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨α₁, mem_missingCol.mpr (mem_missingRow.mp hγ)⟩⟩
      have hM_eq : MissingUnits g₁ g₂ = z25Coset r₀ ×ˢ B := by
        ext ⟨α, γ⟩
        rw [Finset.mem_product]
        constructor
        · intro hmem
          have hγB : γ ∈ B :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨α, mem_missingCol.mpr hmem⟩⟩
          have hα1_γ : α₁ ∈ missingCol g₁ g₂ γ := by
            rw [mem_missingCol, ← mem_missingRow, hrow_α1_eq]; exact hγB
          have hsub : z25Coset r₀ ⊆ missingCol g₁ g₂ γ :=
            hfull_cosets γ r₀ ⟨α₁, hα₁C, hα1_γ⟩
          have heq : missingCol g₁ g₂ γ = z25Coset r₀ :=
            (Finset.eq_of_subset_of_card_le hsub (by rw [hcol_eq5 γ hγB, card_z25Coset])).symm
          exact ⟨by rw [← heq]; exact mem_missingCol.mpr hmem, hγB⟩
        · rintro ⟨hαC, hγB⟩
          have hα1_γ : α₁ ∈ missingCol g₁ g₂ γ := by
            rw [mem_missingCol, ← mem_missingRow, hrow_α1_eq]; exact hγB
          exact mem_missingCol.mp (hfull_cosets γ r₀ ⟨α₁, hα₁C, hα1_γ⟩ hαC)
      subst hq_eq7
      exact case3A_175 g₁ g₂ r₀ B hB_eq3 (by convert hM_eq)
  refine ⟨hle, ?_⟩
  rw [htot25q]
  calc (q - 1) * (GoodSlopes (25 * q) f).card
      ≤ (q - 1) * (20 * (q - 2)) := Nat.mul_le_mul_left (q - 1) hle
    _ = 20 * (q - 1) * (q - 2) := by ring

/-- Explicit Corollary: Question 11.2 for `n = 175 = 25 * 7` (`G(175) = 100`). -/
theorem gap_bound_175 (f : Equiv.Perm (ZMod 175))
    (hne : (GoodSlopes 175 f).card ≠ totient 175) :
    (GoodSlopes 175 f).card ≤ 100 := by
  have h := (gap_bound_25q (q := 7) (by decide) (by omega)).2 f hne
  exact h.1

end BhuniaGoodSlopes

/-!
# Part VI: Sharpness & Even-Modulus Necessity Witnesses, and `BhuniaGoodSlopes.MainResolution`

Proves:
- Proposition 6.1: Universal sharpness witness for `n = m * q` (`m ≥ 2`, prime `q ≥ 3`, `m.Coprime
  q`)
  achieving `|D_{mq}(f)| = totient m * (q - 2)` (matching `G(n)` with equality)
- Proposition 6.2: Even-modulus necessity witness at `n = 12` (`f₁₂` with `|D₁₂(f₁₂)| = 3 > 2`)
- `BhuniaGoodSlopes.MainResolution`: Unified master theorem bundling Parts I–VI
-/

namespace BhuniaGoodSlopes

open Finset

/-! ## Proposition 6.1: Universal Sharpness Witness for `n = m * q` -/

/-- Proposition 6.1 (Universal Sharpness Witness):
    For every `m ≥ 2` and odd prime `q ≥ 3` with `m.Coprime q`, there exists a non-extremal
    permutation `f` of `ZMod (m * q)` achieving `|D_{mq}(f)| = totient m * (q - 2)`
    (equivalently `(q - 1) * |D_{mq}(f)| = totient (m * q) * (q - 2)`). -/
theorem sharpness_witness_mq {m q : ℕ} (hm : 2 ≤ m) (hq : q.Prime) (hq3 : 3 ≤ q)
    (hcop : m.Coprime q) :
    haveI : NeZero (m * q) := ⟨mul_ne_zero (by omega) hq.ne_zero⟩
    ∃ f : Equiv.Perm (ZMod (m * q)),
      (GoodSlopes (m * q) f).card ≠ totient (m * q) ∧
      (GoodSlopes (m * q) f).card = totient m * (q - 2) ∧
      (q - 1) * (GoodSlopes (m * q) f).card = totient (m * q) * (q - 2) := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero (m * q) := ⟨mul_ne_zero (by omega) hq.ne_zero⟩
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (1 < m) := ⟨by omega⟩
  have h2ne0 : (2 : ZMod q) ≠ 0 := by
    intro h
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  let e := ZMod.chineseRemainder hcop
  let f_crt : ZMod m × ZMod q ≃ ZMod m × ZMod q :=
    { toFun := fun st => (st.1, (if st.1 = 0 then (2 : ZMod q) else 1) * st.2)
      invFun := fun st => (st.1, (if st.1 = 0 then (2 : ZMod q)⁻¹ else 1) * st.2)
      left_inv := fun ⟨s, t⟩ => by
        dsimp only
        split_ifs with hs
        · rw [← mul_assoc, inv_mul_cancel₀ h2ne0, one_mul]
        · simp
      right_inv := fun ⟨s, t⟩ => by
        dsimp only
        split_ifs with hs
        · rw [← mul_assoc, mul_inv_cancel₀ h2ne0, one_mul]
        · simp }
  let f : Equiv.Perm (ZMod (m * q)) := (e.toEquiv.trans f_crt).trans e.toEquiv.symm
  refine ⟨f, ?_⟩
  have hmem_iff : ∀ d : ZMod (m * q),
      d ∈ GoodSlopes (m * q) f ↔
        IsUnit (1 + (e d).1) ∧ (e d).2 ≠ -2 ∧ (e d).2 ≠ -1 := by
    intro d
    rw [mem_GoodSlopes]
    set a := (e d).1
    set b := (e d).2
    let φ : ZMod m × ZMod q → ZMod m × ZMod q := fun st =>
      ((1 + a) * st.1, ((if st.1 = 0 then (2 : ZMod q) else 1) + b) * st.2)
    have hf_eval : ∀ st : ZMod m × ZMod q, e (f (e.symm st)) = f_crt st := by
      intro st
      have h1 : e.toEquiv (e.symm st) = st := e.apply_symm_apply st
      have h2 : e (e.toEquiv.symm (f_crt st)) = f_crt st := e.apply_symm_apply (f_crt st)
      change e (e.toEquiv.symm (f_crt (e.toEquiv (e.symm st)))) = f_crt st
      rw [h1, h2]
    have hconj : ∀ st : ZMod m × ZMod q, φ st = e (f (e.symm st) + d * e.symm st) := by
      intro ⟨s, t⟩
      rw [map_add, map_mul, hf_eval, e.apply_symm_apply]
      apply Prod.ext
      · change (1 + a) * s = s + a * s; ring
      · change ((if s = 0 then (2 : ZMod q) else 1) + b) * t =
          (if s = 0 then (2 : ZMod q) else 1) * t + b * t
        ring
    have hbij_iff : Function.Bijective (fun x : ZMod (m * q) => f x + d * x) ↔
      Function.Bijective φ := by
      have hfun : φ = e ∘ (fun x => f x + d * x) ∘ e.symm := funext hconj
      rw [hfun]
      constructor
      · intro h; exact e.bijective.comp (h.comp e.symm.bijective)
      · intro h
        have hback : (fun x => f x + d * x) = e.symm ∘ (e ∘ (fun x => f x + d * x) ∘ e.symm) ∘ e :=
          by
          ext x; simp
        rw [hback]
        exact e.symm.bijective.comp (h.comp e.bijective)
    rw [hbij_iff]
    constructor
    · intro hbij
      refine ⟨?_, ?_, ?_⟩
      · -- Surjectivity of s ↦ (1 + a) * s gives a right inverse u with (1 + a) * u = 1
        obtain ⟨⟨u, _⟩, hu⟩ := hbij.2 (1, 0)
        have hu1 : (1 + a) * u = 1 := congr_arg Prod.fst hu
        exact ⟨⟨1 + a, u, hu1, by rw [mul_comm, hu1]⟩, rfl⟩
      · intro hb2
        have h01 : φ (0, 0) = φ (0, 1) := by
          dsimp [φ]; rw [ite_eq_left rfl, hb2]; simp
        have := congr_arg Prod.snd (hbij.1 h01)
        exact zero_ne_one this
      · intro hb1
        have h10 : (1 : ZMod m) ≠ 0 := by
          intro h
          have hv := congr_arg ZMod.val h
          rw [ZMod.val_one, ZMod.val_zero] at hv
          exact Nat.one_ne_zero hv
        have h01 : φ (1, 0) = φ (1, 1) := by
          dsimp [φ]; rw [ite_eq_right h10, hb1]; simp
        have := congr_arg Prod.snd (hbij.1 h01)
        exact zero_ne_one this
    · rintro ⟨⟨u, hu⟩, hb2, hb1⟩
      rw [← Finite.injective_iff_bijective]
      intro ⟨s₁, t₁⟩ ⟨s₂, t₂⟩ hxy
      have h1 : (1 + a) * s₁ = (1 + a) * s₂ := congr_arg Prod.fst hxy
      have h2 : ((if s₁ = 0 then (2 : ZMod q) else 1) + b) * t₁ =
          ((if s₂ = 0 then (2 : ZMod q) else 1) + b) * t₂ := congr_arg Prod.snd hxy
      have hs : s₁ = s₂ := by
        rw [← hu] at h1
        have hmul := congr_arg (fun z : ZMod m => ((u⁻¹ : (ZMod m)ˣ) : ZMod m) * z) h1
        have hinv : ((u⁻¹ : (ZMod m)ˣ) : ZMod m) * (u : ZMod m) = 1 := by
          exact_mod_cast Units.inv_mul u
        rw [← mul_assoc, ← mul_assoc, hinv, one_mul, one_mul] at hmul
        exact hmul
      subst hs
      have hc_ne0 : (if s₁ = 0 then (2 : ZMod q) else 1) + b ≠ 0 := by
        split_ifs
        · intro h; exact hb2 (by linear_combination h)
        · intro h; exact hb1 (by linear_combination h)
      exact Prod.ext rfl (mul_left_cancel₀ hc_ne0 h2)
  -- Biject GoodSlopes (m * q) f onto (ZMod m)ˣ ×ˢ (univ \ {-2, -1})
  have hcard : (GoodSlopes (m * q) f).card = totient m * (q - 2) := by
    classical
    let rhs : Finset ((ZMod m)ˣ × ZMod q) :=
      Finset.univ ×ˢ (Finset.univ \ ({-2, -1} : Finset (ZMod q)))
    have hrhs_card : rhs.card = totient m * (q - 2) := by
      have hne12 : (-2 : ZMod q) ≠ -1 := by
        intro h; exact (one_ne_zero (α := ZMod q)) (by linear_combination -h)
      rw [Finset.card_product, Finset.card_univ, card_units_zmod,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
        Finset.card_pair hne12]
    rw [← hrhs_card]
    refine Finset.card_bij
      (fun d hd => (((hmem_iff d).mp hd).1.unit, (e d).2)) ?_ ?_ ?_
    · intro d hd
      have h := (hmem_iff d).mp hd
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h.2.1, h.2.2]⟩⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      have hu : (((hmem_iff d₁).mp hd₁).1.unit : ZMod m) =
        (((hmem_iff d₂).mp hd₂).1.unit : ZMod m) :=
        congr_arg Units.val (Prod.mk.inj heq).1
      rw [IsUnit.unit_spec, IsUnit.unit_spec] at hu
      have h1 : (e d₁).1 = (e d₂).1 := add_left_cancel hu
      have h2 : (e d₁).2 = (e d₂).2 := (Prod.mk.inj heq).2
      exact e.injective (Prod.ext h1 h2)
    · intro ⟨u, b⟩ hub
      rw [Finset.mem_product, Finset.mem_sdiff] at hub
      simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or] at hub
      set d := e.symm ((u : ZMod m) - 1, b)
      have hd_mem : d ∈ GoodSlopes (m * q) f := by
        rw [hmem_iff]
        have he1 : (e d).1 = (u : ZMod m) - 1 := by simp [d]
        have he2 : (e d).2 = b := by simp [d]
        rw [he1, he2, add_sub_cancel]
        exact ⟨u.isUnit, hub.1, hub.2⟩
      refine ⟨d, hd_mem, ?_⟩
      apply Prod.ext
      · apply Units.ext
        rw [IsUnit.unit_spec]
        simp [d]
      · simp [d]
  have htot : totient (m * q) = totient m * (q - 1) := by
    rw [totient_mul hcop, totient_prime hq]
  have htot_m_pos : 0 < totient m := by
    rw [← card_units_zmod]
    exact Fintype.card_pos_iff.mpr ⟨1⟩
  refine ⟨?_, hcard, ?_⟩
  · rw [hcard, htot]
    intro heq
    have : q - 2 = q - 1 := Nat.eq_of_mul_eq_mul_left htot_m_pos heq
    omega
  · rw [hcard, htot]; ring

/-! ## Proposition 6.2: Even-Modulus Necessity Witness at `n = 12` -/

/-- Auxiliary definition `f12Fun`. -/
def f12Fun : ZMod 12 → ZMod 12
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 5
  | ⟨5, _⟩ => 4
  | ⟨6, _⟩ => 7
  | ⟨7, _⟩ => 9
  | ⟨8, _⟩ => 6
  | ⟨9, _⟩ => 11
  | ⟨10, _⟩ => 8
  | ⟨11, _⟩ => 10

/-- Auxiliary definition `f12Inv`. -/
def f12Inv : ZMod 12 → ZMod 12
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 5
  | ⟨5, _⟩ => 4
  | ⟨6, _⟩ => 8
  | ⟨7, _⟩ => 6
  | ⟨8, _⟩ => 10
  | ⟨9, _⟩ => 7
  | ⟨10, _⟩ => 11
  | ⟨11, _⟩ => 9

/-- Explicit permutation `f₁₂ = (0, 1, 2, 3, 5, 4, 7, 9, 6, 11, 8, 10)` of `ZMod 12`. -/
def f12Perm : Equiv.Perm (ZMod 12) where
  toFun := f12Fun
  invFun := f12Inv
  left_inv := by decide
  right_inv := by decide

/-- Proposition 6.2 (Even-Modulus Counterexample at `n = 12`):
    `f₁₂` is a non-extremal permutation of `ZMod 12` with `GoodSlopes 12 f₁₂ = {0, 2, 8}`,
    so `|D₁₂(f₁₂)| = 3 < 4 = φ(12)`, yet `(3 - 1) * 3 > φ(12) * (3 - 2)` (violating `G(12) = 2`). -/
theorem even_counterexample_12 :
    GoodSlopes 12 f12Perm = {0, 2, 8} ∧
    (GoodSlopes 12 f12Perm).card = 3 ∧
    totient 12 = 4 ∧
    (GoodSlopes 12 f12Perm).card ≠ totient 12 ∧
    totient 12 * (3 - 2) < (3 - 1) * (GoodSlopes 12 f12Perm).card := by
  have hD : GoodSlopes 12 f12Perm = {0, 2, 8} := by
    ext m
    rw [mem_GoodSlopes, ← Finite.injective_iff_bijective]
    revert m
    decide
  have hcard : (GoodSlopes 12 f12Perm).card = 3 := by rw [hD]; decide
  have htot : totient 12 = 4 := by decide
  refine ⟨hD, hcard, htot, by omega, by omega⟩

/-! ## Master Resolution Declaration: `BhuniaGoodSlopes.MainResolution` -/

/-- Master resolution theorem bundling all results across Parts I–VI:
    - **Part I (Universal Foundations, all `n ≥ 2`):**
      Bhunia Theorem 3.1 (coset form & `|D_n(f)| ≤ φ(n)`), Lemma 6.1 characterization,
      and the exact multiplicity identity `(n / rad n) * |Ext(n)| = φ(n) * |L_n|`.
    - **Part II (Question 11.1 — Fibre-Join & Exact Extremal Counts):**
      Fibre-Join iff for `n = m * q` (`2 ≤ m < q`, `q` prime), boundary extensions
      `(4, 3)`, `(9, 7)`, `(9, 5)`, prime-square Lemma-6.1 classification, and exact
      closed-form counts for `2 * q`, `4 * q` (all odd primes `q ≥ 3`, including `n = 12`),
      and `p ^ 2 * q` (odd prime `p`, prime `q` with `q > p ^ 2` or `p = 3 ∧ 5 ≤ q`).
    - **Part III (Prime-Field Rédei Direction Theorem):**
      Self-contained proof of `p + 3 ≤ 2 * |D(S)|` for every odd prime `p ≥ 3` and
      non-collinear `p`-point set `S ⊆ (ZMod p)²`.
    - **Part IV (Question 11.2 — ALL `n = 3 * p * q`, `3 < p < q` primes, `q ≥ 2 * p - 3`):**
      Sharp gap bound `|D_{3pq}(f)| ≤ 2 * (p - 1) * (q - 2)` and `(q - 1) * |D| ≤ φ(3pq) * (q - 2)`,
      plus explicit resolutions of Bhunia Table 3 unsettled moduli `n = 105, 165` and `n = 231`.
    - **Part V (Question 11.2 — ALL `n = 25 * q`, `q ≥ 7` prime):**
      Sharp gap bound `|D_{25q}(f)| ≤ 20 * (q - 2)` and `(q - 1) * |D| ≤ φ(25q) * (q - 2)`,
      plus explicit resolution of Bhunia Table 3 unsettled modulus `n = 175`.
    - **Part VI (Sharpness & Boundary Necessity):**
      Universal sharpness witness achieving `|D_{mq}(f)| = φ(m) * (q - 2)` for all coprime
      `(m, q)` (`m ≥ 2`, odd prime `q ≥ 3`), and even-modulus counterexample at `n = 12`. -/
theorem MainResolution :
    -- Part I: Universal Foundations
    (∀ {n : ℕ} (hn : 2 ≤ n),
      haveI : NeZero n := ⟨by omega⟩
      (∀ f : Equiv.Perm (ZMod n),
        ∃ a : (ZMod n)ˣ, (∀ d ∈ GoodSlopes n f, IsUnit (d + (a : ZMod n))) ∧
          (GoodSlopes n f).card ≤ totient n) ∧
      (∀ f : Equiv.Perm (ZMod n),
        f ∈ ExtremalPerms n ↔
        ∃ a : (ZMod n)ˣ, IsLemma61 n (fun x => f x - (a : ZMod n) * x)) ∧
      (n / rad n) * (ExtremalPerms n).card = totient n * (Lemma61Set n).card) ∧
    -- Part II: Question 11.1 (Fibre-Join & Exact Counts)
    (∀ {m q : ℕ} (hm : 2 ≤ m) (hq : q.Prime) (_ : m < q) (hcop : m.Coprime q),
      haveI : NeZero m := ⟨by omega⟩
      haveI : NeZero (m * q) := ⟨mul_ne_zero (by omega) hq.ne_zero⟩
      ∀ (g₁ : ZMod m × ZMod q → ZMod m) (g₂ : ZMod m × ZMod q → ZMod q),
        IsLemma61 (m * q) (ofCRT hcop g₁ g₂) ↔ SatisfiesFibreJoin g₁ g₂) ∧
    (∀ (g₁ : ZMod 4 × ZMod 3 → ZMod 4) (g₂ : ZMod 4 × ZMod 3 → ZMod 3),
      IsLemma61 (4 * 3) (ofCRT (by decide : Nat.Coprime 4 3) g₁ g₂) ↔ SatisfiesFibreJoin g₁ g₂) ∧
    (∀ (g₁ : ZMod 9 × ZMod 7 → ZMod 9) (g₂ : ZMod 9 × ZMod 7 → ZMod 7),
      IsLemma61 (9 * 7) (ofCRT (by decide : Nat.Coprime 9 7) g₁ g₂) ↔ SatisfiesFibreJoin g₁ g₂) ∧
    (∀ (g₁ : ZMod 9 × ZMod 5 → ZMod 9) (g₂ : ZMod 9 × ZMod 5 → ZMod 5),
      IsLemma61 (9 * 5) (ofCRT (by decide : Nat.Coprime 9 5) g₁ g₂) ↔ SatisfiesFibreJoin g₁ g₂) ∧
    (∀ {q : ℕ} (hq : q.Prime) (_ : 3 ≤ q),
      haveI : NeZero (2 * q) := ⟨mul_ne_zero (by omega) hq.ne_zero⟩
      haveI : NeZero (4 * q) := ⟨mul_ne_zero (by omega) hq.ne_zero⟩
      (ExtremalPerms (2 * q)).card = 2 ^ q * q ^ 2 * (q - 1) ∧
      (ExtremalPerms (4 * q)).card =
        2 ^ (2 * q + 1) * q ^ 2 * (q - 1) * (q ^ 2 + 2 ^ (q - 1) - 1)) ∧
    (∀ {p q : ℕ} (hp : p.Prime) (_ : 3 ≤ p) (hq : q.Prime),
      (p ^ 2 < q ∨ (p = 3 ∧ 5 ≤ q)) →
      haveI : NeZero (p ^ 2 * q) := ⟨mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hq.ne_zero⟩
      (ExtremalPerms (p ^ 2 * q)).card =
        (p - 1) * (q - 1) *
          ((p ^ q - p) * p ^ (p * q) * q + p * (p * q ^ p + (p ^ q - p) * q) ^ p)) ∧
    -- Part III: Prime-Field Rédei Direction Theorem
    (∀ {p : ℕ} (hp : p.Prime) (_ : 3 ≤ p) (S : Finset (ZMod p × ZMod p)),
      S.card = p → ¬ IsCollinear S →
      haveI : NeZero p := ⟨hp.ne_zero⟩
      p + 3 ≤ 2 * (determinedDirs S).card) ∧
    -- Part IV: Question 11.2 for ALL n = 3 * p * q (3 < p < q primes, q ≥ 2 * p - 3)
    (∀ {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (_ : 3 < p) (_ : p < q) (_ : 2 * p - 3 ≤ q),
      haveI : NeZero (3 * p * q) := ⟨mul_ne_zero (mul_ne_zero (by omega) hp.ne_zero) hq.ne_zero⟩
      (q - 1) ∣ totient (3 * p * q) ∧
      ∀ f : Equiv.Perm (ZMod (3 * p * q)),
        (GoodSlopes (3 * p * q) f).card ≠ totient (3 * p * q) →
        (GoodSlopes (3 * p * q) f).card ≤ 2 * (p - 1) * (q - 2) ∧
        (q - 1) * (GoodSlopes (3 * p * q) f).card ≤ totient (3 * p * q) * (q - 2)) ∧
    ((∀ f : Equiv.Perm (ZMod 105), (GoodSlopes 105 f).card ≠ totient 105 →
      (GoodSlopes 105 f).card ≤ 40) ∧
     (∀ f : Equiv.Perm (ZMod 165), (GoodSlopes 165 f).card ≠ totient 165 →
       (GoodSlopes 165 f).card ≤ 72) ∧
     (∀ f : Equiv.Perm (ZMod 231), (GoodSlopes 231 f).card ≠ totient 231 →
       (GoodSlopes 231 f).card ≤ 108)) ∧
    -- Part V: Question 11.2 for ALL n = 25 * q (q ≥ 7 prime)
    (∀ {q : ℕ} (hq : q.Prime) (_ : 7 ≤ q),
      haveI : NeZero (25 * q) := ⟨mul_ne_zero (by omega) hq.ne_zero⟩
      (q - 1) ∣ totient (25 * q) ∧
      ∀ f : Equiv.Perm (ZMod (25 * q)),
        (GoodSlopes (25 * q) f).card ≠ totient (25 * q) →
        (GoodSlopes (25 * q) f).card ≤ 20 * (q - 2) ∧
        (q - 1) * (GoodSlopes (25 * q) f).card ≤ totient (25 * q) * (q - 2)) ∧
    (∀ f : Equiv.Perm (ZMod 175), (GoodSlopes 175 f).card ≠ totient 175 →
      (GoodSlopes 175 f).card ≤ 100) ∧
    -- Part VI: Universal Sharpness Witness & Even-Modulus Counterexample
    (∀ {m q : ℕ} (hm : 2 ≤ m) (hq : q.Prime) (_ : 3 ≤ q) (_ : m.Coprime q),
      haveI : NeZero (m * q) := ⟨mul_ne_zero (by omega) hq.ne_zero⟩
      ∃ f : Equiv.Perm (ZMod (m * q)),
        (GoodSlopes (m * q) f).card ≠ totient (m * q) ∧
        (GoodSlopes (m * q) f).card = totient m * (q - 2) ∧
        (q - 1) * (GoodSlopes (m * q) f).card = totient (m * q) * (q - 2)) ∧
    (∃ f : Equiv.Perm (ZMod 12),
      GoodSlopes 12 f = {0, 2, 8} ∧
      (GoodSlopes 12 f).card = 3 ∧
      totient 12 = 4 ∧
      (GoodSlopes 12 f).card ≠ totient 12 ∧
      totient 12 * (3 - 2) < (3 - 1) * (GoodSlopes 12 f).card) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    exact ⟨theorem_3_1 hn, lemma_6_1_iff hn, card_extremal_mul_div_rad hn⟩
  · intro m q hm hq hlt hcop g₁ g₂
    exact fibreJoin_iff_of_lt hm hq hlt hcop g₁ g₂
  · intro g₁ g₂
    exact ⟨fibreJoin_boundary_4_3 g₁ g₂, fibreJoin_suff (by decide : Nat.Coprime 4 3) g₁ g₂⟩
  · intro g₁ g₂
    exact ⟨fibreJoin_boundary_9_7 g₁ g₂, fibreJoin_suff (by decide : Nat.Coprime 9 7) g₁ g₂⟩
  · intro g₁ g₂
    exact ⟨fibreJoin_boundary_9_5 g₁ g₂, fibreJoin_suff (by decide : Nat.Coprime 9 5) g₁ g₂⟩
  · intro q hq hq3
    exact ⟨card_extremal_two_mul_prime hq hq3, card_extremal_four_mul_prime hq hq3⟩
  · intro p q hp hp3 hq hcond
    exact card_extremal_prime_sq_mul_prime hp hp3 hq hcond
  · intro p hp hp3 S hcard hnc
    exact redei_direction_theorem hp hp3 S hcard hnc
  · intro p q hp hq hp3 hlt hqge
    exact gap_bound_3pq hp hq hp3 hlt hqge
  · exact ⟨gap_bound_105, gap_bound_165, gap_bound_231⟩
  · intro q hq hq7
    exact gap_bound_25q hq hq7
  · exact gap_bound_175
  · intro m q hm hq hq3 hcop
    exact sharpness_witness_mq hm hq hq3 hcop
  · exact ⟨f12Perm, even_counterexample_12⟩

end BhuniaGoodSlopes

end

end Papers.bhunia_good_slopes
