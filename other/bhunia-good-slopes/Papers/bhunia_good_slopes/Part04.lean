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

public import Papers.bhunia_good_slopes.Part03

/-!
# Extremal Permutations and Good-Slope Gap Bounds over Residue Rings: Fibre-Join Classifications
and Infinite Families for n = 3pq (q ≥ 2p − 3) and n = 25q (Part 4)

Part 4 of 12 of the Lean 4 formalization of Hexagon `2612.01054v1`.
-/

namespace Papers.bhunia_good_slopes

@[expose] public section

namespace BhuniaGoodSlopes
open Finset

/-- Theorem 2.5(3): For every odd prime `p ≥ 3` and prime `q` with either `p^2 < q`
    or (`p = 3 ∧ 5 ≤ q`),
    `|Ext(p^2 * q)| = (p - 1) * (q - 1) * ((p^q - p) * p^(p*q) * q + p * (p * q^p + (p^q - p) *
    q)^p)`. -/
theorem card_extremal_prime_sq_mul_prime {p q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq : q.Prime) (hbound : p ^ 2 < q ∨ (p = 3 ∧ 5 ≤ q)) :
    haveI : NeZero (p ^ 2 * q) := ⟨mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hq.ne_zero⟩
    (ExtremalPerms (p ^ 2 * q)).card =
      (p - 1) * (q - 1) *
        ((p ^ q - p) * p ^ (p * q) * q + p * (p * q ^ p + (p ^ q - p) * q) ^ p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have : NeZero (p ^ 2 * q) := ⟨mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hq.ne_zero⟩
  have hpq : p ≠ q := by
    rcases hbound with hlt | ⟨rfl, hq5⟩
    · have : p < p ^ 2 := by nlinarith
      omega
    · omega
  have hcop_pq : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have hcop : (p ^ 2).Coprime q := hcop_pq.pow_left 2
  have hrad : rad (p ^ 2 * q) = p * q := by
    rw [rad_mul_of_coprime (pow_ne_zero 2 hp.ne_zero) hq.ne_zero hcop,
      rad_prime_pow hp (by omega), rad_prime hq]
  have hphi : totient (p ^ 2 * q) = p * (p - 1) * (q - 1) := by
    rw [totient_mul hcop, totient_prime_pow hp (by omega), totient_prime hq]
    simp only [Nat.reduceSub, pow_one, mul_assoc]
  have hmult := card_extremal_mul_div_rad (n := p ^ 2 * q) (by have := hq.two_le; nlinarith)
  have hdiv : p ^ 2 * q / rad (p ^ 2 * q) = p := by
    rw [hrad, show p ^ 2 * q = p * (p * q) by ring, Nat.mul_div_cancel _ (mul_pos hp.pos hq.pos)]
  rw [hdiv, hphi] at hmult
  have hFJ_iff : ∀ g₁ g₂, IsLemma61 (p ^ 2 * q) (ofCRT hcop g₁ g₂) ↔ SatisfiesFibreJoin g₁ g₂ := by
    intro g₁ g₂
    rcases hbound with hlt | ⟨rfl, hq5⟩
    · exact fibreJoin_iff_of_lt (by nlinarith : 2 ≤ p ^ 2) hq hlt hcop g₁ g₂
    · by_cases hlt : 9 < q
      · exact fibreJoin_iff_of_lt (by omega : 2 ≤ 9) hq hlt hcop g₁ g₂
      · rcases prime_ge5_le9_eq q hq hq5 (by omega) with rfl | rfl
        · exact ⟨fibreJoin_boundary_9_5 g₁ g₂, fibreJoin_suff hcop g₁ g₂⟩
        · exact ⟨fibreJoin_boundary_9_7 g₁ g₂, fibreJoin_suff hcop g₁ g₂⟩
  have hex_third : ∀ a b : ZMod p, ∃ c : ZMod p, c ≠ a ∧ c ≠ b := by
    intro a b
    have hcard : ({a, b} : Finset (ZMod p)).card ≤ 2 := Finset.card_le_two
    have hlt : ({a, b} : Finset (ZMod p)).card < (Finset.univ : Finset (ZMod p)).card := by
      rw [Finset.card_univ, ZMod.card p]; omega
    obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    exact ⟨c, hc.1, hc.2⟩
  have hex_other : ∀ a : ZMod p, ∃ b : ZMod p, b ≠ a := by
    intro a; obtain ⟨c, hc, _⟩ := hex_third a a; exact ⟨c, hc⟩
  let mkG1 : (ZMod q → ZMod p) → (ZMod p → ZMod q → ZMod p) →
    (ZMod (p ^ 2) × ZMod q → ZMod (p ^ 2)) :=
    fun θ α st => (splitPrimeSq p hp).symm (θ st.2, α (splitPrimeSq p hp st.1).1 st.2)
  let IsConst : (ZMod q → ZMod p) → Prop := fun f => ∀ t : ZMod q, f t = f 0
  let : DecidablePred IsConst := fun f => inferInstance
  let SliceData := (ZMod p × (ZMod p → ZMod q)) ⊕ ({ α : ZMod q → ZMod p // ¬ IsConst α } × ZMod q)
  let TNonConst := { θ : ZMod q → ZMod p // ¬ IsConst θ } × (ZMod p → ZMod q → ZMod p) × ZMod q
  let TConst := ZMod p × (ZMod p → SliceData)
  have hLcard : (Lemma61Set (p ^ 2 * q)).card = Fintype.card (TNonConst ⊕ TConst) := by
    let getθ : { g // g ∈ Lemma61Set (p ^ 2 * q) } → (ZMod q → ZMod p) :=
      fun ⟨g, _⟩ t => (splitPrimeSq p hp (toCRT₁ hcop g (0, t))).1
    let getα : { g // g ∈ Lemma61Set (p ^ 2 * q) } → (ZMod p → ZMod q → ZMod p) :=
      fun ⟨g, _⟩ r t => (splitPrimeSq p hp (toCRT₁ hcop g ((splitPrimeSq p hp).symm (r, 0), t))).2
    have hdecomp : ∀ x : { g // g ∈ Lemma61Set (p ^ 2 * q) },
        toCRT₁ hcop x.val = mkG1 (getθ x) (getα x) ∧
        SatisfiesFibreJoin (mkG1 (getθ x) (getα x)) (toCRT₂ hcop x.val) := by
      intro x
      have hFJ : SatisfiesFibreJoin (toCRT₁ hcop x.val) (toCRT₂ hcop x.val) := by
        rw [← hFJ_iff, ofCRT_toCRT]; exact mem_Lemma61Set.mp x.property
      have hg1 : toCRT₁ hcop x.val = mkG1 (getθ x) (getα x) := by
        ext ⟨s, t⟩
        obtain ⟨c, α, hform⟩ := (isLemma61_prime_sq_iff hp _).mp (hFJ.1 t)
        have hc : getθ x t = c := by
          change (splitPrimeSq p hp (toCRT₁ hcop x.val (0, t))).1 = c
          rw [hform 0]
          exact congr_arg Prod.fst ((splitPrimeSq p hp).apply_symm_apply _)
        have hα : ∀ r, getα x r t = α r := by
          intro r
          change (splitPrimeSq p hp (toCRT₁ hcop x.val ((splitPrimeSq p hp).symm (r, 0), t))).2 =
            α r
          rw [hform ((splitPrimeSq p hp).symm (r, 0))]
          have h1 := (splitPrimeSq p hp).apply_symm_apply (r, 0)
          have h2 :=
            (splitPrimeSq p hp).apply_symm_apply (c,
            α ((splitPrimeSq p hp) ((splitPrimeSq p hp).symm (r, 0))).1)
          rw [h2, h1]
        change toCRT₁ hcop x.val (s, t) =
          (splitPrimeSq p hp).symm (getθ x t, getα x (splitPrimeSq p hp s).1 t)
        rw [hc, hα, hform s]
      exact ⟨hg1, hg1 ▸ hFJ⟩
    let sliceα : SliceData → (ZMod q → ZMod p)
      | Sum.inl (a, _) => fun _ => a
      | Sum.inr (⟨α, _⟩, _) => α
    let sliceg2 : SliceData → ZMod p → ZMod q
      | Sum.inl (_, ψ) => ψ
      | Sum.inr (_, z) => fun _ => z
    let toF : { g // g ∈ Lemma61Set (p ^ 2 * q) } → TNonConst ⊕ TConst := fun x =>
      if hC : IsConst (getθ x) then
        Sum.inr (getθ x 0, fun r =>
          if hα : IsConst (getα x r) then
            Sum.inl (getα x r 0, fun k =>
              toCRT₂ hcop x.val ((splitPrimeSq p hp).symm (r, k), 0))
          else
            Sum.inr (⟨getα x r, hα⟩, toCRT₂ hcop x.val ((splitPrimeSq p hp).symm (r, 0), 0)))
      else
        Sum.inl (⟨getθ x, hC⟩, getα x, toCRT₂ hcop x.val (0, 0))
    let invF : TNonConst ⊕ TConst → { g // g ∈ Lemma61Set (p ^ 2 * q) }
      | Sum.inl (⟨θ, _⟩, α, z) =>
          ⟨ofCRT hcop (mkG1 θ α) (fun _ => z), by
            rw [mem_Lemma61Set, hFJ_iff]
            exact ⟨fun t => (isLemma61_prime_sq_iff hp _).mpr ⟨θ t, fun r => α r t, fun _ => rfl⟩,
              fun _ _ _ => rfl⟩⟩
      | Sum.inr (c, sd) =>
          ⟨ofCRT hcop (mkG1 (fun _ => c) (fun r => sliceα (sd r)))
            (fun st => sliceg2 (sd (splitPrimeSq p hp st.1).1) (splitPrimeSq p hp st.1).2), by
            rw [mem_Lemma61Set, hFJ_iff]
            refine ⟨fun t => (isLemma61_prime_sq_iff hp _).mpr
              ⟨c, fun r => sliceα (sd r) t, fun _ => rfl⟩, ?_⟩
            intro x y hrel
            have hrel' :=
              (fibreJoinRel_prime_sq_iff hp (fun _ => c) (fun r => sliceα (sd r)) x y).mp hrel
            dsimp only
            rcases hrel' with ⟨_, hne⟩ | ⟨hr, hk, _, hα⟩ | ⟨hr, hk, _, _⟩
            · exact absurd rfl hne
            · rw [hr] at hα ⊢
              cases hsd : sd (splitPrimeSq p hp y.1).1 with
              | inl p1 =>
                simp only [hsd, sliceα] at hα
                exact absurd rfl hα
              | inr p2 =>
                simp [sliceg2]
            · rw [hr, hk]⟩
    let e : { g // g ∈ Lemma61Set (p ^ 2 * q) } ≃ TNonConst ⊕ TConst :=
      { toFun := toF
        invFun := invF
        left_inv := fun x => by
          apply Subtype.ext
          obtain ⟨hg1, hFJ⟩ := hdecomp x
          dsimp only [toF]
          by_cases hC : IsConst (getθ x)
          · rw [dite_eq_left hC]
            dsimp only [invF]
            conv_rhs => rw [← ofCRT_toCRT hcop x.val]
            congr 1
            · rw [hg1]; ext ⟨s, t⟩; dsimp [mkG1]
              congr 1
              refine Prod.ext (hC t).symm ?_
              by_cases hα : IsConst (getα x (splitPrimeSq p hp s).1)
              · rw [dite_eq_left hα]; exact (hα t).symm
              · rw [dite_eq_right hα]
            · ext ⟨s, t⟩
              set r := (splitPrimeSq p hp s).1
              set k := (splitPrimeSq p hp s).2
              by_cases hα : IsConst (getα x r)
              · rw [dite_eq_left hα]
                dsimp only [sliceg2]
                apply hFJ.2
                refine (fibreJoinRel_prime_sq_iff hp (getθ x) (getα x) _ _).mpr (Or.inr (Or.inr ?_))
                simp [r, k, hC t, hα t]
              · rw [dite_eq_right hα]
                dsimp only [sliceg2]
                have hex1 : ∃ t₁ : ZMod q, getα x r t₁ ≠ getα x r 0 := by
                  by_contra hall; push Not at hall; exact hα hall
                obtain ⟨t₁, ht₁⟩ := hex1
                have hconn0 : ∀ k₁ k₂ : ZMod p,
                    toCRT₂ hcop x.val ((splitPrimeSq p hp).symm (r, k₁), 0) =
                    toCRT₂ hcop x.val ((splitPrimeSq p hp).symm (r, k₂), 0) := by
                  intro k₁ k₂
                  obtain ⟨k₃, hk₃1, hk₃2⟩ := hex_third k₁ k₂
                  have e1 : FibreJoinRel (mkG1 (getθ x) (getα x))
                      ((splitPrimeSq p hp).symm (r, k₁), 0) ((splitPrimeSq p hp).symm (r, k₃),
                        t₁) := by
                    refine (fibreJoinRel_prime_sq_iff hp (getθ x) (getα x) _ _).mpr
                      (Or.inr (Or.inl ?_))
                    simp [hk₃1.symm, hC t₁, ht₁.symm]
                  have e2 : FibreJoinRel (mkG1 (getθ x) (getα x))
                      ((splitPrimeSq p hp).symm (r, k₃), t₁) ((splitPrimeSq p hp).symm (r, k₂),
                        0) := by
                    refine (fibreJoinRel_prime_sq_iff hp (getθ x) (getα x) _ _).mpr
                      (Or.inr (Or.inl ?_))
                    simp [hk₃2, hC t₁, ht₁]
                  exact (hFJ.2 _ _ e1).trans (hFJ.2 _ _ e2)
                by_cases ht_eq : getα x r t = getα x r 0
                · obtain ⟨k', hk'⟩ := hex_other k
                  obtain ⟨k'', hk''⟩ := hex_other k'
                  have e1 : FibreJoinRel (mkG1 (getθ x) (getα x))
                      ((splitPrimeSq p hp).symm (r, k''), 0) ((splitPrimeSq p hp).symm (r, k'),
                        t₁) := by
                    refine (fibreJoinRel_prime_sq_iff hp (getθ x) (getα x) _ _).mpr
                      (Or.inr (Or.inl ?_))
                    exact ⟨by simp, by simpa using hk'', by simp [hC t₁], by simpa using ht₁.symm⟩
                  have e2 : FibreJoinRel (mkG1 (getθ x) (getα x))
                      ((splitPrimeSq p hp).symm (r, k'), t₁) (s, t) := by
                    refine (fibreJoinRel_prime_sq_iff hp (getθ x) (getα x) _ _).mpr
                      (Or.inr (Or.inl ?_))
                    exact ⟨by simp [r], by simpa [k] using hk', by simp [hC t₁, hC t],
                      by simpa [r, ht_eq] using ht₁⟩
                  exact (hconn0 0 k'').trans ((hFJ.2 _ _ e1).trans (hFJ.2 _ _ e2))
                · obtain ⟨k', hk'⟩ := hex_other k
                  have e1 : FibreJoinRel (mkG1 (getθ x) (getα x))
                      ((splitPrimeSq p hp).symm (r, k'), 0) (s, t) := by
                    refine (fibreJoinRel_prime_sq_iff hp (getθ x) (getα x) _ _).mpr
                      (Or.inr (Or.inl ?_))
                    exact ⟨by simp [r], by simpa [k] using hk', by simp [hC t],
                      by simpa [r] using Ne.symm ht_eq⟩
                  exact (hconn0 0 k').trans (hFJ.2 _ _ e1)
          · rw [dite_eq_right hC]
            dsimp only [invF]
            conv_rhs => rw [← ofCRT_toCRT hcop x.val]
            congr 1
            · exact hg1.symm
            · ext ⟨s, t⟩
              have hex1 : ∃ t₁ : ZMod q, getθ x t₁ ≠ getθ x 0 := by
                by_contra hall; push Not at hall; exact hC hall
              obtain ⟨t₁, ht₁⟩ := hex1
              have hconn0 : ∀ s₁ s₂ : ZMod (p ^ 2),
                  toCRT₂ hcop x.val (s₁, 0) = toCRT₂ hcop x.val (s₂, 0) := by
                intro s₁ s₂
                obtain ⟨r₃, hr₃1, hr₃2⟩ :=
                  hex_third (splitPrimeSq p hp s₁).1 (splitPrimeSq p hp s₂).1
                have e1 : FibreJoinRel (mkG1 (getθ x) (getα x))
                    (s₁, 0) ((splitPrimeSq p hp).symm (r₃, 0), t₁) := by
                  refine (fibreJoinRel_prime_sq_iff hp (getθ x) (getα x) _ _).mpr (Or.inl ?_)
                  simp [hr₃1.symm, ht₁.symm]
                have e2 : FibreJoinRel (mkG1 (getθ x) (getα x))
                    ((splitPrimeSq p hp).symm (r₃, 0), t₁) (s₂, 0) := by
                  refine (fibreJoinRel_prime_sq_iff hp (getθ x) (getα x) _ _).mpr (Or.inl ?_)
                  simp [hr₃2, ht₁]
                exact (hFJ.2 _ _ e1).trans (hFJ.2 _ _ e2)
              set r := (splitPrimeSq p hp s).1
              by_cases ht_eq : getθ x t = getθ x 0
              · obtain ⟨r', hr'⟩ := hex_other r
                obtain ⟨r'', hr''⟩ := hex_other r'
                have e1 : FibreJoinRel (mkG1 (getθ x) (getα x))
                    ((splitPrimeSq p hp).symm (r'', 0), 0) ((splitPrimeSq p hp).symm (r', 0),
                      t₁) := by
                  refine (fibreJoinRel_prime_sq_iff hp (getθ x) (getα x) _ _).mpr (Or.inl ?_)
                  exact ⟨by simpa using hr'', ht₁.symm⟩
                have e2 : FibreJoinRel (mkG1 (getθ x) (getα x))
                    ((splitPrimeSq p hp).symm (r', 0), t₁) (s, t) := by
                  refine (fibreJoinRel_prime_sq_iff hp (getθ x) (getα x) _ _).mpr (Or.inl ?_)
                  exact ⟨by simpa [r] using hr', by simpa [ht_eq] using ht₁⟩
                exact (hconn0 0 _).trans ((hFJ.2 _ _ e1).trans (hFJ.2 _ _ e2))
              · obtain ⟨r', hr'⟩ := hex_other r
                have e1 : FibreJoinRel (mkG1 (getθ x) (getα x))
                    ((splitPrimeSq p hp).symm (r', 0), 0) (s, t) := by
                  refine (fibreJoinRel_prime_sq_iff hp (getθ x) (getα x) _ _).mpr (Or.inl ?_)
                  exact ⟨by simpa [r] using hr', Ne.symm ht_eq⟩
                exact (hconn0 0 _).trans (hFJ.2 _ _ e1)
        right_inv := fun
          | Sum.inl (⟨θ, hθ⟩, α, z) => by
              set y := invF (Sum.inl (⟨θ, hθ⟩, α, z))
              have hgetθ : getθ y = θ := by
                ext t; change (splitPrimeSq p hp (toCRT₁ hcop y.val (0, t))).1 = θ t
                dsimp [y, invF]; rw [toCRT₁_ofCRT]; simp [mkG1]
              have hgetα : getα y = α := by
                ext r t;
                  change (splitPrimeSq p hp (toCRT₁ hcop y.val ((splitPrimeSq p hp).symm (r, 0),
                  t))).2 = α r t
                dsimp [y, invF]; rw [toCRT₁_ofCRT]; simp [mkG1]
              have hC : ¬ IsConst (getθ y) := by rw [hgetθ]; exact hθ
              change toF y = Sum.inl (⟨θ, hθ⟩, α, z)
              dsimp only [toF]
              rw [dite_eq_right hC]
              congr 1
              refine Prod.ext (Subtype.ext hgetθ) (Prod.ext hgetα ?_)
              dsimp [y, invF]; rw [toCRT₂_ofCRT]
          | Sum.inr (c, sd) => by
              set y := invF (Sum.inr (c, sd))
              have hgetθ : getθ y = fun _ => c := by
                ext t; change (splitPrimeSq p hp (toCRT₁ hcop y.val (0, t))).1 = c
                dsimp [y, invF]; rw [toCRT₁_ofCRT]; simp [mkG1]
              have hgetα : getα y = fun r => sliceα (sd r) := by
                ext r t;
                  change (splitPrimeSq p hp (toCRT₁ hcop y.val ((splitPrimeSq p hp).symm (r, 0),
                  t))).2 = sliceα (sd r) t
                dsimp [y, invF]; rw [toCRT₁_ofCRT]; simp [mkG1]
              have hC : IsConst (getθ y) := by rw [hgetθ]; exact fun _ => rfl
              change toF y = Sum.inr (c, sd)
              dsimp only [toF]
              rw [dite_eq_left hC]
              congr 1
              refine Prod.ext (by rw [hgetθ]) ?_
              ext r
              dsimp only
              cases hsd : sd r with
              | inl p1 =>
                rcases p1 with ⟨a, ψ⟩
                have hαr : getα y r = fun _ => a := by rw [hgetα]; dsimp only; rw [hsd]
                have hαC : IsConst (getα y r) := by rw [hαr]; exact fun _ => rfl
                rw [dite_eq_left hαC]
                congr 1
                refine Prod.ext (by rw [hαr]) ?_
                ext k
                dsimp [y, invF]; rw [toCRT₂_ofCRT]; simp [hsd, sliceg2]
              | inr p2 =>
                rcases p2 with ⟨⟨α, hα⟩, z⟩
                have hαr : getα y r = α := by rw [hgetα]; dsimp only; rw [hsd]
                have hαnC : ¬ IsConst (getα y r) := by rw [hαr]; exact hα
                rw [dite_eq_right hαnC]
                congr 1
                refine Prod.ext (Subtype.ext hαr) ?_
                dsimp [y, invF]; rw [toCRT₂_ofCRT]; simp [hsd, sliceg2] }
    rw [← Fintype.card_coe, Fintype.card_congr e]
  have hconst_card : Fintype.card { f : ZMod q → ZMod p // IsConst f } = p := by
    let e : { f : ZMod q → ZMod p // IsConst f } ≃ ZMod p :=
      { toFun := fun f => f.val 0
        invFun := fun c => ⟨fun _ => c, fun _ => rfl⟩
        left_inv := fun ⟨f, hf⟩ => Subtype.ext (funext (fun t => (hf t).symm))
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, ZMod.card p]
  have hnonconst_card : Fintype.card { f : ZMod q → ZMod p // ¬ IsConst f } = p ^ q - p := by
    have hsum := Fintype.card_subtype_compl IsConst
    rw [Fintype.card_fun, ZMod.card p, ZMod.card q, hconst_card] at hsum
    exact hsum
  have hSliceCard : Fintype.card SliceData = p * q ^ p + (p ^ q - p) * q := by
    dsimp only [SliceData]
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
      hnonconst_card, ZMod.card p, ZMod.card q]
  have hTcard : Fintype.card (TNonConst ⊕ TConst) =
      (p ^ q - p) * p ^ (p * q) * q + p * (p * q ^ p + (p ^ q - p) * q) ^ p := by
    rw [Fintype.card_sum]
    dsimp only [TNonConst, TConst]
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fun, Fintype.card_fun, hnonconst_card, hSliceCard, ZMod.card p, ZMod.card q]
    have hpow : (p ^ q) ^ p = p ^ (p * q) := by rw [← pow_mul, mul_comm]
    rw [hpow]
    ring
  rw [hTcard] at hLcard
  rw [hLcard] at hmult
  have hfinal : p * (ExtremalPerms (p ^ 2 * q)).card =
      p * ((p - 1) * (q - 1) *
        ((p ^ q - p) * p ^ (p * q) * q + p * (p * q ^ p + (p ^ q - p) * q) ^ p)) := by
    rw [hmult]; ring
  exact Nat.eq_of_mul_eq_mul_left hp.pos hfinal

end BhuniaGoodSlopes

/-!
# Part III: Self-Contained Prime-Field Rédei Direction Theorem

Includes a completely self-contained formal derivative `polyDeriv` (requiring zero extra
Mathlib imports beyond Part I) and proves:
- Helper: `pairDir`, `OnLine`, `three_le_card_determinedDirs`
- Lemma 3.1: External-Point Direction Bound (`card_determinedDirs_sdiff_ge_of_line`,
  `card_determinedDirs_ge_of_line`)
- Theorem 3.2: Prime-Field Rédei Direction Theorem (`redei_direction_theorem`):
  for every odd prime `p ≥ 3` and non-collinear `p`-point set `S ⊆ (ZMod p)²`,
  `p + 3 ≤ 2 * (determinedDirs S).card`.
-/

namespace BhuniaGoodSlopes

open Finset Polynomial

/-! ## Self-Contained Formal Polynomial Derivative & Shift Composition -/

/-- Self-contained formal derivative on `R[X]`. -/
noncomputable def polyDeriv {R : Type*} [CommRing R] (P : R[X]) : R[X] :=
  ∑ i ∈ Finset.range P.natDegree, C (P.coeff (i + 1) * ((i + 1 : ℕ) : R)) * X ^ i

lemma coeff_polyDeriv {R : Type*} [CommRing R] (P : R[X]) (n : ℕ) :
    (polyDeriv P).coeff n = P.coeff (n + 1) * ((n + 1 : ℕ) : R) := by
  dsimp [polyDeriv]
  rw [finsetSum_coeff]
  by_cases hn : n < P.natDegree
  · rw [Finset.sum_eq_single n]
    · rw [coeff_C_mul, coeff_X_pow_self, mul_one]
    · intro i _ hne
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right hne.symm, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n + 1), zero_mul]
    refine Finset.sum_eq_zero (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]

lemma polyDeriv_zero {R : Type*} [CommRing R] : polyDeriv (0 : R[X]) = 0 := by
  ext n; simp [coeff_polyDeriv]

lemma polyDeriv_C {R : Type*} [CommRing R] (a : R) : polyDeriv (C a) = 0 := by
  ext n; simp [coeff_polyDeriv]

lemma polyDeriv_one {R : Type*} [CommRing R] : polyDeriv (1 : R[X]) = 0 := by
  rw [← C_1]; exact polyDeriv_C 1

lemma polyDeriv_X {R : Type*} [CommRing R] : polyDeriv (X : R[X]) = 1 := by
  ext n
  rw [coeff_polyDeriv, coeff_X, coeff_one]
  cases n <;> simp

lemma polyDeriv_add {R : Type*} [CommRing R] (P Q : R[X]) :
    polyDeriv (P + Q) = polyDeriv P + polyDeriv Q := by
  ext n; simp [coeff_polyDeriv, add_mul]

lemma polyDeriv_sub {R : Type*} [CommRing R] (P Q : R[X]) :
    polyDeriv (P - Q) = polyDeriv P - polyDeriv Q := by
  ext n; simp [coeff_polyDeriv, sub_mul]

lemma polyDeriv_C_mul {R : Type*} [CommRing R] (a : R) (P : R[X]) :
    polyDeriv (C a * P) = C a * polyDeriv P := by
  ext n; simp [coeff_polyDeriv, mul_assoc]

lemma polyDeriv_X_pow {R : Type*} [CommRing R] (m : ℕ) :
    polyDeriv (X ^ m : R[X]) = C (m : R) * X ^ (m - 1) := by
  ext n
  rw [coeff_polyDeriv, coeff_X_pow, coeff_C_mul, coeff_X_pow]
  cases m with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    by_cases h : n = m
    · subst h; simp
    · have h1 : ¬ n + 1 = m + 1 := by omega
      rw [ite_eq_right h1, ite_eq_right h, zero_mul, mul_zero]

lemma polyDeriv_monomial {R : Type*} [CommRing R] (m : ℕ) (a : R) :
    polyDeriv (monomial m a) = C (a * (m : R)) * X ^ (m - 1) := by
  rw [← C_mul_X_pow_eq_monomial, polyDeriv_C_mul, polyDeriv_X_pow, ← mul_assoc, ← map_mul]

lemma polyDeriv_mul {R : Type*} [CommRing R] (P Q : R[X]) :
    polyDeriv (P * Q) = polyDeriv P * Q + P * polyDeriv Q := by
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [add_mul, polyDeriv_add, ih₁, ih₂, polyDeriv_add]; ring
  | monomial m a =>
    induction Q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
      rw [mul_add, polyDeriv_add, ih₁, ih₂, polyDeriv_add]; ring
    | monomial n b =>
      rw [monomial_mul_monomial, polyDeriv_monomial, polyDeriv_monomial, polyDeriv_monomial]
      rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
      cases m with
      | zero =>
        simp only [zero_add, Nat.cast_zero, mul_zero, C_0, zero_mul, pow_zero, mul_one, zero_add]
        rw [← mul_assoc, ← map_mul, mul_assoc]
      | succ m =>
        cases n with
        | zero =>
          simp only [add_zero, Nat.cast_zero, mul_zero, C_0, zero_mul, mul_zero, pow_zero, mul_one]
          simp only [map_mul]; ring
        | succ n =>
          have h1 : m + 1 + (n + 1) - 1 = m + n + 1 := by omega
          have h2 : m + 1 - 1 = m := by omega
          have h3 : n + 1 - 1 = n := by omega
          rw [h1, h2, h3]
          have hpow1 : X ^ m * X ^ (n + 1) = (X ^ (m + n + 1) : R[X]) := by
            rw [← pow_add, Nat.add_assoc]
          have hpow2 : X ^ (m + 1) * X ^ n = (X ^ (m + n + 1) : R[X]) := by
            rw [← pow_add, Nat.add_right_comm]
          have hL : C (a * b * ((m + 1 + (n + 1) : ℕ) : R)) =
              C (a * ((m + 1 : ℕ) : R) * b) + C (a * (b * ((n + 1 : ℕ) : R))) := by
            rw [← map_add]; congr 1; push_cast; ring
          rw [hL, add_mul]
          calc C (a * ((m + 1 : ℕ) : R) * b) * X ^ (m + n + 1) +
                C (a * (b * ((n + 1 : ℕ) : R))) * X ^ (m + n + 1)
              = C (a * ((m + 1 : ℕ) : R)) * C b * (X ^ m * X ^ (n + 1)) +
                C a * C (b * ((n + 1 : ℕ) : R)) * (X ^ (m + 1) * X ^ n) := by
                rw [hpow1, hpow2, map_mul, map_mul, map_mul]
            _ = _ := by ring

lemma polyDeriv_pow {R : Type*} [CommRing R] (P : R[X]) (n : ℕ) :
    polyDeriv (P ^ n) = C (n : R) * P ^ (n - 1) * polyDeriv P := by
  induction n with
  | zero => simp [polyDeriv_one]
  | succ n ih =>
    rw [pow_succ, polyDeriv_mul, ih, Nat.add_sub_cancel]
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.add_sub_cancel]
      have hpow : P ^ n * P = P ^ (n + 1) := (pow_succ P n).symm
      calc C ((n + 1 : ℕ) : R) * P ^ n * polyDeriv P * P + P ^ (n + 1) * polyDeriv P
          = C ((n + 1 : ℕ) : R) * (P ^ n * P) * polyDeriv P +
            C (1 : R) * P ^ (n + 1) * polyDeriv P := by
            rw [C_1]; ring
        _ = (C ((n + 1 : ℕ) : R) + C (1 : R)) * P ^ (n + 1) * polyDeriv P := by rw [hpow]; ring
        _ = C ((n + 1 + 1 : ℕ) : R) * P ^ (n + 1) * polyDeriv P := by
            rw [← map_add]; congr 2; push_cast; ring

lemma polyDeriv_sq {R : Type*} [CommRing R] (P : R[X]) :
    polyDeriv (P ^ 2) = C 2 * P * polyDeriv P := by
  rw [polyDeriv_pow]; simp

lemma natDegree_polyDeriv_le {R : Type*} [CommRing R] (P : R[X]) :
    (polyDeriv P).natDegree ≤ P.natDegree - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_polyDeriv]
  have hlt : P.natDegree < k + 1 := by omega
  rw [coeff_eq_zero_of_natDegree_lt hlt, zero_mul]

lemma pow_sub_one_dvd_polyDeriv {R : Type*} [CommRing R] {P Q : R[X]} {n : ℕ}
    (h : Q ^ n ∣ P) : Q ^ (n - 1) ∣ polyDeriv P := by
  obtain ⟨S, rfl⟩ := h
  rw [polyDeriv_mul, polyDeriv_pow]
  have h1 : Q ^ (n - 1) ∣ C (n : R) * Q ^ (n - 1) * polyDeriv Q * S :=
    ⟨C (n : R) * polyDeriv Q * S, by ring⟩
  have h2 : Q ^ (n - 1) ∣ Q ^ n * polyDeriv S :=
    dvd_mul_of_dvd_left (pow_dvd_pow Q (Nat.sub_le n 1)) _
  exact dvd_add h1 h2

lemma prod_sub_one_dvd_polyDeriv {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (u : ι → R[X]) (m : ι → ℕ) :
    (∏ i ∈ s, u i ^ (m i - 1)) ∣ polyDeriv (∏ i ∈ s, u i ^ m i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [polyDeriv_one]
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has, polyDeriv_mul]
    have h1 : u a ^ (m a - 1) ∣ polyDeriv (u a ^ m a) := pow_sub_one_dvd_polyDeriv dvd_rfl
    have h2 : u a ^ (m a - 1) ∣ u a ^ m a := pow_dvd_pow (u a) (Nat.sub_le _ _)
    have h3 : (∏ i ∈ s, u i ^ (m i - 1)) ∣ (∏ i ∈ s, u i ^ m i) :=
      Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => pow_dvd_pow (u i) (Nat.sub_le _ _))
    exact dvd_add (mul_dvd_mul h1 h3) (mul_dvd_mul h2 ih)

/-- Self-contained shift `P(X + γ)` via `eval₂ C (X + C γ)`. -/
noncomputable def polyShift {R : Type*} [CommRing R] (γ : R) (P : R[X]) : R[X] :=
  P.eval₂ C (X + C γ)

lemma polyShift_add {R : Type*} [CommRing R] (γ : R) (P Q : R[X]) :
    polyShift γ (P + Q) = polyShift γ P + polyShift γ Q := eval₂_add _ _

lemma polyShift_sub {R : Type*} [CommRing R] (γ : R) (P Q : R[X]) :
    polyShift γ (P - Q) = polyShift γ P - polyShift γ Q := eval₂_sub _

lemma polyShift_mul {R : Type*} [CommRing R] (γ : R) (P Q : R[X]) :
    polyShift γ (P * Q) = polyShift γ P * polyShift γ Q := eval₂_mul _ _

lemma polyShift_pow {R : Type*} [CommRing R] (γ : R) (P : R[X]) (n : ℕ) :
    polyShift γ (P ^ n) = (polyShift γ P) ^ n := eval₂_pow _ _ _

lemma polyShift_C {R : Type*} [CommRing R] (γ a : R) :
    polyShift γ (C a) = C a := eval₂_C _ _

lemma polyShift_X {R : Type*} [CommRing R] (γ : R) :
    polyShift γ X = X + C γ := eval₂_X _ _

lemma polyShift_zero {R : Type*} [CommRing R] (γ : R) :
    polyShift γ (0 : R[X]) = 0 := eval₂_zero _ _

lemma polyShift_one {R : Type*} [CommRing R] (γ : R) :
    polyShift γ (1 : R[X]) = 1 := eval₂_one _ _

lemma polyShift_neg_cancel {R : Type*} [CommRing R] (γ : R) (P : R[X]) :
    polyShift (-γ) (polyShift γ P) = P := by
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => rw [polyShift_add, polyShift_add, ih₁, ih₂]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, polyShift_mul, polyShift_C, polyShift_pow, polyShift_X,
      polyShift_mul, polyShift_C, polyShift_pow, polyShift_add, polyShift_X, polyShift_C]
    have hlin : X + C (-γ) + C γ = (X : R[X]) := by
      rw [add_assoc, ← map_add, neg_add_cancel, C_0, add_zero]
    rw [hlin]

lemma polyDeriv_polyShift {R : Type*} [CommRing R] (γ : R) (P : R[X]) :
    polyDeriv (polyShift γ P) = polyShift γ (polyDeriv P) := by
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [polyShift_add, polyDeriv_add, ih₁, ih₂, polyDeriv_add, polyShift_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, polyShift_mul, polyShift_C, polyShift_pow, polyShift_X,
      polyDeriv_C_mul, polyDeriv_pow, polyDeriv_add, polyDeriv_X, polyDeriv_C, add_zero, mul_one,
      polyDeriv_C_mul, polyDeriv_X_pow, polyShift_mul, polyShift_C, polyShift_mul, polyShift_C,
      polyShift_pow, polyShift_X]

lemma polyShift_dvd {R : Type*} [CommRing R] (γ : R) {P Q : R[X]} (h : P ∣ Q) :
    polyShift γ P ∣ polyShift γ Q := by
  rcases h with ⟨S, rfl⟩
  exact ⟨polyShift γ S, polyShift_mul γ P S⟩

/-! ## Directions, Lines, and External-Point Bound (Lemma 3.1) -/

/-- The projective direction of the line through two points `a, b ∈ (ZMod p)²`. -/
def pairDir {p : ℕ} [Fact p.Prime] (a b : ZMod p × ZMod p) : Option (ZMod p) :=
  if a.1 = b.1 then none else some ((a.2 - b.2) * (a.1 - b.1)⁻¹)

/-- Predicate that point `a ∈ (ZMod p)²` lies on the line of direction `δ` and parameter `c`. -/
def OnLine {p : ℕ} : Option (ZMod p) → ZMod p → ZMod p × ZMod p → Prop
  | none, c, a => a.1 = c
  | some d, c, a => a.2 - d * a.1 = c

lemma pairDir_symm {p : ℕ} [Fact p.Prime] (a b : ZMod p × ZMod p) :
    pairDir a b = pairDir b a := by
  dsimp [pairDir]
  by_cases h : a.1 = b.1
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · have h' : b.1 ≠ a.1 := fun he => h he.symm
    rw [ite_eq_right h, ite_eq_right h']
    congr 1
    have hneg : b.1 - a.1 = -(a.1 - b.1) := by ring
    rw [hneg, inv_neg]
    ring

lemma pairDir_mem_determinedDirs {p : ℕ} [hp : Fact p.Prime]
    {S : Finset (ZMod p × ZMod p)} {a b : ZMod p × ZMod p}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    haveI : NeZero p := ⟨hp.out.ne_zero⟩
    pairDir a b ∈ determinedDirs S := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [mem_determinedDirs]
  dsimp [pairDir]
  by_cases h : a.1 = b.1
  · rw [ite_eq_left h]
    exact ⟨a, ha, b, hb, hab, h⟩
  · rw [ite_eq_right h]
    refine ⟨a, ha, b, hb, hab, ?_⟩
    have hsub : a.1 - b.1 ≠ 0 := sub_ne_zero.mpr h
    rw [mul_assoc, inv_mul_cancel₀ hsub, mul_one]

lemma mem_determinedDirs_iff_pairDir {p : ℕ} [hp : Fact p.Prime]
    {S : Finset (ZMod p × ZMod p)} {δ : Option (ZMod p)} :
    haveI : NeZero p := ⟨hp.out.ne_zero⟩
    δ ∈ determinedDirs S ↔ ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ pairDir a b = δ := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [mem_determinedDirs]
  cases δ with
  | none =>
    constructor
    · rintro ⟨a, ha, b, hb, hab, h1⟩
      exact ⟨a, ha, b, hb, hab, by simp [pairDir, h1]⟩
    · rintro ⟨a, ha, b, hb, hab, hdir⟩
      dsimp [pairDir] at hdir
      split_ifs at hdir with h1
      exact ⟨a, ha, b, hb, hab, h1⟩
  | some d =>
    constructor
    · rintro ⟨a, ha, b, hb, hab, h2⟩
      have h1 : a.1 ≠ b.1 := by
        intro heq
        rw [heq, sub_self, mul_zero] at h2
        exact hab (Prod.ext heq (sub_eq_zero.mp h2))
      refine ⟨a, ha, b, hb, hab, ?_⟩
      dsimp [pairDir]
      rw [ite_eq_right h1]
      congr 1
      have hsub : a.1 - b.1 ≠ 0 := sub_ne_zero.mpr h1
      rw [h2, mul_assoc, mul_inv_cancel₀ hsub, mul_one]
    · rintro ⟨a, ha, b, hb, hab, hdir⟩
      dsimp [pairDir] at hdir
      split_ifs at hdir with h1
      injection hdir with hd
      refine ⟨a, ha, b, hb, hab, ?_⟩
      rw [← hd, mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr h1), mul_one]

lemma isCollinear_iff_onLine {p : ℕ} (S : Finset (ZMod p × ZMod p)) :
    IsCollinear S ↔ ∃ (δ : Option (ZMod p)) (c : ZMod p), ∀ a ∈ S, OnLine δ c a := by
  constructor
  · rintro (⟨c, hc⟩ | ⟨d, c, hdc⟩)
    · exact ⟨none, c, hc⟩
    · exact ⟨some d, c, fun a ha => by dsimp [OnLine]; rw [hdc a ha]; ring⟩
  · rintro ⟨δ, c, h⟩
    cases δ with
    | none => exact Or.inl ⟨c, h⟩
    | some d =>
      exact Or.inr ⟨d, c, fun a ha => by
        have := h a ha; dsimp [OnLine] at this; linear_combination this⟩

lemma onLine_pairDir {p : ℕ} [Fact p.Prime] {δ : Option (ZMod p)} {c : ZMod p}
    {a b : ZMod p × ZMod p} (hab : a ≠ b) (ha : OnLine δ c a) (hb : OnLine δ c b) :
    pairDir a b = δ := by
  cases δ with
  | none =>
    dsimp [OnLine] at ha hb
    simp [pairDir, ha, hb]
  | some d =>
    dsimp [OnLine] at ha hb
    have h1 : a.1 ≠ b.1 := by
      intro heq
      have h2 : a.2 = b.2 := by linear_combination ha - hb + d * heq
      exact hab (Prod.ext heq h2)
    dsimp [pairDir]
    rw [ite_eq_right h1]
    congr 1
    have hsub : a.1 - b.1 ≠ 0 := sub_ne_zero.mpr h1
    have hdiff : a.2 - b.2 = d * (a.1 - b.1) := by linear_combination ha - hb
    rw [hdiff, mul_assoc, mul_inv_cancel₀ hsub, mul_one]

lemma onLine_of_pairDir {p : ℕ} [Fact p.Prime] {δ : Option (ZMod p)} {c : ZMod p}
    {a b : ZMod p × ZMod p} (hdir : pairDir a b = δ) (ha : OnLine δ c a) :
    OnLine δ c b := by
  cases δ with
  | none =>
    dsimp [pairDir] at hdir
    split_ifs at hdir with h1
    dsimp [OnLine] at ha ⊢
    exact h1.symm.trans ha
  | some d =>
    dsimp [pairDir] at hdir
    split_ifs at hdir with h1
    injection hdir with hd
    dsimp [OnLine] at ha ⊢
    have hsub : a.1 - b.1 ≠ 0 := sub_ne_zero.mpr h1
    have hdiff : a.2 - b.2 = d * (a.1 - b.1) := by
      rw [← hd, mul_assoc, inv_mul_cancel₀ hsub, mul_one]
    linear_combination ha - hdiff

lemma pairDir_trans {p : ℕ} [Fact p.Prime] {a b c : ZMod p × ZMod p}
    (_hab : a ≠ b) (_hac : a ≠ c) (hbc : b ≠ c) (heq : pairDir a b = pairDir a c) :
    pairDir b c = pairDir a b := by
  cases hδ : pairDir a b with
  | none =>
    have h1 : a.1 = b.1 := by dsimp [pairDir] at hδ; split_ifs at hδ with h; exact h
    have h2 : a.1 = c.1 := by
      rw [hδ] at heq; dsimp [pairDir] at heq; split_ifs at heq with h; exact h
    exact onLine_pairDir hbc (δ := none) (c := a.1) h1.symm h2.symm
  | some d =>
    set u := a.2 - d * a.1
    have ha : OnLine (some d) u a := rfl
    have hb : OnLine (some d) u b := onLine_of_pairDir hδ ha
    have hc : OnLine (some d) u c := onLine_of_pairDir (heq.symm.trans hδ) ha
    exact onLine_pairDir hbc hb hc

lemma three_le_card_determinedDirs {p : ℕ} [hp : Fact p.Prime]
    {S : Finset (ZMod p × ZMod p)} (hnc : ¬ IsCollinear S) :
    haveI : NeZero p := ⟨hp.out.ne_zero⟩
    3 ≤ (determinedDirs S).card := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [isCollinear_iff_onLine] at hnc
  push Not at hnc
  obtain ⟨a, ha, _⟩ := hnc none 0
  obtain ⟨b, hb, hab1⟩ := hnc none a.1
  have hab : a ≠ b := fun h => hab1 (by rw [h]; rfl)
  set δ := pairDir a b
  set u : ZMod p := match δ with | none => a.1 | some d => a.2 - d * a.1
  obtain ⟨c, hc, hcnot⟩ := hnc δ u
  have ha_on : OnLine δ u a := by cases hδ : δ <;> simp [u, hδ, OnLine]
  have hb_on : OnLine δ u b := onLine_of_pairDir rfl ha_on
  have hac : a ≠ c := fun h => hcnot (h ▸ ha_on)
  have hbc : b ≠ c := fun h => hcnot (h ▸ hb_on)
  have h12 : pairDir a b ≠ pairDir a c := fun h => hcnot (onLine_of_pairDir h.symm ha_on)
  have h13 : pairDir a b ≠ pairDir b c := fun h => hcnot (onLine_of_pairDir h.symm hb_on)
  have h23 : pairDir a c ≠ pairDir b c := by
    intro h
    have h' : pairDir c a = pairDir c b := by
      rw [pairDir_symm c a, pairDir_symm c b]; exact h
    have htrans := pairDir_trans hac.symm hbc.symm hab h'
    rw [pairDir_symm c a] at htrans
    exact h12 htrans
  let T : Finset (Option (ZMod p)) := {pairDir a b, pairDir a c, pairDir b c}
  have hT_sub : T ⊆ determinedDirs S := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact pairDir_mem_determinedDirs ha hb hab
    · exact pairDir_mem_determinedDirs ha hc hac
    · exact pairDir_mem_determinedDirs hb hc hbc
  have hT_card : T.card = 3 := by
    dsimp [T]
    rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
    simp [h12, h13]
  exact hT_card ▸ Finset.card_le_card hT_sub

/-- Lemma 3.1 (Sharp form): If `S ⊆ (ZMod p)²` is non-collinear and `L = S ∩ line(δ, c)`,
    then `S` determines at least `|L|` directions distinct from `δ`. -/
lemma card_determinedDirs_sdiff_ge_of_line {p : ℕ} [hp : Fact p.Prime]
    {S : Finset (ZMod p × ZMod p)} (hnc : ¬ IsCollinear S)
    (δ : Option (ZMod p)) (c : ZMod p) :
    haveI : NeZero p := ⟨hp.out.ne_zero⟩
    haveI := Classical.decPred (OnLine δ c)
    (S.filter (fun a => OnLine δ c a)).card ≤ (determinedDirs S \ {δ}).card := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  classical
  rw [isCollinear_iff_onLine] at hnc
  push Not at hnc
  obtain ⟨P, hP, hPnot⟩ := hnc δ c
  set L := S.filter (fun a => OnLine δ c a)
  have hsub : L.image (pairDir P) ⊆ determinedDirs S \ {δ} := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨Q, hQ, rfl⟩
    have hQS : Q ∈ S := (Finset.mem_filter.mp hQ).1
    have hQon : OnLine δ c Q := (Finset.mem_filter.mp hQ).2
    have hPQ : P ≠ Q := fun h => hPnot (h ▸ hQon)
    rw [Finset.mem_sdiff, Finset.mem_singleton]
    refine ⟨pairDir_mem_determinedDirs hP hQS hPQ, fun hdir => ?_⟩
    rw [pairDir_symm] at hdir
    exact hPnot (onLine_of_pairDir hdir hQon)
  have hinj : Set.InjOn (pairDir P) (L : Set (ZMod p × ZMod p)) := by
    intro Q₁ hQ₁ Q₂ hQ₂ heq
    by_contra hne
    have h1on : OnLine δ c Q₁ := (Finset.mem_filter.mp hQ₁).2
    have h2on : OnLine δ c Q₂ := (Finset.mem_filter.mp hQ₂).2
    have hPQ₁ : P ≠ Q₁ := fun h => hPnot (h ▸ h1on)
    have hPQ₂ : P ≠ Q₂ := fun h => hPnot (h ▸ h2on)
    have h12 : pairDir Q₁ Q₂ = δ := onLine_pairDir hne h1on h2on
    have htrans := pairDir_trans hPQ₁ hPQ₂ hne heq
    have hdir : pairDir Q₁ P = δ := by rw [pairDir_symm, ← htrans, h12]
    exact hPnot (onLine_of_pairDir hdir h1on)
  calc L.card = (L.image (pairDir P)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (determinedDirs S \ {δ}).card := Finset.card_le_card hsub

/-- Lemma 3.1: External-Point Direction Bound. -/
lemma card_determinedDirs_ge_of_line {p : ℕ} [hp : Fact p.Prime]
    {S : Finset (ZMod p × ZMod p)} (hnc : ¬ IsCollinear S)
    (δ : Option (ZMod p)) (c : ZMod p) :
    haveI : NeZero p := ⟨hp.out.ne_zero⟩
    haveI := Classical.decPred (OnLine δ c)
    (S.filter (fun a => OnLine δ c a)).card + 1 ≤ (determinedDirs S).card := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  classical
  set L := S.filter (fun a => OnLine δ c a)
  by_cases hL2 : 2 ≤ L.card
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
    have hδmem : δ ∈ determinedDirs S := by
      have hdir := onLine_pairDir hab (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
      rw [← hdir]
      exact pairDir_mem_determinedDirs (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab
    have hcard_sdiff : (determinedDirs S \ {δ}).card + 1 = (determinedDirs S).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hδmem),
        Finset.card_singleton]
      have hpos : 1 ≤ (determinedDirs S).card := Finset.card_pos.mpr ⟨δ, hδmem⟩
      omega
    have hle : L.card ≤ (determinedDirs S \ {δ}).card :=
      card_determinedDirs_sdiff_ge_of_line hnc δ c
    omega
  · have h3 := three_le_card_determinedDirs hnc
    omega

/-! ## GL₂(F_p) Coordinate Normalization Sending an Avoided Direction to `none` (`∞`) -/

/-- Auxiliary definition `shearEquiv`. -/
def shearEquiv {p : ℕ} (d₀ : ZMod p) : (ZMod p × ZMod p) ≃ (ZMod p × ZMod p) where
  toFun := fun a => (a.2 - d₀ * a.1, a.1)
  invFun := fun b => (b.2, b.1 + d₀ * b.2)
  left_inv := fun ⟨x, y⟩ => by ext <;> simp
  right_inv := fun ⟨u, v⟩ => by ext <;> simp

/-- Auxiliary definition `shearDirEquiv`. -/
def shearDirEquiv {p : ℕ} [Fact p.Prime] (d₀ : ZMod p) :
    Option (ZMod p) ≃ Option (ZMod p) where
  toFun
    | none => some 0
    | some d => if d = d₀ then none else some (d - d₀)⁻¹
  invFun
    | none => some d₀
    | some e => if e = 0 then none else some (d₀ + e⁻¹)
  left_inv := fun δ => by
    cases δ with
    | none => simp
    | some d =>
      by_cases h : d = d₀
      · simp [h]
      · have hne : (d - d₀)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr h)
        simp [h, hne]
  right_inv := fun δ => by
    cases δ with
    | none => simp
    | some e =>
      by_cases h : e = 0
      · simp [h]
      · have hne : d₀ + e⁻¹ ≠ d₀ := by
          intro heq
          have : e⁻¹ = 0 := by linear_combination heq
          exact inv_ne_zero h this
        simp [h, hne]

lemma pairDir_shearEquiv {p : ℕ} [Fact p.Prime] (d₀ : ZMod p)
    {a b : ZMod p × ZMod p} (hab : a ≠ b) :
    pairDir (shearEquiv d₀ a) (shearEquiv d₀ b) = shearDirEquiv d₀ (pairDir a b) := by
  dsimp [pairDir, shearEquiv, shearDirEquiv]
  by_cases h1 : a.1 = b.1
  · have h2 : a.2 ≠ b.2 := fun he => hab (Prod.ext h1 he)
    have hne : a.2 - d₀ * a.1 ≠ b.2 - d₀ * b.1 := by
      intro heq; rw [h1] at heq; exact h2 (by linear_combination heq)
    rw [ite_eq_left h1, ite_eq_right hne]
    simp [h1]
  · rw [ite_eq_right h1]
    have hsub1 : a.1 - b.1 ≠ 0 := sub_ne_zero.mpr h1
    by_cases h2 : a.2 - d₀ * a.1 = b.2 - d₀ * b.1
    · have hslope : (a.2 - b.2) * (a.1 - b.1)⁻¹ = d₀ := by
        have hd : a.2 - b.2 = d₀ * (a.1 - b.1) := by linear_combination h2
        rw [hd, mul_assoc, mul_inv_cancel₀ hsub1, mul_one]
      rw [ite_eq_left h2]
      dsimp only
      rw [ite_eq_left hslope]
    · have hslope : (a.2 - b.2) * (a.1 - b.1)⁻¹ ≠ d₀ := by
        intro hs
        apply h2
        have hd : a.2 - b.2 = d₀ * (a.1 - b.1) := by
          rw [← hs, mul_assoc, inv_mul_cancel₀ hsub1, mul_one]
        linear_combination hd
      rw [ite_eq_right h2]
      dsimp only
      rw [ite_eq_right hslope]
      congr 1
      have hfactor : (a.2 - d₀ * a.1) - (b.2 - d₀ * b.1) =
          ((a.2 - b.2) * (a.1 - b.1)⁻¹ - d₀) * (a.1 - b.1) := by
        have : (a.2 - b.2) * (a.1 - b.1)⁻¹ * (a.1 - b.1) = a.2 - b.2 := by
          rw [mul_assoc, inv_mul_cancel₀ hsub1, mul_one]
        linear_combination -this
      rw [hfactor, mul_inv, ← mul_assoc, mul_comm (a.1 - b.1), mul_assoc,
        mul_inv_cancel₀ hsub1, mul_one]

lemma normalize_avoid_none {p : ℕ} [hp : Fact p.Prime]
    {S : Finset (ZMod p × ZMod p)} (hnc : ¬ IsCollinear S)
    {δ : Option (ZMod p)} (hδ : haveI : NeZero p := ⟨hp.out.ne_zero⟩; δ ∉ determinedDirs S) :
    haveI : NeZero p := ⟨hp.out.ne_zero⟩
    ∃ S' : Finset (ZMod p × ZMod p),
      S'.card = S.card ∧ ¬ IsCollinear S' ∧
      (determinedDirs S').card = (determinedDirs S).card ∧
      none ∉ determinedDirs S' := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  cases δ with
  | none => exact ⟨S, rfl, hnc, rfl, hδ⟩
  | some d₀ =>
    let S' := S.image (shearEquiv d₀)
    have hcard : S'.card = S.card :=
      Finset.card_image_of_injective S (shearEquiv d₀).injective
    have hdirs : determinedDirs S' = (determinedDirs S).image (shearDirEquiv d₀) := by
      ext μ
      rw [mem_determinedDirs_iff_pairDir, Finset.mem_image]
      constructor
      · rintro ⟨u, hu, v, hv, huv, hdir⟩
        rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
        have hab : a ≠ b := fun h => huv (by rw [h])
        rw [pairDir_shearEquiv d₀ hab] at hdir
        exact ⟨pairDir a b, pairDir_mem_determinedDirs ha hb hab, hdir⟩
      · rintro ⟨ν, hν, rfl⟩
        rcases mem_determinedDirs_iff_pairDir.mp hν with ⟨a, ha, b, hb, hab, rfl⟩
        exact ⟨shearEquiv d₀ a, Finset.mem_image_of_mem _ ha,
          shearEquiv d₀ b, Finset.mem_image_of_mem _ hb,
          fun h => hab ((shearEquiv d₀).injective h), pairDir_shearEquiv d₀ hab⟩
    have hnc' : ¬ IsCollinear S' := by
      intro hcol
      rw [isCollinear_iff_onLine] at hcol
      rcases hcol with ⟨μ, c, hμ⟩
      apply hnc
      rw [isCollinear_iff_onLine]
      cases μ with
      | none =>
        refine ⟨some d₀, c, fun a ha => ?_⟩
        exact hμ (shearEquiv d₀ a) (Finset.mem_image_of_mem _ ha)
      | some e =>
        by_cases he : e = 0
        · subst he
          refine ⟨none, c, fun a ha => ?_⟩
          have h := hμ (shearEquiv d₀ a) (Finset.mem_image_of_mem _ ha)
          simpa [OnLine, shearEquiv] using h
        · refine ⟨some (d₀ + e⁻¹), -e⁻¹ * c, fun a ha => ?_⟩
          have h := hμ (shearEquiv d₀ a) (Finset.mem_image_of_mem _ ha)
          dsimp [OnLine, shearEquiv] at h ⊢
          have hmul : e⁻¹ * (a.1 - e * (a.2 - d₀ * a.1)) = e⁻¹ * c := congr_arg (e⁻¹ * ·) h
          have heinv : e⁻¹ * e = 1 := inv_mul_cancel₀ he
          linear_combination -hmul - (a.2 - d₀ * a.1) * heinv
    have hnone : none ∉ determinedDirs S' := by
      rw [hdirs, Finset.mem_image]
      rintro ⟨ν, hν, heq⟩
      have hνeq : ν = some d₀ := by
        apply (shearDirEquiv d₀).injective
        simpa [shearDirEquiv] using heq
      rw [hνeq] at hν
      exact hδ hν
    exact ⟨S', hcard, hnc',
      by rw [hdirs, Finset.card_image_of_injective _ (shearDirEquiv d₀).injective], hnone⟩

/-! ## Polynomial Helpers for Rédei's Theorem -/

lemma prod_X_sub_C_eq_X_pow_sub_X (p : ℕ) [hp : Fact p.Prime] :
    (∏ c : ZMod p, (X - C c) : (ZMod p)[X]) = X ^ p - X := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set P : (ZMod p)[X] := ∏ c : ZMod p, (X - C c)
  have hP_monic : P.Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have hP_deg : P.natDegree = p := by
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp [ZMod.card p]
  have hdiff_deg : (P - (X ^ p - X)).natDegree < p := by
    by_cases h0 : P - (X ^ p - X) = 0
    · rw [h0, natDegree_zero]; exact hp.out.pos
    · have hle : (P - (X ^ p - X)).natDegree ≤ p := by
        calc (P - (X ^ p - X)).natDegree ≤ max P.natDegree (X ^ p - X : (ZMod p)[X]).natDegree :=
          natDegree_sub_le _ _
          _ ≤ max p (max (X ^ p : (ZMod p)[X]).natDegree (X : (ZMod p)[X]).natDegree) :=
              max_le_max hP_deg.le (natDegree_sub_le _ _)
          _ ≤ p := by
              have h2 := hp.out.two_le
              simp only [natDegree_X_pow, natDegree_X]
              omega
      have hcoeff_p : (P - (X ^ p - X)).coeff p = 0 := by
        rw [coeff_sub, coeff_sub, coeff_X_pow_self, coeff_X]
        have hp1 : p ≠ 1 := hp.out.ne_one
        rw [ite_eq_right hp1, sub_zero]
        have hPlc : P.coeff p = 1 :=
          (congr_arg P.coeff hP_deg.symm).trans hP_monic.leadingCoeff
        rw [hPlc, sub_self]
      have hne : (P - (X ^ p - X)).natDegree ≠ p := fun he =>
        leadingCoeff_ne_zero.mpr h0 (by rw [leadingCoeff, he, hcoeff_p])
      omega
  have hroot : ∀ c : ZMod p, (P - (X ^ p - X)).eval c = 0 := by
    intro c
    rw [eval_sub, eval_sub, eval_pow, eval_X, zmod_pow_prime c, sub_self, sub_zero]
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp)
  let e : Fin p ≃ ZMod p := (ZMod.finEquiv p).toEquiv
  have hdvd : (∏ i : Fin p, (X - C (e i))) ∣ (P - (X ^ p - X)) := by
    refine prod_X_sub_C_dvd_of_isUnit_sub p e (P - (X ^ p - X)) ?_ (fun i => hroot (e i))
    intro i j hij
    exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun h => hij (e.injective h)))
  have hprod_eq : (∏ i : Fin p, (X - C (e i))) = P :=
    Fintype.prod_equiv e _ _ (fun _ => rfl)
  rw [hprod_eq] at hdvd
  have hdiff0 : P - (X ^ p - X) = 0 := by
    by_contra hne
    obtain ⟨Q, hQ⟩ := hdvd
    have hQne : Q ≠ 0 := fun h0 => hne (by rw [hQ, h0, mul_zero])
    have hle : P.natDegree ≤ (P - (X ^ p - X)).natDegree := by
      rw [hQ, hP_monic.natDegree_mul' hQne]; exact Nat.le_add_right _ _
    omega
  exact sub_eq_zero.mp hdiff0

lemma X_add_C_pow_prime (p : ℕ) [hp : Fact p.Prime] (γ : ZMod p) :
    ((X + C γ : (ZMod p)[X]) ^ p) = X ^ p + C γ := by
  rw [add_pow]
  have hmid : ∀ k ∈ Finset.range (p + 1), k ≠ 0 → k ≠ p →
      X ^ k * (C γ : (ZMod p)[X]) ^ (p - k) * (p.choose k : (ZMod p)[X]) = 0 := by
    intro k hk hk0 hkp
    rw [Finset.mem_range] at hk
    have hdvd : p ∣ p.choose k := hp.out.dvd_choose_self hk0 (by omega)
    have hz : ((p.choose k : ℕ) : (ZMod p)[X]) = 0 := by
      rw [← C_eq_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd, C_0]
    rw [hz, mul_zero]
  have hsub : ({0, p} : Finset ℕ) ⊆ Finset.range (p + 1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hk ⊢
    rcases hk with rfl | rfl <;> omega
  have hsum : ∑ k ∈ Finset.range (p + 1),
    X ^ k * (C γ : (ZMod p)[X]) ^ (p - k) * (p.choose k : (ZMod p)[X]) =
      ∑ k ∈ ({0, p} : Finset ℕ),
        X ^ k * (C γ : (ZMod p)[X]) ^ (p - k) * (p.choose k : (ZMod p)[X]) := by
    symm
    refine Finset.sum_subset hsub ?_
    intro k hk hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hmid k hk hnot.1 hnot.2
  rw [hsum, Finset.sum_pair hp.out.ne_zero.symm]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    Nat.sub_self, Nat.choose_self, ← map_pow, zmod_pow_prime γ]
  ring

lemma redei_poly_deg_bound {p : ℕ} [Fact p.Prime] (f : ZMod p → ZMod p)
    (s : Finset (ZMod p)) :
    let P : ((ZMod p)[X])[X] :=
      ∏ a ∈ s, (X + C (C a * X - C (f a)))
    P.Monic ∧ P.natDegree = s.card ∧ ∀ k : ℕ, (P.coeff k).natDegree ≤ s.card - k := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨by simp, by simp, fun k => ?_⟩
    cases k <;> simp [coeff_one]
  | @insert a s has ih =>
    rcases ih with ⟨hM, hD, hC⟩
    set Q : ((ZMod p)[X])[X] := ∏ b ∈ s, (X + C (C b * X - C (f b)))
    set L : ((ZMod p)[X])[X] := X + C (C a * X - C (f a))
    have hprod : ∏ b ∈ insert a s, (X + C (C b * X - C (f b))) = L * Q :=
      Finset.prod_insert has
    have hLM : L.Monic := monic_X_add_C _
    have hLD : L.natDegree = 1 := natDegree_X_add_C _
    have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem has
    rw [hprod, hcard]
    refine ⟨hLM.mul hM, ?_, ?_⟩
    · rw [hLM.natDegree_mul hM, hLD, hD]; omega
    · intro k
      have hdeg_lin : (C a * X - C (f a) : (ZMod p)[X]).natDegree ≤ 1 := by
        calc (C a * X - C (f a)).natDegree
            ≤ max (C a * X).natDegree (C (f a)).natDegree := natDegree_sub_le _ _
          _ ≤ max ((C a).natDegree + X.natDegree) 0 := max_le_max natDegree_mul_le (by simp)
          _ ≤ 1 := by simp
      have hcoeff : (L * Q).coeff k = (X * Q).coeff k + (C a * X - C (f a)) * Q.coeff k := by
        dsimp [L]; rw [add_mul, coeff_add, coeff_C_mul]
      rw [hcoeff]
      cases k with
      | zero =>
        rw [coeff_X_mul_zero, zero_add]
        calc ((C a * X - C (f a)) * Q.coeff 0).natDegree
            ≤ (C a * X - C (f a)).natDegree + (Q.coeff 0).natDegree := natDegree_mul_le
          _ ≤ 1 + (s.card - 0) := Nat.add_le_add hdeg_lin (hC 0)
          _ = s.card + 1 - 0 := by omega
      | succ j =>
        rw [coeff_X_mul]
        calc (Q.coeff j + (C a * X - C (f a)) * Q.coeff (j + 1)).natDegree
            ≤ max (Q.coeff j).natDegree ((C a * X - C (f a)) * Q.coeff (j + 1)).natDegree :=
              natDegree_add_le _ _
          _ ≤ s.card + 1 - (j + 1) := by
              apply max_le
              · have := hC j; omega
              · by_cases hlt : s.card < j + 1
                · rw [coeff_eq_zero_of_natDegree_lt (by
                    omega : Q.natDegree < j + 1), mul_zero, natDegree_zero]
                  exact Nat.zero_le _
                · calc ((C a * X - C (f a)) * Q.coeff (j + 1)).natDegree
                      ≤ (C a * X - C (f a)).natDegree + (Q.coeff (j + 1)).natDegree :=
                        natDegree_mul_le
                    _ ≤ 1 + (s.card - (j + 1)) := Nat.add_le_add hdeg_lin (hC (j + 1))
                    _ = s.card + 1 - (j + 1) := by omega

lemma poly_eq_C_mul_of_monic_dvd_eq_deg {K : Type*} [Field K] {P Q : K[X]}
    (hM : P.Monic) (hdvd : P ∣ Q) (hQ0 : Q ≠ 0) (hdeg : P.natDegree = Q.natDegree) :
    Q = C Q.leadingCoeff * P := by
  obtain ⟨R, hR⟩ := hdvd
  have hR0 : R ≠ 0 := fun h => hQ0 (by rw [hR, h, mul_zero])
  have hRdeg : R.natDegree = 0 := by
    have h1 := hM.natDegree_mul' hR0
    rw [← hR] at h1
    omega
  have hRC : R = C (R.coeff 0) := eq_C_of_natDegree_eq_zero hRdeg
  have hlc : Q.leadingCoeff = R.coeff 0 := by
    conv_lhs => rw [hR, hRC]
    rw [mul_comm, leadingCoeff_mul, leadingCoeff_C, hM.leadingCoeff, mul_one]
  conv_lhs => rw [hR, hRC]
  rw [← hlc, mul_comm]


end BhuniaGoodSlopes

end

end Papers.bhunia_good_slopes
