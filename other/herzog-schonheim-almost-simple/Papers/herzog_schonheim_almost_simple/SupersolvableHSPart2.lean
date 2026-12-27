module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Complete Resolution of the Herzog-Schonheim Conjecture (Erdos Problem #274) for
All Finite Almost Simple Groups",
Hexagon 2612.01969v1 (2026), https://hexagonmath.org/2612.01969v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/herzog-schonheim-almost-simple-lean/tree/7719ab671bae327a550715d7b77bfc9793b1ef05
-/

public import Papers.herzog_schonheim_almost_simple.SupersolvableHSPart1

/-!
# Supersolvable Groups and Sylow Tower Herzog-Schonheim Descent (Part 2)
-/

namespace Papers.herzog_schonheim_almost_simple

@[expose] public section

open scoped Pointwise BigOperators

namespace QuotientHS

open CosetFiberHS

theorem hasHallTower_of_normal_sylow.{u}
    {G : Type u} [Group G] [Finite G] (P : Subgroup G) [P.Normal]
    (p e : ℕ) (hp : p.Prime) (he : 0 < e) (hP : Nat.card P = p ^ e)
    (hcop : ¬ p ∣ Nat.card (G ⧸ P))
    (htQ : HasHallTower (G ⧸ P)) : HasHallTower G := by
  classical
  suffices ∀ (Q : Type u) [Group Q] [Finite Q], HasHallTower Q →
      ∀ (G : Type u) [Group G] [Finite G] (P : Subgroup G) [P.Normal]
        (φ : (G ⧸ P) ≃* Q),
        Nat.card P = p ^ e → ¬ p ∣ Nat.card Q → HasHallTower G by
    exact this (G ⧸ P) htQ G P (MulEquiv.refl _) hP hcop
  intro Q _ _ ht
  induction ht with
  | one Q h1 =>
    intro G _ _ P _ φ hP_eq _
    have hcardQ : Nat.card (G ⧸ P) = 1 := by rw [Nat.card_congr φ.toEquiv, h1]
    have hGcard : Nat.card G = p ^ e := by
      have := Subgroup.card_mul_index P
      rw [Subgroup.index_eq_card, hcardQ, hP_eq, mul_one] at this; exact this.symm
    refine HasHallTower.step G (⊥ : Subgroup G) p e hp he ?_ ?_
      (HasHallTower.one (⊥ : Subgroup G) (by simp))
    · have hbot : Nat.card (G ⧸ (⊥ : Subgroup G)) = Nat.card G := by
        rw [← Subgroup.index_eq_card, Subgroup.index_bot]
      rw [hbot, hGcard]
    · simp [hp.ne_one]
  | step Q Mbar q f hq hf hQ_eq hMbar_ndvd _ ih =>
    intro G _ _ P _ φ hP_eq hcopQ
    have hqp : q ≠ p := by
      intro heq; subst heq
      apply hcopQ
      have hQmul : Nat.card (Q ⧸ Mbar) * Nat.card Mbar = Nat.card Q := by
        rw [← Subgroup.index_eq_card, mul_comm]; exact Subgroup.card_mul_index Mbar
      rw [← hQmul, hQ_eq]
      exact dvd_mul_of_dvd_left (dvd_pow_self q (ne_of_gt hf)) _
    let πP : G →* G ⧸ P := QuotientGroup.mk' P
    let M : Subgroup G := Mbar.comap (φ.toMonoidHom.comp πP)
    have : M.Normal := Subgroup.Normal.comap ‹Mbar.Normal› (φ.toMonoidHom.comp πP)
    have hP_le_M : P ≤ M := by
      intro x hx
      change φ (πP x) ∈ Mbar
      have h1 : πP x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
      rw [h1, map_one]; exact Mbar.one_mem
    let PM : Subgroup M := P.subgroupOf M
    have : PM.Normal := normal_subgroupOf P M
    have hcardPM : Nat.card PM = p ^ e := by
      have heq : Nat.card PM = Nat.card P := Nat.card_congr
        { toFun := fun x => ⟨x.val.val, x.property⟩
          invFun := fun y => ⟨⟨y.val, hP_le_M y.property⟩, y.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [heq, hP_eq]
    let ψ : M →* Mbar :=
      { toFun := fun x => ⟨φ (πP x.val), x.property⟩
        map_one' := by ext; simp
        map_mul' := fun x y => by ext; simp }
    have hψ_surj : Function.Surjective ψ := by
      rintro ⟨y, hy⟩
      obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective P (φ.symm y)
      refine ⟨⟨g, ?_⟩, ?_⟩
      · change φ (QuotientGroup.mk' P g) ∈ Mbar; rw [hg,
          MulEquiv.apply_symm_apply]; exact hy
      · ext; change φ (QuotientGroup.mk' P g) = y; rw [hg, MulEquiv.apply_symm_apply]
    have hψ_ker : ψ.ker = PM := by
      ext ⟨x, hx⟩
      change (⟨φ (πP x), hx⟩ : Mbar) = 1 ↔ x ∈ P
      rw [Subtype.ext_iff]
      change φ (πP x) = 1 ↔ x ∈ P
      rw [EmbeddingLike.map_eq_one_iff]
      exact QuotientGroup.eq_one_iff x
    let eM : (M ⧸ PM) ≃* Mbar :=
      (QuotientGroup.quotientMulEquivOfEq hψ_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj)
    have hcardM : Nat.card M = p ^ e * Nat.card Mbar := by
      have h1 : Nat.card (M ⧸ PM) * Nat.card PM = Nat.card M := by
        rw [← Subgroup.index_eq_card, mul_comm]; exact Subgroup.card_mul_index PM
      rw [Nat.card_congr eM.toEquiv, hcardPM, mul_comm] at h1
      exact h1.symm
    have hcardGM : Nat.card (G ⧸ M) = q ^ f := by
      have hG1 : Nat.card (G ⧸ M) * Nat.card M = Nat.card G := by
        rw [← Subgroup.index_eq_card, mul_comm]; exact Subgroup.card_mul_index M
      have hG2 : Nat.card Q * Nat.card P = Nat.card G := by
        rw [← Nat.card_congr φ.toEquiv, ← Subgroup.index_eq_card, mul_comm]
        exact Subgroup.card_mul_index P
      have hQmul : Nat.card (Q ⧸ Mbar) * Nat.card Mbar = Nat.card Q := by
        rw [← Subgroup.index_eq_card, mul_comm]; exact Subgroup.card_mul_index Mbar
      have hMpos : 0 < Nat.card M := Nat.card_pos
      apply Nat.eq_of_mul_eq_mul_right hMpos
      rw [hG1, ← hG2, ← hQmul, hQ_eq, hP_eq, hcardM]; ring
    have hq_ndvd_M : ¬ q ∣ Nat.card M := by
      rw [hcardM]
      intro hdvd
      rcases hq.dvd_mul.mp hdvd with h1 | h2
      · exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h1))
      · exact hMbar_ndvd h2
    have hp_ndvd_Mbar : ¬ p ∣ Nat.card Mbar := fun hdvd =>
      hcopQ (dvd_trans hdvd (Subgroup.card_subgroup_dvd_card Mbar))
    refine HasHallTower.step G M q f hq hf hcardGM hq_ndvd_M ?_
    exact ih M PM eM hcardPM hp_ndvd_Mbar

/-- Every group with a `HasSupersolvableTower` has a `HasHallTower`. -/
theorem hasSupersolvableTower_to_hasHallTower.{u}
    {G : Type u} [Group G] [Finite G] (hs : HasSupersolvableTower G) : HasHallTower G := by
  induction hs with
  | one G h1 => exact HasHallTower.one G h1
  | step G P p e hp he hP hQ_lt _ ih =>
    have hcop : ¬ p ∣ Nat.card (G ⧸ P) := by
      intro hdvd
      have hmem : p ∈ (Nat.card (G ⧸ P)).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hdvd, ne_of_gt (Nat.card_pos (α := G ⧸ P))⟩
      exact lt_irrefl p (hQ_lt p hmem)
    exact hasHallTower_of_normal_sylow P p e hp he hP hcop ih

/-- **Every finite group with a normal Sylow tower of supersolvable type satisfies
the Herzog–Schönheim Conjecture.** -/
theorem satisfiesHS_of_hasSupersolvableTower.{u, v}
    {G : Type u} [Group G] [Finite G] (hs : HasSupersolvableTower G) :
    SatisfiesHS.{u, v} G := by
  classical
  induction hs with
  | one G h1 =>
    have : Fintype G := Fintype.ofFinite G
    have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (by
      rw [← Nat.card_eq_fintype_card]; omega)
    exact satisfiesHS_of_subsingleton
  | step G P p e hp he hP hQ_lt hsQ ih =>
    have : Fintype (G ⧸ P) := Fintype.ofFinite (G ⧸ P)
    refine satisfiesHS_of_normal_pgroup_and_bound P p e hp he hP ih ?_
    intro ι J a L hJ hinj
    have hbound := coset_union_bound_of_hasHallTower
      (hasSupersolvableTower_to_hasHallTower hsQ) J a L hinj
    have heuler_lt : eulerProd (Nat.card (G ⧸ P)) < (p : ℚ) :=
      eulerProd_lt_of_primeFactors_lt hp.two_le hQ_lt
    have hW_pos : (0 : ℚ) < (Set.ncard (⋃ j ∈ J, a j • (L j : Set (G ⧸ P))) : ℚ) := by
      rw [card_coset_union_eq_finset]
      obtain ⟨j₀, hj₀⟩ := hJ
      exact_mod_cast (Finset.card_pos.mpr ⟨a j₀, Finset.mem_biUnion.mpr
        ⟨j₀, hj₀, Finset.mem_image.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, (L
        j₀).one_mem⟩, mul_one _⟩⟩⟩)
    exact lt_of_le_of_lt hbound (mul_lt_mul_of_pos_right heuler_lt hW_pos)

/-- Finite supersolvable groups (inductive chief-series characterization). -/
inductive IsSupersolvable.{u} : ∀ (G : Type u) [Group G] [Finite G], Prop
  | one (G : Type u) [Group G] [Finite G] (h : Nat.card G = 1) : IsSupersolvable G
  | step (G : Type u) [Group G] [Finite G] (N : Subgroup G) [N.Normal]
      (q : ℕ) (hq : q.Prime) (hN : Nat.card N = q)
      (ih : IsSupersolvable (G ⧸ N)) : IsSupersolvable G

/-- Transfer `IsSupersolvable` along a group isomorphism `G₁ ≃* G₂`. -/
theorem isSupersolvable_of_mulEquiv.{u, v} {G₁ : Type u} {G₂ : Type v}
    [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    (e : G₁ ≃* G₂) (hs : IsSupersolvable G₂) : IsSupersolvable G₁ := by
  classical
  induction hs generalizing G₁ with
  | one G₂ h1 =>
    exact IsSupersolvable.one G₁ (by rw [Nat.card_congr e.toEquiv, h1])
  | step G₂ N q hq hN _ ih =>
    let N₁ : Subgroup G₁ := N.comap e.toMonoidHom
    have : N₁.Normal := Subgroup.Normal.comap ‹N.Normal› e.toMonoidHom
    let eN : N₁ ≃* N :=
      { toFun := fun x => ⟨e x.val, x.property⟩
        invFun := fun y => ⟨e.symm y.val, by simp [N₁, y.property]⟩
        left_inv := fun _ => by ext; simp
        right_inv := fun _ => by ext; simp
        map_mul' := fun _ _ => by ext; simp }
    have hcardN₁ : Nat.card N₁ = q := (Nat.card_congr eN.toEquiv).trans hN
    let ψ : G₁ →* G₂ ⧸ N := (QuotientGroup.mk' N).comp e.toMonoidHom
    have hψ_surj : Function.Surjective ψ :=
      (QuotientGroup.mk'_surjective N).comp e.surjective
    have hψ_ker : ψ.ker = N₁ := by
      ext x; simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.mem_comap, N₁, ψ]
      exact QuotientGroup.eq_one_iff (e x)
    let eQ : (G₁ ⧸ N₁) ≃* (G₂ ⧸ N) :=
      (QuotientGroup.quotientMulEquivOfEq hψ_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj)
    exact IsSupersolvable.step G₁ N₁ q hq hcardN₁ (ih eQ)

/-- Every quotient of a finite supersolvable group is supersolvable. -/
theorem isSupersolvable_quotient.{u} {G : Type u} [Group G] [Finite G]
    (hs : IsSupersolvable G) (K : Subgroup G) [K.Normal] : IsSupersolvable (G ⧸ K) := by
  classical
  induction hs with
  | one G h1 =>
    refine IsSupersolvable.one (G ⧸ K) ?_
    have hdvd : Nat.card (G ⧸ K) ∣ Nat.card G := by
      rw [← Subgroup.index_eq_card]; exact ⟨Nat.card K, (Subgroup.index_mul_card K).symm⟩
    rw [h1] at hdvd
    exact Nat.eq_one_of_dvd_one hdvd
  | step G N q hq hN hsQN ih =>
    have : Fintype G := Fintype.ofFinite G
    by_cases hNK : N ≤ K
    · let Kbar : Subgroup (G ⧸ N) := K.map (QuotientGroup.mk' N)
      have : Kbar.Normal := normal_map_of_surjective K (QuotientGroup.mk'_surjective N)
      let ψ : G ⧸ N →* G ⧸ K := QuotientGroup.lift N (QuotientGroup.mk' K) (fun x hx =>
        (QuotientGroup.eq_one_iff x).mpr (hNK hx))
      have hψ_surj : Function.Surjective ψ := by
        intro y
        rcases QuotientGroup.mk'_surjective K y with ⟨g, rfl⟩
        exact ⟨QuotientGroup.mk' N g, rfl⟩
      have hψ_ker : ψ.ker = Kbar := by
        ext z
        rcases QuotientGroup.mk'_surjective N z with ⟨g, rfl⟩
        simp only [MonoidHom.mem_ker, Kbar, Subgroup.mem_map]
        change (g : G ⧸ K) = 1 ↔ ∃ a ∈ K, QuotientGroup.mk' N a = QuotientGroup.mk' N g
        rw [QuotientGroup.eq_one_iff]
        constructor
        · intro hg; exact ⟨g, hg, rfl⟩
        · rintro ⟨a, ha, hag⟩
          have hmemN : a⁻¹ * g ∈ N := (QuotientGroup.eq_one_iff _).mp (by
            change QuotientGroup.mk' N (a⁻¹ * g) = 1
            rw [map_mul, map_inv, hag, inv_mul_cancel])
          have hmul : a * (a⁻¹ * g) ∈ K := K.mul_mem ha (hNK hmemN)
          simpa using hmul
      let eQ : (G ⧸ K) ≃* ((G ⧸ N) ⧸ Kbar) :=
        ((QuotientGroup.quotientMulEquivOfEq hψ_ker.symm).trans
          (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj)).symm
      exact isSupersolvable_of_mulEquiv eQ (ih Kbar)
    · let Nbar : Subgroup (G ⧸ K) := N.map (QuotientGroup.mk' K)
      have : Nbar.Normal := normal_map_of_surjective N (QuotientGroup.mk'_surjective K)
      have hcardNbar : Nat.card Nbar = q := by
        have hfac := card_eq_card_map_mul_card_subgroupOf K N
        have hinter_dvd : Nat.card (N.subgroupOf K) ∣ q := by
          rw [← hN]; exact ⟨Nat.card Nbar, by rw [hfac, mul_comm]⟩
        rcases (Nat.dvd_prime hq).mp hinter_dvd with h1 | hq'
        · rw [h1, mul_one] at hfac; rw [← hfac, hN]
        · exfalso; apply hNK
          have heq : Nat.card (N.subgroupOf K) = Nat.card N := by rw [hq', hN]
          have hle_sub : (N.subgroupOf K).map K.subtype ≤ N := by
            rintro x ⟨y, hy, rfl⟩; exact hy
          have hcard_map : Nat.card ((N.subgroupOf K).map K.subtype) = Nat.card (N.subgroupOf K) :=
            Nat.card_congr (Equiv.ofBijective
              (fun y : N.subgroupOf K => (⟨y.val.val, ⟨y.val, y.property,
                rfl⟩⟩ : (N.subgroupOf K).map K.subtype))
              ⟨fun a b h => Subtype.ext (Subtype.ext (Subtype.mk.inj h)),
               fun ⟨_, y, hy, rfl⟩ => ⟨⟨y, hy⟩, rfl⟩⟩).symm
          have hsub : (N.subgroupOf K).map K.subtype = N :=
            Subgroup.eq_of_le_of_card_ge hle_sub (by omega)
          intro x hx
          rw [← hsub] at hx
          rcases hx with ⟨y, _, rfl⟩; exact y.property
      let Kbar : Subgroup (G ⧸ N) := K.map (QuotientGroup.mk' N)
      have : Kbar.Normal := normal_map_of_surjective K (QuotientGroup.mk'_surjective N)
      let φ₁ : G →* (G ⧸ K) ⧸ Nbar := (QuotientGroup.mk' Nbar).comp (QuotientGroup.mk' K)
      let φ₂ : G →* (G ⧸ N) ⧸ Kbar := (QuotientGroup.mk' Kbar).comp (QuotientGroup.mk' N)
      have hker_eq : φ₁.ker = φ₂.ker := by
        ext g
        simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, φ₁, φ₂]
        change (QuotientGroup.mk' K g : (G ⧸ K) ⧸ Nbar) = 1 ↔
          (QuotientGroup.mk' N g : (G ⧸ N) ⧸ Kbar) = 1
        rw [QuotientGroup.eq_one_iff, QuotientGroup.eq_one_iff]
        simp only [Nbar, Kbar, Subgroup.mem_map]
        constructor
        · rintro ⟨n, hn, hng⟩
          have hdiff : n⁻¹ * g ∈ K := (QuotientGroup.eq_one_iff _).mp (by
            change QuotientGroup.mk' K (n⁻¹ * g) = 1
            rw [map_mul, map_inv, hng, inv_mul_cancel])
          refine ⟨n⁻¹ * g, hdiff, ?_⟩
          have h1 : QuotientGroup.mk' N n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
          rw [map_mul, map_inv, h1, inv_one, one_mul]
        · rintro ⟨k, hk, hkg⟩
          have hdiff : k⁻¹ * g ∈ N := (QuotientGroup.eq_one_iff _).mp (by
            change QuotientGroup.mk' N (k⁻¹ * g) = 1
            rw [map_mul, map_inv, hkg, inv_mul_cancel])
          refine ⟨k⁻¹ * g, hdiff, ?_⟩
          have h1 : QuotientGroup.mk' K k = 1 := (QuotientGroup.eq_one_iff k).mpr hk
          rw [map_mul, map_inv, h1, inv_one, one_mul]
      have hsurj₁ : Function.Surjective φ₁ :=
        (QuotientGroup.mk'_surjective Nbar).comp (QuotientGroup.mk'_surjective K)
      have hsurj₂ : Function.Surjective φ₂ :=
        (QuotientGroup.mk'_surjective Kbar).comp (QuotientGroup.mk'_surjective N)
      let eQ : ((G ⧸ K) ⧸ Nbar) ≃* ((G ⧸ N) ⧸ Kbar) :=
        (QuotientGroup.quotientKerEquivOfSurjective φ₁ hsurj₁).symm.trans
          ((QuotientGroup.quotientMulEquivOfEq hker_eq).trans
            (QuotientGroup.quotientKerEquivOfSurjective φ₂ hsurj₂))
      exact IsSupersolvable.step (G ⧸ K) Nbar q hq hcardNbar (isSupersolvable_of_mulEquiv eQ
        (ih Kbar))

/-- Every subgroup of a finite supersolvable group is supersolvable. -/
theorem isSupersolvable_subgroup.{u} {G : Type u} [Group G] [Finite G]
    (hs : IsSupersolvable G) (H : Subgroup G) : IsSupersolvable H := by
  classical
  induction hs with
  | one G h1 =>
    refine IsSupersolvable.one H ?_
    have hdvd := Subgroup.card_subgroup_dvd_card H
    rw [h1] at hdvd
    exact Nat.eq_one_of_dvd_one hdvd
  | step G N q hq hN hsQN ih =>
    let HN : Subgroup H := N.subgroupOf H
    have : HN.Normal := normal_subgroupOf N H
    have hdvd : Nat.card HN ∣ q := by
      rw [← hN]
      have hle : (HN.map H.subtype) ≤ N := by rintro x ⟨y, hy, rfl⟩; exact hy
      have hcard_map : Nat.card (HN.map H.subtype) = Nat.card HN :=
        Nat.card_congr (Equiv.ofBijective (fun x : HN => (⟨x.val.val, ⟨x.val, x.property,
          rfl⟩⟩ : HN.map H.subtype))
          ⟨fun a b h => Subtype.ext (Subtype.ext (Subtype.mk.inj h)),
           fun ⟨_, y, hy, rfl⟩ => ⟨⟨y, hy⟩, rfl⟩⟩).symm
      rw [← hcard_map]
      have hdvd' : Nat.card ((HN.map H.subtype).subgroupOf N) ∣ Nat.card N :=
        Subgroup.card_subgroup_dvd_card _
      have heq_sub : Nat.card ((HN.map H.subtype).subgroupOf N) = Nat.card (HN.map H.subtype) :=
        Nat.card_congr
          { toFun := fun x => ⟨x.val.val, x.property⟩
            invFun := fun y => ⟨⟨y.val, hle y.property⟩, y.property⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rwa [heq_sub] at hdvd'
    let ψ : H →* H.map (QuotientGroup.mk' N) :=
      { toFun := fun x => ⟨QuotientGroup.mk' N x.val, ⟨x.val, x.property, rfl⟩⟩
        map_one' := by ext; simp
        map_mul' := fun x y => by ext; simp }
    have hψ_surj : Function.Surjective ψ := by
      rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
    have hψ_ker : ψ.ker = HN := by
      ext ⟨x, hx⟩
      simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, HN, ψ, Subtype.ext_iff,
        OneMemClass.coe_one]
      exact QuotientGroup.eq_one_iff x
    let eQ : (H ⧸ HN) ≃* H.map (QuotientGroup.mk' N) :=
      (QuotientGroup.quotientMulEquivOfEq hψ_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj)
    rcases (Nat.dvd_prime hq).mp hdvd with h1 | hq'
    · have : Fintype HN := Fintype.ofFinite HN
      have hbot : HN = ⊥ := by
        rw [Subgroup.eq_bot_iff_forall]
        intro x hx
        have : Subsingleton HN := Fintype.card_le_one_iff_subsingleton.mp (by
          rw [← Nat.card_eq_fintype_card]; omega)
        have : (⟨x, hx⟩ : HN) = 1 := Subsingleton.elim _ _
        exact congrArg Subtype.val this
      let eH : H ≃* H.map (QuotientGroup.mk' N) :=
        (QuotientGroup.quotientBot.symm).trans
          ((QuotientGroup.quotientMulEquivOfEq hbot.symm).trans eQ)
      exact isSupersolvable_of_mulEquiv eH (ih (H.map (QuotientGroup.mk' N)))
    · exact IsSupersolvable.step H HN q hq hq' (isSupersolvable_of_mulEquiv eQ (ih (H.map
      (QuotientGroup.mk' N))))

/-- Key 5-line Sylow centrality lemma: if `N ◁ K` has prime order `q` and `|K ⧸ N| = p^e`
with `p` prime and `q < p`, then `K` has a unique (hence characteristic/normal) Sylow
`p`-subgroup `P` of order `p^e`. -/
theorem exists_unique_sylow_of_prime_normal_lt.{u}
    {K : Type u} [Group K] [Finite K] (N : Subgroup K) [N.Normal]
    (q p e : ℕ) (hq : q.Prime) (hp : p.Prime) (hqlt : q < p)
    (hN : Nat.card N = q) (hKN : Nat.card (K ⧸ N) = p ^ e) :
    ∃ P : Subgroup K, P.Normal ∧ Nat.card P = p ^ e ∧
      ∀ Q : Subgroup K, Nat.card Q = p ^ e → Q = P := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have : Fintype N := Fintype.ofFinite N
  have : Fintype (K ⧸ N) := Fintype.ofFinite (K ⧸ N)
  have hKcard : Nat.card K = p ^ e * q := by
    have := Subgroup.card_mul_index N
    rw [Subgroup.index_eq_card, hKN, hN] at this; linarith
  have : Fact q.Prime := ⟨hq⟩
  have hN_cyc : IsCyclic N := isCyclic_of_prime_card hN
  have hN_comm : ∀ a b : N, a * b = b * a := fun a b => by
    obtain ⟨g, hg⟩ := hN_cyc.exists_generator
    rcases hg a with ⟨m, rfl⟩
    rcases hg b with ⟨n, rfl⟩
    rw [← zpow_add, ← zpow_add, add_comm]
  have hN_central : ∀ x ∈ N, ∀ k : K, k * x * k⁻¹ = x := by
    intro x hx
    let C : Subgroup K := Subgroup.centralizer {x}
    have : Fintype (K ⧸ C) := Fintype.ofFinite (K ⧸ C)
    have hN_le_C : N ≤ C := by
      intro y hy
      rw [Subgroup.mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz; subst z
      have hcomm := hN_comm ⟨x, hx⟩ ⟨y, hy⟩
      exact congrArg Subtype.val hcomm
    have hidx_dvd : C.index ∣ p ^ e := by
      have h1 := Subgroup.index_mul_card C
      have h2 := Subgroup.index_mul_card N
      rw [Subgroup.index_eq_card, hKN] at h2
      have hN_dvd_C : Nat.card N ∣ Nat.card C := by
        have heq : Nat.card (N.subgroupOf C) = Nat.card N := Nat.card_congr
          { toFun := fun a => ⟨a.val.val, a.property⟩
            invFun := fun b => ⟨⟨b.val, hN_le_C b.property⟩, b.property⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← heq]; exact Subgroup.card_subgroup_dvd_card _
      rcases hN_dvd_C with ⟨t, ht⟩
      have hmul : C.index * t * Nat.card N = p ^ e * Nat.card N := by
        calc
          C.index * t * Nat.card N = C.index * (Nat.card N * t) := by ring
          _ = C.index * Nat.card C := by rw [← ht]
          _ = Nat.card K := h1
          _ = p ^ e * Nat.card N := h2.symm
      exact ⟨t, (Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := N)) hmul).symm⟩
    by_cases hx1 : x = 1
    · intro k; subst hx1; simp
    · have hidx_le : C.index ≤ q - 1 := by
        let orb : Finset K := Finset.univ.image (fun k : K => k * x * k⁻¹)
        have horb_sub : orb ⊆ (Finset.univ.filter (· ∈ N)).erase 1 := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ‹N.Normal›.conj_mem x hx k⟩⟩
          intro h1
          have : k * x = k := by
            calc k * x = (k * x * k⁻¹) * k := by group
              _ = 1 * k := by rw [h1]
              _ = k := one_mul k
          exact hx1 (mul_left_cancel (a := k) (by simpa using this))
        have horb_le : orb.card ≤ q - 1 := by
          calc
            orb.card ≤ ((Finset.univ.filter (· ∈ N)).erase 1).card := Finset.card_le_card horb_sub
            _ = (Finset.univ.filter (· ∈ N)).card - 1 :=
                  Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ 1, N.one_mem⟩)
            _ = q - 1 := by rw [← hN, Nat.card_eq_fintype_card, Fintype.card_subtype]
        have hC_le_orb : C.index ≤ orb.card := by
          rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
          let f : (K ⧸ C) → K := fun z =>
            let k := Quotient.out z
            k * x * k⁻¹
          have hf_mem : ∀ z : K ⧸ C, f z ∈ orb := fun z =>
            Finset.mem_image.mpr ⟨Quotient.out z, Finset.mem_univ _, rfl⟩
          have hf_inj : Function.Injective f := by
            intro z₁ z₂ heq
            let k₁ := Quotient.out z₁
            let k₂ := Quotient.out z₂
            have hmemC : k₂⁻¹ * k₁ ∈ C := by
              rw [Subgroup.mem_centralizer_iff]
              intro z hz; rw [Set.mem_singleton_iff] at hz; subst z
              have hconj : k₁ * x * k₁⁻¹ = k₂ * x * k₂⁻¹ := heq
              calc
                x * (k₂⁻¹ * k₁) = k₂⁻¹ * (k₂ * x * k₂⁻¹) * k₁ := by group
                _ = k₂⁻¹ * (k₁ * x * k₁⁻¹) * k₁ := by rw [← hconj]
                _ = (k₂⁻¹ * k₁) * x := by group
            have hqeq : (k₁ : K ⧸ C) = (k₂ : K ⧸ C) :=
              QuotientGroup.eq.mpr (by
                have := C.inv_mem hmemC
                simpa [mul_inv_rev] using this)
            rw [← Quotient.out_eq z₁, ← Quotient.out_eq z₂]
            exact hqeq
          calc
            Fintype.card (K ⧸ C) = (Finset.univ.image f).card :=
              (Finset.card_image_of_injective Finset.univ hf_inj).symm
            _ ≤ orb.card := Finset.card_le_card (fun y hy => by
              rcases Finset.mem_image.mp hy with ⟨z, _, rfl⟩; exact hf_mem z)
        exact le_trans hC_le_orb horb_le
      rcases (Nat.dvd_prime_pow hp).mp hidx_dvd with ⟨a, _, ha⟩
      have ha0 : a = 0 := by
        by_contra hne
        have : p ≤ p ^ a := le_self_pow₀ (le_of_lt hp.one_lt) hne
        omega
      have hC_top : C = ⊤ := Subgroup.index_eq_one.mp (by rw [ha, ha0, pow_zero])
      intro k
      have hkC : k ∈ C := by rw [hC_top]; trivial
      have hcomm := Subgroup.mem_centralizer_iff.mp hkC x (Set.mem_singleton x)
      calc k * x * k⁻¹ = (x * k) * k⁻¹ := by rw [hcomm]
        _ = x := by group
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p K))
  have hPcard : Nat.card (P : Subgroup K) = p ^ e := by
    have h1 := P.card_eq_multiplicity
    rw [hKcard, Nat.factorization_mul (pow_ne_zero e hp.ne_zero) hq.ne_zero, add_apply,
        hp.factorization_pow, Finsupp.single_eq_same, hq.factorization,
        Finsupp.single_eq_of_ne (ne_of_lt hqlt).symm, add_zero] at h1
    exact h1
  have hP_norm : (P : Subgroup K).Normal := by
    constructor
    intro g hg k
    have hNP_card : (Finset.univ.filter (fun x : K => ∃ n ∈ N, ∃ h ∈ (P : Subgroup K),
      n * h = x)).card =
        Nat.card K := by
      let f : N × (P : Subgroup K) → K := fun p => p.1.val * p.2.val
      have hfinj : Function.Injective f := by
        rintro ⟨⟨n₁, hn₁⟩, ⟨h₁, hh₁⟩⟩ ⟨⟨n₂, hn₂⟩, ⟨h₂, hh₂⟩⟩ heq
        change n₁ * h₁ = n₂ * h₂ at heq
        have hmem : n₂⁻¹ * n₁ = h₂ * h₁⁻¹ := by
          calc n₂⁻¹ * n₁ = n₂⁻¹ * (n₁ * h₁) * h₁⁻¹ := by group
            _ = n₂⁻¹ * (n₂ * h₂) * h₁⁻¹ := by rw [heq]
            _ = h₂ * h₁⁻¹ := by group
        have hinN : h₂ * h₁⁻¹ ∈ N := hmem ▸ N.mul_mem (N.inv_mem hn₂) hn₁
        have hinP : h₂ * h₁⁻¹ ∈ (P : Subgroup K) := (P : Subgroup K).mul_mem hh₂
          ((P : Subgroup K).inv_mem hh₁)
        have hord1 : orderOf (h₂ * h₁⁻¹) ∣ q := by rw [← hN]; exact orderOf_dvd_card_of_mem hinN
        have hord2 : orderOf (h₂ * h₁⁻¹) ∣ p ^ e := by
          rw [← hPcard]; exact orderOf_dvd_card_of_mem hinP
        have hcop : Nat.Coprime q (p ^ e) := (hq.coprime_iff_not_dvd.mpr (by
          intro h; exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
            (ne_of_lt hqlt))).pow_right e
        have hord_one : orderOf (h₂ * h₁⁻¹) = 1 :=
          Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hord1 hord2)
        have heq1 : h₂ * h₁⁻¹ = 1 := orderOf_eq_one_iff.mp hord_one
        have hh_eq : h₁ = h₂ := by
          calc h₁ = 1 * h₁ := (one_mul _).symm
            _ = (h₂ * h₁⁻¹) * h₁ := by rw [heq1]
            _ = h₂ := by group
        have hn_eq : n₁ = n₂ := mul_right_cancel (hh_eq ▸ heq)
        ext <;> assumption
      have himg : Finset.univ.image f =
          Finset.univ.filter (fun x : K => ∃ n ∈ N, ∃ h ∈ (P : Subgroup K), n * h = x) := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
          Prod.exists, Subtype.exists, f]
        exact ⟨fun ⟨a, ha, b, hb, h⟩ => ⟨a, ha, b, hb, h⟩, fun ⟨a, ha, b, hb, h⟩ => ⟨a, ha, b, hb,
          h⟩⟩
      rw [← himg, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_prod,
          ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hN, hPcard, hKcard, mul_comm]
    have hk_mem : k ∈ Finset.univ.filter (fun x : K => ∃ n ∈ N, ∃ h ∈ (P : Subgroup K),
      n * h = x) := by
      have heq_univ : Finset.univ.filter (fun x : K => ∃ n ∈ N, ∃ h ∈ (P : Subgroup K),
        n * h = x) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [hNP_card, Nat.card_eq_fintype_card])
      rw [heq_univ]; exact Finset.mem_univ k
    rcases (Finset.mem_filter.mp hk_mem).2 with ⟨n, hn, h, hh, rfl⟩
    have hcomm : (h * g * h⁻¹) * n = n * (h * g * h⁻¹) := by
      have hc := hN_central n hn (h * g * h⁻¹)
      calc (h * g * h⁻¹) * n = ((h * g * h⁻¹) * n * (h * g * h⁻¹)⁻¹) * (h * g * h⁻¹) := by group
        _ = n * (h * g * h⁻¹) := by rw [hc]
    have hres : (n * h) * g * (n * h)⁻¹ = h * g * h⁻¹ := by
      calc (n * h) * g * (n * h)⁻¹ = n * (h * g * h⁻¹) * n⁻¹ := by group
        _ = (h * g * h⁻¹) * n * n⁻¹ := by rw [← hcomm]
        _ = h * g * h⁻¹ := by group
    rw [hres]
    exact (P : Subgroup K).mul_mem ((P : Subgroup K).mul_mem hh hg) ((P : Subgroup K).inv_mem hh)
  refine ⟨P, hP_norm, hPcard, ?_⟩
  intro Q hQcard
  have hQ_le : Q ≤ P := by
    intro x hx
    have hordQ : orderOf x ∣ p ^ e := by rw [← hQcard]; exact orderOf_dvd_card_of_mem hx
    have hordbar : orderOf (QuotientGroup.mk' (P : Subgroup K) x) ∣ q := by
      have hcardKP : Nat.card (K ⧸ (P : Subgroup K)) = q := by
        have := Subgroup.card_mul_index (P : Subgroup K)
        rw [Subgroup.index_eq_card, hPcard, hKcard] at this
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos e) (by linarith)
      rw [← hcardKP]; exact orderOf_dvd_natCard _
    have hord_dvd : orderOf (QuotientGroup.mk' (P : Subgroup K) x) ∣ p ^ e :=
      dvd_trans (orderOf_map_dvd _ x) hordQ
    have hcop : Nat.Coprime (p ^ e) q := (hp.coprime_iff_not_dvd.mpr (by
      intro h; exact absurd ((Nat.prime_dvd_prime_iff_eq hp hq).mp h) (ne_of_gt hqlt))).pow_left e
    have h1 : QuotientGroup.mk' (P : Subgroup K) x = 1 :=
      orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hord_dvd hordbar))
    exact (QuotientGroup.eq_one_iff x).mp h1
  exact Subgroup.eq_of_le_of_card_ge hQ_le (by rw [hQcard, hPcard])

/-- Helper: maximal prime factor of any `n > 1`. -/
theorem exists_max_primeFactor {n : ℕ} (hn : 1 < n) :
    ∃ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q ≤ p := by
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hn
  exact Finset.exists_max_image n.primeFactors id hne

private lemma lift_normal_sylow_of_lt.{u}
    {G : Type u} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (Pbar : Subgroup (G ⧸ N)) [Pbar.Normal]
    (q p e' : ℕ) (hq : q.Prime) (hp : p.Prime) (hqlt : q < p)
    (hN : Nat.card N = q) (hPbar : Nat.card Pbar = p ^ e') :
    ∃ P : Subgroup G, P.Normal ∧ Nat.card P = p ^ e' := by
  let K : Subgroup G := Pbar.comap (QuotientGroup.mk' N)
  have : K.Normal := Subgroup.Normal.comap ‹Pbar.Normal› (QuotientGroup.mk' N)
  have hN_le_K : N ≤ K := fun x hx => by
    change (x : G ⧸ N) ∈ Pbar
    rw [(QuotientGroup.eq_one_iff x).mpr hx]; exact Pbar.one_mem
  let NK : Subgroup K := N.subgroupOf K
  have : NK.Normal := normal_subgroupOf N K
  have hcardNK : Nat.card NK = q := by
    have heq : Nat.card NK = Nat.card N := Nat.card_congr
      { toFun := fun x => ⟨x.val.val, x.property⟩
        invFun := fun y => ⟨⟨y.val, hN_le_K y.property⟩, y.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [heq, hN]
  have hcardKNK : Nat.card (K ⧸ NK) = p ^ e' := by
    have hfac := card_eq_card_map_mul_card_subgroupOf N K
    have hmap : K.map (QuotientGroup.mk' N) = Pbar :=
      Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) Pbar
    have hinter : Nat.card (K.subgroupOf N) = q := by
      have htop : K.subgroupOf N = ⊤ := by
        ext x; simp [Subgroup.mem_subgroupOf, hN_le_K x.property]
      rw [htop, Subgroup.card_top, hN]
    rw [hmap, hPbar, hinter] at hfac
    have hmul : Nat.card (K ⧸ NK) * q = p ^ e' * q := by
      have := Subgroup.card_mul_index NK
      rw [Subgroup.index_eq_card, hcardNK, hfac] at this; linarith
    exact Nat.eq_of_mul_eq_mul_right hq.pos hmul
  obtain ⟨PK, _, hPK_card, hPK_uniq⟩ :=
    exists_unique_sylow_of_prime_normal_lt NK q p e' hq hp hqlt hcardNK hcardKNK
  let P : Subgroup G := PK.map K.subtype
  have hP_card : Nat.card P = p ^ e' := by
    have heq : Nat.card P = Nat.card PK := Nat.card_congr
      (Equiv.ofBijective (fun x : PK => (⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩ : P))
        ⟨fun a b h => Subtype.ext (Subtype.ext (Subtype.mk.inj h)),
         fun ⟨_, y, hy, rfl⟩ => ⟨⟨y, hy⟩, rfl⟩⟩).symm
    rw [heq, hPK_card]
  have hP_norm : P.Normal := by
    constructor
    intro x hx g
    let QK : Subgroup K :=
      { carrier := {y : K | g⁻¹ * y.val * g ∈ P}
        mul_mem' := fun {a b} ha hb => by
          change g⁻¹ * (a.val * b.val) * g ∈ P
          have h1 : g⁻¹ * (a.val * b.val) * g = (g⁻¹ * a.val * g) * (g⁻¹ * b.val * g) := by group
          rw [h1]; exact P.mul_mem ha hb
        one_mem' := by change g⁻¹ * 1 * g ∈ P; simp [P.one_mem]
        inv_mem' := fun {a} ha => by
          change g⁻¹ * a.val⁻¹ * g ∈ P
          have h1 : g⁻¹ * a.val⁻¹ * g = (g⁻¹ * a.val * g)⁻¹ := by group
          rw [h1]; exact P.inv_mem ha }
    have hQK_card : Nat.card QK = p ^ e' := by
      rw [← hP_card]
      refine Nat.card_congr
        { toFun := fun y => ⟨g⁻¹ * y.val.val * g, y.property⟩
          invFun := fun z => ⟨⟨g * z.val * g⁻¹, by
            have hzK : z.val ∈ K := by rcases z.property with ⟨w, _, hw⟩; exact hw ▸ w.property
            exact ‹K.Normal›.conj_mem z.val hzK g⟩, by
            change g⁻¹ * (g * z.val * g⁻¹) * g ∈ P
            simp [mul_assoc, z.property]⟩
          left_inv := fun y => by ext; simp [mul_assoc]
          right_inv := fun z => by ext; simp [mul_assoc] }
    have hQK_eq : QK = PK := hPK_uniq QK hQK_card
    have hxK : x ∈ K := by rcases hx with ⟨w, _, rfl⟩; exact w.property
    have hgxK : g * x * g⁻¹ ∈ K := ‹K.Normal›.conj_mem x hxK g
    have hmemQK : (⟨g * x * g⁻¹, hgxK⟩ : K) ∈ QK := by
      change g⁻¹ * (g * x * g⁻¹) * g ∈ P
      simpa [mul_assoc] using hx
    rw [hQK_eq] at hmemQK
    exact ⟨⟨g * x * g⁻¹, hgxK⟩, hmemQK, rfl⟩
  exact ⟨P, hP_norm, hP_card⟩

/-- **Every finite supersolvable group admits a normal Sylow tower of supersolvable type.** -/
theorem isSupersolvable_hasSupersolvableTower.{u} :
    ∀ (n : ℕ) (G : Type u) [Group G] [Finite G],
      Nat.card G = n → IsSupersolvable G → HasSupersolvableTower G := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hcard hs
    have : Fintype G := Fintype.ofFinite G
    by_cases hn1 : n ≤ 1
    · have h1 : Nat.card G = 1 := by have hpos : 0 < Nat.card G := Nat.card_pos; omega
      exact HasSupersolvableTower.one G h1
    · have hgt1 : 1 < Nat.card G := by omega
      cases hs with
      | one _ h1 => omega
      | step _ N q hq hN hsQN =>
        obtain ⟨p, hp_mem, hp_max⟩ := exists_max_primeFactor hgt1
        have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
        have hp_dvd : p ∣ Nat.card G := Nat.dvd_of_mem_primeFactors hp_mem
        have hGmul : Nat.card (G ⧸ N) * q = Nat.card G := by
          have := Subgroup.card_mul_index N
          rw [Subgroup.index_eq_card, hN] at this; linarith
        have hQlt_card : Nat.card (G ⧸ N) < n := by
          have hpos : 0 < Nat.card (G ⧸ N) := Nat.card_pos
          have hq2 : 2 ≤ q := hq.two_le
          nlinarith
        have htQ : HasSupersolvableTower (G ⧸ N) := ih (Nat.card (G ⧸ N)) hQlt_card (G ⧸ N) rfl hsQN
        have hq_le_p : q ≤ p := hp_max q (Nat.mem_primeFactors.mpr ⟨hq,
          by rw [← hGmul]; exact dvd_mul_left q _, by omega⟩)
        by_cases hqp : q = p
        · have hN_p : Nat.card N = p := hN.trans hqp
          by_cases hpQ : p ∣ Nat.card (G ⧸ N)
          · cases htQ with
            | one _ h1 => rw [h1] at hpQ; exact absurd (Nat.eq_one_of_dvd_one hpQ) hp.ne_one
            | step _ Pbar p' e' hp' he' hPbar hQbar_lt htQbar =>
              have hp'_eq : p' = p := by
                have hp'_dvd_Q : p' ∣ Nat.card (G ⧸ N) := by
                  have hsub := Subgroup.card_subgroup_dvd_card Pbar
                  rw [hPbar] at hsub
                  exact dvd_trans (dvd_pow_self p' (ne_of_gt he')) hsub
                have h1 : p' ≤ p := hp_max p' (Nat.mem_primeFactors.mpr
                  ⟨hp', dvd_trans hp'_dvd_Q (by rw [← hGmul]; exact dvd_mul_right _ _), by omega⟩)
                by_contra hne
                have hlt : p' < p := by omega
                have hpmem : p ∈ (Nat.card ((G ⧸ N) ⧸ Pbar)).primeFactors := by
                  refine Nat.mem_primeFactors.mpr ⟨hp, ?_,
                    ne_of_gt (Nat.card_pos (α := (G ⧸ N) ⧸ Pbar))⟩
                  have hmul : Nat.card ((G ⧸ N) ⧸ Pbar) * p' ^ e' = Nat.card (G ⧸ N) := by
                    have := Subgroup.card_mul_index Pbar
                    rw [Subgroup.index_eq_card, hPbar] at this; linarith
                  rw [← hmul] at hpQ
                  rcases hp.dvd_mul.mp hpQ with hd | hd
                  · exact hd
                  · exact absurd ((Nat.prime_dvd_prime_iff_eq hp hp').mp (hp.dvd_of_dvd_pow hd))
                      (ne_of_gt hlt)
                exact not_lt_of_gt hlt (hQbar_lt p hpmem)
              subst p'
              let P : Subgroup G := Pbar.comap (QuotientGroup.mk' N)
              have : P.Normal := Subgroup.Normal.comap ‹Pbar.Normal› (QuotientGroup.mk' N)
              have hP_card : Nat.card P = p ^ (e' + 1) := by
                have hN_le_P : N ≤ P := fun x hx => by
                  change (x : G ⧸ N) ∈ Pbar
                  rw [(QuotientGroup.eq_one_iff x).mpr hx]; exact Pbar.one_mem
                have hfac := card_eq_card_map_mul_card_subgroupOf N P
                have hmap : P.map (QuotientGroup.mk' N) = Pbar :=
                  Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) Pbar
                have hinter : Nat.card (P.subgroupOf N) = p := by
                  have htop : P.subgroupOf N = ⊤ := by
                    ext x; simp [Subgroup.mem_subgroupOf, hN_le_P x.property]
                  rw [htop, Subgroup.card_top, hN_p]
                rw [hmap, hPbar, hinter] at hfac
                rw [hfac, pow_succ]
              let φ : G →* (G ⧸ N) ⧸ Pbar := (QuotientGroup.mk' Pbar).comp (QuotientGroup.mk' N)
              have hφ_surj : Function.Surjective φ :=
                (QuotientGroup.mk'_surjective Pbar).comp (QuotientGroup.mk'_surjective N)
              have hφ_ker : φ.ker = P := by
                ext x; simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.mem_comap, P, φ]
                exact QuotientGroup.eq_one_iff _
              let eQ : (G ⧸ P) ≃* ((G ⧸ N) ⧸ Pbar) :=
                (QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans
                  (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)
              have hcard_eq : Nat.card (G ⧸ P) = Nat.card
                ((G ⧸ N) ⧸ Pbar) := Nat.card_congr eQ.toEquiv
              have hGP_lt_n : Nat.card (G ⧸ P) < n := by
                have h1 : Nat.card (G ⧸ P) * Nat.card P = Nat.card G := by
                  rw [← Subgroup.index_eq_card, mul_comm]; exact Subgroup.card_mul_index P
                have hpos : 0 < Nat.card (G ⧸ P) := Nat.card_pos
                have hP2 : 2 ≤ Nat.card P := by
                  rw [hP_card]; exact le_trans hp.two_le (le_self_pow₀ (le_of_lt hp.one_lt)
                    (by omega))
                nlinarith
              refine HasSupersolvableTower.step G P p (e' + 1) hp (by omega) hP_card
                (by rwa [hcard_eq]) ?_
              exact ih (Nat.card (G ⧸ P)) hGP_lt_n (G ⧸ P) rfl
                (isSupersolvable_quotient (IsSupersolvable.step G N p hp hN_p hsQN) P)
          · refine HasSupersolvableTower.step G N p 1 hp (by omega) (by rw [hN_p, pow_one]) ?_ htQ
            intro r hr
            have hr_le : r ≤ p := hp_max r (Nat.mem_primeFactors.mpr
              ⟨Nat.prime_of_mem_primeFactors hr,
               dvd_trans (Nat.dvd_of_mem_primeFactors hr)
                 (by rw [← hGmul]; exact dvd_mul_right _ _),
               by omega⟩)
            have hr_ne : r ≠ p := fun heq => hpQ (heq ▸ Nat.dvd_of_mem_primeFactors hr)
            omega
        · have hqlt : q < p := by omega
          have hpQ : p ∣ Nat.card (G ⧸ N) := by
            rw [← hGmul] at hp_dvd
            rcases hp.dvd_mul.mp hp_dvd with hd | hd
            · exact hd
            · exact absurd ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd) (ne_of_gt hqlt)
          cases htQ with
          | one _ h1 => rw [h1] at hpQ; exact absurd (Nat.eq_one_of_dvd_one hpQ) hp.ne_one
          | step _ Pbar p' e' hp' he' hPbar hQbar_lt _ =>
            have hp'_eq : p' = p := by
              have hp'_dvd_Q : p' ∣ Nat.card (G ⧸ N) := by
                have hsub := Subgroup.card_subgroup_dvd_card Pbar
                rw [hPbar] at hsub
                exact dvd_trans (dvd_pow_self p' (ne_of_gt he')) hsub
              have h1 : p' ≤ p := hp_max p' (Nat.mem_primeFactors.mpr
                ⟨hp', dvd_trans hp'_dvd_Q (by rw [← hGmul]; exact dvd_mul_right _ _), by omega⟩)
              by_contra hne
              have hlt : p' < p := by omega
              have hpmem : p ∈ (Nat.card ((G ⧸ N) ⧸ Pbar)).primeFactors := by
                refine Nat.mem_primeFactors.mpr ⟨hp, ?_,
                  ne_of_gt (Nat.card_pos (α := (G ⧸ N) ⧸ Pbar))⟩
                have hmul : Nat.card ((G ⧸ N) ⧸ Pbar) * p' ^ e' = Nat.card (G ⧸ N) := by
                  have := Subgroup.card_mul_index Pbar
                  rw [Subgroup.index_eq_card, hPbar] at this; linarith
                rw [← hmul] at hpQ
                rcases hp.dvd_mul.mp hpQ with hd | hd
                · exact hd
                · exact absurd ((Nat.prime_dvd_prime_iff_eq hp hp').mp (hp.dvd_of_dvd_pow hd))
                    (ne_of_gt hlt)
              exact not_lt_of_gt hlt (hQbar_lt p hpmem)
            subst p'
            obtain ⟨P, hP_norm, hP_card⟩ :=
              lift_normal_sylow_of_lt N Pbar q p e' hq hp hqlt hN hPbar
            have hGP_lt : ∀ r ∈ (Nat.card (G ⧸ P)).primeFactors, r < p := by
              intro r hr
              have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr
              have hr_dvd_GP : r ∣ Nat.card (G ⧸ P) := Nat.dvd_of_mem_primeFactors hr
              have hGP_mul : Nat.card (G ⧸ P) * p ^ e' = Nat.card G := by
                have := Subgroup.card_mul_index P
                rw [Subgroup.index_eq_card, hP_card] at this; linarith
              have hr_le : r ≤ p := hp_max r (Nat.mem_primeFactors.mpr
                ⟨hr_p, dvd_trans hr_dvd_GP (by rw [← hGP_mul]; exact dvd_mul_right _ _), by omega⟩)
              have hr_ne : r ≠ p := by
                intro heq; subst r
                have hQmul : Nat.card ((G ⧸ N) ⧸ Pbar) * p ^ e' = Nat.card (G ⧸ N) := by
                  have := Subgroup.card_mul_index Pbar
                  rw [Subgroup.index_eq_card, hPbar] at this; linarith
                have heq_cards : Nat.card (G ⧸ P) = Nat.card ((G ⧸ N) ⧸ Pbar) * q := by
                  apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos e')
                  calc
                    Nat.card (G ⧸ P) * p ^ e' = Nat.card G := hGP_mul
                    _ = Nat.card (G ⧸ N) * q := hGmul.symm
                    _ = (Nat.card ((G ⧸ N) ⧸ Pbar) * p ^ e') * q := by rw [hQmul]
                    _ = (Nat.card ((G ⧸ N) ⧸ Pbar) * q) * p ^ e' := by ring
                rw [heq_cards] at hr_dvd_GP
                rcases hp.dvd_mul.mp hr_dvd_GP with h1 | h2
                · exact lt_irrefl p (hQbar_lt p (Nat.mem_primeFactors.mpr
                    ⟨hp, h1, ne_of_gt (Nat.card_pos (α := (G ⧸ N) ⧸ Pbar))⟩))
                · exact absurd ((Nat.prime_dvd_prime_iff_eq hp hq).mp h2) (ne_of_gt hqlt)
              omega
            have hGP_lt_n : Nat.card (G ⧸ P) < n := by
              have h1 : Nat.card (G ⧸ P) * Nat.card P = Nat.card G := by
                rw [← Subgroup.index_eq_card, mul_comm]; exact Subgroup.card_mul_index P
              have hpos : 0 < Nat.card (G ⧸ P) := Nat.card_pos
              have hP2 : 2 ≤ Nat.card P := by
                rw [hP_card]; exact le_trans hp.two_le (le_self_pow₀ (le_of_lt hp.one_lt)
                  (ne_of_gt he'))
              nlinarith
            refine HasSupersolvableTower.step G P p e' hp he' hP_card hGP_lt ?_
            exact ih (Nat.card (G ⧸ P)) hGP_lt_n (G ⧸ P) rfl
              (isSupersolvable_quotient (IsSupersolvable.step G N q hq hN hsQN) P)

/-- **Theorem Q1 (Self-Contained Herzog–Schönheim for ALL Finite Supersolvable Groups):**
Every finite supersolvable group satisfies the Herzog–Schönheim Conjecture. -/
theorem satisfiesHS_of_isSupersolvable.{u, v}
    {G : Type u} [Group G] [Finite G] (hs : IsSupersolvable G) :
    SatisfiesHS.{u, v} G :=
  satisfiesHS_of_hasSupersolvableTower
    (isSupersolvable_hasSupersolvableTower (Nat.card G) G rfl hs)

/-- Every finite abelian group is supersolvable. -/
theorem isSupersolvable_of_commGroup.{u} :
    ∀ (n : ℕ) (G : Type u) [CommGroup G] [Finite G],
      Nat.card G = n → IsSupersolvable G := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hcard
    have : Fintype G := Fintype.ofFinite G
    by_cases hn1 : n ≤ 1
    · have h1 : Nat.card G = 1 := by have := Nat.card_pos (α := G); omega
      exact IsSupersolvable.one G h1
    · obtain ⟨q, hq, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.card G ≠ 1)
      have : Fact q.Prime := ⟨hq⟩
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card (G := G) q
        (by rw [← Nat.card_eq_fintype_card]; exact hq_dvd)
      let N : Subgroup G := Subgroup.zpowers x
      have hN_card : Nat.card N = q := by rw [Nat.card_zpowers, hx]
      have hQ_lt : Nat.card (G ⧸ N) < n := by
        have hmul : Nat.card (G ⧸ N) * q = Nat.card G := by
          have := Subgroup.card_mul_index N; rw [Subgroup.index_eq_card, hN_card] at this; linarith
        have hpos : 0 < Nat.card (G ⧸ N) := Nat.card_pos
        have hq2 : 2 ≤ q := hq.two_le
        nlinarith
      exact IsSupersolvable.step G N q hq hN_card (ih (Nat.card (G ⧸ N)) hQ_lt (G ⧸ N) rfl)

/-- Every finite abelian group satisfies the Herzog–Schönheim Conjecture. -/
theorem satisfiesHS_of_commGroup.{u, v} (G : Type u) [CommGroup G] [Finite G] :
    SatisfiesHS.{u, v} G :=
  satisfiesHS_of_isSupersolvable (isSupersolvable_of_commGroup (Nat.card G) G rfl)

/-- Every finite cyclic-by-abelian group (`C ◁ G` cyclic, `G ⧸ C` abelian) is supersolvable. -/
theorem isSupersolvable_of_cyclic_by_abelian.{u} :
    ∀ (n : ℕ) (G : Type u) [Group G] [Finite G],
      Nat.card G = n →
      (∃ (C : Subgroup G) (_ : C.Normal), IsCyclic C ∧ ∀ a b : G ⧸ C, a * b = b * a) →
      IsSupersolvable G := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hcard ⟨C, hC_norm, hC_cyc, hGC_comm⟩
    have : Fintype G := Fintype.ofFinite G
    have : Fintype C := Fintype.ofFinite C
    by_cases hC1 : Nat.card C ≤ 1
    · have hCbot : C = ⊥ := by
        rw [Subgroup.eq_bot_iff_forall]
        intro x hx
        have : Subsingleton C := Fintype.card_le_one_iff_subsingleton.mp (by
          rw [← Nat.card_eq_fintype_card]; omega)
        exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : C) 1)
      have hGcomm : ∀ a b : G, a * b = b * a := by
        intro a b
        have hq := hGC_comm (QuotientGroup.mk' C a) (QuotientGroup.mk' C b)
        rw [← map_mul, ← map_mul] at hq
        have hmem : (b * a)⁻¹ * (a * b) ∈ C := (QuotientGroup.eq_one_iff _).mp (by
          change QuotientGroup.mk' C ((b * a)⁻¹ * (a * b)) = 1
          rw [map_mul, map_inv, hq, inv_mul_cancel])
        rw [hCbot, Subgroup.mem_bot] at hmem
        calc a * b = (b * a) * ((b * a)⁻¹ * (a * b)) := by group
          _ = (b * a) * 1 := by rw [hmem]
          _ = b * a := mul_one _
      let : CommGroup G := { ‹Group G› with mul_comm := hGcomm }
      exact isSupersolvable_of_commGroup n G hcard
    · obtain ⟨q, hq, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.card C ≠ 1)
      obtain ⟨g, hg⟩ := hC_cyc.exists_generator
      have hord_g : orderOf g = Nat.card C := by
        rw [← Nat.card_zpowers]
        have htop : Subgroup.zpowers g = ⊤ := by ext x; simp [hg x]
        rw [htop, Subgroup.card_top]
      let x : C := g ^ (Nat.card C / q)
      have hord_x : orderOf x = q := by
        rw [orderOf_pow, hord_g]
        have hmul : q * (Nat.card C / q) = Nat.card C := Nat.mul_div_cancel' hq_dvd
        have hgcd : Nat.gcd (Nat.card C) (Nat.card C / q) = Nat.card C / q :=
          Nat.gcd_eq_right ⟨q, by linarith⟩
        rw [hgcd]
        have hpos : 0 < Nat.card C / q := Nat.div_pos (Nat.le_of_dvd (by omega) hq_dvd) hq.pos
        exact Nat.div_eq_of_eq_mul_left hpos hmul.symm
      let N : Subgroup G := (Subgroup.zpowers x).map C.subtype
      have hN_card : Nat.card N = q := by
        have heq : Nat.card N = Nat.card (Subgroup.zpowers x) := Nat.card_congr
          (Equiv.ofBijective
            (fun y : Subgroup.zpowers x => (⟨y.val.val, ⟨y.val, y.property, rfl⟩⟩ : N))
            ⟨fun a b h => Subtype.ext (Subtype.ext (Subtype.mk.inj h)),
             fun ⟨_, y, hy, rfl⟩ => ⟨⟨y, hy⟩, rfl⟩⟩).symm
        rw [heq, Nat.card_zpowers, hord_x]
      have hN_char : ∀ y : C, y ^ q = 1 → y ∈ Subgroup.zpowers x := by
        intro y hy
        rcases hg y with ⟨k, rfl⟩
        have hzk : g ^ (k * (q : ℤ)) = 1 := by
          rw [zpow_mul, zpow_natCast]; exact hy
        have hdvd1 : (Nat.card C : ℤ) ∣ k * (q : ℤ) := by
          rw [← hord_g]
          exact orderOf_dvd_iff_zpow_eq_one.mpr hzk
        have hdiv_dvd : ((Nat.card C / q : ℕ) : ℤ) ∣ k := by
          have h2 : (Nat.card C : ℤ) = ((Nat.card C / q : ℕ) : ℤ) * (q : ℤ) := by
            exact_mod_cast (Nat.div_mul_cancel hq_dvd).symm
          rw [h2] at hdvd1
          exact (mul_dvd_mul_iff_right (by exact_mod_cast hq.ne_zero : (q : ℤ) ≠ 0)).mp hdvd1
        rcases hdiv_dvd with ⟨m, hm⟩
        refine ⟨m, ?_⟩
        change (g ^ (Nat.card C / q)) ^ m = g ^ k
        rw [← zpow_natCast, ← zpow_mul, ← hm]
      have : N.Normal := by
        constructor
        intro y hy a
        rcases hy with ⟨c, hc, rfl⟩
        have hc_pow : c ^ q = 1 := by
          rcases hc with ⟨m, rfl⟩
          change (x ^ m) ^ q = 1
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
              ← hord_x, pow_orderOf_eq_one, one_zpow]
        have hac_mem : a * c.val * a⁻¹ ∈ C := hC_norm.conj_mem c.val c.property a
        let c' : C := ⟨a * c.val * a⁻¹, hac_mem⟩
        have hc'_pow : c' ^ q = 1 := by
          ext
          change (a * c.val * a⁻¹) ^ q = 1
          rw [conj_pow]
          have h1 : c.val ^ q = 1 := congrArg Subtype.val hc_pow
          rw [h1, mul_one, mul_inv_cancel]
        exact ⟨c', hN_char c' hc'_pow, rfl⟩
      let C' : Subgroup (G ⧸ N) := C.map (QuotientGroup.mk' N)
      have : C'.Normal := normal_map_of_surjective C (QuotientGroup.mk'_surjective N)
      have hC'_cyc : IsCyclic C' := by
        refine ⟨⟨⟨QuotientGroup.mk' N g.val, ⟨g.val, g.property, rfl⟩⟩, ?_⟩⟩
        rintro ⟨_, c, hc, rfl⟩
        rcases hg ⟨c, hc⟩ with ⟨m, hm⟩
        refine ⟨m, ?_⟩
        ext
        have hval : g.val ^ m = c := congrArg Subtype.val hm
        change (QuotientGroup.mk' N g.val) ^ m = QuotientGroup.mk' N c
        rw [← map_zpow, hval]
      have hQ_comm : ∀ a b : (G ⧸ N) ⧸ C', a * b = b * a := by
        intro a b
        rcases QuotientGroup.mk'_surjective C' a with ⟨x, rfl⟩
        rcases QuotientGroup.mk'_surjective C' b with ⟨y, rfl⟩
        rcases QuotientGroup.mk'_surjective N x with ⟨u, rfl⟩
        rcases QuotientGroup.mk'_surjective N y with ⟨v, rfl⟩
        have hcomm := hGC_comm (QuotientGroup.mk' C u) (QuotientGroup.mk' C v)
        rw [← map_mul, ← map_mul] at hcomm
        have hmemC : (v * u)⁻¹ * (u * v) ∈ C := (QuotientGroup.eq_one_iff _).mp (by
          change QuotientGroup.mk' C ((v * u)⁻¹ * (u * v)) = 1
          rw [map_mul, map_inv, hcomm, inv_mul_cancel])
        have hmemC' : (QuotientGroup.mk' N v * QuotientGroup.mk' N u)⁻¹ *
            (QuotientGroup.mk' N u * QuotientGroup.mk' N v) ∈ C' := by
          refine ⟨(v * u)⁻¹ * (u * v), hmemC, ?_⟩
          simp [map_mul, map_inv]
        have hqeq : QuotientGroup.mk' C' (QuotientGroup.mk' N u * QuotientGroup.mk' N v) =
            QuotientGroup.mk' C' (QuotientGroup.mk' N v * QuotientGroup.mk' N u) := by
          rw [← inv_mul_eq_one, ← map_inv, ← map_mul]
          change ((_ : G ⧸ N) : (G ⧸ N) ⧸ C') = 1
          rw [QuotientGroup.eq_one_iff]
          simpa using C'.inv_mem hmemC'
        simpa [map_mul] using hqeq
      have hQ_lt : Nat.card (G ⧸ N) < n := by
        have hmul : Nat.card (G ⧸ N) * q = Nat.card G := by
          have := Subgroup.card_mul_index N; rw [Subgroup.index_eq_card, hN_card] at this; linarith
        have hpos : 0 < Nat.card (G ⧸ N) := Nat.card_pos
        have hq2 : 2 ≤ q := hq.two_le
        nlinarith
      exact IsSupersolvable.step G N q hq hN_card
        (ih (Nat.card (G ⧸ N)) hQ_lt (G ⧸ N) rfl ⟨C', inferInstance, hC'_cyc, hQ_comm⟩)

/-- Every finite cyclic-by-abelian group satisfies the Herzog–Schönheim Conjecture. -/
theorem satisfiesHS_of_cyclic_by_abelian.{u, v}
    {G : Type u} [Group G] [Finite G]
    (C : Subgroup G) [C.Normal] (hC : IsCyclic C)
    (hQ : ∀ a b : G ⧸ C, a * b = b * a) :
    SatisfiesHS.{u, v} G :=
  satisfiesHS_of_isSupersolvable
    (isSupersolvable_of_cyclic_by_abelian (Nat.card G) G rfl ⟨C, inferInstance, hC, hQ⟩)

/-- Every finite nilpotent group is supersolvable. -/
theorem isSupersolvable_of_isNilpotent.{u} :
    ∀ (n : ℕ) (G : Type u) [Group G] [Finite G],
      Nat.card G = n → Group.IsNilpotent G → IsSupersolvable G := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hcard hnil
    have : Fintype G := Fintype.ofFinite G
    have : Fintype (Subgroup.center G) := Fintype.ofFinite (Subgroup.center G)
    by_cases hn1 : n ≤ 1
    · have h1 : Nat.card G = 1 := by have := Nat.card_pos (α := G); omega
      exact IsSupersolvable.one G h1
    · have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by
        rw [← Nat.card_eq_fintype_card]; omega)
      have hZ_nt : Subgroup.center G ≠ ⊥ := by
        intro hbot
        have hucs : ∀ k : ℕ, Subgroup.upperCentralSeries G k = ⊥ := by
          intro k
          induction k with
          | zero => exact Subgroup.upperCentralSeries_zero G
          | succ k ihk =>
            rw [Subgroup.eq_bot_iff_forall]
            intro x hx
            rw [Subgroup.mem_upperCentralSeries_succ_iff, ihk] at hx
            have hxZ : x ∈ Subgroup.center G := by
              rw [Subgroup.mem_center_iff]
              intro y
              have h1 := hx y
              rw [Subgroup.mem_bot, commutatorElement_def] at h1
              calc y * x = (x * y * x⁻¹ * y⁻¹)⁻¹ * (x * y) := by group
                _ = 1⁻¹ * (x * y) := by rw [h1]
                _ = x * y := by group
            rw [hbot, Subgroup.mem_bot] at hxZ
            exact hxZ
        obtain ⟨k, hk⟩ := hnil.nilpotent
        have htop_bot : (⊤ : Subgroup G) = ⊥ := hk.symm.trans (hucs k)
        obtain ⟨a, b, hab⟩ := exists_pair_ne G
        have ha : a = 1 := Subgroup.mem_bot.mp (htop_bot ▸ Subgroup.mem_top a)
        have hb : b = 1 := Subgroup.mem_bot.mp (htop_bot ▸ Subgroup.mem_top b)
        exact hab (ha.trans hb.symm)
      have hZ_gt1 : 1 < Nat.card (Subgroup.center G) := by
        by_contra hle
        apply hZ_nt
        rw [Subgroup.eq_bot_iff_forall]
        intro x hx
        have : Subsingleton (Subgroup.center G) := Fintype.card_le_one_iff_subsingleton.mp (by
          rw [← Nat.card_eq_fintype_card]; omega)
        exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : Subgroup.center G) 1)
      obtain ⟨q, hq, hq_dvd⟩ := Nat.exists_prime_and_dvd
        (by omega : Nat.card (Subgroup.center G) ≠ 1)
      have : Fact q.Prime := ⟨hq⟩
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card (G := Subgroup.center G) q
        (by rw [← Nat.card_eq_fintype_card]; exact hq_dvd)
      let N : Subgroup G := (Subgroup.zpowers x).map (Subgroup.center G).subtype
      have hN_card : Nat.card N = q := by
        have heq : Nat.card N = Nat.card (Subgroup.zpowers x) := Nat.card_congr
          (Equiv.ofBijective
            (fun y : Subgroup.zpowers x => (⟨y.val.val, ⟨y.val, y.property, rfl⟩⟩ : N))
            ⟨fun a b h => Subtype.ext (Subtype.ext (Subtype.mk.inj h)),
             fun ⟨_, y, hy, rfl⟩ => ⟨⟨y, hy⟩, rfl⟩⟩).symm
        rw [heq, Nat.card_zpowers, hx]
      have : N.Normal := by
        constructor
        intro y hy g
        rcases hy with ⟨z, hz, rfl⟩
        have hcomm : g * z.val = z.val * g := Subgroup.mem_center_iff.mp z.property g
        have hconj : g * z.val * g⁻¹ = z.val := by rw [hcomm]; group
        change g * z.val * g⁻¹ ∈ N
        rw [hconj]; exact ⟨z, hz, rfl⟩
      have hQ_lt : Nat.card (G ⧸ N) < n := by
        have hmul : Nat.card (G ⧸ N) * q = Nat.card G := by
          have := Subgroup.card_mul_index N; rw [Subgroup.index_eq_card, hN_card] at this; linarith
        have hpos : 0 < Nat.card (G ⧸ N) := Nat.card_pos
        have hq2 : 2 ≤ q := hq.two_le
        nlinarith
      exact IsSupersolvable.step G N q hq hN_card
        (ih (Nat.card (G ⧸ N)) hQ_lt (G ⧸ N) rfl inferInstance)

/-- Every finite nilpotent group satisfies the Herzog–Schönheim Conjecture. -/
theorem satisfiesHS_of_isNilpotent.{u, v}
    (G : Type u) [Group G] [Finite G] [Group.IsNilpotent G] :
    SatisfiesHS.{u, v} G :=
  satisfiesHS_of_isSupersolvable (isSupersolvable_of_isNilpotent (Nat.card G) G rfl inferInstance)

end QuotientHS

end

end Papers.herzog_schonheim_almost_simple
