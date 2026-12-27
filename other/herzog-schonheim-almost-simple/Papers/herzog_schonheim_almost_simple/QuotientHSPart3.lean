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

public import Papers.herzog_schonheim_almost_simple.QuotientHSPart2

/-!
# Quotient Herzog-Schonheim Theorems for S4 x C and CFSG Outer Quotients (Part 3)
-/

namespace Papers.herzog_schonheim_almost_simple

@[expose] public section

open scoped Pointwise BigOperators

namespace QuotientHS

open CosetFiberHS

private lemma satisfiesHS_subgroup_S4_two_group_subcase3b.{u, v}
    {C : Type u} [Group C] [Finite C] {a : ℕ} (hC : Nat.card C = 2 ^ a)
    (B : Subgroup (Equiv.Perm (Fin 4) × C))
    (hH_big : Nat.card (B.map (MonoidHom.fst (Equiv.Perm (Fin 4)) C)) = 12 ∨
      Nat.card (B.map (MonoidHom.fst (Equiv.Perm (Fin 4)) C)) = 24) :
    SatisfiesHS.{u, v} B := by
  classical
  let H : Subgroup (Equiv.Perm (Fin 4)) := B.map (MonoidHom.fst (Equiv.Perm (Fin 4)) C)
  have hA4_le_H : alternatingGroup (Fin 4) ≤ H := by
    rcases hH_big with h12 | h24
    · have hind : H.index = 2 := by
        have := Subgroup.card_mul_index H; rw [h12, s4_card] at this; omega
      have : H.Normal := Subgroup.normal_of_index_eq_two hind
      have hsq : ∀ x : Equiv.Perm (Fin 4), x ^ 2 ∈ H := fun x => by
        have hq : (QuotientGroup.mk' H x) ^ 2 = 1 := by
          have := pow_natCard_eq_one (QuotientGroup.mk' H x)
          rwa [← Subgroup.index_eq_card, hind] at this
        rw [← map_pow] at hq; exact (QuotientGroup.eq_one_iff _).mp hq
      intro σ hσ
      obtain ⟨x, y, rfl⟩ := s4_even_prod_two_squares σ hσ
      exact H.mul_mem (hsq x) (hsq y)
    · have htop : H = ⊤ := Subgroup.eq_top_of_card_eq H (h24.trans s4_card.symm)
      intro σ _; rw [htop]; trivial
  have hA4_in_B : ∀ σ ∈ alternatingGroup (Fin 4), (σ, (1 : C)) ∈ B := by
    intro σ hσ
    obtain ⟨x, y, hx3, hy3, rfl⟩ := s4_even_prod_two_order3 σ hσ
    have hlift : ∀ z : Equiv.Perm (Fin 4), z ^ 3 = 1 → (z, (1 : C)) ∈ B := by
      intro z hz3
      have hz_even : z ∈ alternatingGroup (Fin 4) := by
        change Equiv.Perm.sign z = 1
        have h1 : (Equiv.Perm.sign z) ^ 3 = 1 := by rw [← map_pow, hz3, map_one]
        have h2 : Equiv.Perm.sign z = 1 ∨ Equiv.Perm.sign z = -1 := Int.units_eq_one_or _
        rcases h2 with h | h
        · exact h
        · rw [h] at h1; exact absurd h1 (by decide)
      rcases hA4_le_H hz_even with ⟨⟨z', c⟩, hB_mem, hzeq⟩
      change z' = z at hzeq; subst z'
      have hpow : ((z, c) : Equiv.Perm (Fin 4) × C) ^ (4 ^ a) ∈ B := B.pow_mem hB_mem (4 ^ a)
      have hz_pow : z ^ (4 ^ a) = z := by
        have hmod : ∀ n : ℕ, 4 ^ n % 3 = 1 := fun n => by
          induction n with
          | zero => rfl
          | succ k ihk => rw [pow_succ, Nat.mul_mod, ihk]
        have hdiv : 4 ^ a = 3 * (4 ^ a / 3) + 1 := by have := hmod a; omega
        rw [hdiv, pow_add, pow_mul, hz3, one_pow, one_mul, pow_one]
      have hc_pow : c ^ (4 ^ a) = 1 := by
        have h4 : 4 ^ a = 2 ^ a * 2 ^ a := by rw [← mul_pow]; norm_num
        rw [h4, pow_mul, ← hC, pow_natCard_eq_one c, one_pow]
      have heq : ((z, c) : Equiv.Perm (Fin 4) × C) ^ (4 ^ a) = (z, 1) :=
        Prod.ext hz_pow hc_pow
      rwa [heq] at hpow
    have hmul : (x, (1 : C)) * (y, (1 : C)) = (x * y, 1) := Prod.ext rfl (mul_one 1)
    rw [← hmul]; exact B.mul_mem (hlift x hx3) (hlift y hy3)
  let K : Subgroup B :=
    { carrier := {b : B | b.val.1 ∈ alternatingGroup (Fin 4) ∧ b.val.2 = 1}
      mul_mem' := fun {x y} hx hy =>
        ⟨(alternatingGroup (Fin 4)).mul_mem hx.1 hy.1, by
          change x.val.2 * y.val.2 = 1; rw [hx.2, hy.2, mul_one]⟩
      one_mem' := ⟨(alternatingGroup (Fin 4)).one_mem, rfl⟩
      inv_mem' := fun {x} hx =>
        ⟨(alternatingGroup (Fin 4)).inv_mem hx.1, by
          change x.val.2⁻¹ = 1; rw [hx.2, inv_one]⟩ }
  have : K.Normal := by
    constructor
    rintro x hx g
    refine ⟨(inferInstance : (alternatingGroup (Fin 4)).Normal).conj_mem x.val.1 hx.1 g.val.1, ?_⟩
    change g.val.2 * x.val.2 * g.val.2⁻¹ = 1
    rw [hx.2, mul_one, mul_inv_cancel]
  let eK : K ≃* alternatingGroup (Fin 4) :=
    { toFun := fun x => ⟨x.val.val.1, x.property.1⟩
      invFun := fun σ => ⟨⟨(σ.val, 1), hA4_in_B σ.val σ.property⟩, ⟨σ.property, rfl⟩⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, hc1⟩⟩ => Subtype.ext (Subtype.ext (Prod.ext rfl hc1.symm))
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  have hQ_p2 : ∃ r : ℕ, Nat.card (B ⧸ K) = 2 ^ r := by
    have hK_card : Nat.card K = 12 := (Nat.card_congr eK.toEquiv).trans a4_card
    have hB_dvd : Nat.card B ∣ 12 * 2 ^ (a + 1) := by
      have := Subgroup.card_subgroup_dvd_card B
      rw [Nat.card_prod, s4_card, hC] at this
      have h24 : 24 * 2 ^ a = 12 * 2 ^ (a + 1) := by rw [pow_succ]; ring
      rwa [h24] at this
    have hmul := Subgroup.card_mul_index K
    rw [Subgroup.index_eq_card, hK_card] at hmul
    rw [← hmul] at hB_dvd
    have hdvd : Nat.card (B ⧸ K) ∣ 2 ^ (a + 1) :=
      (mul_dvd_mul_iff_left (by decide : (12 : ℕ) ≠ 0)).mp hB_dvd
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd with ⟨r, _, hr⟩
    exact ⟨r, hr⟩
  rcases hQ_p2 with ⟨r, hr⟩
  exact satisfiesHS_of_normal_A4_two_quotient K eK hr

private lemma satisfiesHS_subgroup_S4_two_group_subcase3a.{u, v}
    {C : Type u} [Group C] [Finite C] (hC_comm : ∀ x y : C, x * y = y * x)
    {a : ℕ} (hC : Nat.card C = 2 ^ a)
    (B : Subgroup (Equiv.Perm (Fin 4) × C))
    (hH3 : 3 ∣ Nat.card (B.map (MonoidHom.fst (Equiv.Perm (Fin 4)) C)))
    (hH_36 : Nat.card (B.map (MonoidHom.fst (Equiv.Perm (Fin 4)) C)) = 3 ∨
      Nat.card (B.map (MonoidHom.fst (Equiv.Perm (Fin 4)) C)) = 6) :
    SatisfiesHS.{u, v} B := by
  classical
  let fstB : B →* Equiv.Perm (Fin 4) := (MonoidHom.fst (Equiv.Perm (Fin 4)) C).comp B.subtype
  let H : Subgroup (Equiv.Perm (Fin 4)) := B.map (MonoidHom.fst (Equiv.Perm (Fin 4)) C)
  have hker_p2 : ∃ s : ℕ, Nat.card fstB.ker = 2 ^ s := by
    have hker_le : Nat.card fstB.ker ∣ Nat.card C := by
      let f : fstB.ker →* C :=
        { toFun := fun x => x.val.val.2, map_one' := rfl, map_mul' := fun _ _ => rfl }
      have hfinj : Function.Injective f := fun x y heq =>
        Subtype.ext (Subtype.ext (Prod.ext (x.property.trans y.property.symm) heq))
      have hcard_map : Nat.card (Subgroup.map f ⊤) = Nat.card fstB.ker :=
        Nat.card_congr (Equiv.ofBijective (fun x : fstB.ker => (⟨f x, ⟨x, trivial,
          rfl⟩⟩ : Subgroup.map f ⊤))
          ⟨fun x y h => hfinj (congrArg Subtype.val h), fun ⟨_, y, _, rfl⟩ => ⟨y, rfl⟩⟩).symm
      rw [← hcard_map]; exact Subgroup.card_subgroup_dvd_card _
    rw [hC] at hker_le
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hker_le with ⟨s, _, hs⟩
    exact ⟨s, hs⟩
  rcases hker_p2 with ⟨s, hs⟩
  have hH_P3 : ∃ P3 : Subgroup H, P3.Normal ∧ Nat.card P3 = 3 := by
    have : Fintype H := Fintype.ofFinite H
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card (G := H) 3
      (by rw [← Nat.card_eq_fintype_card]; exact hH3)
    refine ⟨Subgroup.zpowers x, ?_, by rw [Nat.card_zpowers, hx]⟩
    rcases hH_36 with h3 | h6
    · have htop : Subgroup.zpowers x = ⊤ :=
        Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hx, h3])
      rw [htop]; infer_instance
    · have hind : (Subgroup.zpowers x).index = 2 := by
        have := Subgroup.card_mul_index (Subgroup.zpowers x)
        rw [Nat.card_zpowers, hx, h6] at this; omega
      exact Subgroup.normal_of_index_eq_two hind
  obtain ⟨P3, hP3_norm, hP3_card⟩ := hH_P3
  let πH : B →* H :=
    { toFun := fun b => ⟨b.val.1, ⟨b.val, b.property, rfl⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hπH_surj : Function.Surjective πH := by
    rintro ⟨σ, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩
  have hπH_ker : πH.ker = fstB.ker := by
    ext b; simp only [MonoidHom.mem_ker, πH, fstB, MonoidHom.coe_mk, OneHom.coe_mk,
      MonoidHom.comp_apply, Subgroup.coe_subtype, MonoidHom.coe_fst, Subtype.ext_iff,
      OneMemClass.coe_one]
  let M : Subgroup B := P3.comap πH
  have : M.Normal := Subgroup.Normal.comap hP3_norm πH
  have hM_card : Nat.card M = 3 * 2 ^ s := by
    have hker_le : fstB.ker ≤ M := fun b hb => by
      change πH b ∈ P3
      have h1 : πH b = 1 := Subtype.ext hb
      rw [h1]; exact P3.one_mem
    have hfac := card_eq_card_map_mul_card_subgroupOf fstB.ker M
    have hmap_card : Nat.card (M.map (QuotientGroup.mk' fstB.ker)) = 3 := by
      let eH : (B ⧸ fstB.ker) ≃* H :=
        (QuotientGroup.quotientMulEquivOfEq hπH_ker.symm).trans
          (QuotientGroup.quotientKerEquivOfSurjective πH hπH_surj)
      have heq : (M.map (QuotientGroup.mk' fstB.ker)).map eH.toMonoidHom = P3 := by
        ext h
        simp only [Subgroup.mem_map]
        constructor
        · rintro ⟨_, ⟨b, hbM, rfl⟩, rfl⟩; exact hbM
        · intro hh
          obtain ⟨b, rfl⟩ := hπH_surj h
          exact ⟨QuotientGroup.mk' fstB.ker b, ⟨b, hh, rfl⟩, rfl⟩
      have h1 : Nat.card (M.map (QuotientGroup.mk' fstB.ker)) = Nat.card P3 := by
        rw [← heq]
        exact Nat.card_congr (Equiv.ofBijective
          (fun x : M.map (QuotientGroup.mk' fstB.ker) =>
            (⟨eH x.val, ⟨x.val, x.property, rfl⟩⟩ : (M.map (QuotientGroup.mk' fstB.ker)).map
            eH.toMonoidHom))
          ⟨fun a b h => Subtype.ext (eH.injective (congrArg Subtype.val h)),
           fun ⟨_, y, hy, rfl⟩ => ⟨⟨y, hy⟩, rfl⟩⟩)
      exact h1.trans hP3_card
    have hinter_card : Nat.card (M.subgroupOf fstB.ker) = 2 ^ s := by
      have htop : M.subgroupOf fstB.ker = ⊤ := by
        ext x; simp [Subgroup.mem_subgroupOf, hker_le x.property]
      rw [htop, Subgroup.card_top, hs]
    rw [hfac, hmap_card, hinter_card]
  have hM_comm : ∀ x y : M, x * y = y * x := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨g, hg⟩ := (isCyclic_of_prime_card hP3_card).exists_generator
    obtain ⟨b₀, hb₀⟩ := hπH_surj g.val
    have hb₀M : b₀ ∈ M := by change πH b₀ ∈ P3; rw [hb₀]; exact g.property
    have hdecomp : ∀ x : M, ∃ k : ℤ, ∃ z ∈ fstB.ker, x.val = b₀ ^ k * z := by
      intro x
      rcases hg ⟨πH x.val, x.property⟩ with ⟨k, hk⟩
      refine ⟨k, (b₀ ^ k)⁻¹ * x.val, ?_, by group⟩
      change ((b₀ ^ k)⁻¹ * x.val).val.1 = 1
      have h1 : πH ((b₀ ^ k)⁻¹ * x.val) = 1 := by
        rw [map_mul, map_inv, map_zpow, hb₀]
        have hval : g.val ^ k = πH x.val := congrArg Subtype.val hk
        rw [hval, inv_mul_cancel]
      exact congrArg Subtype.val h1
    have hker_cent : ∀ z ∈ fstB.ker, ∀ b : B, b * z = z * b := by
      intro z hz b
      have hz1 : z.val.1 = 1 := hz
      apply Subtype.ext; apply Prod.ext
      · change b.val.1 * z.val.1 = z.val.1 * b.val.1; rw [hz1, mul_one, one_mul]
      · change b.val.2 * z.val.2 = z.val.2 * b.val.2; exact hC_comm _ _
    intro x y
    rcases hdecomp x with ⟨k₁, z₁, hz₁, hx_eq⟩
    rcases hdecomp y with ⟨k₂, z₂, hz₂, hy_eq⟩
    ext1
    change x.val * y.val = y.val * x.val
    rw [hx_eq, hy_eq]
    calc b₀ ^ k₁ * z₁ * (b₀ ^ k₂ * z₂)
        = b₀ ^ k₁ * (z₁ * b₀ ^ k₂) * z₂ := by group
      _ = b₀ ^ k₁ * (b₀ ^ k₂ * z₁) * z₂ := by rw [← hker_cent z₁ hz₁ (b₀ ^ k₂)]
      _ = b₀ ^ (k₁ + k₂) * (z₁ * z₂) := by rw [zpow_add]; group
      _ = b₀ ^ (k₂ + k₁) * (z₂ * z₁) := by rw [add_comm k₁ k₂, hker_cent z₁ hz₁ z₂]
      _ = b₀ ^ k₂ * (b₀ ^ k₁ * z₂) * z₁ := by rw [zpow_add]; group
      _ = b₀ ^ k₂ * (z₂ * b₀ ^ k₁) * z₁ := by rw [hker_cent z₂ hz₂ (b₀ ^ k₁)]
      _ = b₀ ^ k₂ * z₂ * (b₀ ^ k₁ * z₁) := by group
  let S3M : Subgroup M := torsionSubgroup hM_comm 3
  have hS3M_card : Nat.card S3M = 3 := torsionSubgroup_card_three hM_comm hM_card
  let S3 : Subgroup B := S3M.map M.subtype
  have hS3_card : Nat.card S3 = 3 := by
    have heq : Nat.card S3 = Nat.card S3M := Nat.card_congr
      (Equiv.ofBijective (fun x : S3M => (⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩ : S3))
        ⟨fun a b h => Subtype.ext (Subtype.ext (Subtype.mk.inj h)),
         fun ⟨_, y, hy, rfl⟩ => ⟨⟨y, hy⟩, rfl⟩⟩).symm
    rw [heq, hS3M_card]
  have : S3.Normal := by
    constructor
    rintro x ⟨y, hy, rfl⟩ b
    have hbm : b * y.val * b⁻¹ ∈ M := ‹M.Normal›.conj_mem y.val y.property b
    refine ⟨⟨b * y.val * b⁻¹, hbm⟩, ?_, rfl⟩
    change (⟨b * y.val * b⁻¹, hbm⟩ : M) ^ 3 = 1
    ext1; change (b * y.val * b⁻¹) ^ 3 = 1
    rw [conj_pow]
    have hy3 : y.val ^ 3 = 1 := congrArg Subtype.val hy
    rw [hy3, mul_one, mul_inv_cancel]
  have hQ_p2 : ∃ r : ℕ, Nat.card (B ⧸ S3) = 2 ^ r := by
    have hB_card : Nat.card B = Nat.card H * 2 ^ s := by
      have h1 := Subgroup.card_mul_index fstB.ker
      have hidx : fstB.ker.index = Nat.card H := by
        rw [Subgroup.index_eq_card]
        let eH : (B ⧸ fstB.ker) ≃* H :=
          (QuotientGroup.quotientMulEquivOfEq hπH_ker.symm).trans
            (QuotientGroup.quotientKerEquivOfSurjective πH hπH_surj)
        exact Nat.card_congr eH.toEquiv
      rw [hidx, hs] at h1; linarith
    have hmul := Subgroup.card_mul_index S3
    rw [Subgroup.index_eq_card, hS3_card, hB_card] at hmul
    rcases hH_36 with h3 | h6
    · rw [h3] at hmul; exact ⟨s, by omega⟩
    · rw [h6] at hmul; exact ⟨s + 1, by rw [pow_succ']; omega⟩
  rcases hQ_p2 with ⟨r, hr⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Group.IsNilpotent (B ⧸ S3) := (IsPGroup.of_card hr).isNilpotent
  have hQ_ss : IsSupersolvable (B ⧸ S3) := isSupersolvable_of_isNilpotent _ _ rfl inferInstance
  exact satisfiesHS_of_isSupersolvable
    (IsSupersolvable.step B S3 3 Nat.prime_three hS3_card hQ_ss)

/-- **Subcases 3a & 3b:** Every subgroup `B ≤ S₄ × C` where `C` is a finite abelian `2`-group
satisfies the Herzog–Schönheim Conjecture! -/
theorem satisfiesHS_subgroup_S4_mul_two_group.{u, v}
    {C : Type u} [Group C] [Finite C] (hC_comm : ∀ x y : C, x * y = y * x)
    {a : ℕ} (hC : Nat.card C = 2 ^ a)
    (B : Subgroup (Equiv.Perm (Fin 4) × C)) :
    SatisfiesHS.{u, v} B := by
  classical
  have : Fintype C := Fintype.ofFinite C
  have : Fintype B := Fintype.ofFinite B
  let fstB : B →* Equiv.Perm (Fin 4) := (MonoidHom.fst (Equiv.Perm (Fin 4)) C).comp B.subtype
  let H : Subgroup (Equiv.Perm (Fin 4)) := B.map (MonoidHom.fst (Equiv.Perm (Fin 4)) C)
  have hH_dvd : Nat.card H ∣ 24 := s4_card ▸ Subgroup.card_subgroup_dvd_card H
  by_cases hH3 : ¬ 3 ∣ Nat.card H
  · have hH_p2 : Nat.card H ∣ 2 ^ 3 := by
      have hcop : Nat.Coprime (Nat.card H) 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr hH3).symm
      exact hcop.dvd_of_dvd_mul_left (show Nat.card H ∣ 3 * 2 ^ 3 from hH_dvd)
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hH_p2 with ⟨t, _, ht⟩
    have hker_dvd : Nat.card fstB.ker ∣ 2 ^ a := by
      have hker_le : Nat.card fstB.ker ∣ Nat.card C := by
        let f : fstB.ker →* C :=
          { toFun := fun x => x.val.val.2
            map_one' := rfl
            map_mul' := fun _ _ => rfl }
        have hfinj : Function.Injective f := by
          intro x y heq
          have hx1 : x.val.val.1 = 1 := x.property
          have hy1 : y.val.val.1 = 1 := y.property
          exact Subtype.ext (Subtype.ext (Prod.ext (hx1.trans hy1.symm) heq))
        have hcard_map : Nat.card (Subgroup.map f ⊤) = Nat.card fstB.ker :=
          Nat.card_congr (Equiv.ofBijective (fun x : fstB.ker => (⟨f x, ⟨x, trivial,
            rfl⟩⟩ : Subgroup.map f ⊤))
            ⟨fun x y h => hfinj (congrArg Subtype.val h), fun ⟨_, y, _, rfl⟩ => ⟨y, rfl⟩⟩).symm
        rw [← hcard_map]; exact Subgroup.card_subgroup_dvd_card _
      rwa [hC] at hker_le
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hker_dvd with ⟨s, _, hs⟩
    have hB_card : Nat.card B = 2 ^ (t + s) := by
      have hrange : Nat.card fstB.range = Nat.card H := Nat.card_congr
        { toFun := fun x => ⟨x.val, by rcases x.property with ⟨⟨y, hy⟩, hyx⟩; exact ⟨y, hy, hyx⟩⟩
          invFun := fun y => ⟨y.val, by rcases y.property with ⟨x, hx, hxy⟩; exact ⟨⟨x, hx⟩, hxy⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have h1 := Subgroup.card_mul_index fstB.ker
      have hidx : fstB.ker.index = Nat.card fstB.range := by
        rw [Subgroup.index_eq_card]
        exact Nat.card_congr (QuotientGroup.quotientKerEquivRange fstB).toEquiv
      rw [hidx, hrange, ht, hs] at h1
      rw [← h1, pow_add, mul_comm]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hpgrp : IsPGroup 2 B := IsPGroup.of_card hB_card
    have : Group.IsNilpotent B := hpgrp.isNilpotent
    exact satisfiesHS_of_isNilpotent B
  · push Not at hH3
    by_cases hH_big : Nat.card H = 12 ∨ Nat.card H = 24
    · exact satisfiesHS_subgroup_S4_two_group_subcase3b hC B hH_big
    · have hH_36 : Nat.card H = 3 ∨ Nat.card H = 6 := by
        have hle : Nat.card H ≤ 24 := Nat.le_of_dvd (by decide) hH_dvd
        have hpos : 0 < Nat.card H := Nat.card_pos
        interval_cases h : Nat.card H <;> simp_all
      exact satisfiesHS_subgroup_S4_two_group_subcase3a hC_comm hC B hH3 hH_36

/-- **Subcase 3c (Zero-Induction Descent!):** Every subgroup `B ≤ S₄ × C₂ × C₃` where `C₂` is a
finite abelian `2`-group and `C₃` is a finite abelian `3`-group satisfies HS! -/
theorem satisfiesHS_subgroup_S4_mul_two_three.{u, v}
    {C₂ C₃ : Type u} [Group C₂] [Finite C₂] [Group C₃] [Finite C₃]
    (hC₂_comm : ∀ x y : C₂, x * y = y * x)
    {a b : ℕ} (hC₂ : Nat.card C₂ = 2 ^ a) (hC₃ : Nat.card C₃ = 3 ^ b)
    (B : Subgroup (Equiv.Perm (Fin 4) × C₂ × C₃)) :
    SatisfiesHS.{u, v} B := by
  classical
  let π₁₂ : B →* Equiv.Perm (Fin 4) × C₂ :=
    { toFun := fun x => (x.val.1, x.val.2.1)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let Z₃ : Subgroup B := π₁₂.ker
  have : Z₃.Normal := MonoidHom.normal_ker π₁₂
  have hZ₃_p3 : ∃ s : ℕ, Nat.card Z₃ = 3 ^ s := by
    let f : Z₃ →* C₃ :=
      { toFun := fun x => x.val.val.2.2, map_one' := rfl, map_mul' := fun _ _ => rfl }
    have hfinj : Function.Injective f := by
      intro x y heq
      have hx : (x.val.val.1, x.val.val.2.1) = (1, 1) := x.property
      have hy : (y.val.val.1, y.val.val.2.1) = (1, 1) := y.property
      have h1 : x.val.val.1 = y.val.val.1 :=
        (congrArg Prod.fst hx).trans (congrArg Prod.fst hy).symm
      have h2 : x.val.val.2.1 = y.val.val.2.1 :=
        (congrArg Prod.snd hx).trans (congrArg Prod.snd hy).symm
      exact Subtype.ext (Subtype.ext (Prod.ext h1 (Prod.ext h2 heq)))
    have hcard_map : Nat.card (Subgroup.map f ⊤) = Nat.card Z₃ :=
      Nat.card_congr (Equiv.ofBijective (fun x : Z₃ => (⟨f x, ⟨x, trivial,
        rfl⟩⟩ : Subgroup.map f ⊤))
        ⟨fun x y h => hfinj (congrArg Subtype.val h), fun ⟨_, y, _, rfl⟩ => ⟨y, rfl⟩⟩).symm
    have hdvd : Nat.card Z₃ ∣ 3 ^ b := hC₃ ▸ hcard_map ▸ Subgroup.card_subgroup_dvd_card _
    rcases (Nat.dvd_prime_pow Nat.prime_three).mp hdvd with ⟨s, _, hs⟩
    exact ⟨s, hs⟩
  rcases hZ₃_p3 with ⟨s, hs⟩
  let eQ : (B ⧸ Z₃) ≃* π₁₂.range := QuotientGroup.quotientKerEquivRange π₁₂
  have hQ_HS : SatisfiesHS.{u, v} (B ⧸ Z₃) :=
    satisfiesHS_of_mulEquiv eQ (satisfiesHS_subgroup_S4_mul_two_group hC₂_comm hC₂ π₁₂.range)
  by_cases hs0 : s = 0
  · have hZbot : Z₃ = ⊥ := by
      have : Fintype Z₃ := Fintype.ofFinite Z₃
      rw [Subgroup.eq_bot_iff_forall]
      intro x hx
      have : Subsingleton Z₃ := Fintype.card_le_one_iff_subsingleton.mp (by
        rw [← Nat.card_eq_fintype_card, hs, hs0, pow_zero])
      exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : Z₃) 1)
    let eB : B ≃* (B ⧸ Z₃) :=
      QuotientGroup.quotientBot.symm.trans (QuotientGroup.quotientMulEquivOfEq hZbot.symm)
    exact satisfiesHS_of_mulEquiv eB hQ_HS
  · have hs_pos : 0 < s := Nat.pos_of_ne_zero hs0
    have hQ_dvd : Nat.card (B ⧸ Z₃) ∣ 3 * 2 ^ (a + 3) := by
      rw [Nat.card_congr eQ.toEquiv]
      have hdvd := Subgroup.card_subgroup_dvd_card π₁₂.range
      rw [Nat.card_prod, s4_card, hC₂] at hdvd
      have h24 : 24 * 2 ^ a = 3 * 2 ^ (a + 3) := by rw [pow_add]; ring
      rwa [h24] at hdvd
    refine satisfiesHS_of_normal_pgroup_and_bound Z₃ 3 s Nat.prime_three hs_pos hs hQ_HS ?_
    intro ι J aJ LJ hJ hinj
    by_cases h3Q : 3 ∣ Nat.card (B ⧸ Z₃)
    · rcases h3Q with ⟨m, hm⟩
      rw [hm] at hQ_dvd
      have hm_dvd : m ∣ 2 ^ (a + 3) := (mul_dvd_mul_iff_left (by decide : (3 : ℕ) ≠ 0)).mp hQ_dvd
      rcases (Nat.dvd_prime_pow Nat.prime_two).mp hm_dvd with ⟨r, _, rfl⟩
      exact coset_union_bound_lt_three_of_card_three_mul_two_pow hm J hJ aJ LJ hinj
    · have hcop : Nat.Coprime (Nat.card (B ⧸ Z₃)) 3 :=
        (Nat.prime_three.coprime_iff_not_dvd.mpr h3Q).symm
      have hdvd2 : Nat.card (B ⧸ Z₃) ∣ 2 ^ (a + 3) := hcop.dvd_of_dvd_mul_left hQ_dvd
      rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd2 with ⟨r, _, hr⟩
      exact coset_union_bound_lt_three_of_card_two_pow hr J hJ aJ LJ hinj

/-- Primary decomposition of any finite cyclic group into `C₂ × C₃ × C'` with `gcd(|C'|, 6) = 1`. -/
private theorem cyclic_split_two_three_coprime.{u}
    (C : Type u) [Group C] [Finite C] [IsCyclic C] :
    ∃ (C₂ C₃ C' : Subgroup C) (a b : ℕ),
      Nat.card C₂ = 2 ^ a ∧ Nat.card C₃ = 3 ^ b ∧ (Nat.card C').Coprime 6 ∧
      IsCyclic C' ∧
      Nonempty (C ≃* (C₂ × C₃) × C') := by
  classical
  let m : ℕ := Nat.card C
  have hm_pos : 0 < m := Nat.card_pos
  let a : ℕ := m.factorization 2
  let b : ℕ := m.factorization 3
  have h2a : 2 ^ a ∣ m := Nat.ordProj_dvd m 2
  have h3b : 3 ^ b ∣ m := Nat.ordProj_dvd m 3
  have hcop23 : (2 ^ a).Coprime (3 ^ b) := ((by decide : Nat.Coprime 2 3).pow_left a).pow_right b
  have h23_dvd : 2 ^ a * 3 ^ b ∣ m := hcop23.mul_dvd_of_dvd_of_dvd h2a h3b
  let m' : ℕ := m / (2 ^ a * 3 ^ b)
  have hm_eq : m = 2 ^ a * 3 ^ b * m' := (Nat.mul_div_cancel' h23_dvd).symm
  have hm'_pos : 0 < m' := Nat.div_pos (Nat.le_of_dvd hm_pos h23_dvd) (by positivity)
  have hm'_ndvd2 : ¬ 2 ∣ m' := by
    intro h2
    have hpow : 2 ^ (a + 1) ∣ m := by
      rcases h2 with ⟨k, hk⟩
      refine ⟨3 ^ b * k, ?_⟩
      rw [hm_eq, hk, pow_succ]; ring
    have hle : a + 1 ≤ m.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (ne_of_gt hm_pos)).mp hpow
    omega
  have hm'_ndvd3 : ¬ 3 ∣ m' := by
    intro h3
    have hpow : 3 ^ (b + 1) ∣ m := by
      rcases h3 with ⟨k, hk⟩
      refine ⟨2 ^ a * k, ?_⟩
      rw [hm_eq, hk, pow_succ]; ring
    have hle : b + 1 ≤ m.factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization (ne_of_gt hm_pos)).mp hpow
    omega
  have hm'_cop6 : m'.Coprime 6 := by
    have h2 : m'.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hm'_ndvd2).symm
    have h3 : m'.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr hm'_ndvd3).symm
    exact h2.mul_right h3
  obtain ⟨g, hg⟩ := ‹IsCyclic C›.exists_generator
  have hord_g : orderOf g = m := by
    rw [← Nat.card_zpowers]
    have htop : Subgroup.zpowers g = ⊤ := by ext x; simp [hg x]
    rw [htop, Subgroup.card_top]
  have hC_comm : ∀ x y : C, x * y = y * x := fun x y => by
    rcases hg x with ⟨i, rfl⟩; rcases hg y with ⟨j, rfl⟩
    rw [← zpow_add, ← zpow_add, add_comm]
  let C₂ : Subgroup C := Subgroup.zpowers (g ^ (3 ^ b * m'))
  let C₃ : Subgroup C := Subgroup.zpowers (g ^ (2 ^ a * m'))
  let C' : Subgroup C := Subgroup.zpowers (g ^ (2 ^ a * 3 ^ b))
  have hord_pow : ∀ d k : ℕ, 0 < k → m = d * k → orderOf (g ^ k) = d := by
    intro d k hk hmk
    rw [orderOf_pow, hord_g, hmk]
    have hgcd : Nat.gcd (d * k) k = k := Nat.gcd_eq_right ⟨d, mul_comm d k⟩
    rw [hgcd, Nat.mul_div_cancel d hk]
  have hC₂_card : Nat.card C₂ = 2 ^ a := by
    rw [Nat.card_zpowers]
    exact hord_pow (2 ^ a) (3 ^ b * m') (by positivity) (by rw [hm_eq]; ring)
  have hC₃_card : Nat.card C₃ = 3 ^ b := by
    rw [Nat.card_zpowers]
    exact hord_pow (3 ^ b) (2 ^ a * m') (by positivity) (by rw [hm_eq]; ring)
  have hC'_card : Nat.card C' = m' := by
    rw [Nat.card_zpowers]
    exact hord_pow m' (2 ^ a * 3 ^ b) (by positivity) (by rw [hm_eq]; ring)
  have hC'_cyc : IsCyclic C' :=
    ⟨⟨⟨g ^ (2 ^ a * 3 ^ b), Subgroup.mem_zpowers _⟩, fun ⟨_, k, hk⟩ => ⟨k, Subtype.ext hk⟩⟩⟩
  let φ : (C₂ × C₃) × C' →* C :=
    { toFun := fun x => x.1.1.val * x.1.2.val * x.2.val
      map_one' := by simp
      map_mul' := fun x y => by
        change (x.1.1.val * y.1.1.val) * (x.1.2.val * y.1.2.val) * (x.2.val * y.2.val) =
          (x.1.1.val * x.1.2.val * x.2.val) * (y.1.1.val * y.1.2.val * y.2.val)
        have h1 : x.1.2.val * y.1.1.val = y.1.1.val * x.1.2.val := hC_comm _ _
        have h2 : x.2.val * y.1.1.val = y.1.1.val * x.2.val := hC_comm _ _
        have h3 : x.2.val * y.1.2.val = y.1.2.val * x.2.val := hC_comm _ _
        calc (x.1.1.val * y.1.1.val) * (x.1.2.val * y.1.2.val) * (x.2.val * y.2.val)
            = x.1.1.val * (y.1.1.val * x.1.2.val) * (y.1.2.val * x.2.val) * y.2.val := by group
          _ = x.1.1.val * (x.1.2.val * y.1.1.val) * (x.2.val * y.1.2.val) * y.2.val := by
            rw [← h1, ← h3]
          _ = x.1.1.val * x.1.2.val * (y.1.1.val * x.2.val) * y.1.2.val * y.2.val := by group
          _ = x.1.1.val * x.1.2.val * (x.2.val * y.1.1.val) * y.1.2.val * y.2.val := by rw [← h2]
          _ = (x.1.1.val * x.1.2.val * x.2.val) * (y.1.1.val * y.1.2.val * y.2.val) := by group }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    rintro ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, ⟨z, hz⟩⟩ hxyz
    change x * y * z = 1 at hxyz
    have hx_ord : orderOf x ∣ 2 ^ a := hC₂_card ▸ orderOf_dvd_card_of_mem hx
    have hy_ord : orderOf y ∣ 3 ^ b := hC₃_card ▸ orderOf_dvd_card_of_mem hy
    have hz_ord : orderOf z ∣ m' := hC'_card ▸ orderOf_dvd_card_of_mem hz
    have hcop_2_3m : (2 ^ a).Coprime (3 ^ b * m') :=
      hcop23.mul_right ((Nat.Coprime.coprime_dvd_right
        (by decide : 2 ∣ 6) hm'_cop6).symm.pow_left a)
    have hcop_3_2m : (3 ^ b).Coprime (2 ^ a * m') :=
      hcop23.symm.mul_right ((Nat.Coprime.coprime_dvd_right
        (by decide : 3 ∣ 6) hm'_cop6).symm.pow_left b)
    have hcop_m_23 : m'.Coprime (2 ^ a * 3 ^ b) :=
      ((Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6) hm'_cop6).pow_right a).mul_right
        ((Nat.Coprime.coprime_dvd_right (by decide : 3 ∣ 6) hm'_cop6).pow_right b)
    have hpow_mul_comm : ∀ (u v : C) (k : ℕ), (u * v) ^ k = u ^ k * v ^ k := by
      intro u v k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ, pow_succ, pow_succ, ihk]
        calc u ^ k * v ^ k * (u * v) = u ^ k * (v ^ k * u) * v := by group
          _ = u ^ k * (u * v ^ k) * v := by rw [hC_comm (v ^ k) u]
          _ = u ^ k * u * (v ^ k * v) := by group
    have hx1 : x = 1 := by
      have hpow : x ^ (3 ^ b * m') = 1 := by
        have h1 : (x * y * z) ^ (3 ^ b * m') = 1 := by rw [hxyz, one_pow]
        rw [hpow_mul_comm, hpow_mul_comm] at h1
        have hy1 : y ^ (3 ^ b * m') = 1 := by
          rw [pow_mul, orderOf_dvd_iff_pow_eq_one.mp hy_ord, one_pow]
        have hz1 : z ^ (3 ^ b * m') = 1 := by
          rw [mul_comm, pow_mul, orderOf_dvd_iff_pow_eq_one.mp hz_ord, one_pow]
        rw [hy1, hz1, mul_one, mul_one] at h1; exact h1
      have ho2 : orderOf x ∣ 3 ^ b * m' := orderOf_dvd_iff_pow_eq_one.mpr hpow
      exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one
        (hcop_2_3m.gcd_eq_one ▸ Nat.dvd_gcd hx_ord ho2))
    have hy1 : y = 1 := by
      have hpow : y ^ (2 ^ a * m') = 1 := by
        have h1 : (x * y * z) ^ (2 ^ a * m') = 1 := by rw [hxyz, one_pow]
        rw [hpow_mul_comm, hpow_mul_comm, hx1, one_pow, one_mul] at h1
        have hz1 : z ^ (2 ^ a * m') = 1 := by
          rw [mul_comm, pow_mul, orderOf_dvd_iff_pow_eq_one.mp hz_ord, one_pow]
        rw [hz1, mul_one] at h1; exact h1
      have ho2 : orderOf y ∣ 2 ^ a * m' := orderOf_dvd_iff_pow_eq_one.mpr hpow
      exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one
        (hcop_3_2m.gcd_eq_one ▸ Nat.dvd_gcd hy_ord ho2))
    have hz1 : z = 1 := by rw [hx1, hy1, one_mul, one_mul] at hxyz; exact hxyz
    ext <;> assumption
  have hφ_bij : Function.Bijective φ := by
    have : Fintype C := Fintype.ofFinite C
    have : Fintype C₂ := Fintype.ofFinite C₂
    have : Fintype C₃ := Fintype.ofFinite C₃
    have : Fintype C' := Fintype.ofFinite C'
    have hcard_eq : Fintype.card ((C₂ × C₃) × C') = Fintype.card C := by
      rw [Fintype.card_prod, Fintype.card_prod, ← Nat.card_eq_fintype_card,
          ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          hC₂_card, hC₃_card, hC'_card, ← hm_eq]
    exact ⟨hφ_inj, (Finite.injective_iff_surjective_of_equiv
      (Fintype.equivOfCardEq hcard_eq)).mp hφ_inj⟩
  exact ⟨C₂, C₃, C', a, b, hC₂_card, hC₃_card, hC'_card ▸ hm'_cop6, hC'_cyc,
    ⟨(MulEquiv.ofBijective φ hφ_bij).symm⟩⟩

/-- **Theorem Q2 (Self-Contained Herzog–Schönheim for ALL Subgroups of `S₄ × C`):**
For EVERY finite cyclic group `C` and EVERY subgroup `Q ≤ S₄ × C`, `Q` satisfies the
Herzog–Schönheim Conjecture. -/
theorem satisfiesHS_subgroup_S4_mul_cyclic.{u, v}
    {C : Type u} [Group C] [Finite C] [IsCyclic C]
    (Q : Subgroup (Equiv.Perm (Fin 4) × C)) :
    SatisfiesHS.{u, v} Q := by
  classical
  obtain ⟨C₂, C₃, C', a, b, hC₂, hC₃, hC'_cop, hC'_cyc, ⟨eC⟩⟩ := cyclic_split_two_three_coprime C
  have hC_comm : ∀ x y : C, x * y = y * x := by
    obtain ⟨g, hg⟩ := ‹IsCyclic C›.exists_generator
    intro x y; rcases hg x with ⟨i, rfl⟩; rcases hg y with ⟨j, rfl⟩
    rw [← zpow_add, ← zpow_add, add_comm]
  have hC₂_comm : ∀ x y : C₂, x * y = y * x := fun x y => Subtype.ext (hC_comm x.val y.val)
  let : IsCyclic C' := hC'_cyc
  let eBig : (Equiv.Perm (Fin 4) × C) ≃* ((Equiv.Perm (Fin 4) × C₂ × C₃) × C') :=
    { toFun := fun p => ((p.1, (eC p.2).1.1, (eC p.2).1.2), (eC p.2).2)
      invFun := fun q => (q.1.1, eC.symm ((q.1.2.1, q.1.2.2), q.2))
      left_inv := fun ⟨σ, c⟩ => Prod.ext rfl (by simp)
      right_inv := fun ⟨⟨σ, x, y⟩, z⟩ => Prod.ext (Prod.ext rfl (Prod.ext (by simp) (by simp)))
        (by simp)
      map_mul' := fun ⟨σ₁, c₁⟩ ⟨σ₂, c₂⟩ => by
        change ((σ₁ * σ₂, (eC (c₁ * c₂)).1.1, (eC (c₁ * c₂)).1.2), (eC (c₁ * c₂)).2) =
          ((σ₁ * σ₂, (eC c₁).1.1 * (eC c₂).1.1, (eC c₁).1.2 * (eC c₂).1.2), (eC c₁).2 * (eC c₂).2)
        rw [map_mul eC c₁ c₂]; rfl }
  let Q' : Subgroup ((Equiv.Perm (Fin 4) × C₂ × C₃) × C') := Q.map eBig.toMonoidHom
  let eQQ' : Q ≃* Q' :=
    { toFun := fun x => ⟨eBig x.val, ⟨x.val, x.property, rfl⟩⟩
      invFun := fun y => ⟨eBig.symm y.val, by
        rcases y.property with ⟨x, hx, hxy⟩
        have h1 : eBig.symm y.val = x := by rw [← hxy]; exact eBig.symm_apply_apply x
        rwa [h1]⟩
      left_inv := fun x => Subtype.ext (eBig.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (eBig.apply_symm_apply y.val)
      map_mul' := fun x y => Subtype.ext (map_mul eBig x.val y.val) }
  have h23_big : ∀ p ∈ (Nat.card (Equiv.Perm (Fin 4) × C₂ × C₃)).primeFactors, p = 2 ∨ p = 3 := by
    intro p hp
    have hp_p := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    rw [Nat.card_prod, Nat.card_prod, s4_card, hC₂, hC₃] at hdvd
    have h24 : 24 * (2 ^ a * 3 ^ b) = 2 ^ (a + 3) * 3 ^ (b + 1) := by rw [pow_add, pow_succ]; ring
    rw [h24] at hdvd
    rcases hp_p.dvd_mul.mp hdvd with h2 | h3
    · left; exact (Nat.prime_dvd_prime_iff_eq hp_p Nat.prime_two).mp (hp_p.dvd_of_dvd_pow h2)
    · right; exact (Nat.prime_dvd_prime_iff_eq hp_p Nat.prime_three).mp (hp_p.dvd_of_dvd_pow h3)
  have hcop : (Nat.card (Equiv.Perm (Fin 4) × C₂ × C₃)).Coprime (Nat.card C') := by
    refine Nat.coprime_of_dvd (fun p hp hp1 hp2 => ?_)
    have hmem : p ∈ (Nat.card (Equiv.Perm (Fin 4) × C₂ × C₃)).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hp1, ne_of_gt (Nat.card_pos)⟩
    have h6 : p ∣ 6 := by rcases h23_big p hmem with rfl | rfl <;> decide
    have h1 : p ∣ Nat.gcd (Nat.card C') 6 := Nat.dvd_gcd hp2 h6
    rw [hC'_cop.gcd_eq_one] at h1
    exact hp.ne_one (Nat.eq_one_of_dvd_one h1)
  let B : Subgroup (Equiv.Perm (Fin 4) × C₂ × C₃) := Q'.map (MonoidHom.fst _ _)
  let K : Subgroup C' := Q'.map (MonoidHom.snd _ _)
  have hsplit : Q' = B.prod K := subgroup_eq_prod_of_coprime hcop Q'
  let eBK : Q' ≃* (B × K) :=
    { toFun := fun x =>
        have hx : x.val ∈ B.prod K := hsplit ▸ x.property
        (⟨x.val.1, hx.1⟩, ⟨x.val.2, hx.2⟩)
      invFun := fun y =>
        ⟨(y.1.val, y.2.val),
          hsplit.symm ▸ (⟨y.1.property, y.2.property⟩ : (y.1.val, y.2.val) ∈ B.prod K)⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
      map_mul' := fun _ _ => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
  have hB_23 : ∀ p ∈ (Nat.card B).primeFactors, p = 2 ∨ p = 3 := fun p hp =>
    h23_big p (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      dvd_trans (Nat.dvd_of_mem_primeFactors hp) (Subgroup.card_subgroup_dvd_card B),
      ne_of_gt Nat.card_pos⟩)
  have hB_HS : SatisfiesHS.{u, v} B := satisfiesHS_subgroup_S4_mul_two_three hC₂_comm hC₂ hC₃ B
  have hK_cop : (Nat.card K).Coprime 6 :=
    Nat.Coprime.coprime_dvd_left (Subgroup.card_subgroup_dvd_card K) hC'_cop
  have : IsCyclic K := inferInstance
  have hBK_HS : SatisfiesHS.{u, v} (B × K) :=
    satisfiesHS_prod_cyclic_coprime_six hB_23 hB_HS hK_cop
  exact satisfiesHS_of_mulEquiv (eQQ'.trans eBK) hBK_HS

-- ==============================================================================
-- SECTION 6: CFSG OUTER-AUTOMORPHISM QUOTIENT CLASSIFICATION
-- ==============================================================================

/-- Every group of order dividing `4` is supersolvable (covers `Out(A₆) ≅ C₂ × C₂` and all its
    subgroups). -/
theorem isSupersolvable_of_card_dvd_four.{u}
    (Q : Type u) [Group Q] [Finite Q] (hdvd : Nat.card Q ∣ 4) :
    IsSupersolvable Q := by
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp (show Nat.card Q ∣ 2 ^ 2 from hdvd) with ⟨k, _, hk⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Group.IsNilpotent Q := (IsPGroup.of_card hk).isNilpotent
  exact isSupersolvable_of_isNilpotent (Nat.card Q) Q rfl inferInstance

/-- Every subgroup of `S₃ × C` (for any finite cyclic `C`) is supersolvable. -/
theorem isSupersolvable_S3_mul_cyclic.{u}
    (C : Type u) [Group C] [Finite C] [IsCyclic C] :
    IsSupersolvable (Equiv.Perm (Fin 3) × C) := by
  have hC_comm : ∀ x y : C, x * y = y * x := by
    obtain ⟨g, hg⟩ := ‹IsCyclic C›.exists_generator
    intro x y; rcases hg x with ⟨i, rfl⟩; rcases hg y with ⟨j, rfl⟩
    rw [← zpow_add, ← zpow_add, add_comm]
  let A3 : Subgroup (Equiv.Perm (Fin 3) × C) :=
    (alternatingGroup (Fin 3)).map (MonoidHom.inl (Equiv.Perm (Fin 3)) C)
  have : A3.Normal := by
    constructor
    rintro x ⟨σ, hσ, rfl⟩ ⟨τ, c⟩
    refine ⟨τ * σ * τ⁻¹, (inferInstance : (alternatingGroup (Fin 3)).Normal).conj_mem σ hσ τ, ?_⟩
    exact Prod.ext rfl (by simp)
  have hA3_card : Nat.card A3 = 3 := by
    have heq : Nat.card A3 = Nat.card (alternatingGroup (Fin 3)) := Nat.card_congr
      (Equiv.ofBijective
        (fun x : alternatingGroup (Fin 3) => (⟨(x.val, 1), ⟨x.val, x.property, rfl⟩⟩ : A3))
        ⟨fun a b h => Subtype.ext (by simpa using congrArg (fun z : A3 => z.val.1) h),
         fun ⟨_, y, hy, rfl⟩ => ⟨⟨y, hy⟩, rfl⟩⟩).symm
    have hs3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
    have ha3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
      have h := Subgroup.card_mul_index (alternatingGroup (Fin 3))
      rw [alternatingGroup.index_eq_two, hs3] at h; omega
    exact heq.trans ha3
  have hQ_comm : ∀ a b : (Equiv.Perm (Fin 3) × C) ⧸ A3, a * b = b * a := by
    intro a b
    rcases QuotientGroup.mk'_surjective A3 a with ⟨⟨σ₁, c₁⟩, rfl⟩
    rcases QuotientGroup.mk'_surjective A3 b with ⟨⟨σ₂, c₂⟩, rfl⟩
    rw [← map_mul, ← map_mul, ← inv_mul_eq_one, ← map_inv, ← map_mul]
    change (((σ₁ * σ₂, c₁ * c₂)⁻¹ * (σ₂ * σ₁, c₂ * c₁) : Equiv.Perm (Fin 3) × C) :
      (Equiv.Perm (Fin 3) × C) ⧸ A3) = 1
    rw [QuotientGroup.eq_one_iff]
    refine ⟨(σ₁ * σ₂)⁻¹ * (σ₂ * σ₁), ?_, ?_⟩
    · change Equiv.Perm.sign ((σ₁ * σ₂)⁻¹ * (σ₂ * σ₁)) = 1
      simp [map_mul, map_inv, mul_comm]
    · exact Prod.ext rfl (by
        change 1 = (c₁ * c₂)⁻¹ * (c₂ * c₁)
        rw [hC_comm c₂ c₁, inv_mul_cancel])
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact isSupersolvable_of_cyclic_by_abelian (Nat.card _) _ rfl
    ⟨A3, inferInstance, isCyclic_of_prime_card hA3_card, hQ_comm⟩

/-- The quotient types used in the reduction. The embedding for any particular
outer quotient must be established outside this definition. -/
inductive CFSGOutEmbedding.{u} (Q : Type u) [Group Q] [Finite Q] : Prop
  | supersolvable (h : IsSupersolvable Q) : CFSGOutEmbedding Q
  | sub_S4_mul_cyclic (C : Type u) [Group C] [Finite C] [IsCyclic C]
      (H : Subgroup (Equiv.Perm (Fin 4) × C)) (e : Nonempty (Q ≃* H)) : CFSGOutEmbedding Q

/-- The two quotient types both satisfy the Herzog–Schönheim property. -/
theorem cfsg_out_satisfiesHS.{u, v}
    {Q : Type u} [Group Q] [Finite Q] (hQ : CFSGOutEmbedding Q) :
    SatisfiesHS.{u, v} Q := by
  cases hQ with
  | supersolvable hss => exact satisfiesHS_of_isSupersolvable hss
  | sub_S4_mul_cyclic C H he =>
    rcases he with ⟨e⟩
    exact satisfiesHS_of_mulEquiv e (satisfiesHS_subgroup_S4_mul_cyclic H)

end QuotientHS


end

end Papers.herzog_schonheim_almost_simple
