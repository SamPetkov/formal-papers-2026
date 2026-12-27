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

public import Papers.herzog_schonheim_almost_simple.QuotientHSPart1
public import Mathlib.GroupTheory.IndexNormal

/-!
# Quotient Herzog-Schonheim Theorems for S4 x C (Part 2)
-/

namespace Papers.herzog_schonheim_almost_simple

@[expose] public section

open scoped Pointwise BigOperators

namespace QuotientHS

open CosetFiberHS

private lemma prod_cyclic_D_eq_one.{u, w, v}
    {B : Type u} [Group B] (hB : SatisfiesHS.{u, v} B)
    {C : Type w} [Group C]
    {ι : Type v} [Fintype ι] (P : ExactCovering (B × C) ι) (hcard : 1 < Fintype.card ι)
    {M : ι → Subgroup B} {K : ι → Subgroup C}
    (hsplit : ∀ i : ι, P.parts i = (M i).prod (K i))
    (hidx_mul : ∀ i : ι, (P.parts i).index = (M i).index * (K i).index)
    (hK_top : ∀ i : ι, K i = ⊤) :
    ∃ i j : ι, i ≠ j ∧ (P.parts i).index = (P.parts j).index := by
  let u (i : ι) : B := (P.reps i).1
  let v (i : ι) : C := (P.reps i).2
  let PB : ExactCovering B ι :=
    { parts := M
      reps := u
      disjoint := by
        intro i _ j _ hij
        rw [Function.onFun, Set.disjoint_left]
        intro b hbi hbj
        rcases hbi with ⟨m₁, hm₁, rfl⟩
        rcases hbj with ⟨m₂, hm₂, hm₂_eq⟩
        change u j * m₂ = u i * m₁ at hm₂_eq
        have h1 : (u i * m₁, (1 : C)) ∈ P.reps i • (P.parts i : Set (B × C)) := by
          refine ⟨(m₁, (v i)⁻¹), ?_, by ext <;> simp [u, v]⟩
          rw [hsplit i]; exact ⟨hm₁, by rw [hK_top i]; trivial⟩
        have h2 : (u i * m₁, (1 : C)) ∈ P.reps j • (P.parts j : Set (B × C)) := by
          refine ⟨(m₂, (v j)⁻¹), ?_, ?_⟩
          · rw [hsplit j]; exact ⟨hm₂, by rw [hK_top j]; trivial⟩
          · exact Prod.ext hm₂_eq (by simp [v])
        exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i) (Set.mem_univ j) hij) h1 h2
      covers := by
        ext b; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        have hcov : (b, (1 : C)) ∈ ⋃ i, P.reps i • (P.parts i : Set (B × C)) := by
          rw [P.covers]; trivial
        rcases Set.mem_iUnion.mp hcov with ⟨i, ⟨m, k⟩, hmk, hbc⟩
        rw [hsplit i] at hmk
        exact ⟨i, m, hmk.1, congrArg Prod.fst hbc⟩ }
  obtain ⟨i, j, hij, heq⟩ := hB ι PB hcard
  exact ⟨i, j, hij, by
    rw [hidx_mul i, hidx_mul j, hK_top i, hK_top j, Subgroup.index_top, mul_one, mul_one]
    exact heq⟩

open Classical in
private lemma cyclic_char_of_dvd {C : Type*} [Group C] [Fintype C] [IsCyclic C]
    {D : ℕ} (hD_gt1 : 1 < D) (hD_dvd : D ∣ Nat.card C) :
    ∃ χ : C →* ℂ,
      (∀ c : C, (χ c) ^ D = 1) ∧
      (∑ c : C, χ c) = 0 ∧
      (∀ H : Subgroup C, H.index < D → (∑ c ∈ Finset.univ.filter (· ∈ H), χ c) = 0) ∧
      (∀ H : Subgroup C, H.index = D →
        (∑ c ∈ Finset.univ.filter (· ∈ H), χ c) = (Nat.card H : ℂ)) := by
  obtain ⟨g, hg⟩ := ‹IsCyclic C›.exists_generator
  have hord_g : orderOf g = Nat.card C := by
    rw [← Nat.card_zpowers]
    have htop : Subgroup.zpowers g = ⊤ := by ext x; simp [hg x]
    rw [htop, Subgroup.card_top]
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (D : ℂ))
  have hD_cne : (D : ℂ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
  have hζD : ζ ^ D = 1 := by
    simp only [ζ, ← Complex.exp_natCast_mul]
    have harg : (D : ℂ) * (2 * ↑Real.pi * Complex.I / (D : ℂ)) = 2 * ↑Real.pi * Complex.I := by
      field_simp [hD_cne]
    rw [harg, Complex.exp_two_pi_mul_I]
  have hζ_ne : ζ ≠ 0 := by
    intro h; rw [h, zero_pow (by omega)] at hζD; norm_num at hζD
  have hζ_ne1 : ∀ d : ℕ, 0 < d → d < D → ζ ^ d ≠ 1 := by
    intro d hd0 hdlt h1
    simp only [ζ, ← Complex.exp_natCast_mul] at h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨n, hn⟩
    have h2pi_ne : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hmul : ((d : ℂ) / (D : ℂ)) * (2 * ↑Real.pi * Complex.I) =
        (n : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      calc ((d : ℂ) / (D : ℂ)) * (2 * ↑Real.pi * Complex.I)
          = (d : ℂ) * (2 * ↑Real.pi * Complex.I / (D : ℂ)) := by ring
        _ = (n : ℂ) * (2 * ↑Real.pi * Complex.I) := hn
    have hq : (d : ℂ) / (D : ℂ) = (n : ℂ) := mul_right_cancel₀ h2pi_ne hmul
    have hdn : (d : ℂ) = (n : ℂ) * (D : ℂ) := (div_eq_iff hD_cne).mp hq
    have hdn_z : (d : ℤ) = n * (D : ℤ) := by exact_mod_cast hdn
    have hpos_n : 0 < n := by nlinarith
    have hge : (D : ℤ) ≤ (d : ℤ) := by nlinarith
    omega
  let φ : Multiplicative ℤ →* C :=
    { toFun := fun n => g ^ (Multiplicative.toAdd n)
      map_one' := by simp
      map_mul' := fun x y => by simp [zpow_add] }
  have hφ_surj : Function.Surjective φ := fun c => by
    rcases hg c with ⟨n, rfl⟩; exact ⟨Multiplicative.ofAdd n, rfl⟩
  let ψ : Multiplicative ℤ →* ℂ :=
    { toFun := fun n => ζ ^ (Multiplicative.toAdd n)
      map_one' := by simp
      map_mul' := fun x y => by simp [zpow_add₀ hζ_ne] }
  have hker_le : φ.ker ≤ ψ.ker := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx ⊢
    have hdvd_m : (Nat.card C : ℤ) ∣ Multiplicative.toAdd x := by
      rw [← hord_g]; exact orderOf_dvd_iff_zpow_eq_one.mpr hx
    have hdvd_D : (D : ℤ) ∣ Multiplicative.toAdd x :=
      dvd_trans (Int.ofNat_dvd.mpr hD_dvd) hdvd_m
    rcases hdvd_D with ⟨q, hq⟩
    change ζ ^ (Multiplicative.toAdd x) = 1
    rw [hq, zpow_mul, zpow_natCast, hζD, one_zpow]
  let χ : C →* ℂ :=
    (QuotientGroup.lift φ.ker ψ hker_le).comp
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).symm.toMonoidHom
  have hχ_g : ∀ n : ℤ, χ (g ^ n) = ζ ^ n := by
    intro n
    have h1 : (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).symm (g ^ n) =
        QuotientGroup.mk (Multiplicative.ofAdd n) := by
      apply (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).injective
      rw [MulEquiv.apply_symm_apply]; rfl
    change QuotientGroup.lift φ.ker ψ hker_le
      ((QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).symm (g ^ n)) = ζ ^ n
    rw [h1]; rfl
  have hC_comm : ∀ x y : C, x * y = y * x := fun x y => by
    rcases hg x with ⟨a, rfl⟩; rcases hg y with ⟨b, rfl⟩
    rw [← zpow_add, ← zpow_add, add_comm]
  refine ⟨χ, ?_, ?_, ?_, ?_⟩
  · intro c
    rcases hg c with ⟨n, rfl⟩
    rw [hχ_g n, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζD, one_zpow]
  · have hχg_ne : χ g ≠ 1 := by
      have := hχ_g 1; rw [zpow_one, zpow_one] at this; rw [this]
      have := hζ_ne1 1 (by decide) hD_gt1; rwa [pow_one] at this
    have hshift : χ g * (∑ c : C, χ c) = ∑ c : C, χ c := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun c _ => g * c) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => mul_left_cancel h) (fun c _ => ⟨g⁻¹ * c, Finset.mem_univ _, by group⟩)
        (fun c _ => (map_mul χ g c).symm)
    exact (mul_eq_zero.mp (by linear_combination hshift : (χ g - 1) * ∑ c : C,
      χ c = 0)).resolve_left (sub_ne_zero.mpr hχg_ne)
  · intro H hlt
    have : H.Normal := ⟨fun x hx y => by rw [hC_comm y x]; simpa using hx⟩
    have hd_pos : 0 < H.index := Subgroup.index_ne_zero_of_finite.bot_lt
    have hmemH : g ^ H.index ∈ H := by
      have hq : (QuotientGroup.mk' H g) ^ H.index = 1 := by
        have := pow_natCard_eq_one (QuotientGroup.mk' H g)
        rwa [← Subgroup.index_eq_card] at this
      rw [← map_pow] at hq
      exact (QuotientGroup.eq_one_iff _).mp hq
    have hχ_ne : χ (g ^ H.index) ≠ 1 := by
      rw [← zpow_natCast, hχ_g, zpow_natCast]
      exact hζ_ne1 H.index hd_pos hlt
    have hshift : χ (g ^ H.index) * (∑ c ∈ Finset.univ.filter (· ∈ H), χ c) =
        ∑ c ∈ Finset.univ.filter (· ∈ H), χ c := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun c _ => g ^ H.index * c) ?_ ?_ ?_ ?_
      · intro c hc; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          H.mul_mem hmemH (Finset.mem_filter.mp hc).2⟩
      · intro c₁ _ c₂ _ heq; exact mul_left_cancel heq
      · intro c hc
        refine ⟨(g ^ H.index)⁻¹ * c, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          H.mul_mem (H.inv_mem hmemH) (Finset.mem_filter.mp hc).2⟩, by group⟩
      · intro c _; exact (map_mul χ _ c).symm
    have hmul0 : (χ (g ^ H.index) - 1) * (∑ c ∈ Finset.univ.filter (· ∈ H), χ c) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hχ_ne)
  · intro H hEq
    have htriv : ∀ c ∈ Finset.univ.filter (· ∈ H), χ c = 1 := by
      intro c hc
      have hcH : c ∈ H := (Finset.mem_filter.mp hc).2
      rcases hg c with ⟨n, rfl⟩
      have hpow_one : (g ^ n) ^ (Nat.card H) = 1 := by
        have : (⟨g ^ n, hcH⟩ : H) ^ (Nat.card H) = 1 := pow_natCard_eq_one _
        exact congrArg Subtype.val this
      have hdvd_m : (Nat.card C : ℤ) ∣ n * (Nat.card H : ℤ) := by
        rw [← hord_g]
        exact orderOf_dvd_iff_zpow_eq_one.mpr (by rw [zpow_mul, zpow_natCast]; exact hpow_one)
      have hmulC : (Nat.card C : ℤ) = (D : ℤ) * (Nat.card H : ℤ) := by
        have := Subgroup.index_mul_card H; rw [hEq] at this; exact_mod_cast this.symm
      rw [hmulC] at hdvd_m
      have hdvd_D : (D : ℤ) ∣ n :=
        (mul_dvd_mul_iff_right (by exact_mod_cast ne_of_gt (Nat.card_pos (α := H)) :
          (Nat.card H : ℤ) ≠ 0)).mp hdvd_m
      rcases hdvd_D with ⟨q, rfl⟩
      rw [hχ_g, zpow_mul, zpow_natCast, hζD, one_zpow]
    rw [Finset.sum_congr rfl htriv, Finset.sum_const, nsmul_eq_mul, mul_one,
        Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Product of a `{2, 3}`-group satisfying HS with ANY finite cyclic group of order coprime to `6`
satisfies the Herzog–Schönheim Conjecture (character orthogonality + `vanishing_root_sum_ge_five`
+ `two_three_coset_union_lt_four`). -/
theorem satisfiesHS_prod_cyclic_coprime_six.{u, w, v}
    {B : Type u} [Group B] [Finite B]
    (h23 : ∀ p ∈ (Nat.card B).primeFactors, p = 2 ∨ p = 3)
    (hB : SatisfiesHS.{u, v} B)
    {C : Type w} [Group C] [Finite C] [IsCyclic C]
    (hC_cop : (Nat.card C).Coprime 6) :
    SatisfiesHS.{max u w, v} (B × C) := by
  classical
  have : Fintype B := Fintype.ofFinite B
  have : Fintype C := Fintype.ofFinite C
  have hcopBC : (Nat.card B).Coprime (Nat.card C) := by
    refine Nat.coprime_of_dvd (fun p hp hpB hpC => ?_)
    have hmem : p ∈ (Nat.card B).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hpB, ne_of_gt (Nat.card_pos (α := B))⟩
    have h6 : p ∣ 6 := by rcases h23 p hmem with rfl | rfl <;> decide
    have h1 : p ∣ Nat.gcd (Nat.card C) 6 := Nat.dvd_gcd hpC h6
    rw [hC_cop.gcd_eq_one] at h1
    exact hp.ne_one (Nat.eq_one_of_dvd_one h1)
  intro ι _ P hcard
  by_contra hdistinct
  push Not at hdistinct
  let M (i : ι) : Subgroup B := (P.parts i).map (MonoidHom.fst B C)
  let K (i : ι) : Subgroup C := (P.parts i).map (MonoidHom.snd B C)
  have hsplit : ∀ i : ι, P.parts i = (M i).prod (K i) := fun i =>
    subgroup_eq_prod_of_coprime hcopBC (P.parts i)
  let u (i : ι) : B := (P.reps i).1
  let v (i : ι) : C := (P.reps i).2
  have hidx_mul : ∀ i : ι, (P.parts i).index = (M i).index * (K i).index := by
    intro i
    have hcard_i : Nat.card (P.parts i) = Nat.card (M i) * Nat.card (K i) := by
      rw [hsplit i, ← Nat.card_prod (M i) (K i)]
      exact Nat.card_congr (Equiv.mk
        (fun x : (M i).prod (K i) =>
          ((⟨x.val.1, x.property.1⟩ : M i), (⟨x.val.2, x.property.2⟩ : K i)))
        (fun y : M i × K i =>
          (⟨(y.1.val, y.2.val), ⟨y.1.property, y.2.property⟩⟩ : (M i).prod (K i)))
        (fun _ => rfl) (fun _ => rfl))
    have hmul1 := Subgroup.index_mul_card (P.parts i)
    have hmul2 := Subgroup.index_mul_card (M i)
    have hmul3 := Subgroup.index_mul_card (K i)
    have hBC : Nat.card (B × C) = Nat.card B * Nat.card C := Nat.card_prod B C
    have hpos : 0 < Nat.card (M i) * Nat.card (K i) :=
      Nat.mul_pos (Nat.card_pos (α := M i)) (Nat.card_pos (α := K i))
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc (P.parts i).index * (Nat.card (M i) * Nat.card (K i))
        = (P.parts i).index * Nat.card (P.parts i) := by rw [hcard_i]
      _ = Nat.card (B × C) := hmul1
      _ = Nat.card B * Nat.card C := hBC
      _ = ((M i).index * Nat.card (M i)) * ((K i).index * Nat.card (K i)) := by rw [hmul2, hmul3]
      _ = ((M i).index * (K i).index) * (Nat.card (M i) * Nat.card (K i)) := by ring
  have hι_ne : (Finset.univ : Finset ι).Nonempty :=
    Fintype.card_pos_iff.mp (by omega) |> fun ⟨i⟩ => ⟨i, Finset.mem_univ i⟩
  obtain ⟨imax, _, himax_max⟩ := Finset.exists_max_image Finset.univ (fun i => (K i).index) hι_ne
  let D : ℕ := (K imax).index
  by_cases hD1 : D ≤ 1
  · have hK_top : ∀ i : ι, K i = ⊤ := fun i =>
      Subgroup.index_eq_one.mp (by
        have hpos : 0 < (K i).index := Subgroup.index_ne_zero_of_finite.bot_lt
        have hle : (K i).index ≤ D := himax_max i (Finset.mem_univ i)
        omega)
    obtain ⟨i, j, hij, heq⟩ := prod_cyclic_D_eq_one hB P hcard hsplit hidx_mul hK_top
    exact hdistinct i j hij heq
  · have hD_gt1 : 1 < D := by omega
    have hD_dvd : D ∣ Nat.card C := ⟨Nat.card (K imax), (Subgroup.index_mul_card (K imax)).symm⟩
    have hD_cop6 : D.Coprime 6 := Nat.Coprime.coprime_dvd_left hD_dvd hC_cop
    obtain ⟨χ, hχ_powD, hsum_univ_zero, hsum_sub_zero, hsum_sub_eq⟩ :=
      cyclic_char_of_dvd hD_gt1 hD_dvd
    let J : Finset ι := Finset.univ.filter (fun i => (K i).index = D)
    have hJ_ne : J.Nonempty := ⟨imax, Finset.mem_filter.mpr ⟨Finset.mem_univ imax, rfl⟩⟩
    let W : Finset B := J.biUnion (fun j => (Finset.univ.filter (· ∈ M j)).image (u j * ·))
    have hinj_J : Set.InjOn (fun j => Nat.card (M j)) (J : Set ι) := by
      intro j₁ hj₁ j₂ hj₂ hceq
      dsimp only at hceq
      by_contra hne
      have hK₁ : (K j₁).index = D := (Finset.mem_filter.mp hj₁).2
      have hK₂ : (K j₂).index = D := (Finset.mem_filter.mp hj₂).2
      have hm1 := Subgroup.index_mul_card (M j₁)
      have hm2 := Subgroup.index_mul_card (M j₂)
      have hM_eq : (M j₁).index = (M j₂).index :=
        Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := M j₁)) (by rw [hm1, ← hm2, hceq])
      exact hdistinct j₁ j₂ hne (by rw [hidx_mul j₁, hidx_mul j₂, hK₁, hK₂, hM_eq])
    have hcov_ge5 : ∀ x ∈ W,
        5 ≤ (J.filter (fun j => x ∈ (Finset.univ.filter (· ∈ M j)).image (u j * ·))).card := by
      intro x hx
      let hitAll : Finset ι :=
        Finset.univ.filter (fun i => x ∈ (Finset.univ.filter (· ∈ M i)).image (u i * ·))
      have hpartC : (Finset.univ : Finset C) =
          hitAll.biUnion (fun i => (Finset.univ.filter (· ∈ K i)).image (v i * ·)) := by
        ext c
        simp only [Finset.mem_univ, true_iff, Finset.mem_biUnion, hitAll, Finset.mem_filter,
          Finset.mem_image, true_and]
        have hcov : (x, c) ∈ ⋃ i, P.reps i • (P.parts i : Set (B × C)) := by rw [P.covers]; trivial
        rcases Set.mem_iUnion.mp hcov with ⟨i, ⟨m, k⟩, hmk, hxc⟩
        rw [hsplit i] at hmk
        exact ⟨i, ⟨m, hmk.1, congrArg Prod.fst hxc⟩, ⟨k, hmk.2, congrArg Prod.snd hxc⟩⟩
      have hdisjC : Set.PairwiseDisjoint (hitAll : Set ι)
          (fun i => (Finset.univ.filter (· ∈ K i)).image (v i * ·)) := by
        intro i hi j hj hij
        rw [Function.onFun, Finset.disjoint_left]
        intro c hci hcj
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hi).2 with ⟨m₁, hm₁, hm₁_eq⟩
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hj).2 with ⟨m₂, hm₂, hm₂_eq⟩
        rcases Finset.mem_image.mp hci with ⟨k₁, hk₁, hk₁_eq⟩
        rcases Finset.mem_image.mp hcj with ⟨k₂, hk₂, hk₂_eq⟩
        have h1 : (x, c) ∈ P.reps i • (P.parts i : Set (B × C)) :=
          ⟨(m₁, k₁), hsplit i ▸ ⟨(Finset.mem_filter.mp hm₁).2, (Finset.mem_filter.mp hk₁).2⟩,
            Prod.ext hm₁_eq hk₁_eq⟩
        have h2 : (x, c) ∈ P.reps j • (P.parts j : Set (B × C)) :=
          ⟨(m₂, k₂), hsplit j ▸ ⟨(Finset.mem_filter.mp hm₂).2, (Finset.mem_filter.mp hk₂).2⟩,
            Prod.ext hm₂_eq hk₂_eq⟩
        exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i) (Set.mem_univ j) hij) h1 h2
      have hsum_x : (0 : ℂ) = ∑ i ∈ hitAll,
          χ (v i) * (∑ k ∈ Finset.univ.filter (· ∈ K i), χ k) := by
        have h0 : (0 : ℂ) = ∑ c ∈ (Finset.univ : Finset C), χ c := hsum_univ_zero.symm
        rw [hpartC, Finset.sum_biUnion hdisjC] at h0
        rw [h0]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_image (fun k₁ _ k₂ _ heq => mul_left_cancel heq), Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _; exact map_mul χ (v i) k
      let hitJ : Finset ι := J.filter (fun j => x ∈ (Finset.univ.filter (· ∈ M j)).image (u j * ·))
      have hhitJ_sub : hitJ ⊆ hitAll := fun j hj => by
        simp only [hitJ, hitAll, J, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj.2
      have hcardK_eq : ∀ j ∈ hitJ, Nat.card (K j) = Nat.card C / D := by
        intro j hj
        have hDj : (K j).index = D := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
        have hmul := Subgroup.index_mul_card (K j)
        rw [hDj] at hmul
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 <
          D) (hmul.trans (Nat.mul_div_cancel' hD_dvd).symm)
      have hsum_hitJ : (∑ j ∈ hitJ, χ (v j)) = 0 := by
        have hzero_rest : ∀ i ∈ hitAll, i ∉ hitJ →
            χ (v i) * (∑ k ∈ Finset.univ.filter (· ∈ K i), χ k) = 0 := by
          intro i hi hni
          have hle : (K i).index ≤ D := himax_max i (Finset.mem_univ i)
          have hne : (K i).index ≠ D := by
            intro hEq; apply hni
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hEq⟩,
              (Finset.mem_filter.mp hi).2⟩
          rw [hsum_sub_zero (K i) (by omega), mul_zero]
        have hcollapse : (∑ i ∈ hitAll, χ (v i) * (∑ k ∈ Finset.univ.filter (· ∈ K i), χ k)) =
            ((Nat.card C / D : ℕ) : ℂ) * ∑ j ∈ hitJ, χ (v j) := by
          rw [← Finset.sum_subset hhitJ_sub hzero_rest, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          have hDj : (K j).index = D := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
          rw [hsum_sub_eq (K j) hDj, hcardK_eq j hj, mul_comm]
        rw [hcollapse] at hsum_x
        have hdiv_pos : 0 < Nat.card C / D :=
          Nat.div_pos (Nat.le_of_dvd (Nat.card_pos (α := C)) hD_dvd) (by omega)
        have hdiv_ne : ((Nat.card C / D : ℕ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hdiv_pos
        exact (mul_eq_zero.mp hsum_x.symm).resolve_left hdiv_ne
      have hhitJ_ne : hitJ.Nonempty := by
        rcases Finset.mem_biUnion.mp hx with ⟨j, hjJ, hxj⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨hjJ, hxj⟩⟩
      exact vanishing_root_sum_ge_five hD_cop6 hitJ hhitJ_ne (fun j => χ (v j))
        (fun j _ => hχ_powD (v j)) hsum_hitJ
    have hdouble : (5 : ℚ) * (W.card : ℚ) ≤ ∑ j ∈ J, (Nat.card (M j) : ℚ) := by
      have hnat : 5 * W.card ≤ ∑ j ∈ J, Nat.card (M j) := by
        calc 5 * W.card = ∑ _x ∈ W, 5 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ x ∈ W, (J.filter (fun j => x ∈ (Finset.univ.filter (· ∈ M j)).image (u j *
            ·))).card :=
                Finset.sum_le_sum hcov_ge5
          _ = ∑ j ∈ J, (W.filter (fun x => x ∈ (Finset.univ.filter (· ∈ M j)).image (u j *
            ·))).card := by
                simp_rw [Finset.card_filter]; exact Finset.sum_comm
          _ = ∑ j ∈ J, Nat.card (M j) := by
                apply Finset.sum_congr rfl; intro j hj
                have hsub : (Finset.univ.filter (· ∈ M j)).image (u j * ·) ⊆ W :=
                  Finset.subset_biUnion_of_mem (fun k => (Finset.univ.filter (· ∈ M k)).image (u k *
                    ·)) hj
                have heq : W.filter (fun x => x ∈ (Finset.univ.filter (· ∈ M j)).image (u j * ·)) =
                    (Finset.univ.filter (· ∈ M j)).image (u j * ·) := by
                  ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun hx => ⟨hsub hx,
                    hx⟩⟩
                rw [heq, Finset.card_image_of_injective _ (mul_right_injective (u j)),
                    Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact_mod_cast hnat
    have hlt4 := two_three_coset_union_lt_four h23 J hJ_ne u M hinj_J
    rw [card_coset_union_eq_finset] at hlt4
    have hW_pos : (0 : ℚ) < (W.card : ℚ) := by
      obtain ⟨j₀, hj₀⟩ := hJ_ne
      exact_mod_cast Finset.card_pos.mpr ⟨u j₀, Finset.mem_biUnion.mpr
        ⟨j₀, hj₀, Finset.mem_image.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, (M
        j₀).one_mem⟩, mul_one _⟩⟩⟩
    linarith

-- Explicit 12-element enumeration of A₄ ⊆ S₄ (zero Fintype(S₄) enumeration, millisecond checks!)
/-- Swap abbreviation on `Fin 4`. -/
abbrev s4Sw (i j : Fin 4) : Equiv.Perm (Fin 4) := Equiv.swap i j
/-- Auxiliary def `s4V1`. -/
def s4V1 : Equiv.Perm (Fin 4) := s4Sw 0 1 * s4Sw 2 3
/-- Auxiliary def `s4V2`. -/
def s4V2 : Equiv.Perm (Fin 4) := s4Sw 0 2 * s4Sw 1 3
/-- Auxiliary def `s4V3`. -/
def s4V3 : Equiv.Perm (Fin 4) := s4Sw 0 3 * s4Sw 1 2
/-- Auxiliary def `s4C012`. -/
def s4C012 : Equiv.Perm (Fin 4) := s4Sw 0 1 * s4Sw 1 2
/-- Auxiliary def `s4C021`. -/
def s4C021 : Equiv.Perm (Fin 4) := s4Sw 0 2 * s4Sw 2 1
/-- Auxiliary def `s4C013`. -/
def s4C013 : Equiv.Perm (Fin 4) := s4Sw 0 1 * s4Sw 1 3
/-- Auxiliary def `s4C031`. -/
def s4C031 : Equiv.Perm (Fin 4) := s4Sw 0 3 * s4Sw 3 1
/-- Auxiliary def `s4C023`. -/
def s4C023 : Equiv.Perm (Fin 4) := s4Sw 0 2 * s4Sw 2 3
/-- Auxiliary def `s4C032`. -/
def s4C032 : Equiv.Perm (Fin 4) := s4Sw 0 3 * s4Sw 3 2
/-- Auxiliary def `s4C123`. -/
def s4C123 : Equiv.Perm (Fin 4) := s4Sw 1 2 * s4Sw 2 3
/-- Auxiliary def `s4C132`. -/
def s4C132 : Equiv.Perm (Fin 4) := s4Sw 1 3 * s4Sw 3 2

private def perm4Tuple (σ : Equiv.Perm (Fin 4)) : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  (σ 0, σ 1, σ 2, σ 3)

private lemma perm4Tuple_injective : Function.Injective perm4Tuple := by
  intro σ τ h
  apply Equiv.ext
  intro i
  fin_cases i
  · simpa [perm4Tuple] using congrArg Prod.fst h
  · simpa [perm4Tuple] using congrArg (fun p => p.2.1) h
  · simpa [perm4Tuple] using congrArg (fun p => p.2.2.1) h
  · simpa [perm4Tuple] using congrArg (fun p => p.2.2.2) h

/-- Auxiliary def `a4Elems`. -/
def a4Elems : Finset (Equiv.Perm (Fin 4)) :=
  {1, s4V1, s4V2, s4V3, s4C012, s4C021, s4C013, s4C031, s4C023, s4C032, s4C123, s4C132}

/-- Cardinality of `S₄` is `24`. -/
theorem s4_card : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl

/-- Cardinality of `A₄` is `12`. -/
theorem a4_card : Nat.card (alternatingGroup (Fin 4)) = 12 := by
  have h := Subgroup.card_mul_index (alternatingGroup (Fin 4))
  have hind : (alternatingGroup (Fin 4)).index = 2 := alternatingGroup.index_eq_two
  rw [hind, s4_card] at h; omega

/-- Cardinality of the explicit enumeration `a4Elems` is `12`. -/
theorem a4Elems_card : a4Elems.card = 12 := by
  let l : List (Equiv.Perm (Fin 4)) :=
    [1, s4V1, s4V2, s4V3, s4C012, s4C021, s4C013, s4C031, s4C023, s4C032, s4C123, s4C132]
  have hnd : l.Nodup := List.Nodup.of_map perm4Tuple (by
    simp only [l, List.map, perm4Tuple, s4V1, s4V2, s4V3, s4C012, s4C021, s4C013, s4C031,
      s4C023, s4C032, s4C123, s4C132, s4Sw, Equiv.Perm.mul_apply, Equiv.Perm.one_apply,
      Equiv.swap_apply_def]
    decide)
  have heq : a4Elems = l.toFinset := by
    ext x; simp [a4Elems, l]
  rw [heq, List.toFinset_card_of_nodup hnd]; rfl

/-- Every element of `a4Elems` is an even permutation. -/
theorem a4Elems_sub_A4 : ∀ σ ∈ a4Elems, Equiv.Perm.sign σ = 1 := by
  have h2sw : ∀ a b c d : Fin 4, a ≠ b → c ≠ d → Equiv.Perm.sign (s4Sw a b * s4Sw c d) = 1 := by
    intro a b c d hab hcd
    rw [map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hcd]; decide
  intro σ hσ
  simp only [a4Elems, Finset.mem_insert, Finset.mem_singleton] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact map_one _
  · exact h2sw 0 1 2 3 (by decide) (by decide)
  · exact h2sw 0 2 1 3 (by decide) (by decide)
  · exact h2sw 0 3 1 2 (by decide) (by decide)
  · exact h2sw 0 1 1 2 (by decide) (by decide)
  · exact h2sw 0 2 2 1 (by decide) (by decide)
  · exact h2sw 0 1 1 3 (by decide) (by decide)
  · exact h2sw 0 3 3 1 (by decide) (by decide)
  · exact h2sw 0 2 2 3 (by decide) (by decide)
  · exact h2sw 0 3 3 2 (by decide) (by decide)
  · exact h2sw 1 2 2 3 (by decide) (by decide)
  · exact h2sw 1 3 3 2 (by decide) (by decide)

/-- `a4Elems` equals the filter of even permutations in `S₄`. -/
theorem a4Elems_eq_filter :
    a4Elems = Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => Equiv.Perm.sign σ = 1) := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro σ hσ; exact Finset.mem_filter.mpr ⟨Finset.mem_univ σ, a4Elems_sub_A4 σ hσ⟩
  · have hcard : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => Equiv.Perm.sign σ = 1)).card =
    12 := by
      have h1 : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => Equiv.Perm.sign σ = 1)).card =
          Nat.card (alternatingGroup (Fin 4)) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        refine Finset.card_bij (fun x _ => x) ?_ ?_ ?_
        · intro x hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩
        · intro _ _ _ _ h; exact h
        · intro x hx
          exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩, rfl⟩
      exact h1.trans a4_card
    rw [hcard, a4Elems_card]

/-- Membership in `a4Elems` from even sign. -/
theorem mem_a4Elems_of_sign_one {σ : Equiv.Perm (Fin 4)} (hσ : Equiv.Perm.sign σ = 1) :
    σ ∈ a4Elems := by
  rw [a4Elems_eq_filter]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hσ⟩

/-- Every even permutation in `S₄` is a product of two elements of order dividing `3`. -/
theorem s4_even_prod_two_order3 :
    ∀ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ = 1 →
      ∃ x y : Equiv.Perm (Fin 4), x ^ 3 = 1 ∧ y ^ 3 = 1 ∧ σ = x * y := by
  have hcheck : ∀ x y σ : Equiv.Perm (Fin 4),
      perm4Tuple (x ^ 3) = perm4Tuple 1 → perm4Tuple (y ^ 3) = perm4Tuple 1 →
      perm4Tuple σ = perm4Tuple (x * y) → x ^ 3 = 1 ∧ y ^ 3 = 1 ∧ σ = x * y :=
    fun _ _ _ h1 h2 h3 => ⟨perm4Tuple_injective h1, perm4Tuple_injective h2,
      perm4Tuple_injective h3⟩
  intro σ hσ
  have hm := mem_a4Elems_of_sign_one hσ
  simp only [a4Elems, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 1, hcheck _ _ _ (by simp [perm4Tuple]) (by simp [perm4Tuple]) (by simp [perm4Tuple])⟩
  · refine ⟨s4C132, s4C021, hcheck _ _ _ ?_ ?_ ?_⟩ <;>
      simp [perm4Tuple, s4V1, s4C132, s4C021, s4Sw, pow_succ, Equiv.swap_apply_def]
  · refine ⟨s4C123, s4C012, hcheck _ _ _ ?_ ?_ ?_⟩ <;>
      simp [perm4Tuple, s4V2, s4C123, s4C012, s4Sw, pow_succ, Equiv.swap_apply_def]
  · refine ⟨s4C132, s4C013, hcheck _ _ _ ?_ ?_ ?_⟩ <;>
      simp [perm4Tuple, s4V3, s4C132, s4C013, s4Sw, pow_succ, Equiv.swap_apply_def]
  · refine ⟨s4C012, 1, hcheck _ _ _ ?_ ?_ ?_⟩ <;>
      simp [perm4Tuple, s4C012, s4Sw, pow_succ, Equiv.swap_apply_def]
  · refine ⟨s4C021, 1, hcheck _ _ _ ?_ ?_ ?_⟩ <;>
      simp [perm4Tuple, s4C021, s4Sw, pow_succ, Equiv.swap_apply_def]
  · refine ⟨s4C013, 1, hcheck _ _ _ ?_ ?_ ?_⟩ <;>
      simp [perm4Tuple, s4C013, s4Sw, pow_succ, Equiv.swap_apply_def]
  · refine ⟨s4C031, 1, hcheck _ _ _ ?_ ?_ ?_⟩ <;>
      simp [perm4Tuple, s4C031, s4Sw, pow_succ, Equiv.swap_apply_def]
  · refine ⟨s4C023, 1, hcheck _ _ _ ?_ ?_ ?_⟩ <;>
      simp [perm4Tuple, s4C023, s4Sw, pow_succ, Equiv.swap_apply_def]
  · refine ⟨s4C032, 1, hcheck _ _ _ ?_ ?_ ?_⟩ <;>
      simp [perm4Tuple, s4C032, s4Sw, pow_succ, Equiv.swap_apply_def]
  · refine ⟨s4C123, 1, hcheck _ _ _ ?_ ?_ ?_⟩ <;>
      simp [perm4Tuple, s4C123, s4Sw, pow_succ, Equiv.swap_apply_def]
  · refine ⟨s4C132, 1, hcheck _ _ _ ?_ ?_ ?_⟩ <;>
      simp [perm4Tuple, s4C132, s4Sw, pow_succ, Equiv.swap_apply_def]

/-- Every even permutation in `S₄` is a product of two squares. -/
theorem s4_even_prod_two_squares :
    ∀ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ = 1 →
      ∃ x y : Equiv.Perm (Fin 4), σ = x ^ 2 * y ^ 2 := by
  intro σ hσ
  obtain ⟨a, b, ha3, hb3, rfl⟩ := s4_even_prod_two_order3 σ hσ
  refine ⟨a ^ 2, b ^ 2, ?_⟩
  have hsq : ∀ z : Equiv.Perm (Fin 4), z ^ 3 = 1 → (z ^ 2) ^ 2 = z := fun z hz => by
    rw [← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_succ, hz, one_mul]
  rw [hsq a ha3, hsq b hb3]

/-- There are `9` squares in `A₄`. -/
theorem s4_a4_sq_card :
    (a4Elems.image (· ^ 2)).card = 9 := by
  rw [← Finset.card_image_of_injective (a4Elems.image (· ^ 2)) perm4Tuple_injective]
  let l : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
    ([1, s4V1, s4V2, s4V3, s4C012, s4C021, s4C013, s4C031, s4C023, s4C032, s4C123,
      s4C132] : List (Equiv.Perm (Fin 4))).map (fun x => perm4Tuple (x ^ 2))
  have heq : (a4Elems.image (· ^ 2)).image perm4Tuple = l.toFinset := by
    ext t
    simp only [Finset.mem_image, a4Elems, Finset.mem_insert, Finset.mem_singleton,
      List.mem_toFinset, l, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x ^ 2, ⟨x, hx, rfl⟩, rfl⟩
  rw [heq]
  simp only [l, List.map, perm4Tuple, s4V1, s4V2, s4V3, s4C012, s4C021, s4C013, s4C031,
    s4C023, s4C032, s4C123, s4C132, s4Sw, pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply,
    Equiv.Perm.one_apply, Equiv.swap_apply_def]
  decide

/-- The `2`-torsion elements of `A₄` form the Klein four-group `{1, s4V1, s4V2, s4V3}`. -/
theorem a4Elems_v4_eq :
    a4Elems.filter (fun x => x ^ 2 = 1) = {1, s4V1, s4V2, s4V3} := by
  ext x
  simp only [a4Elems, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, h2⟩
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp
    · simp
    · exfalso; have := congrArg perm4Tuple h2
      simp [perm4Tuple, s4C012, s4Sw, pow_succ, Equiv.swap_apply_def] at this
    · exfalso; have := congrArg perm4Tuple h2
      simp [perm4Tuple, s4C021, s4Sw, pow_succ, Equiv.swap_apply_def] at this
    · exfalso; have := congrArg perm4Tuple h2
      simp [perm4Tuple, s4C013, s4Sw, pow_succ, Equiv.swap_apply_def] at this
    · exfalso; have := congrArg perm4Tuple h2
      simp [perm4Tuple, s4C031, s4Sw, pow_succ, Equiv.swap_apply_def] at this
    · exfalso; have := congrArg perm4Tuple h2
      simp [perm4Tuple, s4C023, s4Sw, pow_succ, Equiv.swap_apply_def] at this
    · exfalso; have := congrArg perm4Tuple h2
      simp [perm4Tuple, s4C032, s4Sw, pow_succ, Equiv.swap_apply_def] at this
    · exfalso; have := congrArg perm4Tuple h2
      simp [perm4Tuple, s4C123, s4Sw, pow_succ, Equiv.swap_apply_def] at this
    · exfalso; have := congrArg perm4Tuple h2
      simp [perm4Tuple, s4C132, s4Sw, pow_succ, Equiv.swap_apply_def] at this
  · rintro (rfl | rfl | rfl | rfl) <;>
      refine ⟨by simp, perm4Tuple_injective ?_⟩ <;>
      simp [perm4Tuple, s4V1, s4V2, s4V3, s4Sw, pow_succ, Equiv.swap_apply_def]

/-- Product of two `2`-torsion even permutations in `S₄` is `2`-torsion. -/
theorem s4_v4_mul :
    ∀ x y : Equiv.Perm (Fin 4),
      Equiv.Perm.sign x = 1 → x ^ 2 = 1 → Equiv.Perm.sign y = 1 → y ^ 2 = 1 → (x * y) ^ 2 = 1 := by
  intro x y hx hx2 hy hy2
  have hx' : x ∈ ({1, s4V1, s4V2, s4V3} : Finset (Equiv.Perm (Fin 4))) := by
    rw [← a4Elems_v4_eq]; exact Finset.mem_filter.mpr ⟨mem_a4Elems_of_sign_one hx, hx2⟩
  have hy' : y ∈ ({1, s4V1, s4V2, s4V3} : Finset (Equiv.Perm (Fin 4))) := by
    rw [← a4Elems_v4_eq]; exact Finset.mem_filter.mpr ⟨mem_a4Elems_of_sign_one hy, hy2⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
  rcases hx' with rfl | rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl | rfl <;>
    exact perm4Tuple_injective (by
      simp [perm4Tuple, s4V1, s4V2, s4V3, s4Sw, pow_succ, Equiv.swap_apply_def])

/-- Conjugation preserves `2`-torsion in `S₄`. -/
theorem s4_v4_conj :
    ∀ x g : Equiv.Perm (Fin 4),
      Equiv.Perm.sign x = 1 → x ^ 2 = 1 → (g * x * g⁻¹) ^ 2 = 1 := by
  intro x g _ hx
  rw [conj_pow, hx, mul_one, mul_inv_cancel]

/-- Cardinality of the Klein four-group in `A₄` is `4`. -/
theorem a4Elems_v4_card :
    (a4Elems.filter (fun x => x ^ 2 = 1)).card = 4 := by
  rw [a4Elems_v4_eq]
  let l : List (Equiv.Perm (Fin 4)) := [1, s4V1, s4V2, s4V3]
  have hnd : l.Nodup := List.Nodup.of_map perm4Tuple (by
    simp only [l, List.map, perm4Tuple, s4V1, s4V2, s4V3, s4Sw, Equiv.Perm.mul_apply,
      Equiv.Perm.one_apply, Equiv.swap_apply_def]
    decide)
  have heq : ({1, s4V1, s4V2, s4V3} : Finset (Equiv.Perm (Fin 4))) = l.toFinset := by
    ext x; simp [l]
  rw [heq, List.toFinset_card_of_nodup hnd]; rfl

/-- `A₄` has no elements of order `4` (checked on `a4Elems`). -/
theorem a4Elems_no_order4 :
    ∀ x ∈ a4Elems, x ^ 4 = 1 → x ^ 2 = 1 := by
  intro x hx h4
  simp only [a4Elems, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact perm4Tuple_injective (by simp [perm4Tuple])
  · exact perm4Tuple_injective (by
      simp [perm4Tuple, s4V1, s4Sw, pow_succ, Equiv.swap_apply_def])
  · exact perm4Tuple_injective (by
      simp [perm4Tuple, s4V2, s4Sw, pow_succ, Equiv.swap_apply_def])
  · exact perm4Tuple_injective (by
      simp [perm4Tuple, s4V3, s4Sw, pow_succ, Equiv.swap_apply_def])
  · exfalso; have := congrArg perm4Tuple h4
    simp [perm4Tuple, s4C012, s4Sw, pow_succ, Equiv.swap_apply_def] at this
  · exfalso; have := congrArg perm4Tuple h4
    simp [perm4Tuple, s4C021, s4Sw, pow_succ, Equiv.swap_apply_def] at this
  · exfalso; have := congrArg perm4Tuple h4
    simp [perm4Tuple, s4C013, s4Sw, pow_succ, Equiv.swap_apply_def] at this
  · exfalso; have := congrArg perm4Tuple h4
    simp [perm4Tuple, s4C031, s4Sw, pow_succ, Equiv.swap_apply_def] at this
  · exfalso; have := congrArg perm4Tuple h4
    simp [perm4Tuple, s4C023, s4Sw, pow_succ, Equiv.swap_apply_def] at this
  · exfalso; have := congrArg perm4Tuple h4
    simp [perm4Tuple, s4C032, s4Sw, pow_succ, Equiv.swap_apply_def] at this
  · exfalso; have := congrArg perm4Tuple h4
    simp [perm4Tuple, s4C123, s4Sw, pow_succ, Equiv.swap_apply_def] at this
  · exfalso; have := congrArg perm4Tuple h4
    simp [perm4Tuple, s4C132, s4Sw, pow_succ, Equiv.swap_apply_def] at this

/-- `A₄` has no elements of order `4`. -/
theorem s4_no_order4 :
    ∀ x : Equiv.Perm (Fin 4), Equiv.Perm.sign x = 1 → x ^ 4 = 1 → x ^ 2 = 1 :=
  fun x hx hx4 => a4Elems_no_order4 x (mem_a4Elems_of_sign_one hx) hx4

/-- Auxiliary def `a4V4`. -/
def a4V4 : Subgroup (alternatingGroup (Fin 4)) where
  carrier := {x | x ^ 2 = 1}
  mul_mem' := fun {x y} hx hy => Subtype.ext (s4_v4_mul x.val y.val x.property
    (congrArg Subtype.val hx) y.property (congrArg Subtype.val hy))
  one_mem' := by simp
  inv_mem' := fun {x} hx => by change x⁻¹ ^ 2 = 1; rw [inv_pow, hx, inv_one]

private instance : a4V4.Normal :=
  ⟨fun x hx g => Subtype.ext (s4_v4_conj x.val g.val x.property (congrArg Subtype.val hx))⟩

/-- Cardinality of `a4V4` is `4`. -/
theorem a4_V4_card_eq : Nat.card a4V4 = 4 := by
  classical
  have : Fintype a4V4 := Fintype.ofFinite a4V4
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hbij : (Finset.univ.filter (fun x : alternatingGroup (Fin 4) => x ∈ a4V4)).card =
      (a4Elems.filter (fun x => x ^ 2 = 1)).card := by
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      have hx2 : x ^ 2 = 1 := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨mem_a4Elems_of_sign_one x.property, congrArg Subtype.val hx2⟩
    · intro x₁ _ x₂ _ heq; exact Subtype.ext heq
    · intro σ hσ
      rcases Finset.mem_filter.mp hσ with ⟨hσ_mem, hσ2⟩
      exact ⟨⟨σ, a4Elems_sub_A4 σ hσ_mem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Subtype.ext hσ2⟩, rfl⟩
  rw [hbij, a4Elems_v4_card]

/-- `A₄` has no subgroup of order `6` (squares of elements cover 9 elements). -/
theorem a4_no_subgroup_card_six (U : Subgroup (alternatingGroup (Fin 4))) :
    Nat.card U ≠ 6 := by
  classical
  intro h6
  have hind : U.index = 2 := by
    have := Subgroup.card_mul_index U
    rw [h6, a4_card] at this; omega
  have : U.Normal := Subgroup.normal_of_index_eq_two hind
  have hsq : ∀ x : alternatingGroup (Fin 4), x ^ 2 ∈ U := by
    intro x
    have hq : (QuotientGroup.mk' U x) ^ 2 = 1 := by
      have := pow_natCard_eq_one (QuotientGroup.mk' U x)
      rwa [← Subgroup.index_eq_card, hind] at this
    rw [← map_pow] at hq
    exact (QuotientGroup.eq_one_iff _).mp hq
  have hsq9 : ((Finset.univ : Finset (alternatingGroup (Fin 4))).image (fun x => x ^ 2)).card =
    9 := by
    rw [← s4_a4_sq_card]
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨τ, _, rfl⟩
      exact Finset.mem_image.mpr ⟨τ.val, mem_a4Elems_of_sign_one τ.property, rfl⟩
    · intro x₁ _ x₂ _ heq; exact Subtype.ext heq
    · intro σ hσ
      rcases Finset.mem_image.mp hσ with ⟨τ, hτ, rfl⟩
      exact ⟨⟨τ, a4Elems_sub_A4 τ hτ⟩ ^ 2,
        Finset.mem_image.mpr ⟨⟨τ, a4Elems_sub_A4 τ hτ⟩, Finset.mem_univ _, rfl⟩, rfl⟩
  have hsub : (Finset.univ.image (fun x : alternatingGroup (Fin 4) => x ^ 2)) ⊆
      Finset.univ.filter (· ∈ U) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsq x⟩
  have hle := Finset.card_le_card hsub
  rw [hsq9] at hle
  have hUcard : (Finset.univ.filter (· ∈ U)).card = 6 := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact h6
  omega

/-- Helper: `n`-torsion subgroup of any abelian group (avoids heavy `isDefEq` on nested subtypes).
-/
def torsionSubgroup {M : Type*} [Group M] (hcomm : ∀ x y : M, x * y = y * x) (n : ℕ) :
    Subgroup M where
  carrier := {x : M | x ^ n = 1}
  mul_mem' := fun {x y} hx hy => by
    have hx' : x ^ n = 1 := hx
    have hy' : y ^ n = 1 := hy
    have hpow : ∀ k : ℕ, (x * y) ^ k = x ^ k * y ^ k := fun k => by
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ, pow_succ, pow_succ, ihk]
        calc x ^ k * y ^ k * (x * y) = x ^ k * (y ^ k * x) * y := by group
          _ = x ^ k * (x * y ^ k) * y := by rw [hcomm (y ^ k) x]
          _ = x ^ k * x * (y ^ k * y) := by group
    change (x * y) ^ n = 1
    rw [hpow n, hx', hy', mul_one]
  one_mem' := one_pow n
  inv_mem' := fun {x} hx => by
    have hx' : x ^ n = 1 := hx
    change x⁻¹ ^ n = 1
    rw [inv_pow, hx', inv_one]

/-- In any finite abelian group of order `3 * 2^s`, the `3`-torsion subgroup has order `3`. -/
theorem torsionSubgroup_card_three {M : Type*} [Group M] [Finite M]
    (hcomm : ∀ x y : M, x * y = y * x) {s : ℕ} (hM : Nat.card M = 3 * 2 ^ s) :
    Nat.card (torsionSubgroup hcomm 3) = 3 := by
  have : Fintype M := Fintype.ofFinite M
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨x₀, hx₀⟩ := exists_prime_orderOf_dvd_card (G := M) 3
    (by rw [← Nat.card_eq_fintype_card, hM]; exact dvd_mul_right 3 _)
  let S3M := torsionSubgroup hcomm 3
  have hzp_le : Subgroup.zpowers x₀ ≤ S3M := by
    rintro _ ⟨k, rfl⟩
    change (x₀ ^ k) ^ 3 = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hx₀, pow_orderOf_eq_one,
      one_zpow]
  have hS3M_dvd : Nat.card S3M ∣ 3 * 2 ^ s := hM ▸ Subgroup.card_subgroup_dvd_card S3M
  have hnot2 : ¬ 2 ∣ Nat.card S3M := by
    intro h2
    have : Fintype S3M := Fintype.ofFinite S3M
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card (G := S3M) 2
      (by rw [← Nat.card_eq_fintype_card]; exact h2)
    have h1 : y ^ 3 = 1 := Subtype.ext y.property
    have h2' : y ^ 2 = 1 := hy ▸ pow_orderOf_eq_one y
    have hy1 : y = 1 := by
      have hmul : y * y ^ 2 = y ^ 3 := (pow_succ' y 2).symm
      rw [h2', mul_one, h1] at hmul; exact hmul
    rw [hy1, orderOf_one] at hy; omega
  have hS3M_dvd3 : Nat.card S3M ∣ 3 :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).pow_left s).symm.dvd_of_dvd_mul_right hS3M_dvd
  have h3_dvd : 3 ∣ Nat.card S3M := by
    have := card_dvd_of_le hzp_le; rwa [Nat.card_zpowers, hx₀] at this
  exact Nat.dvd_antisymm hS3M_dvd3 h3_dvd

private lemma normal_A4_V_props {K : Type*} [Group K] [Finite K]
    (eK : K ≃* alternatingGroup (Fin 4)) :
    let V : Subgroup K := a4V4.comap eK.toMonoidHom
    Nat.card K = 12 ∧ Nat.card V = 4 ∧
    (∀ U : Subgroup K,
      Nat.card U = 1 ∨ Nat.card U = 2 ∨ Nat.card U = 3 ∨ Nat.card U = 4 ∨ Nat.card U = 12) ∧
    (∀ U : Subgroup K, ¬ 3 ∣ Nat.card U → U ≤ V) ∧
    (∀ U : Subgroup K, Nat.card U = 3 → ∀ y₀ g : K, ∃ v ∈ V, ∃ u ∈ U, y₀ * v = g * u) := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have hK_card : Nat.card K = 12 := (Nat.card_congr eK.toEquiv).trans a4_card
  let V : Subgroup K := a4V4.comap eK.toMonoidHom
  have hV_card : Nat.card V = 4 := by
    have heq : Nat.card V = Nat.card a4V4 := Nat.card_congr
      { toFun := fun x => ⟨eK x.val, x.property⟩
        invFun := fun y => ⟨eK.symm y.val, by simp [V, y.property]⟩
        left_inv := fun _ => by ext; simp
        right_inv := fun _ => by ext; simp }
    rw [heq, a4_V4_card_eq]
  have hU_cases : ∀ U : Subgroup K,
      Nat.card U = 1 ∨ Nat.card U = 2 ∨ Nat.card U = 3 ∨ Nat.card U = 4 ∨ Nat.card U = 12 := by
    intro U
    have hdvd : Nat.card U ∣ 12 := hK_card ▸ Subgroup.card_subgroup_dvd_card U
    have hne6 : Nat.card U ≠ 6 := by
      intro h6
      let U' : Subgroup (alternatingGroup (Fin 4)) := U.map eK.toMonoidHom
      have hcardU' : Nat.card U' = 6 := by
        have heq : Nat.card U' = Nat.card U := Nat.card_congr
          (Equiv.ofBijective (fun x : U => (⟨eK x.val, ⟨x.val, x.property, rfl⟩⟩ : U'))
            ⟨fun a b h => Subtype.ext (eK.injective (Subtype.mk.inj h)),
             fun ⟨_, y, hy, rfl⟩ => ⟨⟨y, hy⟩, rfl⟩⟩).symm
        rw [heq, h6]
      exact a4_no_subgroup_card_six U' hcardU'
    have hle : Nat.card U ≤ 12 := Nat.le_of_dvd (by decide) hdvd
    have hpos : 0 < Nat.card U := Nat.card_pos
    interval_cases h : Nat.card U <;> simp_all
  have hU_le_V : ∀ U : Subgroup K, ¬ 3 ∣ Nat.card U → U ≤ V := by
    intro U hndvd x hx
    have hord_dvd : orderOf x ∣ 4 := by
      have hdvd : orderOf x ∣ Nat.card U := orderOf_dvd_card_of_mem hx
      rcases hU_cases U with h1 | h2 | h3 | h4 | h12
      · rw [h1] at hdvd; exact dvd_trans hdvd (by decide)
      · rw [h2] at hdvd; exact dvd_trans hdvd (by decide)
      · exact absurd (by omega) hndvd
      · rwa [h4] at hdvd
      · exact absurd (by omega) hndvd
    have hpow4 : (eK x) ^ 4 = 1 := by
      rw [← map_pow, orderOf_dvd_iff_pow_eq_one.mp hord_dvd, map_one]
    exact Subtype.ext (s4_no_order4 (eK x).val (eK x).property (congrArg Subtype.val hpow4))
  have hcoset_hit_V : ∀ (U : Subgroup K), Nat.card U = 3 → ∀ (y₀ g : K),
      ∃ v ∈ V, ∃ u ∈ U, y₀ * v = g * u := by
    intro U hU3 y₀ g
    let f : V × U → K := fun p => p.1.val * p.2.val
    have hfinj : Function.Injective f := by
      rintro ⟨⟨v₁, hv₁⟩, ⟨u₁, hu₁⟩⟩ ⟨⟨v₂, hv₂⟩, ⟨u₂, hu₂⟩⟩ heq
      change v₁ * u₁ = v₂ * u₂ at heq
      have hmem : v₂⁻¹ * v₁ = u₂ * u₁⁻¹ := by
        calc v₂⁻¹ * v₁ = v₂⁻¹ * (v₁ * u₁) * u₁⁻¹ := by group
          _ = v₂⁻¹ * (v₂ * u₂) * u₁⁻¹ := by rw [heq]
          _ = u₂ * u₁⁻¹ := by group
      have hinV : u₂ * u₁⁻¹ ∈ V := hmem ▸ V.mul_mem (V.inv_mem hv₂) hv₁
      have hinU : u₂ * u₁⁻¹ ∈ U := U.mul_mem hu₂ (U.inv_mem hu₁)
      have ho1 : orderOf (u₂ * u₁⁻¹) ∣ 4 := hV_card ▸ orderOf_dvd_card_of_mem hinV
      have ho2 : orderOf (u₂ * u₁⁻¹) ∣ 3 := hU3 ▸ orderOf_dvd_card_of_mem hinU
      have h1 : u₂ * u₁⁻¹ = 1 :=
        orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one
          ((by decide : Nat.Coprime 4 3).gcd_eq_one ▸ Nat.dvd_gcd ho1 ho2))
      have hu_eq : u₁ = u₂ := by
        calc u₁ = 1 * u₁ := (one_mul _).symm
          _ = (u₂ * u₁⁻¹) * u₁ := by rw [h1]
          _ = u₂ := by group
      have hv_eq : v₁ = v₂ := mul_right_cancel (hu_eq ▸ heq)
      exact Prod.ext (Subtype.ext hv_eq) (Subtype.ext hu_eq)
    have hfsurj : Function.Surjective f :=
      Finite.injective_iff_surjective_of_equiv
        (Fintype.equivOfCardEq (by
          rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
              ← Nat.card_eq_fintype_card, hV_card, hU3, hK_card])) |>.mp hfinj
    obtain ⟨⟨⟨v, hv⟩, ⟨u, hu⟩⟩, hvu⟩ := hfsurj (y₀⁻¹ * g)
    refine ⟨v, hv, u⁻¹, U.inv_mem hu, ?_⟩
    change v * u = y₀⁻¹ * g at hvu
    calc y₀ * v = y₀ * (v * u) * u⁻¹ := by group
      _ = y₀ * (y₀⁻¹ * g) * u⁻¹ := by rw [hvu]
      _ = g * u⁻¹ := by group
  exact ⟨hK_card, hV_card, hU_cases, hU_le_V, hcoset_hit_V⟩

open Classical in
private lemma normal_A4_J_nonempty {B : Type*} [Group B] [Finite B] (K : Subgroup B) [K.Normal]
    (hK_card : Nat.card K = 12) {r : ℕ} (hQ : Nat.card (B ⧸ K) = 2 ^ r)
    {ι : Type*} [Fintype ι] (P : ExactCovering B ι) (hcard : 1 < Fintype.card ι)
    (hdistinct : ∀ i j : ι, i ≠ j → (P.parts i).index ≠ (P.parts j).index) :
    (Finset.univ.filter (fun i => ¬ 3 ∣ Nat.card ((P.parts i).subgroupOf K))).Nonempty := by
  have : Fintype B := Fintype.ofFinite B
  let π : B →* B ⧸ K := QuotientGroup.mk' K
  let U (i : ι) : Subgroup K := (P.parts i).subgroupOf K
  let L (i : ι) : Subgroup (B ⧸ K) := (P.parts i).map π
  let J : Finset ι := Finset.univ.filter (fun i => ¬ 3 ∣ Nat.card (U i))
  change J.Nonempty
  by_contra hJ_empty
  rw [Finset.not_nonempty_iff_eq_empty] at hJ_empty
  have hall3 : ∀ i : ι, 3 ∣ Nat.card (U i) := by
    intro i; by_contra hnd
    have : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnd⟩
    rw [hJ_empty] at this; exact Finset.notMem_empty i this
  have hall_pow2 : ∀ i : ι, ∃ k ≥ 1, (P.parts i).index = 2 ^ k := by
    intro i
    have hUi_idx : (U i).index ∣ 2 ^ 2 := by
      have h1 := Subgroup.index_mul_card (U i)
      rw [hK_card] at h1
      rcases hall3 i with ⟨q, hq⟩
      rw [hq] at h1
      have hmul : 3 * ((U i).index * q) = 3 * 4 := by linarith
      exact ⟨q, (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hmul).symm⟩
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hUi_idx with ⟨a, _, ha⟩
    have hLi_idx : (L i).index ∣ 2 ^ r := by
      rw [← hQ]; exact ⟨Nat.card (L i), (Subgroup.index_mul_card (L i)).symm⟩
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hLi_idx with ⟨b, _, hb⟩
    have hidx : (P.parts i).index = 2 ^ (b + a) := by
      rw [index_mul_eq_quotient_mul_inter K (P.parts i), ha, hb, pow_add]
    have hne1 : (P.parts i).index ≠ 1 := by
      intro h1
      have htop : P.parts i = ⊤ := Subgroup.index_eq_one.mp h1
      obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card hcard i
      have h1_mem : P.reps j ∈ P.reps i • (P.parts i : Set B) :=
        ⟨(P.reps i)⁻¹ * P.reps j, htop.symm ▸ Subgroup.mem_top _, by
          change P.reps i * ((P.reps i)⁻¹ * P.reps j) = P.reps j; group⟩
      have h2_mem : P.reps j ∈ P.reps j • (P.parts j : Set B) :=
        ⟨1, (P.parts j).one_mem, mul_one _⟩
      exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i)
        (Set.mem_univ j) hj.symm) h1_mem h2_mem
    have hpos : 1 ≤ b + a := by
      by_contra h0; have hz : b + a = 0 := by omega
      rw [hz, pow_zero] at hidx; exact hne1 hidx
    exact ⟨b + a, hpos, hidx⟩
  let kOf (i : ι) : ℕ := Classical.choose (hall_pow2 i)
  have hk_spec : ∀ i : ι, 1 ≤ kOf i ∧ (P.parts i).index = 2 ^ (kOf i) :=
    fun i => Classical.choose_spec (hall_pow2 i)
  have hι_ne : (Finset.univ : Finset ι).Nonempty :=
    Fintype.card_pos_iff.mp (by omega) |> fun ⟨i⟩ => ⟨i, Finset.mem_univ i⟩
  obtain ⟨imax, _, himax⟩ := Finset.exists_max_image Finset.univ kOf hι_ne
  let kmax := kOf imax
  have hkinj : Set.InjOn (fun i => kmax - kOf i) ((Finset.univ : Finset ι) : Set ι) := by
    intro i₁ _ i₂ _ heq
    dsimp only at heq
    by_contra hne
    have h1 : kOf i₁ ≤ kmax := himax i₁ (Finset.mem_univ i₁)
    have h2 : kOf i₂ ≤ kmax := himax i₂ (Finset.mem_univ i₂)
    have hkeq : kOf i₁ = kOf i₂ := by omega
    exact hdistinct i₁ i₂ hne (by rw [(hk_spec i₁).2, (hk_spec i₂).2, hkeq])
  have hsum_one : (∑ i : ι, (1 : ℚ) / ((P.parts i).index : ℚ)) = 1 := by
    have hcov : (Finset.univ : Finset B) =
        Finset.univ.biUnion (fun i => (Finset.univ.filter (· ∈ P.parts i)).image (P.reps i *
          ·)) := by
      ext g; simp only [Finset.mem_univ, true_iff, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_filter, true_and]
      have hg : g ∈ ⋃ i, P.reps i • (P.parts i : Set B) := by rw [P.covers]; trivial
      rcases Set.mem_iUnion.mp hg with ⟨i, h, hh, hgh⟩; exact ⟨i, h, hh, hgh⟩
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset ι)
        (fun i => (Finset.univ.filter (· ∈ P.parts i)).image (P.reps i * ·)) := by
      intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]
      intro g hgi hgj
      rcases Finset.mem_image.mp hgi with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hgj with ⟨b, hb, hba⟩
      exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i) (Set.mem_univ j) hij)
        ⟨a, (Finset.mem_filter.mp ha).2, rfl⟩ ⟨b, (Finset.mem_filter.mp hb).2, hba⟩
    have hcardB : Nat.card B = ∑ i : ι, Nat.card (P.parts i) := by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ, hcov, Finset.card_biUnion hdisj]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.card_image_of_injective _ (mul_right_injective _),
          Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hBpos : (0 : ℚ) < (Nat.card B : ℚ) := by exact_mod_cast (Nat.card_pos (α := B))
    have hmulB : (∑ i : ι, (1 : ℚ) / ((P.parts i).index : ℚ)) * (Nat.card B : ℚ) =
      (Nat.card B : ℚ) := by
      rw [Finset.sum_mul]
      have hterm : ∀ i : ι, (1 : ℚ) / ((P.parts i).index : ℚ) * (Nat.card B : ℚ) =
          (Nat.card (P.parts i) : ℚ) := by
        intro i
        have h1 := Subgroup.index_mul_card (P.parts i)
        have hne0 : ((P.parts i).index : ℚ) ≠ 0 :=
          by exact_mod_cast (Subgroup.index_ne_zero_of_finite (H := P.parts i))
        rw [← h1]; push_cast; field_simp [hne0]
      rw [Finset.sum_congr rfl (fun i _ => hterm i)]
      exact_mod_cast hcardB.symm
    exact mul_right_cancel₀ (ne_of_gt hBpos) (by linarith)
  have hmul_lt : (∑ i : ι, ((2 ^ (kmax - kOf i) : ℕ) : ℚ)) < ((2 ^ kmax : ℕ) : ℚ) := by
    rw [← Finset.sum_image (f := fun m => ((2 ^ m : ℕ) : ℚ)) hkinj]
    have hlt := sum_prime_pow_lt (q := 2) (k := kmax - 1) (by decide)
      (s := Finset.univ.image (fun i => kmax - kOf i)) (by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨i, _, rfl⟩
        have h1 := (hk_spec i).1; have h2 := himax i (Finset.mem_univ i); omega)
    have h2k : ((2 : ℚ) / ((2 : ℚ) - 1)) * ((2 ^ (kmax - 1) : ℕ) : ℚ) = ((2 ^ kmax : ℕ) : ℚ) := by
      have hkmax_pos : 1 ≤ kmax := (hk_spec imax).1
      have heq : 2 * 2 ^ (kmax - 1) = 2 ^ kmax := by
        rw [← pow_succ', Nat.sub_add_cancel hkmax_pos]
      norm_num; exact_mod_cast heq
    linarith
  have hmul_eq : (∑ i : ι, ((2 ^ (kmax - kOf i) : ℕ) : ℚ)) = ((2 ^ kmax : ℕ) : ℚ) := by
    have h1 : (∑ i : ι, (1 : ℚ) / ((P.parts i).index : ℚ)) * ((2 ^ kmax : ℕ) : ℚ) =
        1 * ((2 ^ kmax : ℕ) : ℚ) := congrArg (· * ((2 ^ kmax : ℕ) : ℚ)) hsum_one
    rw [Finset.sum_mul, one_mul] at h1
    rw [← h1]
    apply Finset.sum_congr rfl
    intro i _
    have hle : kOf i ≤ kmax := himax i (Finset.mem_univ i)
    have hpow : 2 ^ (kmax - kOf i) * 2 ^ (kOf i) = 2 ^ kmax := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [(hk_spec i).2]
    have hne0 : ((2 ^ (kOf i) : ℕ) : ℚ) ≠ 0 := by positivity
    have hpow_q : ((2 ^ (kmax - kOf i) : ℕ) : ℚ) * ((2 ^ (kOf i) : ℕ) : ℚ) =
      ((2 ^ kmax : ℕ) : ℚ) :=
      by exact_mod_cast hpow
    field_simp [hne0]; linarith
  linarith

open Classical in
private lemma normal_A4_fiber_ge {B : Type*} [Group B] [Fintype B] (K : Subgroup B) [K.Normal]
    [Fintype (B ⧸ K)]
    (V : Subgroup K) (hK_card : Nat.card K = 12) (hV_card : Nat.card V = 4)
    (hU_cases : ∀ U : Subgroup K,
      Nat.card U = 1 ∨ Nat.card U = 2 ∨ Nat.card U = 3 ∨ Nat.card U = 4 ∨ Nat.card U = 12)
    (hU_le_V : ∀ U : Subgroup K, ¬ 3 ∣ Nat.card U → U ≤ V)
    (hcoset_hit_V : ∀ U : Subgroup K, Nat.card U = 3 → ∀ y₀ g : K,
      ∃ v ∈ V, ∃ u ∈ U, y₀ * v = g * u)
    {ι : Type*} [Fintype ι] (P : ExactCovering B ι)
    {jstar : ι}
    (hjstar_J : jstar ∈ Finset.univ.filter (fun i => ¬ 3 ∣ Nat.card ((P.parts i).subgroupOf K)))
    {x : B ⧸ K}
    (hx : x ∈ (Finset.univ.filter (· ∈ (P.parts jstar).map (QuotientGroup.mk' K))).image
      (QuotientGroup.mk' K (P.reps jstar) * ·)) :
    3 * Nat.card ((P.parts jstar).subgroupOf K) ≤
      (((Finset.univ.filter (fun i => ¬ 3 ∣ Nat.card ((P.parts i).subgroupOf K))).biUnion
        (fun j => (Finset.univ.filter (· ∈ P.parts j)).image (P.reps j * ·))).filter
          (fun g => QuotientGroup.mk' K g = x)).card := by
  let π : B →* B ⧸ K := QuotientGroup.mk' K
  let U (i : ι) : Subgroup K := (P.parts i).subgroupOf K
  let J : Finset ι := Finset.univ.filter (fun i => ¬ 3 ∣ Nat.card (U i))
  let UnionJ : Finset B := J.biUnion (fun j => (Finset.univ.filter (· ∈ P.parts j)).image
    (P.reps j * ·))
  change 3 * Nat.card (U jstar) ≤ (UnionJ.filter (fun g => π g = x)).card
  rcases Finset.mem_image.mp hx with ⟨y, hy, hyx⟩
  rcases (Finset.mem_filter.mp hy).2 with ⟨h₀, hh₀, rfl⟩
  let rx : B := P.reps jstar * h₀
  have hrx : π rx = x := by rw [map_mul]; exact hyx
  let F : Finset B := Finset.univ.filter (fun g => π g = x)
  have hF_card : F.card = 12 := by
    have hset : F = (Finset.univ.filter (· ∈ K)).image (rx * ·) := by
      ext g; simp only [F, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hπ; refine ⟨rx⁻¹ * g, ?_, by group⟩
        rw [← QuotientGroup.eq_one_iff]; change π (rx⁻¹ * g) = 1
        rw [map_mul, map_inv, hrx, hπ, inv_mul_cancel]
      · rintro ⟨k, hk, rfl⟩
        have h1 : π k = 1 := (QuotientGroup.eq_one_iff k).mpr hk
        rw [map_mul, hrx, h1, mul_one]
    rw [hset, Finset.card_image_of_injective _ (mul_right_injective rx),
        ← hK_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  let I_notJ : Finset ι := Finset.univ.filter (fun i => i ∉ J ∧
    ∃ g ∈ F, g ∈ P.reps i • (P.parts i : Set B))
  have hF_split : F.card = (UnionJ.filter (fun g => π g = x)).card +
      ∑ i ∈ I_notJ, (((Finset.univ.filter (· ∈ P.parts i)).image (P.reps i *
        ·)).filter (fun g => π g = x)).card := by
    have hpartF : F = (UnionJ.filter (fun g => π g = x)) ∪
        I_notJ.biUnion (fun i => ((Finset.univ.filter (· ∈ P.parts i)).image (P.reps i *
          ·)).filter (fun g => π g = x)) := by
      ext g
      simp only [F, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_univ, true_and, UnionJ, I_notJ]
      constructor
      · intro hπ
        have hcov : g ∈ ⋃ i, P.reps i • (P.parts i : Set B) := by rw [P.covers]; trivial
        rcases Set.mem_iUnion.mp hcov with ⟨i, h, hh, hgh⟩
        change P.reps i * h = g at hgh
        by_cases hiJ : i ∈ J
        · left; exact ⟨⟨i, hiJ, h, hh, hgh⟩, hπ⟩
        · right; exact ⟨i, ⟨hiJ, g, hπ, ⟨h, hh, hgh⟩⟩, ⟨h, hh, hgh⟩, hπ⟩
      · rintro (⟨_, hπ⟩ | ⟨_, _, _, hπ⟩) <;> exact hπ
    have hdisj_LR : Disjoint (UnionJ.filter (fun g => π g = x))
        (I_notJ.biUnion (fun i => ((Finset.univ.filter (· ∈ P.parts i)).image (P.reps i *
          ·)).filter (fun g => π g = x))) := by
      rw [Finset.disjoint_left]
      intro g hgL hgR
      rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hgL).1 with ⟨j, hjJ, hgj⟩
      rcases Finset.mem_image.mp hgj with ⟨a, ha, rfl⟩
      rcases Finset.mem_biUnion.mp hgR with ⟨i, hi_notJ, hgi⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hgi).1 with ⟨b, hb, hba⟩
      have hij : j ≠ i := fun h => (Finset.mem_filter.mp hi_notJ).2.1 (h ▸ hjJ)
      exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ j) (Set.mem_univ i) hij)
        ⟨a, (Finset.mem_filter.mp ha).2, rfl⟩ ⟨b, (Finset.mem_filter.mp hb).2, hba⟩
    have hdisj_R : Set.PairwiseDisjoint (I_notJ : Set ι)
        (fun i => ((Finset.univ.filter (· ∈ P.parts i)).image (P.reps i *
          ·)).filter (fun g => π g = x)) := by
      intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]
      intro g hgi hgj
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hgi).1 with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hgj).1 with ⟨b, hb, hba⟩
      exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i) (Set.mem_univ j) hij)
        ⟨a, (Finset.mem_filter.mp ha).2, rfl⟩ ⟨b, (Finset.mem_filter.mp hb).2, hba⟩
    rw [hpartF, Finset.card_union_of_disjoint hdisj_LR, Finset.card_biUnion hdisj_R]
  have hUi_eq3 : ∀ i ∈ I_notJ, Nat.card (U i) = 3 := by
    intro i hi
    have h3dvd : 3 ∣ Nat.card (U i) := by
      have hnotJ := (Finset.mem_filter.mp hi).2.1
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnotJ
      exact hnotJ
    rcases hU_cases (U i) with h1 | h2 | h3 | h4 | h12
    · omega
    · omega
    · exact h3
    · omega
    · exfalso; rcases (Finset.mem_filter.mp hi).2.2 with ⟨g₀, hg₀F, a, ha, hga⟩
      have htop : U i = ⊤ := Subgroup.eq_top_of_card_eq (U i) (h12.trans hK_card.symm)
      have hK_le : K ≤ P.parts i := fun k hk => by
        have : (⟨k, hk⟩ : K) ∈ U i := by rw [htop]; trivial
        exact this
      have hdiffK : g₀⁻¹ * rx ∈ K := by
        rw [← QuotientGroup.eq_one_iff]; change π (g₀⁻¹ * rx) = 1
        rw [map_mul, map_inv, (Finset.mem_filter.mp hg₀F).2, hrx, inv_mul_cancel]
      have h1 : rx ∈ P.reps i • (P.parts i : Set B) :=
        ⟨a * (g₀⁻¹ * rx), (P.parts i).mul_mem ha (hK_le hdiffK), by
          change P.reps i * (a * (g₀⁻¹ * rx)) = rx; change P.reps i * a = g₀ at hga
          rw [← mul_assoc, hga]; group⟩
      have hij : i ≠ jstar := fun h => (Finset.mem_filter.mp hi).2.1 (h ▸ hjstar_J)
      exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i) (Set.mem_univ jstar) hij) h1
        ⟨h₀, hh₀, rfl⟩
  have hfiber_i_card : ∀ i ∈ I_notJ,
      (((Finset.univ.filter (· ∈ P.parts i)).image (P.reps i * ·)).filter (fun g => π g =
        x)).card = 3 := by
    intro i hi
    rcases (Finset.mem_filter.mp hi).2.2 with ⟨g₀, hg₀F, a₀, ha₀, hga₀⟩
    change P.reps i * a₀ = g₀ at hga₀
    have hset : ((Finset.univ.filter (· ∈ P.parts i)).image (P.reps i * ·)).filter (fun g => π g =
      x) =
        (Finset.univ.filter (· ∈ U i)).image (fun k : K => g₀ * (k : B)) := by
      ext g; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h, hh, rfl⟩, hπ⟩
        have hmemK : a₀⁻¹ * h ∈ K := by
          rw [← QuotientGroup.eq_one_iff]; change π (a₀⁻¹ * h) = 1
          have h1 : π (P.reps i) * π a₀ = x := by
            rw [← map_mul, hga₀]; exact (Finset.mem_filter.mp hg₀F).2
          have h2 : π (P.reps i) * π h = x := by rw [← map_mul]; exact hπ
          rw [map_mul, map_inv, mul_left_cancel (h1.trans h2.symm), inv_mul_cancel]
        refine ⟨⟨a₀⁻¹ * h, hmemK⟩, (P.parts i).mul_mem ((P.parts i).inv_mem ha₀) hh, ?_⟩
        change g₀ * (a₀⁻¹ * h) = P.reps i * h; rw [← hga₀]; group
      · rintro ⟨k, hk, rfl⟩
        refine ⟨⟨a₀ * (k : B), (P.parts i).mul_mem ha₀ hk, by rw [← hga₀]; group⟩, ?_⟩
        have h1 : π (k : B) = 1 := (QuotientGroup.eq_one_iff _).mpr k.property
        rw [map_mul, (Finset.mem_filter.mp hg₀F).2, h1, mul_one]
    rw [hset, Finset.card_image_of_injective _ (fun k₁ k₂ h => Subtype.ext (mul_left_cancel h)),
        ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact hUi_eq3 i hi
  have hI_le : I_notJ.card ≤ 4 - Nat.card (U jstar) := by
    have hUstar_le_V : U jstar ≤ V := hU_le_V (U jstar) (Finset.mem_filter.mp hjstar_J).2
    have hhitV : ∀ i ∈ I_notJ, ∃ v ∈ V, v ∉ U jstar ∧
      rx * (v : B) ∈ P.reps i • (P.parts i : Set B) := by
      intro i hi
      rcases (Finset.mem_filter.mp hi).2.2 with ⟨g₀, hg₀F, a₀, ha₀, hga₀⟩
      change P.reps i * a₀ = g₀ at hga₀
      have hg₀_memK : rx⁻¹ * g₀ ∈ K := by
        rw [← QuotientGroup.eq_one_iff]; change π (rx⁻¹ * g₀) = 1
        rw [map_mul, map_inv, hrx, (Finset.mem_filter.mp hg₀F).2, inv_mul_cancel]
      obtain ⟨v, hv, u, hu, hvu⟩ := hcoset_hit_V (U i) (hUi_eq3 i hi) 1 ⟨rx⁻¹ * g₀, hg₀_memK⟩
      rw [one_mul] at hvu
      have hv_eq : rx * (v : B) = g₀ * (u : B) := by
        have hval : (v : B) = (rx⁻¹ * g₀) * (u : B) := congrArg Subtype.val hvu
        rw [hval]; group
      have hmem_i : rx * (v : B) ∈ P.reps i • (P.parts i : Set B) :=
        ⟨a₀ * (u : B), (P.parts i).mul_mem ha₀ hu, by
          change P.reps i * (a₀ * (u : B)) = rx * (v : B); rw [← mul_assoc, hga₀, hv_eq]⟩
      have hv_not : v ∉ U jstar := by
        intro hvU
        have hmem_star : rx * (v : B) ∈ P.reps jstar • (P.parts jstar : Set B) :=
          ⟨h₀ * (v : B), (P.parts jstar).mul_mem hh₀ hvU, by
            change P.reps jstar * (h₀ * (v : B)) = rx * (v : B); simp [rx, mul_assoc]⟩
        have hij : i ≠ jstar := fun h => (Finset.mem_filter.mp hi).2.1 (h ▸ hjstar_J)
        exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i)
          (Set.mem_univ jstar) hij) hmem_i hmem_star
      exact ⟨v, hv, hv_not, hmem_i⟩
    let pickV (i : ι) : K := if h : i ∈ I_notJ then Classical.choose (hhitV i h) else 1
    have hpick_spec : ∀ i (hi : i ∈ I_notJ),
        pickV i ∈ V ∧ pickV i ∉ U jstar ∧ rx * (pickV i : B) ∈ P.reps i • (P.parts i : Set B) :=
      fun i hi => by simp only [pickV, dite_eq_left hi]; exact Classical.choose_spec (hhitV i hi)
    have hpick_inj : Set.InjOn pickV (I_notJ : Set ι) := by
      intro i₁ hi₁ i₂ hi₂ heq
      by_contra hne
      have h1 := (hpick_spec i₁ hi₁).2.2
      have h2 := (hpick_spec i₂ hi₂).2.2
      rw [heq] at h1
      exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i₁) (Set.mem_univ i₂) hne) h1 h2
    let target : Finset K := (Finset.univ.filter (· ∈ V)) \ (Finset.univ.filter (· ∈ U jstar))
    have hsub : I_notJ.image pickV ⊆ target := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpick_spec i hi).1⟩,
        fun h => (hpick_spec i hi).2.1 (Finset.mem_filter.mp h).2⟩
    have htarget_card : target.card = 4 - Nat.card (U jstar) := by
      have hUsub : Finset.univ.filter (· ∈ U jstar) ⊆ Finset.univ.filter (· ∈ V) :=
        fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ k,
          hUstar_le_V (Finset.mem_filter.mp hk).2⟩
      rw [Finset.card_sdiff_of_subset hUsub, ← Fintype.card_subtype,
          ← Nat.card_eq_fintype_card, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hV_card]
    calc I_notJ.card = (I_notJ.image pickV).card := (Finset.card_image_of_injOn hpick_inj).symm
      _ ≤ target.card := Finset.card_le_card hsub
      _ = 4 - Nat.card (U jstar) := htarget_card
  have hsum_notJ : (∑ i ∈ I_notJ,
      (((Finset.univ.filter (· ∈ P.parts i)).image (P.reps i * ·)).filter (fun g => π g =
        x)).card) =
      3 * I_notJ.card := by
    rw [Finset.sum_congr rfl hfiber_i_card, Finset.sum_const, smul_eq_mul, mul_comm]
  have hUstar_le4 : Nat.card (U jstar) ≤ 4 := by
    have hle := card_dvd_of_le (hU_le_V (U jstar) (Finset.mem_filter.mp hjstar_J).2)
    rw [hV_card] at hle; exact Nat.le_of_dvd (by decide) hle
  rw [hF_card, hsum_notJ] at hF_split
  omega

/-- **Subcase 3b Core:** Any finite group `B` with a normal subgroup `K ◁ B` isomorphic to `A₄`
such that `B ⧸ K` is a `2`-group satisfies the Herzog–Schönheim Conjecture! -/
theorem satisfiesHS_of_normal_A4_two_quotient.{u, v}
    {B : Type u} [Group B] [Finite B] (K : Subgroup B) [K.Normal]
    (eK : K ≃* alternatingGroup (Fin 4))
    {r : ℕ} (hQ : Nat.card (B ⧸ K) = 2 ^ r) :
    SatisfiesHS.{u, v} B := by
  classical
  have : Fintype B := Fintype.ofFinite B
  have : Fintype K := Fintype.ofFinite K
  have : Fintype (B ⧸ K) := Fintype.ofFinite (B ⧸ K)
  let V : Subgroup K := a4V4.comap eK.toMonoidHom
  obtain ⟨hK_card, hV_card, hU_cases, hU_le_V, hcoset_hit_V⟩ := normal_A4_V_props eK
  intro ι _ P hcard
  by_contra hdistinct
  push Not at hdistinct
  let π : B →* B ⧸ K := QuotientGroup.mk' K
  let U (i : ι) : Subgroup K := (P.parts i).subgroupOf K
  let L (i : ι) : Subgroup (B ⧸ K) := (P.parts i).map π
  let J : Finset ι := Finset.univ.filter (fun i => ¬ 3 ∣ Nat.card (U i))
  have hJ_ne : J.Nonempty := normal_A4_J_nonempty K hK_card hQ P hcard hdistinct
  have hJ_pow2 : ∀ j ∈ J, ∃ w : ℕ, Nat.card (P.parts j) = 2 ^ w := by
    intro j hj
    have hU_ndvd : ¬ 3 ∣ Nat.card (U j) := (Finset.mem_filter.mp hj).2
    have hU_p2 : ∃ a : ℕ, Nat.card (U j) = 2 ^ a := by
      rcases hU_cases (U j) with h1 | h2 | h3 | h4 | h12
      · exact ⟨0, h1⟩
      · exact ⟨1, h2⟩
      · exact absurd (by omega) hU_ndvd
      · exact ⟨2, h4⟩
      · exact absurd (by omega) hU_ndvd
    have hL_p2 : ∃ b : ℕ, Nat.card (L j) = 2 ^ b :=
      (Nat.dvd_prime_pow Nat.prime_two).mp (hQ ▸ Subgroup.card_subgroup_dvd_card (L j)) |>
        fun ⟨b, _, hb⟩ => ⟨b, hb⟩
    rcases hU_p2 with ⟨a, ha⟩
    rcases hL_p2 with ⟨b, hb⟩
    exact ⟨b + a, by rw [card_eq_card_map_mul_card_subgroupOf K (P.parts j), ha, hb, pow_add]⟩
  let wOf (j : ι) : ℕ := if h : j ∈ J then Classical.choose (hJ_pow2 j h) else 0
  have hw_spec : ∀ j ∈ J, Nat.card (P.parts j) = 2 ^ (wOf j) := fun j hj => by
    simp only [wOf, dite_eq_left hj]; exact Classical.choose_spec (hJ_pow2 j hj)
  obtain ⟨jstar, hjstar_J, hjstar_max⟩ := Finset.exists_max_image J wOf hJ_ne
  have hwinj : Set.InjOn wOf (J : Set ι) := by
    intro j₁ hj₁ j₂ hj₂ heq
    by_contra hne
    have hcard_eq : Nat.card (P.parts j₁) = Nat.card (P.parts j₂) := by
      rw [hw_spec j₁ hj₁, hw_spec j₂ hj₂, heq]
    have hm1 := Subgroup.index_mul_card (P.parts j₁)
    have hm2 := Subgroup.index_mul_card (P.parts j₂)
    exact hdistinct j₁ j₂ hne
      (Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := P.parts j₁)) (by rw [hm1, ← hm2, hcard_eq]))
  have hWtot_lt : (∑ j ∈ J, (Nat.card (P.parts j) : ℚ)) < 2 * (Nat.card (P.parts jstar) : ℚ) := by
    have hcast : (∑ j ∈ J, (Nat.card (P.parts j) : ℚ)) = ∑ j ∈ J, ((2 ^ (wOf j) : ℕ) : ℚ) :=
      Finset.sum_congr rfl (fun j hj => by rw [hw_spec j hj])
    rw [hcast, hw_spec jstar hjstar_J, ← Finset.sum_image (f := fun k => ((2 ^ k : ℕ) : ℚ)) hwinj]
    exact sum_two_pow_lt (fun k hk => by
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      exact hjstar_max j hj)
  let Cstar : Finset (B ⧸ K) := (Finset.univ.filter (· ∈ L jstar)).image (π (P.reps jstar) * ·)
  have hCstar_card : Cstar.card = Nat.card (L jstar) := by
    rw [Finset.card_image_of_injective _ (mul_right_injective _),
        Nat.card_eq_fintype_card, Fintype.card_subtype]
  let UnionJ : Finset B := J.biUnion (fun j => (Finset.univ.filter (· ∈ P.parts j)).image
    (P.reps j * ·))
  have hUnionJ_card : UnionJ.card = ∑ j ∈ J, Nat.card (P.parts j) := by
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl; intro j _
      rw [Finset.card_image_of_injective _ (mul_right_injective _),
          Nat.card_eq_fintype_card, Fintype.card_subtype]
    · intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]
      intro g hgi hgj
      rcases Finset.mem_image.mp hgi with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hgj with ⟨b, hb, hba⟩
      exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i) (Set.mem_univ j) hij)
        ⟨a, (Finset.mem_filter.mp ha).2, rfl⟩ ⟨b, (Finset.mem_filter.mp hb).2, hba⟩
  have hfiber_ge : ∀ x ∈ Cstar, 3 * Nat.card (U jstar) ≤ (UnionJ.filter (fun g => π g =
    x)).card := fun x hx =>
    normal_A4_fiber_ge K V hK_card hV_card hU_cases hU_le_V hcoset_hit_V P hjstar_J hx
  have hWtot_ge : 3 * Nat.card (P.parts jstar) ≤ ∑ j ∈ J, Nat.card (P.parts j) := by
    have hfib_sum : (∑ x ∈ Cstar, (UnionJ.filter (fun g => π g = x)).card) ≤ UnionJ.card := by
      rw [← Finset.card_biUnion]
      · exact Finset.card_le_card (fun g hg => by
          rcases Finset.mem_biUnion.mp hg with ⟨_, _, hg'⟩; exact (Finset.mem_filter.mp hg').1)
      · intro x₁ _ x₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
        intro g h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hfac_star : Nat.card (P.parts jstar) = Nat.card (L jstar) * Nat.card (U jstar) :=
      card_eq_card_map_mul_card_subgroupOf K (P.parts jstar)
    calc 3 * Nat.card (P.parts jstar)
        = Cstar.card * (3 * Nat.card (U jstar)) := by rw [hCstar_card, hfac_star]; ring
      _ = ∑ _x ∈ Cstar, 3 * Nat.card (U jstar) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ Cstar, (UnionJ.filter (fun g => π g = x)).card := Finset.sum_le_sum hfiber_ge
      _ ≤ UnionJ.card := hfib_sum
      _ = ∑ j ∈ J, Nat.card (P.parts j) := hUnionJ_card
  have hge_q : 3 * (Nat.card (P.parts jstar) : ℚ) ≤ ∑ j ∈ J, (Nat.card (P.parts j) : ℚ) :=
    by exact_mod_cast hWtot_ge
  have hpos : (0 : ℚ) < (Nat.card (P.parts jstar) : ℚ) := by
    exact_mod_cast (Nat.card_pos (α := P.parts jstar))
  linarith

end QuotientHS

end

end Papers.herzog_schonheim_almost_simple
