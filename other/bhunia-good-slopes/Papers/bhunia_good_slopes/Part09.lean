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

public import Papers.bhunia_good_slopes.Part08

/-!
# Extremal Permutations and Good-Slope Gap Bounds over Residue Rings: Fibre-Join Classifications
and Infinite Families for n = 3pq (q ≥ 2p − 3) and n = 25q (Part 9)

Part 9 of 12 of the Lean 4 formalization of Hexagon `2612.01054v1`.
-/

namespace Papers.bhunia_good_slopes

@[expose] public section

namespace BhuniaGoodSlopes
open Finset

@[simp]
lemma mem_cosetMissing {p : ℕ} (hp : p.Prime) {P : Finset (ZMod (p ^ 2) × ZMod (p ^ 2))}
    {r : (ZMod p)ˣ} {j : ZMod p} :
    j ∈ cosetMissing hp P r ↔
      (haveI : NeZero (p ^ 2) :=
        ⟨pow_ne_zero 2 hp.ne_zero⟩; cosetUnit hp r j ∉ GoodUnitsOfSet P) := by
  classical
  simp [cosetMissing]

/-- Projection properties of a coset `r` that contains at least one good unit `cosetUnit hp r j* ∈
A(P)`. -/
lemma modP_coset_proj {p : ℕ} (hp : p.Prime)
    (P : Finset (ZMod (p ^ 2) × ZMod (p ^ 2))) (hPcard : P.card = p ^ 2)
    (r : (ZMod p)ˣ) (hgood : ∃ j₀ : ZMod p,
      haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
      cosetUnit hp r j₀ ∈ GoodUnitsOfSet P) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    (∀ u : ZMod p,
      (modPFibre hp P r u).card = p ∧
      Set.InjOn (fun sy : ZMod (p ^ 2) × ZMod (p ^ 2) =>
        ((splitPrimeSq p hp sy.1).1,
         (splitPrimeSq p hp sy.2).2 + (r : ZMod p) * (splitPrimeSq p hp sy.1).2 +
           qCarry p (r : ZMod p) (splitPrimeSq p hp sy.1).1 (splitPrimeSq p hp sy.2).1))
        (modPFibre hp P r u : Set _) ∧
      (modPProj hp P r u).card = p) ∧
    (∀ j : ZMod p, cosetUnit hp r j ∈ GoodUnitsOfSet P ↔
      ∀ u : ZMod p, some (-j) ∉ determinedDirs (modPProj hp P r u)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  obtain ⟨j₀, hj₀⟩ := hgood
  rw [mem_GoodUnitsOfSet] at hj₀
  let proj : ZMod (p ^ 2) × ZMod (p ^ 2) → ZMod p × ZMod p := fun sy =>
    ((splitPrimeSq p hp sy.1).1,
     (splitPrimeSq p hp sy.2).2 + (r : ZMod p) * (splitPrimeSq p hp sy.1).2 +
       qCarry p (r : ZMod p) (splitPrimeSq p hp sy.1).1 (splitPrimeSq p hp sy.2).1)
  have himg_univ : P.image (fun sy =>
      splitPrimeSq p hp (sy.2 + (cosetUnit hp r j₀ : ZMod (p ^ 2)) * sy.1)) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    have hinj : Set.InjOn (fun sy : ZMod (p ^ 2) × ZMod (p ^ 2) =>
        splitPrimeSq p hp (sy.2 + (cosetUnit hp r j₀ : ZMod (p ^ 2)) * sy.1)) (P : Set _) :=
      fun a ha b hb hab => hj₀ ha hb ((splitPrimeSq p hp).injective hab)
    rw [Finset.card_image_of_injOn hinj, hPcard, Finset.card_univ, Fintype.card_prod,
      ZMod.card, sq]
  have hpart1 : ∀ u : ZMod p,
      (modPFibre hp P r u).card = p ∧
      Set.InjOn proj (modPFibre hp P r u : Set _) ∧
      (modPProj hp P r u).card = p := by
    intro u
    have hcard : (modPFibre hp P r u).card = p := by
      calc (modPFibre hp P r u).card
          = (Finset.univ : Finset (ZMod p)).card := by
              refine Finset.card_bij (fun sy _ => (proj sy).2 + j₀ * (proj sy).1)
                (fun _ _ => Finset.mem_univ _) ?_ ?_
              · intro x hx y hy hxy
                simp only [modPFibre, Finset.mem_filter] at hx hy
                apply hj₀ hx.1 hy.1
                apply (splitPrimeSq p hp).injective
                rw [splitPrimeSq_add_coset_mul, splitPrimeSq_add_coset_mul]
                exact Prod.ext (hx.2.trans hy.2.symm) hxy
              · intro v _
                have hmem : (u, v) ∈ P.image (fun sy =>
                    splitPrimeSq p hp (sy.2 + (cosetUnit hp r j₀ : ZMod (p ^ 2)) * sy.1)) := by
                  rw [himg_univ]; exact Finset.mem_univ _
                rw [Finset.mem_image] at hmem
                obtain ⟨sy, hsy, heq⟩ := hmem
                rw [splitPrimeSq_add_coset_mul] at heq
                refine ⟨sy, Finset.mem_filter.mpr ⟨hsy, (Prod.mk.inj heq).1⟩, (Prod.mk.inj heq).2⟩
        _ = p := by simp [ZMod.card]
    have hinj : Set.InjOn proj (modPFibre hp P r u : Set _) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, modPFibre, Finset.mem_filter] at hx hy
      apply hj₀ hx.1 hy.1
      apply (splitPrimeSq p hp).injective
      rw [splitPrimeSq_add_coset_mul, splitPrimeSq_add_coset_mul]
      dsimp only [proj] at hxy
      have h1 := (Prod.mk.inj hxy).1
      have h2 := (Prod.mk.inj hxy).2
      exact Prod.ext (hx.2.trans hy.2.symm) (by rw [h2, h1])
    exact ⟨hcard, hinj, by rw [modPProj, Finset.card_image_of_injOn hinj, hcard]⟩
  refine ⟨hpart1, ?_⟩
  intro j
  rw [mem_GoodUnitsOfSet]
  constructor
  · intro hgood_j u hmem
    rw [mem_determinedDirs] at hmem
    obtain ⟨a, ha, b, hb, hab, hslope⟩ := hmem
    rw [modPProj, Finset.mem_image] at ha hb
    obtain ⟨x, hx, rfl⟩ := ha; obtain ⟨y, hy, rfl⟩ := hb
    simp only [modPFibre, Finset.mem_filter] at hx hy
    have hxy : x = y := by
      apply hgood_j hx.1 hy.1
      apply (splitPrimeSq p hp).injective
      rw [splitPrimeSq_add_coset_mul, splitPrimeSq_add_coset_mul]
      refine Prod.ext (hx.2.trans hy.2.symm) ?_
      dsimp only at hslope
      linear_combination hslope
    exact hab (by rw [hxy])
  · intro hall x hx y hy hxy
    have hsp := congr_arg (splitPrimeSq p hp) hxy
    rw [splitPrimeSq_add_coset_mul, splitPrimeSq_add_coset_mul] at hsp
    have h1 := congr_arg Prod.fst hsp
    have h2 := congr_arg Prod.snd hsp
    set u := (splitPrimeSq p hp x.2).1 + (r : ZMod p) * (splitPrimeSq p hp x.1).1
    have hxF : x ∈ modPFibre hp P r u := Finset.mem_filter.mpr ⟨hx, rfl⟩
    have hyF : y ∈ modPFibre hp P r u := Finset.mem_filter.mpr ⟨hy, h1.symm⟩
    have hproj_eq : proj x = proj y := by
      by_contra hne
      apply hall u
      rw [mem_determinedDirs]
      refine ⟨proj x, Finset.mem_image_of_mem _ hxF, proj y, Finset.mem_image_of_mem _ hyF, hne, ?_⟩
      dsimp [proj]
      linear_combination h2
    exact (hpart1 u).2.1 hxF hyF hproj_eq

/-- Lemma 5.1 (Full-Coset Rigidity on `(ZMod (p ^ 2))²`, any prime `p`):
    If some coset `r₀` has `cosetMissing hp P r₀ = ∅`, then:
    (1) Every `(s₀, y₀) ∈ (ZMod p)²` has multiplicity `0` or `p` under `P mod p`, so
        `X = P.image (mod p)` has `X.card = p` with uniform multiplicity `p`; and
    (2) Every coset `r ∈ (ZMod p)ˣ` has `(cosetMissing hp P r).card = 0 ∨ = p`. -/
lemma full_coset_rigidity {p : ℕ} (hp : p.Prime)
    (P : Finset (ZMod (p ^ 2) × ZMod (p ^ 2))) (hPcard : P.card = p ^ 2)
    (r₀ : (ZMod p)ˣ) (hzero : cosetMissing hp P r₀ = ∅) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    let X : Finset (ZMod p × ZMod p) :=
      P.image (fun sy => ((splitPrimeSq p hp sy.1).1, (splitPrimeSq p hp sy.2).1))
    (∀ pt : ZMod p × ZMod p, modPMult hp P pt = 0 ∨ modPMult hp P pt = p) ∧
    X.card = p ∧
    (∀ pt ∈ X, modPMult hp P pt = p) ∧
    (∀ r : (ZMod p)ˣ, (cosetMissing hp P r).card = 0 ∨ (cosetMissing hp P r).card = p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hall_r₀ : ∀ j : ZMod p, cosetUnit hp r₀ j ∈ GoodUnitsOfSet P := by
    intro j
    by_contra hnot
    have hm : j ∈ cosetMissing hp P r₀ := (mem_cosetMissing hp).mpr hnot
    rw [hzero] at hm
    exact Finset.notMem_empty _ hm
  obtain ⟨hproj1, hproj2⟩ := modP_coset_proj hp P hPcard r₀ ⟨0, hall_r₀ 0⟩
  -- For every u, s₀ (and hence (s₀, y₀)) is constant on modPFibre hp P r₀ u
  have hconst_u : ∀ u : ZMod p, ∃ pt : ZMod p × ZMod p,
      pt.2 + (r₀ : ZMod p) * pt.1 = u ∧
      ∀ sy ∈ modPFibre hp P r₀ u, ((splitPrimeSq p hp sy.1).1, (splitPrimeSq p hp sy.2).1) = pt :=
        by
    intro u
    obtain ⟨sy₀, hsy₀⟩ := Finset.card_pos.mp (by
      rw [(hproj1 u).1]; exact hp.pos : 0 < (modPFibre hp P r₀ u).card)
    refine ⟨((splitPrimeSq p hp sy₀.1).1, (splitPrimeSq p hp sy₀.2).1),
      (Finset.mem_filter.mp hsy₀).2, ?_⟩
    intro sy hsy
    have hs1_eq : (splitPrimeSq p hp sy.1).1 = (splitPrimeSq p hp sy₀.1).1 := by
      by_contra hne
      have hsub : (splitPrimeSq p hp sy.1).1 - (splitPrimeSq p hp sy₀.1).1 ≠ 0 :=
        sub_ne_zero.mpr hne
      let p1 := ((splitPrimeSq p hp sy.1).1,
        (splitPrimeSq p hp sy.2).2 + (r₀ : ZMod p) * (splitPrimeSq p hp sy.1).2 +
          qCarry p (r₀ : ZMod p) (splitPrimeSq p hp sy.1).1 (splitPrimeSq p hp sy.2).1)
      let p2 := ((splitPrimeSq p hp sy₀.1).1,
        (splitPrimeSq p hp sy₀.2).2 + (r₀ : ZMod p) * (splitPrimeSq p hp sy₀.1).2 +
          qCarry p (r₀ : ZMod p) (splitPrimeSq p hp sy₀.1).1 (splitPrimeSq p hp sy₀.2).1)
      set d : ZMod p := (p1.2 - p2.2) * (p1.1 - p2.1)⁻¹
      have hmem : some d ∈ determinedDirs (modPProj hp P r₀ u) := by
        rw [mem_determinedDirs]
        refine ⟨p1, Finset.mem_image_of_mem _ hsy, p2, Finset.mem_image_of_mem _ hsy₀,
          fun h => hne (Prod.mk.inj h).1, ?_⟩
        dsimp [d]
        rw [mul_assoc, inv_mul_cancel₀ hsub, mul_one]
      have hnot := (hproj2 (-d)).mp (hall_r₀ (-d)) u
      rw [neg_neg] at hnot
      exact hnot hmem
    have hy1_eq : (splitPrimeSq p hp sy.2).1 = (splitPrimeSq p hp sy₀.2).1 := by
      have h1 := (Finset.mem_filter.mp hsy).2
      have h2 := (Finset.mem_filter.mp hsy₀).2
      linear_combination h1 - h2 - (r₀ : ZMod p) * hs1_eq
    exact Prod.ext hs1_eq hy1_eq
  choose fpt hfpt_line hfpt_eq using hconst_u
  have hmult_dich : ∀ pt : ZMod p × ZMod p, modPMult hp P pt = 0 ∨ modPMult hp P pt = p := by
    intro pt
    set u := pt.2 + (r₀ : ZMod p) * pt.1
    by_cases heq : pt = fpt u
    · right
      have hfilt :
        P.filter (fun sy => ((splitPrimeSq p hp sy.1).1, (splitPrimeSq p hp sy.2).1) = pt) =
          modPFibre hp P r₀ u := by
        ext sy
        simp only [modPFibre, Finset.mem_filter]
        constructor
        · rintro ⟨hsy, hmod⟩
          exact ⟨hsy, by rw [(Prod.mk.inj hmod).1, (Prod.mk.inj hmod).2]⟩
        · rintro ⟨hsy, hu⟩
          exact ⟨hsy, (hfpt_eq u sy (Finset.mem_filter.mpr ⟨hsy, hu⟩)).trans heq.symm⟩
      dsimp [modPMult]
      rw [hfilt, (hproj1 u).1]
    · left
      dsimp [modPMult]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro sy hsy hmod
      have hmem : sy ∈ modPFibre hp P r₀ u :=
        Finset.mem_filter.mpr ⟨hsy, by rw [(Prod.mk.inj hmod).1, (Prod.mk.inj hmod).2]⟩
      exact heq (hmod.symm.trans (hfpt_eq u sy hmem))
  let X : Finset (ZMod p × ZMod p) :=
    P.image (fun sy => ((splitPrimeSq p hp sy.1).1, (splitPrimeSq p hp sy.2).1))
  have hmult_X : ∀ pt ∈ X, modPMult hp P pt = p := by
    intro pt hpt
    rw [Finset.mem_image] at hpt
    obtain ⟨sy, hsy, hmod⟩ := hpt
    have hpos : 0 < modPMult hp P pt :=
      Finset.card_pos.mpr ⟨sy, Finset.mem_filter.mpr ⟨hsy, hmod⟩⟩
    rcases hmult_dich pt with h0 | hp'
    · omega
    · exact hp'
  have hX_card : X.card = p := by
    have hsum : P.card = ∑ pt ∈ X, modPMult hp P pt := by
      dsimp only [modPMult]
      convert Finset.card_eq_sum_card_fiberwise
        (f := fun sy : ZMod (p ^ 2) × ZMod (p ^ 2) =>
          ((splitPrimeSq p hp sy.1).1, (splitPrimeSq p hp sy.2).1))
        (s := P) (t :=
          X) (fun sy hsy => Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hsy)))
    rw [hPcard, Finset.sum_congr rfl (fun pt hpt => hmult_X pt hpt), Finset.sum_const, smul_eq_mul,
      sq] at hsum
    exact (Nat.eq_of_mul_eq_mul_right hp.pos hsum).symm
  refine ⟨hmult_dich, hX_card, hmult_X, ?_⟩
  -- Part (2): for every r : (ZMod p)ˣ, either cosetMissing r = ∅ or = univ
  intro r
  by_cases hemp : cosetMissing hp P r = Finset.univ
  · right; rw [hemp, Finset.card_univ, ZMod.card]
  · left
    have hex_good : ∃ j₀ : ZMod p, cosetUnit hp r j₀ ∈ GoodUnitsOfSet P := by
      by_contra hall
      push Not at hall
      apply hemp
      exact Finset.eq_univ_of_forall (fun j => (mem_cosetMissing hp).mpr (hall j))
    obtain ⟨j₀, hj₀⟩ := hex_good
    obtain ⟨hr1, hr2⟩ := modP_coset_proj hp P hPcard r ⟨j₀, hj₀⟩
    -- On each modPFibre hp P r u (card p), every point's mod-p projection lies in X (mult p),
    -- so ALL p points share the same (s₀, y₀)!
    have hs0_const : ∀ u : ZMod p, ∀ x ∈ modPFibre hp P r u, ∀ y ∈ modPFibre hp P r u,
        (splitPrimeSq p hp x.1).1 = (splitPrimeSq p hp y.1).1 := by
      intro u x hx y hy
      set ptx := ((splitPrimeSq p hp x.1).1, (splitPrimeSq p hp x.2).1)
      have hsub :
        P.filter (fun sy => ((splitPrimeSq p hp sy.1).1, (splitPrimeSq p hp sy.2).1) = ptx) ⊆
          modPFibre hp P r u := by
        intro sy hsy
        simp only [Finset.mem_filter] at hsy
        refine Finset.mem_filter.mpr ⟨hsy.1, ?_⟩
        rw [(Prod.mk.inj hsy.2).1, (Prod.mk.inj hsy.2).2]
        exact (Finset.mem_filter.mp hx).2
      have hptx_X : ptx ∈ X := Finset.mem_image_of_mem _ (Finset.mem_filter.mp hx).1
      have heq :
        P.filter (fun sy => ((splitPrimeSq p hp sy.1).1, (splitPrimeSq p hp sy.2).1) = ptx) =
          modPFibre hp P r u :=
        Finset.eq_of_subset_of_card_le hsub (by rw [(hr1 u).1]; exact (hmult_X ptx hptx_X).ge)
      rw [← heq] at hy
      exact ((Prod.mk.inj (Finset.mem_filter.mp hy).2).1).symm
    -- Hence every j : ZMod p avoids some (-j) in determinedDirs (modPProj hp P r u), so
    -- cosetMissing = ∅!
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro j hj
    rw [mem_cosetMissing] at hj
    apply hj
    rw [hr2]
    intro u hmem
    rw [mem_determinedDirs] at hmem
    obtain ⟨a, ha, b, hb, hab, hslope⟩ := hmem
    rw [modPProj, Finset.mem_image] at ha hb
    obtain ⟨x, hx, rfl⟩ := ha; obtain ⟨y, hy, rfl⟩ := hb
    have hs0 := hs0_const u x hx y hy
    have hsame : ((splitPrimeSq p hp x.1).1,
        (splitPrimeSq p hp x.2).2 + (r : ZMod p) * (splitPrimeSq p hp x.1).2 +
          qCarry p (r : ZMod p) (splitPrimeSq p hp x.1).1 (splitPrimeSq p hp x.2).1) =
        ((splitPrimeSq p hp y.1).1,
        (splitPrimeSq p hp y.2).2 + (r : ZMod p) * (splitPrimeSq p hp y.1).2 +
          qCarry p (r : ZMod p) (splitPrimeSq p hp y.1).1 (splitPrimeSq p hp y.2).1) := by
      refine Prod.ext hs0 ?_
      dsimp only at hslope
      have hsub0 : (splitPrimeSq p hp x.1).1 - (splitPrimeSq p hp y.1).1 = 0 := sub_eq_zero.mpr hs0
      rw [hsub0, mul_zero] at hslope
      exact sub_eq_zero.mp hslope
    exact hab hsame

/-! ## Lemma 5.2: `(ZMod 25)²` Dichotomy via 3-Factor Dual Polynomial `W` -/

/-- Pure kernel `decide`: orthogonality of the 3-factor dual polynomial `W` along every line
`L_{r₁, u}`. -/
lemma zmod5_dual_orthog :
    ∀ r₁ r₂ r₃ u : ZMod 5,
      (∑ s₀ : ZMod 5,
        ((u - r₁ * s₀) + r₁ * s₀) * ((u - r₁ * s₀) + r₂ * s₀) * ((u - r₁ * s₀) + r₃ * s₀)) = 0 ∧
      (∑ s₀ : ZMod 5,
        s₀ * (((u - r₁ * s₀) + r₁ * s₀) * ((u - r₁ * s₀) + r₂ * s₀) * ((u - r₁ * s₀) + r₃ * s₀))) =
        0 := by
  decide

/-- Pure kernel `decide`: non-vanishing of `∑_{s₀, y₀ ∈ F₅} W(s₀, y₀) * Q(s₀, y₀)` for every
    triple of pairwise distinct nonzero residues `r₁, r₂, r₃ ∈ F₅ˣ`. -/
lemma zmod5_dual_sum_ne_zero :
    ∀ r₁ r₂ r₃ : ZMod 5, r₁ ≠ 0 → r₂ ≠ 0 → r₃ ≠ 0 →
      r₁ ≠ r₂ → r₁ ≠ r₃ → r₂ ≠ r₃ →
      ∑ s₀ : ZMod 5, ∑ y₀ : ZMod 5,
        ((y₀ + r₁ * s₀) * (y₀ + r₂ * s₀) * (y₀ + r₃ * s₀)) *
        ((r₂ - r₃) * qCarry 5 r₁ s₀ y₀ + (r₃ - r₁) * qCarry 5 r₂ s₀ y₀ +
          (r₁ - r₂) * qCarry 5 r₃ s₀ y₀) ≠ 0 := by
  decide

/-- Lemma 5.2 (`(ZMod 25)²` Dichotomy): Every 25-point set `P ⊆ (ZMod 25)²` satisfies EITHER
    (Type I) `∀ r ∈ (ZMod 5)ˣ, |cosetMissing P r| ∈ {0, 5}`, OR
    (Type II) `∀ r ∈ (ZMod 5)ˣ, 1 ≤ |cosetMissing P r|` AND at least two cosets have `3 ≤
    |cosetMissing P r|`
    (hence `8 ≤ |univ \ GoodUnitsOfSet P|`). -/
lemma z25_dichotomy (P : Finset (ZMod 25 × ZMod 25)) (hPcard : P.card = 25) :
    (∀ r : (ZMod 5)ˣ, (cosetMissing (by decide : Nat.Prime 5) P r).card = 0 ∨
      (cosetMissing (by decide : Nat.Prime 5) P r).card = 5) ∨
    ((∀ r : (ZMod 5)ˣ, 1 ≤ (cosetMissing (by decide : Nat.Prime 5) P r).card) ∧
      2 ≤ (Finset.univ.filter (fun r : (ZMod 5)ˣ =>
        3 ≤ (cosetMissing (by decide : Nat.Prime 5) P r).card)).card ∧
      8 ≤ (Finset.univ \ GoodUnitsOfSet P).card) := by
  have h5p : Nat.Prime 5 := by decide
  have : Fact (Nat.Prime 5) := ⟨h5p⟩
  by_cases hzero : ∃ r₀ : (ZMod 5)ˣ, cosetMissing h5p P r₀ = ∅
  · left
    obtain ⟨r₀, hr₀⟩ := hzero
    exact (full_coset_rigidity h5p P hPcard r₀ hr₀).2.2.2
  · right
    push Not at hzero
    have hge1 : ∀ r : (ZMod 5)ˣ, 1 ≤ (cosetMissing h5p P r).card :=
      fun r => Finset.card_pos.mpr (hzero r)
    -- Show at least 2 cosets have ≥ 3 missing units (else ≥ 3 cosets have ≤ 2 missing units ⇒
    -- contradiction!)
    have hge2_big : 2 ≤
      (Finset.univ.filter (fun r : (ZMod 5)ˣ => 3 ≤ (cosetMissing h5p P r).card)).card := by
      by_contra hlt
      push Not at hlt
      let small : Finset (ZMod 5)ˣ := Finset.univ.filter (fun r => (cosetMissing h5p P r).card ≤ 2)
      have hsmall_card : 3 ≤ small.card := by
        have htot := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (ZMod 5)ˣ))
          (p := fun r : (ZMod 5)ˣ => 3 ≤ (cosetMissing h5p P r).card)
        have hcard4 : (Finset.univ : Finset (ZMod 5)ˣ).card = 4 := by
          rw [Finset.card_univ, card_units_zmod, totient_prime h5p]
        have hsmall_eq : small =
          Finset.univ.filter (fun r : (ZMod 5)ˣ => ¬ 3 ≤ (cosetMissing h5p P r).card) := by
          ext r; simp only [small, Finset.mem_filter, Finset.mem_univ, true_and, not_le]; omega
        rw [← hsmall_eq, hcard4] at htot
        omega
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hsmall_card
      obtain ⟨r₁, r₂, r₃, h12, h13, h23, hTeq⟩ := Finset.card_eq_three.mp hTcard
      have hr_small : ∀ r ∈ ({r₁, r₂, r₃} : Finset (ZMod 5)ˣ), (cosetMissing h5p P r).card ≤ 2 := by
        intro r hr
        have hmem : r ∈ small := hTsub (by rw [hTeq]; exact hr)
        exact (Finset.mem_filter.mp hmem).2
      -- For each r ∈ {r₁, r₂, r₃}, every modPProj P r u is a line in (ZMod 5)² (by Rédei over F₅)
      have hcol_r : ∀ r ∈ ({r₁, r₂, r₃} : Finset (ZMod 5)ˣ),
          (∀ u : ZMod 5, (modPFibre h5p P r u).card = 5 ∧ (modPProj h5p P r u).card = 5 ∧
            IsCollinear (modPProj h5p P r u)) ∧
          (∀ j : ZMod 5, cosetUnit h5p r j ∈ GoodUnitsOfSet P ↔
            ∀ u : ZMod 5, some (-j) ∉ determinedDirs (modPProj h5p P r u)) := by
        intro r hr
        have hle2 := hr_small r hr
        have hex_good : ∃ j₀ : ZMod 5, cosetUnit h5p r j₀ ∈ GoodUnitsOfSet P := by
          have hlt5 : (cosetMissing h5p P r).card < (Finset.univ : Finset (ZMod 5)).card := by
            rw [Finset.card_univ, ZMod.card]; omega
          obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt5
          exact ⟨j₀, by by_contra h; exact hj₀ ((mem_cosetMissing h5p).mpr h)⟩
        obtain ⟨hp1, hp2⟩ := modP_coset_proj h5p P hPcard r hex_good
        refine ⟨fun u => ⟨(hp1 u).1, (hp1 u).2.2, ?_⟩, hp2⟩
        -- modPProj avoids all 5 - |cosetMissing| ≥ 3 finite directions, so |D| ≤ 6 - 3 = 3 < 4
        classical
        let goodJ : Finset (ZMod 5) := Finset.univ \ cosetMissing h5p P r
        let avoided : Finset (Option (ZMod 5)) := goodJ.image (fun j => some (-j))
        have hinj : Function.Injective (fun j : ZMod 5 => some (-j)) := by
          intro a b h; injection h with h'; exact neg_inj.mp h'
        have hav_card : 3 ≤ avoided.card := by
          rw [Finset.card_image_of_injective _ hinj,
            Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_univ, ZMod.card]
          omega
        have hdisj : Disjoint (determinedDirs (modPProj h5p P r u)) avoided := by
          rw [Finset.disjoint_left]
          intro δ hδ hav
          rw [Finset.mem_image] at hav
          obtain ⟨j, hj, rfl⟩ := hav
          have hgood_j : cosetUnit h5p r j ∈ GoodUnitsOfSet P := by
            by_contra hnot; exact (Finset.mem_sdiff.mp hj).2 ((mem_cosetMissing h5p).mpr hnot)
          exact (hp2 j).mp hgood_j u hδ
        have hdir_le3 : (determinedDirs (modPProj h5p P r u)).card ≤ 3 := by
          have hunion : (determinedDirs (modPProj h5p P r u) ∪ avoided).card ≤ 6 := by
            calc (determinedDirs (modPProj h5p P r u) ∪ avoided).card
                ≤ (Finset.univ : Finset (Option (ZMod 5))).card := Finset.card_le_univ _
              _ = 6 := by rw [Finset.card_univ, Fintype.card_option, ZMod.card]
          rw [Finset.card_union_of_disjoint hdisj] at hunion
          omega
        by_contra hnc
        have hred := redei_direction_theorem h5p (by omega) (modPProj h5p P r u) (hp1 u).2.2 hnc
        omega
      -- On any line L_{r, u} for r ∈ {r₁, r₂, r₃}, either one point has mult 5 (others 0) or all
      -- 5 have mult 1
      have hline_profile : ∀ r ∈ ({r₁, r₂, r₃} : Finset (ZMod 5)ˣ), ∀ u : ZMod 5,
          (∃ s₀ : ZMod 5, ∀ sy ∈ modPFibre h5p P r u, (splitPrimeSq 5 h5p sy.1).1 = s₀) ∨
          (∀ pt : ZMod 5 × ZMod 5, pt.2 + (r : ZMod 5) * pt.1 = u → modPMult h5p P pt = 1) := by
        intro r hr u
        classical
        have hcol := (hcol_r r hr).1 u
        obtain ⟨δ, c, hEq⟩ := eq_line_of_collinear_card hcol.2.1 hcol.2.2
        cases δ with
        | none =>
          left
          refine ⟨c, fun sy hsy => ?_⟩
          have hm : ((splitPrimeSq 5 h5p sy.1).1,
              (splitPrimeSq 5 h5p sy.2).2 + (r : ZMod 5) * (splitPrimeSq 5 h5p sy.1).2 +
                qCarry 5 (r : ZMod 5) (splitPrimeSq 5 h5p sy.1).1 (splitPrimeSq 5 h5p sy.2).1) ∈
              modPProj h5p P r u := Finset.mem_image_of_mem _ hsy
          rw [hEq] at hm
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, OnLine] at hm
          exact hm
        | some d =>
          right
          -- Projection fst : modPFibre P r u → ZMod 5 is surjective (hence bijective, card 5 = 5)!
          have hsurj : ∀ s₀ : ZMod 5, ∃ sy ∈ modPFibre h5p P r u,
            (splitPrimeSq 5 h5p sy.1).1 = s₀ := by
            intro s₀
            have hmem : (s₀, d * s₀ + c) ∈ modPProj h5p P r u := by
              rw [hEq]
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, OnLine]
              ring
            rw [modPProj, Finset.mem_image] at hmem
            obtain ⟨sy, hsy, heq⟩ := hmem
            exact ⟨sy, hsy, congr_arg Prod.fst heq⟩
          have hbij : Set.InjOn (fun sy : ZMod 25 × ZMod 25 => (splitPrimeSq 5 h5p sy.1).1)
              (modPFibre h5p P r u : Set _) := by
            have himg : (modPFibre h5p P r u).image (fun sy => (splitPrimeSq 5 h5p sy.1).1) =
              Finset.univ :=
              Finset.eq_univ_of_forall (fun s₀ => by
                obtain ⟨sy, hsy, hs⟩ := hsurj s₀
                exact Finset.mem_image.mpr ⟨sy, hsy, hs⟩)
            have hcard_eq :
              ((modPFibre h5p P r u).image (fun sy => (splitPrimeSq 5 h5p sy.1).1)).card =
                (modPFibre h5p P r u).card := by
              rw [himg, Finset.card_univ, ZMod.card, hcol.1]
            exact Finset.injOn_of_card_image_eq hcard_eq
          intro pt hpt
          obtain ⟨sy₀, hsy₀, hs₀⟩ := hsurj pt.1
          have hfilt :
            P.filter (fun sy => ((splitPrimeSq 5 h5p sy.1).1, (splitPrimeSq 5 h5p sy.2).1) = pt) =
            {sy₀} := by
            ext sy
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨hsy, hmod⟩
              have hmem : sy ∈ modPFibre h5p P r u :=
                Finset.mem_filter.mpr ⟨hsy, by rw [(Prod.mk.inj hmod).1, (Prod.mk.inj hmod).2, hpt]⟩
              exact hbij hmem hsy₀ (((Prod.mk.inj hmod).1).trans hs₀.symm)
            · rintro rfl
              refine ⟨(Finset.mem_filter.mp hsy₀).1, Prod.ext hs₀ ?_⟩
              have hu1 := (Finset.mem_filter.mp hsy₀).2
              linear_combination hu1 - hpt - (r : ZMod 5) * hs₀
          change (P.filter (fun sy =>
            ((splitPrimeSq 5 h5p sy.1).1, (splitPrimeSq 5 h5p sy.2).1) = pt)).card = 1
          rw [hfilt, Finset.card_singleton]
      -- Multiplicity-1 Lemma: modPMult P pt = 1 for EVERY pt : ZMod 5 × ZMod 5!
      have hmult_one : ∀ pt : ZMod 5 × ZMod 5, modPMult h5p P pt = 1 := by
        by_contra hnot
        push Not at hnot
        obtain ⟨pt₀, hpt₀⟩ := hnot
        set u₀ := pt₀.2 + (r₁ : ZMod 5) * pt₀.1
        have hvert1 : ∃ s₀ : ZMod 5, ∀ sy ∈ modPFibre h5p P r₁ u₀,
          (splitPrimeSq 5 h5p sy.1).1 = s₀ := by
          rcases hline_profile r₁ (by simp) u₀ with hv | hall1
          · exact hv
          · exact absurd (hall1 pt₀ rfl) hpt₀
        obtain ⟨s₀, hs₀⟩ := hvert1
        set y₀ := u₀ - (r₁ : ZMod 5) * s₀
        -- Every point of L_{r₁, u₀} other than (s₀, y₀) has mult 0, and (s₀, y₀) has mult 5
        have hmult_5 : modPMult h5p P (s₀, y₀) = 5 := by
          have hfilt :
            P.filter (fun sy =>
            ((splitPrimeSq 5 h5p sy.1).1, (splitPrimeSq 5 h5p sy.2).1) = (s₀, y₀)) =
              modPFibre h5p P r₁ u₀ := by
            ext sy
            simp only [modPFibre, Finset.mem_filter]
            constructor
            · rintro ⟨hsy, hmod⟩
              rw [(Prod.mk.inj hmod).1, (Prod.mk.inj hmod).2]; exact ⟨hsy, by dsimp [y₀]; ring⟩
            · rintro ⟨hsy, hu⟩
              have hs := hs₀ sy (Finset.mem_filter.mpr ⟨hsy, hu⟩)
              refine ⟨hsy, Prod.ext hs ?_⟩
              dsimp [y₀]; linear_combination hu - (r₁ : ZMod 5) * hs
          change (P.filter (fun sy =>
            ((splitPrimeSq 5 h5p sy.1).1, (splitPrimeSq 5 h5p sy.2).1) = (s₀, y₀))).card = 5
          rw [hfilt, ((hcol_r r₁ (by simp)).1 u₀).1]
        have hmult_0 : ∀ pt : ZMod 5 × ZMod 5, pt.2 + (r₁ : ZMod 5) * pt.1 = u₀ → pt ≠ (s₀, y₀) →
            modPMult h5p P pt = 0 := by
          intro pt hpt hne
          change (P.filter (fun sy =>
            ((splitPrimeSq 5 h5p sy.1).1, (splitPrimeSq 5 h5p sy.2).1) = pt)).card = 0
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro sy hsy hmod
          have hmem : sy ∈ modPFibre h5p P r₁ u₀ :=
            Finset.mem_filter.mpr ⟨hsy, by rw [(Prod.mk.inj hmod).1, (Prod.mk.inj hmod).2, hpt]⟩
          have hs := hs₀ sy hmem
          apply hne
          apply Prod.ext
          · exact ((Prod.mk.inj hmod).1).symm.trans hs
          · dsimp [y₀]
            have h1 := ((Prod.mk.inj hmod).1).symm.trans hs
            linear_combination hpt - (r₁ : ZMod 5) * h1
        -- Every line L_{r₂, u'} meets L_{r₁, u₀} in a unique point (mult 5 or 0), hence CANNOT be
        -- all-1,
        -- so every modPFibre P r₂ u' has constant s₀ ⇒ cosetMissing P r₂ is ∅ or univ,
        -- contradiction!
        have hvert2_all : ∀ u' : ZMod 5,
            ∃ s' : ZMod 5, ∀ sy ∈ modPFibre h5p P r₂ u', (splitPrimeSq 5 h5p sy.1).1 = s' := by
          intro u'
          rcases hline_profile r₂ (by simp) u' with hv | hall1
          · exact hv
          · exfalso
            have hsub0 : (r₁ : ZMod 5) - (r₂ : ZMod 5) ≠ 0 :=
              sub_ne_zero.mpr (fun h => h12 (Units.ext h))
            set xi : ZMod 5 := (u₀ - u') * ((r₁ : ZMod 5) - (r₂ : ZMod 5))⁻¹
            set yi : ZMod 5 := u₀ - (r₁ : ZMod 5) * xi
            have hon1 : yi + (r₁ : ZMod 5) * xi = u₀ := by dsimp [yi]; ring
            have hon2 : yi + (r₂ : ZMod 5) * xi = u' := by
              dsimp [yi, xi]
              have hmul : ((r₁ : ZMod 5) - (r₂ : ZMod 5)) *
                ((u₀ - u') * ((r₁ : ZMod 5) - (r₂ : ZMod 5))⁻¹) = u₀ - u' := by
                rw [mul_comm ((r₁ : ZMod 5) - (r₂ : ZMod 5)), mul_assoc, inv_mul_cancel₀ hsub0,
                  mul_one]
              linear_combination -hmul
            have hm1 := hall1 (xi, yi) hon2
            by_cases hhit : (xi, yi) = (s₀, y₀)
            · rw [hhit, hmult_5] at hm1; omega
            · rw [hmult_0 (xi, yi) hon1 hhit] at hm1; omega
        -- Since s₀ is constant on every modPFibre P r₂ u', adding j * s₀ preserves injectivity,
        -- so cosetMissing P r₂ = ∅!
        have hbad : cosetMissing h5p P r₂ = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro j hj
          rw [mem_cosetMissing] at hj
          apply hj
          rw [(hcol_r r₂ (by simp)).2 j]
          intro u' hmem
          rw [mem_determinedDirs] at hmem
          obtain ⟨a, ha, b, hb, hab, hslope⟩ := hmem
          rw [modPProj, Finset.mem_image] at ha hb
          obtain ⟨x, hx, rfl⟩ := ha; obtain ⟨y, hy, rfl⟩ := hb
          obtain ⟨s', hs'⟩ := hvert2_all u'
          have hs_eq : (splitPrimeSq 5 h5p x.1).1 = (splitPrimeSq 5 h5p y.1).1 :=
            (hs' x hx).trans (hs' y hy).symm
          apply hab
          refine Prod.ext hs_eq ?_
          dsimp only at hslope
          have hsub0 : (splitPrimeSq 5 h5p x.1).1 - (splitPrimeSq 5 h5p y.1).1 = 0 :=
            sub_eq_zero.mpr hs_eq
          rw [hsub0, mul_zero] at hslope
          exact sub_eq_zero.mp hslope
        exact (Finset.ne_empty_iff_nonempty.mpr (hzero r₂)) hbad
      -- Step 3: Lift P as (s₀, y₀) ↦ (s₀ + 5*S(s₀, y₀), y₀ + 5*Y(s₀, y₀)) and derive linear carry
      -- equations
      have hex_pt : ∀ pt : ZMod 5 × ZMod 5, ∃ sy ∈ P,
          ((splitPrimeSq 5 h5p sy.1).1, (splitPrimeSq 5 h5p sy.2).1) = pt := by
        intro pt
        obtain ⟨sy, hsy⟩ := Finset.card_pos.mp (by rw [hmult_one pt]; omega : 0 < modPMult h5p P pt)
        exact ⟨sy, (Finset.mem_filter.mp hsy).1, (Finset.mem_filter.mp hsy).2⟩
      choose lift hlift_mem hlift_mod using hex_pt
      let Sfun : ZMod 5 × ZMod 5 → ZMod 5 := fun pt => (splitPrimeSq 5 h5p (lift pt).1).2
      let Yfun : ZMod 5 × ZMod 5 → ZMod 5 := fun pt => (splitPrimeSq 5 h5p (lift pt).2).2
      have hline_eq : ∀ r ∈ ({r₁, r₂, r₃} : Finset (ZMod 5)ˣ),
          ∃ (j_u c_u : ZMod 5 → ZMod 5), ∀ (s₀ y₀ : ZMod 5),
            Yfun (s₀, y₀) + (r : ZMod 5) * Sfun (s₀, y₀) + qCarry 5 (r : ZMod 5) s₀ y₀ =
              c_u (y₀ + (r : ZMod 5) * s₀) - j_u (y₀ + (r : ZMod 5) * s₀) * s₀ := by
        intro r hr
        have hex_u : ∀ u : ZMod 5, ∃ (j c : ZMod 5), ∀ (s₀ y₀ : ZMod 5),
            y₀ + (r : ZMod 5) * s₀ = u →
            Yfun (s₀, y₀) + (r : ZMod 5) * Sfun (s₀, y₀) + qCarry 5 (r : ZMod 5) s₀ y₀ =
              c - j * s₀ := by
          intro u
          classical
          have hcol := (hcol_r r hr).1 u
          obtain ⟨δ, c, hEq⟩ := eq_line_of_collinear_card hcol.2.1 hcol.2.2
          cases δ with
          | none =>
            exfalso
            have hmem0 : lift (0, u) ∈ modPFibre h5p P r u := by
              refine Finset.mem_filter.mpr ⟨hlift_mem _, ?_⟩
              rw [(Prod.mk.inj (hlift_mod (0, u))).1, (Prod.mk.inj (hlift_mod (0, u))).2]
              ring
            have hmem1 : lift (1, u - (r : ZMod 5)) ∈ modPFibre h5p P r u := by
              refine Finset.mem_filter.mpr ⟨hlift_mem _, ?_⟩
              rw [(Prod.mk.inj (hlift_mod (1, u - (r : ZMod 5)))).1,
                (Prod.mk.inj (hlift_mod (1, u - (r : ZMod 5)))).2]
              ring
            have h0c : (0 : ZMod 5) = c := by
              have hm : ((splitPrimeSq 5 h5p (lift (0, u)).1).1,
                  (splitPrimeSq 5 h5p (lift (0, u)).2).2 +
                    (r : ZMod 5) * (splitPrimeSq 5 h5p (lift (0, u)).1).2 +
                    qCarry 5 (r :
                      ZMod 5) (splitPrimeSq 5 h5p (lift (0, u)).1).1 (splitPrimeSq 5 h5p (lift (0,
                      u)).2).1) ∈
                  modPProj h5p P r u := Finset.mem_image_of_mem _ hmem0
              rw [hEq] at hm
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, OnLine] at hm
              rwa [(Prod.mk.inj (hlift_mod (0, u))).1] at hm
            have h1c : (1 : ZMod 5) = c := by
              have hm : ((splitPrimeSq 5 h5p (lift (1, u - (r : ZMod 5))).1).1,
                  (splitPrimeSq 5 h5p (lift (1, u - (r : ZMod 5))).2).2 +
                    (r : ZMod 5) * (splitPrimeSq 5 h5p (lift (1, u - (r : ZMod 5))).1).2 +
                    qCarry 5 (r : ZMod 5) (splitPrimeSq 5 h5p (lift (1, u - (r : ZMod 5))).1).1
                      (splitPrimeSq 5 h5p (lift (1, u - (r : ZMod 5))).2).1) ∈
                  modPProj h5p P r u := Finset.mem_image_of_mem _ hmem1
              rw [hEq] at hm
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, OnLine] at hm
              rwa [(Prod.mk.inj (hlift_mod (1, u - (r : ZMod 5)))).1] at hm
            exact zero_ne_one (h0c.trans h1c.symm)
          | some d =>
            refine ⟨-d, c, fun s₀ y₀ hu => ?_⟩
            have hmem : lift (s₀, y₀) ∈ modPFibre h5p P r u := by
              refine Finset.mem_filter.mpr ⟨hlift_mem _, ?_⟩
              rw [(Prod.mk.inj (hlift_mod (s₀, y₀))).1, (Prod.mk.inj (hlift_mod (s₀, y₀))).2]
              exact hu
            have hm : ((splitPrimeSq 5 h5p (lift (s₀, y₀)).1).1,
                (splitPrimeSq 5 h5p (lift (s₀, y₀)).2).2 +
                  (r : ZMod 5) * (splitPrimeSq 5 h5p (lift (s₀, y₀)).1).2 +
                  qCarry 5 (r :
                    ZMod 5) (splitPrimeSq 5 h5p (lift (s₀, y₀)).1).1 (splitPrimeSq 5 h5p (lift (s₀,
                    y₀)).2).1) ∈
                modPProj h5p P r u := Finset.mem_image_of_mem _ hmem
            rw [hEq] at hm
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, OnLine] at hm
            rw [(Prod.mk.inj (hlift_mod (s₀, y₀))).1, (Prod.mk.inj (hlift_mod (s₀, y₀))).2] at hm
            dsimp [Yfun, Sfun]
            linear_combination hm
        choose jf cf hcf using hex_u
        exact ⟨jf, cf, fun s₀ y₀ => hcf (y₀ + (r : ZMod 5) * s₀) s₀ y₀ rfl⟩
      obtain ⟨j₁, c₁, hc₁⟩ := hline_eq r₁ (by simp)
      obtain ⟨j₂, c₂, hc₂⟩ := hline_eq r₂ (by simp)
      obtain ⟨j₃, c₃, hc₃⟩ := hline_eq r₃ (by simp)
      set a₁ : ZMod 5 := (r₁ : ZMod 5)
      set a₂ : ZMod 5 := (r₂ : ZMod 5)
      set a₃ : ZMod 5 := (r₃ : ZMod 5)
      let W : ZMod 5 → ZMod 5 → ZMod 5 := fun s₀ y₀ =>
        (y₀ + a₁ * s₀) * (y₀ + a₂ * s₀) * (y₀ + a₃ * s₀)
      -- Pointwise carry identity eliminating Sfun and Yfun
      have hQ_eq : ∀ s₀ y₀ : ZMod 5,
          (a₂ - a₃) * qCarry 5 a₁ s₀ y₀ + (a₃ - a₁) * qCarry 5 a₂ s₀ y₀ +
            (a₁ - a₂) * qCarry 5 a₃ s₀ y₀ =
          (a₂ - a₃) * (c₁ (y₀ + a₁ * s₀) - j₁ (y₀ + a₁ * s₀) * s₀) +
          (a₃ - a₁) * (c₂ (y₀ + a₂ * s₀) - j₂ (y₀ + a₂ * s₀) * s₀) +
          (a₁ - a₂) * (c₃ (y₀ + a₃ * s₀) - j₃ (y₀ + a₃ * s₀) * s₀) := by
        intro s₀ y₀
        have e1 := hc₁ s₀ y₀
        have e2 := hc₂ s₀ y₀
        have e3 := hc₃ s₀ y₀
        linear_combination (a₂ - a₃) * e1 + (a₃ - a₁) * e2 + (a₁ - a₂) * e3
      -- Helper: for any permutation (x, y, z) of (a₁, a₂, a₃) and any f₁ f₂ : ZMod 5 → ZMod 5,
      -- ∑_{s₀, y₀} W(s₀, y₀) * (f₁(y₀ + x*s₀) - f₂(y₀ + x*s₀)*s₀) = 0
      have hterm_zero : ∀ (x y z : ZMod 5) (f₁ f₂ : ZMod 5 → ZMod 5),
          (∀ s₀ y₀, W s₀ y₀ = (y₀ + x * s₀) * (y₀ + y * s₀) * (y₀ + z * s₀)) →
          ∑ s₀ : ZMod 5, ∑ y₀ : ZMod 5, W s₀ y₀ * (f₁ (y₀ + x * s₀) - f₂ (y₀ + x * s₀) * s₀) = 0 :=
            by
        intro x y z f₁ f₂ hW
        -- Change inner variable y₀ = u - x * s₀
        have hreindex : ∀ s₀ : ZMod 5,
            ∑ y₀ : ZMod 5, W s₀ y₀ * (f₁ (y₀ + x * s₀) - f₂ (y₀ + x * s₀) * s₀) =
            ∑ u : ZMod 5, W s₀ (u - x * s₀) * (f₁ u - f₂ u * s₀) := by
          intro s₀
          refine Finset.sum_bij (fun y₀ _ => y₀ + x * s₀) (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => add_right_cancel h)
            (fun u _ => ⟨u - x * s₀, Finset.mem_univ _, sub_add_cancel u (x * s₀)⟩)
            (fun y₀ _ => by rw [add_sub_cancel_right])
        simp_rw [hreindex]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero (fun u _ => ?_)
        have hsplit : ∀ s₀ : ZMod 5,
            W s₀ (u - x * s₀) * (f₁ u - f₂ u * s₀) =
            f₁ u * W s₀ (u - x * s₀) - f₂ u * (s₀ * W s₀ (u - x * s₀)) := fun s₀ => by ring
        simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have horth := zmod5_dual_orthog x y z u
        have h1 : ∑ s₀ : ZMod 5, W s₀ (u - x * s₀) = 0 := by
          simp_rw [hW]; exact horth.1
        have h2 : ∑ s₀ : ZMod 5, s₀ * W s₀ (u - x * s₀) = 0 := by
          simp_rw [hW]; exact horth.2
        rw [h1, h2, mul_zero, mul_zero, sub_self]
      -- Sum W * Q = 0, contradicting zmod5_dual_sum_ne_zero!
      have hsum0 : ∑ s₀ : ZMod 5, ∑ y₀ : ZMod 5, W s₀ y₀ *
          ((a₂ - a₃) * qCarry 5 a₁ s₀ y₀ + (a₃ - a₁) * qCarry 5 a₂ s₀ y₀ +
            (a₁ - a₂) * qCarry 5 a₃ s₀ y₀) = 0 := by
        simp_rw [hQ_eq]
        have hexp : ∀ s₀ y₀ : ZMod 5,
            W s₀ y₀ * ((a₂ - a₃) * (c₁ (y₀ + a₁ * s₀) - j₁ (y₀ + a₁ * s₀) * s₀) +
              (a₃ - a₁) * (c₂ (y₀ + a₂ * s₀) - j₂ (y₀ + a₂ * s₀) * s₀) +
              (a₁ - a₂) * (c₃ (y₀ + a₃ * s₀) - j₃ (y₀ + a₃ * s₀) * s₀)) =
            (a₂ - a₃) * (W s₀ y₀ * (c₁ (y₀ + a₁ * s₀) - j₁ (y₀ + a₁ * s₀) * s₀)) +
            (a₃ - a₁) * (W s₀ y₀ * (c₂ (y₀ + a₂ * s₀) - j₂ (y₀ + a₂ * s₀) * s₀)) +
            (a₁ - a₂) * (W s₀ y₀ * (c₃ (y₀ + a₃ * s₀) - j₃ (y₀ + a₃ * s₀) * s₀)) :=
              fun _ _ => by ring
        simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hterm_zero a₁ a₂ a₃ c₁ j₁ (fun _ _ => rfl),
            hterm_zero a₂ a₁ a₃ c₂ j₂ (fun s₀ y₀ => by dsimp [W]; ring),
            hterm_zero a₃ a₁ a₂ c₃ j₃ (fun s₀ y₀ => by dsimp [W]; ring)]
        ring
      exact zmod5_dual_sum_ne_zero a₁ a₂ a₃ r₁.ne_zero r₂.ne_zero r₃.ne_zero
        (fun h => h12 (Units.ext h)) (fun h => h13 (Units.ext h)) (fun h => h23 (Units.ext h)) hsum0
    refine ⟨hge1, hge2_big, ?_⟩
    -- Total missing units = ∑ r, |cosetMissing P r| ≥ 3 + 3 + 1 + 1 = 8
    have hsum_miss : (Finset.univ \ GoodUnitsOfSet P).card =
        ∑ r : (ZMod 5)ˣ, (cosetMissing h5p P r).card := by
      have heq_bi : Finset.univ \ GoodUnitsOfSet P =
          (Finset.univ : Finset (ZMod 5)ˣ).biUnion (fun r =>
            (cosetMissing h5p P r).image (cosetUnit h5p r)) := by
        ext u
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_image,
          mem_cosetMissing]
        constructor
        · intro hu
          refine ⟨(splitUnitPrimeSq h5p u).1, (splitUnitPrimeSq h5p u).2, ?_, ?_⟩
          · have hinv : cosetUnit h5p (splitUnitPrimeSq h5p u).1 (splitUnitPrimeSq h5p u).2 = u :=
              (splitUnitPrimeSq h5p).symm_apply_apply u
            rwa [hinv]
          · exact (splitUnitPrimeSq h5p).symm_apply_apply u
        · rintro ⟨r, j, hj, rfl⟩; exact hj
      rw [heq_bi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl (fun r _ => Finset.card_image_of_injective _ (fun j₁ j₂ h => by
          have := congr_arg (fun u => (splitUnitPrimeSq h5p u).2) h
          simpa [splitUnitPrimeSq, cosetUnit_val] using this))
      · intro r₁ _ r₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro u h1 h2
        rw [Finset.mem_image] at h1 h2
        obtain ⟨j₁, _, rfl⟩ := h1; obtain ⟨j₂, _, h2⟩ := h2
        have := congr_arg (fun u => (splitUnitPrimeSq h5p u).1) h2
        simp [splitUnitPrimeSq, cosetUnit_val] at this
        exact hne this.symm
    rw [hsum_miss]
    let big : Finset (ZMod 5)ˣ := Finset.univ.filter (fun r => 3 ≤ (cosetMissing h5p P r).card)
    have hsplit : ∑ r : (ZMod 5)ˣ, (cosetMissing h5p P r).card =
        (∑ r ∈ big, (cosetMissing h5p P r).card) +
        (∑ r ∈ Finset.univ \ big, (cosetMissing h5p P r).card) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    rw [hsplit]
    have h1 : 3 * big.card ≤ ∑ r ∈ big, (cosetMissing h5p P r).card := by
      calc 3 * big.card = ∑ _r ∈ big, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ r ∈ big, (cosetMissing h5p P r).card :=
            Finset.sum_le_sum (fun r hr => (Finset.mem_filter.mp hr).2)
    have h2 : (Finset.univ \ big).card ≤ ∑ r ∈ Finset.univ \ big, (cosetMissing h5p P r).card := by
      calc (Finset.univ \ big).card = ∑ _r ∈ Finset.univ \ big, 1 := by simp
        _ ≤ ∑ r ∈ Finset.univ \ big, (cosetMissing h5p P r).card :=
            Finset.sum_le_sum (fun r _ => hge1 r)
    have hcomp : big.card + (Finset.univ \ big).card = 4 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_units_zmod,
        totient_prime h5p]
      have hle : big.card ≤ 4 := by
        calc big.card ≤ (Finset.univ : Finset (ZMod 5)ˣ).card := Finset.card_le_univ _
          _ = 4 := by rw [Finset.card_univ, card_units_zmod, totient_prime h5p]
      omega
    have hbig2 : 2 ≤ big.card := hge2_big
    omega

/-! ## Lemma 5.3: Elimination of Type-II Columns for ALL `n = 25 * q` (`q ≥ 7` prime) -/

/-- The 5-element coset `C_r = {cosetUnit h5p r j | j ∈ ZMod 5} ⊆ (ZMod 25)ˣ`. -/
def z25Coset (r : (ZMod 5)ˣ) : Finset (ZMod 25)ˣ :=
  Finset.univ.image (cosetUnit (by decide : Nat.Prime 5) r)

lemma card_z25Coset (r : (ZMod 5)ˣ) : (z25Coset r).card = 5 := by
  have h5p : Nat.Prime 5 := by decide
  rw [z25Coset, Finset.card_image_of_injective _ (fun j₁ j₂ h => by
    have := congr_arg (fun u => (splitUnitPrimeSq h5p u).2) h
    simpa [splitUnitPrimeSq, cosetUnit_val] using this), Finset.card_univ, ZMod.card]

lemma mem_z25Coset_iff {r : (ZMod 5)ˣ} {α : (ZMod 25)ˣ} :
    α ∈ z25Coset r ↔ (splitUnitPrimeSq (by decide : Nat.Prime 5) α).1 = r := by
  have h5p : Nat.Prime 5 := by decide
  rw [z25Coset, Finset.mem_image]
  constructor
  · rintro ⟨j, _, rfl⟩
    change (splitUnitPrimeSq h5p ((splitUnitPrimeSq h5p).symm (r, j))).1 = r
    rw [Equiv.apply_symm_apply]
  · intro hr
    refine ⟨(splitUnitPrimeSq h5p α).2, Finset.mem_univ _, ?_⟩
    rw [← hr]
    exact (splitUnitPrimeSq h5p).symm_apply_apply α

/-- Lemma 5.3: For `n = 25 * q` (`q ≥ 7` prime) and `1 ≤ |M| ≤ 19`:
    (1) Every nonempty column has `≥ 5` missing units, so `#nonemptyCols ≤ 3`;
    (2) Coset closure under small rows: `γ ∈ M_α ∧ 2 * |M_α| < q - 1 → C_{α mod 5} ⊆ M^γ`;
    (3) Every nonempty column `M^γ` is a union of full cosets `z25Coset r` (size in `{5, 10, 15}`),
        and every non-extremal `colSet g₁ g₂ γ c` is Type I (has some good coset). -/
lemma elim_type2_cols_25q {q : ℕ} [NeZero q] (hq : q.Prime) (hq7 : 7 ≤ q)
    (g₁ : ZMod 25 × ZMod q → ZMod 25) (g₂ : ZMod 25 × ZMod q → ZMod q)
    (hMpos : 1 ≤ (MissingUnits g₁ g₂).card)
    (hMle : (MissingUnits g₁ g₂).card ≤ 19) :
    let B : Finset (ZMod q)ˣ := Finset.univ.filter (fun γ => (missingCol g₁ g₂ γ).Nonempty)
    1 ≤ B.card ∧ B.card ≤ 3 ∧
    (∀ γ : (ZMod q)ˣ, ∃ α₀ : (ZMod 25)ˣ, α₀ ∉ missingCol g₁ g₂ γ) ∧
    (∀ γ ∈ B, 5 ≤ (missingCol g₁ g₂ γ).card) ∧
    (∀ (α : (ZMod 25)ˣ) (γ : (ZMod q)ˣ),
      γ ∈ missingRow g₁ g₂ α → 2 * (missingRow g₁ g₂ α).card < q - 1 →
      z25Coset (splitUnitPrimeSq (by decide : Nat.Prime 5) α).1 ⊆ missingCol g₁ g₂ γ) ∧
    (∀ (γ : (ZMod q)ˣ) (r : (ZMod 5)ˣ),
      (∃ α ∈ z25Coset r, α ∈ missingCol g₁ g₂ γ) → z25Coset r ⊆ missingCol g₁ g₂ γ) := by
  have : Fact q.Prime := ⟨hq⟩
  have h5p : Nat.Prime 5 := by decide
  have htot25 : (Finset.univ : Finset (ZMod 25)ˣ).card = 20 := by
    rw [Finset.card_univ, card_units_zmod, show (25 : ℕ) = 5 ^ 2 by norm_num,
      totient_prime_pow h5p (by omega)]
    norm_num
  have hcol_has_good : ∀ γ : (ZMod q)ˣ, ∃ α₀ : (ZMod 25)ˣ, α₀ ∉ missingCol g₁ g₂ γ := by
    intro γ
    have hlt : (missingCol g₁ g₂ γ).card < (Finset.univ : Finset (ZMod 25)ˣ).card := by
      rw [htot25]
      have hle : (missingCol g₁ g₂ γ).card ≤ (MissingUnits g₁ g₂).card := by
        rw [card_MissingUnits_eq_sum_cols]
        exact Finset.single_le_sum (f :=
          fun γ' => (missingCol g₁ g₂ γ').card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ γ)
      omega
    obtain ⟨α₀, _, hα₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨α₀, hα₀⟩
  -- Helper: any non-extremal 25-point set P misses ≥ 5 units (and if Type II, misses ≥ 8 units
  -- and meets all 4 cosets)
  have hP_ge5 : ∀ (P : Finset (ZMod 25 × ZMod 25)), P.card = 25 → GoodUnitsOfSet P ≠ Finset.univ →
      5 ≤ (Finset.univ \ GoodUnitsOfSet P).card := by
    intro P hP hne
    rcases z25_dichotomy P hP with hT1 | hT2
    · obtain ⟨α, hα⟩ : ∃ α : (ZMod 25)ˣ, α ∉ GoodUnitsOfSet P := by
        by_contra hall; push Not at hall
        exact hne (Finset.eq_univ_of_forall hall)
      set r := (splitUnitPrimeSq h5p α).1
      have hne0 : (cosetMissing h5p P r).card ≠ 0 := by
        rw [Finset.card_ne_zero]
        refine ⟨(splitUnitPrimeSq h5p α).2, (mem_cosetMissing h5p).mpr ?_⟩
        have hinv : cosetUnit h5p r (splitUnitPrimeSq h5p α).2 = α :=
          (splitUnitPrimeSq h5p).symm_apply_apply α
        rwa [hinv]
      have h5 : (cosetMissing h5p P r).card = 5 := (hT1 r).resolve_left hne0
      have hsub :
        (cosetMissing h5p P r).image (cosetUnit h5p r) ⊆ Finset.univ \ GoodUnitsOfSet P := by
        intro u hu
        rw [Finset.mem_image] at hu
        obtain ⟨j, hj, rfl⟩ := hu
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (mem_cosetMissing h5p).mp hj⟩
      calc 5 = (cosetMissing h5p P r).card := h5.symm
        _ = ((cosetMissing h5p P r).image (cosetUnit h5p r)).card :=
            (Finset.card_image_of_injective _ (fun j₁ j₂ h => by
              have := congr_arg (fun u => (splitUnitPrimeSq h5p u).2) h
              simpa [splitUnitPrimeSq, cosetUnit_val] using this)).symm
        _ ≤ (Finset.univ \ GoodUnitsOfSet P).card := Finset.card_le_card hsub
    · omega
  let B : Finset (ZMod q)ˣ := Finset.univ.filter (fun γ => (missingCol g₁ g₂ γ).Nonempty)
  have hcol_ge5 : ∀ γ ∈ B, 5 ≤ (missingCol g₁ g₂ γ).card := by
    intro γ hγ
    obtain ⟨α, hα⟩ := (Finset.mem_filter.mp hγ).2
    obtain ⟨hc1, hc2, _⟩ := col_projection g₁ g₂ γ (hcol_has_good γ)
    have hex_c : ∃ c : ZMod q, α ∉ GoodUnitsOfSet (colSet g₁ g₂ γ c) := by
      by_contra hall; push Not at hall; exact ((hc2 α).mpr hall) hα
    obtain ⟨c, hc⟩ := hex_c
    have hne : GoodUnitsOfSet (colSet g₁ g₂ γ c) ≠ Finset.univ := by
      intro hu; rw [hu] at hc; exact hc (Finset.mem_univ _)
    have hsub : Finset.univ \ GoodUnitsOfSet (colSet g₁ g₂ γ c) ⊆ missingCol g₁ g₂ γ := by
      intro β hβ; by_contra hgood; exact (Finset.mem_sdiff.mp hβ).2 ((hc2 β).mp hgood c)
    exact (hP_ge5 _ (hc1 c).2.2 hne).trans (Finset.card_le_card hsub)
  have hsum_B : (MissingUnits g₁ g₂).card = ∑ γ ∈ B, (missingCol g₁ g₂ γ).card := by
    rw [card_MissingUnits_eq_sum_cols]
    symm
    refine Finset.sum_subset (Finset.subset_univ B) (fun γ _ hγ => ?_)
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.not_nonempty_iff_eq_empty] at hγ
    rw [hγ, Finset.card_empty]
  have hB1 : 1 ≤ B.card := by
    by_contra h0
    have hemp : B = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hemp, Finset.sum_empty] at hsum_B; omega
  have hB3 : B.card ≤ 3 := by
    have h5B : 5 * B.card ≤ (MissingUnits g₁ g₂).card := by
      rw [hsum_B]
      calc 5 * B.card = ∑ _γ ∈ B, 5 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ γ ∈ B, (missingCol g₁ g₂ γ).card := Finset.sum_le_sum hcol_ge5
    omega
  -- Part (2): Coset closure under small rows (2 * |M_α| < q - 1)
  have hcoset_close : ∀ (α : (ZMod 25)ˣ) (γ : (ZMod q)ˣ),
      γ ∈ missingRow g₁ g₂ α → 2 * (missingRow g₁ g₂ α).card < q - 1 →
      z25Coset (splitUnitPrimeSq h5p α).1 ⊆ missingCol g₁ g₂ γ := by
    intro α γ hγ hsm
    have hlt_r : (missingRow g₁ g₂ α).card < (Finset.univ : Finset (ZMod q)ˣ).card := by
      rw [Finset.card_univ, card_units_zmod, totient_prime hq]; omega
    obtain ⟨γs, _, hγs⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_r
    have hr1 := (row_projection g₁ g₂ α ⟨γs, hγs⟩).1
    obtain ⟨_, hsub_ex⟩ := row_collinear_of_small (by omega : 3 ≤ q) g₁ g₂ α hsm
    obtain ⟨z₀, c₀, hsub⟩ := hsub_ex γ hγ
    set r := (splitUnitPrimeSq h5p α).1
    set j₀ := (splitUnitPrimeSq h5p α).2
    have hα_eq : cosetUnit h5p r j₀ = α := (splitUnitPrimeSq h5p).symm_apply_apply α
    intro β hβ
    rw [mem_z25Coset_iff] at hβ
    set j := (splitUnitPrimeSq h5p β).2
    have hβ_eq : cosetUnit h5p r j = β := by
      rw [← hβ]; exact (splitUnitPrimeSq h5p).symm_apply_apply β
    rw [mem_missingCol, mem_MissingUnits]
    intro hbij
    -- On rowFibre g₁ α z₀ (card q ≥ 7), low digit of g₁ st + β * st.1 is constant, high digit
    -- takes ≤ 5 values!
    have hlt5 : (Finset.univ : Finset (ZMod 5)).card < (rowFibre g₁ α z₀).card := by
      rw [Finset.card_univ, ZMod.card, (hr1 z₀).1]; omega
    obtain ⟨x, hx, y, hy, hxy, hhigh⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt5
      (f := fun st => (splitPrimeSq 5 h5p (g₁ st + (β : ZMod 25) * st.1)).2)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    have hlow : (splitPrimeSq 5 h5p (g₁ x + (β : ZMod 25) * x.1)).1 =
        (splitPrimeSq 5 h5p (g₁ y + (β : ZMod 25) * y.1)).1 := by
      rw [← hβ_eq, splitPrimeSq_add_coset_mul, splitPrimeSq_add_coset_mul]
      have hx' := congr_arg (fun z => (splitPrimeSq 5 h5p z).1) (Finset.mem_filter.mp hx).2
      have hy' := congr_arg (fun z => (splitPrimeSq 5 h5p z).1) (Finset.mem_filter.mp hy).2
      rw [← hα_eq, splitPrimeSq_add_coset_mul] at hx' hy'
      exact hx'.trans hy'.symm
    have hF : g₁ x + (β : ZMod 25) * x.1 = g₁ y + (β : ZMod 25) * y.1 :=
      (splitPrimeSq 5 h5p).injective (Prod.ext hlow hhigh)
    have hG : g₂ x + (γ : ZMod q) * x.2 = g₂ y + (γ : ZMod q) * y.2 :=
      (Finset.mem_filter.mp (hsub hx)).2.trans (Finset.mem_filter.mp (hsub hy)).2.symm
    exact hxy (hbij.1 (Prod.ext hF hG))
  -- Part (3): No column has a Type-II fibre colSet g₁ g₂ γ c!
  have hno_type2 : ∀ (γ : (ZMod q)ˣ) (c : ZMod q),
      ∀ r : (ZMod 5)ˣ, (cosetMissing h5p (colSet g₁ g₂ γ c) r).card = 0 ∨
        (cosetMissing h5p (colSet g₁ g₂ γ c) r).card = 5 := by
    intro γ₀ c₀
    obtain ⟨hc1, hc2, _⟩ := col_projection g₁ g₂ γ₀ (hcol_has_good γ₀)
    rcases z25_dichotomy (colSet g₁ g₂ γ₀ c₀) (hc1 c₀).2.2 with hT1 | hT2
    · exact hT1
    · exfalso
      have hsub_col : Finset.univ \ GoodUnitsOfSet (colSet g₁ g₂ γ₀ c₀) ⊆ missingCol g₁ g₂ γ₀ := by
        intro β hβ; by_contra hgood; exact (Finset.mem_sdiff.mp hβ).2 ((hc2 β).mp hgood c₀)
      have hγ₀_ge8 : 8 ≤ (missingCol g₁ g₂ γ₀).card := hT2.2.2.trans (Finset.card_le_card hsub_col)
      have hγ₀_B : γ₀ ∈ B :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega)⟩
      have hmeets_all : ∀ r : (ZMod 5)ˣ, ∃ α ∈ z25Coset r, α ∈ missingCol g₁ g₂ γ₀ := by
        intro r
        obtain ⟨j, hj⟩ := Finset.card_pos.mp (by
          have := hT2.1 r; omega : 0 < (cosetMissing h5p (colSet g₁ g₂ γ₀ c₀) r).card)
        refine ⟨cosetUnit h5p r j, ?_,
          hsub_col (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (mem_cosetMissing h5p).mp hj⟩)⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      have hrow_le_B : ∀ α : (ZMod 25)ˣ, (missingRow g₁ g₂ α).card ≤ B.card := fun α =>
        Finset.card_le_card (fun γ hγ =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨α, mem_missingCol.mpr (mem_missingRow.mp hγ)⟩⟩)
      -- Case 1: B.card ≤ 2 or 11 ≤ q ⇒ EVERY row has 2 * |M_α| < q - 1 ⇒ all 4 cosets in M^{γ₀} ⇒
      -- 20 ≤ 19!
      by_cases hsm_all : 2 * B.card < q - 1
      · have hall20 : Finset.univ ⊆ missingCol g₁ g₂ γ₀ := by
          intro β _
          set r := (splitUnitPrimeSq h5p β).1
          obtain ⟨α, hαC, hαM⟩ := hmeets_all r
          have hr_eq : (splitUnitPrimeSq h5p α).1 = r := mem_z25Coset_iff.mp hαC
          have hsubC := hcoset_close α γ₀ (mem_missingRow.mpr (mem_missingCol.mp hαM))
            (by have := hrow_le_B α; omega)
          rw [hr_eq] at hsubC
          exact hsubC (mem_z25Coset_iff.mpr rfl)
        have hle := Finset.card_le_card hall20
        rw [htot25] at hle
        have hle19 : (missingCol g₁ g₂ γ₀).card ≤ 19 := by
          calc (missingCol g₁ g₂ γ₀).card ≤ (MissingUnits g₁ g₂).card := by
                rw [card_MissingUnits_eq_sum_cols]
                exact Finset.single_le_sum (f :=
                  fun γ' =>
                  (missingCol g₁ g₂ γ').card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ γ₀)
            _ ≤ 19 := hMle
        omega
      · -- Case 2: B.card = 3 and q = 7!
        have hB_eq3 : B.card = 3 := by omega
        have hq_eq7 : q = 7 := by
          have hq_odd : q ≠ 8 := fun h => by rw [h] at hq; exact (by decide : ¬ Nat.Prime 8) hq
          omega
        -- B \ {γ₀} has 2 elements γ₁, γ₂; sum of their col sizes ≤ 19 - 8 = 11, so one (say γ₂)
        -- has size 5!
        have herase_card : (B.erase γ₀).card = 2 := by rw [Finset.card_erase_of_mem hγ₀_B, hB_eq3]
        obtain ⟨γ₁, γ₂, hγ12, hBerase⟩ := Finset.card_eq_two.mp herase_card
        have hsum3 : (missingCol g₁ g₂ γ₀).card + (missingCol g₁ g₂ γ₁).card +
          (missingCol g₁ g₂ γ₂).card =
            (MissingUnits g₁ g₂).card := by
          rw [hsum_B, ← Finset.add_sum_erase _ _ hγ₀_B, hBerase, Finset.sum_pair hγ12, add_assoc]
        have hγ1B : γ₁ ∈ B := Finset.mem_of_mem_erase (by rw [hBerase]; simp)
        have hγ2B : γ₂ ∈ B := Finset.mem_of_mem_erase (by rw [hBerase]; simp)
        have hge5_1 := hcol_ge5 γ₁ hγ1B
        have hge5_2 := hcol_ge5 γ₂ hγ2B
        -- Pick γ_small ∈ {γ₁, γ₂} with size 5
        have hex_5 : ∃ γs ∈ B, γs ≠ γ₀ ∧ (missingCol g₁ g₂ γs).card = 5 := by
          by_cases h1 : (missingCol g₁ g₂ γ₁).card = 5
          · exact ⟨γ₁, hγ1B, (Finset.mem_erase.mp (by rw [hBerase]; simp)).1, h1⟩
          · exact ⟨γ₂, hγ2B, (Finset.mem_erase.mp (by rw [hBerase]; simp)).1, by omega⟩
        obtain ⟨γs, hγsB, hγs_ne, hγs_5⟩ := hex_5
        -- Since |M^{γs}| = 5 < 8, γs has NO Type-II fibre, so M^{γs} = z25Coset r* for a single
        -- coset r*!
        obtain ⟨hs1, hs2, _⟩ := col_projection g₁ g₂ γs (hcol_has_good γs)
        obtain ⟨αs, hαs⟩ := (Finset.mem_filter.mp hγsB).2
        have hex_cs : ∃ cs : ZMod q, αs ∉ GoodUnitsOfSet (colSet g₁ g₂ γs cs) := by
          by_contra hall; push Not at hall; exact ((hs2 αs).mpr hall) hαs
        obtain ⟨cs, hcs⟩ := hex_cs
        have hsub_s : Finset.univ \ GoodUnitsOfSet (colSet g₁ g₂ γs cs) ⊆ missingCol g₁ g₂ γs := by
          intro β hβ; by_contra hg; exact (Finset.mem_sdiff.mp hβ).2 ((hs2 β).mp hg cs)
        have hcs_T1 : ∀ r : (ZMod 5)ˣ, (cosetMissing h5p (colSet g₁ g₂ γs cs) r).card = 0 ∨
            (cosetMissing h5p (colSet g₁ g₂ γs cs) r).card = 5 := by
          rcases z25_dichotomy (colSet g₁ g₂ γs cs) (hs1 cs).2.2 with h1 | h2
          · exact h1
          · exfalso; have := h2.2.2.trans (Finset.card_le_card hsub_s); omega
        set rStar := (splitUnitPrimeSq h5p αs).1
        have hcs_rStar : (cosetMissing h5p (colSet g₁ g₂ γs cs) rStar).card = 5 := by
          refine (hcs_T1 rStar).resolve_left ?_
          change (cosetMissing h5p (colSet g₁ g₂ γs cs) rStar).card ≠ 0
          rw [Finset.card_ne_zero]
          refine ⟨(splitUnitPrimeSq h5p αs).2, (mem_cosetMissing h5p).mpr ?_⟩
          have hinv : cosetUnit h5p rStar (splitUnitPrimeSq h5p αs).2 = αs :=
            (splitUnitPrimeSq h5p).symm_apply_apply αs
          rwa [hinv]
        have hγs_eq_coset : missingCol g₁ g₂ γs = z25Coset rStar := by
          have hsubC : z25Coset rStar ⊆ missingCol g₁ g₂ γs := by
            intro β hβ
            rw [z25Coset, Finset.mem_image] at hβ
            obtain ⟨j, _, rfl⟩ := hβ
            have hj : j ∈ cosetMissing h5p (colSet g₁ g₂ γs cs) rStar := by
              have hu : cosetMissing h5p (colSet g₁ g₂ γs cs) rStar = Finset.univ :=
                Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
                  rw [hcs_rStar, Finset.card_univ, ZMod.card])
              rw [hu]; exact Finset.mem_univ _
            exact hsub_s (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (mem_cosetMissing h5p).mp hj⟩)
          exact (Finset.eq_of_subset_of_card_le hsubC (by rw [hγs_5, card_z25Coset])).symm
        -- For every r ≠ rStar, pick α_r ∈ z25Coset r ∩ missingCol γ₀; α_r ∉ missingCol γs ⇒
        -- |M_{α_r}| ≤ 2 < 3 ⇒ full z25Coset r ⊆ missingCol γ₀!
        have h3cosets : (Finset.univ.erase rStar).biUnion z25Coset ⊆ missingCol g₁ g₂ γ₀ := by
          intro β hβ
          rw [Finset.mem_biUnion] at hβ
          obtain ⟨r, hr, hβC⟩ := hβ
          have hr_ne : r ≠ rStar := (Finset.mem_erase.mp hr).1
          obtain ⟨αr, hαrC, hαrM⟩ := hmeets_all r
          have hαr_not_s : αr ∉ missingCol g₁ g₂ γs := by
            rw [hγs_eq_coset, mem_z25Coset_iff]
            rw [mem_z25Coset_iff] at hαrC
            rw [hαrC]; exact hr_ne
          have hrow_le2 : (missingRow g₁ g₂ αr).card ≤ 2 := by
            have hsub : missingRow g₁ g₂ αr ⊆ B.erase γs := by
              intro γ hγ
              rw [Finset.mem_erase]
              refine ⟨fun h => hαr_not_s (mem_missingCol.mpr (h ▸ mem_missingRow.mp hγ)),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  ⟨αr, mem_missingCol.mpr (mem_missingRow.mp hγ)⟩⟩⟩
            calc (missingRow g₁ g₂ αr).card ≤ (B.erase γs).card := Finset.card_le_card hsub
              _ = 2 := by rw [Finset.card_erase_of_mem hγsB, hB_eq3]
          have hsubC := hcoset_close αr γ₀ (mem_missingRow.mpr (mem_missingCol.mp hαrM)) (by omega)
          rw [mem_z25Coset_iff.mp hαrC] at hsubC
          exact hsubC hβC
        have hge15 : 15 ≤ (missingCol g₁ g₂ γ₀).card := by
          have hdisj :
            ((Finset.univ.erase rStar : Finset (ZMod 5)ˣ) : Set _).PairwiseDisjoint z25Coset := by
            intro a _ b _ hab
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro x hxa hxb
            exact hab ((mem_z25Coset_iff.mp hxa).symm.trans (mem_z25Coset_iff.mp hxb))
          have hcard15 : ((Finset.univ.erase rStar).biUnion z25Coset).card = 15 := by
            rw [Finset.card_biUnion hdisj,
              Finset.sum_congr rfl (fun r _ => card_z25Coset r), Finset.sum_const, smul_eq_mul,
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_units_zmod,
                totient_prime h5p]
          exact hcard15 ▸ Finset.card_le_card h3cosets
        omega
  -- Conclude: every missingCol g₁ g₂ γ is a union of full cosets z25Coset r!
  refine ⟨hB1, hB3, hcol_has_good, hcol_ge5, hcoset_close, ?_⟩
  intro γ r ⟨α, hαC, hαM⟩
  obtain ⟨hc1, hc2, _⟩ := col_projection g₁ g₂ γ (hcol_has_good γ)
  have hex_c : ∃ c : ZMod q, α ∉ GoodUnitsOfSet (colSet g₁ g₂ γ c) := by
    by_contra hall; push Not at hall; exact ((hc2 α).mpr hall) hαM
  obtain ⟨c, hc⟩ := hex_c
  have h5 : (cosetMissing h5p (colSet g₁ g₂ γ c) r).card = 5 := by
    refine (hno_type2 γ c r).resolve_left ?_
    change (cosetMissing h5p (colSet g₁ g₂ γ c) r).card ≠ 0
    rw [Finset.card_ne_zero]
    refine ⟨(splitUnitPrimeSq h5p α).2, (mem_cosetMissing h5p).mpr ?_⟩
    have hinv : cosetUnit h5p r (splitUnitPrimeSq h5p α).2 = α := by
      rw [← mem_z25Coset_iff.mp hαC]; exact (splitUnitPrimeSq h5p).symm_apply_apply α
    rwa [hinv]
  have hall_u : cosetMissing h5p (colSet g₁ g₂ γ c) r = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [h5, Finset.card_univ, ZMod.card])
  intro β hβ
  rw [z25Coset, Finset.mem_image] at hβ
  obtain ⟨j, _, rfl⟩ := hβ
  have hj : j ∈ cosetMissing h5p (colSet g₁ g₂ γ c) r := by rw [hall_u]; exact Finset.mem_univ _
  by_contra hgood
  exact (mem_cosetMissing h5p).mp hj ((hc2 _).mp hgood c)

/-! ## Lemma 5.4: Case 3B — Sum-of-Squares / Shift-Sum Elimination -/

/-- Helper: for any `M : ZMod 5 → ℕ` with `∑ x, M x = 5`, either `∑ x, (M x)^2 = 25` or `≤ 17`. -/
lemma zmod5_sum_sq_dichotomy (M : ZMod 5 → ℕ) (hsum : ∑ x : ZMod 5, M x = 5) :
    (∑ x : ZMod 5, M x ^ 2) = 25 ∨ (∑ x : ZMod 5, M x ^ 2) ≤ 17 := by
  by_cases h5 : ∃ x₀ : ZMod 5, M x₀ = 5
  · left
    obtain ⟨x₀, hx₀⟩ := h5
    have hrest : ∀ x : ZMod 5, x ≠ x₀ → M x = 0 := by
      intro x hx
      have hsplit : M x₀ + ∑ y ∈ Finset.univ.erase x₀, M y = 5 := by
        rw [Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]; exact hsum
      have hsum0 : ∑ y ∈ Finset.univ.erase x₀, M y = 0 := by omega
      exact Finset.sum_eq_zero_iff.mp hsum0 x (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩)
    rw [Finset.sum_eq_single x₀]
    · rw [hx₀]; norm_num
    · intro x _ hx; rw [hrest x hx]; norm_num
    · intro h; exact absurd (Finset.mem_univ x₀) h
  · right
    push Not at h5
    have hle4 : ∀ x : ZMod 5, M x ≤ 4 := by
      intro x
      have hle5 : M x ≤ 5 := by
        rw [← hsum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
      have hne5 := h5 x
      omega
    by_cases h4 : ∃ x₀ : ZMod 5, M x₀ = 4
    · obtain ⟨x₀, hx₀⟩ := h4
      have hrest_sum : ∑ y ∈ Finset.univ.erase x₀, M y = 1 := by
        have hsplit : M x₀ + ∑ y ∈ Finset.univ.erase x₀, M y = 5 := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]; exact hsum
        omega
      have hrest_sq : ∑ y ∈ Finset.univ.erase x₀, M y ^ 2 ≤ 1 := by
        calc ∑ y ∈ Finset.univ.erase x₀, M y ^ 2
            ≤ ∑ y ∈ Finset.univ.erase x₀, M y := Finset.sum_le_sum (fun y hy => by
              have hle1 : M y ≤ 1 := by
                rw [← hrest_sum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hy
              interval_cases (M y) <;> omega)
          _ = 1 := hrest_sum
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀), hx₀]
      omega
    · push Not at h4
      have hle3 : ∀ x : ZMod 5, M x ≤ 3 := fun x => by have := hle4 x; have := h4 x; omega
      calc ∑ x : ZMod 5, M x ^ 2
          ≤ ∑ x : ZMod 5, 3 * M x := Finset.sum_le_sum (fun x _ => by
              have := hle3 x; rw [sq]; exact Nat.mul_le_mul_right (M x) this)
        _ = 3 * ∑ x : ZMod 5, M x := (Finset.mul_sum _ _ _).symm
        _ = 15 := by rw [hsum]
        _ ≤ 17 := by omega


end BhuniaGoodSlopes

end

end Papers.bhunia_good_slopes
