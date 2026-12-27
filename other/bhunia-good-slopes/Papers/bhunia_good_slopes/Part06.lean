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

public import Papers.bhunia_good_slopes.Part05

/-!
# Extremal Permutations and Good-Slope Gap Bounds over Residue Rings: Fibre-Join Classifications
and Infinite Families for n = 3pq (q ≥ 2p − 3) and n = 25q (Part 6)

Part 6 of 12 of the Lean 4 formalization of Hexagon `2612.01054v1`.
-/

namespace Papers.bhunia_good_slopes

@[expose] public section

namespace BhuniaGoodSlopes
open Finset

/-- Lemma 4.1(1): CRT reduction from a non-extremal permutation of `ZMod (m * q)` with
    `|D_{mq}(f)| > φ(m) * (q - 2)` to a CRT pair `(g₁, g₂)` with `1 ≤ |M| ≤ φ(m) - 1`. -/
lemma crt_reduction_mq {m q : ℕ} [NeZero (m * q)] (hm : 2 ≤ m) (hq : q.Prime) (hcop : m.Coprime q)
    (f : Equiv.Perm (ZMod (m * q)))
    (hne : (GoodSlopes (m * q) f).card ≠ totient (m * q))
    (hgt : totient m * (q - 2) < (GoodSlopes (m * q) f).card) :
    haveI : NeZero m := ⟨by omega⟩
    haveI : NeZero q := ⟨hq.ne_zero⟩
    ∃ (g₁ : ZMod m × ZMod q → ZMod m) (g₂ : ZMod m × ZMod q → ZMod q),
      1 ≤ (MissingUnits g₁ g₂).card ∧ (MissingUnits g₁ g₂).card ≤ totient m - 1 := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hmq2 : 2 ≤ m * q := by nlinarith [hq.two_le]
  obtain ⟨a, ha_unit, hcard_le⟩ := theorem_3_1 hmq2 f
  let g : ZMod (m * q) → ZMod (m * q) := fun x => f x - a * x
  let g₁ := toCRT₁ hcop g
  let g₂ := toCRT₂ hcop g
  refine ⟨g₁, g₂, ?_⟩
  let e := ZMod.chineseRemainder hcop
  have hbij_iff : ∀ u : (ZMod (m * q))ˣ,
      Function.Bijective (fun x : ZMod (m * q) => g x + (u : ZMod (m * q)) * x) ↔
      (unitsCRT hcop u) ∉ MissingUnits g₁ g₂ := by
    intro u
    rw [mem_MissingUnits, not_not]
    let φ₁ : ZMod (m * q) → ZMod (m * q) := fun x => g x + (u : ZMod (m * q)) * x
    let φ₂ : ZMod m × ZMod q → ZMod m × ZMod q := fun st =>
      (g₁ st + ((unitsCRT hcop u).1 : ZMod m) * st.1,
       g₂ st + ((unitsCRT hcop u).2 : ZMod q) * st.2)
    have hconj : ∀ st : ZMod m × ZMod q, φ₂ st = e (φ₁ (e.symm st)) := by
      intro st
      dsimp only [φ₁, φ₂, g₁, g₂, toCRT₁, toCRT₂]
      rw [map_add, map_mul, e.apply_symm_apply]
      rfl
    have hfun : φ₂ = e ∘ φ₁ ∘ e.symm := funext hconj
    change Function.Bijective φ₁ ↔ Function.Bijective φ₂
    rw [hfun]
    constructor
    · intro h1; exact e.bijective.comp (h1.comp e.symm.bijective)
    · intro h2
      have h3 : φ₁ = e.symm ∘ (e ∘ φ₁ ∘ e.symm) ∘ e := by
        ext x; simp
      rw [h3]
      exact e.symm.bijective.comp (h2.comp e.bijective)
  -- GoodSlopes embeds bijectively into univ \ MissingUnits
  have hgood_card : (GoodSlopes (m * q) f).card =
      ((Finset.univ : Finset ((ZMod m)ˣ × (ZMod q)ˣ)) \ MissingUnits g₁ g₂).card := by
    classical
    refine Finset.card_bij
      (fun d hd => unitsCRT hcop (ha_unit d hd).unit) ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hbij_iff]
      have hd' := mem_GoodSlopes.mp hd
      have hfun : (fun x : ZMod (m * q) => g x + ((ha_unit d hd).unit : ZMod (m * q)) * x) =
          (fun x => f x + d * x) := by
        ext x; dsimp [g]; ring
      rwa [hfun]
    · intro d₁ hd₁ d₂ hd₂ heq
      have hu : (ha_unit d₁ hd₁).unit = (ha_unit d₂ hd₂).unit := (unitsCRT hcop).injective heq
      have hv : d₁ + a = d₂ + a := by
        have := congr_arg Units.val hu
        simpa [IsUnit.unit_spec] using this
      exact add_right_cancel hv
    · intro αγ hαγ
      rw [Finset.mem_sdiff] at hαγ
      set u := (unitsCRT hcop).symm αγ
      refine ⟨(u : ZMod (m * q)) - a, ?_, ?_⟩
      · rw [mem_GoodSlopes]
        have h1 : Function.Bijective (fun x : ZMod (m * q) => g x + (u : ZMod (m * q)) * x) := by
          rw [hbij_iff]
          simpa [u] using hαγ.2
        have hfun : (fun x : ZMod (m * q) => f x + ((u : ZMod (m * q)) - a) * x) =
            (fun x => g x + (u : ZMod (m * q)) * x) := by
          ext x; dsimp [g]; ring
        rwa [hfun]
      · apply (unitsCRT hcop).symm.injective
        rw [Equiv.symm_apply_apply]
        apply Units.ext
        rw [IsUnit.unit_spec]
        ring
  have htot : totient (m * q) = totient m * (q - 1) := by
    rw [totient_mul hcop, totient_prime hq]
  have huniv_card : (Finset.univ : Finset ((ZMod m)ˣ × (ZMod q)ˣ)).card = totient m * (q - 1) := by
    rw [Finset.card_univ, Fintype.card_prod, card_units_zmod, card_units_zmod, totient_prime hq]
  have hsdiff : ((Finset.univ : Finset ((ZMod m)ˣ × (ZMod q)ˣ)) \ MissingUnits g₁ g₂).card =
      totient m * (q - 1) - (MissingUnits g₁ g₂).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), huniv_card]
  have hle_univ : (MissingUnits g₁ g₂).card ≤ totient m * (q - 1) := by
    rw [← huniv_card]; exact Finset.card_le_univ _
  have hq2 : 2 ≤ q := hq.two_le
  have hmul : totient m * (q - 1) = totient m * (q - 2) + totient m := by
    have : q - 1 = (q - 2) + 1 := by omega
    rw [this, mul_add, mul_one]
  omega

/-- Lemma 4.1(2): Column projections when column `γ` has a good row `α₀ ∉ M^γ`. -/
lemma col_projection {m q : ℕ} [NeZero m] [NeZero q]
    (g₁ : ZMod m × ZMod q → ZMod m) (g₂ : ZMod m × ZMod q → ZMod q)
    (γ : (ZMod q)ˣ) (hgood : ∃ α₀ : (ZMod m)ˣ, α₀ ∉ missingCol g₁ g₂ γ) :
    (∀ c : ZMod q,
      (colFibre g₂ γ c).card = m ∧
      Set.InjOn (fun st : ZMod m × ZMod q =>
        (st.1, g₁ st)) (colFibre g₂ γ c : Set (ZMod m × ZMod q)) ∧
      (colSet g₁ g₂ γ c).card = m) ∧
    (∀ α : (ZMod m)ˣ, α ∉ missingCol g₁ g₂ γ ↔
      ∀ c : ZMod q, α ∈ GoodUnitsOfSet (colSet g₁ g₂ γ c)) ∧
    (∀ (α : (ZMod m)ˣ) (r : ZMod m) (c : ZMod q),
      ((rowFibre g₁ α r) ∩ (colFibre g₂ γ c)).card =
        ((colSet g₁ g₂ γ c).filter (fun xy => xy.2 + (α : ZMod m) * xy.1 = r)).card) := by
  obtain ⟨α₀, hα₀⟩ := hgood
  rw [mem_missingCol, mem_MissingUnits, not_not] at hα₀
  have hpart1 : ∀ c : ZMod q,
      (colFibre g₂ γ c).card = m ∧
      Set.InjOn (fun st : ZMod m × ZMod q =>
        (st.1, g₁ st)) (colFibre g₂ γ c : Set (ZMod m × ZMod q)) ∧
      (colSet g₁ g₂ γ c).card = m := by
    intro c
    have hcard : (colFibre g₂ γ c).card = m := by
      calc (colFibre g₂ γ c).card = (Finset.univ : Finset (ZMod m)).card := by
            refine Finset.card_bij (fun st _ => g₁ st + (α₀ : ZMod m) * st.1)
              (fun _ _ => Finset.mem_univ _) ?_ ?_
            · intro x hx y hy hxy
              simp only [colFibre, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
              exact hα₀.1 (Prod.ext hxy (hx.trans hy.symm))
            · intro r _
              obtain ⟨st, hst⟩ := hα₀.2 (r, c)
              refine ⟨st, ?_, congr_arg Prod.fst hst⟩
              simp only [colFibre, Finset.mem_filter, Finset.mem_univ, true_and]
              exact congr_arg Prod.snd hst
        _ = m := by simp [ZMod.card]
    have hinj : Set.InjOn (fun st : ZMod m × ZMod q => (st.1, g₁ st))
        (colFibre g₂ γ c : Set (ZMod m × ZMod q)) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, colFibre, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      dsimp only at hxy
      have h1 : x.1 = y.1 := (Prod.mk.inj hxy).1
      have h2 : g₁ x = g₁ y := (Prod.mk.inj hxy).2
      exact hα₀.1 (Prod.ext (by dsimp only; rw [h1, h2]) (hx.trans hy.symm))
    have hset : (colSet g₁ g₂ γ c).card = m := by
      rw [colSet, Finset.card_image_of_injOn hinj, hcard]
    exact ⟨hcard, hinj, hset⟩
  refine ⟨hpart1, ?_, ?_⟩
  · intro α
    rw [mem_missingCol, mem_MissingUnits, not_not, Finite.injective_iff_bijective.symm]
    constructor
    · intro hinj c
      rw [mem_GoodUnitsOfSet]
      intro a ha b hb hab
      rw [Finset.mem_coe, colSet, Finset.mem_image] at ha hb
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      simp only [colFibre, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      have hxy : x = y := hinj (Prod.ext hab (hx.trans hy.symm))
      rw [hxy]
    · intro hall x y hxy
      have h1 : g₁ x + (α : ZMod m) * x.1 = g₁ y + (α : ZMod m) * y.1 := congr_arg Prod.fst hxy
      have h2 : g₂ x + (γ : ZMod q) * x.2 = g₂ y + (γ : ZMod q) * y.2 := congr_arg Prod.snd hxy
      set c := g₂ x + (γ : ZMod q) * x.2
      have hx : x ∈ colFibre g₂ γ c := by simp [colFibre, c]
      have hy : y ∈ colFibre g₂ γ c := by simp [colFibre, c, h2]
      have hαc := (mem_GoodUnitsOfSet.mp (hall c))
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy)) h1
      exact (hpart1 c).2.1 hx hy hαc
  · intro α r c
    have hinj := (hpart1 c).2.1
    refine Finset.card_bij (fun st _ => (st.1, g₁ st)) ?_ ?_ ?_
    · intro st hst
      simp only [Finset.mem_inter, rowFibre, colFibre, Finset.mem_filter, Finset.mem_univ,
        true_and] at hst
      simp only [Finset.mem_filter, colSet, Finset.mem_image]
      exact ⟨⟨st, by simp [colFibre, hst.2], rfl⟩, hst.1⟩
    · intro x hx y hy hxy
      exact hinj (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2 hxy
    · intro xy hxy
      simp only [Finset.mem_filter, colSet, Finset.mem_image] at hxy
      obtain ⟨⟨st, hst, rfl⟩, hr⟩ := hxy
      refine ⟨st, ?_, rfl⟩
      simp only [Finset.mem_inter, rowFibre, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hr, hst⟩

/-- Helper: every line `OnLine δ c` in `(ZMod q)²` has cardinality `q`. -/
lemma card_filter_onLine {q : ℕ} [NeZero q] (δ : Option (ZMod q)) (c : ZMod q) :
    haveI := Classical.decPred (OnLine δ c)
    (Finset.univ.filter (fun p : ZMod q × ZMod q => OnLine δ c p)).card = q := by
  classical
  cases δ with
  | none =>
    have h : Finset.univ.filter (fun p : ZMod q × ZMod q => OnLine none c p) =
        Finset.univ.image (fun y : ZMod q => (c, y)) := by
      ext ⟨x, y⟩; simp [OnLine, eq_comm]
    rw [h, Finset.card_image_of_injective _ (fun a b hab => congr_arg Prod.snd hab),
      Finset.card_univ, ZMod.card]
  | some d =>
    have h : Finset.univ.filter (fun p : ZMod q × ZMod q => OnLine (some d) c p) =
        Finset.univ.image (fun x : ZMod q => (x, d * x + c)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      simp only [OnLine]
      constructor
      · intro hxy; exact ⟨x, rfl, by linear_combination -hxy⟩
      · rintro ⟨a, rfl, rfl⟩; ring
    rw [h, Finset.card_image_of_injective _ (fun a b hab => congr_arg Prod.fst hab),
      Finset.card_univ, ZMod.card]

/-- Helper: a collinear `q`-point set in `(ZMod q)²` equals a full line `OnLine δ c`. -/
lemma eq_line_of_collinear_card {q : ℕ} [NeZero q] {S : Finset (ZMod q × ZMod q)}
    (hScard : S.card = q) (hcol : IsCollinear S) :
    haveI := Classical.decPred (fun _ : ZMod q × ZMod q => True)
    ∃ (δ : Option (ZMod q)) (c : ZMod q),
      letI := Classical.decPred (OnLine δ c)
      S = Finset.univ.filter (OnLine δ c) := by
  classical
  obtain ⟨δ, c, hsub⟩ := (isCollinear_iff_onLine S).mp hcol
  refine ⟨δ, c, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro p hp; simp [hsub p hp]
  · rw [card_filter_onLine, hScard]

/-- Helper: on a full line `OnLine δ c` in `(ZMod q)²` (`q` prime), intersecting with
    `y + γ * x = c'` yields `0`, `1`, or `q` points; and fails injectivity iff `δ = some (-γ)`. -/
lemma collinear_slope_trichotomy {q : ℕ} [hp : Fact q.Prime]
    {S : Finset (ZMod q × ZMod q)} (hScard : S.card = q) (hcol : IsCollinear S)
    (γ c' : ZMod q) :
    haveI : NeZero q := ⟨hp.out.ne_zero⟩
    ((S.filter (fun tz => tz.2 + γ * tz.1 = c')).card = 0 ∨
     (S.filter (fun tz => tz.2 + γ * tz.1 = c')).card = 1 ∨
     (S.filter (fun tz => tz.2 + γ * tz.1 = c')).card = q) := by
  have : NeZero q := ⟨hp.out.ne_zero⟩
  classical
  obtain ⟨δ, c, rfl⟩ := eq_line_of_collinear_card hScard hcol
  cases δ with
  | none =>
    right; left
    have heq : (Finset.univ.filter (OnLine none c)).filter (fun tz => tz.2 + γ * tz.1 = c') =
        {(c, c' - γ * c)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, OnLine, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, hy⟩; exact ⟨rfl, by linear_combination hy⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, by ring⟩
    rw [heq, Finset.card_singleton]
  | some d =>
    by_cases hd : d = -γ
    · subst hd
      by_cases hc : c = c'
      · subst hc
        right; right
        have heq :
          (Finset.univ.filter (OnLine (some (-γ)) c)).filter (fun tz => tz.2 + γ * tz.1 = c) =
            Finset.univ.filter (OnLine (some (-γ)) c) := by
          apply Finset.filter_true_of_mem
          intro tz htz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, OnLine] at htz
          linear_combination htz
        rw [heq, card_filter_onLine]
      · left
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro tz htz htz'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, OnLine] at htz
        exact hc (by linear_combination -htz + htz')
    · right; left
      have hne : d + γ ≠ 0 := by
        intro h; exact hd (by linear_combination h)
      set x₀ : ZMod q := (c' - c) * (d + γ)⁻¹
      have heq : (Finset.univ.filter (OnLine (some d) c)).filter (fun tz => tz.2 + γ * tz.1 = c') =
          {(x₀, d * x₀ + c)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, OnLine, Finset.mem_singleton,
          Prod.mk.injEq]
        constructor
        · rintro ⟨h1, h2⟩
          have hx : (d + γ) * x = c' - c := by linear_combination h2 - h1
          have hx0 : x = x₀ := by
            dsimp [x₀]
            rw [← hx, mul_comm (d + γ) x, mul_assoc, mul_inv_cancel₀ hne, mul_one]
          exact ⟨hx0, by subst hx0; linear_combination h1⟩
        · rintro ⟨rfl, rfl⟩
          refine ⟨by ring, ?_⟩
          have hx : (d + γ) * x₀ = c' - c := by
            dsimp [x₀]
            rw [mul_comm (d + γ), mul_assoc, inv_mul_cancel₀ hne, mul_one]
          linear_combination hx
      rw [heq, Finset.card_singleton]

/-- Helper: if `S ⊆ (ZMod q)²` is a collinear `q`-point set and `tz ↦ tz.2 + γ * tz.1` is NOT
    injective on `S`, then `tz.2 + γ * tz.1` is constant on `S`. -/
lemma collinear_const_of_not_injOn {q : ℕ} [hp : Fact q.Prime]
    {S : Finset (ZMod q × ZMod q)} (hScard : S.card = q) (hcol : IsCollinear S)
    (γ : ZMod q)
    (hninj :
      ¬ Set.InjOn (fun tz : ZMod q × ZMod q => tz.2 + γ * tz.1) (S : Set (ZMod q × ZMod q))) :
    ∃ c₀ : ZMod q, ∀ tz ∈ S, tz.2 + γ * tz.1 = c₀ := by
  have : NeZero q := ⟨hp.out.ne_zero⟩
  obtain ⟨a, ha, b, hb, hval, hne⟩ : ∃ a ∈ S, ∃ b ∈ S, a.2 + γ * a.1 = b.2 + γ * b.1 ∧ a ≠ b := by
    by_contra hall
    push Not at hall
    exact hninj (fun a ha b hb hab => hall a ha b hb hab)
  set c₀ := a.2 + γ * a.1
  have hge2 : 2 ≤ (S.filter (fun tz => tz.2 + γ * tz.1 = c₀)).card := by
    have hsub : ({a, b} : Finset (ZMod q × ZMod q)) ⊆ S.filter (fun tz => tz.2 + γ * tz.1 = c₀) :=
      by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp [ha, c₀]
      · simp [hb, c₀, hval.symm]
    calc 2 = ({a, b} : Finset _).card := (Finset.card_pair hne).symm
      _ ≤ (S.filter (fun tz => tz.2 + γ * tz.1 = c₀)).card := Finset.card_le_card hsub
  have htri := collinear_slope_trichotomy hScard hcol γ c₀
  have hq : (S.filter (fun tz => tz.2 + γ * tz.1 = c₀)).card = q := by
    rcases htri with h0 | h1 | hq
    · omega
    · omega
    · exact hq
  have heq : S.filter (fun tz => tz.2 + γ * tz.1 = c₀) = S :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hq, hScard])
  refine ⟨c₀, fun tz htz => ?_⟩
  rw [← heq] at htz
  exact (Finset.mem_filter.mp htz).2

/-- Lemma 4.1(3): Row projections when row `α` has a good column `γ₀ ∉ M_α`. -/
lemma row_projection {m q : ℕ} [NeZero m] [hq : Fact q.Prime]
    (g₁ : ZMod m × ZMod q → ZMod m) (g₂ : ZMod m × ZMod q → ZMod q)
    (α : (ZMod m)ˣ) (hgood : ∃ γ₀ : (ZMod q)ˣ, γ₀ ∉ missingRow g₁ g₂ α) :
    haveI : NeZero q := ⟨hq.out.ne_zero⟩
    (∀ r : ZMod m,
      (rowFibre g₁ α r).card = q ∧
      Set.InjOn (fun st : ZMod m × ZMod q =>
        (st.2, g₂ st)) (rowFibre g₁ α r : Set (ZMod m × ZMod q)) ∧
      (rowSet g₁ g₂ α r).card = q) ∧
    (∀ (r : ZMod m) (γ : (ZMod q)ˣ),
      γ ∉ missingRow g₁ g₂ α → some (-(γ : ZMod q)) ∉ determinedDirs (rowSet g₁ g₂ α r)) ∧
    (∀ r : ZMod m, (determinedDirs (rowSet g₁ g₂ α r)).card ≤ (missingRow g₁ g₂ α).card + 2) ∧
    (∀ (γ : (ZMod q)ˣ) (r : ZMod m) (c : ZMod q),
      ((rowFibre g₁ α r) ∩ (colFibre g₂ γ c)).card =
        ((rowSet g₁ g₂ α r).filter (fun tz => tz.2 + (γ : ZMod q) * tz.1 = c)).card) ∧
    (∀ γ : (ZMod q)ˣ, γ ∈ missingRow g₁ g₂ α →
      ∃ r : ZMod m, ¬ Set.InjOn (fun tz : ZMod q × ZMod q => tz.2 + (γ : ZMod q) * tz.1)
        (rowSet g₁ g₂ α r : Set (ZMod q × ZMod q))) := by
  have : NeZero q := ⟨hq.out.ne_zero⟩
  obtain ⟨γ₀, hγ₀⟩ := hgood
  rw [mem_missingRow, mem_MissingUnits, not_not] at hγ₀
  have hpart1 : ∀ r : ZMod m,
      (rowFibre g₁ α r).card = q ∧
      Set.InjOn (fun st : ZMod m × ZMod q =>
        (st.2, g₂ st)) (rowFibre g₁ α r : Set (ZMod m × ZMod q)) ∧
      (rowSet g₁ g₂ α r).card = q := by
    intro r
    have hcard : (rowFibre g₁ α r).card = q := by
      calc (rowFibre g₁ α r).card = (Finset.univ : Finset (ZMod q)).card := by
            refine Finset.card_bij (fun st _ => g₂ st + (γ₀ : ZMod q) * st.2)
              (fun _ _ => Finset.mem_univ _) ?_ ?_
            · intro x hx y hy hxy
              simp only [rowFibre, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
              exact hγ₀.1 (Prod.ext (hx.trans hy.symm) hxy)
            · intro c _
              obtain ⟨st, hst⟩ := hγ₀.2 (r, c)
              refine ⟨st, ?_, congr_arg Prod.snd hst⟩
              simp only [rowFibre, Finset.mem_filter, Finset.mem_univ, true_and]
              exact congr_arg Prod.fst hst
        _ = q := by simp [ZMod.card]
    have hinj : Set.InjOn (fun st : ZMod m × ZMod q => (st.2, g₂ st))
        (rowFibre g₁ α r : Set (ZMod m × ZMod q)) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, rowFibre, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      dsimp only at hxy
      have h1 : x.2 = y.2 := congr_arg Prod.fst hxy
      have h2 : g₂ x = g₂ y := congr_arg Prod.snd hxy
      exact hγ₀.1 (Prod.ext (hx.trans hy.symm) (by dsimp only; rw [h1, h2]))
    have hset : (rowSet g₁ g₂ α r).card = q := by
      rw [rowSet, Finset.card_image_of_injOn hinj, hcard]
    exact ⟨hcard, hinj, hset⟩
  have hpart2 : ∀ (r : ZMod m) (γ : (ZMod q)ˣ),
      γ ∉ missingRow g₁ g₂ α → some (-(γ : ZMod q)) ∉ determinedDirs (rowSet g₁ g₂ α r) := by
    intro r γ hγ hmem
    rw [mem_missingRow, mem_MissingUnits, not_not] at hγ
    rw [mem_determinedDirs] at hmem
    obtain ⟨a, ha, b, hb, hab, hslope⟩ := hmem
    rw [rowSet, Finset.mem_image] at ha hb
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    simp only [rowFibre, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have h2 : g₂ x + (γ : ZMod q) * x.2 = g₂ y + (γ : ZMod q) * y.2 := by
      linear_combination hslope
    have hxy : x = y := hγ.1 (Prod.ext (hx.trans hy.symm) h2)
    exact hab (by rw [hxy])
  have hpart3 : ∀ r : ZMod m,
    (determinedDirs (rowSet g₁ g₂ α r)).card ≤ (missingRow g₁ g₂ α).card + 2 := by
    intro r
    classical
    let goodCols : Finset (ZMod q)ˣ := Finset.univ \ missingRow g₁ g₂ α
    let avoided : Finset (Option (ZMod q)) :=
      goodCols.image (fun γ : (ZMod q)ˣ => some (-(γ : ZMod q)))
    have hinj_av : Function.Injective (fun γ : (ZMod q)ˣ => some (-(γ : ZMod q))) := by
      intro u v h
      injection h with h'
      exact Units.ext (neg_inj.mp h')
    have hav_card : avoided.card = (q - 1) - (missingRow g₁ g₂ α).card := by
      rw [Finset.card_image_of_injective _ hinj_av,
        Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, card_units_zmod, totient_prime hq.out]
    have hdisj : Disjoint (determinedDirs (rowSet g₁ g₂ α r)) avoided := by
      rw [Finset.disjoint_left]
      intro δ hδ hav
      rw [Finset.mem_image] at hav
      obtain ⟨γ, hγ, rfl⟩ := hav
      rw [Finset.mem_sdiff] at hγ
      exact hpart2 r γ hγ.2 hδ
    have hunion_le : (determinedDirs (rowSet g₁ g₂ α r) ∪ avoided).card ≤ q + 1 := by
      calc (determinedDirs (rowSet g₁ g₂ α r) ∪ avoided).card
          ≤ (Finset.univ : Finset (Option (ZMod q))).card := Finset.card_le_univ _
        _ = q + 1 := by rw [Finset.card_univ, Fintype.card_option, ZMod.card]
    rw [Finset.card_union_of_disjoint hdisj, hav_card] at hunion_le
    have hle_q : (missingRow g₁ g₂ α).card ≤ q - 1 := by
      calc (missingRow g₁ g₂ α).card ≤ (Finset.univ : Finset (ZMod q)ˣ).card :=
        Finset.card_le_univ _
        _ = q - 1 := by rw [Finset.card_univ, card_units_zmod, totient_prime hq.out]
    have hq2 : 2 ≤ q := hq.out.two_le
    omega
  have hpart4 : ∀ (γ : (ZMod q)ˣ) (r : ZMod m) (c : ZMod q),
      ((rowFibre g₁ α r) ∩ (colFibre g₂ γ c)).card =
        ((rowSet g₁ g₂ α r).filter (fun tz => tz.2 + (γ : ZMod q) * tz.1 = c)).card := by
    intro γ r c
    have hinj := (hpart1 r).2.1
    refine Finset.card_bij (fun st _ => (st.2, g₂ st)) ?_ ?_ ?_
    · intro st hst
      simp only [Finset.mem_inter, rowFibre, colFibre, Finset.mem_filter, Finset.mem_univ,
        true_and] at hst
      simp only [Finset.mem_filter, rowSet, Finset.mem_image]
      exact ⟨⟨st, by simp [rowFibre, hst.1], rfl⟩, hst.2⟩
    · intro x hx y hy hxy
      exact hinj (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1 hxy
    · intro tz htz
      simp only [Finset.mem_filter, rowSet, Finset.mem_image] at htz
      obtain ⟨⟨st, hst, rfl⟩, hc⟩ := htz
      refine ⟨st, ?_, rfl⟩
      simp only [Finset.mem_inter, colFibre, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hst, hc⟩
  have hpart5 : ∀ γ : (ZMod q)ˣ, γ ∈ missingRow g₁ g₂ α →
      ∃ r : ZMod m, ¬ Set.InjOn (fun tz : ZMod q × ZMod q => tz.2 + (γ : ZMod q) * tz.1)
        (rowSet g₁ g₂ α r : Set (ZMod q × ZMod q)) := by
    intro γ hγ
    by_contra hall
    push Not at hall
    rw [mem_missingRow, mem_MissingUnits] at hγ
    apply hγ
    rw [← Finite.injective_iff_bijective]
    intro x y hxy
    have h1 : g₁ x + (α : ZMod m) * x.1 = g₁ y + (α : ZMod m) * y.1 := congr_arg Prod.fst hxy
    have h2 : g₂ x + (γ : ZMod q) * x.2 = g₂ y + (γ : ZMod q) * y.2 := congr_arg Prod.snd hxy
    set r := g₁ x + (α : ZMod m) * x.1
    have hx : x ∈ rowFibre g₁ α r := by simp [rowFibre, r]
    have hy : y ∈ rowFibre g₁ α r := by simp [rowFibre, r, h1]
    have hEq := hall r (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy)) h2
    exact (hpart1 r).2.1 hx hy hEq
  exact ⟨hpart1, hpart2, hpart3, hpart4, hpart5⟩

/-- Corollary of Lemma 4.1(3) + Theorem 3.2 (Rédei): if `2 * |M_α| < q - 1` (`q ≥ 3` prime),
    every row set `S_{α, r}` is collinear, and for every `γ ∈ M_α`, some full `q`-fibre
    `Φ_{α, r₀}` lies inside a single column fibre `Ψ_{γ, c₀}`. -/
lemma row_collinear_of_small {m q : ℕ} [NeZero m] [hq : Fact q.Prime] (hq3 : 3 ≤ q)
    (g₁ : ZMod m × ZMod q → ZMod m) (g₂ : ZMod m × ZMod q → ZMod q)
    (α : (ZMod m)ˣ) (hsmall : 2 * (missingRow g₁ g₂ α).card < q - 1) :
    haveI : NeZero q := ⟨hq.out.ne_zero⟩
    (∀ r : ZMod m, IsCollinear (rowSet g₁ g₂ α r)) ∧
    (∀ γ ∈ missingRow g₁ g₂ α, ∃ (r₀ : ZMod m) (c₀ : ZMod q),
      rowFibre g₁ α r₀ ⊆ colFibre g₂ γ c₀) := by
  have : NeZero q := ⟨hq.out.ne_zero⟩
  have hlt : (missingRow g₁ g₂ α).card < (Finset.univ : Finset (ZMod q)ˣ).card := by
    rw [Finset.card_univ, card_units_zmod, totient_prime hq.out]; omega
  obtain ⟨γ₀, _, hγ₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨h1, _, h3, _, h5⟩ := row_projection g₁ g₂ α ⟨γ₀, hγ₀⟩
  have hcol : ∀ r : ZMod m, IsCollinear (rowSet g₁ g₂ α r) := by
    intro r
    by_contra hnc
    have hred := redei_direction_theorem hq.out hq3 (rowSet g₁ g₂ α r) (h1 r).2.2 hnc
    have hbd := h3 r
    omega
  refine ⟨hcol, ?_⟩
  intro γ hγ
  obtain ⟨r₀, hninj⟩ := h5 γ hγ
  obtain ⟨c₀, hc₀⟩ := collinear_const_of_not_injOn (h1 r₀).2.2 (hcol r₀) (γ : ZMod q) hninj
  refine ⟨r₀, c₀, ?_⟩
  intro st hst
  simp only [colFibre, Finset.mem_filter, Finset.mem_univ, true_and]
  exact hc₀ (st.2, g₂ st) (Finset.mem_image_of_mem _ hst)

/-! ## Lemma 4.2: General Small-Row Lemma over `ZMod (p₁ * p₂)²` & Corollary 4.2a -/

/-- Lemma 4.2 (General Small-Row Lemma over `ZMod (p₁ * p₂)²`):
    Let `3 ≤ p₁ < p₂` be odd primes and `P ⊆ ZMod (p₁ * p₂)²` a `(p₁ * p₂)`-point set.
    If `a₁ ∈ (ZMod p₁)ˣ` has `1 ≤ |K_{a₁}|` and `2 * |K_{a₁}| < p₂ - 1`, then for every
    `a₂ ∈ K_{a₁}`:
    (1) `F_{(a₁, a₂)}` has a fibre on `P` of size **exactly `p₂`**; and
    (2) `(b₁, a₂) ∉ GoodUnitsOfSet P` for ALL `b₁ ∈ (ZMod p₁)ˣ`. -/
lemma small_row_lemma {p₁ p₂ : ℕ} [NeZero p₁] [NeZero p₂] [NeZero (p₁ * p₂)]
    (_hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₁3 : 3 ≤ p₁) (hlt : p₁ < p₂)
    (hcop : p₁.Coprime p₂)
    (P : Finset (ZMod (p₁ * p₂) × ZMod (p₁ * p₂))) (hPcard : P.card = p₁ * p₂)
    (a₁ : (ZMod p₁)ˣ)
    (hK1 : 1 ≤
      (Finset.univ.filter (fun a₂ : (ZMod p₂)ˣ =>
      (unitsCRT hcop).symm (a₁, a₂) ∉ GoodUnitsOfSet P)).card)
    (hKsmall : 2 *
      (Finset.univ.filter (fun a₂ : (ZMod p₂)ˣ =>
      (unitsCRT hcop).symm (a₁, a₂) ∉ GoodUnitsOfSet P)).card < p₂ - 1) :
    ∀ a₂ ∈ Finset.univ.filter (fun a₂ : (ZMod p₂)ˣ =>
      (unitsCRT hcop).symm (a₁, a₂) ∉ GoodUnitsOfSet P),
      (∃ r : ZMod (p₁ * p₂),
        (P.filter (fun xy =>
          xy.2 + (((unitsCRT hcop).symm (a₁, a₂) : (ZMod (p₁ * p₂))ˣ) : ZMod (p₁ * p₂)) * xy.1 =
            r)).card = p₂) ∧
      (∀ b₁ : (ZMod p₁)ˣ, (unitsCRT hcop).symm (b₁, a₂) ∉ GoodUnitsOfSet P) := by
  have : Fact p₂.Prime := ⟨hp₂⟩
  let e := ZMod.chineseRemainder hcop
  set K : Finset (ZMod p₂)ˣ :=
    Finset.univ.filter (fun a₂ : (ZMod p₂)ˣ => (unitsCRT hcop).symm (a₁, a₂) ∉ GoodUnitsOfSet P)
  intro a₂ ha₂
  -- Pick a good a₂* ∉ K
  have hKlt : K.card < (Finset.univ : Finset (ZMod p₂)ˣ).card := by
    rw [Finset.card_univ, card_units_zmod, totient_prime hp₂]; omega
  obtain ⟨a₂s, _, ha₂s⟩ := Finset.exists_mem_notMem_of_card_lt_card hKlt
  have ha₂s_good : (unitsCRT hcop).symm (a₁, a₂s) ∈ GoodUnitsOfSet P := by
    by_contra h
    exact ha₂s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  rw [mem_GoodUnitsOfSet] at ha₂s_good
  -- Express xy ↦ xy.2 + (a₁, b₂) * xy.1 in CRT coordinates
  have hcrt_eval : ∀ (b₁ : (ZMod p₁)ˣ) (b₂ : (ZMod p₂)ˣ) (xy : ZMod (p₁ * p₂) × ZMod (p₁ * p₂)),
      e (xy.2 + (((unitsCRT hcop).symm (b₁, b₂) : (ZMod (p₁ * p₂))ˣ) : ZMod (p₁ * p₂)) * xy.1) =
        ((e xy.2).1 + (b₁ : ZMod p₁) * (e xy.1).1, (e xy.2).2 + (b₂ : ZMod p₂) * (e xy.1).2) := by
    intro b₁ b₂ xy
    rw [map_add, map_mul, crt_unitsCRT_symm_val]
    rfl
  -- Bijectivity of good map (a₁, a₂*) on P
  have hgood_img : P.image (fun xy =>
      ((e xy.2).1 + (a₁ : ZMod p₁) * (e xy.1).1, (e xy.2).2 + (a₂s : ZMod p₂) * (e xy.1).2)) =
      Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    have hinj : Set.InjOn (fun xy : ZMod (p₁ * p₂) × ZMod (p₁ * p₂) =>
        ((e xy.2).1 + (a₁ : ZMod p₁) * (e xy.1).1, (e xy.2).2 + (a₂s : ZMod p₂) * (e xy.1).2))
        (P : Set _) := by
      intro x hx y hy hxy
      apply ha₂s_good hx hy
      apply e.injective
      rw [hcrt_eval, hcrt_eval]
      exact hxy
    rw [Finset.card_image_of_injOn hinj, hPcard, Finset.card_univ, Fintype.card_prod,
      ZMod.card, ZMod.card]
  -- Define fibres Q_u and projections Qbar_u ⊆ (ZMod p₂)²
  let Q : ZMod p₁ → Finset (ZMod (p₁ * p₂) × ZMod (p₁ * p₂)) :=
    fun u => P.filter (fun xy => (e xy.2).1 + (a₁ : ZMod p₁) * (e xy.1).1 = u)
  let proj₂ : ZMod (p₁ * p₂) × ZMod (p₁ * p₂) → ZMod p₂ × ZMod p₂ :=
    fun xy => ((e xy.1).2, (e xy.2).2)
  let Qbar : ZMod p₁ → Finset (ZMod p₂ × ZMod p₂) := fun u => (Q u).image proj₂
  have hQ_props : ∀ u : ZMod p₁,
      (Q u).card = p₂ ∧ Set.InjOn proj₂ (Q u : Set _) ∧ (Qbar u).card = p₂ := by
    intro u
    have hcard : (Q u).card = p₂ := by
      calc (Q u).card = (Finset.univ : Finset (ZMod p₂)).card := by
            refine Finset.card_bij (fun xy _ => (e xy.2).2 + (a₂s : ZMod p₂) * (e xy.1).2)
              (fun _ _ => Finset.mem_univ _) ?_ ?_
            · intro x hx y hy hxy
              simp only [Q, Finset.mem_filter] at hx hy
              apply ha₂s_good hx.1 hy.1
              apply e.injective
              rw [hcrt_eval, hcrt_eval]
              exact Prod.ext (hx.2.trans hy.2.symm) hxy
            · intro v _
              have hmem : (u, v) ∈ P.image (fun xy =>
                  ((e xy.2).1 + (a₁ : ZMod p₁) * (e xy.1).1,
                    (e xy.2).2 + (a₂s : ZMod p₂) * (e xy.1).2)) := by
                rw [hgood_img]; exact Finset.mem_univ _
              rw [Finset.mem_image] at hmem
              obtain ⟨xy, hxy, heq⟩ := hmem
              refine ⟨xy, ?_, congr_arg Prod.snd heq⟩
              exact Finset.mem_filter.mpr ⟨hxy, congr_arg Prod.fst heq⟩
        _ = p₂ := by simp [ZMod.card]
    have hinj : Set.InjOn proj₂ (Q u : Set _) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Q, Finset.mem_filter] at hx hy
      dsimp only [proj₂] at hxy
      apply ha₂s_good hx.1 hy.1
      apply e.injective
      rw [hcrt_eval, hcrt_eval]
      have h1 : (e x.1).2 = (e y.1).2 := (Prod.mk.inj hxy).1
      have h2 : (e x.2).2 = (e y.2).2 := (Prod.mk.inj hxy).2
      exact Prod.ext (hx.2.trans hy.2.symm) (by rw [h1, h2])
    exact ⟨hcard, hinj, by rw [Finset.card_image_of_injOn hinj, hcard]⟩
  -- Every Qbar u avoids all -(b₂) for b₂ ∉ K, hence is collinear by Rédei over F_{p₂}
  have hQbar_col : ∀ u : ZMod p₁, IsCollinear (Qbar u) := by
    intro u
    have hav : ∀ b₂ : (ZMod p₂)ˣ, b₂ ∉ K → some (-(b₂ : ZMod p₂)) ∉ determinedDirs (Qbar u) := by
      intro b₂ hb₂ hmem
      have hgood_b : (unitsCRT hcop).symm (a₁, b₂) ∈ GoodUnitsOfSet P := by
        by_contra h; exact hb₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [mem_GoodUnitsOfSet] at hgood_b
      rw [mem_determinedDirs] at hmem
      obtain ⟨a, ha, b, hb, hab, hslope⟩ := hmem
      rw [Finset.mem_image] at ha hb
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      simp only [Q, Finset.mem_filter] at hx hy
      have h2 : (e x.2).2 + (b₂ : ZMod p₂) * (e x.1).2 = (e y.2).2 + (b₂ : ZMod p₂) * (e y.1).2 :=
        by
        dsimp [proj₂] at hslope; linear_combination hslope
      have hxy : x = y := by
        apply hgood_b hx.1 hy.1
        apply e.injective
        rw [hcrt_eval, hcrt_eval]
        exact Prod.ext (hx.2.trans hy.2.symm) h2
      exact hab (by rw [hxy])
    classical
    let good2 : Finset (ZMod p₂)ˣ := Finset.univ \ K
    let avoided : Finset (Option (ZMod p₂)) :=
      good2.image (fun b : (ZMod p₂)ˣ => some (-(b : ZMod p₂)))
    have hinj_av : Function.Injective (fun b : (ZMod p₂)ˣ => some (-(b : ZMod p₂))) := by
      intro x y h; injection h with h'; exact Units.ext (neg_inj.mp h')
    have hav_card : avoided.card = (p₂ - 1) - K.card := by
      rw [Finset.card_image_of_injective _ hinj_av,
        Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, card_units_zmod, totient_prime hp₂]
    have hdisj : Disjoint (determinedDirs (Qbar u)) avoided := by
      rw [Finset.disjoint_left]
      intro δ hδ hmem
      rw [Finset.mem_image] at hmem
      obtain ⟨b, hb, rfl⟩ := hmem
      exact hav b (Finset.mem_sdiff.mp hb).2 hδ
    have hdir_le : (determinedDirs (Qbar u)).card ≤ K.card + 2 := by
      have hunion : (determinedDirs (Qbar u) ∪ avoided).card ≤ p₂ + 1 := by
        calc (determinedDirs (Qbar u) ∪ avoided).card
            ≤ (Finset.univ : Finset (Option (ZMod p₂))).card := Finset.card_le_univ _
          _ = p₂ + 1 := by rw [Finset.card_univ, Fintype.card_option, ZMod.card]
      rw [Finset.card_union_of_disjoint hdisj, hav_card] at hunion
      have hKle : K.card ≤ p₂ - 1 := by
        calc K.card ≤ (Finset.univ : Finset (ZMod p₂)ˣ).card := Finset.card_le_univ _
          _ = p₂ - 1 := by rw [Finset.card_univ, card_units_zmod, totient_prime hp₂]
      omega
    by_contra hnc
    have hred := redei_direction_theorem hp₂ (by omega) (Qbar u) (hQ_props u).2.2 hnc
    omega
  -- Since a₂ ∈ K, (a₁, a₂) is NOT injective on P, so it fails on some Q u₀
  have hninj_u : ∃ u₀ : ZMod p₁,
      ¬ Set.InjOn (fun tz : ZMod p₂ × ZMod p₂ => tz.2 + (a₂ : ZMod p₂) * tz.1) (Qbar u₀ : Set _) :=
        by
    by_contra hall
    push Not at hall
    have ha₂_not : (unitsCRT hcop).symm (a₁, a₂) ∉ GoodUnitsOfSet P := (Finset.mem_filter.mp ha₂).2
    apply ha₂_not
    rw [mem_GoodUnitsOfSet]
    intro x hx y hy hxy
    have hcrt := congr_arg e hxy
    rw [hcrt_eval, hcrt_eval] at hcrt
    have h1 := congr_arg Prod.fst hcrt
    have h2 := congr_arg Prod.snd hcrt
    set u := (e x.2).1 + (a₁ : ZMod p₁) * (e x.1).1
    have hxQ : x ∈ Q u := Finset.mem_filter.mpr ⟨hx, rfl⟩
    have hyQ : y ∈ Q u := Finset.mem_filter.mpr ⟨hy, h1.symm⟩
    have hp2eq := hall u (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hxQ))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hyQ)) h2
    exact (hQ_props u).2.1 hxQ hyQ hp2eq
  obtain ⟨u₀, hninj₀⟩ := hninj_u
  obtain ⟨c₀, hc₀⟩ :=
    collinear_const_of_not_injOn (hQ_props u₀).2.2 (hQbar_col u₀) (a₂ : ZMod p₂) hninj₀
  constructor
  · -- Part (1): fibre at e.symm (u₀, c₀) equals Q u₀, so card = p₂
    refine ⟨e.symm (u₀, c₀), ?_⟩
    have heq : P.filter (fun xy =>
        xy.2 + (((unitsCRT hcop).symm (a₁, a₂) : (ZMod (p₁ * p₂))ˣ) : ZMod (p₁ * p₂)) * xy.1 =
          e.symm (u₀, c₀)) = Q u₀ := by
      ext xy
      simp only [Q, Finset.mem_filter]
      constructor
      · rintro ⟨hxy, heval⟩
        have hc := congr_arg e heval
        rw [hcrt_eval, e.apply_symm_apply] at hc
        exact ⟨hxy, congr_arg Prod.fst hc⟩
      · rintro ⟨hxy, hu⟩
        refine ⟨hxy, e.injective ?_⟩
        rw [hcrt_eval, e.apply_symm_apply]
        have hc2 := hc₀ (proj₂ xy) (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hxy, hu⟩))
        exact Prod.ext hu hc2
    rw [heq, (hQ_props u₀).1]
  · -- Part (2): for every b₁, pigeonhole on Q u₀ (card p₂ > p₁) gives collision
    intro b₁ hgood_b
    rw [mem_GoodUnitsOfSet] at hgood_b
    have hlt_card : (Finset.univ : Finset (ZMod p₁)).card < (Q u₀).card := by
      rw [Finset.card_univ, ZMod.card, (hQ_props u₀).1]; exact hlt
    obtain ⟨x, hx, y, hy, hne, h1eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt_card
      (f := fun xy => (e xy.2).1 + (b₁ : ZMod p₁) * (e xy.1).1) (fun _ _ =>
        Finset.mem_coe.mpr (Finset.mem_univ _))
    have h2x := hc₀ (proj₂ x) (Finset.mem_image_of_mem _ hx)
    have h2y := hc₀ (proj₂ y) (Finset.mem_image_of_mem _ hy)
    have hxy : x = y := by
      apply hgood_b (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
      apply e.injective
      rw [hcrt_eval, hcrt_eval]
      exact Prod.ext h1eq (h2x.trans h2y.symm)
    exact hne hxy

/-- Helper: every element of `ZMod 3` is `0`, `1`, or `2`, and no unit equals its negation. -/
lemma zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

lemma zmod3_unit_ne_neg (u : (ZMod 3)ˣ) : u ≠ -u := by
  intro h
  have hv : (u : ZMod 3) = -(u : ZMod 3) := congr_arg Units.val h
  rcases zmod3_cases (u : ZMod 3) with h0 | h1 | h2
  · exact u.ne_zero h0
  · rw [h1] at hv; exact (by decide : (1 : ZMod 3) ≠ -1) hv
  · rw [h2] at hv; exact (by decide : (2 : ZMod 3) ≠ -2) hv

/-- Corollary 4.2a(1): Any non-extremal `(3 * p)`-point set `P ⊆ (ZMod (3 * p))²` (`p ≥ 5` prime)
    misses at least 2 units. -/
lemma z3p_card_missing_ge_two {p : ℕ} [NeZero (3 * p)] (hp : p.Prime) (hp5 : 5 ≤ p)
    (P : Finset (ZMod (3 * p) × ZMod (3 * p))) (hPcard : P.card = 3 * p)
    (hnot : GoodUnitsOfSet P ≠ Finset.univ) :
    2 ≤ (Finset.univ \ GoodUnitsOfSet P).card := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h3p : Nat.Prime 3 := by decide
  have hcop : Nat.Coprime 3 p := (Nat.coprime_primes h3p hp).mpr (by omega)
  have hnonempty : (Finset.univ \ GoodUnitsOfSet P).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    apply hnot
    exact Finset.eq_univ_of_forall (fun α => by
      by_contra h
      have : α ∈ Finset.univ \ GoodUnitsOfSet P := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩
      rw [hemp] at this
      exact Finset.notMem_empty _ this)
  obtain ⟨α, hα⟩ := hnonempty
  have hα_not : α ∉ GoodUnitsOfSet P := (Finset.mem_sdiff.mp hα).2
  set a₁ := (unitsCRT hcop α).1
  set a₂ := (unitsCRT hcop α).2
  let K : Finset (ZMod p)ˣ :=
    Finset.univ.filter (fun b₂ : (ZMod p)ˣ => (unitsCRT hcop).symm (a₁, b₂) ∉ GoodUnitsOfSet P)
  have ha₂K : a₂ ∈ K := by
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [a₁, a₂] using hα_not
  by_cases hK2 : 2 ≤ K.card
  · have hsub :
      K.image (fun b₂ => (unitsCRT hcop).symm (a₁, b₂)) ⊆ Finset.univ \ GoodUnitsOfSet P := by
      intro β hβ
      rw [Finset.mem_image] at hβ
      obtain ⟨b₂, hb₂, rfl⟩ := hβ
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb₂).2⟩
    have hinj : Function.Injective (fun b₂ : (ZMod p)ˣ => (unitsCRT hcop).symm (a₁, b₂)) := by
      intro x y h
      have := (unitsCRT hcop).symm.injective h
      exact congr_arg Prod.snd this
    calc 2 ≤ K.card := hK2
      _ = (K.image (fun b₂ => (unitsCRT hcop).symm (a₁, b₂))).card :=
        (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (Finset.univ \ GoodUnitsOfSet P).card := Finset.card_le_card hsub
  · have hK1 : K.card = 1 := by
      have hpos : 1 ≤ K.card := Finset.card_pos.mpr ⟨a₂, ha₂K⟩
      omega
    have hsr := small_row_lemma h3p hp (le_refl 3) (by omega : 3 < p) hcop P hPcard a₁
      (by change 1 ≤ K.card; omega) (by change 2 * K.card < p - 1; omega) a₂ ha₂K
    set β := (unitsCRT hcop).symm (-a₁, a₂)
    have hβ_not : β ∉ GoodUnitsOfSet P := hsr.2 (-a₁)
    have hne : α ≠ β := by
      intro heq
      have h1 : a₁ = -a₁ := by
        have := congr_arg (fun u => (unitsCRT hcop u).1) heq
        simpa [a₁, β] using this
      exact zmod3_unit_ne_neg a₁ h1
    have hsub : ({α, β} : Finset (ZMod (3 * p))ˣ) ⊆ Finset.univ \ GoodUnitsOfSet P := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact hα
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hβ_not⟩
    calc 2 = ({α, β} : Finset _).card := (Finset.card_pair hne).symm
      _ ≤ (Finset.univ \ GoodUnitsOfSet P).card := Finset.card_le_card hsub

/-- Corollary 4.2a(2): If a `(3 * p)`-point set `P ⊆ (ZMod (3 * p))²` (`p ≥ 5` prime) misses
    EXACTLY `{α₁, α₂}` (`α₁ ≠ α₂`), then:
    (a) `α₁` and `α₂` share a CRT coordinate (Orbit 3 is impossible); and
    (b) if `(unitsCRT hcop α₁).2 = (unitsCRT hcop α₂).2` (Orbit 2), then `F_{α₁}` has a fibre
        on `P` of size **exactly `p`**. -/
lemma z3p_two_missing_structure {p : ℕ} [NeZero (3 * p)] (hp : p.Prime) (hp5 : 5 ≤ p)
    (hcop : Nat.Coprime 3 p)
    (P : Finset (ZMod (3 * p) × ZMod (3 * p))) (hPcard : P.card = 3 * p)
    {α₁ α₂ : (ZMod (3 * p))ˣ} (hne : α₁ ≠ α₂)
    (hmiss : Finset.univ \ GoodUnitsOfSet P = {α₁, α₂}) :
    ((unitsCRT hcop α₁).1 = (unitsCRT hcop α₂).1 ∨ (unitsCRT hcop α₁).2 = (unitsCRT hcop α₂).2) ∧
    ((unitsCRT hcop α₁).2 = (unitsCRT hcop α₂).2 →
      ∃ r : ZMod (3 * p), (P.filter (fun xy => xy.2 + (α₁ : ZMod (3 * p)) * xy.1 = r)).card = p) :=
        by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h3p : Nat.Prime 3 := by decide
  set a₁₃ := (unitsCRT hcop α₁).1
  set a₁ₚ := (unitsCRT hcop α₁).2
  set a₂₃ := (unitsCRT hcop α₂).1
  set a₂ₚ := (unitsCRT hcop α₂).2
  have hnot_mem_iff : ∀ β : (ZMod (3 * p))ˣ, β ∉ GoodUnitsOfSet P ↔ β = α₁ ∨ β = α₂ := by
    intro β
    have h : β ∈ Finset.univ \ GoodUnitsOfSet P ↔ β ∈ ({α₁, α₂} : Finset _) := by rw [hmiss]
    simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] using h
  have hK_eq_of_ne : a₁₃ ≠ a₂₃ →
      Finset.univ.filter (fun b₂ : (ZMod p)ˣ =>
        (unitsCRT hcop).symm (a₁₃, b₂) ∉ GoodUnitsOfSet P) = {a₁ₚ} := by
    intro hne3
    ext b₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hnot_mem_iff]
    constructor
    · rintro (h | h)
      · have := congr_arg (fun u => (unitsCRT hcop u).2) h
        simpa [a₁ₚ] using this
      · exfalso
        have := congr_arg (fun u => (unitsCRT hcop u).1) h
        exact hne3 (by simpa using this)
    · rintro rfl
      left
      simp [a₁₃, a₁ₚ]
  constructor
  · by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hne3, hnep⟩
    have hK := hK_eq_of_ne hne3
    have hsr := small_row_lemma h3p hp (le_refl 3) (by omega : 3 < p) hcop P hPcard a₁₃
      (by rw [hK]; simp) (by rw [hK]; simp; omega) a₁ₚ (by rw [hK]; simp)
    have hβ_not := hsr.2 a₂₃
    rw [hnot_mem_iff] at hβ_not
    rcases hβ_not with h | h
    · have := congr_arg (fun u => (unitsCRT hcop u).1) h
      simp at this
      exact hne3 this.symm
    · have := congr_arg (fun u => (unitsCRT hcop u).2) h
      exact hnep (by simpa using this)
  · intro hp_eq
    have hne3 : a₁₃ ≠ a₂₃ := by
      intro h3
      apply hne
      apply (unitsCRT hcop).injective
      exact Prod.ext h3 hp_eq
    have hK := hK_eq_of_ne hne3
    have hsr := small_row_lemma h3p hp (le_refl 3) (by omega : 3 < p) hcop P hPcard a₁₃
      (by rw [hK]; simp) (by rw [hK]; simp; omega) a₁ₚ (by rw [hK]; simp)
    obtain ⟨r, hr⟩ := hsr.1
    refine ⟨r, ?_⟩
    have heqα : (unitsCRT hcop).symm (a₁₃, a₁ₚ) = α₁ := by simp [a₁₃, a₁ₚ]
    simpa [heqα] using hr

/-! ## Lemma 4.3: Cross-Pigeonhole, Case A Elimination, and Reduction to Case B -/

/-- Sublemma 4.3a (Cross-Pigeonhole): If `2 * |M_{α₀}| < q - 1` and `γ₀ ∈ M_{α₀}`,
    then the entire `p`-element CRT cross through `α₀` lies in `M^{γ₀}`. -/
lemma cross_pigeonhole_3pq {p q : ℕ} [NeZero (3 * p)] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p) (hlt : p < q)
    (hcop3p : Nat.Coprime 3 p)
    (g₁ : ZMod (3 * p) × ZMod q → ZMod (3 * p)) (g₂ : ZMod (3 * p) × ZMod q → ZMod q)
    (α₀ : (ZMod (3 * p))ˣ) (γ₀ : (ZMod q)ˣ)
    (hmem : γ₀ ∈ missingRow g₁ g₂ α₀)
    (hsmall : 2 * (missingRow g₁ g₂ α₀).card < q - 1) :
    (∀ b₃ : (ZMod 3)ˣ, (unitsCRT hcop3p).symm (b₃, (unitsCRT hcop3p α₀).2) ∈ missingCol g₁ g₂ γ₀) ∧
    (∀ bₚ : (ZMod p)ˣ, (unitsCRT hcop3p).symm ((unitsCRT hcop3p α₀).1, bₚ) ∈ missingCol g₁ g₂ γ₀) ∧
    p ≤ (missingCol g₁ g₂ γ₀).card := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact q.Prime := ⟨hq⟩
  let e3p := ZMod.chineseRemainder hcop3p
  have hlt_row : (missingRow g₁ g₂ α₀).card < (Finset.univ : Finset (ZMod q)ˣ).card := by
    rw [Finset.card_univ, card_units_zmod, totient_prime hq]; omega
  obtain ⟨γs, _, hγs⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_row
  have hrow_card := ((row_projection g₁ g₂ α₀ ⟨γs, hγs⟩).1)
  obtain ⟨_, hsub_ex⟩ := row_collinear_of_small (by omega : 3 ≤ q) g₁ g₂ α₀ hsmall
  obtain ⟨r₀, c₀, hsub⟩ := hsub_ex γ₀ hmem
  set a₃ := (unitsCRT hcop3p α₀).1
  set aₚ := (unitsCRT hcop3p α₀).2
  have hcrt_eval : ∀ (b₃ : (ZMod 3)ˣ) (bₚ : (ZMod p)ˣ) (st : ZMod (3 * p) × ZMod q),
      e3p (g₁ st + (((unitsCRT hcop3p).symm (b₃, bₚ) : (ZMod (3 * p))ˣ) : ZMod (3 * p)) * st.1) =
        ((e3p (g₁ st)).1 + (b₃ : ZMod 3) * (e3p st.1).1,
         (e3p (g₁ st)).2 + (bₚ : ZMod p) * (e3p st.1).2) := by
    intro b₃ bₚ st
    rw [map_add, map_mul, crt_unitsCRT_symm_val]
    rfl
  have hα₀_eq : (unitsCRT hcop3p).symm (a₃, aₚ) = α₀ := by simp [a₃, aₚ]
  have hpart1 : ∀ b₃ : (ZMod 3)ˣ, (unitsCRT hcop3p).symm (b₃, aₚ) ∈ missingCol g₁ g₂ γ₀ := by
    intro b₃
    rw [mem_missingCol, mem_MissingUnits]
    intro hbij
    have hlt3 : (Finset.univ : Finset (ZMod 3)).card < (rowFibre g₁ α₀ r₀).card := by
      rw [Finset.card_univ, ZMod.card, (hrow_card r₀).1]; omega
    obtain ⟨x, hx, y, hy, hne, h1eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt3
      (f := fun st => (e3p (g₁ st)).1 + (b₃ : ZMod 3) * (e3p st.1).1)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    have hxc := (Finset.mem_filter.mp (hsub hx)).2
    have hyc := (Finset.mem_filter.mp (hsub hy)).2
    have hxr := (Finset.mem_filter.mp hx).2
    have hyr := (Finset.mem_filter.mp hy).2
    have h2eq : (e3p (g₁ x)).2 + (aₚ : ZMod p) * (e3p x.1).2 =
        (e3p (g₁ y)).2 + (aₚ : ZMod p) * (e3p y.1).2 := by
      have hx' := congr_arg (fun z => (e3p z).2) hxr
      have hy' := congr_arg (fun z => (e3p z).2) hyr
      rw [← hα₀_eq, hcrt_eval] at hx' hy'
      exact hx'.trans hy'.symm
    have hF : g₁ x + (((unitsCRT hcop3p).symm (b₃, aₚ) : (ZMod (3 * p))ˣ) : ZMod (3 * p)) * x.1 =
        g₁ y + (((unitsCRT hcop3p).symm (b₃, aₚ) : (ZMod (3 * p))ˣ) : ZMod (3 * p)) * y.1 := by
      apply e3p.injective
      rw [hcrt_eval, hcrt_eval]
      exact Prod.ext h1eq h2eq
    exact hne (hbij.1 (Prod.ext hF (hxc.trans hyc.symm)))
  have hpart2 : ∀ bₚ : (ZMod p)ˣ, (unitsCRT hcop3p).symm (a₃, bₚ) ∈ missingCol g₁ g₂ γ₀ := by
    intro bₚ
    rw [mem_missingCol, mem_MissingUnits]
    intro hbij
    have hltp : (Finset.univ : Finset (ZMod p)).card < (rowFibre g₁ α₀ r₀).card := by
      rw [Finset.card_univ, ZMod.card, (hrow_card r₀).1]; exact hlt
    obtain ⟨x, hx, y, hy, hne, h2eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hltp
      (f := fun st => (e3p (g₁ st)).2 + (bₚ : ZMod p) * (e3p st.1).2)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    have hxc := (Finset.mem_filter.mp (hsub hx)).2
    have hyc := (Finset.mem_filter.mp (hsub hy)).2
    have hxr := (Finset.mem_filter.mp hx).2
    have hyr := (Finset.mem_filter.mp hy).2
    have h1eq : (e3p (g₁ x)).1 + (a₃ : ZMod 3) * (e3p x.1).1 =
        (e3p (g₁ y)).1 + (a₃ : ZMod 3) * (e3p y.1).1 := by
      have hx' := congr_arg (fun z => (e3p z).1) hxr
      have hy' := congr_arg (fun z => (e3p z).1) hyr
      rw [← hα₀_eq, hcrt_eval] at hx' hy'
      exact hx'.trans hy'.symm
    have hF : g₁ x + (((unitsCRT hcop3p).symm (a₃, bₚ) : (ZMod (3 * p))ˣ) : ZMod (3 * p)) * x.1 =
        g₁ y + (((unitsCRT hcop3p).symm (a₃, bₚ) : (ZMod (3 * p))ˣ) : ZMod (3 * p)) * y.1 := by
      apply e3p.injective
      rw [hcrt_eval, hcrt_eval]
      exact Prod.ext h1eq h2eq
    exact hne (hbij.1 (Prod.ext hF (hxc.trans hyc.symm)))
  refine ⟨hpart1, hpart2, ?_⟩
  -- Count the cross: {(a₃, bₚ) | bₚ} (size p-1) plus (-a₃, aₚ) (1 new element) = p
  let rowA : Finset (ZMod (3 * p))ˣ :=
    Finset.univ.image (fun bₚ : (ZMod p)ˣ => (unitsCRT hcop3p).symm (a₃, bₚ))
  set extra : (ZMod (3 * p))ˣ := (unitsCRT hcop3p).symm (-a₃, aₚ)
  have hextra_not : extra ∉ rowA := by
    intro hm
    rw [Finset.mem_image] at hm
    obtain ⟨bₚ, _, hb⟩ := hm
    have h1 : a₃ = -a₃ := by
      have := congr_arg (fun u => (unitsCRT hcop3p u).1) hb
      simpa [extra] using this
    exact zmod3_unit_ne_neg a₃ h1
  have hsub_cross : insert extra rowA ⊆ missingCol g₁ g₂ γ₀ := by
    intro u hu
    rw [Finset.mem_insert] at hu
    rcases hu with rfl | hu
    · exact hpart1 (-a₃)
    · rw [Finset.mem_image] at hu
      obtain ⟨bₚ, _, rfl⟩ := hu
      exact hpart2 bₚ
  have hinj_rowA : Function.Injective (fun bₚ : (ZMod p)ˣ => (unitsCRT hcop3p).symm (a₃, bₚ)) := by
    intro x y h; exact congr_arg Prod.snd ((unitsCRT hcop3p).symm.injective h)
  have hcard_cross : (insert extra rowA).card = p := by
    rw [Finset.card_insert_of_notMem hextra_not, Finset.card_image_of_injective _ hinj_rowA,
      Finset.card_univ, card_units_zmod, totient_prime hp]
    omega
  calc p = (insert extra rowA).card := hcard_cross.symm
    _ ≤ (missingCol g₁ g₂ γ₀).card := Finset.card_le_card hsub_cross


end BhuniaGoodSlopes

end

end Papers.bhunia_good_slopes
