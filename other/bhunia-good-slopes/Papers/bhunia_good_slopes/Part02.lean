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

public import Papers.bhunia_good_slopes.Part01

/-!
# Extremal Permutations and Good-Slope Gap Bounds over Residue Rings: Fibre-Join Classifications
and Infinite Families for n = 3pq (q ≥ 2p − 3) and n = 25q (Part 2)

Part 2 of 12 of the Lean 4 formalization of Hexagon `2612.01054v1`.
-/

namespace Papers.bhunia_good_slopes

@[expose] public section

namespace BhuniaGoodSlopes
open Finset Polynomial

/-- Theorem 1.3(4): Exact `(n / rad n)`-to-1 representation multiplicity of extremal permutations:
    `(n / rad n) * |Ext(n)| = φ(n) * |L_n|`. -/
theorem card_extremal_mul_div_rad {n : ℕ} (hn : 2 ≤ n) :
    haveI : NeZero n := ⟨by omega⟩
    (n / rad n) * (ExtremalPerms n).card = totient n * (Lemma61Set n).card := by
  have : NeZero n := ⟨by omega⟩
  have hn0 : n ≠ 0 := by omega
  have hrad_dvd : rad n ∣ n := rad_dvd n
  have hrad_pos : 0 < rad n := rad_pos hn0
  let mkPerm : (ZMod n)ˣ × { g // g ∈ Lemma61Set n } → Equiv.Perm (ZMod n) :=
    fun p => Equiv.ofBijective (fun x => p.2.val x + (p.1 : ZMod n) * x)
      ((isLemma61_iff_forall_unit_bijective p.2.val).mp (mem_Lemma61Set.mp p.2.property) p.1)
  have hmk_mem : ∀ p, mkPerm p ∈ ExtremalPerms n := by
    intro ⟨a, g, hg⟩
    rw [lemma_6_1_iff hn]
    refine ⟨a, ?_⟩
    convert mem_Lemma61Set.mp hg using 1
    ext x; dsimp [mkPerm]; ring
  have hfibre_card : ∀ f ∈ ExtremalPerms n,
      (Finset.univ.filter (fun p : (ZMod n)ˣ × { g // g ∈ Lemma61Set n } => mkPerm p = f)).card =
        n / rad n := by
    intro f hf
    obtain ⟨a₀, ha₀⟩ := (lemma_6_1_iff hn f).mp hf
    let g₀ : ZMod n → ZMod n := fun x => f x - (a₀ : ZMod n) * x
    have hbij : ∀ (a : (ZMod n)ˣ),
        IsLemma61 n (fun x => f x - (a : ZMod n) * x) ↔
          rad n ∣ ((a₀ : ZMod n) - (a : ZMod n)).val := by
      intro a
      rw [isLemma61_iff_forall_unit_bijective, ← add_units_stabilizer_iff hn]
      have hgs : ∀ u : (ZMod n)ˣ, (u : ZMod n) - (a₀ : ZMod n) ∈ GoodSlopes n f := by
        intro u
        rw [mem_GoodSlopes]
        convert (isLemma61_iff_forall_unit_bijective g₀).mp ha₀ u using 1
        ext x; dsimp [g₀]; ring
      have hgs_iff : ∀ m : ZMod n, m ∈ GoodSlopes n f ↔ IsUnit (m + (a₀ : ZMod n)) := by
        intro m
        constructor
        · intro hm
          let S : Finset (ZMod n) :=
            Finset.univ.image (fun u : (ZMod n)ˣ => (u : ZMod n) - (a₀ : ZMod n))
          have hsub : S ⊆ GoodSlopes n f := by
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨u, _, rfl⟩
            exact hgs u
          have hScard : S.card = totient n := by
            rw [Finset.card_image_of_injective _ (fun u₁ u₂ h => Units.ext (sub_left_inj.mp h)),
              Finset.card_univ, card_units_zmod n]
          have heq : S = GoodSlopes n f :=
            Finset.eq_of_subset_of_card_le hsub (by rw [mem_ExtremalPerms.mp hf, hScard])
          rw [← heq] at hm
          rcases Finset.mem_image.mp hm with ⟨u, _, rfl⟩
          simp [u.isUnit]
        · rintro ⟨u, hu⟩
          have hm : m = (u : ZMod n) - (a₀ : ZMod n) := eq_sub_of_add_eq hu.symm
          rw [hm]; exact hgs u
      constructor
      · intro h u
        have hmem : (u : ZMod n) - (a : ZMod n) ∈ GoodSlopes n f := by
          rw [mem_GoodSlopes]
          convert h u using 1
          ext x; ring
        have hu' := (hgs_iff _).mp hmem
        convert hu' using 1; ring
      · intro h u
        have hmem : (u : ZMod n) - (a : ZMod n) ∈ GoodSlopes n f := by
          rw [hgs_iff]
          convert h u using 1; ring
        convert mem_GoodSlopes.mp hmem using 1
        ext x; ring
    let e : { p : (ZMod n)ˣ × { g // g ∈ Lemma61Set n } // mkPerm p = f } ≃ Fin (n / rad n) :=
      { toFun := fun ⟨⟨a, _⟩, _⟩ =>
          ⟨((a₀ : ZMod n) - (a : ZMod n)).val / rad n, by
            rw [Nat.div_lt_iff_lt_mul hrad_pos, Nat.div_mul_cancel hrad_dvd]
            exact ZMod.val_lt _⟩
        invFun := fun k => by
          let d : ZMod n := ((k.val * rad n : ℕ) : ZMod n)
          have hd_val : d.val = k.val * rad n := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
            calc k.val * rad n < (n / rad n) * rad n := Nat.mul_lt_mul_of_pos_right k.isLt hrad_pos
              _ = n := Nat.div_mul_cancel hrad_dvd
          have hd_dvd : rad n ∣ d.val := by rw [hd_val]; exact dvd_mul_left _ _
          have ha_unit : IsUnit ((a₀ : ZMod n) - d) := by
            have hneg : rad n ∣ (-d).val := by
              rw [← add_units_stabilizer_iff hn] at hd_dvd ⊢
              intro u
              have h1 : IsUnit (-(d + ((-u : (ZMod n)ˣ) : ZMod n))) :=
                (hd_dvd (-u)).neg
              convert h1 using 1
              simp only [Units.val_neg]; ring
            have := ((add_units_stabilizer_iff hn (-d)).mpr hneg) a₀
            simpa [sub_eq_add_neg, add_comm] using this
          let a : (ZMod n)ˣ := ha_unit.unit
          have ha_eq : (a : ZMod n) = (a₀ : ZMod n) - d := ha_unit.unit_spec
          have hsub_eq : (a₀ : ZMod n) - (a : ZMod n) = d := by rw [ha_eq]; ring
          have hg_mem : (fun x => f x - (a : ZMod n) * x) ∈ Lemma61Set n := by
            rw [mem_Lemma61Set, hbij a, hsub_eq]
            exact hd_dvd
          refine ⟨⟨a, ⟨fun x => f x - (a : ZMod n) * x, hg_mem⟩⟩, ?_⟩
          ext x; dsimp [mkPerm]; ring
        left_inv := fun ⟨⟨a, ⟨g, hg⟩⟩, hp⟩ => by
          have hg_eq : g = fun x => f x - (a : ZMod n) * x := by
            ext x
            have hx := congr_fun (congr_arg DFunLike.coe hp) x
            dsimp [mkPerm] at hx
            exact eq_sub_of_add_eq hx
          have hdvd : rad n ∣ ((a₀ : ZMod n) - (a : ZMod n)).val := by
            rw [← hbij a, ← hg_eq]
            exact mem_Lemma61Set.mp hg
          apply Subtype.ext
          apply Prod.ext
          · apply Units.ext
            dsimp
            rw [Nat.div_mul_cancel hdvd, ZMod.natCast_zmod_val]
            ring
          · apply Subtype.ext
            ext x
            dsimp
            rw [Nat.div_mul_cancel hdvd, ZMod.natCast_zmod_val, hg_eq]
            ring
        right_inv := fun k => by
          apply Fin.ext
          dsimp
          have hlt : k.val * rad n < n := by
            calc k.val * rad n < (n / rad n) * rad n := Nat.mul_lt_mul_of_pos_right k.isLt hrad_pos
              _ = n := Nat.div_mul_cancel hrad_dvd
          have hsub : (a₀ : ZMod n) - ((a₀ : ZMod n) - ((k.val * rad n : ℕ) : ZMod n)) =
              ((k.val * rad n : ℕ) : ZMod n) := by ring
          rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel _ hrad_pos] }
    rw [← Fintype.card_coe]
    have e2 : { p : (ZMod n)ˣ × { g // g ∈ Lemma61Set n } //
        p ∈ Finset.univ.filter (fun p => mkPerm p = f) } ≃
        { p : (ZMod n)ˣ × { g // g ∈ Lemma61Set n } // mkPerm p = f } :=
      Equiv.subtypeEquivRight (fun _ => by simp)
    rw [Fintype.card_congr e2, Fintype.card_congr e, Fintype.card_fin]
  have htotal : (ExtremalPerms n).card * (n / rad n) =
      Fintype.card ((ZMod n)ˣ × { g // g ∈ Lemma61Set n }) := by
    calc (ExtremalPerms n).card * (n / rad n)
        = ∑ _f ∈ ExtremalPerms n, (n / rad n) := by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ f ∈ ExtremalPerms n,
            (Finset.univ.filter (fun p : (ZMod n)ˣ × { g // g ∈ Lemma61Set n } =>
              mkPerm p = f)).card :=
          Finset.sum_congr rfl (fun f hf => (hfibre_card f hf).symm)
      _ = (Finset.univ : Finset ((ZMod n)ˣ × { g // g ∈ Lemma61Set n })).card := by
          rw [← Finset.card_eq_sum_card_fiberwise (f := mkPerm) (fun p _ => hmk_mem p)]
      _ = Fintype.card ((ZMod n)ˣ × { g // g ∈ Lemma61Set n }) := Finset.card_univ
  rw [Fintype.card_prod, card_units_zmod n, Fintype.card_coe] at htotal
  linarith

end BhuniaGoodSlopes

/-!
# Part II: Question 11.1 — Fibre-Join Characterization & Exact Extremal Counts

Proves:
- Lemma 2.1: 3-Line Coordinate Lemma (`coord_lemma`)
- Theorem 2.2: Fibre-Join Iff Characterization (`fibreJoin_suff`, `fibre_dichotomy`,
  `fibreJoin_iff_of_lt`)
- Theorem 2.3: Boundary Extensions of Fibre-Join for `(4, 3)`, `(9, 7)`, `(9, 5)`
- Lemma 2.4: Prime-Square Lemma-6.1 Classification (`isLemma61_prime_sq_iff`)
- Theorem 2.5: Exact closed-form counts for `2*q`, `4*q`, and `p^2*q` (`q > p^2` or `p = 3, q ≥ 5`)
-/

namespace BhuniaGoodSlopes

open Finset

/-! ## Helper: Radical Computations -/

lemma rad_prime {p : ℕ} (hp : p.Prime) : rad p = p := by
  simp [rad, hp.primeFactors]

lemma rad_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a.Coprime b) :
    rad (a * b) = rad a * rad b := by
  rw [rad, rad, rad, Nat.primeFactors_mul ha hb]
  refine Finset.prod_union ?_
  rw [Finset.disjoint_left]
  intro p hpa hpb
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpa
  have hdvd : p ∣ Nat.gcd a b :=
    Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb)
  rw [h.gcd_eq_one] at hdvd
  exact hpr.ne_one (Nat.dvd_one.mp hdvd)

lemma rad_prime_pow {p : ℕ} (hp : p.Prime) {e : ℕ} (he : 1 ≤ e) : rad (p ^ e) = p := by
  rw [rad, Nat.primeFactors_pow p (by omega : e ≠ 0), hp.primeFactors]
  simp

/-! ## Lemma 2.1: 3-Line Coordinate Lemma -/

lemma coord_lemma {q : ℕ} [hp : Fact q.Prime] (S : Finset (ZMod q × ZMod q))
    (h : ∀ w : ZMod q, w ≠ 0 → Set.InjOn (fun p : ZMod q × ZMod q => p.2 + w * p.1) S) :
    (∃ t₀ : ZMod q, ∀ p ∈ S, p.1 = t₀) ∨ (∃ z₀ : ZMod q, ∀ p ∈ S, p.2 = z₀) := by
  by_contra hcon
  push Not at hcon
  rcases hcon with ⟨h1, h2⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₁, hp₁⟩
  · obtain ⟨p, hp, _⟩ := h1 0
    exact (Finset.notMem_empty p hp)
  obtain ⟨p₂, hp₂, hp₂1⟩ := h1 p₁.1
  have hex_both : ∃ a ∈ S, ∃ b ∈ S, a.1 ≠ b.1 ∧ a.2 ≠ b.2 := by
    by_cases h12 : p₂.2 ≠ p₁.2
    · exact ⟨p₁, hp₁, p₂, hp₂, hp₂1.symm, h12.symm⟩
    · push Not at h12
      obtain ⟨p₃, hp₃, hp₃2⟩ := h2 p₁.2
      by_cases h31 : p₃.1 ≠ p₁.1
      · exact ⟨p₁, hp₁, p₃, hp₃, h31.symm, hp₃2.symm⟩
      · push Not at h31
        exact ⟨p₂, hp₂, p₃, hp₃, by rw [h31]; exact hp₂1, by rw [h12]; exact hp₃2.symm⟩
  obtain ⟨a, ha, b, hb, hne1, hne2⟩ := hex_both
  have hsub1 : a.1 - b.1 ≠ 0 := sub_ne_zero.mpr hne1
  have hsub2 : a.2 - b.2 ≠ 0 := sub_ne_zero.mpr hne2
  let w : ZMod q := -(a.2 - b.2) * (a.1 - b.1)⁻¹
  have hw : w ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hsub2) (inv_ne_zero hsub1)
  have heq : a.2 + w * a.1 = b.2 + w * b.1 := by
    apply sub_eq_zero.mp
    calc (a.2 + w * a.1) - (b.2 + w * b.1)
        = (a.2 - b.2) + w * (a.1 - b.1) := by ring
      _ = (a.2 - b.2) + (-(a.2 - b.2) * ((a.1 - b.1)⁻¹ * (a.1 - b.1))) := by dsimp [w]; ring
      _ = (a.2 - b.2) + (-(a.2 - b.2) * 1) := by rw [inv_mul_cancel₀ hsub1]
      _ = 0 := by ring
  have hab : a = b := h w hw ha hb heq
  exact hne1 (congr_arg Prod.fst hab)

/-! ## CRT Bridge for `ZMod (m * q) ≃+* ZMod m × ZMod q` -/

/-- Auxiliary definition `ofCRT`. -/
def ofCRT {m q : ℕ} (hcop : m.Coprime q)
    (g₁ : ZMod m × ZMod q → ZMod m) (g₂ : ZMod m × ZMod q → ZMod q) :
    ZMod (m * q) → ZMod (m * q) :=
  let e := ZMod.chineseRemainder hcop
  fun x => e.symm (g₁ (e x), g₂ (e x))

/-- Auxiliary definition `toCRT₁`. -/
def toCRT₁ {m q : ℕ} (hcop : m.Coprime q) (g : ZMod (m * q) → ZMod (m * q)) :
    ZMod m × ZMod q → ZMod m :=
  let e := ZMod.chineseRemainder hcop
  fun st => (e (g (e.symm st))).1

/-- Auxiliary definition `toCRT₂`. -/
def toCRT₂ {m q : ℕ} (hcop : m.Coprime q) (g : ZMod (m * q) → ZMod (m * q)) :
    ZMod m × ZMod q → ZMod q :=
  let e := ZMod.chineseRemainder hcop
  fun st => (e (g (e.symm st))).2

lemma ofCRT_toCRT {m q : ℕ} (hcop : m.Coprime q) (g : ZMod (m * q) → ZMod (m * q)) :
    ofCRT hcop (toCRT₁ hcop g) (toCRT₂ hcop g) = g := by
  ext x
  simp [ofCRT, toCRT₁, toCRT₂]

lemma toCRT₁_ofCRT {m q : ℕ} (hcop : m.Coprime q)
    (g₁ : ZMod m × ZMod q → ZMod m) (g₂ : ZMod m × ZMod q → ZMod q) :
    toCRT₁ hcop (ofCRT hcop g₁ g₂) = g₁ := by
  ext st
  simp [ofCRT, toCRT₁]

lemma toCRT₂_ofCRT {m q : ℕ} (hcop : m.Coprime q)
    (g₁ : ZMod m × ZMod q → ZMod m) (g₂ : ZMod m × ZMod q → ZMod q) :
    toCRT₂ hcop (ofCRT hcop g₁ g₂) = g₂ := by
  ext st
  simp [ofCRT, toCRT₂]

lemma isLemma61_ofCRT_iff {m q : ℕ} [NeZero m] [NeZero q] (hcop : m.Coprime q)
    (g₁ : ZMod m × ZMod q → ZMod m) (g₂ : ZMod m × ZMod q → ZMod q) :
    haveI : NeZero (m * q) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne q)⟩
    IsLemma61 (m * q) (ofCRT hcop g₁ g₂) ↔
      ∀ (v : (ZMod m)ˣ) (w : (ZMod q)ˣ),
        Function.Bijective (fun st : ZMod m × ZMod q =>
          (g₁ st + (v : ZMod m) * st.1, g₂ st + (w : ZMod q) * st.2)) := by
  have : NeZero (m * q) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne q)⟩
  rw [isLemma61_iff_forall_unit_bijective]
  let e := ZMod.chineseRemainder hcop
  let eu : (ZMod (m * q))ˣ ≃ (ZMod m)ˣ × (ZMod q)ˣ :=
    (Units.mapEquiv e.toMulEquiv).toEquiv.trans MulEquiv.prodUnits.toEquiv
  have hconj : ∀ (u : (ZMod (m * q))ˣ),
      (fun st : ZMod m × ZMod q =>
        e (ofCRT hcop g₁ g₂ (e.symm st) + (u : ZMod (m * q)) * e.symm st)) =
      (fun st : ZMod m × ZMod q =>
        (g₁ st + ((eu u).1 : ZMod m) * st.1, g₂ st + ((eu u).2 : ZMod q) * st.2)) := by
    intro u
    ext st
    · simp only [ofCRT, eu, e, map_add, map_mul, RingEquiv.apply_symm_apply, Prod.fst_add,
        Prod.fst_mul]
      rfl
    · simp only [ofCRT, eu, e, map_add, map_mul, RingEquiv.apply_symm_apply, Prod.snd_add,
        Prod.snd_mul]
      rfl
  constructor
  · intro h v w
    let u := eu.symm (v, w)
    have hu : eu u = (v, w) := eu.apply_symm_apply (v, w)
    have hbij : Function.Bijective
        (fun st : ZMod m × ZMod q =>
          e (ofCRT hcop g₁ g₂ (e.symm st) + (u : ZMod (m * q)) * e.symm st)) :=
      (e.bijective.comp (h u)).comp e.symm.bijective
    rw [hconj u, hu] at hbij
    exact hbij
  · intro h u
    have hbij := h (eu u).1 (eu u).2
    rw [← hconj u] at hbij
    have h1 : Function.Bijective (fun x : ZMod (m * q) =>
        e.symm (e (ofCRT hcop g₁ g₂ (e.symm (e x)) + (u : ZMod (m * q)) * e.symm (e x)))) :=
      (e.symm.bijective.comp hbij).comp e.bijective
    simpa using h1

lemma fibreJoinRel_iff_gcd {m q : ℕ} [NeZero m] (g₁ : ZMod m × ZMod q → ZMod m)
    (x y : ZMod m × ZMod q) :
    FibreJoinRel g₁ x y ↔
      Nat.gcd (g₁ x - g₁ y).val m = Nat.gcd (x.1 - y.1).val m := by
  constructor
  · rintro ⟨v, hv⟩
    have hsub : g₁ x - g₁ y = ((-v : (ZMod m)ˣ) : ZMod m) * (x.1 - y.1) := by
      simp only [Units.val_neg]; linear_combination hv
    exact ((exists_unit_mul_iff_gcd_eq (x.1 - y.1) (g₁ x - g₁ y)).mp ⟨-v, hsub⟩).symm
  · intro hgcd
    obtain ⟨v, hv⟩ := (exists_unit_mul_iff_gcd_eq (x.1 - y.1) (g₁ x - g₁ y)).mpr hgcd.symm
    refine ⟨-v, ?_⟩
    simp only [Units.val_neg]
    linear_combination hv

/-! ## Theorem 2.2: Fibre-Join Iff Characterization -/

theorem fibreJoin_suff {m q : ℕ} [NeZero m] [NeZero q] (hcop : m.Coprime q)
    (g₁ : ZMod m × ZMod q → ZMod m) (g₂ : ZMod m × ZMod q → ZMod q)
    (hFJ : SatisfiesFibreJoin g₁ g₂) :
    haveI : NeZero (m * q) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne q)⟩
    IsLemma61 (m * q) (ofCRT hcop g₁ g₂) := by
  have : NeZero (m * q) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne q)⟩
  rw [isLemma61_ofCRT_iff]
  intro v w
  rw [← Finite.injective_iff_bijective]
  rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ hxy
  have h1 : g₁ (x₁, x₂) + (v : ZMod m) * x₁ = g₁ (y₁, y₂) + (v : ZMod m) * y₁ :=
    congr_arg Prod.fst hxy
  have h2 : g₂ (x₁, x₂) + (w : ZMod q) * x₂ = g₂ (y₁, y₂) + (w : ZMod q) * y₂ :=
    congr_arg Prod.snd hxy
  have hg₂ : g₂ (x₁, x₂) = g₂ (y₁, y₂) := hFJ.2 (x₁, x₂) (y₁, y₂) ⟨v, h1⟩
  have hx₂ : x₂ = y₂ := by
    have hmul : (w : ZMod q) * x₂ = (w : ZMod q) * y₂ := by
      rw [hg₂] at h2; exact add_left_cancel h2
    calc x₂ = (w⁻¹ : (ZMod q)ˣ) * ((w : ZMod q) * x₂) := by simp
      _ = (w⁻¹ : (ZMod q)ˣ) * ((w : ZMod q) * y₂) := by rw [hmul]
      _ = y₂ := by simp
  subst hx₂
  have hslice := (isLemma61_iff_forall_unit_bijective _).mp (hFJ.1 x₂) v
  have hx₁ : x₁ = y₁ := hslice.1 h1
  exact Prod.ext hx₁ rfl

theorem fibre_dichotomy {m q : ℕ} [NeZero m] [hp : Fact q.Prime] (hcop : m.Coprime q)
    (g₁ : ZMod m × ZMod q → ZMod m) (g₂ : ZMod m × ZMod q → ZMod q)
    (hg : haveI : NeZero q := ⟨hp.out.ne_zero⟩
          haveI : NeZero (m * q) := ⟨mul_ne_zero (NeZero.ne m) hp.out.ne_zero⟩
          IsLemma61 (m * q) (ofCRT hcop g₁ g₂))
    (v : (ZMod m)ˣ) (r : ZMod m) :
    haveI : NeZero q := ⟨hp.out.ne_zero⟩
    (Finset.univ.filter (fun st : ZMod m × ZMod q => g₁ st + (v : ZMod m) * st.1 = r)).card = q ∧
      ((∃ t₀ : ZMod q,
        ∀ st ∈ Finset.univ.filter (fun st : ZMod m × ZMod q => g₁ st + (v : ZMod m) * st.1 = r),
        st.2 = t₀) ∨
        ((∃ z₀ : ZMod q,
          ∀ st ∈ Finset.univ.filter (fun st : ZMod m × ZMod q => g₁ st + (v : ZMod m) * st.1 = r),
          g₂ st = z₀) ∧
          ∀ t : ZMod q, ∃! s : ZMod m,
            (s, t) ∈ Finset.univ.filter (fun st : ZMod m × ZMod q =>
            g₁ st + (v : ZMod m) * st.1 = r))) := by
  have : NeZero q := ⟨hp.out.ne_zero⟩
  have : NeZero (m * q) := ⟨mul_ne_zero (NeZero.ne m) hp.out.ne_zero⟩
  have hbij := (isLemma61_ofCRT_iff hcop g₁ g₂).mp hg
  let Φ : Finset (ZMod m × ZMod q) :=
    Finset.univ.filter (fun st => g₁ st + (v : ZMod m) * st.1 = r)
  have hbij1 := hbij v 1
  let e1 : ZMod m × ZMod q ≃ ZMod m × ZMod q := Equiv.ofBijective _ hbij1
  have hΦcard : Φ.card = q := by
    let eΦ : { st : ZMod m × ZMod q // st ∈ Φ } ≃ ZMod q :=
      { toFun := fun st => (e1 st.val).2
        invFun := fun z => ⟨e1.symm (r, z), by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have h := e1.apply_symm_apply (r, z)
          exact congr_arg Prod.fst h⟩
        left_inv := fun ⟨st, hst⟩ => by
          apply Subtype.ext
          have hr : (e1 st).1 = r := by
            have := (Finset.mem_filter.mp hst).2
            simpa [e1] using this
          calc e1.symm (r, (e1 st).2) = e1.symm (e1 st) := by rw [← hr]
            _ = st := e1.symm_apply_apply st
        right_inv := fun z => by
          have h := e1.apply_symm_apply (r, z)
          exact congr_arg Prod.snd h }
    rw [← Fintype.card_coe, Fintype.card_congr eΦ, ZMod.card q]
  have hinj_proj : Set.InjOn (fun st : ZMod m × ZMod q => (st.2, g₂ st)) Φ := by
    intro a ha b hb hab
    have hfa : g₁ a + (v : ZMod m) * a.1 = r := (Finset.mem_filter.mp ha).2
    have hfb : g₁ b + (v : ZMod m) * b.1 = r := (Finset.mem_filter.mp hb).2
    have h2 : a.2 = b.2 := congr_arg Prod.fst hab
    have hg2 : g₂ a = g₂ b := congr_arg Prod.snd hab
    apply hbij1.1
    apply Prod.ext
    · exact hfa.trans hfb.symm
    · simp only [Units.val_one, one_mul, h2, hg2]
  let S : Finset (ZMod q × ZMod q) := Φ.image (fun st => (st.2, g₂ st))
  have hS_inj : ∀ w : ZMod q, w ≠ 0 → Set.InjOn (fun p : ZMod q × ZMod q => p.2 + w * p.1) S := by
    intro w hw p₁ hp₁ p₂ hp₂ hp12
    rcases Finset.mem_image.mp hp₁ with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨b, hb, rfl⟩
    let wu : (ZMod q)ˣ := Units.mk0 w hw
    have hab : a = b := by
      apply (hbij v wu).1
      apply Prod.ext
      · exact (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
      · exact hp12
    rw [hab]
  refine ⟨hΦcard, ?_⟩
  rcases coord_lemma S hS_inj with ⟨t₀, ht₀⟩ | ⟨z₀, hz₀⟩
  · left
    refine ⟨t₀, fun st hst => ?_⟩
    exact ht₀ (st.2, g₂ st) (Finset.mem_image_of_mem _ hst)
  · right
    have hz : ∀ st ∈ Φ, g₂ st = z₀ :=
      fun st hst => hz₀ (st.2, g₂ st) (Finset.mem_image_of_mem _ hst)
    refine ⟨⟨z₀, hz⟩, ?_⟩
    have hproj2_inj : Function.Injective (fun x : { st // st ∈ Φ } => x.val.2) := by
      intro x y hxy
      apply Subtype.ext
      apply hinj_proj x.property y.property
      exact Prod.ext hxy ((hz x.val x.property).trans (hz y.val y.property).symm)
    have hproj2_bij : Function.Bijective (fun x : { st // st ∈ Φ } => x.val.2) := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨hproj2_inj, by rw [Fintype.card_coe, hΦcard, ZMod.card q]⟩
    intro t
    obtain ⟨⟨⟨s, t'⟩, hst⟩, ht'⟩ := hproj2_bij.2 t
    dsimp only at ht'
    subst ht'
    refine ⟨s, hst, fun s' hs' => ?_⟩
    have heq := hproj2_bij.1 (a₁ := ⟨(s', t'), hs'⟩) (a₂ := ⟨(s, t'), hst⟩) rfl
    exact congr_arg (fun u : { st // st ∈ Φ } => u.val.1) heq

lemma satisfiesFibreJoin_iff_no_vertical {m q : ℕ} [NeZero m] [hp : Fact q.Prime] (hcop :
  m.Coprime q)
    (g₁ : ZMod m × ZMod q → ZMod m) (g₂ : ZMod m × ZMod q → ZMod q)
    (hg : haveI : NeZero q := ⟨hp.out.ne_zero⟩
          haveI : NeZero (m * q) := ⟨mul_ne_zero (NeZero.ne m) hp.out.ne_zero⟩
          IsLemma61 (m * q) (ofCRT hcop g₁ g₂)) :
    SatisfiesFibreJoin g₁ g₂ ↔
      ∀ (v : (ZMod m)ˣ) (r : ZMod m),
        ¬ ∃ t₀ : ZMod q, ∀ st : ZMod m × ZMod q, g₁ st + (v : ZMod m) * st.1 = r → st.2 = t₀ := by
  have : NeZero q := ⟨hp.out.ne_zero⟩
  have : NeZero (m * q) := ⟨mul_ne_zero (NeZero.ne m) hp.out.ne_zero⟩
  have : Fact (1 < q) := ⟨hp.out.one_lt⟩
  constructor
  · intro hFJ v r ⟨t₀, ht₀⟩
    let t₁ : ZMod q := t₀ + 1
    have ht10 : t₁ ≠ t₀ := by
      intro h
      have h10 : (1 : ZMod q) = 0 := by linear_combination h
      have hval : (1 : ZMod q).val = (0 : ZMod q).val := congr_arg ZMod.val h10
      rw [ZMod.val_zero, ZMod.val_one] at hval
      exact Nat.one_ne_zero hval
    have hbij := (isLemma61_iff_forall_unit_bijective _).mp (hFJ.1 t₁) v
    obtain ⟨s, hs⟩ := hbij.2 r
    exact ht10 (ht₀ (s, t₁) hs)
  · intro hno
    constructor
    · intro t
      rw [isLemma61_iff_forall_unit_bijective]
      intro v
      rw [← Finite.surjective_iff_bijective]
      intro r
      have hdich := (fibre_dichotomy hcop g₁ g₂ hg v r).2
      have hhor := hdich.resolve_left (fun ⟨t₀, ht₀⟩ => hno v r ⟨t₀, fun st hst =>
        ht₀ st (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst⟩)⟩)
      obtain ⟨s, hs, _⟩ := hhor.2 t
      exact ⟨s, (Finset.mem_filter.mp hs).2⟩
    · intro x y ⟨v, hv⟩
      set r := g₁ x + (v : ZMod m) * x.1
      have hdich := (fibre_dichotomy hcop g₁ g₂ hg v r).2
      have hhor := hdich.resolve_left (fun ⟨t₀, ht₀⟩ => hno v r ⟨t₀, fun st hst =>
        ht₀ st (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst⟩)⟩)
      obtain ⟨z₀, hz₀⟩ := hhor.1
      have hx : g₂ x = z₀ := hz₀ x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      have hy : g₂ y = z₀ := hz₀ y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.symm⟩)
      exact hx.trans hy.symm

theorem fibreJoin_iff_of_lt {m q : ℕ} (hm : 2 ≤ m) (hq : q.Prime) (hmlt : m < q)
    (hcop : m.Coprime q)
    (g₁ : ZMod m × ZMod q → ZMod m) (g₂ : ZMod m × ZMod q → ZMod q) :
    haveI : NeZero m := ⟨by omega⟩
    haveI : NeZero q := ⟨hq.ne_zero⟩
    haveI : NeZero (m * q) := ⟨mul_ne_zero (by omega) hq.ne_zero⟩
    IsLemma61 (m * q) (ofCRT hcop g₁ g₂) ↔ SatisfiesFibreJoin g₁ g₂ := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero (m * q) := ⟨mul_ne_zero (by omega) hq.ne_zero⟩
  have : Fact q.Prime := ⟨hq⟩
  constructor
  · intro hg
    rw [satisfiesFibreJoin_iff_no_vertical hcop g₁ g₂ hg]
    intro v r ⟨t₀, ht₀⟩
    set Φ := Finset.univ.filter (fun st : ZMod m × ZMod q => g₁ st + (v : ZMod m) * st.1 = r)
    have hcard : Φ.card = q := (fibre_dichotomy hcop g₁ g₂ hg v r).1
    have hinj : Set.InjOn Prod.fst (Φ : Set (ZMod m × ZMod q)) := by
      intro a ha b hb hab
      have ha2 : a.2 = t₀ := ht₀ a (Finset.mem_filter.mp ha).2
      have hb2 : b.2 = t₀ := ht₀ b (Finset.mem_filter.mp hb).2
      exact Prod.ext hab (ha2.trans hb2.symm)
    have hle : Φ.card ≤ m := by
      calc Φ.card = (Φ.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (ZMod m)).card := Finset.card_le_univ _
        _ = m := by simp [ZMod.card m]
    omega
  · exact fibreJoin_suff hcop g₁ g₂

/-! ## Theorem 2.3: Boundary Extensions of Fibre-Join (`n = 12, 45, 63`) -/

lemma slice_fibre_card_mem {m q : ℕ} [NeZero m] [hp : Fact q.Prime] (hcop : m.Coprime q)
    (g₁ : ZMod m × ZMod q → ZMod m) (g₂ : ZMod m × ZMod q → ZMod q)
    (hg : haveI : NeZero q := ⟨hp.out.ne_zero⟩
          haveI : NeZero (m * q) := ⟨mul_ne_zero (NeZero.ne m) hp.out.ne_zero⟩
          IsLemma61 (m * q) (ofCRT hcop g₁ g₂))
    (v : (ZMod m)ˣ) (t : ZMod q) (r : ZMod m) :
    ((Finset.univ : Finset (ZMod m)).filter (fun s => g₁ (s, t) + (v : ZMod m) * s = r)).card = 0 ∨
    ((Finset.univ : Finset (ZMod m)).filter (fun s => g₁ (s, t) + (v : ZMod m) * s = r)).card = 1 ∨
    ((Finset.univ : Finset (ZMod m)).filter (fun s => g₁ (s, t) + (v : ZMod m) * s = r)).card =
      q := by
  have : NeZero q := ⟨hp.out.ne_zero⟩
  have hdich := fibre_dichotomy hcop g₁ g₂ hg v r
  set Φ := Finset.univ.filter (fun st : ZMod m × ZMod q => g₁ st + (v : ZMod m) * st.1 = r)
  set S := (Finset.univ : Finset (ZMod m)).filter (fun s => g₁ (s, t) + (v : ZMod m) * s = r)
  rcases hdich.2 with ⟨t₀, ht₀⟩ | ⟨_, huniq⟩
  · by_cases ht : t = t₀
    · right; right
      have heq : Φ = S.image (fun s => (s, t)) := by
        ext ⟨s, t'⟩
        simp only [Φ, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro h
          have ht' : t' = t :=
            (ht₀ (s, t') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).trans ht.symm
          exact ⟨s, ht' ▸ h, Prod.ext rfl ht'.symm⟩
        · rintro ⟨s', hs', he⟩
          have h1 : s' = s := congr_arg Prod.fst he
          have h2 : t = t' := congr_arg Prod.snd he
          rw [← h1, ← h2]; exact hs'
      have hcard_eq : Φ.card = S.card := by
        rw [heq, Finset.card_image_of_injective _ (fun a b h => congr_arg Prod.fst h)]
      exact hcard_eq.symm.trans hdich.1
    · left
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s _ hs
      exact ht (ht₀ (s, t) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩))
  · right; left
    obtain ⟨s₀, hs₀, huniq'⟩ := huniq t
    have hS : S = {s₀} := by
      ext s
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hs
        exact huniq' s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
      · rintro rfl
        exact (Finset.mem_filter.mp hs₀).2
    rw [hS, Finset.card_singleton]

/-- Helper for `ZMod 4`: adding `2` to a unit stays a unit. -/
lemma zmod4_unit_add_two (v : (ZMod 4)ˣ) : IsUnit ((v : ZMod 4) + 2) := by
  have hcop : (v : ZMod 4).val.Coprime 4 := ZMod.val_coe_unit_coprime v
  have hlt := ZMod.val_lt (v : ZMod 4)
  have h13 : (v : ZMod 4).val = 1 ∨ (v : ZMod 4).val = 3 := by
    interval_cases h : (v : ZMod 4).val
    · exfalso; exact (by decide : ¬ Nat.Coprime 0 4) hcop
    · left; rfl
    · exfalso; exact (by decide : ¬ Nat.Coprime 2 4) hcop
    · right; rfl
  rcases h13 with h1 | h3
  · have hv : (v : ZMod 4) = 1 := by rw [← ZMod.natCast_zmod_val (v : ZMod 4), h1]; rfl
    rw [hv]; exact isUnit_iff_exists_inv.mpr ⟨3, by decide⟩
  · have hv : (v : ZMod 4) = 3 := by rw [← ZMod.natCast_zmod_val (v : ZMod 4), h3]; rfl
    rw [hv]; exact isUnit_iff_exists_inv.mpr ⟨1, by decide⟩

/-- Theorem 2.3(1): Fibre-Join holds at `(m, q) = (4, 3)` (`n = 12`). -/
theorem fibreJoin_boundary_4_3
    (g₁ : ZMod 4 × ZMod 3 → ZMod 4) (g₂ : ZMod 4 × ZMod 3 → ZMod 3)
    (hg : IsLemma61 (4 * 3) (ofCRT (by decide : Nat.Coprime 4 3) g₁ g₂)) :
    SatisfiesFibreJoin g₁ g₂ := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcop : Nat.Coprime 4 3 := by decide
  rw [satisfiesFibreJoin_iff_no_vertical hcop g₁ g₂ hg]
  intro v₀ r₀ ⟨t₀, ht₀⟩
  have hcard0 := (fibre_dichotomy hcop g₁ g₂ hg v₀ r₀).1
  let isVert : ZMod 4 → Prop := fun r =>
    ∃ t : ZMod 3, ∀ st : ZMod 4 × ZMod 3, g₁ st + (v₀ : ZMod 4) * st.1 = r → st.2 = t
  have hS0_card : ((Finset.univ : Finset (ZMod 4)).filter
      (fun s => g₁ (s, t₀) + (v₀ : ZMod 4) * s = r₀)).card = 3 := by
    set Φ := Finset.univ.filter (fun st : ZMod 4 × ZMod 3 => g₁ st + (v₀ : ZMod 4) * st.1 = r₀)
    set S := (Finset.univ : Finset (ZMod 4)).filter (fun s => g₁ (s, t₀) + (v₀ : ZMod 4) * s = r₀)
    have heq : Φ = S.image (fun s => (s, t₀)) := by
      ext ⟨s, t'⟩
      simp only [Φ, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h
        have ht' : t' = t₀ := ht₀ (s, t') h
        exact ⟨s, ht' ▸ h, Prod.ext rfl ht'.symm⟩
      · rintro ⟨s', hs', he⟩
        have h1 : s' = s := congr_arg Prod.fst he
        have h2 : t₀ = t' := congr_arg Prod.snd he
        rw [← h1, ← h2]; exact hs'
    have hc : Φ.card = S.card := by
      rw [heq, Finset.card_image_of_injective _ (fun a b h => congr_arg Prod.fst h)]
    exact hc.symm.trans hcard0
  have hcomp_card : ((Finset.univ : Finset (ZMod 4)).filter
      (fun s => g₁ (s, t₀) + (v₀ : ZMod 4) * s ≠ r₀)).card = 1 := by
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (ZMod 4))) (p := fun s => g₁ (s, t₀) + (v₀ : ZMod 4) * s = r₀)
    simp only [ne_eq] at hadd ⊢
    rw [Finset.card_univ, ZMod.card 4, hS0_card] at hadd
    omega
  obtain ⟨s₀, hs₀⟩ := Finset.card_eq_one.mp hcomp_card
  set r_hor : ZMod 4 := g₁ (s₀, t₀) + (v₀ : ZMod 4) * s₀
  have hr_hor_ne : r_hor ≠ r₀ := by
    have hmem : s₀ ∈ Finset.univ.filter (fun s => g₁ (s, t₀) + (v₀ : ZMod 4) * s ≠ r₀) := by
      rw [hs₀]; exact Finset.mem_singleton_self s₀
    exact (Finset.mem_filter.mp hmem).2
  have hhor_not_vert : ¬ isVert r_hor := by
    rintro ⟨t₁, ht₁⟩
    have ht10 : t₁ = t₀ := (ht₁ (s₀, t₀) rfl).symm
    subst t₁
    have hcard_h := (fibre_dichotomy hcop g₁ g₂ hg v₀ r_hor).1
    have hsub :
      Finset.univ.filter (fun st : ZMod 4 × ZMod 3 => g₁ st + (v₀ : ZMod 4) * st.1 = r_hor) ⊆
        {(s₀, t₀)} := by
      intro ⟨s, t⟩ hst
      have heq := (Finset.mem_filter.mp hst).2
      have ht : t = t₀ := ht₁ (s, t) heq
      subst t
      have hsne : s ∈ Finset.univ.filter (fun s => g₁ (s, t₀) + (v₀ : ZMod 4) * s ≠ r₀) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [heq]; exact hr_hor_ne⟩
      rw [hs₀, Finset.mem_singleton] at hsne
      rw [hsne, Finset.mem_singleton]
    have hle :
      (Finset.univ.filter (fun st : ZMod 4 × ZMod 3 =>
      g₁ st + (v₀ : ZMod 4) * st.1 = r_hor)).card ≤ 1 :=
      (Finset.card_le_card hsub).trans (by simp)
    omega
  have hother_vert : ∀ r : ZMod 4, r ≠ r_hor → isVert r := by
    intro r hr
    by_contra hnot
    have hdich := (fibre_dichotomy hcop g₁ g₂ hg v₀ r).2
    have huniq := (hdich.resolve_left (fun ⟨t, ht⟩ => hnot ⟨t, fun st hst =>
      ht st (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst⟩)⟩)).2 t₀
    obtain ⟨s, hs, _⟩ := huniq
    have hseq : g₁ (s, t₀) + (v₀ : ZMod 4) * s = r := (Finset.mem_filter.mp hs).2
    by_cases hrr0 : r = r₀
    · exact hnot ⟨t₀, fun st hst => ht₀ st (hrr0 ▸ hst)⟩
    · have hsne : s ∈ Finset.univ.filter (fun s => g₁ (s, t₀) + (v₀ : ZMod 4) * s ≠ r₀) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hseq]; exact hrr0⟩
      rw [hs₀, Finset.mem_singleton] at hsne
      subst hsne
      exact hr hseq.symm
  have hall_eq : ∀ r : ZMod 4, r ≠ r_hor → r = r_hor + 2 := by
    intro r hr
    obtain ⟨t, ht⟩ := hother_vert r hr
    have hSt_card : ((Finset.univ : Finset (ZMod 4)).filter
        (fun s => g₁ (s, t) + (v₀ : ZMod 4) * s = r)).card = 3 := by
      set Φ := Finset.univ.filter (fun st : ZMod 4 × ZMod 3 => g₁ st + (v₀ : ZMod 4) * st.1 = r)
      set S := (Finset.univ : Finset (ZMod 4)).filter (fun s => g₁ (s, t) + (v₀ : ZMod 4) * s = r)
      have heq : Φ = S.image (fun s => (s, t)) := by
        ext ⟨s, t'⟩
        simp only [Φ, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro h
          have ht' : t' = t := ht (s, t') h
          exact ⟨s, ht' ▸ h, Prod.ext rfl ht'.symm⟩
        · rintro ⟨s', hs', he⟩
          have h1 : s' = s := congr_arg Prod.fst he
          have h2 : t = t' := congr_arg Prod.snd he
          rw [← h1, ← h2]; exact hs'
      have hc : Φ.card = S.card := by
        rw [heq, Finset.card_image_of_injective _ (fun a b h => congr_arg Prod.fst h)]
      exact hc.symm.trans (fibre_dichotomy hcop g₁ g₂ hg v₀ r).1
    have hhor_t : ∃! s : ZMod 4, g₁ (s, t) + (v₀ : ZMod 4) * s = r_hor := by
      have hdich := (fibre_dichotomy hcop g₁ g₂ hg v₀ r_hor).2
      have huniq := (hdich.resolve_left (fun ⟨t', ht'⟩ => hhor_not_vert ⟨t', fun st hst =>
        ht' st (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst⟩)⟩)).2 t
      obtain ⟨s, hs, hu⟩ := huniq
      exact ⟨s, (Finset.mem_filter.mp hs).2, fun s' hs' =>
        hu s' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs'⟩)⟩
    obtain ⟨sStar, hsStar, _⟩ := hhor_t
    have hSt_eq : (Finset.univ : Finset (ZMod 4)).filter
        (fun s => g₁ (s, t) + (v₀ : ZMod 4) * s = r) = Finset.univ.erase sStar := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro s hs
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ s⟩
        rintro rfl
        exact hr ((Finset.mem_filter.mp hs).2.symm.trans hsStar)
      · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card 4, hSt_card]
    let v₁ : (ZMod 4)ˣ := (zmod4_unit_add_two v₀).unit
    have hv1_val : (v₁ : ZMod 4) = (v₀ : ZMod 4) + 2 := (zmod4_unit_add_two v₀).unit_spec
    set a : ZMod 4 := r + 2 * sStar + 2
    have hmem1 : sStar + 1 ∈ Finset.univ.erase sStar := by
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro h; have : (1 : ZMod 4) = 0 := by linear_combination h
      revert this; decide
    have hmem3 : sStar + 3 ∈ Finset.univ.erase sStar := by
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro h; have : (3 : ZMod 4) = 0 := by linear_combination h
      revert this; decide
    have hne13 : sStar + 1 ≠ sStar + 3 := by
      intro h; have : (2 : ZMod 4) = 0 := by linear_combination -h
      revert this; decide
    have hhit1 : g₁ (sStar + 1, t) + (v₁ : ZMod 4) * (sStar + 1) = a := by
      rw [← hSt_eq, Finset.mem_filter] at hmem1
      rw [hv1_val]
      have h2 : g₁ (sStar + 1, t) + (v₀ : ZMod 4) * (sStar + 1) = r := hmem1.2
      linear_combination h2
    have hhit3 : g₁ (sStar + 3, t) + (v₁ : ZMod 4) * (sStar + 3) = a := by
      rw [← hSt_eq, Finset.mem_filter] at hmem3
      rw [hv1_val]
      have h2 : g₁ (sStar + 3, t) + (v₀ : ZMod 4) * (sStar + 3) = r := hmem3.2
      have h4 : (4 : ZMod 4) = 0 := by decide
      linear_combination h2 + h4
    have hge2 : 2 ≤ ((Finset.univ : Finset (ZMod 4)).filter
        (fun s => g₁ (s, t) + (v₁ : ZMod 4) * s = a)).card := by
      have hsub : ({sStar + 1, sStar + 3} : Finset (ZMod 4)) ⊆
          (Finset.univ : Finset (ZMod 4)).filter (fun s => g₁ (s, t) + (v₁ : ZMod 4) * s = a) := by
        intro s hs
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · exact hhit1
        · rw [Finset.mem_singleton.mp hs']; exact hhit3
      calc 2 = ({sStar + 1, sStar + 3} : Finset (ZMod 4)).card := (Finset.card_pair hne13).symm
        _ ≤ _ := Finset.card_le_card hsub
    have hcard3 : ((Finset.univ : Finset (ZMod 4)).filter
        (fun s => g₁ (s, t) + (v₁ : ZMod 4) * s = a)).card = 3 := by
      rcases slice_fibre_card_mem hcop g₁ g₂ hg v₁ t a with h0 | h1 | h3 <;> omega
    have hmem2 : sStar + 2 ∈ Finset.univ.erase sStar := by
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro h; have : (2 : ZMod 4) = 0 := by linear_combination h
      revert this; decide
    have hnot2 : g₁ (sStar + 2, t) + (v₁ : ZMod 4) * (sStar + 2) ≠ a := by
      rw [← hSt_eq, Finset.mem_filter] at hmem2
      rw [hv1_val]
      intro heq
      have h2 : g₁ (sStar + 2, t) + (v₀ : ZMod 4) * (sStar + 2) = r := hmem2.2
      have h4 : (4 : ZMod 4) = 0 := by decide
      have : (2 : ZMod 4) = 0 := by linear_combination -heq + h2 + h4
      revert this; decide
    have hhitStar : g₁ (sStar, t) + (v₁ : ZMod 4) * sStar = a := by
      by_contra hnot
      have hsub : (Finset.univ : Finset (ZMod 4)).filter
          (fun s => g₁ (s, t) + (v₁ : ZMod 4) * s = a) ⊆ Finset.univ \ {sStar, sStar + 2} := by
        intro s hs
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨Finset.mem_univ _, ?_⟩
        rintro (rfl | rfl)
        · exact hnot (Finset.mem_filter.mp hs).2
        · exact hnot2 (Finset.mem_filter.mp hs).2
      have hne02 : sStar ≠ sStar + 2 := by
        intro h; have : (2 : ZMod 4) = 0 := by linear_combination -h
        revert this; decide
      have hle : ((Finset.univ : Finset (ZMod 4)).filter
          (fun s => g₁ (s, t) + (v₁ : ZMod 4) * s = a)).card ≤ 2 := by
        calc _ ≤ (Finset.univ \ ({sStar, sStar + 2} : Finset (ZMod 4))).card :=
          Finset.card_le_card hsub
          _ = 4 - 2 := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
                Finset.card_univ, ZMod.card 4, Finset.card_pair hne02]
          _ = 2 := rfl
      omega
    rw [hv1_val] at hhitStar
    have h4 : (4 : ZMod 4) = 0 := by decide
    dsimp only [a] at hhitStar
    linear_combination hsStar - hhitStar - h4
  have h1 : r_hor + 1 ≠ r_hor := by
    intro h; have : (1 : ZMod 4) = 0 := by linear_combination h
    revert this; decide
  have h2 := hall_eq (r_hor + 1) h1
  have : (1 : ZMod 4) = 0 := by linear_combination -h2
  revert this; decide

/-- Helper for `ZMod 9`: adding `3` to a unit stays a unit. -/
lemma zmod9_unit_add_three (v : (ZMod 9)ˣ) : IsUnit ((v : ZMod 9) + 3) := by
  have hcop : (v : ZMod 9).val.Coprime 9 := ZMod.val_coe_unit_coprime v
  have hlt := ZMod.val_lt (v : ZMod 9)
  have hval : (v : ZMod 9).val = 1 ∨ (v : ZMod 9).val = 2 ∨ (v : ZMod 9).val = 4 ∨
      (v : ZMod 9).val = 5 ∨ (v : ZMod 9).val = 7 ∨ (v : ZMod 9).val = 8 := by
    interval_cases h : (v : ZMod 9).val
    · exfalso; exact (by decide : ¬ Nat.Coprime 0 9) hcop
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exfalso; exact (by decide : ¬ Nat.Coprime 3 9) hcop
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exfalso; exact (by decide : ¬ Nat.Coprime 6 9) hcop
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  rcases hval with h | h | h | h | h | h
  · have hv : (v : ZMod 9) = 1 := by rw [← ZMod.natCast_zmod_val (v : ZMod 9), h]; rfl
    rw [hv]; exact isUnit_iff_exists_inv.mpr ⟨7, by decide⟩
  · have hv : (v : ZMod 9) = 2 := by rw [← ZMod.natCast_zmod_val (v : ZMod 9), h]; rfl
    rw [hv]; exact isUnit_iff_exists_inv.mpr ⟨2, by decide⟩
  · have hv : (v : ZMod 9) = 4 := by rw [← ZMod.natCast_zmod_val (v : ZMod 9), h]; rfl
    rw [hv]; exact isUnit_iff_exists_inv.mpr ⟨4, by decide⟩
  · have hv : (v : ZMod 9) = 5 := by rw [← ZMod.natCast_zmod_val (v : ZMod 9), h]; rfl
    rw [hv]; exact isUnit_iff_exists_inv.mpr ⟨8, by decide⟩
  · have hv : (v : ZMod 9) = 7 := by rw [← ZMod.natCast_zmod_val (v : ZMod 9), h]; rfl
    rw [hv]; exact isUnit_iff_exists_inv.mpr ⟨1, by decide⟩
  · have hv : (v : ZMod 9) = 8 := by rw [← ZMod.natCast_zmod_val (v : ZMod 9), h]; rfl
    rw [hv]; exact isUnit_iff_exists_inv.mpr ⟨5, by decide⟩

lemma zmod9_mul_three_eq {s : ZMod 9} {i : Fin 3} (hmod : s.val % 3 = i.val) :
    (3 : ZMod 9) * s = 3 * (i.val : ZMod 9) := by
  have h1 : 3 * s.val ≡ 3 * (s.val % 3) [MOD 9] := by
    rw [Nat.ModEq]
    have hdiv := Nat.div_add_mod s.val 3
    have h9 : 3 * s.val = 9 * (s.val / 3) + 3 * (s.val % 3) := by linarith
    rw [h9, Nat.mul_add_mod]
  rw [hmod] at h1
  have h2 := (ZMod.natCast_eq_natCast_iff _ _ 9).mpr h1
  push_cast at h2
  rwa [ZMod.natCast_zmod_val] at h2

lemma zmod9_three_mul_ne {i j : Fin 3} (hij : i ≠ j) :
    (3 : ZMod 9) * (i.val : ZMod 9) ≠ 3 * (j.val : ZMod 9) := by
  rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
  dsimp only
  have hne : iv ≠ jv := fun h => hij (Fin.ext h)
  interval_cases iv <;> interval_cases jv <;> first | exact absurd rfl hne | decide

lemma zmod9_six_mul_inj {i j : Fin 3}
    (h : (6 : ZMod 9) * (i.val : ZMod 9) = 6 * (j.val : ZMod 9)) : i = j := by
  rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
  dsimp only at h
  apply Fin.ext
  dsimp only
  interval_cases iv <;> interval_cases jv <;> first | rfl | (exfalso; revert h; decide)

/-- Theorem 2.3(2): Fibre-Join holds at `(m, q) = (9, 7)` (`n = 63`). -/
theorem fibreJoin_boundary_9_7
    (g₁ : ZMod 9 × ZMod 7 → ZMod 9) (g₂ : ZMod 9 × ZMod 7 → ZMod 7)
    (hg : IsLemma61 (9 * 7) (ofCRT (by decide : Nat.Coprime 9 7) g₁ g₂)) :
    SatisfiesFibreJoin g₁ g₂ := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hcop : Nat.Coprime 9 7 := by decide
  rw [satisfiesFibreJoin_iff_no_vertical hcop g₁ g₂ hg]
  intro v₀ r₀ ⟨t₀, ht₀⟩
  set S : Finset (ZMod 9) := Finset.univ.filter (fun s => g₁ (s, t₀) + (v₀ : ZMod 9) * s = r₀)
  have hS_card : S.card = 7 := by
    set Φ := Finset.univ.filter (fun st : ZMod 9 × ZMod 7 => g₁ st + (v₀ : ZMod 9) * st.1 = r₀)
    have heq : Φ = S.image (fun s => (s, t₀)) := by
      ext ⟨s, t'⟩
      simp only [Φ, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h
        have ht' : t' = t₀ := ht₀ (s, t') h
        exact ⟨s, ht' ▸ h, Prod.ext rfl ht'.symm⟩
      · rintro ⟨s', hs', he⟩
        have h1 : s' = s := congr_arg Prod.fst he
        have h2 : t₀ = t' := congr_arg Prod.snd he
        rw [← h1, ← h2]; exact hs'
    have hc : Φ.card = S.card := by
      rw [heq, Finset.card_image_of_injective _ (fun a b h => congr_arg Prod.fst h)]
    exact hc.symm.trans (fibre_dichotomy hcop g₁ g₂ hg v₀ r₀).1
  let v₁ : (ZMod 9)ˣ := (zmod9_unit_add_three v₀).unit
  have hv1 : (v₁ : ZMod 9) = (v₀ : ZMod 9) + 3 := (zmod9_unit_add_three v₀).unit_spec
  have hat_most_one : ∀ a b : ZMod 9, a ≠ b →
      2 ≤ (Finset.univ.filter (fun s : ZMod 9 => g₁ (s, t₀) + (v₁ : ZMod 9) * s = a)).card →
      2 ≤ (Finset.univ.filter (fun s : ZMod 9 => g₁ (s, t₀) + (v₁ : ZMod 9) * s = b)).card →
        False := by
    intro a b hab ha hb
    have ha7 : (Finset.univ.filter (fun s : ZMod 9 => g₁ (s, t₀) + (v₁ : ZMod 9) * s = a)).card =
      7 := by
      rcases slice_fibre_card_mem hcop g₁ g₂ hg v₁ t₀ a with h | h | h <;> omega
    have hb7 : (Finset.univ.filter (fun s : ZMod 9 => g₁ (s, t₀) + (v₁ : ZMod 9) * s = b)).card =
      7 := by
      rcases slice_fibre_card_mem hcop g₁ g₂ hg v₁ t₀ b with h | h | h <;> omega
    have hdisj :
      Disjoint (Finset.univ.filter (fun s : ZMod 9 => g₁ (s, t₀) + (v₁ : ZMod 9) * s = a))
        (Finset.univ.filter (fun s : ZMod 9 => g₁ (s, t₀) + (v₁ : ZMod 9) * s = b)) := by
      rw [Finset.disjoint_left]
      intro s hsa hsb
      exact hab ((Finset.mem_filter.mp hsa).2.symm.trans (Finset.mem_filter.mp hsb).2)
    have hle : (Finset.univ.filter (fun s : ZMod 9 => g₁ (s, t₀) + (v₁ : ZMod 9) * s = a) ∪
        Finset.univ.filter (fun s : ZMod 9 => g₁ (s, t₀) + (v₁ : ZMod 9) * s = b)).card ≤ 9 := by
      calc _ ≤ (Finset.univ : Finset (ZMod 9)).card := Finset.card_le_univ _
        _ = 9 := by simp [ZMod.card 9]
    rw [Finset.card_union_of_disjoint hdisj, ha7, hb7] at hle
    omega
  let C : Fin 3 → Finset (ZMod 9) := fun i => S.filter (fun s => s.val % 3 = i.val)
  have hC_le : ∀ i : Fin 3, (C i).card ≤ 3 := by
    intro i
    have hsub : C i ⊆ Finset.univ.filter (fun s : ZMod 9 => s.val % 3 = i.val) :=
      Finset.filter_subset_filter _ (Finset.subset_univ _)
    have hcard3 : (Finset.univ.filter (fun s : ZMod 9 => s.val % 3 = i.val)).card = 3 := by
      fin_cases i <;> decide
    exact (Finset.card_le_card hsub).trans hcard3.le
  have hC_sum : (C 0).card + (C 1).card + (C 2).card = 7 := by
    have hpart : S = C 0 ∪ (C 1 ∪ C 2) := by
      ext s
      simp only [C, Finset.mem_union, Finset.mem_filter, Fin.val_zero, Fin.val_one, Fin.val_two]
      constructor
      · intro hs
        have hlt : s.val % 3 < 3 := Nat.mod_lt _ (by omega)
        interval_cases s.val % 3
        · exact Or.inl ⟨hs, rfl⟩
        · exact Or.inr (Or.inl ⟨hs, rfl⟩)
        · exact Or.inr (Or.inr ⟨hs, rfl⟩)
      · rintro (⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
    have hd12 : Disjoint (C 1) (C 2) := by
      rw [Finset.disjoint_left]; intro s h1 h2
      simp only [C, Finset.mem_filter] at h1 h2; omega
    have hd012 : Disjoint (C 0) (C 1 ∪ C 2) := by
      rw [Finset.disjoint_left]; intro s h0 h12
      simp only [C, Finset.mem_union, Finset.mem_filter] at h0 h12; omega
    have hc := congr_arg Finset.card hpart
    rw [hS_card, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd12] at hc
    omega
  have hC_sub : ∀ i : Fin 3, C i ⊆
      Finset.univ.filter (fun s : ZMod 9 =>
        g₁ (s, t₀) + (v₁ : ZMod 9) * s = r₀ + 3 * (i.val : ZMod 9)) := by
    intro i s hs
    simp only [C, S, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    rw [hv1]
    have h3s := zmod9_mul_three_eq hs.2
    linear_combination hs.1 + h3s
  have hge2 : ∀ i j : Fin 3, i ≠ j → 2 ≤ (C i).card → 2 ≤ (C j).card → False := by
    intro i j hij hi hj
    exact hat_most_one _ _ (fun h => zmod9_three_mul_ne hij (add_left_cancel h))
      (hi.trans (Finset.card_le_card (hC_sub i)))
      (hj.trans (Finset.card_le_card (hC_sub j)))
  have hc0 := hC_le 0; have hc1 := hC_le 1; have hc2 := hC_le 2
  by_cases h0 : 2 ≤ (C 0).card
  · by_cases h1 : 2 ≤ (C 1).card
    · exact hge2 0 1 (by decide) h0 h1
    · by_cases h2 : 2 ≤ (C 2).card
      · exact hge2 0 2 (by decide) h0 h2
      · omega
  · by_cases h1 : 2 ≤ (C 1).card
    · by_cases h2 : 2 ≤ (C 2).card
      · exact hge2 1 2 (by decide) h1 h2
      · omega
    · omega


end BhuniaGoodSlopes

end

end Papers.bhunia_good_slopes
