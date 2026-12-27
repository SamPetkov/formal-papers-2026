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

public import Papers.herzog_schonheim_almost_simple.CosetFiberHS
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Finite supersolvable groups

Theorem Q1 follows by normal p-group descent and a Sylow tower. This supplies
the supersolvable case of the quotient argument. See Berger, Felzenbaum and
Fraenkel (1987) for the corresponding mathematical result.
-/

namespace Papers.herzog_schonheim_almost_simple

@[expose] public section

open scoped Pointwise BigOperators

namespace QuotientHS

open CosetFiberHS

-- ==============================================================================
-- SECTION 1: EULER PRODUCT BOUND & ELEMENTARY PRIME-POWER HELPERS
-- ==============================================================================

/-- Euler factor product `∏_{p | n} p / (p - 1)` over `ℚ`. -/
def eulerProd (n : ℕ) : ℚ :=
  ∏ p ∈ n.primeFactors, (p : ℚ) / ((p : ℚ) - 1)

theorem eulerProd_one : eulerProd 1 = 1 := by
  simp [eulerProd]

theorem eulerProd_pos (n : ℕ) : 0 < eulerProd n := by
  unfold eulerProd
  apply Finset.prod_pos
  intro p hp
  have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have h1 : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (by omega : 0 < p)
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (by omega : 1 < p)
    linarith
  exact div_pos h1 h2

theorem eulerProd_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : a.Coprime b) :
    eulerProd (a * b) = eulerProd a * eulerProd b := by
  unfold eulerProd
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hcop.disjoint_primeFactors]

theorem eulerProd_prime_pow {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    eulerProd (p ^ e) = (p : ℚ) / ((p : ℚ) - 1) := by
  unfold eulerProd
  rw [Nat.primeFactors_pow p (ne_of_gt he), hp.primeFactors, Finset.prod_singleton]

/-- Elementary induction: `∏_{q < n, q prime} q / (q - 1) ≤ n - 1` for every `n ≥ 2`. -/
theorem prod_primes_lt_le_pred :
    ∀ n : ℕ, 2 ≤ n →
      (∏ q ∈ (Finset.range n).filter Nat.Prime, (q : ℚ) / ((q : ℚ) - 1)) ≤ (n : ℚ) - 1 := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 2
    · have hk1 : k = 1 := by omega
      subst hk1
      have hemp : (Finset.range 2).filter Nat.Prime = ∅ := by decide
      rw [hemp]
      norm_num
    · have hk2 : 2 ≤ k := by omega
      have hih := ih hk2
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hkp : k.Prime
      · rw [ite_eq_left hkp, Finset.prod_insert]
        · have hk1 : (0 : ℚ) < (k : ℚ) - 1 := by
            have : (1 : ℚ) < (k : ℚ) := by exact_mod_cast hkp.one_lt
            linarith
          have hmul : (k : ℚ) / ((k : ℚ) - 1) * ((k : ℚ) - 1) = (k : ℚ) :=
            div_mul_cancel₀ _ (ne_of_gt hk1)
          have hpos : (0 : ℚ) ≤ (k : ℚ) / ((k : ℚ) - 1) := by positivity
          calc
            (k : ℚ) / ((k : ℚ) - 1) *
                ∏ q ∈ (Finset.range k).filter Nat.Prime, (q : ℚ) / ((q : ℚ) - 1)
                ≤ (k : ℚ) / ((k : ℚ) - 1) * ((k : ℚ) - 1) :=
                  mul_le_mul_of_nonneg_left hih hpos
            _ = (k : ℚ) := hmul
            _ = ((k + 1 : ℕ) : ℚ) - 1 := by push_cast; ring
        · simp
      · rw [ite_eq_right hkp]
        calc
          ∏ q ∈ (Finset.range k).filter Nat.Prime, (q : ℚ) / ((q : ℚ) - 1)
              ≤ (k : ℚ) - 1 := hih
          _ ≤ ((k + 1 : ℕ) : ℚ) - 1 := by push_cast; linarith

/-- If every prime factor of `m` is `< p` (`p ≥ 2`), then `eulerProd m < p`. -/
theorem eulerProd_lt_of_primeFactors_lt {m p : ℕ} (hp : 2 ≤ p)
    (hlt : ∀ q ∈ m.primeFactors, q < p) : eulerProd m < (p : ℚ) := by
  let B : Finset ℕ := (Finset.range p).filter Nat.Prime
  have hsub : m.primeFactors ⊆ B := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hlt q hq, Nat.prime_of_mem_primeFactors hq⟩
  have hge1 : ∀ q ∈ B \ m.primeFactors, (1 : ℚ) ≤ (q : ℚ) / ((q : ℚ) - 1) := by
    intro q hq
    have hqp : q.Prime := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).2
    have hq1 : (0 : ℚ) < (q : ℚ) - 1 := by
      have : (1 : ℚ) < (q : ℚ) := by exact_mod_cast hqp.one_lt
      linarith
    rw [one_le_div hq1]
    linarith
  have hprod_ge1 : (1 : ℚ) ≤ ∏ q ∈ B \ m.primeFactors, (q : ℚ) / ((q : ℚ) - 1) := by
    have haux : ∀ s : Finset ℕ, (∀ q ∈ s, (1 : ℚ) ≤ (q : ℚ) / ((q : ℚ) - 1)) →
        (1 : ℚ) ≤ ∏ q ∈ s, (q : ℚ) / ((q : ℚ) - 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        rw [Finset.prod_insert ha]
        have h1 : (1 : ℚ) ≤ (a : ℚ) / ((a : ℚ) - 1) := hs a (Finset.mem_insert_self a s)
        have h2 : (1 : ℚ) ≤ ∏ q ∈ s, (q : ℚ) / ((q : ℚ) - 1) :=
          ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))
        nlinarith
    exact haux (B \ m.primeFactors) hge1
  have hle : eulerProd m ≤ ∏ q ∈ B, (q : ℚ) / ((q : ℚ) - 1) := by
    unfold eulerProd
    rw [← Finset.prod_sdiff hsub]
    calc
      ∏ q ∈ m.primeFactors, (q : ℚ) / ((q : ℚ) - 1)
          = 1 * ∏ q ∈ m.primeFactors, (q : ℚ) / ((q : ℚ) - 1) := (one_mul _).symm
      _ ≤ (∏ q ∈ B \ m.primeFactors, (q : ℚ) / ((q : ℚ) - 1)) *
            ∏ q ∈ m.primeFactors, (q : ℚ) / ((q : ℚ) - 1) :=
            mul_le_mul_of_nonneg_right hprod_ge1 (le_of_lt (eulerProd_pos m))
  have hbound := prod_primes_lt_le_pred p hp
  linarith

/-- Geometric sum bound in `ℚ`: for `q ≥ 2` and `s ⊆ range (k + 1)`,
`(∑ i ∈ s, q^i) < (q / (q - 1)) * q^k`. -/
theorem sum_prime_pow_lt {q k : ℕ} (hq : 2 ≤ q) {s : Finset ℕ} (hs : ∀ i ∈ s, i ≤ k) :
    (∑ i ∈ s, ((q ^ i : ℕ) : ℚ)) < ((q : ℚ) / ((q : ℚ) - 1)) * ((q ^ k : ℕ) : ℚ) := by
  have hq1 : (0 : ℚ) < (q : ℚ) - 1 := by
    have : (1 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 1 < q)
    linarith
  have hsub : s ⊆ Finset.range (k + 1) := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hs i hi))
  have hle : (∑ i ∈ s, ((q ^ i : ℕ) : ℚ)) ≤ ∑ i ∈ Finset.range (k + 1), ((q : ℚ) ^ i) := by
    have hcast : ∀ i ∈ s, ((q ^ i : ℕ) : ℚ) = (q : ℚ) ^ i := fun i _ => by push_cast; rfl
    rw [Finset.sum_congr rfl hcast]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
  have hgeom : (∑ i ∈ Finset.range (k + 1), (q : ℚ) ^ i) * ((q : ℚ) - 1) =
    (q : ℚ) ^ (k + 1) - 1 := by
    simpa [mul_comm] using geom_sum_mul (q : ℚ) (k + 1)
  have hlt_mul : (∑ i ∈ s, ((q ^ i : ℕ) : ℚ)) * ((q : ℚ) - 1) < (q : ℚ) * ((q ^ k : ℕ) : ℚ) := by
    calc
      (∑ i ∈ s, ((q ^ i : ℕ) : ℚ)) * ((q : ℚ) - 1)
          ≤ (∑ i ∈ Finset.range (k + 1), (q : ℚ) ^ i) * ((q : ℚ) - 1) :=
            mul_le_mul_of_nonneg_right hle (le_of_lt hq1)
      _ = (q : ℚ) ^ (k + 1) - 1 := hgeom
      _ < (q : ℚ) ^ (k + 1) := by linarith
      _ = (q : ℚ) * ((q ^ k : ℕ) : ℚ) := by push_cast; rw [pow_succ']
  rw [div_mul_eq_mul_div, lt_div_iff₀ hq1]
  exact hlt_mul

-- Small group-theory helpers
theorem normal_map_of_surjective {G H : Type*} [Group G] [Group H]
    (N : Subgroup G) [hN : N.Normal] {f : G →* H} (hf : Function.Surjective f) :
    (N.map f).Normal := by
  constructor
  rintro _ ⟨x, hx, rfl⟩ y
  obtain ⟨g, rfl⟩ := hf y
  exact ⟨g * x * g⁻¹, hN.conj_mem x hx g, by simp⟩

theorem orderOf_dvd_card_of_mem {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} {x : G} (hx : x ∈ H) : orderOf x ∣ Nat.card H := by
  have : Fintype H := Fintype.ofFinite H
  have hord : orderOf (⟨x, hx⟩ : H) = orderOf x := (Subgroup.orderOf_coe ⟨x, hx⟩).symm
  rw [← hord]
  exact orderOf_dvd_natCard (⟨x, hx⟩ : H)

theorem normal_subgroupOf {G : Type*} [Group G] (N H : Subgroup G) [hN : N.Normal] :
    (N.subgroupOf H).Normal :=
  ⟨fun x hx y => hN.conj_mem x.val hx y.val⟩

theorem card_coset_union_eq_finset {Q : Type*} [Group Q] [Fintype Q]
    [DecidableEq Q] {J : Type*} (s : Finset J) (a : J → Q) (L : J → Subgroup Q)
    [∀ j, DecidablePred (· ∈ L j)] :
    Set.ncard (⋃ j ∈ s, a j • (L j : Set Q)) =
      (s.biUnion (fun j => (Finset.univ.filter (· ∈ L j)).image (a j * ·))).card := by
  have hset : (⋃ j ∈ s, a j • (L j : Set Q)) =
      ((s.biUnion (fun j => (Finset.univ.filter (· ∈ L j)).image (a j *
        ·)) : Finset Q) : Set Q) := by
    ext g
    simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, h, hh, rfl⟩; exact ⟨j, hj, h, hh, rfl⟩
    · rintro ⟨j, hj, h, hh, rfl⟩; exact ⟨j, hj, h, hh, rfl⟩
  rw [hset, Set.ncard_coe_finset]

-- ==============================================================================
-- SECTION 2: HALL PRIME-POWER TOWERS & THE 10-LINE COSET-UNION BOUND
-- ==============================================================================

/-- A finite group `Q` has a Hall prime-power tower (for some ordering of its prime divisors)
if either `|Q| = 1`, or `Q` has a normal Hall `q'`-subgroup `M ◁ Q` with `|Q ⧸ M| = q^e`
(`q` prime, `e > 0`, `q ∤ |M|`) such that `M` also has a Hall prime-power tower. -/
inductive HasHallTower.{u} : ∀ (Q : Type u) [Group Q] [Finite Q], Prop
  | one (Q : Type u) [Group Q] [Finite Q] (h : Nat.card Q = 1) : HasHallTower Q
  | step (Q : Type u) [Group Q] [Finite Q] (M : Subgroup Q) [M.Normal]
      (q e : ℕ) (hq : q.Prime) (he : 0 < e)
      (hQ : Nat.card (Q ⧸ M) = q ^ e) (hM : ¬ q ∣ Nat.card M)
      (ih : HasHallTower M) : HasHallTower Q

/-- Transfer `HasHallTower` along a group isomorphism `Q₁ ≃* Q₂`. -/
theorem hasHallTower_of_mulEquiv.{u, v} {Q₁ : Type u} {Q₂ : Type v}
    [Group Q₁] [Finite Q₁] [Group Q₂] [Finite Q₂]
    (e : Q₁ ≃* Q₂) (ht : HasHallTower Q₂) : HasHallTower Q₁ := by
  classical
  induction ht generalizing Q₁ with
  | one Q₂ h1 =>
    refine HasHallTower.one Q₁ ?_
    rw [Nat.card_congr e.toEquiv, h1]
  | step Q₂ M q k hq hk hQ hM _ ih =>
    let M₁ : Subgroup Q₁ := M.comap e.toMonoidHom
    have : M₁.Normal := Subgroup.Normal.comap ‹M.Normal› e.toMonoidHom
    let eM : M₁ ≃* M :=
      { toFun := fun x => ⟨e x.val, x.property⟩
        invFun := fun y => ⟨e.symm y.val, by simp [M₁, y.property]⟩
        left_inv := fun x => by ext; simp
        right_inv := fun y => by ext; simp
        map_mul' := fun x y => by ext; simp }
    have hcardM₁ : Nat.card M₁ = Nat.card M := Nat.card_congr eM.toEquiv
    have hcardQ₁ : Nat.card (Q₁ ⧸ M₁) = Nat.card (Q₂ ⧸ M) := by
      have h1 : Nat.card (Q₁ ⧸ M₁) * Nat.card M₁ = Nat.card Q₁ := by
        rw [← Subgroup.index_eq_card, mul_comm]; exact Subgroup.card_mul_index M₁
      have h2 : Nat.card (Q₂ ⧸ M) * Nat.card M = Nat.card Q₂ := by
        rw [← Subgroup.index_eq_card, mul_comm]; exact Subgroup.card_mul_index M
      have hG : Nat.card Q₁ = Nat.card Q₂ := Nat.card_congr e.toEquiv
      have hMpos : 0 < Nat.card M := Nat.card_pos
      apply Nat.eq_of_mul_eq_mul_right hMpos
      rw [← hcardM₁, h1, hG, hcardM₁, h2]
    refine HasHallTower.step Q₁ M₁ q k hq hk (hcardQ₁.trans hQ) (by rwa [hcardM₁]) ?_
    exact ih eM

open Classical in
private lemma hallTower_fiber_sum_bound.{u}
    {Q : Type u} [Group Q] [Fintype Q] (M : Subgroup Q) [M.Normal] [Fintype (Q ⧸ M)]
    (hM_ih : ∀ (s : Finset ℕ) (a : ℕ → M) (L : ℕ → Subgroup M),
      Set.InjOn (fun j => Nat.card (L j)) (s : Set ℕ) →
      (∑ j ∈ s, (Nat.card (L j) : ℚ)) ≤
        eulerProd (Nat.card M) * (Set.ncard (⋃ j ∈ s, a j • (L j : Set M)) : ℚ))
    {J : Type*} (s : Finset J) (a : J → Q) (L : J → Subgroup Q) :
    let π : Q →* Q ⧸ M := QuotientGroup.mk' M
    let dOf : J → ℕ := fun j => Nat.card ((L j).subgroupOf M)
    let Sx : Q ⧸ M → Finset ℕ := fun x =>
      (s.filter (fun j => x ∈ (Finset.univ.filter (· ∈ (L j).map π)).image (π (a j) * ·))).image dOf
    let W : Finset Q := s.biUnion (fun j => (Finset.univ.filter (· ∈ L j)).image (a j * ·))
    (∑ d ∈ s.image dOf,
      (d : ℚ) * ((Finset.univ.filter (fun x : Q ⧸ M => d ∈ Sx x)).card : ℚ)) ≤
      eulerProd (Nat.card M) * (W.card : ℚ) := by
  classical
  have : Fintype M := Fintype.ofFinite M
  intro π dOf Sx W
  have hfiber_bound : ∀ x : Q ⧸ M,
      (∑ d ∈ Sx x, (d : ℚ)) ≤ eulerProd (Nat.card M) * ((W.filter (fun g => π g =
        x)).card : ℚ) := by
    intro x
    by_cases hSx : Sx x = ∅
    · rw [hSx, Finset.sum_empty]
      exact mul_nonneg (le_of_lt (eulerProd_pos _)) (Nat.cast_nonneg _)
    · obtain ⟨rx, hrx⟩ := QuotientGroup.mk'_surjective M x
      have hex : ∀ d ∈ Sx x, ∃ j ∈ s, dOf j = d ∧
          ∃ g ∈ (Finset.univ.filter (· ∈ L j)).image (a j * ·), π g = x := by
        intro d hd
        rcases Finset.mem_image.mp hd with ⟨j, hjf, rfl⟩
        rcases Finset.mem_filter.mp hjf with ⟨hjs, hxj⟩
        rcases Finset.mem_image.mp hxj with ⟨y, hy, hyx⟩
        rcases (Finset.mem_filter.mp hy).2 with ⟨h, hh, rfl⟩
        refine ⟨j, hjs, rfl, a j * h, ?_, ?_⟩
        · exact Finset.mem_image.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ h, hh⟩, rfl⟩
        · rw [map_mul]; exact hyx
      obtain ⟨d₀, hd₀⟩ := Finset.ne_empty_iff_nonempty.mp hSx
      let j₀ : J := Classical.choose (hex d₀ hd₀)
      let jOf : ℕ → J := fun d => if h : d ∈ Sx x then Classical.choose (hex d h) else j₀
      have hjOf_mem : ∀ d (hd : d ∈ Sx x), jOf d ∈ s := fun d hd => by
        simp only [jOf, dite_eq_left hd]; exact (Classical.choose_spec (hex d hd)).1
      have hjOf_d : ∀ d (hd : d ∈ Sx x), dOf (jOf d) = d := fun d hd => by
        simp only [jOf, dite_eq_left hd]; exact (Classical.choose_spec (hex d hd)).2.1
      have hjOf_g : ∀ d (hd : d ∈ Sx x),
          ∃ g ∈ (Finset.univ.filter (· ∈ L (jOf d))).image (a (jOf d) * ·), π g = x :=
        fun d hd => by
          simp only [jOf, dite_eq_left hd]; exact (Classical.choose_spec (hex d hd)).2.2
      let repM : ℕ → M := fun d =>
        if h : d ∈ Sx x then
          ⟨rx⁻¹ * Classical.choose (hjOf_g d h), by
            rw [← QuotientGroup.eq_one_iff]
            change π (rx⁻¹ * Classical.choose (hjOf_g d h)) = 1
            rw [map_mul, map_inv, hrx, (Classical.choose_spec (hjOf_g d h)).2, inv_mul_cancel]⟩
        else 1
      let subM : ℕ → Subgroup M := fun d => (L (jOf d)).subgroupOf M
      have hinjM : Set.InjOn (fun d => Nat.card (subM d)) (Sx x : Set ℕ) := by
        intro d₁ hd₁ d₂ hd₂ heq
        dsimp only at heq
        have h1 : Nat.card (subM d₁) = d₁ := hjOf_d d₁ hd₁
        have h2 : Nat.card (subM d₂) = d₂ := hjOf_d d₂ hd₂
        omega
      have hihM := hM_ih (Sx x) repM subM hinjM
      rw [card_coset_union_eq_finset] at hihM
      have hsum_eq : (∑ d ∈ Sx x, (Nat.card (subM d) : ℚ)) = ∑ d ∈ Sx x, (d : ℚ) :=
        Finset.sum_congr rfl (fun d hd => by exact_mod_cast hjOf_d d hd)
      let UM : Finset M := (Sx x).biUnion (fun d => (Finset.univ.filter (· ∈ subM d)).image
        (repM d * ·))
      have hcard_le : UM.card ≤ (W.filter (fun g => π g = x)).card := by
        have hinj_map : Function.Injective (fun m : M => rx * (m : Q)) := fun m₁ m₂ heq =>
          Subtype.ext (mul_left_cancel heq)
        rw [← Finset.card_image_of_injective UM hinj_map]
        apply Finset.card_le_card
        intro g hg
        rcases Finset.mem_image.mp hg with ⟨m, hm, rfl⟩
        rcases Finset.mem_biUnion.mp hm with ⟨d, hd, hmd⟩
        rcases Finset.mem_image.mp hmd with ⟨k, hk, rfl⟩
        have hk_sub : (k : Q) ∈ L (jOf d) := (Finset.mem_filter.mp hk).2
        let g₀ := Classical.choose (hjOf_g d hd)
        have hg₀_mem : g₀ ∈ (Finset.univ.filter (· ∈ L (jOf d))).image (a (jOf d) * ·) :=
          (Classical.choose_spec (hjOf_g d hd)).1
        rcases Finset.mem_image.mp hg₀_mem with ⟨h₀, hh₀, hh₀_eq⟩
        have hh₀_L : h₀ ∈ L (jOf d) := (Finset.mem_filter.mp hh₀).2
        have hval : rx * ((repM d * k : M) : Q) = a (jOf d) * (h₀ * (k : Q)) := by
          change rx * ((repM d : Q) * (k : Q)) = _
          have hrep : (repM d : Q) = rx⁻¹ * g₀ := by simp [repM, dite_eq_left hd, g₀]
          rw [hrep, ← hh₀_eq]; group
        rw [Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · rw [Finset.mem_biUnion]
          refine ⟨jOf d, hjOf_mem d hd, Finset.mem_image.mpr ⟨h₀ * (k : Q), ?_, hval.symm⟩⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (L (jOf d)).mul_mem hh₀_L hk_sub⟩
        · have h1 : π ((repM d * k : M) : Q) = 1 :=
            (QuotientGroup.eq_one_iff _).mpr (repM d * k).property
          rw [map_mul, hrx, h1, mul_one]
      rw [hsum_eq] at hihM
      exact le_trans hihM (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard_le)
        (le_of_lt (eulerProd_pos _)))
  have hcardW : (∑ x : Q ⧸ M, (W.filter (fun g => π g = x)).card) = W.card := by
    simpa using (Finset.card_eq_sum_card_fiberwise (f := π) (s := W) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)).symm
  have hswap : (∑ x : Q ⧸ M, ∑ d ∈ Sx x, (d : ℚ)) =
      ∑ d ∈ s.image dOf, (d : ℚ) * ((Finset.univ.filter
        (fun x : Q ⧸ M => d ∈ Sx x)).card : ℚ) := by
    have hsubSx : ∀ x : Q ⧸ M, Sx x ⊆ s.image dOf := fun x =>
      Finset.image_subset_image (Finset.filter_subset _ _)
    calc
      ∑ x : Q ⧸ M, ∑ d ∈ Sx x, (d : ℚ)
          = ∑ x : Q ⧸ M, ∑ d ∈ s.image dOf, if d ∈ Sx x then (d : ℚ) else 0 := by
            apply Finset.sum_congr rfl; intro x _
            rw [← Finset.sum_filter]; congr 1; ext d
            simp only [Finset.mem_filter]
            exact ⟨fun hd => ⟨hsubSx x hd, hd⟩, fun h => h.2⟩
      _ = ∑ d ∈ s.image dOf, ∑ x : Q ⧸ M, if d ∈ Sx x then (d : ℚ) else 0 := Finset.sum_comm
      _ = ∑ d ∈ s.image dOf, (d : ℚ) * ((Finset.univ.filter
        (fun x : Q ⧸ M => d ∈ Sx x)).card : ℚ) := by
            apply Finset.sum_congr rfl; intro d _
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [← hswap]
  calc
    ∑ x : Q ⧸ M, ∑ d ∈ Sx x, (d : ℚ)
        ≤ ∑ x : Q ⧸ M, eulerProd (Nat.card M) * ((W.filter (fun g => π g = x)).card : ℚ) :=
          Finset.sum_le_sum (fun x _ => hfiber_bound x)
    _ = eulerProd (Nat.card M) * ∑ x : Q ⧸ M, ((W.filter (fun g => π g = x)).card : ℚ) := by
          rw [Finset.mul_sum]
    _ = eulerProd (Nat.card M) * (W.card : ℚ) := by congr 1; exact_mod_cast hcardW

/-- Internal `ℕ`-indexed version of `coset_union_bound_of_hasHallTower` (avoids universe mismatch on
    `ih`). -/
theorem coset_union_bound_of_hasHallTower_nat.{u}
    {Q : Type u} [Group Q] [Finite Q] (ht : HasHallTower Q) :
    ∀ (s : Finset ℕ) (a : ℕ → Q) (L : ℕ → Subgroup Q),
      Set.InjOn (fun j => Nat.card (L j)) (s : Set ℕ) →
      (∑ j ∈ s, (Nat.card (L j) : ℚ)) ≤
        eulerProd (Nat.card Q) * (Set.ncard (⋃ j ∈ s, a j • (L j : Set Q)) : ℚ) := by
  classical
  induction ht with
  | one Q h1 =>
    have : Fintype Q := Fintype.ofFinite Q
    intro s a L hinj
    rw [h1, eulerProd_one, one_mul, card_coset_union_eq_finset]
    by_cases hs : s = ∅
    · subst hs; simp
    · obtain ⟨j₀, hj₀⟩ := Finset.ne_empty_iff_nonempty.mp hs
      have hcard_one : ∀ j ∈ s, Nat.card (L j) = 1 := by
        intro j _
        have hpos : 0 < Nat.card (L j) := Nat.card_pos
        have hle : Nat.card (L j) ≤ Nat.card Q :=
          Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card (L j))
        omega
      have hs_sub : s = {j₀} := by
        ext j
        simp only [Finset.mem_singleton]
        constructor
        · intro hj
          exact hinj hj hj₀ ((hcard_one j hj).trans (hcard_one j₀ hj₀).symm)
        · rintro rfl; exact hj₀
      rw [hs_sub, Finset.sum_singleton, hcard_one j₀ hj₀]
      have hW_pos : 1 ≤ ((({j₀} : Finset ℕ).biUnion
          (fun j => (Finset.univ.filter (· ∈ L j)).image (a j * ·))).card) := by
        refine Finset.card_pos.mpr ⟨a j₀, ?_⟩
        rw [Finset.mem_biUnion]
        refine ⟨j₀, Finset.mem_singleton_self j₀, Finset.mem_image.mpr ⟨1, ?_, mul_one _⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ 1, (L j₀).one_mem⟩
      exact_mod_cast hW_pos
  | step Q M q e hq he hQ hM _ ih =>
    have : Fintype Q := Fintype.ofFinite Q
    have : Fintype M := Fintype.ofFinite M
    have : Fintype (Q ⧸ M) := Fintype.ofFinite (Q ⧸ M)
    intro s a L hinj
    rw [card_coset_union_eq_finset]
    let π : Q →* Q ⧸ M := QuotientGroup.mk' M
    let W : Finset Q := s.biUnion (fun j => (Finset.univ.filter (· ∈ L j)).image (a j * ·))
    let dOf (j : ℕ) : ℕ := Nat.card ((L j).subgroupOf M)
    let tOf (j : ℕ) : ℕ := Nat.card ((L j).map π)
    have hcard_fac : ∀ j, Nat.card (L j) = tOf j * dOf j := fun j =>
      card_eq_card_map_mul_card_subgroupOf M (L j)
    have ht_pow : ∀ j, ∃ k ≤ e, tOf j = q ^ k := by
      intro j
      have hdvd : tOf j ∣ q ^ e := by
        rw [← hQ]
        exact Subgroup.card_subgroup_dvd_card ((L j).map π)
      exact (Nat.dvd_prime_pow hq).mp hdvd
    let kOf (j : ℕ) : ℕ := Classical.choose (ht_pow j)
    have hkOf_spec : ∀ j, kOf j ≤ e ∧ tOf j = q ^ (kOf j) := fun j =>
      Classical.choose_spec (ht_pow j)
    let Sx (x : Q ⧸ M) : Finset ℕ :=
      (s.filter (fun j => x ∈ (Finset.univ.filter (· ∈ (L j).map π)).image (π (a j) * ·))).image dOf
    have hsum_all := hallTower_fiber_sum_bound M ih s a L
    have hgroup : (∑ j ∈ s, (Nat.card (L j) : ℚ)) ≤
        ((q : ℚ) / ((q : ℚ) - 1)) *
          ∑ d ∈ s.image dOf, (d : ℚ) * ((Finset.univ.filter
            (fun x : Q ⧸ M => d ∈ Sx x)).card : ℚ) := by
      have hpart : (∑ j ∈ s, (Nat.card (L j) : ℚ)) =
          ∑ d ∈ s.image dOf, ∑ j ∈ s.filter (fun j => dOf j = d), (Nat.card (L j) : ℚ) := by
        simpa using (Finset.sum_fiberwise_of_maps_to (s := s) (t := s.image dOf)
          (g := dOf) (fun j hj => Finset.mem_image_of_mem dOf hj)
            (fun j => (Nat.card (L j) : ℚ))).symm
      rw [hpart, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro d hd
      let Jd := s.filter (fun j => dOf j = d)
      have hJd_ne : Jd.Nonempty := by
        rcases Finset.mem_image.mp hd with ⟨j, hj, rfl⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨hj, rfl⟩⟩
      obtain ⟨jstar, hjstar_mem, hjstar_max⟩ := Finset.exists_max_image Jd kOf hJd_ne
      have hjstar_s : jstar ∈ s := (Finset.mem_filter.mp hjstar_mem).1
      have hjstar_d : dOf jstar = d := (Finset.mem_filter.mp hjstar_mem).2
      have hkinj : Set.InjOn kOf (Jd : Set ℕ) := by
        intro j₁ hj₁ j₂ hj₂ hkeq
        apply hinj (Finset.mem_filter.mp hj₁).1 (Finset.mem_filter.mp hj₂).1
        dsimp only
        rw [hcard_fac j₁, hcard_fac j₂, (hkOf_spec j₁).2, (hkOf_spec j₂).2, hkeq,
            (Finset.mem_filter.mp hj₁).2, (Finset.mem_filter.mp hj₂).2]
      have hgeom : (∑ j ∈ Jd, ((q ^ (kOf j) : ℕ) : ℚ)) ≤
          ((q : ℚ) / ((q : ℚ) - 1)) * ((q ^ (kOf jstar) : ℕ) : ℚ) := by
        rw [← Finset.sum_image (f := fun k => ((q ^ k : ℕ) : ℚ)) hkinj]
        refine le_of_lt (sum_prime_pow_lt hq.two_le ?_)
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
        exact hjstar_max j hj
      have hcnt : q ^ (kOf jstar) ≤ (Finset.univ.filter (fun x : Q ⧸ M => d ∈ Sx x)).card := by
        let Cstar : Finset (Q ⧸ M) :=
          (Finset.univ.filter (· ∈ (L jstar).map π)).image (π (a jstar) * ·)
        have hCstar_card : Cstar.card = q ^ (kOf jstar) := by
          rw [Finset.card_image_of_injective _ (mul_right_injective (π (a jstar))),
            ← (hkOf_spec jstar).2]
          simp [tOf, Nat.card_eq_fintype_card, Fintype.card_subtype]
        rw [← hCstar_card]
        apply Finset.card_le_card
        intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, Finset.mem_image.mpr
          ⟨jstar, Finset.mem_filter.mpr ⟨hjstar_s, hx⟩, hjstar_d⟩⟩
      have hsum_Jd : (∑ j ∈ Jd, (Nat.card (L j) : ℚ)) =
          (d : ℚ) * ∑ j ∈ Jd, ((q ^ (kOf j) : ℕ) : ℚ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [hcard_fac j, (hkOf_spec j).2, (Finset.mem_filter.mp hj).2, Nat.cast_mul, mul_comm]
      have hq_pos : (0 : ℚ) ≤ (q : ℚ) / ((q : ℚ) - 1) := by
        have : (1 : ℚ) < (q : ℚ) := by exact_mod_cast hq.one_lt
        have : (0 : ℚ) < (q : ℚ) - 1 := by linarith
        positivity
      rw [hsum_Jd]
      calc
        (d : ℚ) * ∑ j ∈ Jd, ((q ^ (kOf j) : ℕ) : ℚ)
            ≤ (d : ℚ) * (((q : ℚ) / ((q : ℚ) - 1)) * ((q ^ (kOf jstar) : ℕ) : ℚ)) :=
              mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg d)
        _ = ((q : ℚ) / ((q : ℚ) - 1)) * ((d : ℚ) * ((q ^ (kOf jstar) : ℕ) : ℚ)) := by ring
        _ ≤ ((q : ℚ) / ((q : ℚ) - 1)) *
              ((d : ℚ) * ((Finset.univ.filter (fun x : Q ⧸ M => d ∈ Sx x)).card : ℚ)) := by
              gcongr
    have hQcard : Nat.card Q = q ^ e * Nat.card M := by
      have := Subgroup.card_mul_index M
      rw [Subgroup.index_eq_card, hQ] at this; linarith
    have hcop : (q ^ e).Coprime (Nat.card M) :=
      (hq.coprime_iff_not_dvd.mpr hM).pow_left e
    have heuler : eulerProd (Nat.card Q) = ((q : ℚ) / ((q : ℚ) - 1)) * eulerProd (Nat.card M) := by
      rw [hQcard, eulerProd_mul_of_coprime (pow_ne_zero e hq.ne_zero)
          (ne_of_gt (Nat.card_pos (α := M))) hcop, eulerProd_prime_pow hq he]
    have hq_pos : (0 : ℚ) ≤ (q : ℚ) / ((q : ℚ) - 1) := by
      have : (1 : ℚ) < (q : ℚ) := by exact_mod_cast hq.one_lt
      have : (0 : ℚ) < (q : ℚ) - 1 := by linarith
      positivity
    calc
      ∑ j ∈ s, (Nat.card (L j) : ℚ)
          ≤ ((q : ℚ) / ((q : ℚ) - 1)) *
              ∑ d ∈ s.image dOf, (d : ℚ) * ((Finset.univ.filter
                (fun x : Q ⧸ M => d ∈ Sx x)).card : ℚ) :=
            hgroup
      _ ≤ ((q : ℚ) / ((q : ℚ) - 1)) * (eulerProd (Nat.card M) * (W.card : ℚ)) :=
            mul_le_mul_of_nonneg_left hsum_all hq_pos
      _ = eulerProd (Nat.card Q) * (W.card : ℚ) := by rw [heuler]; ring

/-- **Coset-Union Ratio Bound for Hall-Tower Groups (universe-polymorphic in `J`):**
For any Hall-tower group `Q` and any family of left cosets `{a_j L_j : j ∈ s}` with pairwise
distinct subgroup cardinalities `|L_j|`,
`∑_{j ∈ s} |L_j| ≤ eulerProd(|Q|) * |⋃_{j ∈ s} a_j L_j|`. -/
theorem coset_union_bound_of_hasHallTower.{u, w}
    {Q : Type u} [Group Q] [Finite Q] (ht : HasHallTower Q)
    {J : Type w} (s : Finset J) (a : J → Q) (L : J → Subgroup Q)
    (hinj : Set.InjOn (fun j => Nat.card (L j)) (s : Set J)) :
    (∑ j ∈ s, (Nat.card (L j) : ℚ)) ≤
      eulerProd (Nat.card Q) * (Set.ncard (⋃ j ∈ s, a j • (L j : Set Q)) : ℚ) := by
  classical
  by_cases hs : s = ∅
  · subst hs; simp
  · obtain ⟨j₀, hj₀⟩ := Finset.ne_empty_iff_nonempty.mp hs
    let f : J → ℕ := fun j => Nat.card (L j)
    let t : Finset ℕ := s.image f
    let invF : ℕ → J := fun n => if h : n ∈ t then Classical.choose (Finset.mem_image.mp h) else j₀
    have hinv_mem : ∀ n (hn : n ∈ t), invF n ∈ s ∧ f (invF n) = n := fun n hn => by
      simp only [invF, dite_eq_left hn]; exact Classical.choose_spec (Finset.mem_image.mp hn)
    have hinv_left : ∀ j ∈ s, invF (f j) = j := fun j hj => by
      have hmem : f j ∈ t := Finset.mem_image_of_mem f hj
      exact hinj (hinv_mem (f j) hmem).1 hj (hinv_mem (f j) hmem).2
    let a' : ℕ → Q := fun n => a (invF n)
    let L' : ℕ → Subgroup Q := fun n => L (invF n)
    have hinj' : Set.InjOn (fun n => Nat.card (L' n)) (t : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      have h1 : Nat.card (L' n₁) = n₁ := (hinv_mem n₁ hn₁).2
      have h2 : Nat.card (L' n₂) = n₂ := (hinv_mem n₂ hn₂).2
      dsimp only at heq
      exact h1.symm.trans (heq.trans h2)
    have hbound := coset_union_bound_of_hasHallTower_nat ht t a' L' hinj'
    have hsum : (∑ j ∈ s, (Nat.card (L j) : ℚ)) = ∑ n ∈ t, (Nat.card (L' n) : ℚ) := by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro j hj
      exact congrArg Nat.cast (congrArg (fun k => Nat.card (L k)) (hinv_left j hj).symm)
    have hunion : (⋃ j ∈ s, a j • (L j : Set Q)) = (⋃ n ∈ t, a' n • (L' n : Set Q)) := by
      ext g
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨j, hj, hg⟩
        refine ⟨f j, Finset.mem_image_of_mem f hj, ?_⟩
        simpa only [a', L', hinv_left j hj] using hg
      · rintro ⟨n, hn, hg⟩
        exact ⟨invF n, (hinv_mem n hn).1, hg⟩
    rw [hsum, hunion]
    exact hbound

/-- Strict version of `coset_union_bound_of_hasHallTower` when `s.Nonempty` and `1 < Nat.card Q`. -/
theorem coset_union_bound_strict_of_hasHallTower.{u}
    {Q : Type u} [Group Q] [Finite Q] (ht : HasHallTower Q) (hgt : 1 < Nat.card Q)
    {J : Type*} (s : Finset J) (hs : s.Nonempty) (a : J → Q) (L : J → Subgroup Q)
    (hinj : Set.InjOn (fun j => Nat.card (L j)) (s : Set J)) :
    (∑ j ∈ s, (Nat.card (L j) : ℚ)) <
      eulerProd (Nat.card Q) * (Set.ncard (⋃ j ∈ s, a j • (L j : Set Q)) : ℚ) := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  cases ht with
  | one _ h1 => omega
  | step _ M q e hq he hQ hM ih =>
    have : Fintype M := Fintype.ofFinite M
    have : Fintype (Q ⧸ M) := Fintype.ofFinite (Q ⧸ M)
    rw [card_coset_union_eq_finset]
    let π : Q →* Q ⧸ M := QuotientGroup.mk' M
    let W : Finset Q := s.biUnion (fun j => (Finset.univ.filter (· ∈ L j)).image (a j * ·))
    let dOf (j : J) : ℕ := Nat.card ((L j).subgroupOf M)
    let tOf (j : J) : ℕ := Nat.card ((L j).map π)
    have hcard_fac : ∀ j, Nat.card (L j) = tOf j * dOf j := fun j =>
      card_eq_card_map_mul_card_subgroupOf M (L j)
    have ht_pow : ∀ j, ∃ k ≤ e, tOf j = q ^ k := fun j =>
      (Nat.dvd_prime_pow hq).mp (by rw [← hQ]; exact Subgroup.card_subgroup_dvd_card ((L j).map π))
    let kOf (j : J) : ℕ := Classical.choose (ht_pow j)
    have hkOf_spec : ∀ j, kOf j ≤ e ∧ tOf j = q ^ (kOf j) := fun j =>
      Classical.choose_spec (ht_pow j)
    let Sx (x : Q ⧸ M) : Finset ℕ :=
      (s.filter (fun j => x ∈ (Finset.univ.filter (· ∈ (L j).map π)).image (π (a j) * ·))).image dOf
    have hsum_all := hallTower_fiber_sum_bound M (coset_union_bound_of_hasHallTower_nat ih) s a L
    have hgroup_lt : (∑ j ∈ s, (Nat.card (L j) : ℚ)) <
        ((q : ℚ) / ((q : ℚ) - 1)) *
          ∑ d ∈ s.image dOf, (d : ℚ) * ((Finset.univ.filter
            (fun x : Q ⧸ M => d ∈ Sx x)).card : ℚ) := by
      have hpart : (∑ j ∈ s, (Nat.card (L j) : ℚ)) =
          ∑ d ∈ s.image dOf, ∑ j ∈ s.filter (fun j => dOf j = d), (Nat.card (L j) : ℚ) := by
        simpa using (Finset.sum_fiberwise_of_maps_to (s := s) (t := s.image dOf)
          (g := dOf) (fun j hj => Finset.mem_image_of_mem dOf hj)
            (fun j => (Nat.card (L j) : ℚ))).symm
      rw [hpart, Finset.mul_sum]
      apply Finset.sum_lt_sum_of_nonempty (hs.image dOf)
      intro d hd
      let Jd := s.filter (fun j => dOf j = d)
      have hJd_ne : Jd.Nonempty := by
        rcases Finset.mem_image.mp hd with ⟨j, hj, rfl⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨hj, rfl⟩⟩
      obtain ⟨jstar, hjstar_mem, hjstar_max⟩ := Finset.exists_max_image Jd kOf hJd_ne
      have hjstar_s : jstar ∈ s := (Finset.mem_filter.mp hjstar_mem).1
      have hjstar_d : dOf jstar = d := (Finset.mem_filter.mp hjstar_mem).2
      have hd_pos : (0 : ℚ) < (d : ℚ) := by
        rw [← hjstar_d]; exact_mod_cast (Nat.card_pos (α := (L jstar).subgroupOf M))
      have hkinj : Set.InjOn kOf (Jd : Set J) := by
        intro j₁ hj₁ j₂ hj₂ hkeq
        apply hinj (Finset.mem_filter.mp hj₁).1 (Finset.mem_filter.mp hj₂).1
        dsimp only
        rw [hcard_fac j₁, hcard_fac j₂, (hkOf_spec j₁).2, (hkOf_spec j₂).2, hkeq,
            (Finset.mem_filter.mp hj₁).2, (Finset.mem_filter.mp hj₂).2]
      have hgeom : (∑ j ∈ Jd, ((q ^ (kOf j) : ℕ) : ℚ)) <
          ((q : ℚ) / ((q : ℚ) - 1)) * ((q ^ (kOf jstar) : ℕ) : ℚ) := by
        rw [← Finset.sum_image (f := fun k => ((q ^ k : ℕ) : ℚ)) hkinj]
        refine sum_prime_pow_lt hq.two_le ?_
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
        exact hjstar_max j hj
      have hcnt : q ^ (kOf jstar) ≤ (Finset.univ.filter (fun x : Q ⧸ M => d ∈ Sx x)).card := by
        let Cstar : Finset (Q ⧸ M) :=
          (Finset.univ.filter (· ∈ (L jstar).map π)).image (π (a jstar) * ·)
        have hCstar_card : Cstar.card = q ^ (kOf jstar) := by
          rw [Finset.card_image_of_injective _ (mul_right_injective (π (a jstar))),
            ← (hkOf_spec jstar).2]
          simp [tOf, Nat.card_eq_fintype_card, Fintype.card_subtype]
        rw [← hCstar_card]
        apply Finset.card_le_card
        intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, Finset.mem_image.mpr
          ⟨jstar, Finset.mem_filter.mpr ⟨hjstar_s, hx⟩, hjstar_d⟩⟩
      have hsum_Jd : (∑ j ∈ Jd, (Nat.card (L j) : ℚ)) =
          (d : ℚ) * ∑ j ∈ Jd, ((q ^ (kOf j) : ℕ) : ℚ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [hcard_fac j, (hkOf_spec j).2, (Finset.mem_filter.mp hj).2, Nat.cast_mul, mul_comm]
      have hq_pos : (0 : ℚ) ≤ (q : ℚ) / ((q : ℚ) - 1) := by
        have : (1 : ℚ) < (q : ℚ) := by exact_mod_cast hq.one_lt
        have : (0 : ℚ) < (q : ℚ) - 1 := by linarith
        positivity
      rw [hsum_Jd]
      calc
        (d : ℚ) * ∑ j ∈ Jd, ((q ^ (kOf j) : ℕ) : ℚ)
            < (d : ℚ) * (((q : ℚ) / ((q : ℚ) - 1)) * ((q ^ (kOf jstar) : ℕ) : ℚ)) :=
              mul_lt_mul_of_pos_left hgeom hd_pos
        _ = ((q : ℚ) / ((q : ℚ) - 1)) * ((d : ℚ) * ((q ^ (kOf jstar) : ℕ) : ℚ)) := by ring
        _ ≤ ((q : ℚ) / ((q : ℚ) - 1)) *
              ((d : ℚ) * ((Finset.univ.filter (fun x : Q ⧸ M => d ∈ Sx x)).card : ℚ)) := by
              gcongr
    have hQcard : Nat.card Q = q ^ e * Nat.card M := by
      have := Subgroup.card_mul_index M
      rw [Subgroup.index_eq_card, hQ] at this; linarith
    have hcop : (q ^ e).Coprime (Nat.card M) :=
      (hq.coprime_iff_not_dvd.mpr hM).pow_left e
    have heuler : eulerProd (Nat.card Q) = ((q : ℚ) / ((q : ℚ) - 1)) * eulerProd (Nat.card M) := by
      rw [hQcard, eulerProd_mul_of_coprime (pow_ne_zero e hq.ne_zero)
          (ne_of_gt (Nat.card_pos (α := M))) hcop, eulerProd_prime_pow hq he]
    have hq_pos : (0 : ℚ) ≤ (q : ℚ) / ((q : ℚ) - 1) := by
      have : (1 : ℚ) < (q : ℚ) := by exact_mod_cast hq.one_lt
      have : (0 : ℚ) < (q : ℚ) - 1 := by linarith
      positivity
    calc
      ∑ j ∈ s, (Nat.card (L j) : ℚ)
          < ((q : ℚ) / ((q : ℚ) - 1)) *
              ∑ d ∈ s.image dOf, (d : ℚ) * ((Finset.univ.filter
                (fun x : Q ⧸ M => d ∈ Sx x)).card : ℚ) :=
            hgroup_lt
      _ ≤ ((q : ℚ) / ((q : ℚ) - 1)) * (eulerProd (Nat.card M) * (W.card : ℚ)) :=
            mul_le_mul_of_nonneg_left hsum_all hq_pos
      _ = eulerProd (Nat.card Q) * (W.card : ℚ) := by rw [heuler]; ring

-- ==============================================================================
-- SECTION 3: GENERAL NORMAL p-GROUP DESCENT LEMMA (REUSED FOR Q1 AND Q2!)
-- ==============================================================================

open Classical in
private lemma pgroup_I2_nonempty.{u, v}
    {G : Type u} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (hQ : SatisfiesHS.{u, v} (G ⧸ N))
    {ι : Type v} [Fintype ι] (P : ExactCovering G ι) (hcard : 1 < Fintype.card ι)
    (hdistinct : ∀ i j : ι, i ≠ j → (P.parts i).index ≠ (P.parts j).index) :
    (Finset.univ.filter (fun i => ¬ N ≤ P.parts i)).Nonempty := by
  classical
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  by_contra hI₂_empty
  rw [Finset.not_nonempty_iff_eq_empty] at hI₂_empty
  have hall : ∀ i : ι, N ≤ P.parts i := by
    intro i; by_contra hni
    have : i ∈ Finset.univ.filter (fun i => ¬ N ≤ P.parts i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hni⟩
    rw [hI₂_empty] at this; exact Finset.notMem_empty i this
  let P' : ExactCovering (G ⧸ N) ι :=
    { parts := fun i => (P.parts i).map π
      reps := fun i => π (P.reps i)
      disjoint := by
        intro i _ j _ hij
        rw [Function.onFun, Set.disjoint_left]
        intro q hqi hqj
        rcases hqi with ⟨x, ⟨a, ha, rfl⟩, rfl⟩
        rcases hqj with ⟨y, ⟨b, hb, rfl⟩, hyq⟩
        change π (P.reps j) * π b = π (P.reps i) * π a at hyq
        have hmemN : (P.reps j * b)⁻¹ * (P.reps i * a) ∈ N := by
          rw [← QuotientGroup.eq_one_iff]
          change π ((P.reps j * b)⁻¹ * (P.reps i * a)) = 1
          rw [map_mul, map_inv, map_mul, map_mul, hyq, inv_mul_cancel]
        have h1 : P.reps i * a ∈ P.reps i • (P.parts i : Set G) := ⟨a, ha, rfl⟩
        have h2 : P.reps i * a ∈ P.reps j • (P.parts j : Set G) :=
          ⟨b * ((P.reps j * b)⁻¹ * (P.reps i * a)), (P.parts j).mul_mem hb (hall j hmemN), by
            change P.reps j * (b * ((P.reps j * b)⁻¹ * (P.reps i * a))) = P.reps i * a; group⟩
        exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i) (Set.mem_univ j) hij) h1 h2
      covers := by
        ext q; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        rcases QuotientGroup.mk'_surjective N q with ⟨g, rfl⟩
        have hg : g ∈ ⋃ i, P.reps i • (P.parts i : Set G) := by rw [P.covers]; trivial
        rcases Set.mem_iUnion.mp hg with ⟨i, a, ha, rfl⟩
        exact ⟨i, π a, ⟨a, ha, rfl⟩, (map_mul π _ _).symm⟩ }
  obtain ⟨i, j, hij, heq⟩ := hQ ι P' hcard
  have hidx : ∀ k : ι, (P.parts k).index = ((P.parts k).map π).index := by
    intro k
    have hk := index_mul_eq_quotient_mul_inter N (P.parts k)
    have htop : (P.parts k).subgroupOf N = ⊤ := by
      ext x; simp [Subgroup.mem_subgroupOf, hall k x.property]
    rw [htop, Subgroup.index_top, mul_one] at hk; exact hk
  exact hdistinct i j hij (by rw [hidx i, hidx j]; exact heq)

open Classical in
private lemma pgroup_fiber_sum_eq.{u, v}
    {G : Type u} [Group G] [Finite G] (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)]
    (p e : ℕ) (hp : p.Prime) (hN : Nat.card N = p ^ e)
    {ι : Type v} [Fintype ι] (P : ExactCovering G ι)
    (cOf : ι → ℕ)
    (hc_spec : ∀ j : ι, cOf j ≤ e ∧ ((P.parts j).subgroupOf N).index = p ^ (cOf j))
    (x : G ⧸ N) (j₀ : ι) (hj₀I₂ : j₀ ∈ Finset.univ.filter (fun i => ¬ N ≤ P.parts i))
    (hxj₀ : x ∈ (Finset.univ.filter (· ∈ (P.parts j₀).map (QuotientGroup.mk' N))).image
      (QuotientGroup.mk' N (P.reps j₀) * ·)) :
    let π : G →* G ⧸ N := QuotientGroup.mk' N
    let I₂ : Finset ι := Finset.univ.filter (fun i => ¬ N ≤ P.parts i)
    let hitI₂ : Finset ι := I₂.filter (fun j =>
      x ∈ (Finset.univ.filter (· ∈ (P.parts j).map π)).image (π (P.reps j) * ·))
    p ^ e = ∑ j ∈ hitI₂, p ^ (e - cOf j) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Fintype N := Fintype.ofFinite N
  intro π I₂ hitI₂
  let I₁ : Finset ι := Finset.univ.filter (fun i => N ≤ P.parts i)
  obtain ⟨rx, hrx⟩ := QuotientGroup.mk'_surjective N x
  let F : Finset G := Finset.univ.filter (fun g => π g = x)
  have hF_card : F.card = p ^ e := by
    have hset : F = (Finset.univ.filter (· ∈ N)).image (rx * ·) := by
      ext g
      simp only [F, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hπ
        refine ⟨rx⁻¹ * g, ?_, by group⟩
        rw [← QuotientGroup.eq_one_iff]
        change π (rx⁻¹ * g) = 1
        rw [map_mul, map_inv, hrx, hπ, inv_mul_cancel]
      · rintro ⟨n, hn, rfl⟩
        have h1 : π n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
        rw [map_mul, hrx, h1, mul_one]
    rw [hset, Finset.card_image_of_injective _ (mul_right_injective rx), ← hN,
        Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hno_I₁ : ∀ i ∈ I₁, ∀ g ∈ F, g ∉ P.reps i • (P.parts i : Set G) := by
    intro i hiI₁ g hgF hgi
    have hNi : N ≤ P.parts i := (Finset.mem_filter.mp hiI₁).2
    rcases Finset.mem_image.mp hxj₀ with ⟨y, hy, hyx⟩
    rcases (Finset.mem_filter.mp hy).2 with ⟨h, hh, rfl⟩
    have hg₀_pi : π (P.reps j₀ * h) = x := by rw [map_mul]; exact hyx
    have hdiffN : g⁻¹ * (P.reps j₀ * h) ∈ N := by
      rw [← QuotientGroup.eq_one_iff]
      change π (g⁻¹ * (P.reps j₀ * h)) = 1
      rw [map_mul, map_inv, (Finset.mem_filter.mp hgF).2, hg₀_pi, inv_mul_cancel]
    rcases hgi with ⟨a, ha, hga⟩
    change P.reps i * a = g at hga
    have h1 : P.reps j₀ * h ∈ P.reps i • (P.parts i : Set G) :=
      ⟨a * (g⁻¹ * (P.reps j₀ * h)), (P.parts i).mul_mem ha (hNi hdiffN), by
        change P.reps i * (a * (g⁻¹ * (P.reps j₀ * h))) = P.reps j₀ * h
        rw [← mul_assoc, hga]; group⟩
    have h2 : P.reps j₀ * h ∈ P.reps j₀ • (P.parts j₀ : Set G) := ⟨h, hh, rfl⟩
    have hij : i ≠ j₀ := by
      intro heq; subst heq; exact (Finset.mem_filter.mp hj₀I₂).2 hNi
    exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i) (Set.mem_univ j₀) hij) h1 h2
  have hF_part : F = hitI₂.biUnion (fun j =>
      ((Finset.univ.filter (· ∈ P.parts j)).image (P.reps j * ·)).filter (fun g => π g = x)) := by
    ext g
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_image]
    constructor
    · intro hπ
      have hcov : g ∈ ⋃ i, P.reps i • (P.parts i : Set G) := by rw [P.covers]; trivial
      rcases Set.mem_iUnion.mp hcov with ⟨j, h, hh, hgh⟩
      have hjI₂ : j ∈ I₂ := by
        by_contra hnj
        have hjI₁ : j ∈ I₁ := by
          simp only [I₁, I₂, Finset.mem_filter, Finset.mem_univ, true_and] at hnj ⊢
          exact of_not_not hnj
        exact hno_I₁ j hjI₁ g (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hπ⟩) ⟨h, hh, hgh⟩
      refine ⟨j, Finset.mem_filter.mpr ⟨hjI₂, ?_⟩, ⟨h, hh, hgh⟩, hπ⟩
      refine Finset.mem_image.mpr ⟨π h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨h, hh, rfl⟩⟩, ?_⟩
      change P.reps j * h = g at hgh
      rw [← map_mul, hgh, hπ]
    · rintro ⟨_, _, _, hπ⟩; exact hπ
  rw [← hF_card, hF_part, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro j hj
    have hxj := (Finset.mem_filter.mp hj).2
    rcases Finset.mem_image.mp hxj with ⟨y, hy, hyx⟩
    rcases (Finset.mem_filter.mp hy).2 with ⟨h₀, hh₀, rfl⟩
    have hset : ((Finset.univ.filter (· ∈ P.parts j)).image (P.reps j *
      ·)).filter (fun g => π g = x) =
        (Finset.univ.filter (· ∈ (P.parts j).subgroupOf N)).image (fun n : N => P.reps j * h₀ *
          (n : G)) := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h, hh, rfl⟩, hπ⟩
        have hmemN : h₀⁻¹ * h ∈ N := by
          rw [← QuotientGroup.eq_one_iff]
          change π (h₀⁻¹ * h) = 1
          have h1 : π (P.reps j) * π h₀ = x := hyx
          have h2 : π (P.reps j) * π h = x := by rw [← map_mul]; exact hπ
          have h3 : π h₀ = π h := mul_left_cancel (h1.trans h2.symm)
          rw [map_mul, map_inv, h3, inv_mul_cancel]
        refine ⟨⟨h₀⁻¹ * h, hmemN⟩, (P.parts j).mul_mem ((P.parts j).inv_mem hh₀) hh, ?_⟩
        change P.reps j * h₀ * (h₀⁻¹ * h) = P.reps j * h; group
      · rintro ⟨n, hn, rfl⟩
        refine ⟨⟨h₀ * (n : G), (P.parts j).mul_mem hh₀ hn, by group⟩, ?_⟩
        have h1 : π (n : G) = 1 := (QuotientGroup.eq_one_iff _).mpr n.property
        rw [map_mul, map_mul, h1, mul_one]; exact hyx
    rw [hset, Finset.card_image_of_injective _ (fun n₁ n₂ heq => Subtype.ext (mul_left_cancel heq))]
    have hcard_inter : Nat.card ((P.parts j).subgroupOf N) = p ^ (e - cOf j) := by
      have hmul := Subgroup.index_mul_card ((P.parts j).subgroupOf N)
      rw [(hc_spec j).2, hN] at hmul
      have hpow : p ^ cOf j * p ^ (e - cOf j) = p ^ e := by
        rw [← pow_add, Nat.add_sub_of_le (hc_spec j).1]
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (cOf j)) (hmul.trans hpow.symm)
    rw [← hcard_inter, Nat.card_eq_fintype_card, Fintype.card_subtype]
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro g hgi hgj
    have h1 := (Finset.mem_filter.mp hgi).1
    have h2 := (Finset.mem_filter.mp hgj).1
    rcases Finset.mem_image.mp h1 with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨b, hb, hba⟩
    exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i) (Set.mem_univ j) hij)
      ⟨a, (Finset.mem_filter.mp ha).2, rfl⟩ ⟨b, (Finset.mem_filter.mp hb).2, hba⟩

/-- **Normal `p`-Group Descent Lemma:**
If `N ◁ G` has prime-power order `p^e` (`e > 0`), `G ⧸ N` satisfies Herzog–Schönheim,
and every nonempty family of cosets `{a_j L_j}` in `G ⧸ N` with pairwise distinct subgroup
cardinalities satisfies `∑ |L_j| < p * |⋃ a_j L_j|`, then `G` satisfies Herzog–Schönheim. -/
theorem satisfiesHS_of_normal_pgroup_and_bound.{u, v}
    {G : Type u} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (p e : ℕ) (hp : p.Prime) (_he : 0 < e) (hN : Nat.card N = p ^ e)
    (hQ : SatisfiesHS.{u, v} (G ⧸ N))
    (hunion : ∀ {ι : Type v} (J : Finset ι) (a : ι → G ⧸ N) (L : ι → Subgroup (G ⧸ N)),
      J.Nonempty → Set.InjOn (fun j => Nat.card (L j)) (J : Set ι) →
      (∑ j ∈ J, (Nat.card (L j) : ℚ)) <
        (p : ℚ) * (Set.ncard (⋃ j ∈ J, a j • (L j : Set (G ⧸ N))) : ℚ)) :
    SatisfiesHS.{u, v} G := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Fintype N := Fintype.ofFinite N
  have : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  intro ι _ P hcard
  by_contra hdistinct
  push Not at hdistinct
  let I₂ : Finset ι := Finset.univ.filter (fun i => ¬ N ≤ P.parts i)
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  have hI₂_ne : I₂.Nonempty := pgroup_I2_nonempty N hQ P hcard hdistinct
  have hc_ex : ∀ j : ι, ∃ c ≤ e, ((P.parts j).subgroupOf N).index = p ^ c := by
    intro j
    have hdvd : ((P.parts j).subgroupOf N).index ∣ p ^ e := by
      rw [← hN]
      exact ⟨Nat.card ((P.parts j).subgroupOf N), (Subgroup.index_mul_card _).symm⟩
    exact (Nat.dvd_prime_pow hp).mp hdvd
  let cOf (j : ι) : ℕ := Classical.choose (hc_ex j)
  have hc_spec : ∀ j : ι, cOf j ≤ e ∧ ((P.parts j).subgroupOf N).index = p ^ (cOf j) :=
    fun j => Classical.choose_spec (hc_ex j)
  have hc_pos : ∀ j ∈ I₂, 1 ≤ cOf j := by
    intro j hj
    by_contra h0
    have hcz : cOf j = 0 := by omega
    have hind1 : ((P.parts j).subgroupOf N).index = 1 := by rw [(hc_spec j).2, hcz, pow_zero]
    have htop : (P.parts j).subgroupOf N = ⊤ := Subgroup.index_eq_one.mp hind1
    have hNj : N ≤ P.parts j := fun x hx => by
      have : (⟨x, hx⟩ : N) ∈ (P.parts j).subgroupOf N := by rw [htop]; trivial
      exact this
    exact (Finset.mem_filter.mp hj).2 hNj
  obtain ⟨jmax, hjmax_mem, hjmax_max⟩ := Finset.exists_max_image I₂ cOf hI₂_ne
  let cstar : ℕ := cOf jmax
  have hcstar_pos : 1 ≤ cstar := hc_pos jmax hjmax_mem
  have hcstar_le : cstar ≤ e := (hc_spec jmax).1
  let J : Finset ι := I₂.filter (fun j => cOf j = cstar)
  have hJ_ne : J.Nonempty := ⟨jmax, Finset.mem_filter.mpr ⟨hjmax_mem, rfl⟩⟩
  let LOf (j : ι) : Subgroup (G ⧸ N) := (P.parts j).map π
  let aOf (j : ι) : G ⧸ N := π (P.reps j)
  let W : Finset (G ⧸ N) := J.biUnion (fun j => (Finset.univ.filter (· ∈ LOf j)).image (aOf j * ·))
  have hinj_J : Set.InjOn (fun j => Nat.card (LOf j)) (J : Set ι) := by
    intro j₁ hj₁ j₂ hj₂ hceq
    dsimp only at hceq
    by_contra hne
    have hc₁ : cOf j₁ = cstar := (Finset.mem_filter.mp hj₁).2
    have hc₂ : cOf j₂ = cstar := (Finset.mem_filter.mp hj₂).2
    have hq₁ := Subgroup.index_mul_card (LOf j₁)
    have hq₂ := Subgroup.index_mul_card (LOf j₂)
    have hpos : 0 < Nat.card (LOf j₁) := Nat.card_pos
    have hq_eq : (LOf j₁).index = (LOf j₂).index := by
      apply Nat.eq_of_mul_eq_mul_right hpos
      rw [hq₁, ← hq₂, hceq]
    have hn_eq : (P.parts j₁).index = (P.parts j₂).index := by
      rw [index_mul_eq_quotient_mul_inter N (P.parts j₁),
          index_mul_eq_quotient_mul_inter N (P.parts j₂)]
      rw [(hc_spec j₁).2, (hc_spec j₂).2, hc₁, hc₂]
      exact congrArg (· * p ^ cstar) hq_eq
    exact hdistinct j₁ j₂ hne hn_eq
  have hcov_ge_p : ∀ x ∈ W,
      p ≤ (J.filter (fun j => x ∈ (Finset.univ.filter (· ∈ LOf j)).image (aOf j * ·))).card := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨j₀, hj₀J, hxj₀⟩
    have hj₀I₂ : j₀ ∈ I₂ := (Finset.mem_filter.mp hj₀J).1
    let hitI₂ : Finset ι :=
      I₂.filter (fun j => x ∈ (Finset.univ.filter (· ∈ LOf j)).image (aOf j * ·))
    have hF_sum : p ^ e = ∑ j ∈ hitI₂, p ^ (e - cOf j) :=
      pgroup_fiber_sum_eq N p e hp hN P cOf hc_spec x j₀ hj₀I₂ hxj₀
    let hitJ : Finset ι := hitI₂.filter (fun j => cOf j = cstar)
    let hitLt : Finset ι := hitI₂.filter (fun j => cOf j ≠ cstar)
    have hhitJ_eq : hitJ = J.filter (fun j => x ∈ (Finset.univ.filter (· ∈ LOf j)).image (aOf j *
      ·)) := by
      ext j; simp only [hitJ, hitI₂, J, Finset.mem_filter]; tauto
    have hsplit_sum : ∑ j ∈ hitI₂, p ^ (e - cOf j) =
        (∑ _j ∈ hitJ, p ^ (e - cstar)) + ∑ j ∈ hitLt, p ^ (e - cOf j) := by
      rw [← Finset.sum_filter_add_sum_filter_not hitI₂ (fun j => cOf j = cstar)]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj; rw [(Finset.mem_filter.mp hj).2]
    have hdiv_sum : p ^ cstar = hitJ.card + ∑ j ∈ hitLt, p ^ (cstar - cOf j) := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (e - cstar))
      calc
        p ^ (e - cstar) * p ^ cstar = p ^ e := by rw [← pow_add, Nat.sub_add_cancel hcstar_le]
        _ = (∑ _j ∈ hitJ, p ^ (e - cstar)) + ∑ j ∈ hitLt, p ^ (e - cOf j) := by
            rw [hF_sum, hsplit_sum]
        _ = p ^ (e - cstar) * hitJ.card +
            p ^ (e - cstar) * ∑ j ∈ hitLt, p ^ (cstar - cOf j) := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm, Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro j hj
            have hjI₂ : j ∈ I₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
            have hle_c : cOf j ≤ cstar := hjmax_max j hjI₂
            rw [← pow_add]
            congr 1
            omega
        _ = p ^ (e - cstar) * (hitJ.card + ∑ j ∈ hitLt, p ^ (cstar - cOf j)) := by ring
    have hp_dvd_lhs : p ∣ p ^ cstar := dvd_pow_self p (by omega)
    have hp_dvd_lt : p ∣ ∑ j ∈ hitLt, p ^ (cstar - cOf j) := by
      apply Finset.dvd_sum
      intro j hj
      have hjI₂ : j ∈ I₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
      have hle_c : cOf j ≤ cstar := hjmax_max j hjI₂
      have hne_c : cOf j ≠ cstar := (Finset.mem_filter.mp hj).2
      exact dvd_pow_self p (by omega)
    have hp_dvd_hitJ : p ∣ hitJ.card := (Nat.dvd_add_left hp_dvd_lt).mp (hdiv_sum ▸ hp_dvd_lhs)
    have hhitJ_pos : 0 < hitJ.card := by
      refine Finset.card_pos.mpr ⟨j₀, ?_⟩
      rw [hhitJ_eq]
      exact Finset.mem_filter.mpr ⟨hj₀J, hxj₀⟩
    rw [← hhitJ_eq]
    exact Nat.le_of_dvd hhitJ_pos hp_dvd_hitJ
  have hdouble : (p : ℚ) * (W.card : ℚ) ≤ ∑ j ∈ J, (Nat.card (LOf j) : ℚ) := by
    have hnat : p * W.card ≤ ∑ j ∈ J, Nat.card (LOf j) := by
      calc
        p * W.card = ∑ _x ∈ W, p := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ W, (J.filter (fun j => x ∈ (Finset.univ.filter (· ∈ LOf j)).image (aOf j *
          ·))).card :=
              Finset.sum_le_sum hcov_ge_p
        _ = ∑ j ∈ J, (W.filter (fun x => x ∈ (Finset.univ.filter (· ∈ LOf j)).image (aOf j *
          ·))).card := by
              simp_rw [Finset.card_filter]
              exact Finset.sum_comm
        _ = ∑ j ∈ J, Nat.card (LOf j) := by
              apply Finset.sum_congr rfl
              intro j hj
              have hsub : (Finset.univ.filter (· ∈ LOf j)).image (aOf j * ·) ⊆ W :=
                Finset.subset_biUnion_of_mem (fun k => (Finset.univ.filter (· ∈ LOf k)).image
                  (aOf k * ·)) hj
              have heq_f : W.filter (fun x => x ∈ (Finset.univ.filter (· ∈ LOf j)).image (aOf j *
                ·)) =
                  (Finset.univ.filter (· ∈ LOf j)).image (aOf j * ·) := by
                ext x; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hx => hsub hx
              rw [heq_f, Finset.card_image_of_injective _ (mul_right_injective (aOf j)),
                  Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact_mod_cast hnat
  have hlt := hunion J aOf LOf hJ_ne hinj_J
  rw [card_coset_union_eq_finset] at hlt
  exact not_lt_of_ge hdouble hlt

-- ==============================================================================
-- SECTION 4: THEOREM Q1 — ALL FINITE SUPERSOLVABLE GROUPS SATISFY HS!
-- ==============================================================================

/-- A finite group `G` has a normal Sylow tower of supersolvable type if either `|G| = 1`,
or for some prime `p` larger than all prime divisors of `|G ⧸ P|`, `G` has a normal Sylow
`p`-subgroup `P ◁ G` such that `G ⧸ P` also has a supersolvable tower. -/
inductive HasSupersolvableTower.{u} : ∀ (G : Type u) [Group G] [Finite G], Prop
  | one (G : Type u) [Group G] [Finite G] (h : Nat.card G = 1) : HasSupersolvableTower G
  | step (G : Type u) [Group G] [Finite G] (P : Subgroup G) [P.Normal]
      (p e : ℕ) (hp : p.Prime) (he : 0 < e)
      (hP : Nat.card P = p ^ e)
      (hQ_lt : ∀ q ∈ (Nat.card (G ⧸ P)).primeFactors, q < p)
      (ih : HasSupersolvableTower (G ⧸ P)) : HasSupersolvableTower G

end QuotientHS

end

end Papers.herzog_schonheim_almost_simple
