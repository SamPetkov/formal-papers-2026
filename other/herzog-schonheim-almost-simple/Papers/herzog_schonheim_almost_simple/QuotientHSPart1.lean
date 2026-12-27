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

public import Papers.herzog_schonheim_almost_simple.SupersolvableHSPart2

/-!
# Subgroups of a product of the symmetric group on four letters with a cyclic group

Theorem Q2 handles this second family directly. Together with Theorem Q1,
it proves the Herzog–Schönheim property for groups satisfying CFSGOutEmbedding.
Applying this conclusion to all outer quotients requires a separate classification input.
-/

namespace Papers.herzog_schonheim_almost_simple

@[expose] public section

open scoped Pointwise BigOperators

namespace QuotientHS

open CosetFiberHS

-- ==============================================================================
-- SECTION 5: THEOREM Q2 — ALL SUBGROUPS Q ≤ S₄ × C (C FINITE CYCLIC) SATISFY HS!
-- ==============================================================================

/-- Local helper: `x ^ Nat.card G = 1` in any finite group. -/
theorem pow_natCard_eq_one {G : Type*} [Group G] [Finite G] (x : G) :
    x ^ Nat.card G = 1 := by
  have : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]
  exact pow_card_eq_one

/-- Specialized geometric sum bound for `q = 2`. -/
theorem sum_two_pow_lt {k : ℕ} {s : Finset ℕ} (hs : ∀ i ∈ s, i ≤ k) :
    (∑ i ∈ s, ((2 ^ i : ℕ) : ℚ)) < 2 * ((2 ^ k : ℕ) : ℚ) := by
  have hlt := sum_prime_pow_lt (q := 2) (k := k) (by decide) hs
  have h2 : ((2 : ℕ) : ℚ) / (((2 : ℕ) : ℚ) - 1) = 2 := by norm_num
  rwa [h2] at hlt

/-- Specialized geometric sum bound for `q = 3`. -/
theorem sum_three_pow_le {k : ℕ} {s : Finset ℕ} (hs : ∀ i ∈ s, i ≤ k) :
    (∑ i ∈ s, ((3 ^ i : ℕ) : ℚ)) ≤ (3 : ℚ) / 2 * ((3 ^ k : ℕ) : ℚ) := by
  have hlt := sum_prime_pow_lt (q := 3) (k := k) (by decide) hs
  have h3 : ((3 : ℕ) : ℚ) / (((3 : ℕ) : ℚ) - 1) = (3 : ℚ) / 2 := by norm_num
  rw [h3] at hlt
  exact le_of_lt hlt

/-- Divisibility of subgroup cardinalities from inclusion. -/
theorem card_dvd_of_le {G : Type*} [Group G]
    {A B : Subgroup G} (h : A ≤ B) : Nat.card A ∣ Nat.card B := by
  have heq : Nat.card (A.subgroupOf B) = Nat.card A := Nat.card_congr
    { toFun := fun x => ⟨x.val.val, x.property⟩
      invFun := fun y => ⟨⟨y.val, h y.property⟩, y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← heq]
  exact Subgroup.card_subgroup_dvd_card (A.subgroupOf B)

/-- Cardinality of an intersection of two left cosets is bounded by `gcd(|L₁|, |L₂|)`. -/
theorem card_coset_inter_le_gcd {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (a b : G) (L₁ L₂ : Subgroup G) [DecidablePred (· ∈ L₁)] [DecidablePred (· ∈ L₂)] :
    (((Finset.univ.filter (· ∈ L₁)).image (a * ·)) ∩
      ((Finset.univ.filter (· ∈ L₂)).image (b * ·))).card ≤
      Nat.gcd (Nat.card L₁) (Nat.card L₂) := by
  classical
  let C₁ : Finset G := (Finset.univ.filter (· ∈ L₁)).image (a * ·)
  let C₂ : Finset G := (Finset.univ.filter (· ∈ L₂)).image (b * ·)
  by_cases hne : (C₁ ∩ C₂).Nonempty
  · obtain ⟨x, hx⟩ := hne
    rcases Finset.mem_inter.mp hx with ⟨hx₁, hx₂⟩
    rcases Finset.mem_image.mp hx₁ with ⟨u₁, hu₁, hu₁_eq⟩
    rcases Finset.mem_image.mp hx₂ with ⟨u₂, hu₂, hu₂_eq⟩
    have hu₁_L : u₁ ∈ L₁ := (Finset.mem_filter.mp hu₁).2
    have hu₂_L : u₂ ∈ L₂ := (Finset.mem_filter.mp hu₂).2
    have hset : C₁ ∩ C₂ = (Finset.univ.filter (· ∈ L₁ ⊓ L₂)).image (x * ·) := by
      ext g
      simp only [C₁, C₂, Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Subgroup.mem_inf]
      constructor
      · rintro ⟨⟨h₁, hh₁, rfl⟩, ⟨h₂, hh₂, hh₂_eq⟩⟩
        refine ⟨x⁻¹ * (a * h₁), ⟨?_, ?_⟩, by group⟩
        · rw [← hu₁_eq]
          have h1 : (a * u₁)⁻¹ * (a * h₁) = u₁⁻¹ * h₁ := by group
          rw [h1]; exact L₁.mul_mem (L₁.inv_mem hu₁_L) hh₁
        · rw [← hu₂_eq, ← hh₂_eq]
          have h2 : (b * u₂)⁻¹ * (b * h₂) = u₂⁻¹ * h₂ := by group
          rw [h2]; exact L₂.mul_mem (L₂.inv_mem hu₂_L) hh₂
      · rintro ⟨h, ⟨hh₁, hh₂⟩, rfl⟩
        refine ⟨⟨u₁ * h, L₁.mul_mem hu₁_L hh₁, ?_⟩, ⟨u₂ * h, L₂.mul_mem hu₂_L hh₂, ?_⟩⟩
        · rw [← hu₁_eq]; group
        · rw [← hu₂_eq]; group
    have hcard : (C₁ ∩ C₂).card = Nat.card (L₁ ⊓ L₂ : Subgroup G) := by
      rw [hset, Finset.card_image_of_injective _ (mul_right_injective x),
          Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hcard]
    have hdvd : Nat.card (L₁ ⊓ L₂ : Subgroup G) ∣ Nat.gcd (Nat.card L₁) (Nat.card L₂) :=
      Nat.dvd_gcd (card_dvd_of_le inf_le_left) (card_dvd_of_le inf_le_right)
    have hgcd_pos : 0 < Nat.gcd (Nat.card L₁) (Nat.card L₂) :=
      Nat.gcd_pos_of_pos_left _ (Nat.card_pos (α := L₁))
    exact Nat.le_of_dvd hgcd_pos hdvd
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Greedy inclusion-exclusion lower bound (in `ℕ`, zero underflow):
`∑_{k < m} |C k| ≤ |⋃_{k < m} C k| + ∑_{k < m} ∑_{i < k} |C i ∩ C k|`. -/
theorem sum_card_le_card_biUnion_add_inter {α : Type*} [DecidableEq α]
    (C : ℕ → Finset α) (m : ℕ) :
    (∑ k ∈ Finset.range m, (C k).card) ≤
      ((Finset.range m).biUnion C).card +
        ∑ k ∈ Finset.range m, ∑ i ∈ Finset.range k, (C i ∩ C k).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_add_one, Finset.biUnion_insert]
    have hstep : ((Finset.range m).biUnion C).card + (C m).card ≤
        (C m ∪ (Finset.range m).biUnion C).card +
          ∑ i ∈ Finset.range m, (C i ∩ C m).card := by
      have hunion := Finset.card_union_add_card_inter (C m) ((Finset.range m).biUnion C)
      have hinter_eq : C m ∩ (Finset.range m).biUnion C =
          (Finset.range m).biUnion (fun i => C i ∩ C m) := by
        ext x; simp only [Finset.mem_inter, Finset.mem_biUnion]; tauto
      have hinter_le : (C m ∩ (Finset.range m).biUnion C).card ≤
          ∑ i ∈ Finset.range m, (C i ∩ C m).card := by
        rw [hinter_eq]; exact Finset.card_biUnion_le
      omega
    omega

/-- Coset-union bound `< 3 * |W|` for any finite `2`-group (in fact `< 2 * |W|`). -/
theorem coset_union_bound_lt_three_of_card_two_pow {G : Type*} [Group G] [Finite G]
    {r : ℕ} (hG : Nat.card G = 2 ^ r)
    {J : Type*} (s : Finset J) (hs : s.Nonempty) (a : J → G) (L : J → Subgroup G)
    (hinj : Set.InjOn (fun j => Nat.card (L j)) (s : Set J)) :
    (∑ j ∈ s, (Nat.card (L j) : ℚ)) <
      3 * (Set.ncard (⋃ j ∈ s, a j • (L j : Set G)) : ℚ) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  rw [card_coset_union_eq_finset]
  let W : Finset G := s.biUnion (fun j => (Finset.univ.filter (· ∈ L j)).image (a j * ·))
  have hpow : ∀ j, ∃ k ≤ r, Nat.card (L j) = 2 ^ k := fun j =>
    (Nat.dvd_prime_pow Nat.prime_two).mp (hG ▸ Subgroup.card_subgroup_dvd_card (L j))
  let kOf (j : J) : ℕ := Classical.choose (hpow j)
  have hk_spec : ∀ j, Nat.card (L j) = 2 ^ (kOf j) := fun j => (Classical.choose_spec (hpow j)).2
  obtain ⟨jmax, hjmax_s, hjmax_max⟩ := Finset.exists_max_image s kOf hs
  have hkinj : Set.InjOn kOf (s : Set J) := fun j₁ hj₁ j₂ hj₂ heq =>
    hinj hj₁ hj₂ (by dsimp only; rw [hk_spec j₁, hk_spec j₂, heq])
  have hsum_lt : (∑ j ∈ s, (Nat.card (L j) : ℚ)) < 2 * ((2 ^ (kOf jmax) : ℕ) : ℚ) := by
    have hcast : (∑ j ∈ s, (Nat.card (L j) : ℚ)) = ∑ j ∈ s, ((2 ^ (kOf j) : ℕ) : ℚ) :=
      Finset.sum_congr rfl (fun j _ => by rw [hk_spec j])
    rw [hcast, ← Finset.sum_image (f := fun k => ((2 ^ k : ℕ) : ℚ)) hkinj]
    exact sum_two_pow_lt (fun k hk => by
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      exact hjmax_max j hj)
  have hW_ge : 2 ^ (kOf jmax) ≤ W.card := by
    have hsub : (Finset.univ.filter (· ∈ L jmax)).image (a jmax * ·) ⊆ W :=
      Finset.subset_biUnion_of_mem (fun k => (Finset.univ.filter (· ∈ L k)).image (a k * ·)) hjmax_s
    calc 2 ^ (kOf jmax) = Nat.card (L jmax) := (hk_spec jmax).symm
      _ = ((Finset.univ.filter (· ∈ L jmax)).image (a jmax * ·)).card := by
            rw [Finset.card_image_of_injective _ (mul_right_injective (a jmax)),
                Nat.card_eq_fintype_card, Fintype.card_subtype]
      _ ≤ W.card := Finset.card_le_card hsub
  have hW_q : ((2 ^ (kOf jmax) : ℕ) : ℚ) ≤ (W.card : ℚ) := by exact_mod_cast hW_ge
  have hpos : (0 : ℚ) < ((2 ^ (kOf jmax) : ℕ) : ℚ) := by positivity
  linarith

/-- **5-Line Coset-Union Bound for Any Group of Order `3 * 2^r`:**
For any finite group `G` of order `3 * 2^r` and any nonempty distinct-size coset family
`{a_j L_j : j ∈ s}`, `∑_{j ∈ s} |L_j| < 3 * |⋃_{j ∈ s} a_j L_j|`. -/
theorem coset_union_bound_lt_three_of_card_three_mul_two_pow {G : Type*} [Group G] [Finite G]
    {r : ℕ} (hG : Nat.card G = 3 * 2 ^ r)
    {J : Type*} (s : Finset J) (hs : s.Nonempty) (a : J → G) (L : J → Subgroup G)
    (hinj : Set.InjOn (fun j => Nat.card (L j)) (s : Set J)) :
    (∑ j ∈ s, (Nat.card (L j) : ℚ)) <
      3 * (Set.ncard (⋃ j ∈ s, a j • (L j : Set G)) : ℚ) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  rw [card_coset_union_eq_finset]
  let W : Finset G := s.biUnion (fun j => (Finset.univ.filter (· ∈ L j)).image (a j * ·))
  let s₀ : Finset J := s.filter (fun j => ¬ 3 ∣ Nat.card (L j))
  let s₁ : Finset J := s.filter (fun j => 3 ∣ Nat.card (L j))
  have hpart : (∑ j ∈ s, (Nat.card (L j) : ℚ)) =
      (∑ j ∈ s₀, (Nat.card (L j) : ℚ)) + (∑ j ∈ s₁, (Nat.card (L j) : ℚ)) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not s (fun j => 3 ∣ Nat.card (L j))
      (fun j => (Nat.card (L j) : ℚ))).symm
  have hpow₀ : ∀ j ∈ s₀, ∃ u ≤ r, Nat.card (L j) = 2 ^ u := by
    intro j hj
    have hdvd : Nat.card (L j) ∣ 3 * 2 ^ r := hG ▸ Subgroup.card_subgroup_dvd_card (L j)
    have hndvd : ¬ 3 ∣ Nat.card (L j) := (Finset.mem_filter.mp hj).2
    have hcop : Nat.Coprime (Nat.card (L j)) 3 :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr hndvd).symm
    exact (Nat.dvd_prime_pow Nat.prime_two).mp (hcop.dvd_of_dvd_mul_left hdvd)
  have hpow₁ : ∀ j ∈ s₁, ∃ v ≤ r, Nat.card (L j) = 3 * 2 ^ v := by
    intro j hj
    have hdvd : Nat.card (L j) ∣ 3 * 2 ^ r := hG ▸ Subgroup.card_subgroup_dvd_card (L j)
    rcases (Finset.mem_filter.mp hj).2 with ⟨m, hm⟩
    rw [hm] at hdvd
    have hm_dvd : m ∣ 2 ^ r := (mul_dvd_mul_iff_left (by decide : (3 : ℕ) ≠ 0)).mp hdvd
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hm_dvd with ⟨v, hv, rfl⟩
    exact ⟨v, hv, hm⟩
  let uOf (j : J) : ℕ := if h : j ∈ s₀ then Classical.choose (hpow₀ j h) else 0
  let vOf (j : J) : ℕ := if h : j ∈ s₁ then Classical.choose (hpow₁ j h) else 0
  have hu_spec : ∀ j ∈ s₀, Nat.card (L j) = 2 ^ (uOf j) := fun j hj => by
    simp only [uOf, dite_eq_left hj]; exact (Classical.choose_spec (hpow₀ j hj)).2
  have hv_spec : ∀ j ∈ s₁, Nat.card (L j) = 3 * 2 ^ (vOf j) := fun j hj => by
    simp only [vOf, dite_eq_left hj]; exact (Classical.choose_spec (hpow₁ j hj)).2
  by_cases hs₁ : s₁ = ∅
  · have hs₀_eq : s₀ = s := by
      ext j; simp only [s₀, Finset.mem_filter, and_iff_left_iff_imp]
      intro hj h3
      have : j ∈ s₁ := Finset.mem_filter.mpr ⟨hj, h3⟩
      rw [hs₁] at this; exact Finset.notMem_empty j this
    have hs₀_ne : s₀.Nonempty := hs₀_eq.symm ▸ hs
    obtain ⟨j₀, hj₀, hj₀_max⟩ := Finset.exists_max_image s₀ uOf hs₀_ne
    have huinj : Set.InjOn uOf (s₀ : Set J) := fun j₁ hj₁ j₂ hj₂ heq =>
      hinj (Finset.mem_filter.mp hj₁).1 (Finset.mem_filter.mp hj₂).1
        (by dsimp only; rw [hu_spec j₁ hj₁, hu_spec j₂ hj₂, heq])
    have hsum₀ : (∑ j ∈ s₀, (Nat.card (L j) : ℚ)) < 2 * ((2 ^ (uOf j₀) : ℕ) : ℚ) := by
      have hcast : (∑ j ∈ s₀, (Nat.card (L j) : ℚ)) = ∑ j ∈ s₀, ((2 ^ (uOf j) : ℕ) : ℚ) :=
        Finset.sum_congr rfl (fun j hj => by rw [hu_spec j hj])
      rw [hcast, ← Finset.sum_image (f := fun k => ((2 ^ k : ℕ) : ℚ)) huinj]
      exact sum_two_pow_lt (fun k hk => by
        rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
        exact hj₀_max j hj)
    have hW_ge : 2 ^ (uOf j₀) ≤ W.card := by
      calc 2 ^ (uOf j₀) = Nat.card (L j₀) := (hu_spec j₀ hj₀).symm
        _ = ((Finset.univ.filter (· ∈ L j₀)).image (a j₀ * ·)).card := by
              rw [Finset.card_image_of_injective _ (mul_right_injective (a j₀)),
                  Nat.card_eq_fintype_card, Fintype.card_subtype]
        _ ≤ W.card := Finset.card_le_card
              (Finset.subset_biUnion_of_mem (fun k => (Finset.univ.filter (· ∈ L k)).image (a k *
                ·))
                (Finset.mem_filter.mp hj₀).1)
    rw [hpart, hs₁, Finset.sum_empty, add_zero]
    have hW_q : ((2 ^ (uOf j₀) : ℕ) : ℚ) ≤ (W.card : ℚ) := by exact_mod_cast hW_ge
    have hpos : (0 : ℚ) < ((2 ^ (uOf j₀) : ℕ) : ℚ) := by positivity
    linarith
  · have hs₁_ne : s₁.Nonempty := Finset.ne_empty_iff_nonempty.mp hs₁
    obtain ⟨j₁, hj₁, hj₁_max⟩ := Finset.exists_max_image s₁ vOf hs₁_ne
    have hvinj : Set.InjOn vOf (s₁ : Set J) := fun a₁ ha₁ a₂ ha₂ heq =>
      hinj (Finset.mem_filter.mp ha₁).1 (Finset.mem_filter.mp ha₂).1
        (by dsimp only; rw [hv_spec a₁ ha₁, hv_spec a₂ ha₂, heq])
    have hsum₁ : (∑ j ∈ s₁, (Nat.card (L j) : ℚ)) < 6 * ((2 ^ (vOf j₁) : ℕ) : ℚ) := by
      have hcast : (∑ j ∈ s₁, (Nat.card (L j) : ℚ)) = 3 * ∑ j ∈ s₁, ((2 ^ (vOf j) : ℕ) : ℚ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj; rw [hv_spec j hj]; push_cast; ring
      rw [hcast, ← Finset.sum_image (f := fun k => ((2 ^ k : ℕ) : ℚ)) hvinj]
      have hlt := sum_two_pow_lt (k := vOf j₁) (s := s₁.image vOf)
        (fun k hk => by rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩; exact hj₁_max j hj)
      linarith
    by_cases hs₀ : s₀ = ∅
    · have hW_ge : 3 * 2 ^ (vOf j₁) ≤ W.card := by
        calc 3 * 2 ^ (vOf j₁) = Nat.card (L j₁) := (hv_spec j₁ hj₁).symm
          _ = ((Finset.univ.filter (· ∈ L j₁)).image (a j₁ * ·)).card := by
                rw [Finset.card_image_of_injective _ (mul_right_injective (a j₁)),
                    Nat.card_eq_fintype_card, Fintype.card_subtype]
          _ ≤ W.card := Finset.card_le_card
                (Finset.subset_biUnion_of_mem (fun k => (Finset.univ.filter (· ∈ L k)).image (a k *
                  ·))
                  (Finset.mem_filter.mp hj₁).1)
      rw [hpart, hs₀, Finset.sum_empty, zero_add]
      have hW_q : (3 : ℚ) * ((2 ^ (vOf j₁) : ℕ) : ℚ) ≤ (W.card : ℚ) := by exact_mod_cast hW_ge
      have hpos : (0 : ℚ) < ((2 ^ (vOf j₁) : ℕ) : ℚ) := by positivity
      linarith
    · have hs₀_ne : s₀.Nonempty := Finset.ne_empty_iff_nonempty.mp hs₀
      obtain ⟨j₀, hj₀, hj₀_max⟩ := Finset.exists_max_image s₀ uOf hs₀_ne
      have huinj : Set.InjOn uOf (s₀ : Set J) := fun a₁ ha₁ a₂ ha₂ heq =>
        hinj (Finset.mem_filter.mp ha₁).1 (Finset.mem_filter.mp ha₂).1
          (by dsimp only; rw [hu_spec a₁ ha₁, hu_spec a₂ ha₂, heq])
      have hsum₀ : (∑ j ∈ s₀, (Nat.card (L j) : ℚ)) < 2 * ((2 ^ (uOf j₀) : ℕ) : ℚ) := by
        have hcast : (∑ j ∈ s₀, (Nat.card (L j) : ℚ)) = ∑ j ∈ s₀, ((2 ^ (uOf j) : ℕ) : ℚ) :=
          Finset.sum_congr rfl (fun j hj => by rw [hu_spec j hj])
        rw [hcast, ← Finset.sum_image (f := fun k => ((2 ^ k : ℕ) : ℚ)) huinj]
        exact sum_two_pow_lt (fun k hk => by
          rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
          exact hj₀_max j hj)
      let C₀ : Finset G := (Finset.univ.filter (· ∈ L j₀)).image (a j₀ * ·)
      let C₁ : Finset G := (Finset.univ.filter (· ∈ L j₁)).image (a j₁ * ·)
      have hC₀_card : C₀.card = 2 ^ (uOf j₀) := by
        rw [Finset.card_image_of_injective _ (mul_right_injective (a j₀)),
            ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact hu_spec j₀ hj₀
      have hC₁_card : C₁.card = 3 * 2 ^ (vOf j₁) := by
        rw [Finset.card_image_of_injective _ (mul_right_injective (a j₁)),
            ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact hv_spec j₁ hj₁
      have hgcd : Nat.gcd (Nat.card (L j₀)) (Nat.card (L j₁)) = 2 ^ min (uOf j₀) (vOf j₁) := by
        rw [hu_spec j₀ hj₀, hv_spec j₁ hj₁]
        have hcop : Nat.Coprime 3 (2 ^ (uOf j₀)) := (by decide : Nat.Coprime 3 2).pow_right _
        rw [hcop.gcd_mul_left_cancel_right]
        rcases le_total (uOf j₀) (vOf j₁) with hle | hle
        · rw [min_eq_left hle, Nat.gcd_eq_left (Nat.pow_dvd_pow 2 hle)]
        · rw [min_eq_right hle, Nat.gcd_eq_right (Nat.pow_dvd_pow 2 hle)]
      have hinter_le : (C₀ ∩ C₁).card ≤ 2 ^ min (uOf j₀) (vOf j₁) :=
        hgcd ▸ card_coset_inter_le_gcd (a j₀) (a j₁) (L j₀) (L j₁)
      have hunion_sub : C₀ ∪ C₁ ⊆ W := Finset.union_subset
        (Finset.subset_biUnion_of_mem (fun k => (Finset.univ.filter (· ∈ L k)).image (a k * ·))
          (Finset.mem_filter.mp hj₀).1)
        (Finset.subset_biUnion_of_mem (fun k => (Finset.univ.filter (· ∈ L k)).image (a k * ·))
          (Finset.mem_filter.mp hj₁).1)
      have hW_ineq : 2 ^ (uOf j₀) + 3 * 2 ^ (vOf j₁) ≤ W.card + 2 ^ min (uOf j₀) (vOf j₁) := by
        have h1 := Finset.card_union_add_card_inter C₀ C₁
        have h2 : (C₀ ∪ C₁).card ≤ W.card := Finset.card_le_card hunion_sub
        omega
      have hmin_le : 3 * 2 ^ min (uOf j₀) (vOf j₁) ≤ 2 ^ (uOf j₀) + 3 * 2 ^ (vOf j₁) := by
        rcases le_total (uOf j₀) (vOf j₁) with hle | hle
        · rw [min_eq_left hle]
          have hpow_le : 2 ^ (uOf j₀) ≤ 2 ^ (vOf j₁) := Nat.pow_le_pow_right (by decide) hle
          omega
        · rw [min_eq_right hle]; omega
      have hW_q : ((2 ^ (uOf j₀) : ℕ) : ℚ) + 3 * ((2 ^ (vOf j₁) : ℕ) : ℚ) ≤
          (W.card : ℚ) + ((2 ^ min (uOf j₀) (vOf j₁) : ℕ) : ℚ) := by exact_mod_cast hW_ineq
      have hmin_q : 3 * ((2 ^ min (uOf j₀) (vOf j₁) : ℕ) : ℚ) ≤
          ((2 ^ (uOf j₀) : ℕ) : ℚ) + 3 * ((2 ^ (vOf j₁) : ℕ) : ℚ) := by exact_mod_cast hmin_le
      rw [hpart]
      linarith

/-- Factorization of a `{2, 3}`-number as `2^u * 3^v`. -/
theorem eq_two_pow_mul_three_pow_of_primeFactors {n : ℕ} (hn : n ≠ 0)
    (h23 : ∀ p ∈ n.primeFactors, p = 2 ∨ p = 3) :
    n = 2 ^ (n.factorization 2) * 3 ^ (n.factorization 3) := by
  have hprod := Nat.prod_factorization_pow_eq_self hn
  have hsub : n.primeFactors ⊆ ({2, 3} : Finset ℕ) := by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton]; exact h23 p hp
  have h1 : n.factorization.prod (fun p k => p ^ k) =
      ∏ p ∈ ({2, 3} : Finset ℕ), p ^ (n.factorization p) := by
    rw [Finsupp.prod]
    apply Finset.prod_subset hsub
    intro p _ hp_not
    have h0 : n.factorization p = 0 := by
      by_contra hne
      have hp_mem : p ∈ n.primeFactors := by
        rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne
      exact hp_not hp_mem
    rw [h0, pow_zero]
  conv_lhs => rw [← hprod, h1, Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)]

private lemma two_three_pareto_upper {B : Type*} [Group B]
    {J : Type*} {s : Finset J} {L : J → Subgroup B}
    {u v : J → ℕ} {r : ℕ} (hr_pos : 0 < r)
    {pOf : Fin r → J} {U V : Fin r → ℕ}
    (hfac : ∀ j, Nat.card (L j) = 2 ^ (u j) * 3 ^ (v j))
    (huv_inj : Set.InjOn (fun j => (u j, v j)) (s : Set J))
    (hdom : ∀ j ∈ s, ∃ k : Fin r, u j ≤ U k ∧ v j ≤ V k)
    (hV_strict : ∀ {i k : Fin r}, i < k → V i < V k)
    (hU_anti : ∀ {i k : Fin r}, i < k → U k < U i) :
    (∑ j ∈ s, (Nat.card (L j) : ℚ)) <
      3 * ((∑ k : Fin r, ((2 ^ (U k) * 3 ^ (V k) : ℕ) : ℚ)) -
        (∑ k : Fin r, if h : 0 < k.val then
          ((2 ^ (U k) * 3 ^ (V ⟨k.val - 1, by omega⟩) : ℕ) : ℚ) else 0)) := by
  classical
  let _ := pOf
  have hk_ex : ∀ j ∈ s, (Finset.univ.filter (fun k : Fin r => v j ≤ V k)).Nonempty := by
    intro j hj
    obtain ⟨k, _, hvk⟩ := hdom j hj
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hvk⟩⟩
  let kOf (j : J) : Fin r :=
    if h : j ∈ s then (Finset.univ.filter (fun k : Fin r => v j ≤ V k)).min' (hk_ex j h)
    else ⟨0, hr_pos⟩
  have hkOf_v : ∀ j ∈ s, v j ≤ V (kOf j) := fun j hj => by
    simp only [kOf, dite_eq_left hj]
    exact (Finset.mem_filter.mp (Finset.min'_mem _ (hk_ex j hj))).2
  have hkOf_min : ∀ j ∈ s, ∀ k : Fin r, v j ≤ V k → kOf j ≤ k := fun j hj k hk => by
    simp only [kOf, dite_eq_left hj]
    exact Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
  have hkOf_u : ∀ j ∈ s, u j ≤ U (kOf j) := by
    intro j hj
    obtain ⟨k, huk, hvk⟩ := hdom j hj
    have hle_k : kOf j ≤ k := hkOf_min j hj k hvk
    have hUle : U k ≤ U (kOf j) := by
      rcases eq_or_lt_of_le hle_k with heq | hlt
      · rw [heq]
      · exact le_of_lt (hU_anti hlt)
    exact le_trans huk hUle
  have hpart : (∑ j ∈ s, (Nat.card (L j) : ℚ)) =
      ∑ k : Fin r, ∑ j ∈ s.filter (fun j => kOf j = k), (Nat.card (L j) : ℚ) := by
    simpa using (Finset.sum_fiberwise_of_maps_to (s := s) (t := Finset.univ)
      (g := kOf) (fun _ _ => Finset.mem_univ _) (fun j => (Nat.card (L j) : ℚ))).symm
  have hrhs : 3 * ((∑ k : Fin r, ((2 ^ (U k) * 3 ^ (V k) : ℕ) : ℚ)) -
      (∑ k : Fin r, if h : 0 < k.val then
        ((2 ^ (U k) * 3 ^ (V ⟨k.val - 1, by omega⟩) : ℕ) : ℚ) else 0)) =
      ∑ k : Fin r, 3 * (((2 ^ (U k) * 3 ^ (V k) : ℕ) : ℚ) -
        if h : 0 < k.val then ((2 ^ (U k) * 3 ^ (V ⟨k.val - 1, by omega⟩) : ℕ) : ℚ) else 0) := by
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hpart, hrhs]
  have huniv_ne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr_pos⟩, Finset.mem_univ _⟩
  apply Finset.sum_lt_sum_of_nonempty huniv_ne
  intro k _
  let sk := s.filter (fun j => kOf j = k)
  have hsum_2 : (∑ a ∈ Finset.range (U k + 1), ((2 ^ a : ℕ) : ℚ)) < 2 * ((2 ^ (U k) : ℕ) : ℚ) :=
    sum_two_pow_lt (fun i hi => Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  by_cases hk : 0 < k.val
  · rw [dite_eq_left hk]
    let prev : Fin r := ⟨k.val - 1, by omega⟩
    have hVlt : V prev < V k := hV_strict (Fin.mk_lt_mk.mpr (by omega))
    let rect : Finset (ℕ × ℕ) := Finset.range (U k + 1) ×ˢ Finset.Ioc (V prev) (V k)
    have hsub_rect : sk.image (fun j => (u j, v j)) ⊆ rect := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨j, hjsk, rfl⟩
      rcases Finset.mem_filter.mp hjsk with ⟨hjs, hjk⟩
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_Ioc]
      refine ⟨Nat.lt_succ_of_le (hjk ▸ hkOf_u j hjs), ?_, hjk ▸ hkOf_v j hjs⟩
      by_contra hle
      have hle' : v j ≤ V prev := by omega
      have hmin := hkOf_min j hjs prev hle'
      rw [hjk] at hmin
      have : k.val ≤ k.val - 1 := hmin
      omega
    have hsum_sk : (∑ j ∈ sk, (Nat.card (L j) : ℚ)) ≤
        (∑ a ∈ Finset.range (U k + 1), ((2 ^ a : ℕ) : ℚ)) *
          (∑ b ∈ Finset.Ioc (V prev) (V k), ((3 ^ b : ℕ) : ℚ)) := by
      have hcast : (∑ j ∈ sk, (Nat.card (L j) : ℚ)) =
          ∑ j ∈ sk, ((2 ^ (u j) : ℕ) : ℚ) * ((3 ^ (v j) : ℕ) : ℚ) :=
        Finset.sum_congr rfl (fun j _ => by rw [hfac j]; push_cast; rfl)
      rw [hcast]
      have hinj_sk : Set.InjOn (fun j => (u j, v j)) (sk : Set J) :=
        huv_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
      rw [← Finset.sum_image (f := fun p : ℕ × ℕ => ((2 ^ p.1 : ℕ) : ℚ) *
        ((3 ^ p.2 : ℕ) : ℚ)) hinj_sk]
      calc
        ∑ p ∈ sk.image (fun j => (u j, v j)), ((2 ^ p.1 : ℕ) : ℚ) * ((3 ^ p.2 : ℕ) : ℚ)
            ≤ ∑ p ∈ rect, ((2 ^ p.1 : ℕ) : ℚ) * ((3 ^ p.2 : ℕ) : ℚ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_rect (fun _ _ _ => by positivity)
        _ = (∑ a ∈ Finset.range (U k + 1), ((2 ^ a : ℕ) : ℚ)) *
              (∑ b ∈ Finset.Ioc (V prev) (V k), ((3 ^ b : ℕ) : ℚ)) := by
              rw [Finset.sum_product, Finset.sum_mul]
              apply Finset.sum_congr rfl; intro a _; rw [Finset.mul_sum]
    have hsum_3 : (∑ b ∈ Finset.Ioc (V prev) (V k), ((3 ^ b : ℕ) : ℚ)) =
        (3 : ℚ) / 2 * (((3 ^ (V k) : ℕ) : ℚ) - ((3 ^ (V prev) : ℕ) : ℚ)) := by
      have hIoc : Finset.Ioc (V prev) (V k) =
          Finset.range (V k + 1) \ Finset.range (V prev + 1) := by
        ext b; simp only [Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_range]; omega
      have hsub : Finset.range (V prev + 1) ⊆ Finset.range (V k + 1) :=
        Finset.range_mono (by omega)
      rw [hIoc, Finset.sum_sdiff_eq_sub hsub]
      have hg1 : (∑ b ∈ Finset.range (V k + 1), ((3 ^ b : ℕ) : ℚ)) * 2 =
          (3 : ℚ) ^ (V k + 1) - 1 := by
        have := geom_sum_mul (3 : ℚ) (V k + 1)
        have hcast : ∀ b ∈ Finset.range (V k + 1), ((3 ^ b : ℕ) : ℚ) = (3 : ℚ) ^ b :=
          fun b _ => by push_cast; rfl
        rw [Finset.sum_congr rfl hcast]; linarith
      have hg2 : (∑ b ∈ Finset.range (V prev + 1), ((3 ^ b : ℕ) : ℚ)) * 2 =
          (3 : ℚ) ^ (V prev + 1) - 1 := by
        have := geom_sum_mul (3 : ℚ) (V prev + 1)
        have hcast : ∀ b ∈ Finset.range (V prev + 1), ((3 ^ b : ℕ) : ℚ) = (3 : ℚ) ^ b :=
          fun b _ => by push_cast; rfl
        rw [Finset.sum_congr rfl hcast]; linarith
      have hp1 : (3 : ℚ) ^ (V k + 1) = 3 * ((3 ^ (V k) : ℕ) : ℚ) := by push_cast; rw [pow_succ']
      have hp2 : (3 : ℚ) ^ (V prev + 1) = 3 * ((3 ^ (V prev) : ℕ) : ℚ) := by
        push_cast; rw [pow_succ']
      linarith
    have hdiff_pos : (0 : ℚ) < ((3 ^ (V k) : ℕ) : ℚ) - ((3 ^ (V prev) : ℕ) : ℚ) := by
      have hlt3 : 3 ^ (V prev) < 3 ^ (V k) := Nat.pow_lt_pow_right (by decide) hVlt
      have hltq : ((3 ^ (V prev) : ℕ) : ℚ) < ((3 ^ (V k) : ℕ) : ℚ) := by exact_mod_cast hlt3
      linarith
    have hprod_lt :
        (∑ a ∈ Finset.range (U k + 1), ((2 ^ a : ℕ) : ℚ)) *
          ((3 : ℚ) / 2 * (((3 ^ (V k) : ℕ) : ℚ) - ((3 ^ (V prev) : ℕ) : ℚ))) <
        (2 * ((2 ^ (U k) : ℕ) : ℚ)) *
          ((3 : ℚ) / 2 * (((3 ^ (V k) : ℕ) : ℚ) - ((3 ^ (V prev) : ℕ) : ℚ))) :=
      mul_lt_mul_of_pos_right hsum_2 (by positivity)
    have hsimp : (2 * ((2 ^ (U k) : ℕ) : ℚ)) *
          ((3 : ℚ) / 2 * (((3 ^ (V k) : ℕ) : ℚ) - ((3 ^ (V prev) : ℕ) : ℚ))) =
        3 * (((2 ^ (U k) * 3 ^ (V k) : ℕ) : ℚ) - ((2 ^ (U k) * 3 ^ (V prev) : ℕ) : ℚ)) := by
      push_cast; ring
    rw [hsum_3] at hsum_sk
    linarith
  · rw [dite_eq_right hk, sub_zero]
    let rect : Finset (ℕ × ℕ) := Finset.range (U k + 1) ×ˢ Finset.range (V k + 1)
    have hsub_rect : sk.image (fun j => (u j, v j)) ⊆ rect := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨j, hjsk, rfl⟩
      rcases Finset.mem_filter.mp hjsk with ⟨hjs, hjk⟩
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (hjk ▸ hkOf_u j hjs), Nat.lt_succ_of_le (hjk ▸ hkOf_v j hjs)⟩
    have hsum_sk : (∑ j ∈ sk, (Nat.card (L j) : ℚ)) ≤
        (∑ a ∈ Finset.range (U k + 1), ((2 ^ a : ℕ) : ℚ)) *
          (∑ b ∈ Finset.range (V k + 1), ((3 ^ b : ℕ) : ℚ)) := by
      have hcast : (∑ j ∈ sk, (Nat.card (L j) : ℚ)) =
          ∑ j ∈ sk, ((2 ^ (u j) : ℕ) : ℚ) * ((3 ^ (v j) : ℕ) : ℚ) :=
        Finset.sum_congr rfl (fun j _ => by rw [hfac j]; push_cast; rfl)
      rw [hcast]
      have hinj_sk : Set.InjOn (fun j => (u j, v j)) (sk : Set J) :=
        huv_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
      rw [← Finset.sum_image (f := fun p : ℕ × ℕ => ((2 ^ p.1 : ℕ) : ℚ) *
        ((3 ^ p.2 : ℕ) : ℚ)) hinj_sk]
      calc
        ∑ p ∈ sk.image (fun j => (u j, v j)), ((2 ^ p.1 : ℕ) : ℚ) * ((3 ^ p.2 : ℕ) : ℚ)
            ≤ ∑ p ∈ rect, ((2 ^ p.1 : ℕ) : ℚ) * ((3 ^ p.2 : ℕ) : ℚ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_rect (fun _ _ _ => by positivity)
        _ = (∑ a ∈ Finset.range (U k + 1), ((2 ^ a : ℕ) : ℚ)) *
              (∑ b ∈ Finset.range (V k + 1), ((3 ^ b : ℕ) : ℚ)) := by
              rw [Finset.sum_product, Finset.sum_mul]
              apply Finset.sum_congr rfl; intro a _; rw [Finset.mul_sum]
    have hsum_3 : (∑ b ∈ Finset.range (V k + 1), ((3 ^ b : ℕ) : ℚ)) ≤
        (3 : ℚ) / 2 * ((3 ^ (V k) : ℕ) : ℚ) :=
      sum_three_pow_le (fun i hi => Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    have h3_pos : (0 : ℚ) < (∑ b ∈ Finset.range (V k + 1), ((3 ^ b : ℕ) : ℚ)) := by
      refine Finset.sum_pos (fun b _ => by positivity) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    have h2_nn : (0 : ℚ) ≤ 2 * ((2 ^ (U k) : ℕ) : ℚ) := by positivity
    calc
      ∑ j ∈ sk, (Nat.card (L j) : ℚ)
          ≤ (∑ a ∈ Finset.range (U k + 1), ((2 ^ a : ℕ) : ℚ)) *
              (∑ b ∈ Finset.range (V k + 1), ((3 ^ b : ℕ) : ℚ)) := hsum_sk
      _ < (2 * ((2 ^ (U k) : ℕ) : ℚ)) *
            (∑ b ∈ Finset.range (V k + 1), ((3 ^ b : ℕ) : ℚ)) :=
            mul_lt_mul_of_pos_right hsum_2 h3_pos
      _ ≤ (2 * ((2 ^ (U k) : ℕ) : ℚ)) * ((3 : ℚ) / 2 * ((3 ^ (V k) : ℕ) : ℚ)) :=
            mul_le_mul_of_nonneg_left hsum_3 h2_nn
      _ = 3 * ((2 ^ (U k) * 3 ^ (V k) : ℕ) : ℚ) := by push_cast; ring

open Classical in
private lemma two_three_pareto_lower {B : Type*} [Group B] [Fintype B]
    {J : Type*} {s : Finset J} {a : J → B} {L : J → Subgroup B}
    {r : ℕ} {pOf : Fin r → J} {U : Fin r → ℕ} {Vemb : Fin r ↪o ℕ}
    (hpOf_s : ∀ k : Fin r, pOf k ∈ s)
    (hfac_p : ∀ k : Fin r, Nat.card (L (pOf k)) = 2 ^ (U k) * 3 ^ (Vemb k))
    (hU_anti : ∀ {i k : Fin r}, i < k → U k < U i) :
    (∑ k : Fin r, ((2 ^ (U k) * 3 ^ (Vemb k) : ℕ) : ℚ)) -
      (3 : ℚ) / 2 * (∑ k : Fin r, if h : 0 < k.val then
        ((2 ^ (U k) * 3 ^ (Vemb ⟨k.val - 1, by omega⟩) : ℕ) : ℚ) else 0) ≤
      ((s.biUnion (fun j => (Finset.univ.filter (· ∈ L j)).image (a j * ·))).card : ℚ) := by
  let W : Finset B := s.biUnion (fun j => (Finset.univ.filter (· ∈ L j)).image (a j * ·))
  let S : ℚ := ∑ k : Fin r, ((2 ^ (U k) * 3 ^ (Vemb k) : ℕ) : ℚ)
  let T : ℚ := ∑ k : Fin r, if h : 0 < k.val then
      ((2 ^ (U k) * 3 ^ (Vemb ⟨k.val - 1, by omega⟩) : ℕ) : ℚ) else 0
  let C (k : ℕ) : Finset B :=
    if h : k < r then (Finset.univ.filter (· ∈ L (pOf ⟨k, h⟩))).image (a (pOf ⟨k, h⟩) * ·)
    else ∅
  have hC_sub : (Finset.range r).biUnion C ⊆ W := by
    intro g hg
    rcases Finset.mem_biUnion.mp hg with ⟨k, hk, hgk⟩
    have hkr : k < r := Finset.mem_range.mp hk
    simp only [C, dite_eq_left hkr] at hgk
    exact Finset.mem_biUnion.mpr ⟨pOf ⟨k, hkr⟩, hpOf_s ⟨k, hkr⟩, hgk⟩
  have hC_card : ∀ k (hkr : k < r), (C k).card = 2 ^ (U ⟨k, hkr⟩) * 3 ^ (Vemb ⟨k, hkr⟩) := by
    intro k hkr
    simp only [C, dite_eq_left hkr]
    rw [Finset.card_image_of_injective _ (mul_right_injective _),
        ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact hfac_p ⟨k, hkr⟩
  have hS_eq : S = ∑ k ∈ Finset.range r, ((C k).card : ℚ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => ((C k).card : ℚ)) r]
    simp only [S]
    apply Finset.sum_congr rfl
    intro k _
    rw [hC_card k.val k.isLt]
  have hgreedy_nat := sum_card_le_card_biUnion_add_inter C r
  have hbiUnion_le : ((Finset.range r).biUnion C).card ≤ W.card := Finset.card_le_card hC_sub
  have hgreedy_q : (∑ k ∈ Finset.range r, ((C k).card : ℚ)) ≤
      (W.card : ℚ) + ∑ k ∈ Finset.range r, ∑ i ∈ Finset.range k,
        (((C i ∩ C k).card : ℕ) : ℚ) := by
    have h1 : (∑ k ∈ Finset.range r, (C k).card) ≤
        W.card + ∑ k ∈ Finset.range r, ∑ i ∈ Finset.range k, (C i ∩ C k).card := by omega
    exact_mod_cast h1
  have hinter_bound : (∑ k ∈ Finset.range r, ∑ i ∈ Finset.range k, (((C i ∩ C k).card : ℕ) : ℚ)) ≤
      (3 : ℚ) / 2 * T := by
    have hT_range : (3 : ℚ) / 2 * T = ∑ k ∈ Finset.range r,
        if h : k < r then
          if h0 : 0 < k then
            (3 : ℚ) / 2 * ((2 ^ (U ⟨k, h⟩) * 3 ^ (Vemb ⟨k - 1, by omega⟩) : ℕ) : ℚ)
          else 0
        else 0 := by
      simp only [T, Finset.mul_sum]
      rw [← Fin.sum_univ_eq_sum_range (fun k => if h : k < r then
        if h0 : 0 < k then
          (3 : ℚ) / 2 * ((2 ^ (U ⟨k, h⟩) * 3 ^ (Vemb ⟨k - 1, by omega⟩) : ℕ) : ℚ)
        else 0 else 0) r]
      apply Finset.sum_congr rfl
      intro k _
      rw [dite_eq_left k.isLt]
      by_cases h0 : 0 < k.val
      · rw [dite_eq_left h0, dite_eq_left h0]
      · rw [dite_eq_right h0, dite_eq_right h0, mul_zero]
    rw [hT_range]
    apply Finset.sum_le_sum
    intro k hk
    have hkr : k < r := Finset.mem_range.mp hk
    rw [dite_eq_left hkr]
    by_cases h0 : 0 < k
    · rw [dite_eq_left h0]
      have hpair : ∀ i (hi : i ∈ Finset.range k),
          (((C i ∩ C k).card : ℕ) : ℚ) ≤
            ((2 ^ (U ⟨k, hkr⟩) : ℕ) : ℚ) * ((3 ^ (Vemb ⟨i,
              lt_trans (Finset.mem_range.mp hi) hkr⟩) : ℕ) : ℚ) := by
        intro i hi
        have hik : i < k := Finset.mem_range.mp hi
        have hir : i < r := lt_trans hik hkr
        simp only [C, dite_eq_left hir, dite_eq_left hkr]
        have hle := card_coset_inter_le_gcd (a (pOf ⟨i, hir⟩)) (a (pOf ⟨k, hkr⟩))
          (L (pOf ⟨i, hir⟩)) (L (pOf ⟨k, hkr⟩))
        have hfi := hfac_p ⟨i, hir⟩
        have hfk := hfac_p ⟨k, hkr⟩
        have hlt_fin : (⟨i, hir⟩ : Fin r) < ⟨k, hkr⟩ := Fin.mk_lt_mk.mpr hik
        have hU_lt : U ⟨k, hkr⟩ < U ⟨i, hir⟩ := hU_anti hlt_fin
        have hV_lt : Vemb ⟨i, hir⟩ < Vemb ⟨k, hkr⟩ := Vemb.strictMono hlt_fin
        have hgcd_eq : Nat.gcd (Nat.card (L (pOf ⟨i, hir⟩))) (Nat.card (L (pOf ⟨k, hkr⟩))) =
            2 ^ (U ⟨k, hkr⟩) * 3 ^ (Vemb ⟨i, hir⟩) := by
          rw [hfi, hfk]
          have h1 : 2 ^ (U ⟨i, hir⟩) * 3 ^ (Vemb ⟨i, hir⟩) =
              (2 ^ (U ⟨k, hkr⟩) * 3 ^ (Vemb ⟨i, hir⟩)) * 2 ^ (U ⟨i, hir⟩ - U ⟨k, hkr⟩) := by
            have hadd : U ⟨k, hkr⟩ + (U ⟨i, hir⟩ - U ⟨k, hkr⟩) = U ⟨i, hir⟩ := by omega
            calc 2 ^ (U ⟨i, hir⟩) * 3 ^ (Vemb ⟨i, hir⟩)
                = 2 ^ (U ⟨k, hkr⟩ + (U ⟨i, hir⟩ - U ⟨k, hkr⟩)) * 3 ^ (Vemb ⟨i, hir⟩) := by
                    rw [hadd]
              _ = (2 ^ (U ⟨k, hkr⟩) * 3 ^ (Vemb ⟨i, hir⟩)) * 2 ^ (U ⟨i, hir⟩ - U ⟨k, hkr⟩) := by
                    rw [pow_add]; ring
          have h2 : 2 ^ (U ⟨k, hkr⟩) * 3 ^ (Vemb ⟨k, hkr⟩) =
              (2 ^ (U ⟨k, hkr⟩) * 3 ^ (Vemb ⟨i, hir⟩)) * 3 ^ (Vemb ⟨k, hkr⟩ - Vemb ⟨i, hir⟩) := by
            have hadd : Vemb ⟨i, hir⟩ + (Vemb ⟨k, hkr⟩ - Vemb ⟨i, hir⟩) = Vemb ⟨k, hkr⟩ := by omega
            calc 2 ^ (U ⟨k, hkr⟩) * 3 ^ (Vemb ⟨k, hkr⟩)
                = 2 ^ (U ⟨k, hkr⟩) * 3 ^ (Vemb ⟨i, hir⟩ + (Vemb ⟨k, hkr⟩ - Vemb ⟨i, hir⟩)) := by
                    rw [hadd]
              _ = (2 ^ (U ⟨k, hkr⟩) * 3 ^ (Vemb ⟨i, hir⟩)) * 3 ^ (Vemb ⟨k, hkr⟩ - Vemb ⟨i, hir⟩) :=
                  by rw [pow_add]; ring
          rw [h1, h2, Nat.gcd_mul_left]
          have hcop : Nat.Coprime (2 ^ (U ⟨i, hir⟩ - U ⟨k, hkr⟩)) (3 ^ (Vemb ⟨k, hkr⟩ - Vemb ⟨i,
            hir⟩)) :=
            ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
          rw [hcop.gcd_eq_one, mul_one]
        rw [hgcd_eq] at hle
        exact_mod_cast hle
      have hV_inj_range : Set.InjOn (fun i : ℕ => if h : i < r then Vemb ⟨i, h⟩ else 0)
          (Finset.range k : Set ℕ) := by
        intro i₁ hi₁ i₂ hi₂ heq
        have h1 : i₁ < r := lt_trans (Finset.mem_range.mp hi₁) hkr
        have h2 : i₂ < r := lt_trans (Finset.mem_range.mp hi₂) hkr
        simp only [dite_eq_left h1, dite_eq_left h2] at heq
        exact congrArg Fin.val (Vemb.injective heq)
      have hsum_V : (∑ i ∈ Finset.range k,
          ((3 ^ (if h : i < r then Vemb ⟨i, h⟩ else 0) : ℕ) : ℚ)) ≤
          (3 : ℚ) / 2 * ((3 ^ (Vemb ⟨k - 1, by omega⟩) : ℕ) : ℚ) := by
        rw [← Finset.sum_image (f := fun b => ((3 ^ b : ℕ) : ℚ)) hV_inj_range]
        exact sum_three_pow_le (by
          intro b hb
          rcases Finset.mem_image.mp hb with ⟨i, hi, rfl⟩
          have hik : i < k := Finset.mem_range.mp hi
          have hir : i < r := lt_trans hik hkr
          rw [dite_eq_left hir]
          have hle : (⟨i, hir⟩ : Fin r) ≤ ⟨k - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
          exact Vemb.monotone hle)
      calc
        ∑ i ∈ Finset.range k, (((C i ∩ C k).card : ℕ) : ℚ)
            ≤ ∑ i ∈ Finset.range k, ((2 ^ (U ⟨k, hkr⟩) : ℕ) : ℚ) *
                ((3 ^ (if h : i < r then Vemb ⟨i, h⟩ else 0) : ℕ) : ℚ) := by
              apply Finset.sum_le_sum
              intro i hi
              have hir : i < r := lt_trans (Finset.mem_range.mp hi) hkr
              rw [dite_eq_left hir]
              exact hpair i hi
        _ = ((2 ^ (U ⟨k, hkr⟩) : ℕ) : ℚ) *
              ∑ i ∈ Finset.range k, ((3 ^ (if h : i < r then Vemb ⟨i, h⟩ else 0) : ℕ) : ℚ) := by
              rw [Finset.mul_sum]
        _ ≤ ((2 ^ (U ⟨k, hkr⟩) : ℕ) : ℚ) *
              ((3 : ℚ) / 2 * ((3 ^ (Vemb ⟨k - 1, by omega⟩) : ℕ) : ℚ)) :=
              mul_le_mul_of_nonneg_left hsum_V (by positivity)
        _ = (3 : ℚ) / 2 * ((2 ^ (U ⟨k, hkr⟩) * 3 ^ (Vemb ⟨k - 1, by omega⟩) : ℕ) : ℚ) := by
              push_cast; ring
    · have hk0 : k = 0 := by omega
      subst hk0; simp
  change S - (3 : ℚ) / 2 * T ≤ (W.card : ℚ)
  rw [hS_eq]
  linarith

/-- **Pareto-Frontier Bound for ANY `{2, 3}`-Group:**
For any finite `{2, 3}`-group `B` and any nonempty distinct-size coset family `{a_j L_j : j ∈ s}`,
`∑_{j ∈ s} |L_j| < 4 * |⋃_{j ∈ s} a_j L_j|`. -/
theorem two_three_coset_union_lt_four {B : Type*} [Group B] [Finite B]
    (h23 : ∀ p ∈ (Nat.card B).primeFactors, p = 2 ∨ p = 3)
    {J : Type*} (s : Finset J) (hs : s.Nonempty) (a : J → B) (L : J → Subgroup B)
    (hinj : Set.InjOn (fun j => Nat.card (L j)) (s : Set J)) :
    (∑ j ∈ s, (Nat.card (L j) : ℚ)) <
      4 * (Set.ncard (⋃ j ∈ s, a j • (L j : Set B)) : ℚ) := by
  classical
  have : Fintype B := Fintype.ofFinite B
  rw [card_coset_union_eq_finset]
  let W : Finset B := s.biUnion (fun j => (Finset.univ.filter (· ∈ L j)).image (a j * ·))
  let u (j : J) : ℕ := (Nat.card (L j)).factorization 2
  let v (j : J) : ℕ := (Nat.card (L j)).factorization 3
  have hfac : ∀ j, Nat.card (L j) = 2 ^ (u j) * 3 ^ (v j) := by
    intro j
    apply eq_two_pow_mul_three_pow_of_primeFactors (ne_of_gt (Nat.card_pos (α := L j)))
    intro p hp
    apply h23 p
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      dvd_trans (Nat.dvd_of_mem_primeFactors hp) (Subgroup.card_subgroup_dvd_card (L j)),
      ne_of_gt (Nat.card_pos (α := B))⟩
  have huv_inj : Set.InjOn (fun j => (u j, v j)) (s : Set J) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have hu : u j₁ = u j₂ := congrArg Prod.fst heq
    have hv : v j₁ = v j₂ := congrArg Prod.snd heq
    exact hinj hj₁ hj₂ (by dsimp only; rw [hfac j₁, hfac j₂, hu, hv])
  let P : Finset J := s.filter (fun j => ∀ k ∈ s, u j ≤ u k → v j ≤ v k → k = j)
  have hdom : ∀ j ∈ s, ∃ k ∈ P, u j ≤ u k ∧ v j ≤ v k := by
    intro j hj
    let D := s.filter (fun k => u j ≤ u k ∧ v j ≤ v k)
    have hD_ne : D.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, le_rfl, le_rfl⟩⟩
    obtain ⟨k, hkD, hk_max⟩ := Finset.exists_max_image D (fun x => u x + v x) hD_ne
    rcases Finset.mem_filter.mp hkD with ⟨hks, huk, hvk⟩
    refine ⟨k, Finset.mem_filter.mpr ⟨hks, ?_⟩, huk, hvk⟩
    intro m hms hkm_u hkm_v
    have hmD : m ∈ D := Finset.mem_filter.mpr ⟨hms, le_trans huk hkm_u, le_trans hvk hkm_v⟩
    have hsum_le : u m + v m ≤ u k + v k := hk_max m hmD
    have hu_eq : u m = u k := by omega
    have hv_eq : v m = v k := by omega
    exact huv_inj hms hks (Prod.ext hu_eq hv_eq)
  have hP_ne : P.Nonempty := by
    obtain ⟨j, hj⟩ := hs
    obtain ⟨k, hkP, _⟩ := hdom j hj
    exact ⟨k, hkP⟩
  have hv_inj_P : Set.InjOn v (P : Set J) := by
    intro j₁ hj₁ j₂ hj₂ hveq
    have h1 := (Finset.mem_filter.mp hj₁).2
    have h2 := (Finset.mem_filter.mp hj₂).2
    rcases le_total (u j₁) (u j₂) with hle | hle
    · exact (h1 j₂ (Finset.mem_filter.mp hj₂).1 hle (by omega)).symm
    · exact h2 j₁ (Finset.mem_filter.mp hj₁).1 hle (by omega)
  let Vset : Finset ℕ := P.image v
  let r : ℕ := Vset.card
  have hr_pos : 0 < r := Finset.card_pos.mpr (hP_ne.image v)
  let Vemb : Fin r ↪o ℕ := Vset.orderEmbOfFin rfl
  have hV_mem : ∀ k : Fin r, Vemb k ∈ Vset := fun k => Vset.orderEmbOfFin_mem rfl k
  let pOf (k : Fin r) : J := Classical.choose (Finset.mem_image.mp (hV_mem k))
  let U (k : Fin r) : ℕ := u (pOf k)
  let V (k : Fin r) : ℕ := Vemb k
  have hpOf_spec : ∀ k : Fin r, pOf k ∈ P ∧ v (pOf k) = V k := fun k =>
    Classical.choose_spec (Finset.mem_image.mp (hV_mem k))
  have hpOf_s : ∀ k : Fin r, pOf k ∈ s := fun k => (Finset.mem_filter.mp (hpOf_spec k).1).1
  have hV_strict : ∀ {i k : Fin r}, i < k → V i < V k := fun h => Vemb.strictMono h
  have hU_anti : ∀ {i k : Fin r}, i < k → U k < U i := by
    intro i k hik
    by_contra hle
    have hle' : U i ≤ U k := by omega
    have hVle : V i ≤ V k := le_of_lt (hV_strict hik)
    have hpi := (Finset.mem_filter.mp (hpOf_spec i).1).2
    have heq : pOf k = pOf i := hpi (pOf k) (hpOf_s k) hle'
      (by rw [(hpOf_spec i).2, (hpOf_spec k).2]; exact hVle)
    have hVeq : V k = V i := by rw [← (hpOf_spec k).2, ← (hpOf_spec i).2, heq]
    exact ne_of_gt (hV_strict hik) hVeq
  have hP_surj : ∀ j ∈ P, ∃ k : Fin r, pOf k = j := by
    intro j hjP
    have hmem : v j ∈ Vset := Finset.mem_image_of_mem v hjP
    have hrange : v j ∈ Set.range Vemb := by
      rw [Finset.range_orderEmbOfFin]; exact hmem
    rcases hrange with ⟨k, hk⟩
    refine ⟨k, hv_inj_P (hpOf_spec k).1 hjP ((hpOf_spec k).2.trans hk)⟩
  let S : ℚ := ∑ k : Fin r, ((2 ^ (U k) * 3 ^ (V k) : ℕ) : ℚ)
  let T : ℚ := ∑ k : Fin r, if h : 0 < k.val then
      ((2 ^ (U k) * 3 ^ (V ⟨k.val - 1, by omega⟩) : ℕ) : ℚ) else 0
  have h3T_le_S : 3 * T ≤ S := by
    simp only [S, T, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : 0 < k.val
    · rw [dite_eq_left hk]
      have hlt : (⟨k.val - 1, by omega⟩ : Fin r) < k := Fin.mk_lt_mk.mpr (by omega)
      have hVlt : V ⟨k.val - 1, by omega⟩ < V k := hV_strict hlt
      have hpow : 3 * 3 ^ (V ⟨k.val - 1, by omega⟩) ≤ 3 ^ (V k) := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have hmul : 3 * (2 ^ (U k) * 3 ^ (V ⟨k.val - 1, by omega⟩)) ≤ 2 ^ (U k) * 3 ^ (V k) := by
        calc 3 * (2 ^ (U k) * 3 ^ (V ⟨k.val - 1, by omega⟩))
            = 2 ^ (U k) * (3 * 3 ^ (V ⟨k.val - 1, by omega⟩)) := by ring
          _ ≤ 2 ^ (U k) * 3 ^ (V k) := Nat.mul_le_mul_left _ hpow
      exact_mod_cast hmul
    · rw [dite_eq_right hk, mul_zero]; positivity
  have hdom_fin : ∀ j ∈ s, ∃ k : Fin r, u j ≤ U k ∧ v j ≤ V k := by
    intro j hj
    obtain ⟨m, hmP, hum, hvm⟩ := hdom j hj
    obtain ⟨k, rfl⟩ := hP_surj m hmP
    exact ⟨k, hum, by rwa [← (hpOf_spec k).2]⟩
  have hupper : (∑ j ∈ s, (Nat.card (L j) : ℚ)) < 3 * (S - T) :=
    two_three_pareto_upper hr_pos (pOf := pOf) hfac huv_inj hdom_fin hV_strict hU_anti
  have hfac_p : ∀ k : Fin r, Nat.card (L (pOf k)) = 2 ^ (U k) * 3 ^ (Vemb k) := fun k => by
    have := hfac (pOf k); rwa [(hpOf_spec k).2] at this
  have hlower : S - (3 : ℚ) / 2 * T ≤ (W.card : ℚ) :=
    two_three_pareto_lower hpOf_s hfac_p hU_anti
  linarith

/-- **Vanishing Root-of-Unity Sum Lemma:**
If `D` is coprime to `6` and `∑_{j ∈ t} z_j = 0` for a nonempty family of `D`-th roots of unity
in `ℂ`, then `5 ≤ t.card`. -/
theorem vanishing_root_sum_ge_five {ι : Type*} {D : ℕ} (hcop : D.Coprime 6)
    (t : Finset ι) (ht : t.Nonempty) (z : ι → ℂ)
    (hroot : ∀ j ∈ t, (z j) ^ D = 1) (hsum : ∑ j ∈ t, z j = 0) :
    5 ≤ t.card := by
  classical
  have hD_pos : 0 < D := by
    by_contra h0
    have hDz : D = 0 := by omega
    rw [hDz] at hcop; norm_num at hcop
  have hD_odd : Odd D := by
    have h2 : ¬ 2 ∣ D := fun hd => by
      have : 2 ∣ Nat.gcd D 6 := Nat.dvd_gcd hd (by decide)
      rw [hcop.gcd_eq_one] at this; omega
    exact Nat.odd_iff.mpr (by omega)
  have hD_cop3 : D.Coprime 3 := Nat.Coprime.coprime_dvd_right (by decide : 3 ∣ 6) hcop
  have hne0 : ∀ w : ℂ, w ^ D = 1 → w ≠ 0 := fun w hw h0 => by
    rw [h0, zero_pow (ne_of_gt hD_pos)] at hw; norm_num at hw
  have hstar_inv : ∀ w : ℂ, w ^ D = 1 → starRingEnd ℂ w = w⁻¹ := by
    intro w hw
    have hnsq_pow : (Complex.normSq w) ^ D = 1 := by
      rw [← map_pow, hw, map_one]
    have hnsq_one : Complex.normSq w = 1 :=
      (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg w) (ne_of_gt hD_pos)).mp hnsq_pow
    have hmul : w * starRingEnd ℂ w = 1 := by
      rw [Complex.mul_conj, hnsq_one, Complex.ofReal_one]
    exact eq_inv_of_mul_eq_one_right hmul
  have hno_pair : ∀ w₁ w₂ : ℂ, w₁ ^ D = 1 → w₂ ^ D = 1 → w₁ + w₂ ≠ 0 := by
    intro w₁ w₂ h1 h2 hadd
    have hneg : w₂ = -w₁ := eq_neg_of_add_eq_zero_right hadd
    have hpow : (-1 : ℂ) ^ D = 1 := by
      have hEq : w₂ ^ D = (-w₁) ^ D := congrArg (· ^ D) hneg
      rw [h2, neg_eq_neg_one_mul, mul_pow, h1, mul_one] at hEq
      exact hEq.symm
    rw [hD_odd.neg_one_pow] at hpow
    norm_num at hpow
  by_contra hlt5
  have hcard_pos : 0 < t.card := Finset.card_pos.mpr ht
  have hcases : t.card = 1 ∨ t.card = 2 ∨ t.card = 3 ∨ t.card = 4 := by omega
  rcases hcases with h1 | h2 | h3 | h4
  · rcases Finset.card_eq_one.mp h1 with ⟨a, ht_eq⟩
    rw [ht_eq] at hroot hsum
    rw [Finset.sum_singleton] at hsum
    exact hne0 (z a) (hroot a (Finset.mem_singleton_self a)) hsum
  · rcases Finset.card_eq_two.mp h2 with ⟨a, b, hab, ht_eq⟩
    rw [ht_eq] at hroot hsum
    rw [Finset.sum_pair hab] at hsum
    exact hno_pair (z a) (z b) (hroot a (by simp)) (hroot b (by simp)) hsum
  · rcases Finset.card_eq_three.mp h3 with ⟨a, b, c, hab, hac, hbc, ht_eq⟩
    rw [ht_eq] at hroot hsum
    have hsum3 : z a + z b + z c = 0 := by
      rw [Finset.sum_insert (by simp [hab, hac]),
        Finset.sum_pair hbc] at hsum; linear_combination hsum
    have ha := hroot a (by simp)
    have hb := hroot b (by simp)
    have hc := hroot c (by simp)
    have hza_ne : z a ≠ 0 := hne0 (z a) ha
    let u : ℂ := z b * (z a)⁻¹
    let v : ℂ := z c * (z a)⁻¹
    have huD : u ^ D = 1 := by simp only [u, mul_pow, inv_pow, ha, hb, inv_one, mul_one]
    have hvD : v ^ D = 1 := by simp only [v, mul_pow, inv_pow, ha, hc, inv_one, mul_one]
    have hu_ne : u ≠ 0 := hne0 u huD
    have hv_ne : v ≠ 0 := hne0 v hvD
    have h1uv : 1 + u + v = 0 := by
      have hmul := congrArg (· * (z a)⁻¹) hsum3
      simp only [zero_mul, add_mul, mul_inv_cancel₀ hza_ne] at hmul
      exact hmul
    have hv_eq : v = -(1 + u) := by linear_combination h1uv
    have hv_inv : v⁻¹ = -(1 + u⁻¹) := by
      rw [← hstar_inv v hvD, hv_eq, map_neg, map_add, map_one, hstar_inv u huD]
    have hprod : (1 + u) * (1 + u⁻¹) = 1 := by
      calc (1 + u) * (1 + u⁻¹) = (-(1 + u)) * (-(1 + u⁻¹)) := by ring
        _ = v * v⁻¹ := by rw [← hv_eq, ← hv_inv]
        _ = 1 := mul_inv_cancel₀ hv_ne
    have hquad : u ^ 2 + u + 1 = 0 := by
      have hmul : ((1 + u) * (1 + u⁻¹)) * u = 1 * u := congrArg (· * u) hprod
      have hsimp : (1 + u) * (1 + u⁻¹) * u = u ^ 2 + 2 * u + 1 := by field_simp [hu_ne]; ring
      rw [hsimp, one_mul] at hmul
      linear_combination hmul
    have hu3 : u ^ 3 = 1 := by linear_combination (u - 1) * hquad
    have hu_ne1 : u ≠ 1 := by
      intro h1; rw [h1] at hquad; norm_num at hquad
    have hbez : (1 : ℤ) = (D : ℤ) * Nat.gcdA D 3 + (3 : ℤ) * Nat.gcdB D 3 := by
      have := Nat.gcd_eq_gcd_ab D 3
      rw [hD_cop3.gcd_eq_one] at this; exact_mod_cast this
    have hu1 : u = 1 := by
      calc u = u ^ (1 : ℤ) := (zpow_one u).symm
        _ = u ^ ((D : ℤ) * Nat.gcdA D 3 + (3 : ℤ) * Nat.gcdB D 3) := by rw [← hbez]
        _ = u ^ ((D : ℤ) * Nat.gcdA D 3) * u ^ ((3 : ℤ) * Nat.gcdB D 3) := zpow_add₀ hu_ne _ _
        _ = (u ^ (D : ℤ)) ^ (Nat.gcdA D 3) * (u ^ (3 : ℤ)) ^ (Nat.gcdB D 3) := by
              rw [zpow_mul, zpow_mul]
        _ = (u ^ D) ^ (Nat.gcdA D 3) * (u ^ 3) ^ (Nat.gcdB D 3) := by
              rw [zpow_natCast, zpow_ofNat]
        _ = 1 := by rw [huD, hu3, one_zpow, one_zpow, mul_one]
    exact hu_ne1 hu1
  · obtain ⟨a, ha⟩ := ht
    have hcard3 : (t.erase a).card = 3 := by rw [Finset.card_erase_of_mem ha, h4]
    rcases Finset.card_eq_three.mp hcard3 with ⟨b, c, d, hbc, hbd, hcd, herase⟩
    have ht_eq : t = {a, b, c, d} := by
      rw [← Finset.insert_erase ha, herase]
    have hab : a ≠ b := fun h => by
      have hb' : b ∈ t.erase a := by rw [herase]; simp
      exact (Finset.mem_erase.mp hb').1 h.symm
    have hac : a ≠ c := fun h => by
      have hc' : c ∈ t.erase a := by rw [herase]; simp
      exact (Finset.mem_erase.mp hc').1 h.symm
    have had : a ≠ d := fun h => by
      have hd' : d ∈ t.erase a := by rw [herase]; simp
      exact (Finset.mem_erase.mp hd').1 h.symm
    rw [ht_eq] at hroot hsum
    have haD := hroot a (by simp)
    have hbD := hroot b (by simp)
    have hcD := hroot c (by simp)
    have hdD := hroot d (by simp)
    have he1 : z a + z b + z c + z d = 0 := by
      rw [Finset.sum_insert (by simp [hab, hac, had]),
          Finset.sum_insert (by simp [hbc, hbd]),
          Finset.sum_pair hcd] at hsum
      linear_combination hsum
    have hinv_sum : (z a)⁻¹ + (z b)⁻¹ + (z c)⁻¹ + (z d)⁻¹ = 0 := by
      have hconj := congrArg (starRingEnd ℂ) he1
      simp only [map_add, map_zero, hstar_inv _ haD, hstar_inv _ hbD, hstar_inv _ hcD,
        hstar_inv _ hdD] at hconj
      exact hconj
    have he3 : z b * z c * z d + z a * z c * z d + z a * z b * z d + z a * z b * z c = 0 := by
      have hmul : ((z a)⁻¹ + (z b)⁻¹ + (z c)⁻¹ + (z d)⁻¹) * (z a * z b * z c * z d) =
          0 * (z a * z b * z c * z d) := congrArg (· * (z a * z b * z c * z d)) hinv_sum
      have hna := hne0 _ haD; have hnb := hne0 _ hbD; have hnc := hne0 _ hcD; have hnd := hne0 _ hdD
      have hsimp : ((z a)⁻¹ + (z b)⁻¹ + (z c)⁻¹ + (z d)⁻¹) * (z a * z b * z c * z d) =
          z b * z c * z d + z a * z c * z d + z a * z b * z d + z a * z b * z c := by
        field_simp [hna, hnb, hnc, hnd]
      rw [hsimp, zero_mul] at hmul; exact hmul
    have hfac : (z a + z b) * (z a + z c) * (z a + z d) = 0 := by
      linear_combination (z a) ^ 2 * he1 + he3
    rcases mul_eq_zero.mp hfac with h12 | h3'
    · rcases mul_eq_zero.mp h12 with h1' | h2'
      · exact hno_pair (z a) (z b) haD hbD h1'
      · exact hno_pair (z a) (z c) haD hcD h2'
    · exact hno_pair (z a) (z d) haD hdD h3'

/-- Every subgroup of a direct product of coprime-order finite groups splits as a direct product. -/
theorem subgroup_eq_prod_of_coprime {A B : Type*} [Group A] [Finite A] [Group B] [Finite B]
    (hcop : (Nat.card A).Coprime (Nat.card B)) (H : Subgroup (A × B)) :
    H = (H.map (MonoidHom.fst A B)).prod (H.map (MonoidHom.snd A B)) := by
  have hbez : (1 : ℤ) = (Nat.card B : ℤ) * Nat.gcdA (Nat.card B) (Nat.card A) +
      (Nat.card A : ℤ) * Nat.gcdB (Nat.card B) (Nat.card A) := by
    have := Nat.gcd_eq_gcd_ab (Nat.card B) (Nat.card A)
    rw [hcop.symm.gcd_eq_one] at this; exact_mod_cast this
  have hbez2 : (1 : ℤ) = (Nat.card A : ℤ) * Nat.gcdA (Nat.card A) (Nat.card B) +
      (Nat.card B : ℤ) * Nat.gcdB (Nat.card A) (Nat.card B) := by
    have := Nat.gcd_eq_gcd_ab (Nat.card A) (Nat.card B)
    rw [hcop.gcd_eq_one] at this; exact_mod_cast this
  ext ⟨a, b⟩
  simp only [Subgroup.mem_prod, Subgroup.mem_map, MonoidHom.coe_fst, MonoidHom.coe_snd]
  constructor
  · intro h
    exact ⟨⟨(a, b), h, rfl⟩, ⟨(a, b), h, rfl⟩⟩
  · rintro ⟨⟨⟨a₁, b₁⟩, h₁, rfl⟩, ⟨⟨a₂, b₂⟩, h₂, rfl⟩⟩
    have ha1 : (a₁, (1 : B)) ∈ H := by
      have hpow : ((a₁, b₁) : A × B) ^ ((Nat.card B : ℤ) *
        Nat.gcdA (Nat.card B) (Nat.card A)) ∈ H :=
        H.zpow_mem h₁ _
      have heq : ((a₁, b₁) : A × B) ^ ((Nat.card B : ℤ) * Nat.gcdA (Nat.card B) (Nat.card A)) =
          (a₁, 1) := by
        ext
        · change a₁ ^ ((Nat.card B : ℤ) * Nat.gcdA (Nat.card B) (Nat.card A)) = a₁
          have hA : a₁ ^ (Nat.card A : ℤ) = 1 := by rw [zpow_natCast]; exact pow_natCard_eq_one a₁
          calc a₁ ^ ((Nat.card B : ℤ) * Nat.gcdA (Nat.card B) (Nat.card A))
              = a₁ ^ ((Nat.card B : ℤ) * Nat.gcdA (Nat.card B) (Nat.card A)) *
                  (a₁ ^ (Nat.card A : ℤ)) ^ (Nat.gcdB (Nat.card B) (Nat.card A)) := by
                    rw [hA, one_zpow, mul_one]
            _ = a₁ ^ ((Nat.card B : ℤ) * Nat.gcdA (Nat.card B) (Nat.card A) +
                  (Nat.card A : ℤ) * Nat.gcdB (Nat.card B) (Nat.card A)) := by
                    rw [← zpow_mul, ← zpow_add]
            _ = a₁ ^ (1 : ℤ) := by rw [← hbez]
            _ = a₁ := zpow_one a₁
        · change b₁ ^ ((Nat.card B : ℤ) * Nat.gcdA (Nat.card B) (Nat.card A)) = 1
          rw [zpow_mul, zpow_natCast, pow_natCard_eq_one b₁, one_zpow]
      rwa [heq] at hpow
    have hb2 : ((1 : A), b₂) ∈ H := by
      have hpow : ((a₂, b₂) : A × B) ^ ((Nat.card A : ℤ) *
        Nat.gcdA (Nat.card A) (Nat.card B)) ∈ H :=
        H.zpow_mem h₂ _
      have heq : ((a₂, b₂) : A × B) ^ ((Nat.card A : ℤ) * Nat.gcdA (Nat.card A) (Nat.card B)) =
          (1, b₂) := by
        ext
        · change a₂ ^ ((Nat.card A : ℤ) * Nat.gcdA (Nat.card A) (Nat.card B)) = 1
          rw [zpow_mul, zpow_natCast, pow_natCard_eq_one a₂, one_zpow]
        · change b₂ ^ ((Nat.card A : ℤ) * Nat.gcdA (Nat.card A) (Nat.card B)) = b₂
          have hB : b₂ ^ (Nat.card B : ℤ) = 1 := by rw [zpow_natCast]; exact pow_natCard_eq_one b₂
          calc b₂ ^ ((Nat.card A : ℤ) * Nat.gcdA (Nat.card A) (Nat.card B))
              = b₂ ^ ((Nat.card A : ℤ) * Nat.gcdA (Nat.card A) (Nat.card B)) *
                  (b₂ ^ (Nat.card B : ℤ)) ^ (Nat.gcdB (Nat.card A) (Nat.card B)) := by
                    rw [hB, one_zpow, mul_one]
            _ = b₂ ^ ((Nat.card A : ℤ) * Nat.gcdA (Nat.card A) (Nat.card B) +
                  (Nat.card B : ℤ) * Nat.gcdB (Nat.card A) (Nat.card B)) := by
                    rw [← zpow_mul, ← zpow_add]
            _ = b₂ ^ (1 : ℤ) := by rw [← hbez2]
            _ = b₂ := zpow_one b₂
      rwa [heq] at hpow
    have hmul : (a₁, (1 : B)) * ((1 : A), b₂) = (a₁, b₂) := by ext <;> simp
    rw [← hmul]
    exact H.mul_mem ha1 hb2

end QuotientHS

end

end Papers.herzog_schonheim_almost_simple
