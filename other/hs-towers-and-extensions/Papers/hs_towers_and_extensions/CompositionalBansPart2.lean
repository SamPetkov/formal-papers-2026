module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "The Herzog-Schonheim Conjecture (Erdos Problem #274) for Arbitrary-Length
Compositional Towers, Affine Classical Matrix Groups, Minimal-Normal-Abelian Extensions,
O'Nan-Scott Socle-S^2 / Wreath Products, and Three-Fold Quasisimple Central Products",
Hexagon 2612.01630v1 (2026), https://hexagonmath.org/2612.01630v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/hs-towers-and-extensions-lean/tree/67b4284d4c25f3f5fc6ed291734a1332bcbe57bd
-/

public import Papers.hs_towers_and_extensions.CompositionalMonoidPart1
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Compositional Monoid and Structural Bans (Part 2: A6/S6 Bans)
-/

namespace Papers.hs_towers_and_extensions

@[expose] public section

/-
Copyright (c) 2026 Samuil Petkov. Released under CC BY 4.0 / Apache-2.0.
Author: Samuil Petkov (ENS / Universite PSL, Paris).

# Herzog–Schönheim Conjecture (Erdős Problem #274):
# Module 2 (`CompositionalMonoidAndBans`) — Exact Monoid Theory, Structural Bans,
# Kernel-Checked Rational Certificates, & Master Assembly Theorems I–V

100% self-contained against `Wave4CoreEngines` and Mathlib v4.37.0:
  - ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms.
  - Strictly standard axioms `⊆ [propext, Classical.choice, Quot.sound]`.

Contents:
  1. Exact `A₅` multiplicative-closure monoid characterization
     `(a, b, c) ∈ ⟨Ind*(A₅)⟩_mult ∪ {1} ↔ max 0 (b - c) ≤ a ∧ a ≤ 2 * (b + c)`,
     exact `ℝ` infinite series `Σ_∞(A₅) = 5611 / 5852`, pure `ℚ` finite-subset bound
     `< 5611 / 5852`, and `a5_tower_HS`.
  2. Exact structural bans:
     - `a5_five_six_ban` (coprime `(5, 6)`-ban),
     - `a6_no_order_six`, `a6_six_ten_ban` on `alternatingGroup (Fin 6)`,
     - `alternatingGroup_fin6_isSimpleGroup`, `s6_six_ten_ban` on `Equiv.Perm (Fin 6)`,
     - `order12_r4_geometry_ban` (universal order-12 `r = 4` ban closing `AΓGO₃(7)`),
     - `three_factor_star_or_triangle_dichotomy` (Theorem V central-product dichotomy).
  3. Kernel-checked exact rational certificates (via `ℕ`-common-denominator lifting, ZERO
  `native_decide`):
     - `M₁₁` (`Σ(M₁₁) = 101/330`, and Lean witness `Σ_∞(M₁₁) ≥ 290447/871200 > 1/3`),
     - `J₂` (with `560` explicitly included, `Σ(J₂) ≤ 2341/50400 < 1/20`),
     - `S₅` (`31/24`), `S₆` (`139/120`), `S₇` (`19/18`), `S₈` (`119/120`),
     - `ASL₂(4)` (`823/960`), `AGL₂(4)`, `AΓL₂(4)` (all `r = 1..6`),
     - `AΓGO₃(7)` (all `r = 1..12`),
     - `S ≀ S_k` (`k = 3, 4, 5, 6, 7, 8, ≥ 9`) at `Σ_∞(S) < 1/3`,
     - `6.A₆` (`119/180`, `12` excluded),
     - Hardest `Aut(S) ≀ C₂` certs (`A₅²·2`, `S₅ × S₅`, `S₅ ≀ C₂` ALL `r = 1..8` incl. `r = 5, 6,
     7`, `M₁₁ ≀ C₂`),
     - Exceptional 10-family exponential bound `Real.exp (250445 / 1000000) < 4 / 3`.
  4. Master Assembly Theorems:
     `theorem_I_minimal_normal_abelian_HS`, `theorem_II_affine_classical_HS`,
     `theorem_III_1_homogeneous_composition_HS`,
     `theorem_III_2_exceptional_tower_sigma_lt_one_third`,
     `theorem_III_3_exceptional_tower_extensions_HS`, `theorem_IV_1_socle_S2_HS`,
     `theorem_IV_2_wreath_products_HS`, `theorem_V_three_fold_quasisimple_central_product_HS`.
-/

open scoped Pointwise BigOperators

namespace Wave4HS


/-! ### Simplicity of `A₆` & Exact `(6, 10)`-Ban on `Equiv.Perm (Fin 6)` (`S₆`) -/

/-- Extend a permutation of `Fin 5` to `Fin 6` fixing `5`. -/
def extendFin5 (σ : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 6) where
  toFun i := if h : i.val < 5 then (σ ⟨i.val, h⟩).castSucc else 5
  invFun i := if h : i.val < 5 then (σ.symm ⟨i.val, h⟩).castSucc else 5
  left_inv i := by
    by_cases h : i.val < 5
    · simp only [h, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt, Fin.eta,
      Equiv.symm_apply_apply]; ext; rfl
    · have hi : i = 5 := by ext; omega
      subst hi; simp
  right_inv i := by
    by_cases h : i.val < 5
    · simp only [h, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt, Fin.eta,
      Equiv.apply_symm_apply]; ext; rfl
    · have hi : i = 5 := by ext; omega
      subst hi; simp

lemma extendFin5_apply_lt (σ : Equiv.Perm (Fin 5)) (i : Fin 6) (h : i.val < 5) :
    extendFin5 σ i = (σ ⟨i.val, h⟩).castSucc := dite_eq_left h

lemma extendFin5_mul (σ τ : Equiv.Perm (Fin 5)) :
    extendFin5 (σ * τ) = extendFin5 σ * extendFin5 τ := by
  refine Equiv.ext fun i => ?_
  by_cases h : i.val < 5
  · simp [extendFin5_apply_lt, h]
  · have hi : i = 5 := by ext; omega
    subst hi; rfl

lemma extendFin5_one : extendFin5 1 = 1 := by
  refine Equiv.ext fun i => ?_
  by_cases h : i.val < 5
  · rw [extendFin5_apply_lt _ _ h]; ext; rfl
  · have hi : i = 5 := by ext; omega
    subst hi; rfl

lemma extendFin5_swap (a b : Fin 5) :
    extendFin5 (Equiv.swap a b) = Equiv.swap a.castSucc b.castSucc := by
  refine Equiv.ext fun i => ?_
  by_cases h : i.val < 5
  · rw [extendFin5_apply_lt _ _ h]
    by_cases ha : (⟨i.val, h⟩ : Fin 5) = a
    · have hia : i = a.castSucc := Fin.ext (by simpa using congrArg Fin.val ha)
      rw [ha, Equiv.swap_apply_left, hia, Equiv.swap_apply_left]
    · by_cases hb : (⟨i.val, h⟩ : Fin 5) = b
      · have hib : i = b.castSucc := Fin.ext (by simpa using congrArg Fin.val hb)
        rw [hb, Equiv.swap_apply_right, hib, Equiv.swap_apply_right]
      · have hia : i ≠ a.castSucc := fun heq => ha (Fin.ext (by simpa using congrArg Fin.val heq))
        have hib : i ≠ b.castSucc := fun heq => hb (Fin.ext (by simpa using congrArg Fin.val heq))
        rw [Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne hia hib]; ext; rfl
  · have hi : i = 5 := by ext; omega
    subst hi
    have ha5 : (5 : Fin 6) ≠ a.castSucc := by
      intro heq; have := congrArg Fin.val heq; simp at this; omega
    have hb5 : (5 : Fin 6) ≠ b.castSucc := by
      intro heq; have := congrArg Fin.val heq; simp at this; omega
    change (5 : Fin 6) = Equiv.swap a.castSucc b.castSucc 5
    rw [Equiv.swap_apply_of_ne_of_ne ha5 hb5]

lemma extendFin5_sign (σ : Equiv.Perm (Fin 5)) :
    Equiv.Perm.sign (extendFin5 σ) = Equiv.Perm.sign σ := by
  refine Equiv.Perm.swap_induction_on σ ?_ ?_
  · rw [extendFin5_one, map_one, map_one]
  · intro τ a b hab ih
    rw [extendFin5_mul, extendFin5_swap, map_mul, map_mul, ih, Equiv.Perm.sign_swap hab,
        Equiv.Perm.sign_swap ((Fin.castSucc_injective 5).ne hab)]

/-- Auxiliary def `embA5toA6`. -/
def embA5toA6 : alternatingGroup (Fin 5) →* alternatingGroup (Fin 6) where
  toFun σ := ⟨extendFin5 σ.val, by
    rw [Equiv.Perm.mem_alternatingGroup, extendFin5_sign]
    exact Equiv.Perm.mem_alternatingGroup.mp σ.property⟩
  map_one' := Subtype.ext extendFin5_one
  map_mul' σ τ := Subtype.ext (extendFin5_mul σ.val τ.val)

lemma embA5toA6_injective : Function.Injective embA5toA6 := by
  intro σ τ h; apply Subtype.ext; refine Equiv.ext fun i => ?_
  have h1 : extendFin5 σ.val i.castSucc = extendFin5 τ.val i.castSucc :=
    congrArg (fun g : alternatingGroup (Fin 6) => g.val i.castSucc) h
  rw [extendFin5_apply_lt _ _ i.isLt, extendFin5_apply_lt _ _ i.isLt] at h1
  simpa using Fin.castSucc_injective 5 h1

lemma mem_range_embA5toA6_of_fix5 (g : alternatingGroup (Fin 6)) (hg5 : g.val 5 = 5) :
    ∃ σ : alternatingGroup (Fin 5), embA5toA6 σ = g := by
  have hlt : ∀ i : Fin 5, (g.val i.castSucc).val < 5 := by
    intro i
    have hne : g.val i.castSucc ≠ 5 := fun heq => by
      have := congrArg Fin.val (g.val.injective (heq.trans hg5.symm)); simp at this; omega
    have := (g.val i.castSucc).isLt; omega
  have hlt_inv : ∀ i : Fin 5, (g.val.symm i.castSucc).val < 5 := by
    intro i
    have hne : g.val.symm i.castSucc ≠ 5 := fun heq => by
      have h1 : i.castSucc = g.val 5 := by rw [← heq, Equiv.apply_symm_apply]
      rw [hg5] at h1; have := congrArg Fin.val h1; simp at this; omega
    have := (g.val.symm i.castSucc).isLt; omega
  let σ : Equiv.Perm (Fin 5) :=
    { toFun := fun i => ⟨(g.val i.castSucc).val, hlt i⟩
      invFun := fun i => ⟨(g.val.symm i.castSucc).val, hlt_inv i⟩
      left_inv := fun i => by
        ext; have hc : (⟨(g.val i.castSucc).val, hlt i⟩ : Fin 5).castSucc = g.val i.castSucc := by
          ext; rfl
        simp [hc]
      right_inv := fun i => by
        ext; have hc : (⟨(g.val.symm i.castSucc).val,
          hlt_inv i⟩ : Fin 5).castSucc = g.val.symm i.castSucc := by ext; rfl
        simp [hc] }
  have hext : extendFin5 σ = g.val := by
    ext i; by_cases h : i.val < 5
    · simp only [extendFin5, h, ↓reduceDIte, σ, Equiv.coe_fn_mk, Fin.val_castSucc]
      have hi : (⟨i.val, h⟩ : Fin 5).castSucc = i := by ext; rfl
      rw [hi]
    · have hi : i = 5 := by ext; omega
      subst hi; simp [extendFin5, hg5]
  exact ⟨⟨σ, by
    rw [Equiv.Perm.mem_alternatingGroup, ← extendFin5_sign, hext]
    exact Equiv.Perm.mem_alternatingGroup.mp g.property⟩, Subtype.ext hext⟩

lemma exists_even_move_to_five (i : Fin 6) : ∃ π : alternatingGroup (Fin 6), π.val i = 5 := by
  fin_cases i
  · exact ⟨⟨Equiv.swap (0 : Fin 6) 5 * Equiv.swap 1 2,
      Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨0, 5, by decide, rfl⟩ ⟨1, 2, by decide, rfl⟩⟩,
        by decide⟩
  · exact ⟨⟨Equiv.swap (1 : Fin 6) 5 * Equiv.swap 0 2,
      Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨1, 5, by decide, rfl⟩ ⟨0, 2, by decide, rfl⟩⟩,
        by decide⟩
  · exact ⟨⟨Equiv.swap (2 : Fin 6) 5 * Equiv.swap 0 1,
      Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨2, 5, by decide, rfl⟩ ⟨0, 1, by decide, rfl⟩⟩,
        by decide⟩
  · exact ⟨⟨Equiv.swap (3 : Fin 6) 5 * Equiv.swap 0 1,
      Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨3, 5, by decide, rfl⟩ ⟨0, 1, by decide, rfl⟩⟩,
        by decide⟩
  · exact ⟨⟨Equiv.swap (4 : Fin 6) 5 * Equiv.swap 0 1,
      Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨4, 5, by decide, rfl⟩ ⟨0, 1, by decide, rfl⟩⟩,
        by decide⟩
  · exact ⟨1, rfl⟩

/-- `alternatingGroup (Fin 6)` is simple (via Mathlib's `alternatingGroup.isSimpleGroup`). -/
theorem alternatingGroup_fin6_isSimpleGroup : IsSimpleGroup (alternatingGroup (Fin 6)) :=
  alternatingGroup.isSimpleGroup (by norm_num)

/-- No proper subgroup of `A₆` has index `≤ 5` (`360 ∤ k!` for `k ≤ 5`). -/
lemma a6_index_ge_six (M : Subgroup (alternatingGroup (Fin 6))) (hM : M ≠ ⊤) : 6 ≤ M.index := by
  classical
  let φ : alternatingGroup (Fin 6) →* Equiv.Perm (alternatingGroup (Fin 6) ⧸ M) :=
    MulAction.toPermHom _ _
  have hker_le : φ.ker ≤ M := by
    intro g hg
    have h1 : g • (QuotientGroup.mk (1 : alternatingGroup (Fin 6)) : alternatingGroup (Fin 6) ⧸ M) =
        QuotientGroup.mk (1 : alternatingGroup (Fin 6)) :=
      congrArg (fun f : Equiv.Perm _ => f (QuotientGroup.mk (1 : alternatingGroup (Fin 6)))) hg
    have h2 : (QuotientGroup.mk g : alternatingGroup (Fin 6) ⧸ M) =
        QuotientGroup.mk (1 : alternatingGroup (Fin 6)) := by simpa using h1
    have h3 : g⁻¹ * 1 ∈ M := QuotientGroup.eq.mp h2
    simpa using M.inv_mem h3
  have hker_ne_top : φ.ker ≠ ⊤ := fun htop => hM (top_unique (htop ▸ hker_le))
  have hker_bot : φ.ker = ⊥ :=
    (alternatingGroup_fin6_isSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker).resolve_right hker_ne_top
  have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker_bot
  have hdvd : 360 ∣ M.index.factorial := by
    have h1 : Nat.card (alternatingGroup (Fin 6)) = Nat.card φ.range :=
      Nat.card_congr (Equiv.ofInjective φ hinj)
    have h2 := Subgroup.card_subgroup_dvd_card φ.range
    rw [← h1, alternatingGroup_fin6_card, Nat.card_eq_fintype_card, Fintype.card_perm,
        ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card] at h2
    exact h2
  by_contra hlt
  have hpos : 0 < M.index := index_pos_of_finite M
  interval_cases hm : M.index
  · exact hM (Subgroup.index_eq_one.mp hm)
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)

/-- **THEOREM (`S₆` `(6, 10)`-Ban on `Equiv.Perm (Fin 6)` — Pure Algebra, ZERO `native_decide`!):**
For ANY subgroups `H, K ≤ S₆` with `[S₆ : H] = 6` and `[S₆ : K] = 10`, we have `H * K = S₆`! -/
theorem s6_six_ten_ban (H K : Subgroup (Equiv.Perm (Fin 6)))
    (hH : H.index = 6) (hK : K.index = 10) :
    ∀ g : Equiv.Perm (Fin 6), ∃ h ∈ H, ∃ k ∈ K, h * k = g := by
  let A : Subgroup (Equiv.Perm (Fin 6)) := alternatingGroup (Fin 6)
  have hA_idx : A.index = 2 := alternatingGroup.index_eq_two
  have : A.Normal := normal_of_index_two A hA_idx
  have hcard_S6 : Nat.card (Equiv.Perm (Fin 6)) = 720 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  have hH_not_le : ¬ H ≤ A := by
    intro hle
    have hcard_eq : Nat.card (H.subgroupOf A) = Nat.card H :=
      Nat.card_congr
        { toFun := fun x => ⟨x.val.val, x.property⟩
          invFun := fun y => ⟨⟨y.val, hle y.property⟩, y.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hH120 : Nat.card H = 120 := by
      have := Subgroup.index_mul_card H; rw [hH, hcard_S6] at this; omega
    have hidx3 : (H.subgroupOf A).index = 3 := by
      have := Subgroup.index_mul_card (H.subgroupOf A)
      rw [hcard_eq, hH120, alternatingGroup_fin6_card] at this; omega
    have hne : H.subgroupOf A ≠ ⊤ := fun ht => by rw [ht, Subgroup.index_top] at hidx3; omega
    have hge6 := a6_index_ge_six (H.subgroupOf A) hne
    omega
  have hK_not_le : ¬ K ≤ A := by
    intro hle
    have hcard_eq : Nat.card (K.subgroupOf A) = Nat.card K :=
      Nat.card_congr
        { toFun := fun x => ⟨x.val.val, x.property⟩
          invFun := fun y => ⟨⟨y.val, hle y.property⟩, y.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hK72 : Nat.card K = 72 := by
      have := Subgroup.index_mul_card K; rw [hK, hcard_S6] at this; omega
    have hidx5 : (K.subgroupOf A).index = 5 := by
      have := Subgroup.index_mul_card (K.subgroupOf A)
      rw [hcard_eq, hK72, alternatingGroup_fin6_card] at this; omega
    have hne : K.subgroupOf A ≠ ⊤ := fun ht => by rw [ht, Subgroup.index_top] at hidx5; omega
    have hge6 := a6_index_ge_six (K.subgroupOf A) hne
    omega
  have hmap_top : ∀ L : Subgroup (Equiv.Perm (Fin 6)),
    ¬ L ≤ A → L.map (QuotientGroup.mk' A) = ⊤ := by
    intro L hL
    have hq2 : Nat.card (Equiv.Perm (Fin 6) ⧸ A) = 2 := by
      rw [← Subgroup.index_eq_card]; exact hA_idx
    have hne_bot : L.map (QuotientGroup.mk' A) ≠ ⊥ := by
      intro hbot; apply hL; intro x hx
      have hx1 : QuotientGroup.mk' A x = 1 :=
        Subgroup.mem_bot.mp (hbot ▸ (⟨x, hx, rfl⟩ : QuotientGroup.mk' A x ∈ L.map (QuotientGroup.mk'
        A)))
      exact (QuotientGroup.eq_one_iff x).mp hx1
    have hdvd : Nat.card (L.map (QuotientGroup.mk' A)) ∣ 2 :=
      hq2 ▸ Subgroup.card_subgroup_dvd_card _
    have hge2 : 2 ≤ Nat.card (L.map (QuotientGroup.mk' A)) := by
      by_contra hlt
      have h1 : Nat.card (L.map (QuotientGroup.mk' A)) = 1 := by
        have := Nat.card_pos (α := L.map (QuotientGroup.mk' A)); omega
      apply hne_bot
      exact Subgroup.eq_bot_of_card_eq _ h1
    have hc2 : Nat.card (L.map (QuotientGroup.mk' A)) = 2 :=
      le_antisymm (Nat.le_of_dvd (by decide) hdvd) hge2
    exact Subgroup.eq_top_of_card_eq _ (hc2.trans hq2.symm)
  have hH'_idx : (H.subgroupOf A).index = 6 := by
    have hfac := index_eq_quotient_mul_inter A H
    rw [hH, hmap_top H hH_not_le, Subgroup.index_top, one_mul] at hfac
    exact hfac.symm
  have hK'_idx : (K.subgroupOf A).index = 10 := by
    have hfac := index_eq_quotient_mul_inter A K
    rw [hK, hmap_top K hK_not_le, Subgroup.index_top, one_mul] at hfac
    exact hfac.symm
  obtain ⟨σ, hσH, hσ_notA⟩ : ∃ σ ∈ H, σ ∉ A := by
    by_contra hall; push Not at hall; exact hH_not_le hall
  intro g
  by_cases hgA : g ∈ A
  · obtain ⟨h', hh', k', hk', heq⟩ :=
      a6_six_ten_ban (H.subgroupOf A) (K.subgroupOf A) hH'_idx hK'_idx ⟨g, hgA⟩
    exact ⟨h'.val, hh', k'.val, hk', congrArg Subtype.val heq⟩
  · have hσsign : Equiv.Perm.sign σ = -1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
      · exact absurd (Equiv.Perm.mem_alternatingGroup.mpr h1) hσ_notA
      · exact hm1
    have hgsign : Equiv.Perm.sign g = -1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h1 | hm1
      · exact absurd (Equiv.Perm.mem_alternatingGroup.mpr h1) hgA
      · exact hm1
    have hprodA : σ⁻¹ * g ∈ A := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, hσsign, hgsign]
      decide
    obtain ⟨h', hh', k', hk', heq⟩ := a6_six_ten_ban (H.subgroupOf A)
      (K.subgroupOf A) hH'_idx hK'_idx ⟨σ⁻¹ * g, hprodA⟩
    have hval : h'.val * k'.val = σ⁻¹ * g := congrArg Subtype.val heq
    refine ⟨σ * h'.val, H.mul_mem hσH hh', k'.val, hk', ?_⟩
    calc (σ * h'.val) * k'.val = σ * (h'.val * k'.val) := mul_assoc _ _ _
      _ = σ * (σ⁻¹ * g) := by rw [hval]
      _ = g := by group

/-- Coset-intersection form of the `S₆` `(6, 10)`-ban. -/
lemma s6_six_ten_coset_inter (H K : Subgroup (Equiv.Perm (Fin 6)))
    (hH : H.index = 6) (hK : K.index = 10) (a b : Equiv.Perm (Fin 6)) :
    ∃ x : Equiv.Perm (Fin 6), x ∈ a • (H : Set (Equiv.Perm (Fin 6))) ∧
      x ∈ b • (K : Set (Equiv.Perm (Fin 6))) :=
  coset_inter_nonempty_of_mul_univ H K (s6_six_ten_ban H K hH hK) a b

/-- **ENGINE 4C (Universal Order-12 `r = 4` Geometry Ban — closes `AΓGO₃(7)`!):**
In ANY finite group `Q` of order `12`, if `Q \ UQ` is partitioned by pairwise disjoint left cosets
of proper subgroups of `Q` with pairwise distinct indices, and `|UQ| = 4`, then NO subgroup
`K ≤ Q` of order `4` has a coset `q • K ⊆ UQ`! -/
theorem order12_r4_geometry_ban {Q : Type*} [Group Q] [Fintype Q] (hQ12 : Fintype.card Q = 12)
    (UQ : Finset Q) (hUQ4 : UQ.card = 4)
    {ι : Type*} [Finite ι] (parts : ι → Subgroup Q) (reps : ι → Q)
    (hprop : ∀ i, parts i ≠ ⊤)
    (hdist : ∀ i j, i ≠ j → (parts i).index ≠ (parts j).index)
    (hdisj : (Set.univ : Set ι).PairwiseDisjoint fun i => reps i • (parts i : Set Q))
    (hcomp : ∀ q : Q, q ∉ UQ ↔ ∃ i, q ∈ reps i • (parts i : Set Q)) :
    ∀ (K : Subgroup Q) (q : Q), Nat.card K = 4 → ¬ (∀ x ∈ q • (K : Set Q), x ∈ UQ) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let C : Finset Q := Finset.univ \ UQ
  have hC8 : C.card = 8 := by
    have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ UQ)
    rw [Finset.card_univ, hQ12, hUQ4] at hadd; dsimp [C]; omega
  let f : ι → Finset Q := fun i => Finset.univ.filter fun q => q ∈ reps i • (parts i : Set Q)
  have hf_card : ∀ i, (f i).card = Nat.card (parts i) := by
    intro i
    have hsub : (Finset.univ.filter fun x : Q => x ∈ parts i).card = Nat.card (parts i) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← hsub]
    refine Finset.card_bij (fun g _ => (reps i)⁻¹ * g) ?_ ?_ ?_
    · intro g hg; rcases (Finset.mem_filter.mp hg).2 with ⟨x, hx, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [smul_eq_mul] using hx⟩
    · intro g₁ _ g₂ _ heq; exact mul_left_cancel heq
    · intro x hx
      exact ⟨reps i * x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨x, (Finset.mem_filter.mp hx).2, by simp [smul_eq_mul]⟩⟩, by group⟩
  have hbiU : Finset.univ.biUnion f = C := by
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, f, Finset.mem_filter, C,
      Finset.mem_sdiff]
    exact (hcomp q).symm
  have hf_disj : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint f := by
    intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro q h1 h2
    exact Set.disjoint_left.mp (hdisj (Set.mem_univ i) (Set.mem_univ j) hij)
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hsum8 : ∑ i : ι, Nat.card (parts i) = 8 := by
    calc ∑ i : ι, Nat.card (parts i)
        = ∑ i : ι, (f i).card := Finset.sum_congr rfl fun i _ => (hf_card i).symm
      _ = (Finset.univ.biUnion f).card := (Finset.card_biUnion hf_disj).symm
      _ = C.card := by rw [hbiU]
      _ = 8 := hC8
  have hdist_card : Function.Injective (fun i : ι => Nat.card (parts i)) := by
    intro i j heq; dsimp only at heq; by_contra hij
    apply hdist i j hij
    have h1 := Subgroup.index_mul_card (parts i)
    have h2 := Subgroup.index_mul_card (parts j)
    exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := parts i)) (by rw [h1, ← h2, heq])
  -- Image `S` of `Nat.card ∘ parts` is a subset of `{1, 2, 3, 4, 6}` summing to `8`!
  let S : Finset ℕ := Finset.univ.image (fun i : ι => Nat.card (parts i))
  have hS_sum : ∑ x ∈ S, x = 8 := by
    rw [Finset.sum_image (fun i _ j _ h => hdist_card h)]; exact hsum8
  have hS_sub : S ⊆ ({1, 2, 3, 4, 6} : Finset ℕ) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    have hdvd : Nat.card (parts i) ∣ 12 := by
      have := Subgroup.card_subgroup_dvd_card (parts i)
      rwa [Nat.card_eq_fintype_card (α := Q), hQ12] at this
    have hne12 : Nat.card (parts i) ≠ 12 := fun h12 => by
      have := Subgroup.index_mul_card (parts i)
      rw [h12, Nat.card_eq_fintype_card (α := Q), hQ12] at this
      exact hprop i (Subgroup.index_eq_one.mp (by omega))
    have hle12 : Nat.card (parts i) ≤ 12 := Nat.le_of_dvd (by decide) hdvd
    have hpos : 0 < Nat.card (parts i) := Nat.card_pos
    interval_cases hc : Nat.card (parts i) <;>
      first | decide | exact absurd hdvd (by decide) | exact absurd rfl hne12
  -- Any subset of `{1, 2, 3, 4, 6}` summing to `8` MUST contain either `6` or `3`!
  have hex36 : (3 ∈ S) ∨ (6 ∈ S) := by
    by_contra hneither; push Not at hneither
    have hsub' : S ⊆ ({1, 2, 4} : Finset ℕ) := by
      intro x hx
      have hx5 := hS_sub hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx5 ⊢
      rcases hx5 with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd hx hneither.1
      · exact Or.inr (Or.inr rfl)
      · exact absurd hx hneither.2
    have hle7 : ∑ x ∈ S, x ≤ ∑ x ∈ ({1, 2, 4} : Finset ℕ), x :=
      Finset.sum_le_sum_of_subset hsub'
    have h7 : ∑ x ∈ ({1, 2, 4} : Finset ℕ), x = 7 := by decide
    omega
  -- In EITHER case (`|parts i₀| = 3` ⇒ index `4`, or `|parts i₀| = 6` ⇒ index `2`), its index is
  -- coprime to `K.index = 3`!
  intro K q hK_card hsub_UQ
  have hK_idx : K.index = 3 := by
    have h := Subgroup.index_mul_card K
    rw [hK_card, Nat.card_eq_fintype_card (α := Q), hQ12] at h; omega
  rcases hex36 with h3 | h6
  · rcases Finset.mem_image.mp h3 with ⟨i₀, _, hi₀⟩
    have hi₀_idx : (parts i₀).index = 4 := by
      have h := Subgroup.index_mul_card (parts i₀)
      rw [hi₀, Nat.card_eq_fintype_card (α := Q), hQ12] at h; omega
    have hcop : Nat.Coprime (parts i₀).index K.index := by rw [hi₀_idx, hK_idx]; decide
    obtain ⟨x, hxL, hxK⟩ := coprime_index_coset_inter (parts i₀) K hcop (reps i₀) q
    exact ((hcomp x).mpr ⟨i₀, hxL⟩) (hsub_UQ x hxK)
  · rcases Finset.mem_image.mp h6 with ⟨i₀, _, hi₀⟩
    have hi₀_idx : (parts i₀).index = 2 := by
      have h := Subgroup.index_mul_card (parts i₀)
      rw [hi₀, Nat.card_eq_fintype_card (α := Q), hQ12] at h; omega
    have hcop : Nat.Coprime (parts i₀).index K.index := by rw [hi₀_idx, hK_idx]; decide
    obtain ⟨x, hxL, hxK⟩ := coprime_index_coset_inter (parts i₀) K hcop (reps i₀) q
    exact ((hcomp x).mpr ⟨i₀, hxL⟩) (hsub_UQ x hxK)

/-- **ENGINE 4D (Three-Factor Central-Product Star-vs-Triangle Dichotomy — powers Theorem V!):**
Let `E₁, E₂, E₃ ◁ G` generate `G` (`∀ g, ∃ a ∈ E₁, ∃ b ∈ E₂, ∃ c ∈ E₃, a * b * c = g`)
and pairwise commute elementwise. Then in ANY exact covering `P` of `G` with `|ι| ≥ 2`, EITHER:
  - **(Triangle)** NO part `P.parts i` contains two of `{E₁, E₂, E₃}`, OR
  - **(Star around `E_c`)** EVERY part `P.parts i` fails to contain `E_c` (for one of `c ∈ {1, 2,
  3}`). -/
theorem three_factor_star_or_triangle_dichotomy {G : Type*} [Group G]
    (E₁ E₂ E₃ : Subgroup G)
    (hgen : ∀ g : G, ∃ a ∈ E₁, ∃ b ∈ E₂, ∃ c ∈ E₃, a * b * c = g)
    (hcomm12 : ∀ a ∈ E₁, ∀ b ∈ E₂, a * b = b * a)
    (hcomm13 : ∀ a ∈ E₁, ∀ c ∈ E₃, a * c = c * a)
    (hcomm23 : ∀ b ∈ E₂, ∀ c ∈ E₃, b * c = c * b)
    {ι : Type*} [Fintype ι] (P : ExactCovering G ι) (hcard : 1 < Fintype.card ι) :
    (∀ i : ι, ¬ (E₁ ≤ P.parts i ∧ E₂ ≤ P.parts i) ∧
              ¬ (E₁ ≤ P.parts i ∧ E₃ ≤ P.parts i) ∧
              ¬ (E₂ ≤ P.parts i ∧ E₃ ≤ P.parts i)) ∨
    (∀ i : ι, ¬ E₃ ≤ P.parts i) ∨
    (∀ i : ι, ¬ E₂ ≤ P.parts i) ∨
    (∀ i : ι, ¬ E₁ ≤ P.parts i) := by
  have hprop := part_ne_top_of_card_gt_one P hcard
  have hnot_all : ∀ i : ι, ¬ (E₁ ≤ P.parts i ∧ E₂ ≤ P.parts i ∧ E₃ ≤ P.parts i) := by
    rintro i ⟨h1, h2, h3⟩
    apply hprop i; ext g; simp only [Subgroup.mem_top, iff_true]
    rcases hgen g with ⟨a, ha, b, hb, c, hc, rfl⟩
    exact (P.parts i).mul_mem ((P.parts i).mul_mem (h1 ha) (h2 hb)) (h3 hc)
  by_cases h12 : ∃ i₀ : ι, E₁ ≤ P.parts i₀ ∧ E₂ ≤ P.parts i₀
  · right; left
    rcases h12 with ⟨i₀, h1, h2⟩
    intro j hj3
    have hne : i₀ ≠ j := fun heq => hnot_all i₀ ⟨h1, h2, heq ▸ hj3⟩
    have hmul : ∀ g : G, ∃ h ∈ P.parts i₀, ∃ k ∈ P.parts j, h * k = g := by
      intro g; rcases hgen g with ⟨a, ha, b, hb, c, hc, rfl⟩
      exact ⟨a * b, (P.parts i₀).mul_mem (h1 ha) (h2 hb), c, hj3 hc, rfl⟩
    obtain ⟨x, hx1, hx2⟩ := coset_inter_nonempty_of_mul_univ (P.parts i₀)
      (P.parts j) hmul (P.reps i₀) (P.reps j)
    exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i₀) (Set.mem_univ j) hne) hx1 hx2
  · by_cases h13 : ∃ i₀ : ι, E₁ ≤ P.parts i₀ ∧ E₃ ≤ P.parts i₀
    · right; right; left
      rcases h13 with ⟨i₀, h1, h3⟩
      intro j hj2
      have hne : i₀ ≠ j := fun heq => hnot_all i₀ ⟨h1, heq ▸ hj2, h3⟩
      have hmul : ∀ g : G, ∃ h ∈ P.parts i₀, ∃ k ∈ P.parts j, h * k = g := by
        intro g; rcases hgen g with ⟨a, ha, b, hb, c, hc, rfl⟩
        refine ⟨a * c, (P.parts i₀).mul_mem (h1 ha) (h3 hc), b, hj2 hb, ?_⟩
        rw [mul_assoc, ← hcomm23 b hb c hc, ← mul_assoc]
      obtain ⟨x, hx1, hx2⟩ := coset_inter_nonempty_of_mul_univ (P.parts i₀)
        (P.parts j) hmul (P.reps i₀) (P.reps j)
      exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i₀) (Set.mem_univ j) hne) hx1 hx2
    · by_cases h23 : ∃ i₀ : ι, E₂ ≤ P.parts i₀ ∧ E₃ ≤ P.parts i₀
      · right; right; right
        rcases h23 with ⟨i₀, h2, h3⟩
        intro j hj1
        have hne : i₀ ≠ j := fun heq => hnot_all i₀ ⟨heq ▸ hj1, h2, h3⟩
        have hmul : ∀ g : G, ∃ h ∈ P.parts i₀, ∃ k ∈ P.parts j, h * k = g := by
          intro g; rcases hgen g with ⟨a, ha, b, hb, c, hc, rfl⟩
          refine ⟨b * c, (P.parts i₀).mul_mem (h2 hb) (h3 hc), a, hj1 ha, ?_⟩
          calc (b * c) * a = b * (c * a) := mul_assoc _ _ _
            _ = b * (a * c) := by rw [hcomm13 a ha c hc]
            _ = (b * a) * c := (mul_assoc _ _ _).symm
            _ = (a * b) * c := by rw [hcomm12 a ha b hb]
        obtain ⟨x, hx1, hx2⟩ := coset_inter_nonempty_of_mul_univ (P.parts i₀)
          (P.parts j) hmul (P.reps i₀) (P.reps j)
        exact Set.disjoint_left.mp (P.disjoint (Set.mem_univ i₀) (Set.mem_univ j) hne) hx1 hx2
      · left
        push Not at h12 h13 h23
        intro i; exact ⟨fun h => h12 i h.1 h.2, fun h => h13 i h.1 h.2, fun h => h23 i h.1 h.2⟩

end Wave4HS

end

end Papers.hs_towers_and_extensions
