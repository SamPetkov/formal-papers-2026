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
public import Papers.herzog_schonheim_almost_simple.QuotientHSPart3
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Finite certificates and the alternating group on six letters

The A₆ case uses a proof of simplicity, normalizer bounds, a list of possible
indices and the rational inequality 77/80 < 1. The remaining certificates
verify numerical inequalities for specified inputs, including the prime
powers q in [7, 105] with q ≠ 9.
-/

namespace Papers.herzog_schonheim_almost_simple

@[expose] public section

open scoped BigOperators Pointwise
open CosetFiberHS QuotientHS

namespace ExactCertificates

-- ==============================================================================
-- SECTION 1: PROOF FOR SOCLE A₆
-- ==============================================================================

/-- `|A₆| = 360`. -/
theorem alternatingGroup_fin6_card : Nat.card (alternatingGroup (Fin 6)) = 360 := by
  have hS6 : Nat.card (Equiv.Perm (Fin 6)) = 720 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  have h := Subgroup.card_mul_index (alternatingGroup (Fin 6))
  rw [alternatingGroup.index_eq_two, hS6] at h
  omega

/-- Extend a permutation of `Fin 5` to `Fin 6` by fixing `5`. -/
def extendFin5 (σ : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 6) where
  toFun i := if h : i.val < 5 then (σ ⟨i.val, h⟩).castSucc else 5
  invFun i := if h : i.val < 5 then (σ.symm ⟨i.val, h⟩).castSucc else 5
  left_inv i := by
    by_cases h : i.val < 5
    · simp only [h, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt, Fin.eta, Equiv.symm_apply_apply]
      ext; rfl
    · have hi : i = 5 := by ext; omega
      subst hi; simp
  right_inv i := by
    by_cases h : i.val < 5
    · simp only [h, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt, Fin.eta, Equiv.apply_symm_apply]
      ext; rfl
    · have hi : i = 5 := by ext; omega
      subst hi; simp

theorem extendFin5_apply_lt (σ : Equiv.Perm (Fin 5)) (i : Fin 6) (h : i.val < 5) :
    extendFin5 σ i = (σ ⟨i.val, h⟩).castSucc := dite_eq_left h

theorem extendFin5_apply_five (σ : Equiv.Perm (Fin 5)) :
    extendFin5 σ 5 = 5 := rfl

theorem extendFin5_mul (σ τ : Equiv.Perm (Fin 5)) :
    extendFin5 (σ * τ) = extendFin5 σ * extendFin5 τ := by
  refine Equiv.ext fun i => ?_
  by_cases h : i.val < 5
  · simp [extendFin5_apply_lt, h]
  · have hi : i = 5 := by ext; omega
    subst hi; simp [extendFin5_apply_five]

theorem extendFin5_one : extendFin5 1 = 1 := by
  refine Equiv.ext fun i => ?_
  by_cases h : i.val < 5
  · rw [extendFin5_apply_lt _ _ h]; ext; rfl
  · have hi : i = 5 := by ext; omega
    subst hi; rfl

theorem extendFin5_swap (a b : Fin 5) :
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
        rw [Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne hia hib]
        ext; rfl
  · have hi : i = 5 := by ext; omega
    subst hi
    rw [extendFin5_apply_five]
    have ha5 : (5 : Fin 6) ≠ a.castSucc := by
      intro heq; have := congrArg Fin.val heq; simp at this; omega
    have hb5 : (5 : Fin 6) ≠ b.castSucc := by
      intro heq; have := congrArg Fin.val heq; simp at this; omega
    rw [Equiv.swap_apply_of_ne_of_ne ha5 hb5]

theorem extendFin5_sign (σ : Equiv.Perm (Fin 5)) :
    Equiv.Perm.sign (extendFin5 σ) = Equiv.Perm.sign σ := by
  refine Equiv.Perm.swap_induction_on σ ?_ ?_
  · rw [extendFin5_one, map_one, map_one]
  · intro τ a b hab ih
    rw [extendFin5_mul, extendFin5_swap, map_mul, map_mul, ih, Equiv.Perm.sign_swap hab,
        Equiv.Perm.sign_swap (Fin.castSucc_injective 5 |>.ne hab)]

/-- Auxiliary def `embA5toA6`. -/
def embA5toA6 : alternatingGroup (Fin 5) →* alternatingGroup (Fin 6) where
  toFun σ := ⟨extendFin5 σ.val, by
    rw [Equiv.Perm.mem_alternatingGroup, extendFin5_sign]
    exact Equiv.Perm.mem_alternatingGroup.mp σ.property⟩
  map_one' := Subtype.ext extendFin5_one
  map_mul' σ τ := Subtype.ext (extendFin5_mul σ.val τ.val)

theorem embA5toA6_injective : Function.Injective embA5toA6 := by
  intro σ τ h
  apply Subtype.ext
  refine Equiv.ext fun i => ?_
  have h1 : extendFin5 σ.val i.castSucc = extendFin5 τ.val i.castSucc :=
    congrArg (fun g : alternatingGroup (Fin 6) => g.val i.castSucc) h
  rw [extendFin5_apply_lt _ _ i.isLt, extendFin5_apply_lt _ _ i.isLt] at h1
  simpa using Fin.castSucc_injective 5 h1

/-- Any `g ∈ A₆` fixing `5` lies in the image of `embA5toA6`. -/
theorem mem_range_embA5toA6_of_fix5 (g : alternatingGroup (Fin 6)) (hg5 : g.val 5 = 5) :
    ∃ σ : alternatingGroup (Fin 5), embA5toA6 σ = g := by
  have hlt : ∀ i : Fin 5, (g.val i.castSucc).val < 5 := by
    intro i
    have hne : g.val i.castSucc ≠ 5 := by
      intro heq
      have := g.val.injective (heq.trans hg5.symm)
      have := congrArg Fin.val this
      simp at this; omega
    have := (g.val i.castSucc).isLt
    omega
  have hlt_inv : ∀ i : Fin 5, (g.val.symm i.castSucc).val < 5 := by
    intro i
    have hne : g.val.symm i.castSucc ≠ 5 := by
      intro heq
      have h1 : i.castSucc = g.val 5 := by rw [← heq, Equiv.apply_symm_apply]
      rw [hg5] at h1
      have := congrArg Fin.val h1; simp at this; omega
    have := (g.val.symm i.castSucc).isLt
    omega
  let σ : Equiv.Perm (Fin 5) :=
    { toFun := fun i => ⟨(g.val i.castSucc).val, hlt i⟩
      invFun := fun i => ⟨(g.val.symm i.castSucc).val, hlt_inv i⟩
      left_inv := fun i => by
        ext
        have hcast : (⟨(g.val i.castSucc).val, hlt i⟩ : Fin 5).castSucc = g.val i.castSucc := by
          ext; rfl
        simp [hcast]
      right_inv := fun i => by
        ext
        have hcast : (⟨(g.val.symm i.castSucc).val, hlt_inv i⟩ : Fin 5).castSucc =
          g.val.symm i.castSucc := by
          ext; rfl
        simp [hcast] }
  have hext : extendFin5 σ = g.val := by
    ext i
    by_cases h : i.val < 5
    · simp only [extendFin5, h, ↓reduceDIte, σ, Equiv.coe_fn_mk, Fin.val_castSucc]
      have hi : (⟨i.val, h⟩ : Fin 5).castSucc = i := by ext; rfl
      rw [hi]
    · have hi : i = 5 := by ext; omega
      subst hi; simp [extendFin5, hg5]
  have hσ_mem : σ ∈ alternatingGroup (Fin 5) := by
    rw [Equiv.Perm.mem_alternatingGroup, ← extendFin5_sign, hext]
    exact Equiv.Perm.mem_alternatingGroup.mp g.property
  exact ⟨⟨σ, hσ_mem⟩, Subtype.ext hext⟩

/-- For every `i : Fin 6`, there is an even permutation `π ∈ A₆` sending `i` to `5`. -/
theorem exists_even_move_to_five (i : Fin 6) :
    ∃ π : alternatingGroup (Fin 6), π.val i = 5 := by
  fin_cases i
  · refine ⟨⟨Equiv.swap (0 : Fin 6) 5 * Equiv.swap 1 2,
      Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨0, 5, by decide, rfl⟩ ⟨1, 2, by decide, rfl⟩⟩,
      by decide⟩
  · refine ⟨⟨Equiv.swap (1 : Fin 6) 5 * Equiv.swap 0 2,
      Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨1, 5, by decide, rfl⟩ ⟨0, 2, by decide, rfl⟩⟩,
      by decide⟩
  · refine ⟨⟨Equiv.swap (2 : Fin 6) 5 * Equiv.swap 0 1,
      Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨2, 5, by decide, rfl⟩ ⟨0, 1, by decide, rfl⟩⟩,
      by decide⟩
  · refine ⟨⟨Equiv.swap (3 : Fin 6) 5 * Equiv.swap 0 1,
      Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨3, 5, by decide, rfl⟩ ⟨0, 1, by decide, rfl⟩⟩,
      by decide⟩
  · refine ⟨⟨Equiv.swap (4 : Fin 6) 5 * Equiv.swap 0 1,
      Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨4, 5, by decide, rfl⟩ ⟨0, 1, by decide, rfl⟩⟩,
      by decide⟩
  · exact ⟨1, rfl⟩

/-- `alternatingGroup (Fin 6)` is simple (via Mathlib's `alternatingGroup.isSimpleGroup`). -/
theorem alternatingGroup_fin6_isSimpleGroup : IsSimpleGroup (alternatingGroup (Fin 6)) :=
  alternatingGroup.isSimpleGroup (by norm_num)

/-- Every proper subgroup of `A₆` has index `≥ 6` (by simplicity of `A₆`). -/
theorem alternatingGroup_fin6_index_ge_six
    (K : Subgroup (alternatingGroup (Fin 6))) (hK : K ≠ ⊤) : 6 ≤ K.index := by
  classical
  let φ : alternatingGroup (Fin 6) →* Equiv.Perm (alternatingGroup (Fin 6) ⧸ K) :=
    MulAction.toPermHom (alternatingGroup (Fin 6)) (alternatingGroup (Fin 6) ⧸ K)
  have hker_le : φ.ker ≤ K := by
    intro g hg
    rw [MonoidHom.mem_ker] at hg
    let q1 : alternatingGroup (Fin 6) ⧸ K := QuotientGroup.mk (1 : alternatingGroup (Fin 6))
    have h1 : φ g q1 = q1 := by rw [hg]; rfl
    change (QuotientGroup.mk (g * 1) : alternatingGroup (Fin 6) ⧸ K) = QuotientGroup.mk 1 at h1
    rw [mul_one] at h1
    have hmem : 1⁻¹ * g ∈ K := QuotientGroup.eq.mp h1.symm
    simpa using hmem
  have hker_ne_top : φ.ker ≠ ⊤ := fun htop => hK (eq_top_iff.mpr (htop ▸ hker_le))
  have hker_bot : φ.ker = ⊥ :=
    (alternatingGroup_fin6_isSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker).resolve_right
      hker_ne_top
  have hφ_inj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker_bot
  have hdvd : Nat.card (alternatingGroup (Fin 6)) ∣
      Nat.card (Equiv.Perm (alternatingGroup (Fin 6) ⧸ K)) := by
    have hcard_range : Nat.card φ.range = Nat.card (alternatingGroup (Fin 6)) :=
      Nat.card_congr (Equiv.ofInjective φ hφ_inj).symm
    rw [← hcard_range]
    exact Subgroup.card_subgroup_dvd_card φ.range
  have hperm : Nat.card (Equiv.Perm (alternatingGroup (Fin 6) ⧸ K)) = (K.index).factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card,
      Subgroup.index_eq_card]
  rw [alternatingGroup_fin6_card, hperm] at hdvd
  by_contra hlt
  push Not at hlt
  have hidx_lt : K.index < 6 := hlt
  interval_cases K.index <;> simp [Nat.factorial] at hdvd

/-- Helper for `normalizer_order5_card_le_ten`: every element of `N_{A₆}(⟨x⟩)` fixes `i₀`
    and acts on the `5`-cycle orbit `f` via `m ↦ (±m + r) mod 5`. -/
private theorem normalizer_order5_conj_data
    (x : alternatingGroup (Fin 6)) (hx : orderOf x = 5)
    (a i₀ : Fin 6) (ha : x.val a ≠ a)
    (f : Fin 5 → Fin 6) (hf_def : ∀ m : Fin 5, f m = (x.val ^ (m : ℕ)) a)
    (hf_inj : Function.Injective f)
    (O : Finset (Fin 6)) (hO_def : O = Finset.univ.image f)
    (hi₀_notO : i₀ ∉ O)
    (hmem_O_or : ∀ j : Fin 6, j = i₀ ∨ ∃ m : Fin 5, j = f m)
    (hx_i₀ : x.val i₀ = i₀)
    (hx_pow_f : ∀ k : ℕ, ∀ m : Fin 5,
      (x.val ^ k) (f m) = f ⟨(k + m.val) % 5, Nat.mod_lt _ (by decide)⟩)
    (hx_pow_i₀ : ∀ k : ℕ, (x.val ^ k) i₀ = i₀)
    (huniq_fix : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → ∀ j : Fin 6, (x.val ^ k) j = j → j = i₀)
    (g : Subgroup.normalizer (Subgroup.zpowers x : Set (alternatingGroup (Fin 6)))) :
    ∃ b : Bool, ∃ r : Fin 5,
      g.val.val i₀ = i₀ ∧
      ∀ m : Fin 5, g.val.val (f m) = f ⟨((if b then 1 else 4) * m.val + r.val) % 5,
        Nat.mod_lt _ (by decide)⟩ := by
  have hg_mem : g.val * x * g.val⁻¹ ∈ Subgroup.zpowers x :=
    (Subgroup.mem_normalizer_iff.mp g.property x).mp (Subgroup.mem_zpowers x)
  rcases Subgroup.mem_zpowers_iff.mp hg_mem with ⟨z, hz⟩
  let k : ℕ := (z % 5).toNat
  have hk_lt : k < 5 := by
    have h1 : 0 ≤ z % 5 := Int.emod_nonneg z (by decide)
    have h2 : z % 5 < 5 := Int.emod_lt_of_pos z (by decide)
    omega
  have hx_zpow : x ^ z = x ^ k := by
    have hz_eq : z = 5 * (z / 5) + z % 5 := (Int.mul_ediv_add_emod z 5).symm
    have hk_int : (k : ℤ) = z % 5 := Int.toNat_of_nonneg (Int.emod_nonneg z (by decide))
    conv_lhs => rw [hz_eq, zpow_add, zpow_mul, zpow_ofNat, ← hx, pow_orderOf_eq_one, one_zpow,
      one_mul, ← hk_int, zpow_natCast]
  have hconj : g.val * x * g.val⁻¹ = x ^ k := hx_zpow ▸ hz.symm
  have hk_ne0 : k ≠ 0 := by
    intro hk0; rw [hk0, pow_zero] at hconj
    have : x = 1 := by
      calc x = g.val⁻¹ * (g.val * x * g.val⁻¹) * g.val := by group
        _ = g.val⁻¹ * 1 * g.val := by rw [hconj]
        _ = 1 := by group
    rw [this, orderOf_one] at hx; omega
  have hg_comm : g.val.val * x.val = x.val ^ k * g.val.val := by
    have h1 : g.val * x = x ^ k * g.val := by rw [← hconj]; group
    have h2 := congrArg Subtype.val h1
    simpa using h2
  have hg_pow : ∀ m : ℕ, g.val.val * x.val ^ m = x.val ^ (k * m) * g.val.val := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc g.val.val * x.val ^ (m + 1)
          = (g.val.val * x.val ^ m) * x.val := by rw [pow_succ, mul_assoc]
        _ = (x.val ^ (k * m) * g.val.val) * x.val := by rw [ih]
        _ = x.val ^ (k * m) * (g.val.val * x.val) := by rw [mul_assoc]
        _ = x.val ^ (k * m) * (x.val ^ k * g.val.val) := by rw [hg_comm]
        _ = x.val ^ (k * (m + 1)) * g.val.val := by rw [← mul_assoc, ← pow_add, Nat.mul_succ]
  have hgi₀ : g.val.val i₀ = i₀ := by
    apply huniq_fix k (by omega) (by omega)
    have h1 := congrArg (fun p : Equiv.Perm (Fin 6) => p i₀) hg_comm
    change g.val.val (x.val i₀) = (x.val ^ k) (g.val.val i₀) at h1
    rw [hx_i₀] at h1; exact h1.symm
  have hga_O : g.val.val a ∈ O := by
    rcases hmem_O_or (g.val.val a) with h | ⟨r, hr⟩
    · exfalso
      have : a = i₀ := g.val.val.injective (h.trans hgi₀.symm)
      exact ha (this ▸ hx_i₀)
    · exact hO_def ▸ hr ▸ Finset.mem_image_of_mem f (Finset.mem_univ r)
  rcases Finset.mem_image.mp (hO_def ▸ hga_O) with ⟨r, _, hr⟩
  have hgf : ∀ m : Fin 5, g.val.val (f m) = f ⟨(k * m.val + r.val) % 5,
    Nat.mod_lt _ (by decide)⟩ := by
    intro m
    have h1 := congrArg (fun p : Equiv.Perm (Fin 6) => p a) (hg_pow m.val)
    change g.val.val ((x.val ^ m.val) a) = (x.val ^ (k * m.val)) (g.val.val a) at h1
    rw [← hf_def m] at h1
    rw [h1, ← hr, hx_pow_f]
  let h : Equiv.Perm (Fin 6) := (x.val ^ r.val)⁻¹ * g.val.val
  have hh_sign : Equiv.Perm.sign h = 1 := by
    simp only [h, map_mul, map_inv, map_pow,
      Equiv.Perm.mem_alternatingGroup.mp x.property,
      Equiv.Perm.mem_alternatingGroup.mp g.val.property,
      one_pow, inv_one, mul_one]
  have hhi₀ : h i₀ = i₀ := by
    change (x.val ^ r.val).symm (g.val.val i₀) = i₀
    rw [hgi₀]; exact (x.val ^ r.val).symm_apply_eq.mpr (hx_pow_i₀ r.val).symm
  have hhf : ∀ m : Fin 5, h (f m) = f ⟨(k * m.val) % 5, Nat.mod_lt _ (by decide)⟩ := by
    intro m
    change (x.val ^ r.val).symm (g.val.val (f m)) = _
    rw [hgf m, (x.val ^ r.val).symm_apply_eq, hx_pow_f]
    congr 1; ext; dsimp only; omega
  have hne : ∀ u v : Fin 5, u ≠ v → f u ≠ f v := fun u v huv => hf_inj.ne huv
  have hni : ∀ u : Fin 5, i₀ ≠ f u := fun u hu =>
    hi₀_notO (hO_def ▸ hu ▸ Finset.mem_image_of_mem f (Finset.mem_univ u))
  have hk_not2 : k ≠ 2 := by
    intro hk2
    have heq : h = Equiv.swap (f 1) (f 3) * Equiv.swap (f 1) (f 4) * Equiv.swap (f 1) (f 2) := by
      refine Equiv.ext fun j => ?_
      rcases hmem_O_or j with hj | ⟨m, rfl⟩
      · rw [hj]; simp [hhi₀, Equiv.swap_apply_of_ne_of_ne, hni]
      · fin_cases m
        · have := hhf 0; rw [hk2] at this
          simp [this, Equiv.swap_apply_of_ne_of_ne, hne 0 1 (by decide), hne 0 2 (by decide),
                hne 0 3 (by decide), hne 0 4 (by decide)]
        · have := hhf 1; rw [hk2] at this
          simp [this, Equiv.swap_apply_of_ne_of_ne, hne 2 1 (by decide), hne 2 3 (by decide),
                hne 2 4 (by decide)]
        · have := hhf 2; rw [hk2] at this
          simp [this, Equiv.swap_apply_of_ne_of_ne, hne 4 1 (by decide), hne 4 3 (by decide)]
        · have := hhf 3; rw [hk2] at this
          simp [this, Equiv.swap_apply_of_ne_of_ne, hne 3 1 (by decide), hne 3 2 (by decide),
                hne 3 4 (by decide)]
        · have := hhf 4; rw [hk2] at this
          simp [this, Equiv.swap_apply_of_ne_of_ne, hne 4 1 (by decide), hne 4 2 (by decide)]
    rw [heq, map_mul, map_mul,
        Equiv.Perm.sign_swap (hne 1 3 (by decide)),
        Equiv.Perm.sign_swap (hne 1 4 (by decide)),
        Equiv.Perm.sign_swap (hne 1 2 (by decide))] at hh_sign
    norm_num at hh_sign
  have hk_not3 : k ≠ 3 := by
    intro hk3
    have heq : h = Equiv.swap (f 1) (f 2) * Equiv.swap (f 1) (f 4) * Equiv.swap (f 1) (f 3) := by
      refine Equiv.ext fun j => ?_
      rcases hmem_O_or j with hj | ⟨m, rfl⟩
      · rw [hj]; simp [hhi₀, Equiv.swap_apply_of_ne_of_ne, hni]
      · fin_cases m
        · have := hhf 0; rw [hk3] at this
          simp [this, Equiv.swap_apply_of_ne_of_ne, hne 0 1 (by decide), hne 0 2 (by decide),
                hne 0 3 (by decide), hne 0 4 (by decide)]
        · have := hhf 1; rw [hk3] at this
          simp [this, Equiv.swap_apply_of_ne_of_ne, hne 3 1 (by decide), hne 3 2 (by decide),
                hne 3 4 (by decide)]
        · have := hhf 2; rw [hk3] at this
          simp [this, Equiv.swap_apply_of_ne_of_ne, hne 2 1 (by decide), hne 2 3 (by decide),
                hne 2 4 (by decide)]
        · have := hhf 3; rw [hk3] at this
          simp [this, Equiv.swap_apply_of_ne_of_ne, hne 4 1 (by decide), hne 4 2 (by decide)]
        · have := hhf 4; rw [hk3] at this
          simp [this, Equiv.swap_apply_of_ne_of_ne, hne 4 1 (by decide), hne 4 3 (by decide)]
    rw [heq, map_mul, map_mul,
        Equiv.Perm.sign_swap (hne 1 2 (by decide)),
        Equiv.Perm.sign_swap (hne 1 4 (by decide)),
        Equiv.Perm.sign_swap (hne 1 3 (by decide))] at hh_sign
    norm_num at hh_sign
  have hk_14 : k = 1 ∨ k = 4 := by omega
  rcases hk_14 with hk1 | hk4
  · exact ⟨true, r, hgi₀, fun m => by simpa [hk1] using hgf m⟩
  · exact ⟨false, r, hgi₀, fun m => by simpa [hk4] using hgf m⟩

/-- For any element `x ∈ A₆` of order `5`, its normalizer in `A₆` has order `≤ 10`. -/
theorem normalizer_order5_card_le_ten
    (x : alternatingGroup (Fin 6)) (hx : orderOf x = 5) :
    Nat.card (Subgroup.normalizer (Subgroup.zpowers x : Set (alternatingGroup (Fin 6)))) ≤ 10 := by
  classical
  have hx1_ord : orderOf x.val = 5 := by rw [Subgroup.orderOf_coe x]; exact hx
  have hx1_pow5 : x.val ^ 5 = 1 := by rw [← hx1_ord]; exact pow_orderOf_eq_one x.val
  have hx1_ne1 : x.val ≠ 1 := by intro h; rw [h, orderOf_one] at hx1_ord; omega
  have hex_a : ∃ a : Fin 6, x.val a ≠ a := by
    by_contra hall; push Not at hall
    exact hx1_ne1 (Equiv.ext hall)
  obtain ⟨a, ha⟩ := hex_a
  let f : Fin 5 → Fin 6 := fun k => (x.val ^ (k : ℕ)) a
  have hf_pow : ∀ n : ℕ, (x.val ^ n) a = f ⟨n % 5, Nat.mod_lt n (by decide)⟩ := by
    intro n
    have hdiv : n = 5 * (n / 5) + n % 5 := (Nat.div_add_mod n 5).symm
    conv_lhs => rw [hdiv, pow_add, pow_mul, hx1_pow5, one_pow, one_mul]
  have hf_inj : Function.Injective f := by
    intro j k hjk
    by_contra hne
    wlog hlt : j.val < k.val generalizing j k
    · exact this hjk.symm (Ne.symm hne) (by omega)
    let d : ℕ := k.val - j.val
    have hd_pos : 0 < d := by omega
    have hd_lt : d < 5 := by omega
    have hfix_d : (x.val ^ d) a = a := by
      have hkj : j.val + d = k.val := by omega
      have h1 : (x.val ^ j.val) ((x.val ^ d) a) = (x.val ^ j.val) a := by
        change ((x.val ^ j.val) * (x.val ^ d)) a = (x.val ^ j.val) a
        rw [← pow_add, hkj]; exact hjk.symm
      exact (x.val ^ j.val).injective h1
    have hfix_mul : ∀ m : ℕ, (x.val ^ (d * m)) a = a := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.mul_succ, pow_add]; change (x.val ^ (d * m)) ((x.val ^ d) a) = a; rw [hfix_d, ih]
    have hfix1 : x.val a = a := by
      interval_cases d
      · simpa using hfix_d
      · have h := hfix_mul 3; rw [hf_pow] at h; simpa [f] using h
      · have h := hfix_mul 2; rw [hf_pow] at h; simpa [f] using h
      · have h := hfix_mul 4; rw [hf_pow] at h; simpa [f] using h
    exact ha hfix1
  let O : Finset (Fin 6) := Finset.univ.image f
  have hO_card : O.card = 5 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hcomp_card : (Finset.univ \ O).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, hO_card]
  rcases Finset.card_eq_one.mp hcomp_card with ⟨i₀, hi₀_eq⟩
  have hi₀_notO : i₀ ∉ O :=
    (Finset.mem_sdiff.mp (hi₀_eq ▸ Finset.mem_singleton_self i₀)).2
  have hmem_O_or : ∀ j : Fin 6, j = i₀ ∨ ∃ m : Fin 5, j = f m := by
    intro j
    by_cases hj : j ∈ O
    · right; rcases Finset.mem_image.mp hj with ⟨m, _, rfl⟩; exact ⟨m, rfl⟩
    · left
      exact Finset.mem_singleton.mp (hi₀_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩)
  have hx_f : ∀ m : Fin 5, x.val (f m) = f ⟨(m.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ := by
    intro m
    change (x.val * x.val ^ m.val) a = _
    rw [← pow_succ', hf_pow]
  have hx_i₀ : x.val i₀ = i₀ := by
    rcases hmem_O_or (x.val i₀) with h | ⟨m, hm⟩
    · exact h
    · exfalso
      let m' : Fin 5 := ⟨(m.val + 4) % 5, Nat.mod_lt _ (by decide)⟩
      have h1 : x.val (f m') = f m := by
        rw [hx_f m']
        congr 1; ext; dsimp [m']; omega
      have h2 : i₀ = f m' := x.val.injective (hm.trans h1.symm)
      exact hi₀_notO (h2 ▸ Finset.mem_image_of_mem f (Finset.mem_univ m'))
  have hx_pow_f : ∀ k : ℕ, ∀ m : Fin 5,
      (x.val ^ k) (f m) = f ⟨(k + m.val) % 5, Nat.mod_lt _ (by decide)⟩ := by
    intro k m
    change ((x.val ^ k) * (x.val ^ m.val)) a = _
    rw [← pow_add, hf_pow]
  have hx_pow_i₀ : ∀ k : ℕ, (x.val ^ k) i₀ = i₀ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ']; change x.val ((x.val ^ k) i₀) = i₀; rw [ih, hx_i₀]
  have huniq_fix : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → ∀ j : Fin 6, (x.val ^ k) j = j → j = i₀ := by
    intro k hk1 hk4 j hj
    rcases hmem_O_or j with rfl | ⟨m, rfl⟩
    · rfl
    · exfalso
      rw [hx_pow_f] at hj
      have hm := congrArg Fin.val (hf_inj hj)
      dsimp only at hm
      omega
  have hconj_data := fun g => normalizer_order5_conj_data x hx a i₀ ha f (fun _ => rfl) hf_inj
    O rfl hi₀_notO hmem_O_or hx_i₀ hx_pow_f hx_pow_i₀ huniq_fix g
  let enc : Subgroup.normalizer (Subgroup.zpowers x : Set (alternatingGroup (Fin 6))) →
      Bool × Fin 5 := fun g =>
    ((hconj_data g).choose, (hconj_data g).choose_spec.choose)
  have henc_inj : Function.Injective enc := by
    intro g₁ g₂ heq
    have hb : (hconj_data g₁).choose = (hconj_data g₂).choose := congrArg Prod.fst heq
    have hr : (hconj_data g₁).choose_spec.choose = (hconj_data g₂).choose_spec.choose :=
      congrArg Prod.snd heq
    have hs1 := (hconj_data g₁).choose_spec.choose_spec
    have hs2 := (hconj_data g₂).choose_spec.choose_spec
    apply Subtype.ext; apply Subtype.ext; refine Equiv.ext fun j => ?_
    rcases hmem_O_or j with rfl | ⟨m, rfl⟩
    · exact hs1.1.trans hs2.1.symm
    · rw [hs1.2 m, hs2.2 m]
      have hval : (hconj_data g₁).choose_spec.choose.val =
          (hconj_data g₂).choose_spec.choose.val :=
        congrArg Fin.val hr
      congr 1; ext; dsimp only; rw [hval, hb]
  have hle :
      Nat.card (Subgroup.normalizer (Subgroup.zpowers x : Set (alternatingGroup (Fin 6)))) ≤
        Nat.card (Bool × Fin 5) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective enc henc_inj
  have h10 : Nat.card (Bool × Fin 5) = 10 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  omega

/-- Helper: if `K ≤ A₆` has a unique (normal) Sylow `5`-subgroup of order `5`, then `|K| ≤ 10`. -/
theorem card_le_ten_of_unique_sylow5
    (K : Subgroup (alternatingGroup (Fin 6)))
    (P : Sylow 5 K) (hP_card : Nat.card P = 5) (hP_norm : P.toSubgroup.Normal) :
    Nat.card K ≤ 10 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let Q : Subgroup (alternatingGroup (Fin 6)) := P.toSubgroup.map K.subtype
  have hQ_card : Nat.card Q = 5 := by
    rw [← hP_card]
    exact Nat.card_congr
      (Subgroup.equivMapOfInjective P.toSubgroup K.subtype Subtype.val_injective).symm
  have : IsCyclic Q := isCyclic_of_prime_card hQ_card
  obtain ⟨⟨x, hxQ⟩, hxgen⟩ := ‹IsCyclic Q›.exists_generator
  have hQ_eq : Q = Subgroup.zpowers x := by
    ext y
    constructor
    · intro hy
      rcases hxgen ⟨y, hy⟩ with ⟨n, hn⟩
      exact ⟨n, by simpa using congrArg Subtype.val hn⟩
    · rintro ⟨n, rfl⟩
      exact Q.zpow_mem hxQ n
  have hx_ord : orderOf x = 5 := by
    rw [← Nat.card_zpowers, ← hQ_eq, hQ_card]
  have hK_le : K ≤ Subgroup.normalizer (Subgroup.zpowers x : Set (alternatingGroup (Fin 6))) := by
    intro k hk
    rw [← hQ_eq, Subgroup.mem_normalizer_iff]
    intro y
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨⟨k, hk⟩ * p * ⟨k, hk⟩⁻¹, hP_norm.conj_mem p hp ⟨k, hk⟩, ?_⟩
      rfl
    · rintro ⟨p, hp, hpeq⟩
      have hy : y = k⁻¹ * p.val * k := by
        have := congrArg (fun z => k⁻¹ * z * k) hpeq
        simpa [mul_assoc] using this.symm
      refine ⟨⟨k, hk⟩⁻¹ * p * ⟨k, hk⟩, ?_, hy.symm⟩
      have hconj : ⟨k, hk⟩⁻¹ * p * ⟨k, hk⟩ ∈ P.toSubgroup := by
        simpa only [inv_inv] using hP_norm.conj_mem p hp ⟨k, hk⟩⁻¹
      exact hconj
  have hle1 :
      Nat.card K ≤
        Nat.card (Subgroup.normalizer (Subgroup.zpowers x : Set (alternatingGroup (Fin 6)))) :=
    Subgroup.card_le_of_le hK_le
  exact le_trans hle1 (normalizer_order5_card_le_ten x hx_ord)

/-- Helper: compute `n.factorization p = 1` from `p ∣ n` and `¬ p^2 ∣ n`. -/
theorem factorization_eq_one_of_dvd {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (h1 : p ∣ n) (h2 : ¬ p ^ 2 ∣ n) : n.factorization p = 1 := by
  have hge : 1 ≤ n.factorization p := hp.factorization_pos_of_dvd hn h1
  have hlt : ¬ 2 ≤ n.factorization p := fun h => h2 ((hp.pow_dvd_iff_le_factorization hn).mpr h)
  omega

/-- No subgroup of `A₆` has order `15`, `20`, `40`, or `45`. -/
theorem no_subgroup_A6_card_15_20_40_45
    (K : Subgroup (alternatingGroup (Fin 6)))
    (hK : Nat.card K = 15 ∨ Nat.card K = 20 ∨ Nat.card K = 40 ∨ Nat.card K = 45) : False := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let P : Sylow 5 K := Sylow.nonempty.some
  have hfact : (Nat.card K).factorization 5 = 1 := by
    rcases hK with h | h | h | h <;> rw [h] <;>
      exact factorization_eq_one_of_dvd (by decide) (by decide) (by decide) (by decide)
  have hP_card : Nat.card P = 5 := by
    have h1 := P.card_eq_multiplicity
    rw [h1, hfact, pow_one]
  have hmod : Nat.card (Sylow 5 K) ≡ 1 [MOD 5] := card_sylow_modEq_one 5 K
  have hdvd : Nat.card (Sylow 5 K) ∣ P.index := P.card_dvd_index
  have hP_idx : P.index = 3 ∨ P.index = 4 ∨ P.index = 8 ∨ P.index = 9 := by
    have hm := Subgroup.card_mul_index P.toSubgroup
    rw [hP_card] at hm
    rcases hK with h | h | h | h <;> rw [h] at hm <;> omega
  have hns : Nat.card (Sylow 5 K) = 1 := by
    have hmod' : Nat.card (Sylow 5 K) % 5 = 1 := hmod
    generalize hm : Nat.card (Sylow 5 K) = m at hdvd hmod'
    rcases hP_idx with h | h | h | h <;> rw [h] at hdvd <;>
    · have hle : m ≤ 9 := le_trans (Nat.le_of_dvd (by decide) hdvd) (by decide)
      have hmod0 : _ % m = 0 := Nat.mod_eq_zero_of_dvd hdvd
      interval_cases m <;> omega
  have : Subsingleton (Sylow 5 K) := ⟨fun a b => by
    rcases Nat.card_eq_one_iff_exists.mp hns with ⟨x, hx⟩; rw [hx a, hx b]⟩
  have hnorm : P.toSubgroup.Normal := Sylow.normal_of_subsingleton P
  have hle10 := card_le_ten_of_unique_sylow5 K P hP_card hnorm
  rcases hK with h | h | h | h <;> omega

/-- Helper for `no_subgroup_A6_card_30`: any subgroup of `A₆` of order `30` has `10`
    Sylow `3`-subgroups. -/
private theorem no_subgroup_A6_card_30_sylow3
    (K : Subgroup (alternatingGroup (Fin 6))) (hK : Nat.card K = 30)
    (P₀ : Sylow 5 K) (hP₀_card : Nat.card P₀ = 5)
    (hQ_card : ∀ Q : Sylow 3 K, Nat.card Q = 3) :
    Nat.card (Sylow 3 K) = 10 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let Q₀ : Sylow 3 K := Sylow.nonempty.some
  have hQ₀_idx : Q₀.index = 10 := by
    have hm := Subgroup.card_mul_index Q₀.toSubgroup
    rw [hQ_card Q₀, hK] at hm; omega
  have hn3_mod : Nat.card (Sylow 3 K) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 K
  have hn3_dvd : Nat.card (Sylow 3 K) ∣ 10 := by simpa only [hQ₀_idx] using Q₀.card_dvd_index
  have hn3_cases : Nat.card (Sylow 3 K) = 1 ∨ Nat.card (Sylow 3 K) = 10 := by
    have hmod' : Nat.card (Sylow 3 K) % 3 = 1 := hn3_mod
    have hle : Nat.card (Sylow 3 K) ≤ 10 := Nat.le_of_dvd (by decide) hn3_dvd
    have hmod0 : 10 % Nat.card (Sylow 3 K) = 0 := Nat.mod_eq_zero_of_dvd hn3_dvd
    generalize hm : Nat.card (Sylow 3 K) = m at hmod' hle hmod0
    interval_cases m <;> omega
  rcases hn3_cases with h1 | h10
  · exfalso
    have : Subsingleton (Sylow 3 K) := ⟨fun a b => by
      rcases Nat.card_eq_one_iff_exists.mp h1 with ⟨x, hx⟩; rw [hx a, hx b]⟩
    have : Q₀.toSubgroup.Normal := Sylow.normal_of_subsingleton Q₀
    let L : Subgroup K := P₀.toSubgroup ⊔ Q₀.toSubgroup
    have hinf : P₀.toSubgroup ⊓ Q₀.toSubgroup = ⊥ := by
      rw [Subgroup.eq_bot_iff_card]
      have hd5 : Nat.card ↥(P₀.toSubgroup ⊓ Q₀.toSubgroup) ∣ 5 := by
        have hd := Subgroup.card_dvd_of_le (H := P₀.toSubgroup ⊓ Q₀.toSubgroup)
          (K := P₀.toSubgroup) inf_le_left
        have h5 : Nat.card P₀.toSubgroup = 5 := hP₀_card
        rwa [h5] at hd
      have hd3 : Nat.card ↥(P₀.toSubgroup ⊓ Q₀.toSubgroup) ∣ 3 := by
        have hd := Subgroup.card_dvd_of_le (H := P₀.toSubgroup ⊓ Q₀.toSubgroup)
          (K := Q₀.toSubgroup) inf_le_right
        have h3 : Nat.card Q₀.toSubgroup = 3 := hQ_card Q₀
        rwa [h3] at hd
      have h1' : Nat.card ↥(P₀.toSubgroup ⊓ Q₀.toSubgroup) ∣ Nat.gcd 5 3 := Nat.dvd_gcd hd5 hd3
      exact Nat.eq_one_of_dvd_one h1'
    have hL_card : Nat.card L = 15 := by
      have hprod : Nat.card L = Nat.card P₀ * Nat.card Q₀ := by
        let φ : P₀.toSubgroup × Q₀.toSubgroup → L := fun pq =>
          ⟨pq.1.val * pq.2.val, L.mul_mem
            ((le_sup_left : P₀.toSubgroup ≤ P₀.toSubgroup ⊔ Q₀.toSubgroup) pq.1.property)
            ((le_sup_right : Q₀.toSubgroup ≤ P₀.toSubgroup ⊔ Q₀.toSubgroup) pq.2.property)⟩
        have hφ_bij : Function.Bijective φ := by
          constructor
          · intro ⟨⟨p₁, hp₁⟩, ⟨q₁, hq₁⟩⟩ ⟨⟨p₂, hp₂⟩, ⟨q₂, hq₂⟩⟩ heq
            have hval : p₁ * q₁ = p₂ * q₂ := congrArg Subtype.val heq
            have hmem : p₂⁻¹ * p₁ = q₂ * q₁⁻¹ := by
              calc p₂⁻¹ * p₁ = p₂⁻¹ * (p₁ * q₁) * q₁⁻¹ := by group
                _ = p₂⁻¹ * (p₂ * q₂) * q₁⁻¹ := by rw [hval]
                _ = q₂ * q₁⁻¹ := by group
            have hbot_mem : p₂⁻¹ * p₁ ∈ P₀.toSubgroup ⊓ Q₀.toSubgroup :=
              ⟨P₀.toSubgroup.mul_mem (P₀.toSubgroup.inv_mem hp₂) hp₁,
               hmem ▸ Q₀.toSubgroup.mul_mem hq₂ (Q₀.toSubgroup.inv_mem hq₁)⟩
            rw [hinf, Subgroup.mem_bot] at hbot_mem
            have hp_eq : p₁ = p₂ := by
              calc p₁ = p₂ * (p₂⁻¹ * p₁) := by group
                _ = p₂ * 1 := by rw [hbot_mem]
                _ = p₂ := mul_one p₂
            have hq_eq : q₁ = q₂ := mul_left_cancel (hp_eq ▸ hval)
            exact Prod.ext (Subtype.ext hp_eq) (Subtype.ext hq_eq)
          · rintro ⟨x, hx⟩
            have hmem_mul : x ∈ (P₀.toSubgroup : Set K) * (Q₀.toSubgroup : Set K) := by
              rw [← Subgroup.mul_normal P₀.toSubgroup Q₀.toSubgroup]; exact hx
            rcases Set.mem_mul.mp hmem_mul with ⟨p, hp, q, hq, rfl⟩
            exact ⟨(⟨p, hp⟩, ⟨q, hq⟩), rfl⟩
        rw [← Nat.card_prod]
        exact (Nat.card_congr (Equiv.ofBijective φ hφ_bij)).symm
      rw [hprod, hP₀_card, hQ_card Q₀]
    let L' : Subgroup (alternatingGroup (Fin 6)) := L.map K.subtype
    have hL'_card : Nat.card L' = 15 := by
      rw [← hL_card]
      exact Nat.card_congr (Subgroup.equivMapOfInjective L K.subtype Subtype.val_injective).symm
    exact no_subgroup_A6_card_15_20_40_45 L' (Or.inl hL'_card)
  · exact h10

/-- No subgroup of `A₆` has order `30`. -/
theorem no_subgroup_A6_card_30
    (K : Subgroup (alternatingGroup (Fin 6))) (hK : Nat.card K = 30) : False := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  -- Sylow 5 analysis: n₅ ∈ {1, 6}; n₅ = 1 impossible by normalizer bound
  let P₀ : Sylow 5 K := Sylow.nonempty.some
  have hP_card : ∀ P : Sylow 5 K, Nat.card P = 5 := fun P => by
    have h1 := P.card_eq_multiplicity
    have hf : (Nat.card K).factorization 5 = 1 := by
      rw [hK]; exact factorization_eq_one_of_dvd (by decide) (by decide) (by decide) (by decide)
    rw [h1, hf, pow_one]
  have hP₀_idx : P₀.index = 6 := by
    have hm := Subgroup.card_mul_index P₀.toSubgroup
    rw [hP_card P₀, hK] at hm; omega
  have hn5_mod : Nat.card (Sylow 5 K) ≡ 1 [MOD 5] := card_sylow_modEq_one 5 K
  have hn5_dvd : Nat.card (Sylow 5 K) ∣ 6 := by simpa only [hP₀_idx] using P₀.card_dvd_index
  have hn5_16 : Nat.card (Sylow 5 K) = 1 ∨ Nat.card (Sylow 5 K) = 6 := by
    have hmod' : Nat.card (Sylow 5 K) % 5 = 1 := hn5_mod
    have hle : Nat.card (Sylow 5 K) ≤ 6 := Nat.le_of_dvd (by decide) hn5_dvd
    omega
  have hn5 : Nat.card (Sylow 5 K) = 6 := by
    rcases hn5_16 with h1 | h6
    · exfalso
      have : Subsingleton (Sylow 5 K) := ⟨fun a b => by
        rcases Nat.card_eq_one_iff_exists.mp h1 with ⟨x, hx⟩; rw [hx a, hx b]⟩
      have hle10 := card_le_ten_of_unique_sylow5 K P₀ (hP_card P₀) (Sylow.normal_of_subsingleton P₀)
      omega
    · exact h6
  have hQ_card : ∀ Q : Sylow 3 K, Nat.card Q = 3 := fun Q => by
    have h1 := Q.card_eq_multiplicity
    have hf : (Nat.card K).factorization 3 = 1 := by
      rw [hK]; exact factorization_eq_one_of_dvd (by decide) (by decide) (by decide) (by decide)
    rw [h1, hf, pow_one]
  have hn3 : Nat.card (Sylow 3 K) = 10 :=
    no_subgroup_A6_card_30_sylow3 K hK P₀ (hP_card P₀) hQ_card
  -- Element count: 6 * 4 = 24 elements of order 5 + 10 * 2 = 20 elements of order 3 > 30!
  let S5 : Finset K := Finset.univ.biUnion (fun P : Sylow 5 K =>
    (Finset.univ.filter (· ∈ P.toSubgroup)).erase 1)
  let S3 : Finset K := Finset.univ.biUnion (fun Q : Sylow 3 K =>
    (Finset.univ.filter (· ∈ Q.toSubgroup)).erase 1)
  have hS5_card : S5.card = 24 := by
    rw [Finset.card_biUnion]
    · have hterm : ∀ P : Sylow 5 K, ((Finset.univ.filter (· ∈ P.toSubgroup)).erase 1).card = 4 := by
        intro P
        have h1 : (1 : K) ∈ Finset.univ.filter (· ∈ P.toSubgroup) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ 1, P.toSubgroup.one_mem⟩
        rw [Finset.card_erase_of_mem h1]
        have hc : (Finset.univ.filter (· ∈ P.toSubgroup)).card = 5 := by
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact hP_card P
        omega
      rw [Finset.sum_congr rfl (fun P _ => hterm P), Finset.sum_const, smul_eq_mul,
          Finset.card_univ, ← Nat.card_eq_fintype_card, hn5]
    · intro P₁ _ P₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro g hg1 hg2
      have h1ne : g ≠ 1 := (Finset.mem_erase.mp hg1).1
      have hgP1 : g ∈ P₁.toSubgroup := (Finset.mem_filter.mp (Finset.mem_erase.mp hg1).2).2
      have hgP2 : g ∈ P₂.toSubgroup := (Finset.mem_filter.mp (Finset.mem_erase.mp hg2).2).2
      have hord : orderOf g = 5 := by
        have hdvd : orderOf g ∣ 5 := by
          have h1 : orderOf (⟨g,
            hgP1⟩ : P₁.toSubgroup) ∣ Nat.card P₁.toSubgroup := orderOf_dvd_natCard _
          rw [← Subgroup.orderOf_coe (⟨g, hgP1⟩ : P₁.toSubgroup)] at h1
          exact (hP_card P₁) ▸ h1
        rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdvd with h | h
        · exfalso; exact h1ne (orderOf_eq_one_iff.mp h)
        · exact h
      have hle1 : Subgroup.zpowers g ≤ P₁.toSubgroup := Subgroup.zpowers_le.mpr hgP1
      have hle2 : Subgroup.zpowers g ≤ P₂.toSubgroup := Subgroup.zpowers_le.mpr hgP2
      have hzp_card : Nat.card (Subgroup.zpowers g) = 5 := by rw [Nat.card_zpowers, hord]
      have heq1 : Subgroup.zpowers g = P₁.toSubgroup :=
        Subgroup.eq_of_le_of_card_ge hle1 (by rw [hzp_card, hP_card P₁])
      have heq2 : Subgroup.zpowers g = P₂.toSubgroup :=
        Subgroup.eq_of_le_of_card_ge hle2 (by rw [hzp_card, hP_card P₂])
      exact hne (Sylow.ext (by rw [← heq1, heq2]))
  have hS3_card : S3.card = 20 := by
    rw [Finset.card_biUnion]
    · have hterm : ∀ Q : Sylow 3 K, ((Finset.univ.filter (· ∈ Q.toSubgroup)).erase 1).card = 2 := by
        intro Q
        have h1 : (1 : K) ∈ Finset.univ.filter (· ∈ Q.toSubgroup) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ 1, Q.toSubgroup.one_mem⟩
        rw [Finset.card_erase_of_mem h1]
        have hc : (Finset.univ.filter (· ∈ Q.toSubgroup)).card = 3 := by
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact hQ_card Q
        omega
      rw [Finset.sum_congr rfl (fun Q _ => hterm Q), Finset.sum_const, smul_eq_mul,
          Finset.card_univ, ← Nat.card_eq_fintype_card, hn3]
    · intro Q₁ _ Q₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro g hg1 hg2
      have h1ne : g ≠ 1 := (Finset.mem_erase.mp hg1).1
      have hgQ1 : g ∈ Q₁.toSubgroup := (Finset.mem_filter.mp (Finset.mem_erase.mp hg1).2).2
      have hgQ2 : g ∈ Q₂.toSubgroup := (Finset.mem_filter.mp (Finset.mem_erase.mp hg2).2).2
      have hord : orderOf g = 3 := by
        have hdvd : orderOf g ∣ 3 := by
          have h1 : orderOf (⟨g,
            hgQ1⟩ : Q₁.toSubgroup) ∣ Nat.card Q₁.toSubgroup := orderOf_dvd_natCard _
          rw [← Subgroup.orderOf_coe (⟨g, hgQ1⟩ : Q₁.toSubgroup)] at h1
          exact (hQ_card Q₁) ▸ h1
        rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd with h | h
        · exfalso; exact h1ne (orderOf_eq_one_iff.mp h)
        · exact h
      have hzp_card : Nat.card (Subgroup.zpowers g) = 3 := by rw [Nat.card_zpowers, hord]
      have heq1 : Subgroup.zpowers g = Q₁.toSubgroup :=
        Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hgQ1) (by rw [hzp_card, hQ_card Q₁])
      have heq2 : Subgroup.zpowers g = Q₂.toSubgroup :=
        Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hgQ2) (by rw [hzp_card, hQ_card Q₂])
      exact hne (Sylow.ext (by rw [← heq1, heq2]))
  have hdisj : Disjoint S5 S3 := by
    rw [Finset.disjoint_left]
    intro g hg5 hg3
    rcases Finset.mem_biUnion.mp hg5 with ⟨P, _, hgP⟩
    rcases Finset.mem_biUnion.mp hg3 with ⟨Q, _, hgQ⟩
    have h1ne : g ≠ 1 := (Finset.mem_erase.mp hgP).1
    have hp5 : orderOf g ∣ 5 := by
      have hgP1 : g ∈ P.toSubgroup := (Finset.mem_filter.mp (Finset.mem_erase.mp hgP).2).2
      have h1 : orderOf (⟨g, hgP1⟩ : P.toSubgroup) ∣ Nat.card P.toSubgroup := orderOf_dvd_natCard _
      rw [← Subgroup.orderOf_coe (⟨g, hgP1⟩ : P.toSubgroup)] at h1
      exact (hP_card P) ▸ h1
    have hq3 : orderOf g ∣ 3 := by
      have hgQ1 : g ∈ Q.toSubgroup := (Finset.mem_filter.mp (Finset.mem_erase.mp hgQ).2).2
      have h1 : orderOf (⟨g, hgQ1⟩ : Q.toSubgroup) ∣ Nat.card Q.toSubgroup := orderOf_dvd_natCard _
      rw [← Subgroup.orderOf_coe (⟨g, hgQ1⟩ : Q.toSubgroup)] at h1
      exact (hQ_card Q) ▸ h1
    have h1 : orderOf g ∣ Nat.gcd 5 3 := Nat.dvd_gcd hp5 hq3
    exact h1ne (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one h1))
  have hle : (S5 ∪ S3).card ≤ Fintype.card K := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, hS5_card, hS3_card, ← Nat.card_eq_fintype_card,
    hK] at hle
  omega

/-- Exact set of proper subgroup indices of `A₆`. -/
def A6ProperIndices : Finset ℕ :=
  {6, 10, 15, 20, 30, 36, 40, 45, 60, 72, 90, 120, 180, 360}

/-- Every proper subgroup of `A₆` has index in `A6ProperIndices`. -/
theorem alternatingGroup_fin6_proper_index_mem
    (K : Subgroup (alternatingGroup (Fin 6))) (hK : K ≠ ⊤) :
    K.index ∈ A6ProperIndices := by
  have hge6 : 6 ≤ K.index := alternatingGroup_fin6_index_ge_six K hK
  have hmul : K.index * Nat.card K = 360 := by
    rw [← alternatingGroup_fin6_card]; exact Subgroup.index_mul_card K
  have hdvd : K.index ∣ 360 := ⟨Nat.card K, hmul.symm⟩
  have hmem360 : K.index ∈ mulList (primePowList 2 3) (mulList (primePowList 3 2)
    (primePowList 5 1)) := by
    have h360 : (360 : ℕ) = 2 ^ 3 * (3 ^ 2 * 5 ^ 1) := by decide
    rw [h360] at hdvd
    exact mem_mulList_of_dvd (fun _ h => mem_primePowList (by decide) h)
      (fun _ h => mem_mulList_of_dvd (fun _ h1 => mem_primePowList (by decide) h1)
        (fun _ h2 => mem_primePowList (by decide) h2) h) hdvd
  have hcases : K.index ∈ A6ProperIndices ∨
      K.index ∈ ({8, 9, 12, 18, 24} : Finset ℕ) := by
    have hall : ∀ d ∈ mulList (primePowList 2 3) (mulList (primePowList 3 2) (primePowList 5 1)),
        6 ≤ d → d ∈ A6ProperIndices ∨ d ∈ ({8, 9, 12, 18, 24} : Finset ℕ) := by decide
    exact hall K.index hmem360 hge6
  rcases hcases with h | hbad
  · exact h
  · exfalso
    simp only [Finset.mem_insert, Finset.mem_singleton] at hbad
    rcases hbad with h | h | h | h | h
    · rw [h] at hmul; exact no_subgroup_A6_card_15_20_40_45 K (Or.inr (Or.inr (Or.inr (by omega))))
    · rw [h] at hmul; exact no_subgroup_A6_card_15_20_40_45 K (Or.inr (Or.inr (Or.inl (by omega))))
    · rw [h] at hmul; exact no_subgroup_A6_card_30 K (by omega)
    · rw [h] at hmul; exact no_subgroup_A6_card_15_20_40_45 K (Or.inr (Or.inl (by omega)))
    · rw [h] at hmul; exact no_subgroup_A6_card_15_20_40_45 K (Or.inl (by omega))

/-- Exact `A₆` Coset-Fiber certificate: `Σ(A₆) = 11/20`, `Σ(A₆) · Φ(4) = 77/80 < 1`. -/
theorem cert_A6 :
    ∀ r ∈ Finset.Icc 1 4,
      (∑ d ∈ A6ProperIndices, (1 : ℚ) / (d : ℚ)) * phiSum 4 r < (r : ℚ) := by
  intro r hr
  refine nat_cert_to_rat (N := 360) (by decide) (by decide) ?_
  rw [Finset.mem_Icc] at hr
  obtain ⟨hr1, hr4⟩ := hr
  interval_cases r <;> decide

/-- A normal subgroup isomorphic to A₆ and quotient order dividing four suffice. -/
theorem almost_simple_A6_satisfiesHS.{u, v}
    {G : Type u} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (e : N ≃* alternatingGroup (Fin 6))
    (hdvd : Nat.card (G ⧸ N) ∣ 4) :
    SatisfiesHS.{u, v} G := by
  have hQ_ss : IsSupersolvable (G ⧸ N) := isSupersolvable_of_card_dvd_four (G ⧸ N) hdvd
  have hQ : SatisfiesHS.{u, v} (G ⧸ N) := satisfiesHS_of_isSupersolvable hQ_ss
  refine coset_fiber_criterion_of_dvd N hQ 4 (by decide) hdvd A6ProperIndices ?_ cert_A6
  intro K hK
  have hK' : K.map e.toMonoidHom ≠ ⊤ := by
    intro htop
    apply hK
    ext x
    simp only [Subgroup.mem_top, iff_true]
    have hx : e x ∈ K.map e.toMonoidHom := by rw [htop]; trivial
    rcases hx with ⟨y, hy, hyx⟩
    exact (e.injective hyx) ▸ hy
  have hidx : K.index = (K.map e.toMonoidHom).index := (Subgroup.index_map_equiv K e).symm
  rw [hidx]
  exact alternatingGroup_fin6_proper_index_mem (K.map e.toMonoidHom) hK'

-- ==============================================================================
-- SECTION 2: GENERAL RANKIN DIVISOR-TAIL BOUND & PURE-RATIONAL CERTIFIER
-- ==============================================================================

end ExactCertificates

end

end Papers.herzog_schonheim_almost_simple
