module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Rota's Basis Conjecture for Two-Sums of Rank at Most Four Matroids and
All Rank-Five Matroids Without Three-Connected Simplification",
Hexagon 2612.01721v1 (2026), https://hexagonmath.org/2612.01721v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/rota-2sum-rank5-lean/tree/7da42aa3642cb3119ff633caa0c3a49606685cbc
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Combinatorics.Matroid.Closure
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Combinatorics.Matroid.Loop
public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import Mathlib.Combinatorics.Matroid.Minor.Delete
public import Mathlib.Combinatorics.Matroid.Minor.Restrict
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Combinatorics.Matroid.Sum
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Tauto

/-!
# Core Rota Basis Definitions and Matroid Two-Sum Construction

Sections 1-2 of `Matroid2SumCore`: pinned cyclic-band definitions and the Mathlib
`twoSum` matroid construction.
-/

namespace Papers.rota_2sum_rank5

@[expose] public section

open Set Matroid
open scoped BigOperators

namespace Rota2Sum

/-! ### Section 1: Core Definitions and Basic Transfers -/

section Definitions

/-- Canonical basis-exchange matroid type (Mathlib's general `Matroid`). -/
abbrev MatroidB (α : Type*) := Matroid α

variable {α : Type*}

/-- Canonical statement of Rota's Basis Conjecture for a matroid `M` of finite rank `n`. -/
def SatisfiesRota (M : Matroid α) (n : ℕ) : Prop :=
  M.eRank = n →
  ∀ B : Fin n → Set α, (∀ i, M.IsBase (B i)) →
  ∃ A : Fin n → Fin n → α,
    (∀ i, Function.Injective (A i) ∧ Set.range (A i) = B i) ∧
    (∀ j, Function.Injective (fun i => A i j) ∧ M.IsBase (Set.range fun i => A i j))

/-- Order-preserving cyclic `r`-band of length `k` on `M`:
for every `k` bases `B 0, ..., B (k-1)` in their given order, there is a `k × r` array `f`
with bijective rows onto `B i` whose cyclic `r`-diagonals `D_j = {f ((j + d) % k) d}` are
all bases. -/
def HasCyclicBand (M : Matroid α) (r k : ℕ) : Prop :=
  ∀ B : Fin k → Set α, (∀ i, M.IsBase (B i)) →
  ∃ f : Fin k → Fin r → α,
    (∀ i, Function.Injective (f i) ∧ Set.range (f i) = B i) ∧
    (∀ j : Fin k, M.IsBase (Set.range fun d : Fin r =>
      f ⟨(j.val + d.val) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ d))

/-- Unordered cyclic `r`-band of length `k` (allowing a row permutation `σ` of `B`). -/
def HasCyclicBandUpToPerm (M : Matroid α) (r k : ℕ) : Prop :=
  ∀ B : Fin k → Set α, (∀ i, M.IsBase (B i)) →
  ∃ (σ : Equiv.Perm (Fin k)) (f : Fin k → Fin r → α),
    (∀ i, Function.Injective (f i) ∧ Set.range (f i) = B (σ i)) ∧
    (∀ j : Fin k, M.IsBase (Set.range fun d : Fin r =>
      f ⟨(j.val + d.val) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ d))

/-- Arbitrary-subset `P`-pinned cyclic `r`-band of length `k` at element `p`:
every row `i` with `P i` has `p` pinned at column `0`. -/
def HasArbitraryPinnedCyclicBand (M : Matroid α) (r : ℕ) (p : α) (k : ℕ)
    (P : Fin k → Prop) : Prop :=
  ∀ B : Fin k → Set α, (∀ i, M.IsBase (B i)) → (∀ i, P i → p ∈ B i) →
  ∃ f : Fin k → Fin r → α,
    (∀ i, Function.Injective (f i) ∧ Set.range (f i) = B i) ∧
    (∀ (hr : 0 < r) (i : Fin k), P i → f i ⟨0, hr⟩ = p) ∧
    (∀ j : Fin k, M.IsBase (Set.range fun d : Fin r =>
      f ⟨(j.val + d.val) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ d))

/-- Contiguous `m`-pinned cyclic `r`-band of length `k` at element `p`:
rows `0 ≤ i < m` are pinned to `p` at column `0`. -/
def HasContiguousPinnedCyclicBand (M : Matroid α) (r : ℕ) (p : α) (k m : ℕ) : Prop :=
  HasArbitraryPinnedCyclicBand M r p k (fun i => i.val < m)

lemma injective_of_range_encard {n : ℕ} {f : Fin n → α} {S : Set α}
    (hr : Set.range f = S) (hc : S.encard = n) : Function.Injective f := by
  have hfin : (Set.range f).encard = (univ : Set (Fin n)).encard := by
    rw [hr, hc, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  have hinj : Set.InjOn f univ := by
    rw [← Set.image_univ] at hfin
    exact Set.Finite.injOn_of_encard_image_eq Set.finite_univ hfin
  intro a b hab
  exact hinj (mem_univ a) (mem_univ b) hab

lemma satisfiesRota_of_range {M : Matroid α} {n : ℕ}
    (h : M.eRank = n → ∀ B : Fin n → Set α, (∀ i, M.IsBase (B i)) →
      ∃ A : Fin n → Fin n → α,
        (∀ i, Set.range (A i) = B i) ∧
        (∀ j, M.IsBase (Set.range fun i => A i j))) :
    SatisfiesRota M n := by
  intro hr B hB
  obtain ⟨A, hrow, hcol⟩ := h hr B hB
  refine ⟨A,
    fun i => ⟨injective_of_range_encard (hrow i) ((hB i).encard_eq_eRank.trans hr), hrow i⟩,
    fun j => ⟨injective_of_range_encard rfl ((hcol j).encard_eq_eRank.trans hr), hcol j⟩⟩

lemma hasCyclicBand_of_range {M : Matroid α} {r k : ℕ} (hM : M.eRank = r)
    (h : ∀ B : Fin k → Set α, (∀ i, M.IsBase (B i)) →
      ∃ f : Fin k → Fin r → α,
        (∀ i, Set.range (f i) = B i) ∧
        (∀ j : Fin k, M.IsBase (Set.range fun d : Fin r =>
          f ⟨(j.val + d.val) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ d))) :
    HasCyclicBand M r k := by
  intro B hB
  obtain ⟨f, hrow, hcol⟩ := h B hB
  exact ⟨f,
    fun i => ⟨injective_of_range_encard (hrow i) ((hB i).encard_eq_eRank.trans hM), hrow i⟩,
    hcol⟩

/-- Modular subtraction inverse identity on `Fin n`. -/
lemma shift_cancel_right {n : ℕ} (i k : Fin n) :
    (i.val + n - (i.val + n - k.val) % n) % n = k.val := by
  have hi := i.isLt; have hk := k.isLt
  by_cases h : k.val ≤ i.val
  · have h1 : (i.val + n - k.val) % n = i.val - k.val := by
      rw [show i.val + n - k.val = (i.val - k.val) + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show i.val + n - (i.val - k.val) = k.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · have h1 : (i.val + n - k.val) % n = i.val + n - k.val := Nat.mod_eq_of_lt (by omega)
    rw [h1, show i.val + n - (i.val + n - k.val) = k.val by omega, Nat.mod_eq_of_lt hk]

/-- Modular addition inverse identity on `Fin n`. -/
lemma shift_cancel_left {n : ℕ} (j k : Fin n) :
    ((j.val + k.val) % n + n - j.val) % n = k.val := by
  have hj := j.isLt; have hk := k.isLt
  by_cases h : j.val + k.val < n
  · rw [Nat.mod_eq_of_lt h, show j.val + k.val + n - j.val = k.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · have h1 : (j.val + k.val) % n = j.val + k.val - n := by
      conv_lhs => rw [show j.val + k.val = (j.val + k.val - n) + n by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show j.val + k.val - n + n - j.val = k.val by omega, Nat.mod_eq_of_lt hk]

/-- An unordered cyclic `n`-band of length `n` immediately yields Rota's Basis Conjecture
at rank `n`. -/
theorem satisfiesRota_of_hasCyclicBandUpToPerm {M : Matroid α} {n : ℕ}
    (hcb : HasCyclicBandUpToPerm M n n) : SatisfiesRota M n := by
  apply satisfiesRota_of_range
  intro _ B hB
  obtain ⟨σ, f, hrow, hcol⟩ := hcb B hB
  let A : Fin n → Fin n → α := fun i j =>
    let i' := σ.symm i
    f i' ⟨(i'.val + n - j.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt)⟩
  refine ⟨A, fun i => ?_, fun j => ?_⟩
  · let i' := σ.symm i
    have hBi : B i = B (σ i') := by simp [i']
    rw [hBi, ← (hrow i').2]
    ext a; simp only [mem_range]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨d, rfl⟩
      refine ⟨⟨(i'.val + n - d.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt)⟩, ?_⟩
      dsimp only [A, i']
      congr 1; exact Fin.ext (shift_cancel_right i' d)
  · have heq : Set.range (fun i => A i j) =
        Set.range (fun d : Fin n =>
          f ⟨(j.val + d.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ d) := by
      ext a; simp only [mem_range]
      constructor
      · rintro ⟨i, rfl⟩
        let i' := σ.symm i
        let d : Fin n := ⟨(i'.val + n - j.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt)⟩
        refine ⟨d, ?_⟩
        have hi : (j.val + d.val) % n = i'.val := by
          dsimp only [d]; have hj := j.isLt; have hi' := i'.isLt
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show j.val + (i'.val + n - j.val) = i'.val + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi']
        have hfin : (⟨(j.val + d.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ : Fin n) = i' :=
          Fin.ext hi
        rw [hfin]
      · rintro ⟨d, rfl⟩
        let i' : Fin n := ⟨(j.val + d.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
        refine ⟨σ i', ?_⟩
        dsimp only [A]
        rw [Equiv.symm_apply_apply]
        congr 1; exact Fin.ext (shift_cancel_left j d)
    rw [heq]; exact hcol j

/-- An order-preserving cyclic `n`-band of length `n` yields Rota's Basis Conjecture at rank `n`. -/
theorem satisfiesRota_of_hasCyclicBand {M : Matroid α} {n : ℕ}
    (hcb : HasCyclicBand M n n) : SatisfiesRota M n :=
  satisfiesRota_of_hasCyclicBandUpToPerm fun B hB =>
    let ⟨f, hrow, hcol⟩ := hcb B hB
    ⟨Equiv.refl (Fin n), f, hrow, hcol⟩

/-- Transfer `HasCyclicBand` along a matroid equivalence `M.mapEquiv e`. -/
theorem hasCyclicBand_mapEquiv {β : Type*} {M : Matroid α} (e : α ≃ β) {r k : ℕ}
    (hcb : HasCyclicBand M r k) : HasCyclicBand (M.mapEquiv e) r k := by
  intro B hB
  let B' : Fin k → Set α := fun i => e.symm '' B i
  have hB' : ∀ i, M.IsBase (B' i) := fun i => Matroid.mapEquiv_isBase_iff.mp (hB i)
  obtain ⟨f, hrow, hcol⟩ := hcb B' hB'
  refine ⟨fun i d => e (f i d), fun i => ⟨e.injective.comp (hrow i).1, ?_⟩, fun j => ?_⟩
  · change Set.range (e ∘ f i) = B i
    rw [Set.range_comp, (hrow i).2]
    ext y; simp [B']
  · rw [Matroid.mapEquiv_isBase_iff]
    have heq : e.symm '' Set.range (fun d : Fin r =>
        e (f ⟨(j.val + d.val) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ d)) =
        Set.range (fun d : Fin r =>
          f ⟨(j.val + d.val) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ d) := by
      ext x; simp [e.injective.eq_iff]
    rw [heq]; exact hcol j

/-- Transfer `SatisfiesRota` along a matroid equivalence `M.mapEquiv e`. -/
theorem satisfiesRota_mapEquiv {β : Type*} {M : Matroid α} (e : α ≃ β) {n : ℕ}
    (hR : SatisfiesRota M n) : SatisfiesRota (M.mapEquiv e) n := by
  apply satisfiesRota_of_range
  intro hrank B hB
  have hMrank : M.eRank = n := by
    have h1 : (M.mapEquiv e).eRank = M.eRank := by
      obtain ⟨B0, hB0⟩ := M.exists_isBase
      have hB0' : (M.mapEquiv e).IsBase (e '' B0) := by
        rw [Matroid.mapEquiv_isBase_iff]
        have : e.symm '' (e '' B0) = B0 := by ext x; simp
        rwa [this]
      rw [← hB0'.encard_eq_eRank, ← hB0.encard_eq_eRank, e.injective.encard_image]
    rw [← h1, hrank]
  let B' : Fin n → Set α := fun i => e.symm '' B i
  have hB' : ∀ i, M.IsBase (B' i) := fun i => Matroid.mapEquiv_isBase_iff.mp (hB i)
  obtain ⟨A, hrow, hcol⟩ := hR hMrank B' hB'
  refine ⟨fun i j => e (A i j), fun i => ?_, fun j => ?_⟩
  · change Set.range (e ∘ A i) = B i
    rw [Set.range_comp, (hrow i).2]
    ext y; simp [B']
  · rw [Matroid.mapEquiv_isBase_iff]
    have heq : e.symm '' Set.range (fun i => e (A i j)) = Set.range (fun i => A i j) := by
      ext x; simp [e.injective.eq_iff]
    rw [heq]; exact (hcol j).2

/-- **Simplification / Parallel-Extension Pullback for Cyclic Bands:**
If `π : α → β` maps bases of `M` bijectively onto bases of `N` and reflects bases of `N`
on subsets of `M.E`, then `HasCyclicBand N r k → HasCyclicBand M r k`. -/
theorem hasCyclicBand_pullback {β : Type*} {M : Matroid α} {N : Matroid β} {r k : ℕ}
    (π : α → β) (hN : N.eRank = r)
    (hfwd : ∀ B, M.IsBase B → Set.InjOn π B ∧ N.IsBase (π '' B))
    (hbwd : ∀ S, S ⊆ M.E → Set.InjOn π S → N.IsBase (π '' S) → M.IsBase S)
    (hcb : HasCyclicBand N r k) : HasCyclicBand M r k := by
  classical
  intro B hB
  obtain ⟨g, hgrow, hgcol⟩ := hcb (fun i => π '' B i) (fun i => (hfwd (B i) (hB i)).2)
  have hpick : ∀ (i : Fin k) (d : Fin r), ∃ x ∈ B i, π x = g i d := fun i d => by
    have hmem : g i d ∈ π '' B i := by rw [← (hgrow i).2]; exact ⟨d, rfl⟩
    exact hmem
  choose f hfB hfπ using hpick
  have hinj_row : ∀ i, Function.Injective (f i) := fun i d₁ d₂ hEq =>
    (hgrow i).1 (by rw [← hfπ i d₁, ← hfπ i d₂, hEq])
  refine ⟨f, fun i => ⟨hinj_row i, ?_⟩, fun j => ?_⟩
  · apply subset_antisymm
    · rintro x ⟨d, rfl⟩; exact hfB i d
    · intro x hx
      have hmem : π x ∈ Set.range (g i) := by rw [(hgrow i).2]; exact ⟨x, hx, rfl⟩
      obtain ⟨d, hd⟩ := hmem
      have hEq : f i d = x := (hfwd (B i) (hB i)).1 (hfB i d) hx (by rw [hfπ i d, hd])
      exact ⟨d, hEq⟩
  · let D : Set α := Set.range (fun d : Fin r =>
      f ⟨(j.val + d.val) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ d)
    have hDsub : D ⊆ M.E := by
      rintro _ ⟨d, rfl⟩
      exact (hB _).subset_ground (hfB _ d)
    have hDimg : π '' D = Set.range (fun d : Fin r =>
        g ⟨(j.val + d.val) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ d) := by
      ext y; simp only [D, mem_image, mem_range]
      constructor
      · rintro ⟨_, ⟨d, rfl⟩, rfl⟩; exact ⟨d, (hfπ _ d).symm⟩
      · rintro ⟨d, rfl⟩; exact ⟨_, ⟨d, rfl⟩, hfπ _ d⟩
    have hDbase : N.IsBase (π '' D) := hDimg.symm ▸ hgcol j
    have hDcard_le : D.encard ≤ r := by
      have hDu : D = (fun d : Fin r =>
          f ⟨(j.val + d.val) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ d) '' univ := by
        simp [D]
      calc D.encard ≤ (univ : Set (Fin r)).encard := by
            rw [hDu]; exact Set.encard_image_le _ _
        _ = r := by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    have hImgcard : (π '' D).encard = r := hDbase.encard_eq_eRank.trans hN
    have hDcard_eq : (π '' D).encard = D.encard := by
      apply le_antisymm (Set.encard_image_le π D)
      rw [hImgcard]; exact hDcard_le
    have hDfin : D.Finite := Set.finite_range _
    have hDinj : Set.InjOn π D := Set.Finite.injOn_of_encard_image_eq hDfin hDcard_eq
    exact hbwd D hDsub hDinj hDbase

/-- **Simplification / Parallel-Extension Pullback for Rota's Basis Conjecture:** -/
theorem satisfiesRota_pullback {β : Type*} {M : Matroid α} {N : Matroid β} {n : ℕ}
    (π : α → β) (hN : N.eRank = n)
    (hfwd : ∀ B, M.IsBase B → Set.InjOn π B ∧ N.IsBase (π '' B))
    (hbwd : ∀ S, S ⊆ M.E → Set.InjOn π S → N.IsBase (π '' S) → M.IsBase S)
    (hR : SatisfiesRota N n) : SatisfiesRota M n := by
  classical
  apply satisfiesRota_of_range
  intro _ B hB
  obtain ⟨A', hA'row, hA'col⟩ := hR hN (fun i => π '' B i) (fun i => (hfwd (B i) (hB i)).2)
  have hpick : ∀ i j : Fin n, ∃ x ∈ B i, π x = A' i j := fun i j => by
    have hmem : A' i j ∈ π '' B i := by rw [← (hA'row i).2]; exact ⟨j, rfl⟩
    exact hmem
  choose A hAB hAπ using hpick
  refine ⟨A, fun i => ?_, fun j => ?_⟩
  · apply subset_antisymm
    · rintro x ⟨j, rfl⟩; exact hAB i j
    · intro x hx
      have hmem : π x ∈ Set.range (A' i) := by rw [(hA'row i).2]; exact ⟨x, hx, rfl⟩
      obtain ⟨j, hj⟩ := hmem
      have hEq : A i j = x := (hfwd (B i) (hB i)).1 (hAB i j) hx (by rw [hAπ i j, hj])
      exact ⟨j, hEq⟩
  · let C : Set α := Set.range (fun i => A i j)
    have hCsub : C ⊆ M.E := by rintro _ ⟨i, rfl⟩; exact (hB i).subset_ground (hAB i j)
    have hCimg : π '' C = Set.range (fun i => A' i j) := by
      ext y; simp only [C, mem_image, mem_range]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, (hAπ i j).symm⟩
      · rintro ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, hAπ i j⟩
    have hCbase : N.IsBase (π '' C) := hCimg.symm ▸ (hA'col j).2
    have hCcard_le : C.encard ≤ n := by
      have hCu : C = (fun i : Fin n => A i j) '' univ := by simp [C]
      calc C.encard ≤ (univ : Set (Fin n)).encard := by
            rw [hCu]; exact Set.encard_image_le _ _
        _ = n := by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    have hCcard_eq : (π '' C).encard = C.encard := by
      apply le_antisymm (Set.encard_image_le π C)
      rw [hCbase.encard_eq_eRank.trans hN]; exact hCcard_le
    exact hbwd C hCsub (Set.Finite.injOn_of_encard_image_eq (Set.finite_range _) hCcard_eq) hCbase

end Definitions

/-! ### Section 2: Genuine Mathlib Matroid 2-Sum Construction (`twoSum`) -/

section TwoSumConstruction

variable {α₁ α₂ : Type*}

/-- Abstract 2-sum basis predicate on `α₁ ⊕ α₂` (Oxley §7.1):
- Type I:  `Sum.inl ⁻¹' S` is a basis of `M₁` and `insert p₂ (Sum.inr ⁻¹' S)` is a basis of `M₂`;
- Type II: `insert p₁ (Sum.inl ⁻¹' S)` is a basis of `M₁` and `Sum.inr ⁻¹' S` is a basis of `M₂`. -/
def IsTwoSumBase
    (IsB₁ : Set α₁ → Prop) (p₁ : α₁)
    (IsB₂ : Set α₂ → Prop) (p₂ : α₂)
    (S : Set (α₁ ⊕ α₂)) : Prop :=
  (IsB₁ {x | Sum.inl x ∈ S} ∧ IsB₂ (insert p₂ {y | Sum.inr y ∈ S})) ∨
  (IsB₁ (insert p₁ {x | Sum.inl x ∈ S}) ∧ IsB₂ {y | Sum.inr y ∈ S})

/-- Ground set of the 2-sum `M₁ ⊕₂ M₂`: `(M₁.E \ {p₁}) ⊔ (M₂.E \ {p₂})`. -/
def twoSumGround (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂) : Set (α₁ ⊕ α₂) :=
  (Sum.inl '' (M₁.E \ {p₁})) ∪ (Sum.inr '' (M₂.E \ {p₂}))

/-- Basis predicate of `twoSum M₁ p₁ M₂ p₂`: subsets of `twoSumGround` satisfying `IsTwoSumBase`. -/
def twoSumIsBasePred (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    (S : Set (α₁ ⊕ α₂)) : Prop :=
  S ⊆ twoSumGround M₁ p₁ M₂ p₂ ∧ IsTwoSumBase M₁.IsBase p₁ M₂.IsBase p₂ S

lemma notMem_left_of_subset_twoSumGround {M₁ : Matroid α₁} {p₁ : α₁}
    {M₂ : Matroid α₂} {p₂ : α₂} {S : Set (α₁ ⊕ α₂)}
    (hS : S ⊆ twoSumGround M₁ p₁ M₂ p₂) : p₁ ∉ ({x | Sum.inl x ∈ S} : Set α₁) := by
  intro hp
  rcases hS hp with ⟨x, hx, hEq⟩ | ⟨y, _, hEq⟩
  · cases hEq; exact hx.2 rfl
  · cases hEq

lemma notMem_right_of_subset_twoSumGround {M₁ : Matroid α₁} {p₁ : α₁}
    {M₂ : Matroid α₂} {p₂ : α₂} {S : Set (α₁ ⊕ α₂)}
    (hS : S ⊆ twoSumGround M₁ p₁ M₂ p₂) : p₂ ∉ ({y | Sum.inr y ∈ S} : Set α₂) := by
  intro hp
  rcases hS hp with ⟨x, _, hEq⟩ | ⟨y, hy, hEq⟩
  · cases hEq
  · cases hEq; exact hy.2 rfl

private lemma inl_preimage_insert_inl (S : Set (α₁ ⊕ α₂)) (f : α₁) :
    {x | Sum.inl x ∈ insert (Sum.inl f) S} = insert f {x | Sum.inl x ∈ S} := by
  ext x; simp

private lemma inr_preimage_insert_inl (S : Set (α₁ ⊕ α₂)) (f : α₁) :
    {y | Sum.inr y ∈ insert (Sum.inl f) S} = {y | Sum.inr y ∈ S} := by
  ext y; simp

private lemma inl_preimage_diff_inl (S : Set (α₁ ⊕ α₂)) (a : α₁) :
    {x | Sum.inl x ∈ S \ {Sum.inl a}} = {x | Sum.inl x ∈ S} \ {a} := by
  ext x; simp

private lemma inr_preimage_diff_inl (S : Set (α₁ ⊕ α₂)) (a : α₁) :
    {y | Sum.inr y ∈ S \ {Sum.inl a}} = {y | Sum.inr y ∈ S} := by
  ext y; simp

private lemma inl_preimage_insert_inr (S : Set (α₁ ⊕ α₂)) (g : α₂) :
    {x | Sum.inl x ∈ insert (Sum.inr g) S} = {x | Sum.inl x ∈ S} := by
  ext x; simp

private lemma inr_preimage_insert_inr (S : Set (α₁ ⊕ α₂)) (g : α₂) :
    {y | Sum.inr y ∈ insert (Sum.inr g) S} = insert g {y | Sum.inr y ∈ S} := by
  ext y; simp

private lemma inl_preimage_diff_inr (S : Set (α₁ ⊕ α₂)) (c : α₂) :
    {x | Sum.inl x ∈ S \ {Sum.inr c}} = {x | Sum.inl x ∈ S} := by
  ext x; simp

private lemma inr_preimage_diff_inr (S : Set (α₁ ⊕ α₂)) (c : α₂) :
    {y | Sum.inr y ∈ S \ {Sum.inr c}} = {y | Sum.inr y ∈ S} \ {c} := by
  ext y; simp

private lemma insert_diff_comm_of_ne {γ : Type*} (S : Set γ) {p a f : γ} (hpa : a ≠ p) :
    insert f (insert p S \ {a}) = insert p (insert f (S \ {a})) := by
  ext x; simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff]
  constructor
  · rintro (rfl | ⟨rfl | hx, hne⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨hx, hne⟩)
  · rintro (rfl | rfl | ⟨hx, hne⟩)
    · exact Or.inr ⟨Or.inl rfl, hpa.symm⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨Or.inr hx, hne⟩

/-- Basis-exchange proof for one side (`e = Sum.inl a`) of `twoSum`. -/
private lemma twoSum_exchange_left {M₁ : Matroid α₁} {p₁ : α₁} {M₂ : Matroid α₂} {p₂ : α₂}
    {B B' : Set (α₁ ⊕ α₂)} (hB : twoSumIsBasePred M₁ p₁ M₂ p₂ B)
    (hB' : twoSumIsBasePred M₁ p₁ M₂ p₂ B') {a : α₁} (ha : Sum.inl a ∈ B \ B') :
    ∃ f ∈ B' \ B, twoSumIsBasePred M₁ p₁ M₂ p₂ (insert f (B \ {Sum.inl a})) := by
  set A : Set α₁ := {x | Sum.inl x ∈ B}
  set C : Set α₂ := {y | Sum.inr y ∈ B}
  set A' : Set α₁ := {x | Sum.inl x ∈ B'}
  set C' : Set α₂ := {y | Sum.inr y ∈ B'}
  have hp₁A : p₁ ∉ A := notMem_left_of_subset_twoSumGround hB.1
  have hp₁A' : p₁ ∉ A' := notMem_left_of_subset_twoSumGround hB'.1
  have hp₂C : p₂ ∉ C := notMem_right_of_subset_twoSumGround hB.1
  have hp₂C' : p₂ ∉ C' := notMem_right_of_subset_twoSumGround hB'.1
  have haA : a ∈ A := ha.1
  have haA' : a ∉ A' := ha.2
  have hap₁ : a ≠ p₁ := fun h => hp₁A (h ▸ haA)
  have hsub_of : ∀ z ∈ B', insert z (B \ {Sum.inl a}) ⊆ twoSumGround M₁ p₁ M₂ p₂ := fun z hz =>
    insert_subset (hB'.1 hz) (sdiff_subset.trans hB.1)
  rcases hB.2 with ⟨hA, hC⟩ | ⟨hA, hC⟩
  · rcases hB'.2 with ⟨hA', _⟩ | ⟨hA', hC'⟩
    · -- Type I / Type I
      obtain ⟨f, ⟨hfA', hfA⟩, hAf⟩ := hA.exchange hA' ⟨haA, haA'⟩
      refine ⟨Sum.inl f, ⟨hfA', hfA⟩, hsub_of _ hfA', Or.inl ⟨?_, ?_⟩⟩
      · simpa only [inl_preimage_insert_inl, inl_preimage_diff_inl] using hAf
      · simpa only [inr_preimage_insert_inl, inr_preimage_diff_inl] using hC
    · -- Type I / Type II
      have ha_diff : a ∈ A \ insert p₁ A' := ⟨haA, by simp [hap₁, haA']⟩
      obtain ⟨f, ⟨hf1, hfA⟩, hAf⟩ := hA.exchange hA' ha_diff
      rcases hf1 with rfl | hfA'
      · -- f = p₁: transfer exchange to M₂!
        have hp₂_diff : p₂ ∈ insert p₂ C \ C' := ⟨mem_insert _ _, hp₂C'⟩
        obtain ⟨g, ⟨hgC', hgC⟩, hCg⟩ := hC.exchange hC' hp₂_diff
        have hgC_not : g ∉ C := fun h => hgC (mem_insert_of_mem p₂ h)
        have hCdiff : insert p₂ C \ {p₂} = C := by
          ext y; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
          constructor
          · rintro ⟨rfl | hy, hne⟩
            · exact absurd rfl hne
            · exact hy
          · intro hy; exact ⟨Or.inr hy, fun h => hp₂C (h ▸ hy)⟩
        rw [hCdiff] at hCg
        refine ⟨Sum.inr g, ⟨hgC', hgC_not⟩, hsub_of _ hgC', Or.inr ⟨?_, ?_⟩⟩
        · simpa only [inl_preimage_insert_inr, inl_preimage_diff_inl] using hAf
        · simpa only [inr_preimage_insert_inr, inr_preimage_diff_inl] using hCg
      · -- f ∈ A' \ A
        refine ⟨Sum.inl f, ⟨hfA', hfA⟩, hsub_of _ hfA', Or.inl ⟨?_, ?_⟩⟩
        · simpa only [inl_preimage_insert_inl, inl_preimage_diff_inl] using hAf
        · simpa only [inr_preimage_insert_inl, inr_preimage_diff_inl] using hC
  · rcases hB'.2 with ⟨hA', _⟩ | ⟨hA', _⟩
    · -- Type II / Type I
      have ha_diff : a ∈ insert p₁ A \ A' := ⟨mem_insert_of_mem p₁ haA, haA'⟩
      obtain ⟨f, ⟨hfA', hf1⟩, hAf⟩ := hA.exchange hA' ha_diff
      have hfA : f ∉ A := fun h => hf1 (mem_insert_of_mem p₁ h)
      rw [insert_diff_comm_of_ne A hap₁] at hAf
      refine ⟨Sum.inl f, ⟨hfA', hfA⟩, hsub_of _ hfA', Or.inr ⟨?_, ?_⟩⟩
      · simpa only [inl_preimage_insert_inl, inl_preimage_diff_inl] using hAf
      · simpa only [inr_preimage_insert_inl, inr_preimage_diff_inl] using hC
    · -- Type II / Type II
      have ha_diff : a ∈ insert p₁ A \ insert p₁ A' :=
        ⟨mem_insert_of_mem p₁ haA, by simp [hap₁, haA']⟩
      obtain ⟨f, ⟨hf1, hf2⟩, hAf⟩ := hA.exchange hA' ha_diff
      have hfp₁ : f ≠ p₁ := fun h => hf2 (h ▸ mem_insert p₁ A)
      have hfA' : f ∈ A' := hf1.resolve_left hfp₁
      have hfA : f ∉ A := fun h => hf2 (mem_insert_of_mem p₁ h)
      rw [insert_diff_comm_of_ne A hap₁] at hAf
      refine ⟨Sum.inl f, ⟨hfA', hfA⟩, hsub_of _ hfA', Or.inr ⟨?_, ?_⟩⟩
      · simpa only [inl_preimage_insert_inl, inl_preimage_diff_inl] using hAf
      · simpa only [inr_preimage_insert_inl, inr_preimage_diff_inl] using hC

/-- Full basis-exchange property for `twoSum` (by symmetry between left and right summands). -/
lemma twoSum_exchange (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂) :
    ExchangeProperty (twoSumIsBasePred M₁ p₁ M₂ p₂) := by
  intro B B' hB hB' e he
  rcases e with a | c
  · exact twoSum_exchange_left hB hB' he
  · -- Symmetrically swap `α₁ ⊕ α₂` via `Sum.swap`
    let sw : α₁ ⊕ α₂ → α₂ ⊕ α₁ := Sum.swap
    have hsw_inv : ∀ x, Sum.swap (Sum.swap x : α₂ ⊕ α₁) = x := fun x => by cases x <;> rfl
    have hpred_swap : ∀ S : Set (α₁ ⊕ α₂),
        twoSumIsBasePred M₁ p₁ M₂ p₂ S ↔ twoSumIsBasePred M₂ p₂ M₁ p₁ (sw '' S) := by
      intro S
      have hL : {y | Sum.inl y ∈ sw '' S} = {y | Sum.inr y ∈ S} := by
        ext y; constructor
        · rintro ⟨z, hz, hEq⟩
          cases z with
          | inl a => cases hEq
          | inr b => cases hEq; exact hz
        · intro hy; exact ⟨Sum.inr y, hy, rfl⟩
      have hR : {x | Sum.inr x ∈ sw '' S} = {x | Sum.inl x ∈ S} := by
        ext x; constructor
        · rintro ⟨z, hz, hEq⟩
          cases z with
          | inl a => cases hEq; exact hz
          | inr b => cases hEq
        · intro hx; exact ⟨Sum.inl x, hx, rfl⟩
      have hsub : S ⊆ twoSumGround M₁ p₁ M₂ p₂ ↔ sw '' S ⊆ twoSumGround M₂ p₂ M₁ p₁ := by
        constructor
        · rintro hS _ ⟨z, hz, rfl⟩
          rcases hS hz with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
          · exact Or.inr ⟨x, hx, rfl⟩
          · exact Or.inl ⟨y, hy, rfl⟩
        · intro hS z hz
          rcases hS ⟨z, hz, rfl⟩ with ⟨y, hy, hEq⟩ | ⟨x, hx, hEq⟩
          · cases z with
            | inl a => cases hEq
            | inr b => cases hEq; exact Or.inr ⟨y, hy, rfl⟩
          · cases z with
            | inl a => cases hEq; exact Or.inl ⟨x, hx, rfl⟩
            | inr b => cases hEq
      simp only [twoSumIsBasePred, IsTwoSumBase, hL, hR, hsub]
      tauto
    have hc_mem : Sum.inl c ∈ sw '' B \ sw '' B' := by
      refine ⟨⟨Sum.inr c, he.1, rfl⟩, ?_⟩
      rintro ⟨z, hz, hEq⟩
      cases z with
      | inl a => cases hEq
      | inr b => cases hEq; exact he.2 hz
    obtain ⟨f', ⟨hfB', hfB⟩, hres⟩ :=
      twoSum_exchange_left ((hpred_swap B).mp hB) ((hpred_swap B').mp hB') hc_mem
    obtain ⟨f, hfB'_orig, rfl⟩ := hfB'
    refine ⟨f, ⟨hfB'_orig, fun h => hfB ⟨f, h, rfl⟩⟩, (hpred_swap _).mpr ?_⟩
    have himg : sw '' insert f (B \ {Sum.inr c}) = insert (sw f) (sw '' B \ {Sum.inl c}) := by
      ext z; simp only [mem_image, mem_insert_iff, mem_sdiff, mem_singleton_iff]
      constructor
      · rintro ⟨w, rfl | ⟨hw, hne⟩, rfl⟩
        · exact Or.inl rfl
        · refine Or.inr ⟨⟨w, hw, rfl⟩, fun h => hne ?_⟩
          have := congrArg Sum.swap h; simpa [sw] using this
      · rintro (rfl | ⟨⟨w, hw, rfl⟩, hne⟩)
        · exact ⟨f, Or.inl rfl, rfl⟩
        · refine ⟨w, Or.inr ⟨hw, fun h => hne (by rw [h]; rfl)⟩, rfl⟩
    rwa [himg]

/-- Existence of a finite 2-sum base when `M₁, M₂` have finite rank and `p₁, p₂` are
neither loops nor coloops. -/
lemma twoSum_exists_finite_base (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (hnc₁ : ¬ M₁.IsColoop p₁) (hp₂ : M₂.IsNonloop p₂) :
    ∃ B, twoSumIsBasePred M₁ p₁ M₂ p₂ B ∧ B.Finite := by
  have hB₁_ex : ∃ B₁, M₁.IsBase B₁ ∧ p₁ ∉ B₁ := by
    rw [Matroid.isColoop_iff_forall_mem_isBase] at hnc₁
    push Not at hnc₁
    exact hnc₁
  obtain ⟨B₁, hB₁, hp₁_not⟩ := hB₁_ex
  obtain ⟨B₂, hB₂, hp₂_mem⟩ := hp₂.exists_mem_isBase
  let B : Set (α₁ ⊕ α₂) := (Sum.inl '' B₁) ∪ (Sum.inr '' (B₂ \ {p₂}))
  have hBsub : B ⊆ twoSumGround M₁ p₁ M₂ p₂ := by
    rintro z (⟨x, hx, rfl⟩ | ⟨y, ⟨hy, hne⟩, rfl⟩)
    · exact Or.inl ⟨x, ⟨hB₁.subset_ground hx, fun h => hp₁_not (h ▸ hx)⟩, rfl⟩
    · exact Or.inr ⟨y, ⟨hB₂.subset_ground hy, hne⟩, rfl⟩
  have hL : {x | Sum.inl x ∈ B} = B₁ := by
    ext x; simp [B]
  have hR : insert p₂ {y | Sum.inr y ∈ B} = B₂ := by
    ext y; simp only [B, mem_insert_iff, mem_ofPred_eq, mem_union, mem_image, mem_sdiff,
      mem_singleton_iff, reduceCtorEq, Sum.inr.injEq, exists_eq_right]
    constructor
    · rintro (rfl | ⟨_, _, h⟩ | ⟨hy, _⟩)
      · exact hp₂_mem
      · exact False.elim h
      · exact hy
    · intro hy; by_cases h : y = p₂
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨hy, h⟩)
  refine ⟨B, ⟨hBsub, Or.inl ⟨hL.symm ▸ hB₁, hR.symm ▸ hB₂⟩⟩, ?_⟩
  exact (hB₁.finite.image _).union ((hB₂.finite.sdiff).image _)

/-- **Canonical Matroid 2-Sum `twoSum M₁ p₁ M₂ p₂` as a Mathlib `Matroid (α₁ ⊕ α₂)`:**
Requires ZERO simplicity assumptions on `M₁` or `M₂` (elements parallel to `p₁` or `p₂` are
explicitly permitted!). -/
def twoSum (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (_hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
    (hp₂ : M₂.IsNonloop p₂) (_hnc₂ : ¬ M₂.IsColoop p₂) : Matroid (α₁ ⊕ α₂) :=
  Matroid.ofExistsFiniteIsBase
    (twoSumGround M₁ p₁ M₂ p₂)
    (twoSumIsBasePred M₁ p₁ M₂ p₂)
    (twoSum_exists_finite_base M₁ p₁ M₂ p₂ hnc₁ hp₂)
    (twoSum_exchange M₁ p₁ M₂ p₂)
    (fun _ hB => hB.1)

@[simp] lemma twoSum_ground_eq (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
    (hp₂ : M₂.IsNonloop p₂) (hnc₂ : ¬ M₂.IsColoop p₂) :
    (twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂).E = twoSumGround M₁ p₁ M₂ p₂ := rfl

@[simp] lemma twoSum_isBase_iff (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
    (hp₂ : M₂.IsNonloop p₂) (hnc₂ : ¬ M₂.IsColoop p₂) (B : Set (α₁ ⊕ α₂)) :
    (twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂).IsBase B ↔ twoSumIsBasePred M₁ p₁ M₂ p₂ B := Iff.rfl

/-- Exact rank formula for the 2-sum: `rk(M₁ ⊕₂ M₂) = r₁ + r₂ - 1`. -/
theorem eRank_twoSum (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
    (hp₂ : M₂.IsNonloop p₂) (hnc₂ : ¬ M₂.IsColoop p₂)
    {r₁ r₂ : ℕ} (h1 : M₁.eRank = r₁) (h2 : M₂.eRank = r₂) (hr₂ : 1 ≤ r₂) :
    (twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂).eRank = (r₁ + r₂ - 1 : ℕ) := by
  have hB₁_ex : ∃ B₁, M₁.IsBase B₁ ∧ p₁ ∉ B₁ := by
    rw [Matroid.isColoop_iff_forall_mem_isBase] at hnc₁; push Not at hnc₁; exact hnc₁
  obtain ⟨B₁, hB₁, hp₁_not⟩ := hB₁_ex
  obtain ⟨B₂, hB₂, hp₂_mem⟩ := hp₂.exists_mem_isBase
  let B : Set (α₁ ⊕ α₂) := (Sum.inl '' B₁) ∪ (Sum.inr '' (B₂ \ {p₂}))
  have hB : (twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂).IsBase B := by
    refine ⟨?_, Or.inl ⟨?_, ?_⟩⟩
    · rintro z (⟨x, hx, rfl⟩ | ⟨y, ⟨hy, hne⟩, rfl⟩)
      · exact Or.inl ⟨x, ⟨hB₁.subset_ground hx, fun h => hp₁_not (h ▸ hx)⟩, rfl⟩
      · exact Or.inr ⟨y, ⟨hB₂.subset_ground hy, hne⟩, rfl⟩
    · have hL : {x | Sum.inl x ∈ B} = B₁ := by ext x; simp [B]
      rwa [hL]
    · have hR : insert p₂ {y | Sum.inr y ∈ B} = B₂ := by
        ext y; simp only [B, mem_insert_iff, mem_ofPred_eq, mem_union, mem_image, mem_sdiff,
          mem_singleton_iff, reduceCtorEq, Sum.inr.injEq, exists_eq_right]
        constructor
        · rintro (rfl | ⟨_, _, h⟩ | ⟨hy, _⟩)
          · exact hp₂_mem
          · exact False.elim h
          · exact hy
        · intro hy; by_cases h : y = p₂
          · exact Or.inl h
          · exact Or.inr (Or.inr ⟨hy, h⟩)
      rwa [hR]
  have hdisj : Disjoint (Sum.inl '' B₁) (Sum.inr '' (B₂ \ {p₂})) := by
    rw [Set.disjoint_left]
    rintro z ⟨x, _, rfl⟩ ⟨y, _, hEq⟩; cases hEq
  have hc₁ : ((Sum.inl : α₁ → α₁ ⊕ α₂) '' B₁).encard = r₁ := by
    rw [Sum.inl_injective.encard_image, hB₁.encard_eq_eRank, h1]
  have hc₂ : (B₂ \ {p₂}).encard = (r₂ - 1 : ℕ) := by
    have hins := Set.encard_insert_of_notMem (a := p₂) (s := B₂ \ {p₂}) (by simp)
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hp₂_mem, hB₂.encard_eq_eRank, h2] at hins
    cases hc : (B₂ \ {p₂}).encard with
    | top => rw [hc] at hins; simp at hins
    | coe m =>
      rw [hc] at hins
      have hm : m + 1 = r₂ := by exact_mod_cast hins.symm
      have : m = r₂ - 1 := by omega
      subst this; rfl
  rw [← hB.encard_eq_eRank, Set.encard_union_eq hdisj, hc₁,
    Sum.inr_injective.encard_image, hc₂]
  norm_cast; omega

end TwoSumConstruction

end Rota2Sum

end

end Papers.rota_2sum_rank5
