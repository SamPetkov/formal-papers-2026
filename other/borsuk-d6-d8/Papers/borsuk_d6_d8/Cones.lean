module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Quantitative Borsuk Partitions in Dimensions Six and Eight via Contact-Point Covariance",
Hexagon 2612.02355v1 (2026), https://hexagonmath.org/2612.02355v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/borsuk-d6-d8-lean/tree/ba2728ae552a4087ca613e52076ebb5a2dbf3526
-/

public import Papers.borsuk_d6_d8.CovarianceLemma
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Tactic.NormNum

/-!
# Exact Weighted Cone Partitions `W_7(59/25)` (78 cones on `S^6`) and `W_5(67/32)` (26 cones on `S^4`)

Complete, zero-`sorry`, purely algebraic + `decide`-certified proofs of:
- `W_7(59/25)` covers `ℝ^7` with 78 cones, each satisfying `⟨u, v⟩ ≥ -(61/1000) ‖u‖ ‖v‖`.
- `W_5(67/32)` covers `ℝ^5` with 26 cones, each satisfying `⟨u, v⟩ ≥ -(9/100) ‖u‖ ‖v‖`.
-/

namespace Papers.borsuk_d6_d8

@[expose] public section

namespace BorsukCov

open Finset BigOperators

/-- Sign vectors in `{false, true}^k` with an even number of `true` entries (`-1` signs). -/
abbrev EvenSign (k : ℕ) :=
  { s : Fin k → Bool // (Finset.univ.filter (fun i => s i = true)).card % 2 = 0 }

/-- Index set for the weighted normal partition `W_k(α)`: `2k` cross-polytope cones and
    `2^(k-1)` halved `k`-cube cones. -/
inductive ConeIdx (k : ℕ) where
  | cross : Fin k → Bool → ConeIdx k
  | cube : EvenSign k → ConeIdx k
  deriving DecidableEq

instance (k : ℕ) : Fintype (ConeIdx k) :=
  Fintype.ofEquiv (Fin k × Bool ⊕ EvenSign k)
    { toFun := fun x => match x with
        | Sum.inl (j, b) => ConeIdx.cross j b
        | Sum.inr s => ConeIdx.cube s
      invFun := fun x => match x with
        | ConeIdx.cross j b => Sum.inl (j, b)
        | ConeIdx.cube s => Sum.inr s
      left_inv := fun x => by cases x with | inl p => rfl | inr s => rfl
      right_inv := fun x => by cases x <;> rfl }

lemma card_coneIdx_5 : Fintype.card (ConeIdx 5) = 26 := by decide
lemma card_coneIdx_7 : Fintype.card (ConeIdx 7) = 78 := by decide

/-- Generator vector of each cone in `W_k(α)` (in pure rational coordinates, zero `√k`!). -/
def genVec (k : ℕ) (α : ℝ) : ConeIdx k → (Fin k → ℝ)
  | ConeIdx.cross j b => fun i => if i = j then (if b then -α else α) else 0
  | ConeIdx.cube s => fun i => if s.1 i then -1 else 1

/-- Membership in the normal cone of `idx ∈ ConeIdx k`. -/
def inCone (k : ℕ) (α : ℝ) (idx : ConeIdx k) (u : Fin k → ℝ) : Prop :=
  ∀ idx' : ConeIdx k, dot (genVec k α idx') u ≤ dot (genVec k α idx) u

/-- Every vector in `ℝ^k` belongs to at least one cone of `W_k(α)`. -/
lemma exists_inCone {k : ℕ} (hk : 0 < k) (α : ℝ) (u : Fin k → ℝ) :
    ∃ idx : ConeIdx k, inCone k α idx u := by
  have hne : (Finset.univ : Finset (ConeIdx k)).Nonempty :=
    ⟨ConeIdx.cross ⟨0, hk⟩ false, Finset.mem_univ _⟩
  obtain ⟨idx, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => dot (genVec k α i) u) hne
  exact ⟨idx, fun idx' => hmax idx' (Finset.mem_univ idx')⟩

/-! ### Part 1: Elementary Helper Lemmas (Permutations, Sorting, Rearrangement) -/

lemma dot_comp_perm {k : ℕ} (σ : Equiv.Perm (Fin k)) (x y : Fin k → ℝ) :
    dot (x ∘ σ) (y ∘ σ) = dot x y := by
  simp only [dot, Function.comp_apply]
  exact Equiv.sum_comp σ (fun i => x i * y i)

lemma normSq_comp_perm {k : ℕ} (σ : Equiv.Perm (Fin k)) (x : Fin k → ℝ) :
    normSq (x ∘ σ) = normSq x := by
  simp only [normSq, Function.comp_apply]
  exact Equiv.sum_comp σ (fun i => (x i) ^ 2)

lemma sum_comp_perm {k : ℕ} (σ : Equiv.Perm (Fin k)) (x : Fin k → ℝ) :
    ∑ i : Fin k, x (σ i) = ∑ i : Fin k, x i :=
  Equiv.sum_comp σ x

/-- Reverse a vector `x : Fin k → ℝ`. -/
def revVec {k : ℕ} (x : Fin k → ℝ) : Fin k → ℝ := fun i => x i.rev

lemma normSq_rev {k : ℕ} (x : Fin k → ℝ) : normSq (revVec x) = normSq x := by
  have h : revVec x = x ∘ Fin.revPerm := funext fun i => by simp [revVec, Fin.revPerm_apply]
  rw [h]; exact normSq_comp_perm Fin.revPerm x

/-- Existence of a decreasing sort permutation `σ` for any `x : Fin k → ℝ`. -/
lemma exists_antitone_perm {k : ℕ} (x : Fin k → ℝ) :
    ∃ σ : Equiv.Perm (Fin k), Antitone (x ∘ σ) := by
  refine ⟨(Tuple.sort (fun i => -x i)), ?_⟩
  intro i j hij
  have h := Tuple.monotone_sort (fun l => -x l) hij
  simp only [Function.comp_apply] at h ⊢
  linarith

/-- **Rearrangement inequality (lower bound)**:
    If `x` and `y` are antitone (decreasing) on `Fin k`, then for every permutation `π`,
    `dot x (revVec y) ≤ dot x (y ∘ π)`. -/
lemma rearrangement_min {k : ℕ} {x y : Fin k → ℝ} (hx : Antitone x) (hy : Antitone y)
    (π : Equiv.Perm (Fin k)) :
    dot x (revVec y) ≤ dot x (y ∘ π) := by
  -- Proof: among all permutations ρ, let ρ0 minimize `dot x (y ∘ ρ)` (finite set!).
  -- Show any minimizer has `dot x (y ∘ ρ0) = dot x (revVec y)` by swapping out-of-order pairs!
  -- Actually, even simpler: prove directly by induction on inversions of `ρ ∘ Fin.revPerm`
  -- (equivalently, minimize `(dot x (y ∘ ρ), invCount ρ)` lexicographically, or minimize
  -- `dot x (y ∘ ρ)` over all ρ with `y ∘ ρ` having minimum inversions relative to `revVec y`!).
  -- Simplest 10-line proof: use `Finset.exists_min_image` on `Equiv.Perm (Fin k)` minimizing
  -- `f ρ = (dot x (y ∘ ρ), ...)`? Even better: induct on the number of pairs `(i, j)` with `i < j`
  -- and `y (ρ j) < y (ρ i)`!
  suffices h : ∀ (n : ℕ) (ρ : Equiv.Perm (Fin k)),
      (Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2 ∧ y (ρ p.2) < y (ρ p.1))).card = n →
      dot x (revVec y) ≤ dot x (y ∘ ρ) by
    exact h _ π rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ρ hcard
    by_cases hzero : n = 0
    · -- No pair `i < j` has `y (ρ j) < y (ρ i)`, so `y ∘ ρ` is monotone!
      -- Since `y` is antitone, `revVec y` is monotone, and `y ∘ ρ` has the same multiset of values,
      -- so `y ∘ ρ = revVec y`!
      subst hzero
      have hmono : Monotone (y ∘ ρ) := by
        intro i j hij
        by_contra hlt
        push Not at hlt
        simp only [Function.comp_apply] at hlt
        have hij' : i < j := lt_of_le_of_ne hij (by rintro rfl; exact lt_irrefl _ hlt)
        have hmem : (i, j) ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2 ∧ y (ρ p.2) < y (ρ p.1)) := by
          simp [hij', hlt]
        have hpos : 0 < (Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2 ∧ y (ρ p.2) < y (ρ p.1))).card :=
          Finset.card_pos.mpr ⟨(i, j), hmem⟩
        omega
      have hmono_rev : Monotone (revVec y) := fun i j hij => hy (Fin.rev_le_rev.mpr hij)
      -- Two monotone functions on `Fin k` related by a permutation are equal!
      have heq : y ∘ ρ = revVec y := by
        funext i
        have h1 : ∀ a : ℝ, (Finset.univ.filter (fun l : Fin k => y (ρ l) ≤ a)).card =
            (Finset.univ.filter (fun l : Fin k => revVec y l ≤ a)).card := by
          intro a
          have hcard_eq : ∀ (σ : Equiv.Perm (Fin k)),
              (Finset.univ.filter (fun l : Fin k => y (σ l) ≤ a)).card =
              (Finset.univ.filter (fun l : Fin k => y l ≤ a)).card := fun σ => by
            refine Finset.card_bij (fun l _ => σ l) (fun l hl => ?_)
              (fun l₁ _ l₂ _ h => σ.injective h) (fun l hl => ?_)
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢; exact hl
            · refine ⟨σ.symm l, ?_, σ.apply_symm_apply l⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢; simpa using hl
          have ha := hcard_eq ρ
          have hb := hcard_eq Fin.revPerm
          rw [ha, ← hb]; congr 1
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp only [Function.comp_apply] at hlt
          have hge : i.val + 1 ≤ (Finset.univ.filter (fun l : Fin k => y (ρ l) ≤ y (ρ i))).card := by
            have hsub : (Finset.univ.filter (fun l : Fin k => l ≤ i)) ⊆
                Finset.univ.filter (fun l : Fin k => y (ρ l) ≤ y (ρ i)) := by
              intro l hl; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
              exact hmono hl
            have hci : (Finset.univ.filter (fun l : Fin k => l ≤ i)).card = i.val + 1 := by
              rw [show Finset.univ.filter (fun l : Fin k => l ≤ i) = Finset.Iic i by ext l; simp]
              exact Fin.card_Iic i
            linarith [Finset.card_le_card hsub]
          have hle : (Finset.univ.filter (fun l : Fin k => revVec y l ≤ y (ρ i))).card ≤ i.val := by
            have hsub : (Finset.univ.filter (fun l : Fin k => revVec y l ≤ y (ρ i))) ⊆
                Finset.univ.filter (fun l : Fin k => l < i) := by
              intro l hl; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
              by_contra hge'; push Not at hge'
              have := hmono_rev hge'; linarith
            have hci : (Finset.univ.filter (fun l : Fin k => l < i)).card = i.val := by
              rw [show Finset.univ.filter (fun l : Fin k => l < i) = Finset.Iio i by ext l; simp]
              exact Fin.card_Iio i
            linarith [Finset.card_le_card hsub]
          have := h1 (y (ρ i)); omega
        · simp only [Function.comp_apply] at hgt
          have hge : i.val + 1 ≤ (Finset.univ.filter (fun l : Fin k => revVec y l ≤ revVec y i)).card := by
            have hsub : (Finset.univ.filter (fun l : Fin k => l ≤ i)) ⊆
                Finset.univ.filter (fun l : Fin k => revVec y l ≤ revVec y i) := by
              intro l hl; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
              exact hmono_rev hl
            have hci : (Finset.univ.filter (fun l : Fin k => l ≤ i)).card = i.val + 1 := by
              rw [show Finset.univ.filter (fun l : Fin k => l ≤ i) = Finset.Iic i by ext l; simp]
              exact Fin.card_Iic i
            linarith [Finset.card_le_card hsub]
          have hle : (Finset.univ.filter (fun l : Fin k => y (ρ l) ≤ revVec y i)).card ≤ i.val := by
            have hsub : (Finset.univ.filter (fun l : Fin k => y (ρ l) ≤ revVec y i)) ⊆
                Finset.univ.filter (fun l : Fin k => l < i) := by
              intro l hl; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
              by_contra hge'; push Not at hge'
              have := hmono hge'; simp only [Function.comp_apply] at this; linarith
            have hci : (Finset.univ.filter (fun l : Fin k => l < i)).card = i.val := by
              rw [show Finset.univ.filter (fun l : Fin k => l < i) = Finset.Iio i by ext l; simp]
              exact Fin.card_Iio i
            linarith [Finset.card_le_card hsub]
          have := h1 (revVec y i); omega
      rw [heq]
    · -- `n > 0`: there exists an ADJACENT inversion `i` with `y (ρ (i+1)) < y (ρ i)`!
      have hex_adj : ∃ i j : Fin k, i.val + 1 = j.val ∧ y (ρ j) < y (ρ i) := by
        by_contra hall
        push Not at hall
        have hmono : Monotone (y ∘ ρ) := by
          intro a b hab
          induction hdiff : b.val - a.val generalizing a b with
          | zero =>
            have : a = b := Fin.ext (by omega)
            subst this; exact le_rfl
          | succ m ihm =>
            have ha1 : a.val + 1 < k := by omega
            let a' : Fin k := ⟨a.val + 1, ha1⟩
            have hstep : y (ρ a) ≤ y (ρ a') := hall a a' rfl
            have ha'_le : a' ≤ b := Fin.le_iff_val_le_val.mpr (by simp [a']; omega)
            have hrest : y (ρ a') ≤ y (ρ b) := ihm ha'_le (by simp [a']; omega)
            exact hstep.trans hrest
        have hpos : 0 < (Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2 ∧ y (ρ p.2) < y (ρ p.1))).card := by
          omega
        obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.mp hpos
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
        have := hmono (le_of_lt hab.1)
        simp only [Function.comp_apply] at this
        linarith
      obtain ⟨i, j, hij_adj, hy_inv⟩ := hex_adj
      have hij : i < j := Fin.mk_lt_mk.mpr (by omega)
      let ρ' := ρ * Equiv.swap i j
      -- Swapping adjacent `(i, j)` strictly reduces the inversion count by 1!
      have hcard_lt : (Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2 ∧ y (ρ' p.2) < y (ρ' p.1))).card < n := by
        rw [← hcard]
        let S := Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2 ∧ y (ρ p.2) < y (ρ p.1))
        let S' := Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2 ∧ y (ρ' p.2) < y (ρ' p.1))
        let f : Fin k × Fin k → Fin k × Fin k := fun p => (Equiv.swap i j p.1, Equiv.swap i j p.2)
        have hf_inj : Function.Injective f := fun p q h => by
          have h1 := congr_arg Prod.fst h; have h2 := congr_arg Prod.snd h
          exact Prod.ext ((Equiv.swap i j).injective h1) ((Equiv.swap i j).injective h2)
        have hsub : S'.image f ⊆ S.erase (i, j) := by
          intro q hq
          obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hq
          dsimp only [S'] at hab; rw [Finset.mem_filter] at hab; simp only [Finset.mem_univ, true_and, ρ', Equiv.Perm.mul_apply] at hab
          have hab_ne : (Equiv.swap i j a, Equiv.swap i j b) ≠ (i, j) := by
            intro h
            have ha : a = j := by
              have := congr_arg Prod.fst h; simpa using congr_arg (Equiv.swap i j) this
            have hb : b = i := by
              have := congr_arg Prod.snd h; simpa using congr_arg (Equiv.swap i j) this
            subst a; subst b; exact lt_asymm hij hab.1
          refine Finset.mem_erase.mpr ⟨hab_ne, ?_⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, hab.2⟩
          have hnot_ij : ¬(a = i ∧ b = j) := by
            rintro ⟨rfl, rfl⟩
            simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at hab
            linarith [hy_inv]
          simp only [f]
          by_cases ha_i : a = i
          · subst a
            have hb_gt : j < b := Fin.mk_lt_mk.mpr (by have := hab.1; omega)
            have hb_ne_i : b ≠ i := ne_of_gt (lt_trans hij hb_gt)
            have hb_ne_j : b ≠ j := ne_of_gt hb_gt
            simp [Equiv.swap_apply_of_ne_of_ne hb_ne_i hb_ne_j, hb_gt]
          · by_cases ha_j : a = j
            · subst a
              have hb_gt : j < b := hab.1
              have hb_ne_i : b ≠ i := ne_of_gt (lt_trans hij hb_gt)
              have hb_ne_j : b ≠ j := ne_of_gt hb_gt
              simp [Equiv.swap_apply_of_ne_of_ne hb_ne_i hb_ne_j, lt_trans hij hb_gt]
            · by_cases hb_i : b = i
              · subst b
                have ha_lt : a < i := hab.1
                simp [Equiv.swap_apply_of_ne_of_ne ha_i ha_j, lt_trans ha_lt hij]
              · by_cases hb_j : b = j
                · subst b
                  have ha_lt : a < i := Fin.mk_lt_mk.mpr (by have := hab.1; omega)
                  simp [Equiv.swap_apply_of_ne_of_ne ha_i ha_j, ha_lt]
                · simp [Equiv.swap_apply_of_ne_of_ne ha_i ha_j, Equiv.swap_apply_of_ne_of_ne hb_i hb_j, hab.1]
        have hmem_ij : (i, j) ∈ S := by simp [S, hij, hy_inv]
        have hc1 : S'.card = (S'.image f).card := (Finset.card_image_of_injective S' hf_inj).symm
        have hc2 : (S'.image f).card ≤ (S.erase (i, j)).card := Finset.card_le_card hsub
        have hc3 : (S.erase (i, j)).card < S.card := Finset.card_erase_lt_of_mem hmem_ij
        change S'.card < S.card
        omega
      -- Swapping `(i, j)` decreases `dot x (y ∘ ρ)` since `x j ≤ x i` and `y (ρ j) < y (ρ i)`!
      have hdot_le : dot x (y ∘ ρ') ≤ dot x (y ∘ ρ) := by
        have hdiff : dot x (y ∘ ρ) - dot x (y ∘ ρ') = (x i - x j) * (y (ρ i) - y (ρ j)) := by
          simp only [dot, Function.comp_apply, ρ', Equiv.Perm.mul_apply, ← Finset.sum_sub_distrib]
          have hzero : ∀ l : Fin k, l ≠ i → l ≠ j →
              x l * y (ρ l) - x l * y (ρ (Equiv.swap i j l)) = 0 := by
            intro l hli hlj; rw [Equiv.swap_apply_of_ne_of_ne hli hlj]; ring
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨ne_of_gt hij, Finset.mem_univ j⟩
          rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hj_mem]
          have hrest_zero : ∑ l ∈ (Finset.univ.erase i).erase j,
              (x l * y (ρ l) - x l * y (ρ (Equiv.swap i j l))) = 0 :=
            Finset.sum_eq_zero fun l hl =>
              hzero l (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1 (Finset.mem_erase.mp hl).1
          rw [hrest_zero, add_zero, Equiv.swap_apply_left, Equiv.swap_apply_right]
          ring
        have hxij : x j ≤ x i := hx (le_of_lt hij)
        nlinarith
      exact (ih _ hcard_lt ρ' rfl).trans hdot_le

/-! ### Part 2: Cross-Cone Inner Product Bound (`k = 7, α = 59/25` and `k = 5, α = 67/32`) -/

/-- Pure 3-line algebraic lemma: if `0 ≤ a_i ≤ M` and `∑ a_i ≤ S` with `M ≤ S ≤ 2 M`,
    then `∑ a_i^2 ≤ M^2 + (S - M)^2`! -/
lemma sum_sq_le_two_peak {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ι → ℝ} {M S : ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (haM : ∀ i, a i ≤ M) (hM : 0 ≤ M)
    (hsum : ∑ i : ι, a i ≤ S) (hMS : M ≤ S) (hS2M : S ≤ 2 * M) :
    ∑ i : ι, (a i) ^ 2 ≤ M ^ 2 + (S - M) ^ 2 := by
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ a hne
    set m := a i0
    set T := ∑ i : ι, a i
    have hm0 : 0 ≤ m := ha0 i0
    have hmM : m ≤ M := haM i0
    have hT_ge_m : m ≤ T :=
      Finset.single_le_sum (f := a) (fun i _ => ha0 i) (Finset.mem_univ i0)
    have hT_le_S : T ≤ S := hsum
    have hrest_sum : ∑ i ∈ Finset.univ.erase i0, a i = T - m := by
      have := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i0)
      linarith
    have hrest_sq_le_m : ∑ i ∈ Finset.univ.erase i0, (a i) ^ 2 ≤ m * (T - m) := by
      calc ∑ i ∈ Finset.univ.erase i0, (a i) ^ 2
          ≤ ∑ i ∈ Finset.univ.erase i0, m * a i := by
            refine Finset.sum_le_sum fun i hi => ?_
            have h1 : a i ≤ m := hi0_max i (Finset.mem_univ i)
            nlinarith [ha0 i]
        _ = m * ∑ i ∈ Finset.univ.erase i0, a i := (Finset.mul_sum _ _ _).symm
        _ = m * (T - m) := by rw [hrest_sum]
    have hrest_sq_le_sq : ∑ i ∈ Finset.univ.erase i0, (a i) ^ 2 ≤ (T - m) ^ 2 := by
      rw [← hrest_sum, sq]
      have hnonneg : ∀ i ∈ Finset.univ.erase i0, 0 ≤ a i := fun i _ => ha0 i
      calc ∑ i ∈ Finset.univ.erase i0, (a i) ^ 2
          ≤ ∑ i ∈ Finset.univ.erase i0, a i * (∑ j ∈ Finset.univ.erase i0, a j) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hle : a i ≤ ∑ j ∈ Finset.univ.erase i0, a j :=
              Finset.single_le_sum hnonneg hi
            nlinarith [ha0 i]
        _ = (∑ i ∈ Finset.univ.erase i0, a i) * (∑ j ∈ Finset.univ.erase i0, a j) :=
            (Finset.sum_mul _ _ _).symm
    have htot_eq : ∑ i : ι, (a i) ^ 2 = m ^ 2 + ∑ i ∈ Finset.univ.erase i0, (a i) ^ 2 := by
      exact (Finset.add_sum_erase Finset.univ (fun i => (a i) ^ 2) (Finset.mem_univ i0)).symm
    -- Now compare against `M^2 + (S - M)^2`!
    by_cases hT_le_M : T ≤ M
    · have h1 : ∑ i : ι, (a i) ^ 2 ≤ T ^ 2 := by
        calc ∑ i : ι, (a i) ^ 2 = m ^ 2 + ∑ i ∈ Finset.univ.erase i0, (a i) ^ 2 := htot_eq
          _ ≤ m ^ 2 + m * (T - m) := by linarith
          _ = m * T := by ring
          _ ≤ T * T := mul_le_mul_of_nonneg_right hT_ge_m (by linarith)
          _ = T ^ 2 := by ring
      nlinarith [sq_nonneg (S - M)]
    · push Not at hT_le_M
      -- M < T ≤ S ≤ 2 M: first bound by `M^2 + (T - M)^2 ≤ M^2 + (S - M)^2`!
      have hTS : M ^ 2 + (T - M) ^ 2 ≤ M ^ 2 + (S - M) ^ 2 := by nlinarith
      by_cases hm_big : T / 2 ≤ m
      · -- `m^2 + (T - m)^2 ≤ M^2 + (T - M)^2` since `T - M ≤ T/2 ≤ m ≤ M`!
        have hstep : m ^ 2 + (T - m) ^ 2 ≤ M ^ 2 + (T - M) ^ 2 := by
          have hfact : (M ^ 2 + (T - M) ^ 2) - (m ^ 2 + (T - m) ^ 2) = 2 * (M - m) * (m - (T - M)) := by ring
          nlinarith
        linarith
      · -- `m < T/2`: `m^2 + m*(T - m) = m * T ≤ T^2 / 2 ≤ M^2 + (T - M)^2`!
        push Not at hm_big
        have hstep : m * T ≤ M ^ 2 + (T - M) ^ 2 := by
          have h1 : m * T ≤ T ^ 2 / 2 := by nlinarith
          have h2 : (M ^ 2 + (T - M) ^ 2) - T ^ 2 / 2 = (T - 2 * M) ^ 2 / 2 := by ring
          nlinarith [sq_nonneg (T - 2 * M)]
        linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    positivity

/-- If `u, v ∈ ℝ^k` satisfy `normSq u ≤ κ * (u j)^2`, `normSq v ≤ κ * (v j)^2`,
    and `0 ≤ u j * v j`, then `(2/κ - 1) √(normSq u) √(normSq v) ≤ dot u v`. -/
lemma cap_angle_to_dot {k : ℕ} {κ : ℝ} (hκ : 1 ≤ κ) (j : Fin k) (u v : Fin k → ℝ)
    (hu : normSq u ≤ κ * (u j) ^ 2) (hv : normSq v ≤ κ * (v j) ^ 2)
    (huv_sgn : 0 ≤ u j * v j) :
    (2 / κ - 1) * Real.sqrt (normSq u) * Real.sqrt (normSq v) ≤ dot u v := by
  have hκ_pos : 0 < κ := by linarith
  -- Split off coordinate `j` using `u_rest i = if i = j then 0 else u i`:
  let ur : Fin k → ℝ := fun i => if i = j then 0 else u i
  let vr : Fin k → ℝ := fun i => if i = j then 0 else v i
  have hdot_split : dot u v = u j * v j + dot ur vr := by
    simp only [dot, ur, vr]
    rw [← Finset.add_sum_erase Finset.univ (fun i => u i * v i) (Finset.mem_univ j)]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ (fun i => (if i = j then 0 else u i) * (if i = j then 0 else v i))
      (Finset.mem_univ j)]
    simp only [↓reduceIte, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    simp [hij]
  have hnu_split : normSq u = (u j) ^ 2 + normSq ur := by
    simpa [dot_self] using (by
      simp only [normSq, ur, sq]
      rw [← Finset.add_sum_erase Finset.univ (fun i => u i * u i) (Finset.mem_univ j)]
      congr 1
      rw [← Finset.add_sum_erase Finset.univ (fun i => (if i = j then 0 else u i) * (if i = j then 0 else u i))
        (Finset.mem_univ j)]
      simp only [↓reduceIte, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1])
  have hnv_split : normSq v = (v j) ^ 2 + normSq vr := by
    simp only [normSq, vr, sq]
    rw [← Finset.add_sum_erase Finset.univ (fun i => v i * v i) (Finset.mem_univ j)]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ (fun i => (if i = j then 0 else v i) * (if i = j then 0 else v i))
      (Finset.mem_univ j)]
    simp only [↓reduceIte, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
  have hprod_j : Real.sqrt (normSq u) * Real.sqrt (normSq v) / κ ≤ u j * v j := by
    have hsq : (Real.sqrt (normSq u) * Real.sqrt (normSq v) / κ) ^ 2 ≤ (u j * v j) ^ 2 := by
      have h1 : (Real.sqrt (normSq u)) ^ 2 = normSq u := Real.sq_sqrt (normSq_nonneg u)
      have h2 : (Real.sqrt (normSq v)) ^ 2 = normSq v := Real.sq_sqrt (normSq_nonneg v)
      have hmul : normSq u * normSq v ≤ (κ * (u j) ^ 2) * (κ * (v j) ^ 2) :=
        mul_le_mul hu hv (normSq_nonneg v) (by positivity)
      rw [div_pow, mul_pow, h1, h2]
      rw [div_le_iff₀ (sq_pos_of_pos hκ_pos)]
      nlinarith
    have hnonneg : 0 ≤ Real.sqrt (normSq u) * Real.sqrt (normSq v) / κ := by positivity
    nlinarith
  have hnur : normSq ur ≤ (1 - 1 / κ) * normSq u := by
    have h1 : normSq u / κ ≤ (u j) ^ 2 := (div_le_iff₀ hκ_pos).mpr (by linarith)
    have h2 : (1 - 1 / κ) * normSq u = normSq u - normSq u / κ := by ring
    linarith
  have hnvr : normSq vr ≤ (1 - 1 / κ) * normSq v := by
    have h1 : normSq v / κ ≤ (v j) ^ 2 := (div_le_iff₀ hκ_pos).mpr (by linarith)
    have h2 : (1 - 1 / κ) * normSq v = normSq v - normSq v / κ := by ring
    linarith
  have hcs_r : -dot ur vr ≤ (1 - 1 / κ) * Real.sqrt (normSq u) * Real.sqrt (normSq v) := by
    have h1κ : 0 ≤ 1 - 1 / κ := by
      have : 1 / κ ≤ 1 := (div_le_one hκ_pos).mpr hκ
      linarith
    have hcs := cauchy_schwarz ur vr
    have hmul : normSq ur * normSq vr ≤ ((1 - 1 / κ) * normSq u) * ((1 - 1 / κ) * normSq v) :=
      mul_le_mul hnur hnvr (normSq_nonneg vr) (mul_nonneg h1κ (normSq_nonneg u))
    have hsq : (-dot ur vr) ^ 2 ≤ ((1 - 1 / κ) * Real.sqrt (normSq u) * Real.sqrt (normSq v)) ^ 2 := by
      have hu2 := Real.sq_sqrt (normSq_nonneg u)
      have hv2 := Real.sq_sqrt (normSq_nonneg v)
      calc (-dot ur vr) ^ 2 = (dot ur vr) ^ 2 := by ring
        _ ≤ normSq ur * normSq vr := hcs
        _ ≤ ((1 - 1 / κ) * normSq u) * ((1 - 1 / κ) * normSq v) := hmul
        _ = ((1 - 1 / κ) * Real.sqrt (normSq u) * Real.sqrt (normSq v)) ^ 2 := by
            rw [mul_pow, mul_pow, hu2, hv2]; ring
    have hR : 0 ≤ (1 - 1 / κ) * Real.sqrt (normSq u) * Real.sqrt (normSq v) := by positivity
    nlinarith
  have hcomb : (2 / κ - 1) * Real.sqrt (normSq u) * Real.sqrt (normSq v) =
      Real.sqrt (normSq u) * Real.sqrt (normSq v) / κ -
      (1 - 1 / κ) * Real.sqrt (normSq u) * Real.sqrt (normSq v) := by ring
  linarith

/-- Shared cross-cone reduction: any `u ∈ cross j b` in `W_k(α)` (`α > 0`) satisfies:
    1) `0 ≤ sgn * u j` and `∀ i, |u i| ≤ sgn * u j`,
    2) Letting `a i = |u i|` sorted decreasing (`a ∘ σ`), `a (σ 0) = sgn * u j`, and
       EITHER `∑_{i ≠ 0} a (σ i) ≤ (α - 1) * a (σ 0)`
       OR     `∑_{i ≠ 0, i ≠ last} a (σ i) - a (σ last) ≤ (α - 1) * a (σ 0)`! -/
lemma cross_cone_abs_ineq {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα : 0 < α)
    (j : Fin k) (b : Bool) (u : Fin k → ℝ)
    (hu : inCone k α (ConeIdx.cross j b) u) :
    let u0 : ℝ := if b then -u j else u j
    0 ≤ u0 ∧ (∀ i : Fin k, |u i| ≤ u0) ∧
    (∃ (σ : Equiv.Perm (Fin k)),
      |u (σ ⟨0, by omega⟩)| = u0 ∧
      Antitone (fun i => |u (σ i)|) ∧
      ((∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, |u (σ i)|) ≤ (α - 1) * u0 ∨
       (∑ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨k - 1, by omega⟩, |u (σ i)|) -
         |u (σ ⟨k - 1, by omega⟩)| ≤ (α - 1) * u0)) := by
  intro u0
  have hdot_cross : ∀ (l : Fin k) (c : Bool),
      dot (genVec k α (ConeIdx.cross l c)) u = α * (if c then -u l else u l) := by
    intro l c
    simp only [dot, genVec]
    have h1 : ∀ i : Fin k, (if i = l then (if c then -α else α) else 0) * u i =
        if i = l then α * (if c then -u l else u l) else 0 := by
      intro i; split_ifs with hi hc <;> subst_vars <;> ring
    simp_rw [h1]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  have hself : dot (genVec k α (ConeIdx.cross j b)) u = α * u0 := hdot_cross j b
  have hall_le : ∀ i : Fin k, |u i| ≤ u0 := by
    intro i
    have hpos := hu (ConeIdx.cross i false); rw [hself, hdot_cross] at hpos; simp only [Bool.false_eq_true, ↓reduceIte] at hpos
    have hneg := hu (ConeIdx.cross i true); rw [hself, hdot_cross] at hneg; simp only [↓reduceIte] at hneg
    rw [abs_le]; constructor <;> nlinarith
  have hu0_nonneg : 0 ≤ u0 := (abs_nonneg (u j)).trans (hall_le j)
  refine ⟨hu0_nonneg, hall_le, ?_⟩
  obtain ⟨σ, hσ_anti⟩ := exists_antitone_perm (fun i => |u i|)
  have h0_eq : |u (σ ⟨0, by omega⟩)| = u0 := by
    apply le_antisymm (hall_le (σ ⟨0, by omega⟩))
    have h1 : |u j| ≤ |u (σ ⟨0, by omega⟩)| := by
      have hle : (⟨0, by omega⟩ : Fin k) ≤ σ.symm j := Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
      have := hσ_anti hle
      simpa [Function.comp_apply] using this
    have hj_abs : u0 = |u j| := by
      have hnonneg := hu0_nonneg
      simp only [u0] at hnonneg ⊢
      split_ifs at hnonneg ⊢ with hb
      · rw [abs_of_nonpos (by linarith)]
      · rw [abs_of_nonneg (by linarith)]
    linarith
  refine ⟨σ, h0_eq, hσ_anti, ?_⟩
  -- Define natural sign vector matching `u`: `s_nat i = decide (u i < 0)`
  let s_nat : Fin k → Bool := fun i => decide (u i < 0)
  have hsign_val : ∀ i : Fin k, (if s_nat i then (-1 : ℝ) else 1) * u i = |u i| := by
    intro i; simp only [s_nat, decide_eq_true_eq]
    split_ifs with h
    · rw [abs_of_neg h]; ring
    · rw [abs_of_nonneg (not_lt.mp h)]; ring
  by_cases hpar : (Finset.univ.filter (fun i => s_nat i = true)).card % 2 = 0
  · left
    have hc := hu (ConeIdx.cube ⟨s_nat, hpar⟩)
    rw [hself] at hc
    have hdot_s : dot (genVec k α (ConeIdx.cube ⟨s_nat, hpar⟩)) u = ∑ i : Fin k, |u (σ i)| := by
      simp only [dot, genVec, hsign_val]
      exact (sum_comp_perm σ (fun i => |u i|)).symm
    rw [hdot_s] at hc
    have hsplit := Finset.add_sum_erase Finset.univ (fun i => |u (σ i)|) (Finset.mem_univ (⟨0, by omega⟩ : Fin k))
    linarith
  · right
    -- Flip the sign at the smallest coordinate `last_i = σ (k - 1)` to make parity even!
    let last_idx : Fin k := ⟨k - 1, by omega⟩
    let i_last : Fin k := σ last_idx
    let s_flip : Fin k → Bool := fun i => if i = i_last then !s_nat i else s_nat i
    have hpar_flip : (Finset.univ.filter (fun i => s_flip i = true)).card % 2 = 0 := by
      let S := Finset.univ.filter (fun i => s_nat i = true)
      let S' := Finset.univ.filter (fun i => s_flip i = true)
      have hpar' : S.card % 2 ≠ 0 := hpar
      change S'.card % 2 = 0
      by_cases hmem : i_last ∈ S
      · have hfa : s_nat i_last = true := (Finset.mem_filter.mp hmem).2
        have hS' : S' = S.erase i_last := by
          ext i; simp only [S', S, s_flip, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases hi : i = i_last
          · subst i; simp [hfa]
          · simp [hi]
        rw [hS', Finset.card_erase_of_mem hmem]
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i_last, hmem⟩
        omega
      · have hfa : s_nat i_last = false := by
          have hnot : ¬s_nat i_last = true := fun h => hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ i_last, h⟩)
          exact Bool.eq_false_iff.mpr hnot
        have hS' : S' = insert i_last S := by
          ext i; simp only [S', S, s_flip, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hi : i = i_last
          · subst i; simp [hfa]
          · simp [hi]
        rw [hS', Finset.card_insert_of_notMem hmem]
        omega
    have hc := hu (ConeIdx.cube ⟨s_flip, hpar_flip⟩)
    rw [hself] at hc
    have hdot_flip : dot (genVec k α (ConeIdx.cube ⟨s_flip, hpar_flip⟩)) u =
        (∑ i ∈ Finset.univ.erase last_idx, |u (σ i)|) - |u (σ last_idx)| := by
      have h1 : dot (genVec k α (ConeIdx.cube ⟨s_flip, hpar_flip⟩)) u =
          ∑ i : Fin k, (if s_flip (σ i) then (-1 : ℝ) else 1) * u (σ i) := by
        simp only [dot, genVec]
        exact (Equiv.sum_comp σ (fun l => (if s_flip l then (-1 : ℝ) else 1) * u l)).symm
      rw [h1, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last_idx)]
      have hterm_last : (if s_flip (σ last_idx) then (-1 : ℝ) else 1) * u (σ last_idx) = -|u (σ last_idx)| := by
        simp only [s_flip, i_last, ↓reduceIte, s_nat]
        by_cases hneg : u (σ last_idx) < 0
        · simp [hneg, abs_of_neg hneg]
        · simp [hneg, abs_of_nonneg (not_lt.mp hneg)]
      have hrest : ∑ i ∈ Finset.univ.erase last_idx, (if s_flip (σ i) then (-1 : ℝ) else 1) * u (σ i) =
          ∑ i ∈ Finset.univ.erase last_idx, |u (σ i)| := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : σ i ≠ i_last := fun h => (Finset.mem_erase.mp hi).1 (σ.injective h)
        simp only [s_flip, hne, ↓reduceIte, hsign_val]
      rw [hterm_last, hrest]; ring
    rw [hdot_flip] at hc
    have h0_mem : (⟨0, by omega⟩ : Fin k) ∈ Finset.univ.erase last_idx := by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, last_idx, ne_eq, Fin.ext_iff]
      omega
    have hsplit := Finset.add_sum_erase (Finset.univ.erase last_idx) (fun i => |u (σ i)|) h0_mem
    have hcomm_erase : (Finset.univ.erase last_idx).erase ⟨0, by omega⟩ =
        (Finset.univ.erase ⟨0, by omega⟩).erase last_idx := by ext i; simp [and_comm]
    rw [hcomm_erase] at hsplit
    linarith

/-- **Cross-Cone Norm Bound for `k = 7, α = 59/25`**:
    `normSq u ≤ (1331/625) * (u j)^2` for every `u ∈ cross j b`. -/
lemma cross_normSq_le_7 (j : Fin 7) (b : Bool) (u : Fin 7 → ℝ)
    (hu : inCone 7 (59 / 25) (ConeIdx.cross j b) u) :
    normSq u ≤ (1331 / 625 : ℝ) * (u j) ^ 2 := by
  obtain ⟨hu0, hall, σ, h0_eq, hσ_anti, hcases⟩ := cross_cone_abs_ineq (by omega) (by norm_num) j b u hu
  change |u (σ (0 : Fin 7))| = (if b then -u j else u j) at h0_eq
  set u0 : ℝ := if b then -u j else u j
  have hu0_sq : u0 ^ 2 = (u j) ^ 2 := by simp only [u0]; split_ifs <;> ring
  rw [← hu0_sq]
  have hns : normSq u = u0 ^ 2 + ∑ i ∈ Finset.univ.erase (0 : Fin 7), |u (σ i)| ^ 2 := by
    rw [← normSq_comp_perm σ u]
    simp only [normSq, Function.comp_apply]
    rw [← Finset.add_sum_erase Finset.univ (fun i => (u (σ i)) ^ 2) (Finset.mem_univ (0 : Fin 7))]
    have h0sq : (u (σ 0)) ^ 2 = u0 ^ 2 := by rw [← sq_abs, h0_eq]
    rw [h0sq]; congr 1
    refine Finset.sum_congr rfl fun i _ => (sq_abs _).symm
  rw [hns]
  rcases hcases with heven | hodd
  · -- Even case: ∑_{i ≠ 0} a_i ≤ (34/25) u0, 0 ≤ a_i ≤ u0
    let S0 : Finset (Fin 7) := Finset.univ.erase 0
    have heven' : ∑ i ∈ S0, |u (σ i)| ≤ (34 / 25 : ℝ) * u0 := by
      have : (59 / 25 : ℝ) - 1 = 34 / 25 := by norm_num
      change ∑ i ∈ S0, |u (σ i)| ≤ ((59 / 25 : ℝ) - 1) * u0 at heven
      linarith
    have hsum_le : ∑ i : S0, |u (σ i.1)| ≤ (34 / 25 : ℝ) * u0 := by
      rwa [Finset.sum_coe_sort S0 (fun i => |u (σ i)|)]
    have hsq := sum_sq_le_two_peak (a := fun i : S0 => |u (σ i.1)|) (M := u0) (S := (34 / 25 : ℝ) * u0)
      (fun _ => abs_nonneg _) (fun i => hall (σ i.1)) hu0 hsum_le (by linarith) (by linarith)
    have heq_sum : ∑ i ∈ Finset.univ.erase (0 : Fin 7), |u (σ i)| ^ 2 = ∑ i : S0, |u (σ i.1)| ^ 2 :=
      (Finset.sum_coe_sort S0 (fun i => |u (σ i)| ^ 2)).symm
    rw [heq_sum]; nlinarith
  · -- Odd case: shift `b_i = a_i - t` where `t = a 6`!
    set t : ℝ := |u (σ 6)|
    have ht0 : 0 ≤ t := abs_nonneg _
    let Mid : Finset (Fin 7) := (Finset.univ.erase (0 : Fin 7)).erase 6
    have hMid_card : Mid.card = 5 := by decide
    have hge_t : ∀ i ∈ Mid, t ≤ |u (σ i)| := fun i _ =>
      hσ_anti (show i ≤ (6 : Fin 7) from Fin.le_last i)
    have hle_u0 : ∀ i ∈ Mid, |u (σ i)| ≤ u0 := fun i _ => hall (σ i)
    have hsum_Mid : ∑ i ∈ Mid, |u (σ i)| ≤ (34 / 25 : ℝ) * u0 + t := by
      change (∑ i ∈ Mid, |u (σ i)|) - t ≤ ((59 / 25 : ℝ) - 1) * u0 at hodd
      linarith
    have ht_le : 4 * t ≤ (34 / 25 : ℝ) * u0 := by
      have h1 : 5 * t ≤ ∑ i ∈ Mid, |u (σ i)| := by
        calc 5 * t = ∑ _i ∈ Mid, t := by rw [Finset.sum_const, hMid_card, nsmul_eq_mul]; norm_num
          _ ≤ ∑ i ∈ Mid, |u (σ i)| := Finset.sum_le_sum hge_t
      linarith
    have ht_le_u0 : t ≤ u0 := hall (σ 6)
    set B : ℝ := ∑ i ∈ Mid, (|u (σ i)| - t)
    have hB_eq : B = (∑ i ∈ Mid, |u (σ i)|) - 5 * t := by
      simp only [B, Finset.sum_sub_distrib, Finset.sum_const, hMid_card, nsmul_eq_mul]; norm_num
    have hB_le : B ≤ (34 / 25 : ℝ) * u0 - 4 * t := by linarith
    have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun i hi => sub_nonneg.mpr (hge_t i hi)
    have hsplit6 : ∑ i ∈ Finset.univ.erase (0 : Fin 7), |u (σ i)| ^ 2 =
        t ^ 2 + ∑ i ∈ Mid, |u (σ i)| ^ 2 := by
      have h6mem : (6 : Fin 7) ∈ Finset.univ.erase (0 : Fin 7) := by decide
      exact (Finset.add_sum_erase _ (fun i => |u (σ i)| ^ 2) h6mem).symm
    have hexp_Mid : ∑ i ∈ Mid, |u (σ i)| ^ 2 = (∑ i ∈ Mid, (|u (σ i)| - t) ^ 2) + 2 * t * B + 5 * t ^ 2 := by
      have h1 : ∀ i ∈ Mid, |u (σ i)| ^ 2 = (|u (σ i)| - t) ^ 2 + 2 * t * (|u (σ i)| - t) + t ^ 2 := by
        intro i _; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, Finset.sum_const, hMid_card, nsmul_eq_mul]
      simp only [B]; ring
    rw [hsplit6, hexp_Mid]
    by_cases hB_small : (34 / 25 : ℝ) * u0 - 4 * t ≤ u0 - t
    · -- Here `t ≥ (3/25) u0` and `B ≤ u0 - t`: `∑ (a_i - t)^2 ≤ B^2`!
      have hsq_B : ∑ i ∈ Mid, (|u (σ i)| - t) ^ 2 ≤ B ^ 2 := by
        rw [sq]
        calc ∑ i ∈ Mid, (|u (σ i)| - t) ^ 2
            ≤ ∑ i ∈ Mid, (|u (σ i)| - t) * B := by
              refine Finset.sum_le_sum fun i hi => ?_
              have h1 : |u (σ i)| - t ≤ B :=
                Finset.single_le_sum (fun l hl => sub_nonneg.mpr (hge_t l hl)) hi
              nlinarith [sub_nonneg.mpr (hge_t i hi)]
          _ = B * B := (Finset.sum_mul _ _ _).symm
      -- `B^2 + 2 t B + 6 t^2 ≤ (34/25 u0 - 4 t)^2 + 2 t (34/25 u0 - 4 t) + 6 t^2 ≤ (706/625) u0^2`
      -- on `3/25 u0 ≤ t ≤ 17/50 u0`!
      have hquad : B ^ 2 + 2 * t * B ≤ ((34 / 25 : ℝ) * u0 - 4 * t) ^ 2 + 2 * t * ((34 / 25 : ℝ) * u0 - 4 * t) := by
        nlinarith
      -- Check: `(706/625) u0^2 - [(34/25 u0 - 4 t)^2 + 2 t (34/25 u0 - 4 t) + 6 t^2]`
      -- = `-450/625 u0^2 + 204/25 u0 t - 14 t^2`, concave in `t`, positive at both endpoints `3/25 u0` and `17/50 u0`!
      have hpoly : ((34 / 25 : ℝ) * u0 - 4 * t) ^ 2 + 2 * t * ((34 / 25 : ℝ) * u0 - 4 * t) + 6 * t ^ 2 ≤
          (706 / 625 : ℝ) * u0 ^ 2 := by
        have h1 : 0 ≤ (t - (3 / 25 : ℝ) * u0) := by linarith
        have h2 : 0 ≤ ((17 / 50 : ℝ) * u0 - t) := by linarith
        nlinarith [mul_nonneg h1 h2, sq_nonneg u0]
      nlinarith
    · -- Here `t < (3/25) u0`, so `u0 - t < (34/25) u0 - 4 t ≤ 2 (u0 - t)`: apply `sum_sq_le_two_peak`!
      push Not at hB_small
      have hsum_coe : ∑ i : Mid, (|u (σ i.1)| - t) ≤ (34 / 25 : ℝ) * u0 - 4 * t := by
        rwa [Finset.sum_coe_sort Mid (fun i => |u (σ i)| - t)]
      have hsq_2 := sum_sq_le_two_peak (a := fun i : Mid => |u (σ i.1)| - t)
        (M := u0 - t) (S := (34 / 25 : ℝ) * u0 - 4 * t)
        (fun i => sub_nonneg.mpr (hge_t i.1 i.2))
        (fun i => by linarith [hle_u0 i.1 i.2])
        (by linarith) hsum_coe (le_of_lt hB_small) (by linarith)
      have heq_m : ∑ i ∈ Mid, (|u (σ i)| - t) ^ 2 = ∑ i : Mid, (|u (σ i.1)| - t) ^ 2 :=
        (Finset.sum_coe_sort Mid (fun i => (|u (σ i)| - t) ^ 2)).symm
      rw [heq_m]
      -- `(u0 - t)^2 + (9/25 u0 - 3 t)^2 + 2 t (34/25 u0 - 4 t) + 6 t^2 = (706/625) u0^2 - t * (36/25 u0 - 8 t)`!
      have h2tB : 2 * t * B ≤ 2 * t * ((34 / 25 : ℝ) * u0 - 4 * t) := by nlinarith
      have hrem : 0 ≤ t * ((36 / 25 : ℝ) * u0 - 8 * t) := by
        exact mul_nonneg ht0 (by linarith)
      nlinarith

/-- **Cross-Cone Norm Bound for `k = 5, α = 67/32`**:
    `normSq u ≤ (2249/1024) * (u j)^2` for every `u ∈ cross j b`. -/
lemma cross_normSq_le_5 (j : Fin 5) (b : Bool) (u : Fin 5 → ℝ)
    (hu : inCone 5 (67 / 32) (ConeIdx.cross j b) u) :
    normSq u ≤ (2249 / 1024 : ℝ) * (u j) ^ 2 := by
  obtain ⟨hu0, hall, σ, h0_eq, hσ_anti, hcases⟩ := cross_cone_abs_ineq (by omega) (by norm_num) j b u hu
  change |u (σ (0 : Fin 5))| = (if b then -u j else u j) at h0_eq
  set u0 : ℝ := if b then -u j else u j
  have hu0_sq : u0 ^ 2 = (u j) ^ 2 := by simp only [u0]; split_ifs <;> ring
  rw [← hu0_sq]
  have hns : normSq u = u0 ^ 2 + ∑ i ∈ Finset.univ.erase (0 : Fin 5), |u (σ i)| ^ 2 := by
    rw [← normSq_comp_perm σ u]
    simp only [normSq, Function.comp_apply]
    rw [← Finset.add_sum_erase Finset.univ (fun i => (u (σ i)) ^ 2) (Finset.mem_univ (0 : Fin 5))]
    have h0sq : (u (σ 0)) ^ 2 = u0 ^ 2 := by rw [← sq_abs, h0_eq]
    rw [h0sq]; congr 1
    refine Finset.sum_congr rfl fun i _ => (sq_abs _).symm
  rw [hns]
  rcases hcases with heven | hodd
  · let S0 : Finset (Fin 5) := Finset.univ.erase 0
    have heven' : ∑ i ∈ S0, |u (σ i)| ≤ (35 / 32 : ℝ) * u0 := by
      change ∑ i ∈ S0, |u (σ i)| ≤ ((67 / 32 : ℝ) - 1) * u0 at heven
      linarith
    have hsum_le : ∑ i : S0, |u (σ i.1)| ≤ (35 / 32 : ℝ) * u0 := by
      rwa [Finset.sum_coe_sort S0 (fun i => |u (σ i)|)]
    have hsq := sum_sq_le_two_peak (a := fun i : S0 => |u (σ i.1)|) (M := u0) (S := (35 / 32 : ℝ) * u0)
      (fun _ => abs_nonneg _) (fun i => hall (σ i.1)) hu0 hsum_le (by linarith) (by linarith)
    have heq_sum : ∑ i ∈ Finset.univ.erase (0 : Fin 5), |u (σ i)| ^ 2 = ∑ i : S0, |u (σ i.1)| ^ 2 :=
      (Finset.sum_coe_sort S0 (fun i => |u (σ i)| ^ 2)).symm
    rw [heq_sum]; nlinarith
  · set t : ℝ := |u (σ 4)|
    have ht0 : 0 ≤ t := abs_nonneg _
    let Mid : Finset (Fin 5) := (Finset.univ.erase (0 : Fin 5)).erase 4
    have hMid_card : Mid.card = 3 := by decide
    have hge_t : ∀ i ∈ Mid, t ≤ |u (σ i)| := fun i _ =>
      hσ_anti (show i ≤ (4 : Fin 5) from Fin.le_last i)
    have hle_u0 : ∀ i ∈ Mid, |u (σ i)| ≤ u0 := fun i _ => hall (σ i)
    have hsum_Mid : ∑ i ∈ Mid, |u (σ i)| ≤ (35 / 32 : ℝ) * u0 + t := by
      change (∑ i ∈ Mid, |u (σ i)|) - t ≤ ((67 / 32 : ℝ) - 1) * u0 at hodd
      linarith
    have ht_le : 2 * t ≤ (35 / 32 : ℝ) * u0 := by
      have h1 : 3 * t ≤ ∑ i ∈ Mid, |u (σ i)| := by
        calc 3 * t = ∑ _i ∈ Mid, t := by rw [Finset.sum_const, hMid_card, nsmul_eq_mul]; norm_num
          _ ≤ ∑ i ∈ Mid, |u (σ i)| := Finset.sum_le_sum hge_t
      linarith
    have ht_le_u0 : t ≤ u0 := hall (σ 4)
    set B : ℝ := ∑ i ∈ Mid, (|u (σ i)| - t)
    have hB_eq : B = (∑ i ∈ Mid, |u (σ i)|) - 3 * t := by
      simp only [B, Finset.sum_sub_distrib, Finset.sum_const, hMid_card, nsmul_eq_mul]; norm_num
    have hB_le : B ≤ (35 / 32 : ℝ) * u0 - 2 * t := by linarith
    have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun i hi => sub_nonneg.mpr (hge_t i hi)
    have hsplit4 : ∑ i ∈ Finset.univ.erase (0 : Fin 5), |u (σ i)| ^ 2 =
        t ^ 2 + ∑ i ∈ Mid, |u (σ i)| ^ 2 := by
      have h4mem : (4 : Fin 5) ∈ Finset.univ.erase (0 : Fin 5) := by decide
      exact (Finset.add_sum_erase _ (fun i => |u (σ i)| ^ 2) h4mem).symm
    have hexp_Mid : ∑ i ∈ Mid, |u (σ i)| ^ 2 = (∑ i ∈ Mid, (|u (σ i)| - t) ^ 2) + 2 * t * B + 3 * t ^ 2 := by
      have h1 : ∀ i ∈ Mid, |u (σ i)| ^ 2 = (|u (σ i)| - t) ^ 2 + 2 * t * (|u (σ i)| - t) + t ^ 2 := by
        intro i _; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, Finset.sum_const, hMid_card, nsmul_eq_mul]
      simp only [B]; ring
    rw [hsplit4, hexp_Mid]
    by_cases hB_small : (35 / 32 : ℝ) * u0 - 2 * t ≤ u0 - t
    · have hsq_B : ∑ i ∈ Mid, (|u (σ i)| - t) ^ 2 ≤ B ^ 2 := by
        rw [sq]
        calc ∑ i ∈ Mid, (|u (σ i)| - t) ^ 2
            ≤ ∑ i ∈ Mid, (|u (σ i)| - t) * B := by
              refine Finset.sum_le_sum fun i hi => ?_
              have h1 : |u (σ i)| - t ≤ B :=
                Finset.single_le_sum (fun l hl => sub_nonneg.mpr (hge_t l hl)) hi
              nlinarith [sub_nonneg.mpr (hge_t i hi)]
          _ = B * B := (Finset.sum_mul _ _ _).symm
      have hquad : B ^ 2 + 2 * t * B ≤ ((35 / 32 : ℝ) * u0 - 2 * t) ^ 2 + 2 * t * ((35 / 32 : ℝ) * u0 - 2 * t) := by
        nlinarith
      -- Check: `(1225/1024) u0^2 - [(35/32 u0 - 2 t)^2 + 2 t (35/32 u0 - 2 t) + 4 t^2]`
      -- = `t * ((35/16) u0 - 4 t) = 4 * t * ((35/64) u0 - t) ≥ 0`! (EXACT FACTORIZATION!!)
      have hpoly : ((35 / 32 : ℝ) * u0 - 2 * t) ^ 2 + 2 * t * ((35 / 32 : ℝ) * u0 - 2 * t) + 4 * t ^ 2 ≤
          (1225 / 1024 : ℝ) * u0 ^ 2 := by
        have hrem : 0 ≤ 4 * t * ((35 / 64 : ℝ) * u0 - t) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith
      nlinarith
    · push Not at hB_small
      have hsum_coe : ∑ i : Mid, (|u (σ i.1)| - t) ≤ (35 / 32 : ℝ) * u0 - 2 * t := by
        rwa [Finset.sum_coe_sort Mid (fun i => |u (σ i)| - t)]
      have hsq_2 := sum_sq_le_two_peak (a := fun i : Mid => |u (σ i.1)| - t)
        (M := u0 - t) (S := (35 / 32 : ℝ) * u0 - 2 * t)
        (fun i => sub_nonneg.mpr (hge_t i.1 i.2))
        (fun i => by linarith [hle_u0 i.1 i.2])
        (by linarith) hsum_coe (le_of_lt hB_small) (by linarith)
      have heq_m : ∑ i ∈ Mid, (|u (σ i)| - t) ^ 2 = ∑ i : Mid, (|u (σ i.1)| - t) ^ 2 :=
        (Finset.sum_coe_sort Mid (fun i => (|u (σ i)| - t) ^ 2)).symm
      rw [heq_m]
      -- `(u0 - t)^2 + (3/32 u0 - t)^2 + 2 t (35/32 u0 - 2 t) + 4 t^2 = (1033/1024) u0^2 + 2 t^2`
      -- and `t < (3/32) u0` => `2 t^2 ≤ (18/1024) u0^2` => `≤ (1051/1024) u0^2 < (1225/1024) u0^2`!
      have h2tB : 2 * t * B ≤ 2 * t * ((35 / 32 : ℝ) * u0 - 2 * t) := by nlinarith
      have ht_sq : t ^ 2 ≤ ((3 / 32 : ℝ) * u0) ^ 2 := by nlinarith
      nlinarith

/-! ### Part 3: Halved-Cube Cone Bilinear Certificate (`k = 7` and `k = 5`) -/

/-- Shared halved-cube cone reduction: flipping coordinates by `s` reduces `u ∈ cube s`
    to `u'` satisfying `u' i + u' j ≥ 0` (`i ≠ j`) and `∑ l, u' l ≥ α * |u' j|`. -/
lemma cube_cone_reduced_ineqs {k : ℕ} {α : ℝ} (s : EvenSign k) (u : Fin k → ℝ)
    (hu : inCone k α (ConeIdx.cube s) u) :
    let u' : Fin k → ℝ := fun i => (if s.1 i then (-1 : ℝ) else 1) * u i
    (∀ i j : Fin k, i ≠ j → 0 ≤ u' i + u' j) ∧
    (∀ j : Fin k, α * u' j ≤ ∑ i : Fin k, u' i) ∧
    (∀ j : Fin k, -α * u' j ≤ ∑ i : Fin k, u' i) := by
  intro u'
  have hself : dot (genVec k α (ConeIdx.cube s)) u = ∑ i : Fin k, u' i := by
    simp only [dot, genVec, u']
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    -- Flip signs at `i` and `j`: changes count of `true` by -2, 0, or +2, preserving parity!
    let s2 : Fin k → Bool := fun l => if l = i ∨ l = j then !s.1 l else s.1 l
    have hpar2 : (Finset.univ.filter (fun l => s2 l = true)).card % 2 = 0 := by
      -- Two single-element toggles preserve parity mod 2!
      let toggle : Fin k → (Fin k → Bool) → (Fin k → Bool) :=
        fun a f l => if l = a then !f l else f l
      have htoggle_par : ∀ (a : Fin k) (f : Fin k → Bool),
          (Finset.univ.filter (fun l => toggle a f l = true)).card % 2 =
          ((Finset.univ.filter (fun l => f l = true)).card + 1) % 2 := by
        intro a f
        let S := Finset.univ.filter (fun l => f l = true)
        let S' := Finset.univ.filter (fun l => toggle a f l = true)
        change S'.card % 2 = (S.card + 1) % 2
        by_cases hmem : a ∈ S
        · have hfa : f a = true := (Finset.mem_filter.mp hmem).2
          have hS' : S' = S.erase a := by
            ext l; simp only [S', S, toggle, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
            by_cases hl : l = a
            · subst l; simp [hfa]
            · simp [hl]
          rw [hS', Finset.card_erase_of_mem hmem]
          have hpos : 0 < S.card := Finset.card_pos.mpr ⟨a, hmem⟩
          omega
        · have hfa : f a = false := by
            have hnot : ¬f a = true := fun h => hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)
            exact Bool.eq_false_iff.mpr hnot
          have hS' : S' = insert a S := by
            ext l; simp only [S', S, toggle, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            by_cases hl : l = a
            · subst l; simp [hfa]
            · simp [hl]
          rw [hS', Finset.card_insert_of_notMem hmem]
      have hs2_eq : s2 = toggle j (toggle i s.1) := by
        funext l; simp only [s2, toggle]
        by_cases hli : l = i <;> by_cases hlj : l = j <;> simp_all
      have hfilt : Finset.univ.filter (fun l => s2 l = true) =
          Finset.univ.filter (fun l => toggle j (toggle i s.1) l = true) := by
        congr 1; funext l; rw [hs2_eq]
      have h1 := htoggle_par j (toggle i s.1)
      have h2 := htoggle_par i s.1
      have hs_even := s.2
      rw [hfilt]; omega
    have hc := hu (ConeIdx.cube ⟨s2, hpar2⟩)
    rw [hself] at hc
    have hdiff : dot (genVec k α (ConeIdx.cube s)) u - dot (genVec k α (ConeIdx.cube ⟨s2, hpar2⟩)) u =
        2 * (u' i + u' j) := by
      simp only [dot, genVec, ← Finset.sum_sub_distrib, u', s2]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hj_mem]
      have hrest : ∑ l ∈ (Finset.univ.erase i).erase j,
          ((if s.1 l then (-1 : ℝ) else 1) * u l -
            (if (if l = i ∨ l = j then !s.1 l else s.1 l) then (-1 : ℝ) else 1) * u l) = 0 := by
        refine Finset.sum_eq_zero fun l hl => ?_
        have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
        have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        simp [hli, hlj]
      rw [hrest, add_zero]
      simp only [true_or, or_true, ↓reduceIte]
      cases s.1 i <;> cases s.1 j <;> simp <;> ring
    linarith
  · intro j
    have hc := hu (ConeIdx.cross j (s.1 j))
    rw [hself] at hc
    have hdot_c : dot (genVec k α (ConeIdx.cross j (s.1 j))) u = α * u' j := by
      simp only [dot, genVec, u']
      have h1 : ∀ l : Fin k, (if l = j then (if s.1 j then -α else α) else 0) * u l =
          if l = j then α * ((if s.1 j then (-1 : ℝ) else 1) * u j) else 0 := by
        intro l
        by_cases hlj : l = j
        · subst l; cases s.1 j <;> simp
        · simp [hlj]
      simp_rw [h1]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    linarith
  · intro j
    have hc := hu (ConeIdx.cross j (!s.1 j))
    rw [hself] at hc
    have hdot_c : dot (genVec k α (ConeIdx.cross j (!s.1 j))) u = -α * u' j := by
      simp only [dot, genVec, u']
      have h1 : ∀ l : Fin k, (if l = j then (if !s.1 j then -α else α) else 0) * u l =
          if l = j then -α * ((if s.1 j then (-1 : ℝ) else 1) * u j) else 0 := by
        intro l
        by_cases hlj : l = j
        · subst l; cases s.1 j <;> simp
        · simp [hlj]
      simp_rw [h1]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    linarith

/-! #### Explicit 15-ray integer certificate for `k = 7, α = 59/25` and 9-ray integer certificate for `k = 5, α = 67/32` -/

def vec7 (a0 a1 a2 a3 a4 a5 a6 : ℤ) : Fin 7 → ℤ
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6

def vec5 (a0 a1 a2 a3 a4 : ℤ) : Fin 5 → ℤ
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4

def dotZ : {k : ℕ} → (Fin k → ℤ) → (Fin k → ℤ) → ℤ
  | 0, _, _ => 0
  | k + 1, x, y => dotZ (fun i : Fin k => x i.castSucc) (fun i : Fin k => y i.castSucc) + x (Fin.last k) * y (Fin.last k)

lemma dotZ_eq_sum : ∀ {k : ℕ} (x y : Fin k → ℤ), dotZ x y = ∑ i : Fin k, x i * y i
  | 0, _, _ => by simp [dotZ]
  | k + 1, x, y => by
    simp only [dotZ, Fin.sum_univ_castSucc]
    rw [dotZ_eq_sum]

/-- The 15 exact integer-scaled chamber rays for `k = 7, α = 59/25`. -/
def rays7Z : Fin 15 → Fin 7 → ℤ
  | 0  => vec7 1 1 1 0 0 0 0
  | 1  => vec7 25 17 17 0 0 0 0
  | 2  => vec7 25 25 9 0 0 0 0
  | 3  => vec7 1 1 1 1 0 0 0
  | 4  => vec7 75 34 34 34 0 0 0
  | 5  => vec7 50 50 9 9 0 0 0
  | 6  => vec7 1 1 1 1 1 0 0
  | 7  => vec7 50 17 17 17 17 0 0
  | 8  => vec7 25 25 3 3 3 0 0
  | 9  => vec7 1 1 1 1 1 1 1
  | 10 => vec7 75 17 17 17 17 17 17
  | 11 => vec7 125 125 9 9 9 9 9
  | 12 => vec7 1 1 1 1 1 1 (-1)
  | 13 => vec7 50 17 17 17 17 17 (-17)
  | 14 => vec7 25 25 3 3 3 3 (-3)

def c0_7Z : Fin 7 → ℤ := vec7 77 26 26 26 26 26 (-26)

lemma c0_7Z_norm_le : dotZ c0_7Z c0_7Z ≤ 100 * 100 := by decide
lemma c0_7Z_ray_nonneg : ∀ a : Fin 15, 0 ≤ dotZ c0_7Z (rays7Z a) := by decide
lemma rays7Z_bilinear_225 : ∀ a b : Fin 15,
    0 ≤ (1000 * 100 * 100 : ℤ) * dotZ (rays7Z a) (fun i => rays7Z b i.rev) +
      61 * dotZ c0_7Z (rays7Z a) * dotZ c0_7Z (rays7Z b) := by
  decide

/-- Explicit 5-line algebraic decomposition of any sorted vector `x` in the `k = 7, α = 59/25`
    chamber as a nonnegative linear combination of the 15 integer rays `rays7Z`. -/
lemma decomp_chamber_7 (x : Fin 7 → ℝ)
    (hanti : Antitone x)
    (hpair : 0 ≤ x 5 + x 6)
    (hsum : (59 / 25 : ℝ) * x 0 ≤ ∑ i : Fin 7, x i) :
    ∃ p : Fin 15 → ℝ, (∀ a, 0 ≤ p a) ∧ ∀ i : Fin 7, x i = ∑ a : Fin 15, p a * (rays7Z a i : ℝ) := by
  set a1 := x 0 - x 1
  set a2 := x 1 - x 2
  set l0 := x 2 - x 3
  set l1 := x 3 - x 4
  set l2 := x 4 - x 5
  set l3 := (x 5 + x 6) / 2
  set l4 := (x 5 - x 6) / 2
  have ha1 : 0 ≤ a1 := sub_nonneg.mpr (hanti (by decide))
  have ha2 : 0 ≤ a2 := sub_nonneg.mpr (hanti (by decide))
  have hl0 : 0 ≤ l0 := sub_nonneg.mpr (hanti (by decide))
  have hl1 : 0 ≤ l1 := sub_nonneg.mpr (hanti (by decide))
  have hl2 : 0 ≤ l2 := sub_nonneg.mpr (hanti (by decide))
  have hl3 : 0 ≤ l3 := by simp only [l3]; linarith
  have hl4 : 0 ≤ l4 := by have := hanti (show (5 : Fin 7) ≤ 6 by decide); simp only [l4]; linarith
  set S : ℝ := (16 / 25) * l0 + (41 / 25) * l1 + (66 / 25) * l2 + (116 / 25) * l3 + (66 / 25) * l4 with hS_def
  have hS_nonneg : 0 ≤ S := by positivity
  have hdef_le_S : (34 / 25 : ℝ) * a1 + (9 / 25 : ℝ) * a2 ≤ S := by
    have hsum7 : ∑ i : Fin 7, x i = x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 := by
      simp [Fin.sum_univ_succ]; ring
    rw [hsum7] at hsum
    simp only [S, a1, a2, l0, l1, l2, l3, l4]; linarith
  by_cases hS0 : S = 0
  · refine ⟨fun _ => 0, fun _ => le_rfl, fun i => ?_⟩
    simp only [zero_mul, Finset.sum_const_zero]
    have hl0z : l0 = 0 := by linarith
    have hl1z : l1 = 0 := by linarith
    have hl2z : l2 = 0 := by linarith
    have hl3z : l3 = 0 := by linarith
    have hl4z : l4 = 0 := by linarith
    have ha1z : a1 = 0 := by linarith
    have ha2z : a2 = 0 := by linarith
    have hx6 : x 6 = 0 := by simp only [l3, l4] at hl3z hl4z; linarith
    have hx5 : x 5 = 0 := by simp only [l3, l4] at hl3z hl4z; linarith
    have hx4 : x 4 = 0 := by simp only [l2] at hl2z; linarith
    have hx3 : x 3 = 0 := by simp only [l1] at hl1z; linarith
    have hx2 : x 2 = 0 := by simp only [l0] at hl0z; linarith
    have hx1 : x 1 = 0 := by simp only [a2] at ha2z; linarith
    have hx0 : x 0 = 0 := by simp only [a1] at ha1z; linarith
    fin_cases i
    · exact hx0
    · exact hx1
    · exact hx2
    · exact hx3
    · exact hx4
    · exact hx5
    · exact hx6
  · have hSpos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
    set t1 : ℝ := (34 / 25 : ℝ) * a1 / S
    set t2 : ℝ := (9 / 25 : ℝ) * a2 / S
    set t0 : ℝ := 1 - t1 - t2
    have ht1 : 0 ≤ t1 := by positivity
    have ht2 : 0 ≤ t2 := by positivity
    have ht0 : 0 ≤ t0 := by
      simp only [t0, t1, t2]
      have h1 : ((34 / 25 : ℝ) * a1 + (9 / 25 : ℝ) * a2) / S ≤ 1 := (div_le_one hSpos).mpr hdef_le_S
      have h2 : ((34 / 25 : ℝ) * a1 + (9 / 25 : ℝ) * a2) / S =
          (34 / 25 : ℝ) * a1 / S + (9 / 25 : ℝ) * a2 / S := add_div _ _ _
      linarith
    let p : Fin 15 → ℝ := ![
      l0 * t0, l0 * t1 / 17, l0 * t2 / 9,
      l1 * t0, l1 * t1 / 34, l1 * t2 / 9,
      l2 * t0, l2 * t1 / 17, l2 * t2 / 3,
      l3 * t0, l3 * t1 / 17, l3 * t2 / 9,
      l4 * t0, l4 * t1 / 17, l4 * t2 / 3]
    refine ⟨p, ?_, ?_⟩
    · intro a; fin_cases a <;> dsimp [p] <;> positivity
    · intro i
      have hsum15 : ∀ f : Fin 15 → ℝ, ∑ a : Fin 15, f a =
          f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 := by
        intro f; simp [Fin.sum_univ_succ]; ring
      rw [hsum15]
      have hS_ne : S ≠ 0 := ne_of_gt hSpos
      fin_cases i <;>
        (dsimp [p, rays7Z, vec7]; push_cast; simp only [t0, t1, t2]; field_simp [hS_ne];
         simp only [S, a1, a2, l0, l1, l2, l3, l4]; ring)

/-- The 9 exact integer-scaled chamber rays for `k = 5, α = 67/32`. -/
def rays5Z : Fin 9 → Fin 5 → ℤ
  | 0 => vec5 1 1 1 0 0
  | 1 => vec5 64 35 35 0 0
  | 2 => vec5 32 32 3 0 0
  | 3 => vec5 1 1 1 1 1
  | 4 => vec5 128 35 35 35 35
  | 5 => vec5 32 32 1 1 1
  | 6 => vec5 1 1 1 1 (-1)
  | 7 => vec5 64 35 35 35 (-35)
  | 8 => vec5 32 32 3 3 (-3)

def c0_5Z : Fin 5 → ℤ := vec5 67 37 37 37 (-37)

lemma c0_5Z_norm_le : dotZ c0_5Z c0_5Z ≤ 100 * 100 := by decide
lemma c0_5Z_ray_nonneg : ∀ a : Fin 9, 0 ≤ dotZ c0_5Z (rays5Z a) := by decide
lemma rays5Z_bilinear_81 : ∀ a b : Fin 9,
    0 ≤ (100 * 100 * 100 : ℤ) * dotZ (rays5Z a) (fun i => rays5Z b i.rev) +
      9 * dotZ c0_5Z (rays5Z a) * dotZ c0_5Z (rays5Z b) := by
  decide

lemma decomp_chamber_5 (x : Fin 5 → ℝ)
    (hanti : Antitone x)
    (hpair : 0 ≤ x 3 + x 4)
    (hsum : (67 / 32 : ℝ) * x 0 ≤ ∑ i : Fin 5, x i) :
    ∃ p : Fin 9 → ℝ, (∀ a, 0 ≤ p a) ∧ ∀ i : Fin 5, x i = ∑ a : Fin 9, p a * (rays5Z a i : ℝ) := by
  set a1 := x 0 - x 1
  set a2 := x 1 - x 2
  set l0 := x 2 - x 3
  set l1 := (x 3 + x 4) / 2
  set l2 := (x 3 - x 4) / 2
  have ha1 : 0 ≤ a1 := sub_nonneg.mpr (hanti (by decide))
  have ha2 : 0 ≤ a2 := sub_nonneg.mpr (hanti (by decide))
  have hl0 : 0 ≤ l0 := sub_nonneg.mpr (hanti (by decide))
  have hl1 : 0 ≤ l1 := by simp only [l1]; linarith
  have hl2 : 0 ≤ l2 := by have := hanti (show (3 : Fin 5) ≤ 4 by decide); simp only [l2]; linarith
  set S : ℝ := (29 / 32) * l0 + (93 / 32) * l1 + (29 / 32) * l2 with hS_def
  have hS_nonneg : 0 ≤ S := by positivity
  have hdef_le_S : (35 / 32 : ℝ) * a1 + (3 / 32 : ℝ) * a2 ≤ S := by
    have hsum5 : ∑ i : Fin 5, x i = x 0 + x 1 + x 2 + x 3 + x 4 := by
      simp [Fin.sum_univ_succ]; ring
    rw [hsum5] at hsum
    simp only [S, a1, a2, l0, l1, l2]; linarith
  by_cases hS0 : S = 0
  · refine ⟨fun _ => 0, fun _ => le_rfl, fun i => ?_⟩
    simp only [zero_mul, Finset.sum_const_zero]
    have hl0z : l0 = 0 := by linarith
    have hl1z : l1 = 0 := by linarith
    have hl2z : l2 = 0 := by linarith
    have ha1z : a1 = 0 := by linarith
    have ha2z : a2 = 0 := by linarith
    have hx4 : x 4 = 0 := by simp only [l1, l2] at hl1z hl2z; linarith
    have hx3 : x 3 = 0 := by simp only [l1, l2] at hl1z hl2z; linarith
    have hx2 : x 2 = 0 := by simp only [l0] at hl0z; linarith
    have hx1 : x 1 = 0 := by simp only [a2] at ha2z; linarith
    have hx0 : x 0 = 0 := by simp only [a1] at ha1z; linarith
    fin_cases i
    · exact hx0
    · exact hx1
    · exact hx2
    · exact hx3
    · exact hx4
  · have hSpos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
    set t1 : ℝ := (35 / 32 : ℝ) * a1 / S
    set t2 : ℝ := (3 / 32 : ℝ) * a2 / S
    set t0 : ℝ := 1 - t1 - t2
    have ht1 : 0 ≤ t1 := by positivity
    have ht2 : 0 ≤ t2 := by positivity
    have ht0 : 0 ≤ t0 := by
      simp only [t0, t1, t2]
      have h1 : ((35 / 32 : ℝ) * a1 + (3 / 32 : ℝ) * a2) / S ≤ 1 := (div_le_one hSpos).mpr hdef_le_S
      have h2 : ((35 / 32 : ℝ) * a1 + (3 / 32 : ℝ) * a2) / S =
          (35 / 32 : ℝ) * a1 / S + (3 / 32 : ℝ) * a2 / S := add_div _ _ _
      linarith
    let p : Fin 9 → ℝ := ![
      l0 * t0, l0 * t1 / 35, l0 * t2 / 3,
      l1 * t0, l1 * t1 / 35, l1 * t2,
      l2 * t0, l2 * t1 / 35, l2 * t2 / 3]
    refine ⟨p, ?_, ?_⟩
    · intro a; fin_cases a <;> dsimp [p] <;> positivity
    · intro i
      have hsum9 : ∀ f : Fin 9 → ℝ, ∑ a : Fin 9, f a =
          f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
        intro f; simp [Fin.sum_univ_succ]; ring
      rw [hsum9]
      have hS_ne : S ≠ 0 := ne_of_gt hSpos
      fin_cases i <;>
        (dsimp [p, rays5Z, vec5]; push_cast; simp only [t0, t1, t2]; field_simp [hS_ne];
         simp only [S, a1, a2, l0, l1, l2]; ring)

/-- Master integer bilinear-to-cone lemma: given integer rays, integer `c0` with `‖c0‖^2 ≤ D^2`,
    nonnegative `c0 · r_a`, and nonnegative integer bilinear entries
    `(μ_den * D * D) * (r_a · rev(r_b)) + μ_num * (c0 · r_a) * (c0 · r_b) ≥ 0`,
    any two vectors in the ray cone satisfy `dot x (revVec y) ≥ -(μ_num / μ_den) √(normSq x) √(normSq y)`. -/
lemma bilinear_cone_bound_Z {k N : ℕ} {μ_num μ_den D : ℤ}
    (hμ_num : 0 ≤ μ_num) (hμ_den : 0 < μ_den) (hD : 0 < D)
    (rays : Fin N → Fin k → ℤ) (c0 : Fin k → ℤ)
    (hc0_norm : dotZ c0 c0 ≤ D * D)
    (hc0_pos : ∀ a : Fin N, 0 ≤ dotZ c0 (rays a))
    (hbilin : ∀ a b : Fin N,
      0 ≤ (μ_den * D * D) * dotZ (rays a) (fun i => rays b i.rev) +
        μ_num * dotZ c0 (rays a) * dotZ c0 (rays b))
    (x y : Fin k → ℝ)
    (p q : Fin N → ℝ) (hp : ∀ a, 0 ≤ p a) (hq : ∀ b, 0 ≤ q b)
    (hx : ∀ i, x i = ∑ a : Fin N, p a * (rays a i : ℝ))
    (hy : ∀ i, y i = ∑ b : Fin N, q b * (rays b i : ℝ)) :
    -((μ_num : ℝ) / (μ_den : ℝ)) * Real.sqrt (normSq x) * Real.sqrt (normSq y) ≤ dot x (revVec y) := by
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hμ_denR : (0 : ℝ) < (μ_den : ℝ) := by exact_mod_cast hμ_den
  have hμ_numR : (0 : ℝ) ≤ (μ_num : ℝ) := by exact_mod_cast hμ_num
  let c0R : Fin k → ℝ := fun i => (c0 i : ℝ)
  have hcast_dot : ∀ (u v : Fin k → ℤ),
      (dotZ u v : ℝ) = dot (fun i => (u i : ℝ)) (fun i => (v i : ℝ)) := by
    intro u v; rw [dotZ_eq_sum]; simp only [dot]; push_cast; rfl
  have hc0_normR : normSq c0R ≤ (D : ℝ) ^ 2 := by
    have h1 : (dotZ c0 c0 : ℝ) ≤ (D : ℝ) * (D : ℝ) := by exact_mod_cast hc0_norm
    rw [hcast_dot, dot_self] at h1
    linarith [show (D : ℝ) * (D : ℝ) = (D : ℝ) ^ 2 by ring]
  have hcx_eq : dot c0R x = ∑ a : Fin N, p a * (dotZ c0 (rays a) : ℝ) := by
    simp only [dot, hx, hcast_dot, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun i _ => by ring
  have hcy_eq : dot c0R y = ∑ b : Fin N, q b * (dotZ c0 (rays b) : ℝ) := by
    simp only [dot, hy, hcast_dot, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun i _ => by ring
  have hcx_nonneg : 0 ≤ dot c0R x := by
    rw [hcx_eq]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (hp a) (by exact_mod_cast hc0_pos a)
  have hcy_nonneg : 0 ≤ dot c0R y := by
    rw [hcy_eq]
    exact Finset.sum_nonneg fun b _ => mul_nonneg (hq b) (by exact_mod_cast hc0_pos b)
  have hcx_le : dot c0R x ≤ (D : ℝ) * Real.sqrt (normSq x) := by
    have hcs := cauchy_schwarz c0R x
    have h1 : (dot c0R x) ^ 2 ≤ ((D : ℝ) * Real.sqrt (normSq x)) ^ 2 := by
      have hs : (Real.sqrt (normSq x)) ^ 2 = normSq x := Real.sq_sqrt (normSq_nonneg x)
      have hmul : normSq c0R * normSq x ≤ (D : ℝ) ^ 2 * normSq x :=
        mul_le_mul_of_nonneg_right hc0_normR (normSq_nonneg x)
      calc (dot c0R x) ^ 2 ≤ normSq c0R * normSq x := hcs
        _ ≤ (D : ℝ) ^ 2 * normSq x := hmul
        _ = (D : ℝ) ^ 2 * (Real.sqrt (normSq x)) ^ 2 := by rw [hs]
        _ = ((D : ℝ) * Real.sqrt (normSq x)) ^ 2 := by ring
    have hDsq : 0 ≤ (D : ℝ) * Real.sqrt (normSq x) := mul_nonneg (le_of_lt hDR) (Real.sqrt_nonneg _)
    by_contra hlt; push Not at hlt
    have hm := mul_lt_mul'' hlt hlt hDsq hDsq
    rw [← sq, ← sq] at hm; linarith
  have hcy_le : dot c0R y ≤ (D : ℝ) * Real.sqrt (normSq y) := by
    have hcs := cauchy_schwarz c0R y
    have h1 : (dot c0R y) ^ 2 ≤ ((D : ℝ) * Real.sqrt (normSq y)) ^ 2 := by
      have hs : (Real.sqrt (normSq y)) ^ 2 = normSq y := Real.sq_sqrt (normSq_nonneg y)
      have hmul : normSq c0R * normSq y ≤ (D : ℝ) ^ 2 * normSq y :=
        mul_le_mul_of_nonneg_right hc0_normR (normSq_nonneg y)
      calc (dot c0R y) ^ 2 ≤ normSq c0R * normSq y := hcs
        _ ≤ (D : ℝ) ^ 2 * normSq y := hmul
        _ = (D : ℝ) ^ 2 * (Real.sqrt (normSq y)) ^ 2 := by rw [hs]
        _ = ((D : ℝ) * Real.sqrt (normSq y)) ^ 2 := by ring
    have hDsq : 0 ≤ (D : ℝ) * Real.sqrt (normSq y) := mul_nonneg (le_of_lt hDR) (Real.sqrt_nonneg _)
    by_contra hlt; push Not at hlt
    have hm := mul_lt_mul'' hlt hlt hDsq hDsq
    rw [← sq, ← sq] at hm; linarith
  have hsum_ge : 0 ≤ (μ_den : ℝ) * (D : ℝ) ^ 2 * dot x (revVec y) +
      (μ_num : ℝ) * dot c0R x * dot c0R y := by
    have h1 : dot x (revVec y) =
        ∑ a : Fin N, ∑ b : Fin N, p a * q b * (dotZ (rays a) (fun i => rays b i.rev) : ℝ) := by
      simp only [dot, revVec, hx, hy, hcast_dot]
      calc ∑ i : Fin k, (∑ a : Fin N, p a * (rays a i : ℝ)) * (∑ b : Fin N, q b * (rays b i.rev : ℝ))
          = ∑ i : Fin k, ∑ a : Fin N, ∑ b : Fin N,
              p a * q b * ((rays a i : ℝ) * (rays b i.rev : ℝ)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ a : Fin N, ∑ b : Fin N, ∑ i : Fin k,
              p a * q b * ((rays a i : ℝ) * (rays b i.rev : ℝ)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ a : Fin N, ∑ b : Fin N, p a * q b * ∑ i : Fin k, (rays a i : ℝ) * (rays b i.rev : ℝ) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
    have h2 : (μ_num : ℝ) * dot c0R x * dot c0R y =
        ∑ a : Fin N, ∑ b : Fin N, p a * q b *
          ((μ_num : ℝ) * (dotZ c0 (rays a) : ℝ) * (dotZ c0 (rays b) : ℝ)) := by
      rw [hcx_eq, hcy_eq]
      rw [show (μ_num : ℝ) * (∑ a : Fin N, p a * (dotZ c0 (rays a) : ℝ)) =
            ∑ a : Fin N, (μ_num : ℝ) * (p a * (dotZ c0 (rays a) : ℝ)) from Finset.mul_sum _ _ _]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    have hexp : (μ_den : ℝ) * (D : ℝ) ^ 2 * dot x (revVec y) + (μ_num : ℝ) * dot c0R x * dot c0R y =
        ∑ a : Fin N, ∑ b : Fin N, p a * q b *
          ((((μ_den * D * D) * dotZ (rays a) (fun i => rays b i.rev) +
            μ_num * dotZ c0 (rays a) * dotZ c0 (rays b) : ℤ) : ℝ)) := by
      rw [h1, h2, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      push_cast; ring
    rw [hexp]
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (hp a) (hq b)) (by exact_mod_cast hbilin a b)
  have hprod : dot c0R x * dot c0R y ≤ (D : ℝ) ^ 2 * (Real.sqrt (normSq x) * Real.sqrt (normSq y)) := by
    have hm := mul_le_mul hcx_le hcy_le hcy_nonneg (mul_nonneg (le_of_lt hDR) (Real.sqrt_nonneg _))
    linarith [show ((D : ℝ) * Real.sqrt (normSq x)) * ((D : ℝ) * Real.sqrt (normSq y)) =
        (D : ℝ) ^ 2 * (Real.sqrt (normSq x) * Real.sqrt (normSq y)) by ring]
  have hscale : (μ_num : ℝ) * dot c0R x * dot c0R y ≤
      (μ_num : ℝ) * (D : ℝ) ^ 2 * (Real.sqrt (normSq x) * Real.sqrt (normSq y)) := by
    have hm := mul_le_mul_of_nonneg_left hprod hμ_numR
    linarith [show (μ_num : ℝ) * (dot c0R x * dot c0R y) = (μ_num : ℝ) * dot c0R x * dot c0R y by ring,
      show (μ_num : ℝ) * ((D : ℝ) ^ 2 * (Real.sqrt (normSq x) * Real.sqrt (normSq y))) =
        (μ_num : ℝ) * (D : ℝ) ^ 2 * (Real.sqrt (normSq x) * Real.sqrt (normSq y)) by ring]
  have hcomb : 0 ≤ (μ_den : ℝ) * (D : ℝ) ^ 2 * dot x (revVec y) +
      (μ_num : ℝ) * (D : ℝ) ^ 2 * (Real.sqrt (normSq x) * Real.sqrt (normSq y)) := by linarith
  have hfactor : (μ_den : ℝ) * (D : ℝ) ^ 2 *
      (dot x (revVec y) + ((μ_num : ℝ) / (μ_den : ℝ)) * Real.sqrt (normSq x) * Real.sqrt (normSq y)) =
      (μ_den : ℝ) * (D : ℝ) ^ 2 * dot x (revVec y) +
      (μ_num : ℝ) * (D : ℝ) ^ 2 * (Real.sqrt (normSq x) * Real.sqrt (normSq y)) := by
    field_simp [ne_of_gt hμ_denR]
  have hpos_coeff : 0 < (μ_den : ℝ) * (D : ℝ) ^ 2 := by positivity
  have hnonneg : 0 ≤ dot x (revVec y) + ((μ_num : ℝ) / (μ_den : ℝ)) * Real.sqrt (normSq x) * Real.sqrt (normSq y) := by
    by_contra hlt; push Not at hlt
    have : (μ_den : ℝ) * (D : ℝ) ^ 2 *
        (dot x (revVec y) + ((μ_num : ℝ) / (μ_den : ℝ)) * Real.sqrt (normSq x) * Real.sqrt (normSq y)) < 0 :=
      mul_neg_of_pos_of_neg hpos_coeff hlt
    linarith
  linarith

/-! ### Part 4: Main Cone Theorems for `k = 7` (78 cones, `μ = 61/1000`) and `k = 5` (26 cones, `μ = 9/100`) -/

/-- **Main 78-Cone Theorem in `ℝ^7`**:
    Every pair `u, v` in the same cone of `W_7(59/25)` obeys `⟨u, v⟩ ≥ -(61/1000) ‖u‖ ‖v‖`. -/
theorem cone_dot_ge_7 (idx : ConeIdx 7) (u v : Fin 7 → ℝ)
    (hu : inCone 7 (59 / 25) idx u) (hv : inCone 7 (59 / 25) idx v) :
    -(61 / 1000 : ℝ) * Real.sqrt (normSq u) * Real.sqrt (normSq v) ≤ dot u v := by
  cases idx with
  | cross j b =>
    have hnu := cross_normSq_le_7 j b u hu
    have hnv := cross_normSq_le_7 j b v hv
    have hu0 := (cross_cone_abs_ineq (by omega) (by norm_num) j b u hu).1
    have hv0 := (cross_cone_abs_ineq (by omega) (by norm_num) j b v hv).1
    have hsgn : 0 ≤ u j * v j := by
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hu0 hv0 <;> nlinarith
    have hcap := cap_angle_to_dot (κ := (1331 / 625 : ℝ)) (by norm_num) j u v hnu hnv hsgn
    have hconst : -(61 / 1000 : ℝ) ≤ 2 / (1331 / 625 : ℝ) - 1 := by norm_num
    have hprod_nonneg : 0 ≤ Real.sqrt (normSq u) * Real.sqrt (normSq v) := by positivity
    nlinarith
  | cube s =>
    let u' : Fin 7 → ℝ := fun i => (if s.1 i then (-1 : ℝ) else 1) * u i
    let v' : Fin 7 → ℝ := fun i => (if s.1 i then (-1 : ℝ) else 1) * v i
    have hdot_eq : dot u' v' = dot u v := by
      simp only [dot, u', v']; refine Finset.sum_congr rfl fun i _ => by cases s.1 i <;> simp
    have hnu_eq : normSq u' = normSq u := by
      simp only [normSq, u']; refine Finset.sum_congr rfl fun i _ => by cases s.1 i <;> simp
    have hnv_eq : normSq v' = normSq v := by
      simp only [normSq, v']; refine Finset.sum_congr rfl fun i _ => by cases s.1 i <;> simp
    rw [← hdot_eq, ← hnu_eq, ← hnv_eq]
    obtain ⟨hup, hua, _⟩ := cube_cone_reduced_ineqs s u hu
    obtain ⟨hvp, hva, _⟩ := cube_cone_reduced_ineqs s v hv
    obtain ⟨σ, hσ⟩ := exists_antitone_perm u'
    obtain ⟨τ, hτ⟩ := exists_antitone_perm v'
    have hpair_u : 0 ≤ (u' ∘ σ) 5 + (u' ∘ σ) 6 :=
      hup (σ 5) (σ 6) (fun h => by have := σ.injective h; exact absurd this (by decide))
    have hsum_u : (59 / 25 : ℝ) * (u' ∘ σ) 0 ≤ ∑ i : Fin 7, (u' ∘ σ) i := by
      rw [show (∑ i : Fin 7, (u' ∘ σ) i) = ∑ i : Fin 7, u' i from sum_comp_perm σ u']
      exact hua (σ 0)
    have hpair_v : 0 ≤ (v' ∘ τ) 5 + (v' ∘ τ) 6 :=
      hvp (τ 5) (τ 6) (fun h => by have := τ.injective h; exact absurd this (by decide))
    have hsum_v : (59 / 25 : ℝ) * (v' ∘ τ) 0 ≤ ∑ i : Fin 7, (v' ∘ τ) i := by
      rw [show (∑ i : Fin 7, (v' ∘ τ) i) = ∑ i : Fin 7, v' i from sum_comp_perm τ v']
      exact hva (τ 0)
    obtain ⟨p, hp, hpx⟩ := decomp_chamber_7 (u' ∘ σ) hσ hpair_u hsum_u
    obtain ⟨q, hq, hqy⟩ := decomp_chamber_7 (v' ∘ τ) hτ hpair_v hsum_v
    have hbil := bilinear_cone_bound_Z (μ_num := 61) (μ_den := 1000) (D := 100)
      (by omega) (by omega) (by omega) rays7Z c0_7Z
      c0_7Z_norm_le c0_7Z_ray_nonneg rays7Z_bilinear_225 (u' ∘ σ) (v' ∘ τ) p q hp hq hpx hqy
    have hrear := rearrangement_min hσ hτ (τ.symm * σ)
    have hcomp : (v' ∘ τ) ∘ ⇑(τ.symm * σ) = v' ∘ σ := by
      funext i; simp [Function.comp_apply]
    have hrear_rhs : dot (u' ∘ σ) ((v' ∘ τ) ∘ ⇑(τ.symm * σ)) = dot u' v' := by
      rw [hcomp, dot_comp_perm]
    rw [hrear_rhs] at hrear
    rw [normSq_comp_perm σ u', normSq_comp_perm τ v'] at hbil
    norm_num at hbil
    linarith

/-- **Main 26-Cone Theorem in `ℝ^5`**:
    Every pair `u, v` in the same cone of `W_5(67/32)` obeys `⟨u, v⟩ ≥ -(9/100) ‖u‖ ‖v‖`. -/
theorem cone_dot_ge_5 (idx : ConeIdx 5) (u v : Fin 5 → ℝ)
    (hu : inCone 5 (67 / 32) idx u) (hv : inCone 5 (67 / 32) idx v) :
    -(9 / 100 : ℝ) * Real.sqrt (normSq u) * Real.sqrt (normSq v) ≤ dot u v := by
  cases idx with
  | cross j b =>
    have hnu := cross_normSq_le_5 j b u hu
    have hnv := cross_normSq_le_5 j b v hv
    have hu0 := (cross_cone_abs_ineq (by omega) (by norm_num) j b u hu).1
    have hv0 := (cross_cone_abs_ineq (by omega) (by norm_num) j b v hv).1
    have hsgn : 0 ≤ u j * v j := by
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hu0 hv0 <;> nlinarith
    have hcap := cap_angle_to_dot (κ := (2249 / 1024 : ℝ)) (by norm_num) j u v hnu hnv hsgn
    have hconst : -(9 / 100 : ℝ) ≤ 2 / (2249 / 1024 : ℝ) - 1 := by norm_num
    have hprod_nonneg : 0 ≤ Real.sqrt (normSq u) * Real.sqrt (normSq v) := by positivity
    nlinarith
  | cube s =>
    let u' : Fin 5 → ℝ := fun i => (if s.1 i then (-1 : ℝ) else 1) * u i
    let v' : Fin 5 → ℝ := fun i => (if s.1 i then (-1 : ℝ) else 1) * v i
    have hdot_eq : dot u' v' = dot u v := by
      simp only [dot, u', v']; refine Finset.sum_congr rfl fun i _ => by cases s.1 i <;> simp
    have hnu_eq : normSq u' = normSq u := by
      simp only [normSq, u']; refine Finset.sum_congr rfl fun i _ => by cases s.1 i <;> simp
    have hnv_eq : normSq v' = normSq v := by
      simp only [normSq, v']; refine Finset.sum_congr rfl fun i _ => by cases s.1 i <;> simp
    rw [← hdot_eq, ← hnu_eq, ← hnv_eq]
    obtain ⟨hup, hua, _⟩ := cube_cone_reduced_ineqs s u hu
    obtain ⟨hvp, hva, _⟩ := cube_cone_reduced_ineqs s v hv
    obtain ⟨σ, hσ⟩ := exists_antitone_perm u'
    obtain ⟨τ, hτ⟩ := exists_antitone_perm v'
    have hpair_u : 0 ≤ (u' ∘ σ) 3 + (u' ∘ σ) 4 :=
      hup (σ 3) (σ 4) (fun h => by have := σ.injective h; exact absurd this (by decide))
    have hsum_u : (67 / 32 : ℝ) * (u' ∘ σ) 0 ≤ ∑ i : Fin 5, (u' ∘ σ) i := by
      rw [show (∑ i : Fin 5, (u' ∘ σ) i) = ∑ i : Fin 5, u' i from sum_comp_perm σ u']
      exact hua (σ 0)
    have hpair_v : 0 ≤ (v' ∘ τ) 3 + (v' ∘ τ) 4 :=
      hvp (τ 3) (τ 4) (fun h => by have := τ.injective h; exact absurd this (by decide))
    have hsum_v : (67 / 32 : ℝ) * (v' ∘ τ) 0 ≤ ∑ i : Fin 5, (v' ∘ τ) i := by
      rw [show (∑ i : Fin 5, (v' ∘ τ) i) = ∑ i : Fin 5, v' i from sum_comp_perm τ v']
      exact hva (τ 0)
    obtain ⟨p, hp, hpx⟩ := decomp_chamber_5 (u' ∘ σ) hσ hpair_u hsum_u
    obtain ⟨q, hq, hqy⟩ := decomp_chamber_5 (v' ∘ τ) hτ hpair_v hsum_v
    have hbil := bilinear_cone_bound_Z (μ_num := 9) (μ_den := 100) (D := 100)
      (by omega) (by omega) (by omega) rays5Z c0_5Z
      c0_5Z_norm_le c0_5Z_ray_nonneg rays5Z_bilinear_81 (u' ∘ σ) (v' ∘ τ) p q hp hq hpx hqy
    have hrear := rearrangement_min hσ hτ (τ.symm * σ)
    have hcomp : (v' ∘ τ) ∘ ⇑(τ.symm * σ) = v' ∘ σ := by
      funext i; simp [Function.comp_apply]
    have hrear_rhs : dot (u' ∘ σ) ((v' ∘ τ) ∘ ⇑(τ.symm * σ)) = dot u' v' := by
      rw [hcomp, dot_comp_perm]
    rw [hrear_rhs] at hrear
    rw [normSq_comp_perm σ u', normSq_comp_perm τ v'] at hbil
    norm_num at hbil
    linarith

end BorsukCov

end Papers.borsuk_d6_d8
