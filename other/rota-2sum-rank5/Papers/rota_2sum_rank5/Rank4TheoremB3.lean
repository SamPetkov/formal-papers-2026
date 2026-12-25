module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Rota's Basis Conjecture for Two-Sums of Rank at Most Four Matroids and All Rank-Five Matroids Without Three-Connected Simplification",
Hexagon 2612.01721v1 (2026), https://hexagonmath.org/2612.01721v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/rota-2sum-rank5-lean/tree/7da42aa3642cb3119ff633caa0c3a49606685cbc
-/

public import Papers.rota_2sum_rank5.Rank4Pullback

/-!
# Theorem B3: Rank-4 Pinned Cyclic-Band Packing

Section 2 of `Rank4PinnedAndRank5`: complete 5-case reduction for `HasContiguousPinnedCyclicBand M 4 p k m` given `Rank4LratBundle`.
-/

namespace Papers.rota_2sum_rank5

@[expose] public section

open Set Matroid
open scoped BigOperators

namespace Rota2Sum

/-! ### Section 2: Theorem B3 — Rank-4 Pinned Cyclic-Band Packing (`k ≥ 4`, `0 ≤ m ≤ k`) -/

section TheoremB3

variable {α : Type*}

/-- **Pin-Preserving Rank-4 Unpinned Insertion Step (`k → k + 1`, `k ≥ 3`):**
Applies `Rank4BasisInsertion M` across the seam between row `k - 1` and row `0`.
Crucially, **column `0` of EVERY row `0 ≤ i < k - 2` is completely untouched**! -/
theorem rank4_insert_preserving_pins {M : Matroid α} (hM : M.eRank = 4)
    (hins : Rank4BasisInsertion M) {k : ℕ} (hk : 3 ≤ k)
    (B : Fin k → Set α) (hB : ∀ i, M.IsBase (B i)) (B_new : Set α) (hB_new : M.IsBase B_new)
    (f : Fin k → Fin 4 → α)
    (hfrow : ∀ i, Set.range (f i) = B i)
    (hfcol : ∀ j : Fin k, M.IsBase (Set.range fun d : Fin 4 =>
      f ⟨(j.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ d)) :
    ∃ f' : Fin (k + 1) → Fin 4 → α,
      (∀ i : Fin k, Set.range (f' ⟨i.val, by omega⟩) = B i) ∧
      Set.range (f' ⟨k, by omega⟩) = B_new ∧
      (∀ i : Fin k, i.val < k - 2 → f' ⟨i.val, by omega⟩ 0 = f i 0) ∧
      (∀ j : Fin (k + 1), M.IsBase (Set.range fun d : Fin 4 =>
        f' ⟨(j.val + d.val) % (k + 1), Nat.mod_lt _ (by omega)⟩ d)) := by
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let i2 : Fin k := ⟨2, by omega⟩
  let ik3 : Fin k := ⟨k - 3, by omega⟩
  let ik2 : Fin k := ⟨k - 2, by omega⟩
  let ik1 : Fin k := ⟨k - 1, by omega⟩
  let d0 : Fin 4 := 0
  let d1 : Fin 4 := 1
  let d2 : Fin 4 := 2
  let d3 : Fin 4 := 3
  set dm2 := f ik3 d0
  set m0 := f ik2 d0
  set m1 := f ik2 d1
  set u0 := f ik1 d0
  set u1 := f ik1 d1
  set u2 := f ik1 d2
  set v0 := f i0 d1
  set v1 := f i0 d2
  set v2 := f i0 d3
  set q0 := f i1 d2
  set q1 := f i1 d3
  set a3 := f i2 d3
  have hD1 : M.IsBase {dm2, m1, u2, v2} := by
    have h := hfcol ik3; rw [range_diag4 (by omega)] at h
    have e0 : (⟨(ik3.val + 0) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ik3 := Fin.ext (Nat.mod_eq_of_lt (by omega))
    have e1 : (⟨(ik3.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ik2 :=
      Fin.ext (by dsimp [ik3, ik2]; rw [show k - 3 + 1 = k - 2 by omega]; exact Nat.mod_eq_of_lt (by omega))
    have e2 : (⟨(ik3.val + 2) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ik1 :=
      Fin.ext (by dsimp [ik3, ik1]; rw [show k - 3 + 2 = k - 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
    have e3 : (⟨(ik3.val + 3) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i0 :=
      Fin.ext (by dsimp [ik3, i0]; rw [show k - 3 + 3 = k by omega, Nat.mod_self])
    rw [e0, e1, e2, e3] at h; exact h
  have hD2 : M.IsBase {m0, u1, v1, q1} := by
    have h := hfcol ik2; rw [range_diag4 (by omega)] at h
    have e0 : (⟨(ik2.val + 0) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ik2 := Fin.ext (Nat.mod_eq_of_lt (by omega))
    have e1 : (⟨(ik2.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ik1 :=
      Fin.ext (by dsimp [ik2, ik1]; rw [show k - 2 + 1 = k - 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
    have e2 : (⟨(ik2.val + 2) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i0 :=
      Fin.ext (by dsimp [ik2, i0]; rw [show k - 2 + 2 = k by omega, Nat.mod_self])
    have e3 : (⟨(ik2.val + 3) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i1 :=
      Fin.ext (by dsimp [ik2, i1]; rw [show k - 2 + 3 = 1 + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
    rw [e0, e1, e2, e3] at h; exact h
  have hD3 : M.IsBase {u0, v0, q0, a3} := by
    have h := hfcol ik1; rw [range_diag4 (by omega)] at h
    have e0 : (⟨(ik1.val + 0) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ik1 := Fin.ext (Nat.mod_eq_of_lt (by omega))
    have e1 : (⟨(ik1.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i0 :=
      Fin.ext (by dsimp [ik1, i0]; rw [show k - 1 + 1 = k by omega, Nat.mod_self])
    have e2 : (⟨(ik1.val + 2) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i1 :=
      Fin.ext (by dsimp [ik1, i1]; rw [show k - 1 + 2 = 1 + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
    have e3 : (⟨(ik1.val + 3) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i2 :=
      Fin.ext (by dsimp [ik1, i2]; rw [show k - 1 + 3 = 2 + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
    rw [e0, e1, e2, e3] at h; exact h
  have hfinj : ∀ i : Fin k, Function.Injective (f i) := fun i =>
    injective_of_range_encard (hfrow i) ((hB i).encard_eq_eRank.trans hM)
  have hrow_indep : ∀ i : Fin k, M.Indep (Set.range (f i)) := fun i => (hfrow i).symm ▸ (hB i).indep
  have hm_ind : Indep2 M m0 m1 :=
    ⟨(hrow_indep ik2).subset (by rintro _ (rfl | rfl); exact ⟨d0, rfl⟩; exact ⟨d1, rfl⟩),
     fun h => absurd (hfinj ik2 h) (by decide)⟩
  have hu_ind : Indep3 M u0 u1 u2 :=
    ⟨(hrow_indep ik1).subset (by rintro _ (rfl | rfl | rfl); exact ⟨d0, rfl⟩; exact ⟨d1, rfl⟩; exact ⟨d2, rfl⟩),
     fun h => absurd (hfinj ik1 h) (by decide),
     fun h => absurd (hfinj ik1 h) (by decide),
     fun h => absurd (hfinj ik1 h) (by decide)⟩
  have hv_ind : Indep3 M v0 v1 v2 :=
    ⟨(hrow_indep i0).subset (by rintro _ (rfl | rfl | rfl); exact ⟨d1, rfl⟩; exact ⟨d2, rfl⟩; exact ⟨d3, rfl⟩),
     fun h => absurd (hfinj i0 h) (by decide),
     fun h => absurd (hfinj i0 h) (by decide),
     fun h => absurd (hfinj i0 h) (by decide)⟩
  have hq_ind : Indep2 M q0 q1 :=
    ⟨(hrow_indep i1).subset (by rintro _ (rfl | rfl); exact ⟨d2, rfl⟩; exact ⟨d3, rfl⟩),
     fun h => absurd (hfinj i1 h) (by decide)⟩
  obtain ⟨m0', m1', u0', u1', u2', v0', v1', v2', q0', q1', p0, p1, p2, p3,
    hm_eq, hu_eq, hv_eq, hq_eq, hp_eq, hN0, hN1, hN2, hN3⟩ :=
    hins dm2 m0 m1 u0 u1 u2 v0 v1 v2 q0 q1 a3 B_new hD1 hD2 hD3 hB_new hm_ind hu_ind hv_ind hq_ind
  let f1 : Fin k → Fin 4 → α := fun i d =>
    if i = ik2 then if d = d0 then m0' else if d = d1 then m1' else f i d else f i d
  let f2 : Fin k → Fin 4 → α := fun i d =>
    if i = ik1 then if d = d0 then u0' else if d = d1 then u1' else if d = d2 then u2' else f1 i d else f1 i d
  let f3 : Fin k → Fin 4 → α := fun i d =>
    if i = i0 then if d = d1 then v0' else if d = d2 then v1' else if d = d3 then v2' else f2 i d else f2 i d
  let f4 : Fin k → Fin 4 → α := fun i d =>
    if i = i1 then if d = d2 then q0' else if d = d3 then q1' else f3 i d else f3 i d
  let f' : Fin (k + 1) → Fin 4 → α := fun i d =>
    if hlt : i.val < k then f4 ⟨i.val, hlt⟩ d
    else match d.val with | 0 => p0 | 1 => p1 | 2 => p2 | _ => p3
  have hr1 : ∀ i, Set.range (f1 i) = Set.range (f i) := by
    intro i; by_cases hi : i = ik2
    · subst hi; rw [range_fin4_eq, range_fin4_eq]
      have c0 : f1 ik2 d0 = m0' := by simp [f1]
      have c1 : f1 ik2 d1 = m1' := by simp [f1, d0, d1]
      have c2 : f1 ik2 d2 = f ik2 d2 := by simp [f1, d0, d1, d2]
      have c3 : f1 ik2 d3 = f ik2 d3 := by simp [f1, d0, d1, d3]
      change ({f1 ik2 d0, f1 ik2 d1, f1 ik2 d2, f1 ik2 d3} : Set α) = {f ik2 d0, f ik2 d1, f ik2 d2, f ik2 d3}
      rw [c0, c1, c2, c3, quad_union22, quad_union22, hm_eq]
    · simp [f1, hi]
  have hr2 : ∀ i, Set.range (f2 i) = Set.range (f1 i) := by
    intro i; by_cases hi : i = ik1
    · subst hi; rw [range_fin4_eq, range_fin4_eq]
      have hne : ik1 ≠ ik2 := fun h => by have := congrArg Fin.val h; dsimp [ik1, ik2] at this; omega
      have hf1 : ∀ d, f1 ik1 d = f ik1 d := fun d => by simp [f1, hne]
      have c0 : f2 ik1 d0 = u0' := by simp [f2]
      have c1 : f2 ik1 d1 = u1' := by simp [f2, d0, d1]
      have c2 : f2 ik1 d2 = u2' := by simp [f2, d0, d1, d2]
      have c3 : f2 ik1 d3 = f1 ik1 d3 := by simp [f2, d0, d1, d2, d3]
      change ({f2 ik1 d0, f2 ik1 d1, f2 ik1 d2, f2 ik1 d3} : Set α) = {f1 ik1 d0, f1 ik1 d1, f1 ik1 d2, f1 ik1 d3}
      rw [c0, c1, c2, c3, hf1 d0, hf1 d1, hf1 d2, quad_union31, quad_union31, hu_eq]
    · simp [f2, hi]
  have hr3 : ∀ i, Set.range (f3 i) = Set.range (f2 i) := by
    intro i; by_cases hi : i = i0
    · subst hi; rw [range_fin4_eq, range_fin4_eq]
      have hne1 : i0 ≠ ik1 := fun h => by have := congrArg Fin.val h; dsimp [i0, ik1] at this; omega
      have hne2 : i0 ≠ ik2 := fun h => by have := congrArg Fin.val h; dsimp [i0, ik2] at this; omega
      have hf2 : ∀ d, f2 i0 d = f i0 d := fun d => by simp [f2, f1, hne1, hne2]
      have c0 : f3 i0 d0 = f2 i0 d0 := by simp [f3, d0, d1, d2, d3]
      have c1 : f3 i0 d1 = v0' := by simp [f3]
      have c2 : f3 i0 d2 = v1' := by simp [f3, d1, d2]
      have c3 : f3 i0 d3 = v2' := by simp [f3, d1, d2, d3]
      change ({f3 i0 d0, f3 i0 d1, f3 i0 d2, f3 i0 d3} : Set α) = {f2 i0 d0, f2 i0 d1, f2 i0 d2, f2 i0 d3}
      rw [c0, c1, c2, c3, hf2 d1, hf2 d2, hf2 d3, quad_union13, quad_union13, hv_eq]
    · simp [f3, hi]
  have hr4 : ∀ i, Set.range (f4 i) = Set.range (f3 i) := by
    intro i; by_cases hi : i = i1
    · subst hi; rw [range_fin4_eq, range_fin4_eq]
      have hne0 : i1 ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [i1, i0] at this; omega
      have hne1 : i1 ≠ ik1 := fun h => by have := congrArg Fin.val h; dsimp [i1, ik1] at this; omega
      have hf3_2 : f3 i1 d2 = q0 := by
        simp only [f3, f2, f1, hne0, hne1, ite_false]
        by_cases h12 : i1 = ik2 <;> simp [h12, q0, d0, d1, d2]
      have hf3_3 : f3 i1 d3 = q1 := by
        simp only [f3, f2, f1, hne0, hne1, ite_false]
        by_cases h12 : i1 = ik2 <;> simp [h12, q1, d0, d1, d3]
      have c0 : f4 i1 d0 = f3 i1 d0 := by simp [f4, d0, d2, d3]
      have c1 : f4 i1 d1 = f3 i1 d1 := by simp [f4, d1, d2, d3]
      have c2 : f4 i1 d2 = q0' := by simp [f4]
      have c3 : f4 i1 d3 = q1' := by simp [f4, d2, d3]
      change ({f4 i1 d0, f4 i1 d1, f4 i1 d2, f4 i1 d3} : Set α) = {f3 i1 d0, f3 i1 d1, f3 i1 d2, f3 i1 d3}
      rw [c0, c1, c2, c3, hf3_2, hf3_3, quad_union22, quad_union22, hq_eq]
    · simp [f4, hi]
  refine ⟨f', ?_, ?_, ?_, ?_⟩
  · intro i
    have hfeq : f' ⟨i.val, by omega⟩ = f4 i := by funext d; simp [f', i.isLt]
    rw [hfeq, hr4, hr3, hr2, hr1, hfrow]
  · rw [range_fin4_eq]
    have heq : ({f' ⟨k, by omega⟩ 0, f' ⟨k, by omega⟩ 1, f' ⟨k, by omega⟩ 2, f' ⟨k, by omega⟩ 3} : Set α) =
        {p0, p1, p2, p3} := by simp [f']
    rw [heq, hp_eq]
  · intro i hilt
    have hne_k1 : i ≠ ik1 := fun h => by have := congrArg Fin.val h; dsimp [ik1] at this; omega
    have hne_k2 : i ≠ ik2 := fun h => by have := congrArg Fin.val h; dsimp [ik2] at this; omega
    dsimp only [f']; rw [dite_eq_left i.isLt]
    change f4 i d0 = f i d0
    simp [f4, f3, f2, f1, hne_k1, hne_k2, d0, d1, d2, d3]
  · intro j
    have hne_0_1 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
    have hne_2_0 : i2 ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [i2, i0] at this; omega
    have hne_2_1 : i2 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i2, i1] at this; omega
    have hne_k1_0 : ik1 ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [ik1, i0] at this; omega
    have hne_k1_1 : ik1 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [ik1, i1] at this; omega
    have hne_k1_k2 : ik1 ≠ ik2 := fun h => by have := congrArg Fin.val h; dsimp [ik1, ik2] at this; omega
    have hne_k2_0 : ik2 ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [ik2, i0] at this; omega
    have hne_k3_k1 : ik3 ≠ ik1 := fun h => by have := congrArg Fin.val h; dsimp [ik3, ik1] at this; omega
    have hne_k3_k2 : ik3 ≠ ik2 := fun h => by have := congrArg Fin.val h; dsimp [ik3, ik2] at this; omega
    by_cases hj_old : j.val + 3 < k
    · let j0 : Fin k := ⟨j.val, by omega⟩
      have heq : Set.range (fun d : Fin 4 =>
          f' ⟨(j.val + d.val) % (k + 1), Nat.mod_lt _ (by omega)⟩ d) =
          Set.range (fun d : Fin 4 =>
            f ⟨(j0.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ d) := by
        congr 1; funext d
        have hmod1 : (j.val + d.val) % (k + 1) = j.val + d.val :=
          Nat.mod_eq_of_lt (by have := d.isLt; omega)
        have hmod2 : (j0.val + d.val) % k = j.val + d.val :=
          Nat.mod_eq_of_lt (by dsimp [j0]; have := d.isLt; omega)
        have hlt_jd : j.val + d.val < k := by have := d.isLt; omega
        simp only [f', hmod1, hlt_jd, ↓reduceDIte, hmod2]
        set r : Fin k := ⟨j.val + d.val, hlt_jd⟩
        fin_cases d
        · have hr_k1 : r ≠ ik1 := fun h => by have := congrArg Fin.val h; dsimp [r, ik1] at this; omega
          have hr_k2 : r ≠ ik2 := fun h => by have := congrArg Fin.val h; dsimp [r, ik2] at this; omega
          simp [f4, f3, f2, f1, hr_k1, hr_k2, d0, d1, d2, d3]
        · have hr_0 : r ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [r, i0] at this; omega
          have hr_k1 : r ≠ ik1 := fun h => by have := congrArg Fin.val h; dsimp [r, ik1] at this; omega
          have hr_k2 : r ≠ ik2 := fun h => by have := congrArg Fin.val h; dsimp [r, ik2] at this; omega
          simp [f4, f3, f2, f1, hr_0, hr_k1, hr_k2, d0, d1, d2, d3]
        · have hr_0 : r ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [r, i0] at this; omega
          have hr_1 : r ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [r, i1] at this; omega
          have hr_k1 : r ≠ ik1 := fun h => by have := congrArg Fin.val h; dsimp [r, ik1] at this; omega
          simp [f4, f3, f2, f1, hr_0, hr_1, hr_k1, d0, d1, d2, d3]
        · have hr_0 : r ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [r, i0] at this; omega
          have hr_1 : r ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [r, i1] at this; omega
          simp [f4, f3, f2, f1, hr_0, hr_1, d0, d1, d2, d3]
      rw [heq]; exact hfcol j0
    · rw [range_diag4 (by omega)]
      have hj_cases : j.val = k - 3 ∨ j.val = k - 2 ∨ j.val = k - 1 ∨ j.val = k := by
        have := j.isLt; omega
      rcases hj_cases with hj | hj | hj | hj
      · have e0 : (⟨(j.val + 0) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨k - 3, by omega⟩ :=
          Fin.ext (by dsimp; rw [hj]; exact Nat.mod_eq_of_lt (by omega))
        have e1 : (⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨k - 2, by omega⟩ :=
          Fin.ext (by dsimp; rw [hj, show k - 3 + 1 = k - 2 by omega]; exact Nat.mod_eq_of_lt (by omega))
        have e2 : (⟨(j.val + 2) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨k - 1, by omega⟩ :=
          Fin.ext (by dsimp; rw [hj, show k - 3 + 2 = k - 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
        have e3 : (⟨(j.val + 3) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨k, by omega⟩ :=
          Fin.ext (by dsimp; rw [hj, show k - 3 + 3 = k by omega]; exact Nat.mod_eq_of_lt (by omega))
        rw [e0, e1, e2, e3]
        have c0 : f' ⟨k - 3, by omega⟩ 0 = dm2 := by
          dsimp only [f']; rw [dite_eq_left (by omega)]; change f4 ik3 d0 = dm2
          simp [f4, f3, f2, f1, hne_k3_k1, hne_k3_k2, dm2, d0, d1, d2, d3]
        have c1 : f' ⟨k - 2, by omega⟩ 1 = m1' := by
          dsimp only [f']; rw [dite_eq_left (by omega)]; change f4 ik2 d1 = m1'
          simp [f4, f3, f2, f1, hne_k2_0, hne_k1_k2.symm, d0, d1, d2, d3]
        have c2 : f' ⟨k - 1, by omega⟩ 2 = u2' := by
          dsimp only [f']; rw [dite_eq_left (by omega)]; change f4 ik1 d2 = u2'
          simp [f4, f3, f2, hne_k1_1, hne_k1_0, d0, d1, d2, d3]
        have c3 : f' ⟨k, by omega⟩ 3 = p3 := by simp [f']
        rw [c0, c1, c2, c3]; exact hN0
      · have e0 : (⟨(j.val + 0) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨k - 2, by omega⟩ :=
          Fin.ext (by dsimp; rw [hj]; exact Nat.mod_eq_of_lt (by omega))
        have e1 : (⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨k - 1, by omega⟩ :=
          Fin.ext (by dsimp; rw [hj, show k - 2 + 1 = k - 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
        have e2 : (⟨(j.val + 2) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨k, by omega⟩ :=
          Fin.ext (by dsimp; rw [hj, show k - 2 + 2 = k by omega]; exact Nat.mod_eq_of_lt (by omega))
        have e3 : (⟨(j.val + 3) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp; rw [hj, show k - 2 + 3 = k + 1 by omega, Nat.mod_self])
        rw [e0, e1, e2, e3]
        have c0 : f' ⟨k - 2, by omega⟩ 0 = m0' := by
          dsimp only [f']; rw [dite_eq_left (by omega)]; change f4 ik2 d0 = m0'
          simp [f4, f3, f2, f1, hne_k1_k2.symm, d0, d1, d2, d3]
        have c1 : f' ⟨k - 1, by omega⟩ 1 = u1' := by
          dsimp only [f']; rw [dite_eq_left (by omega)]; change f4 ik1 d1 = u1'
          simp [f4, f3, f2, hne_k1_0, d0, d1, d2, d3]
        have c2 : f' ⟨k, by omega⟩ 2 = p2 := by simp [f']
        have c3 : f' ⟨0, by omega⟩ 3 = v2' := by
          dsimp only [f']; rw [dite_eq_left (by omega)]; change f4 i0 d3 = v2'
          simp [f4, f3, hne_0_1, d1, d2, d3]
        rw [c0, c1, c2, c3, quad_swap34]; exact hN1
      · have e0 : (⟨(j.val + 0) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨k - 1, by omega⟩ :=
          Fin.ext (by dsimp; rw [hj]; exact Nat.mod_eq_of_lt (by omega))
        have e1 : (⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨k, by omega⟩ :=
          Fin.ext (by dsimp; rw [hj, show k - 1 + 1 = k by omega]; exact Nat.mod_eq_of_lt (by omega))
        have e2 : (⟨(j.val + 2) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp; rw [hj, show k - 1 + 2 = k + 1 by omega, Nat.mod_self])
        have e3 : (⟨(j.val + 3) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨1, by omega⟩ :=
          Fin.ext (by dsimp; rw [hj, show k - 1 + 3 = 1 + (k + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
        rw [e0, e1, e2, e3]
        have c0 : f' ⟨k - 1, by omega⟩ 0 = u0' := by
          dsimp only [f']; rw [dite_eq_left (by omega)]; change f4 ik1 d0 = u0'
          simp [f4, f3, f2, d0, d1, d2, d3]
        have c1 : f' ⟨k, by omega⟩ 1 = p1 := by simp [f']
        have c2 : f' ⟨0, by omega⟩ 2 = v1' := by
          dsimp only [f']; rw [dite_eq_left (by omega)]; change f4 i0 d2 = v1'
          simp [f4, f3, hne_0_1, d1, d2, d3]
        have c3 : f' ⟨1, by omega⟩ 3 = q1' := by
          dsimp only [f']; rw [dite_eq_left (by omega)]; change f4 i1 d3 = q1'
          simp [f4, d2, d3]
        rw [c0, c1, c2, c3, quad_perm_1342]; exact hN2
      · have e0 : (⟨(j.val + 0) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨k, by omega⟩ :=
          Fin.ext (by dsimp; rw [hj]; exact Nat.mod_eq_of_lt (by omega))
        have e1 : (⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp; rw [hj, Nat.mod_self])
        have e2 : (⟨(j.val + 2) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨1, by omega⟩ :=
          Fin.ext (by dsimp; rw [hj, show k + 2 = 1 + (k + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
        have e3 : (⟨(j.val + 3) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨2, by omega⟩ :=
          Fin.ext (by dsimp; rw [hj, show k + 3 = 2 + (k + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
        rw [e0, e1, e2, e3]
        have c0 : f' ⟨k, by omega⟩ 0 = p0 := by simp [f']
        have c1 : f' ⟨0, by omega⟩ 1 = v0' := by
          dsimp only [f']; rw [dite_eq_left (by omega)]; change f4 i0 d1 = v0'
          simp [f4, f3, d1, d2, d3]
        have c2 : f' ⟨1, by omega⟩ 2 = q0' := by
          dsimp only [f']; rw [dite_eq_left (by omega)]; change f4 i1 d2 = q0'
          simp [f4, d2, d3]
        have c3 : f' ⟨2, by omega⟩ 3 = a3 := by
          dsimp only [f']; rw [dite_eq_left (by omega)]; change f4 i2 d3 = a3
          simp [f4, f3, f2, f1, hne_2_1, hne_2_0, a3, d0, d1, d2, d3]
        rw [c0, c1, c2, c3, quad_perm_2341]; exact hN3

/-- Rank-4 ordinary cyclic band for ALL `k ≥ 3`. -/
theorem rank4_cyclic_band {M : Matroid α} (hM : M.eRank = 4) (hcert : Rank4LratBundle)
    {k : ℕ} (hk : 3 ≤ k) : HasCyclicBand M 4 k := by
  have hins := rank4_insertion_of_unsat hcert.hIns hM
  induction k, hk using Nat.le_induction with
  | base => exact rank4_cyclic3_of_unsat hcert.hC3 hM
  | succ k hk ih =>
    apply hasCyclicBand_of_range hM
    intro B hB
    obtain ⟨f, hfrow, hfcol⟩ := ih (fun i => B ⟨i.val, by omega⟩) (fun i => hB ⟨i.val, by omega⟩)
    obtain ⟨f', hf'sub, hf'k, _, hf'col⟩ :=
      rank4_insert_preserving_pins hM hins hk (fun i => B ⟨i.val, by omega⟩)
        (fun i => hB ⟨i.val, by omega⟩) (B ⟨k, by omega⟩) (hB ⟨k, by omega⟩)
        f (fun i => (hfrow i).2) hfcol
    refine ⟨f', fun i => ?_, hf'col⟩
    by_cases hi : i.val < k
    · exact hf'sub ⟨i.val, hi⟩
    · have hik : i = ⟨k, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
      rw [hik]; exact hf'k

/-- **P1 Step (`m` pinned → `m` pinned + `1` unpinned, `m ≥ 3`):** -/
theorem rank4_p1_step {M : Matroid α} (hM : M.eRank = 4) (hP1 : Rank4P1Pinned24Swap M)
    {m : ℕ} (hm : 3 ≤ m) (p : α) :
    HasContiguousPinnedCyclicBand M 4 p (m + 1) m := by
  intro B hB hpin
  -- All-pinned `m × 4` band via M / {p} + unconditional `rank3_cyclic_band`!
  obtain ⟨f, hfrow, hfpin, hfcol⟩ :=
    all_pinned_of_contract_cyclic_band hM (by decide) (by omega)
      (fun hp => rank3_cyclic_band (eRank_contract_singleton hp hM (by decide)) (by omega))
      (fun i : Fin m => B ⟨i.val, by omega⟩) (fun i => hB ⟨i.val, by omega⟩)
      (fun i hi => hpin ⟨i.val, by omega⟩ hi)
  have hp_eq : ∀ i : Fin m, f i 0 = p := fun i => hfpin (by decide) i i.isLt
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let i2 : Fin m := ⟨2, by omega⟩
  let im3 : Fin m := ⟨m - 3, by omega⟩
  let im2 : Fin m := ⟨m - 2, by omega⟩
  let im1 : Fin m := ⟨m - 1, by omega⟩
  let d0 : Fin 4 := 0; let d1 : Fin 4 := 1; let d2 : Fin 4 := 2; let d3 : Fin 4 := 3
  set a1 := f im2 d1; set u1 := f im1 d1; set u2 := f im1 d2
  set v1 := f i0 d1; set v2 := f i0 d2; set v3 := f i0 d3
  set q2 := f i1 d2; set q3 := f i1 d3; set a9 := f i2 d3
  have hD1 : M.IsBase {p, a1, u2, v3} := by
    have h := hfcol im3; rw [range_diag4 (by omega)] at h
    have e0 : (⟨(im3.val + 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = im3 := Fin.ext (Nat.mod_eq_of_lt (by omega))
    have e1 : (⟨(im3.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = im2 :=
      Fin.ext (by dsimp [im3, im2]; rw [show m - 3 + 1 = m - 2 by omega]; exact Nat.mod_eq_of_lt (by omega))
    have e2 : (⟨(im3.val + 2) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = im1 :=
      Fin.ext (by dsimp [im3, im1]; rw [show m - 3 + 2 = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
    have e3 : (⟨(im3.val + 3) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i0 :=
      Fin.ext (by dsimp [im3, i0]; rw [show m - 3 + 3 = m by omega, Nat.mod_self])
    rw [e0, e1, e2, e3, hp_eq im3] at h; exact h
  have hD2 : M.IsBase {p, u1, v2, q3} := by
    have h := hfcol im2; rw [range_diag4 (by omega)] at h
    have e0 : (⟨(im2.val + 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = im2 := Fin.ext (Nat.mod_eq_of_lt (by omega))
    have e1 : (⟨(im2.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = im1 :=
      Fin.ext (by dsimp [im2, im1]; rw [show m - 2 + 1 = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
    have e2 : (⟨(im2.val + 2) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i0 :=
      Fin.ext (by dsimp [im2, i0]; rw [show m - 2 + 2 = m by omega, Nat.mod_self])
    have e3 : (⟨(im2.val + 3) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i1 :=
      Fin.ext (by dsimp [im2, i1]; rw [show m - 2 + 3 = 1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
    rw [e0, e1, e2, e3, hp_eq im2] at h; exact h
  have hD3 : M.IsBase {p, v1, q2, a9} := by
    have h := hfcol im1; rw [range_diag4 (by omega)] at h
    have e0 : (⟨(im1.val + 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = im1 := Fin.ext (Nat.mod_eq_of_lt (by omega))
    have e1 : (⟨(im1.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i0 :=
      Fin.ext (by dsimp [im1, i0]; rw [show m - 1 + 1 = m by omega, Nat.mod_self])
    have e2 : (⟨(im1.val + 2) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i1 :=
      Fin.ext (by dsimp [im1, i1]; rw [show m - 1 + 2 = 1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
    have e3 : (⟨(im1.val + 3) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i2 :=
      Fin.ext (by dsimp [im1, i2]; rw [show m - 1 + 3 = 2 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
    rw [e0, e1, e2, e3, hp_eq im1] at h; exact h
  have hB0 : M.IsBase {p, v1, v2, v3} := by
    have hr := (hfrow i0).2; rw [range_fin4_eq, hp_eq i0] at hr; rw [hr]; exact hB ⟨0, by omega⟩
  have hrow_ind : ∀ i : Fin m, M.Indep (Set.range (f i)) := fun i => (hfrow i).2.symm ▸ (hB ⟨i.val, by omega⟩).indep
  have hu_ind : Indep3 M p u1 u2 := by
    rw [← hp_eq im1]
    exact ⟨(hrow_ind im1).subset (by rintro _ (rfl | rfl | rfl); exact ⟨d0, rfl⟩; exact ⟨d1, rfl⟩; exact ⟨d2, rfl⟩),
      fun h => absurd ((hfrow im1).1 h) (by decide),
      fun h => absurd ((hfrow im1).1 h) (by decide),
      fun h => absurd ((hfrow im1).1 h) (by decide)⟩
  have hq_ind : Indep3 M p q2 q3 := by
    rw [← hp_eq i1]
    exact ⟨(hrow_ind i1).subset (by rintro _ (rfl | rfl | rfl); exact ⟨d0, rfl⟩; exact ⟨d2, rfl⟩; exact ⟨d3, rfl⟩),
      fun h => absurd ((hfrow i1).1 h) (by decide),
      fun h => absurd ((hfrow i1).1 h) (by decide),
      fun h => absurd ((hfrow i1).1 h) (by decide)⟩
  obtain ⟨u1', u2', v1', v2', v3', q2', q3', x0, x1, x2, x3,
    hu_eq, hv_eq, hq_eq, hx_eq, hN0, hN1, hN2, hN3⟩ :=
    hP1 p a1 u1 u2 v1 v2 v3 q2 q3 a9 (B ⟨m, by omega⟩) hD1 hD2 hD3 (hB ⟨m, by omega⟩) hB0 hu_ind hq_ind
  -- Cell-disjoint sequential updates (all preserve col 0 = p for ALL rows i < m!)
  let f1 : Fin m → Fin 4 → α := fun i d =>
    if i = im1 then if d = d1 then u1' else if d = d2 then u2' else f i d else f i d
  let f2 : Fin m → Fin 4 → α := fun i d =>
    if i = i0 then if d = d1 then v1' else if d = d2 then v2' else if d = d3 then v3' else f1 i d else f1 i d
  let f3 : Fin m → Fin 4 → α := fun i d =>
    if i = i1 then if d = d2 then q2' else if d = d3 then q3' else f2 i d else f2 i d
  let f' : Fin (m + 1) → Fin 4 → α := fun i d =>
    if hi : i.val < m then f3 ⟨i.val, hi⟩ d
    else match d.val with | 0 => x0 | 1 => x1 | 2 => x2 | _ => x3
  have hr1 : ∀ i, Set.range (f1 i) = Set.range (f i) := by
    intro i; by_cases hi : i = im1
    · subst hi; rw [range_fin4_eq, range_fin4_eq]
      change ({f1 im1 d0, f1 im1 d1, f1 im1 d2, f1 im1 d3} : Set α) = {f im1 d0, f im1 d1, f im1 d2, f im1 d3}
      have c0 : f1 im1 d0 = f im1 d0 := by simp [f1, d0, d1, d2]
      have c1 : f1 im1 d1 = u1' := by simp [f1]
      have c2 : f1 im1 d2 = u2' := by simp [f1, d1, d2]
      have c3 : f1 im1 d3 = f im1 d3 := by simp [f1, d1, d2, d3]
      have hmid : ∀ a b c d : α, ({a, b, c, d} : Set α) = {b, c} ∪ {a, d} := fun a b c d => by
        ext t; simp only [mem_union, mem_insert_iff, mem_singleton_iff]; tauto
      rw [c0, c1, c2, c3, hmid, hmid (f im1 d0), hu_eq]
    · simp [f1, hi]
  have hr2 : ∀ i, Set.range (f2 i) = Set.range (f1 i) := by
    intro i; by_cases hi : i = i0
    · subst hi; rw [range_fin4_eq, range_fin4_eq]
      have hne : i0 ≠ im1 := fun h => by have := congrArg Fin.val h; dsimp [i0, im1] at this; omega
      have hf1 : ∀ d, f1 i0 d = f i0 d := fun d => by simp [f1, hne]
      change ({f2 i0 d0, f2 i0 d1, f2 i0 d2, f2 i0 d3} : Set α) = {f1 i0 d0, f1 i0 d1, f1 i0 d2, f1 i0 d3}
      have c0 : f2 i0 d0 = f1 i0 d0 := by simp [f2, d0, d1, d2, d3]
      have c1 : f2 i0 d1 = v1' := by simp [f2]
      have c2 : f2 i0 d2 = v2' := by simp [f2, d1, d2]
      have c3 : f2 i0 d3 = v3' := by simp [f2, d1, d2, d3]
      rw [c0, c1, c2, c3, hf1 d1, hf1 d2, hf1 d3, quad_union13, quad_union13, hv_eq]
    · simp [f2, hi]
  have hr3 : ∀ i, Set.range (f3 i) = Set.range (f2 i) := by
    intro i; by_cases hi : i = i1
    · subst hi; rw [range_fin4_eq, range_fin4_eq]
      have hne0 : i1 ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [i1, i0] at this; omega
      have hne1 : i1 ≠ im1 := fun h => by have := congrArg Fin.val h; dsimp [i1, im1] at this; omega
      have hf2_2 : f2 i1 d2 = q2 := by simp [f2, f1, hne0, hne1, q2]
      have hf2_3 : f2 i1 d3 = q3 := by simp [f2, f1, hne0, hne1, q3]
      change ({f3 i1 d0, f3 i1 d1, f3 i1 d2, f3 i1 d3} : Set α) = {f2 i1 d0, f2 i1 d1, f2 i1 d2, f2 i1 d3}
      have c0 : f3 i1 d0 = f2 i1 d0 := by simp [f3, d0, d2, d3]
      have c1 : f3 i1 d1 = f2 i1 d1 := by simp [f3, d1, d2, d3]
      have c2 : f3 i1 d2 = q2' := by simp [f3]
      have c3 : f3 i1 d3 = q3' := by simp [f3, d2, d3]
      rw [c0, c1, c2, c3, hf2_2, hf2_3, quad_union22, quad_union22, hq_eq]
    · simp [f3, hi]
  have hf'row : ∀ i, Set.range (f' i) = B i := by
    intro i; by_cases hi : i.val < m
    · have hfeq : f' i = f3 ⟨i.val, hi⟩ := by funext d; simp [f', hi]
      rw [hfeq, hr3, hr2, hr1, (hfrow ⟨i.val, hi⟩).2]
    · have him : i = ⟨m, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
      rw [him, range_fin4_eq]
      have heq : ({f' ⟨m, by omega⟩ 0, f' ⟨m, by omega⟩ 1, f' ⟨m, by omega⟩ 2, f' ⟨m, by omega⟩ 3} : Set α) =
          {x0, x1, x2, x3} := by simp [f']
      rw [heq, hx_eq]
  have hf3_0 : ∀ i : Fin m, f3 i d0 = p := fun i => by
    have h01 : d0 ≠ d1 := by decide
    have h02 : d0 ≠ d2 := by decide
    have h03 : d0 ≠ d3 := by decide
    simp only [f3, f2, f1, h01, h02, h03, ite_false, ite_self]
    exact hp_eq i
  refine ⟨f', fun i => ⟨injective_of_range_encard (hf'row i) ((hB i).encard_eq_eRank.trans hM), hf'row i⟩,
    fun _ i hi => by dsimp only [f']; rw [dite_eq_left hi]; exact hf3_0 ⟨i.val, hi⟩, fun j => ?_⟩
  have hne_0_1 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have hne_2_0 : i2 ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [i2, i0] at this; omega
  have hne_2_1 : i2 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i2, i1] at this; omega
  have hne_m1_0 : im1 ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [im1, i0] at this; omega
  have hne_m1_1 : im1 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [im1, i1] at this; omega
  have hne_m2_0 : im2 ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [im2, i0] at this; omega
  have hne_m2_m1 : im2 ≠ im1 := fun h => by have := congrArg Fin.val h; dsimp [im2, im1] at this; omega
  by_cases hj_old : j.val + 3 < m
  · let j0 : Fin m := ⟨j.val, by omega⟩
    have heq : Set.range (fun d : Fin 4 =>
        f' ⟨(j.val + d.val) % (m + 1), Nat.mod_lt _ (by omega)⟩ d) =
        Set.range (fun d : Fin 4 => f ⟨(j0.val + d.val) % m, Nat.mod_lt _ (by omega)⟩ d) := by
      congr 1; funext d
      have hmod1 : (j.val + d.val) % (m + 1) = j.val + d.val := Nat.mod_eq_of_lt (by have := d.isLt; omega)
      have hmod2 : (j0.val + d.val) % m = j.val + d.val := Nat.mod_eq_of_lt (by dsimp [j0]; have := d.isLt; omega)
      have hlt_jd : j.val + d.val < m := by have := d.isLt; omega
      simp only [f', hmod1, hlt_jd, ↓reduceDIte, hmod2]
      set r : Fin m := ⟨j.val + d.val, hlt_jd⟩
      fin_cases d
      · simp [f3, f2, f1, d1, d2, d3]
      · have hr_0 : r ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [r, i0] at this; omega
        have hr_m1 : r ≠ im1 := fun h => by have := congrArg Fin.val h; dsimp [r, im1] at this; omega
        simp [f3, f2, f1, hr_0, hr_m1, d1, d2, d3]
      · have hr_0 : r ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [r, i0] at this; omega
        have hr_1 : r ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [r, i1] at this; omega
        have hr_m1 : r ≠ im1 := fun h => by have := congrArg Fin.val h; dsimp [r, im1] at this; omega
        simp [f3, f2, f1, hr_0, hr_1, hr_m1, d1, d2, d3]
      · have hr_0 : r ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [r, i0] at this; omega
        have hr_1 : r ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [r, i1] at this; omega
        simp [f3, f2, f1, hr_0, hr_1, d1, d2, d3]
    rw [heq]; exact hfcol j0
  · rw [range_diag4 (by omega)]
    have hj_cases : j.val = m - 3 ∨ j.val = m - 2 ∨ j.val = m - 1 ∨ j.val = m := by have := j.isLt; omega
    rcases hj_cases with hj | hj | hj | hj
    · have e0 : (⟨(j.val + 0) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨m - 3, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj]; exact Nat.mod_eq_of_lt (by omega))
      have e1 : (⟨(j.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨m - 2, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m - 3 + 1 = m - 2 by omega]; exact Nat.mod_eq_of_lt (by omega))
      have e2 : (⟨(j.val + 2) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m - 3 + 2 = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
      have e3 : (⟨(j.val + 3) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨m, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m - 3 + 3 = m by omega]; exact Nat.mod_eq_of_lt (by omega))
      rw [e0, e1, e2, e3]
      have c0 : f' ⟨m - 3, by omega⟩ 0 = p := by dsimp only [f']; rw [dite_eq_left (by omega)]; exact hf3_0 im3
      have c1 : f' ⟨m - 2, by omega⟩ 1 = a1 := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; change f3 im2 d1 = a1
        simp [f3, f2, f1, hne_m2_0, hne_m2_m1, a1, d1, d2, d3]
      have c2 : f' ⟨m - 1, by omega⟩ 2 = u2' := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; change f3 im1 d2 = u2'
        simp [f3, f2, f1, hne_m1_1, hne_m1_0, d1, d2, d3]
      have c3 : f' ⟨m, by omega⟩ 3 = x3 := by simp [f']
      rw [c0, c1, c2, c3]; exact hN0
    · have e0 : (⟨(j.val + 0) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨m - 2, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj]; exact Nat.mod_eq_of_lt (by omega))
      have e1 : (⟨(j.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m - 2 + 1 = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
      have e2 : (⟨(j.val + 2) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨m, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m - 2 + 2 = m by omega]; exact Nat.mod_eq_of_lt (by omega))
      have e3 : (⟨(j.val + 3) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m - 2 + 3 = m + 1 by omega, Nat.mod_self])
      rw [e0, e1, e2, e3]
      have c0 : f' ⟨m - 2, by omega⟩ 0 = p := by dsimp only [f']; rw [dite_eq_left (by omega)]; exact hf3_0 im2
      have c1 : f' ⟨m - 1, by omega⟩ 1 = u1' := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; change f3 im1 d1 = u1'
        simp [f3, f2, f1, hne_m1_0, d1, d2, d3]
      have c2 : f' ⟨m, by omega⟩ 2 = x2 := by simp [f']
      have c3 : f' ⟨0, by omega⟩ 3 = v3' := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; change f3 i0 d3 = v3'
        simp [f3, f2, hne_0_1, d1, d2, d3]
      rw [c0, c1, c2, c3, quad_swap34]; exact hN1
    · have e0 : (⟨(j.val + 0) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj]; exact Nat.mod_eq_of_lt (by omega))
      have e1 : (⟨(j.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨m, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m - 1 + 1 = m by omega]; exact Nat.mod_eq_of_lt (by omega))
      have e2 : (⟨(j.val + 2) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m - 1 + 2 = m + 1 by omega, Nat.mod_self])
      have e3 : (⟨(j.val + 3) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨1, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m - 1 + 3 = 1 + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
      rw [e0, e1, e2, e3]
      have c0 : f' ⟨m - 1, by omega⟩ 0 = p := by dsimp only [f']; rw [dite_eq_left (by omega)]; exact hf3_0 im1
      have c1 : f' ⟨m, by omega⟩ 1 = x1 := by simp [f']
      have c2 : f' ⟨0, by omega⟩ 2 = v2' := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; change f3 i0 d2 = v2'
        simp [f3, f2, hne_0_1, d1, d2, d3]
      have c3 : f' ⟨1, by omega⟩ 3 = q3' := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; change f3 i1 d3 = q3'
        simp [f3, d2, d3]
      rw [c0, c1, c2, c3, quad_perm_1342]; exact hN2
    · have e0 : (⟨(j.val + 0) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨m, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj]; exact Nat.mod_eq_of_lt (by omega))
      have e1 : (⟨(j.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, Nat.mod_self])
      have e2 : (⟨(j.val + 2) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨1, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m + 2 = 1 + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
      have e3 : (⟨(j.val + 3) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨2, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m + 3 = 2 + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
      rw [e0, e1, e2, e3]
      have c0 : f' ⟨m, by omega⟩ 0 = x0 := by simp [f']
      have c1 : f' ⟨0, by omega⟩ 1 = v1' := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; change f3 i0 d1 = v1'
        simp [f3, f2, d1, d2, d3]
      have c2 : f' ⟨1, by omega⟩ 2 = q2' := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; change f3 i1 d2 = q2'
        simp [f3, d2, d3]
      have c3 : f' ⟨2, by omega⟩ 3 = a9 := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; change f3 i2 d3 = a9
        simp [f3, f2, f1, hne_2_1, hne_2_0, a9, d1, d2, d3]
      rw [c0, c1, c2, c3]; exact hN3

/-- **P3 Base (`m = 2, k = 3`):** -/
theorem rank4_p3_base {M : Matroid α} (hM : M.eRank = 4) (hP3 : Rank4P3BaseK3M2 M) (p : α) :
    HasContiguousPinnedCyclicBand M 4 p 3 2 := by
  intro B hB hpin
  obtain ⟨a1, a2, a3, b1, b2, b3, c0, c1, c2, c3, hB0, hB1, hB2, hD0, hD1, hD2⟩ :=
    hP3 p (B 0) (B 1) (B 2) (hB 0) (hB 1) (hB 2) (hpin 0 (by decide)) (hpin 1 (by decide))
  let f : Fin 3 → Fin 4 → α := fun i d =>
    match i.val, d.val with
    | 0, 0 => p | 0, 1 => a1 | 0, 2 => a2 | 0, _ => a3
    | 1, 0 => p | 1, 1 => b1 | 1, 2 => b2 | 1, _ => b3
    | _, 0 => c0 | _, 1 => c1 | _, 2 => c2 | _, _ => c3
  have hfrow : ∀ i, Set.range (f i) = B i := fun i => by
    rw [range_fin4_eq]; fin_cases i
    · exact hB0
    · exact hB1
    · exact hB2
  refine ⟨f, fun i => ⟨injective_of_range_encard (hfrow i) ((hB i).encard_eq_eRank.trans hM), hfrow i⟩,
    fun _ i hi => by fin_cases i <;> simp_all [f], fun j => ?_⟩
  rw [range_diag4 (by decide)]; fin_cases j
  · exact hD0
  · exact hD1
  · exact hD2

/-- **P2 Step (`m` pinned + `1` unpinned → `m` pinned + `2` unpinned, ALL `m ≥ 2`):** -/
theorem rank4_p2_step {M : Matroid α} (hM : M.eRank = 4) (hP2 : Rank4P2Pinned72Swap M)
    {m : ℕ} (hm : 2 ≤ m) (p : α)
    (hprev : HasContiguousPinnedCyclicBand M 4 p (m + 1) m) :
    HasContiguousPinnedCyclicBand M 4 p (m + 2) m := by
  intro B hB hpin
  set k := m + 1
  obtain ⟨f, hfrow, hfpin, hfcol⟩ :=
    hprev (fun i : Fin k => B ⟨i.val, by omega⟩) (fun i => hB ⟨i.val, by omega⟩)
      (fun i hi => hpin ⟨i.val, by omega⟩ hi)
  have hp_eq : ∀ i : Fin k, i.val < m → f i 0 = p := fun i hi => hfpin (by decide) i hi
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let i2 : Fin k := ⟨2, by omega⟩
  let ik3 : Fin k := ⟨m - 2, by omega⟩
  let ik2 : Fin k := ⟨m - 1, by omega⟩
  let ik1 : Fin k := ⟨m, by omega⟩
  let d0 : Fin 4 := 0; let d1 : Fin 4 := 1; let d2 : Fin 4 := 2; let d3 : Fin 4 := 3
  set a1 := f ik2 d1; set u0 := f ik1 d0; set u1 := f ik1 d1; set u2 := f ik1 d2
  set v1 := f i0 d1; set v2 := f i0 d2; set v3 := f i0 d3
  set q2 := f i1 d2; set q3 := f i1 d3; set a10 := f i2 d3
  have hD1 : M.IsBase {p, a1, u2, v3} := by
    have h := hfcol ik3; rw [range_diag4 (by omega)] at h
    have e0 : (⟨(ik3.val + 0) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ik3 := Fin.ext (Nat.mod_eq_of_lt (by omega))
    have e1 : (⟨(ik3.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ik2 :=
      Fin.ext (by dsimp [ik3, ik2, k]; rw [show m - 2 + 1 = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
    have e2 : (⟨(ik3.val + 2) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ik1 :=
      Fin.ext (by dsimp [ik3, ik1, k]; rw [show m - 2 + 2 = m by omega]; exact Nat.mod_eq_of_lt (by omega))
    have e3 : (⟨(ik3.val + 3) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i0 :=
      Fin.ext (by dsimp [ik3, i0, k]; rw [show m - 2 + 3 = m + 1 by omega, Nat.mod_self])
    rw [e0, e1, e2, e3, hp_eq ik3 (by dsimp [ik3]; omega)] at h; exact h
  have hD2 : M.IsBase {p, u1, v2, q3} := by
    have h := hfcol ik2; rw [range_diag4 (by omega)] at h
    have e0 : (⟨(ik2.val + 0) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ik2 := Fin.ext (Nat.mod_eq_of_lt (by omega))
    have e1 : (⟨(ik2.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ik1 :=
      Fin.ext (by dsimp [ik2, ik1, k]; rw [show m - 1 + 1 = m by omega]; exact Nat.mod_eq_of_lt (by omega))
    have e2 : (⟨(ik2.val + 2) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i0 :=
      Fin.ext (by dsimp [ik2, i0, k]; rw [show m - 1 + 2 = m + 1 by omega, Nat.mod_self])
    have e3 : (⟨(ik2.val + 3) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i1 :=
      Fin.ext (by dsimp [ik2, i1, k]; rw [show m - 1 + 3 = 1 + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
    rw [e0, e1, e2, e3, hp_eq ik2 (by dsimp [ik2]; omega)] at h; exact h
  have hD3 : M.IsBase {u0, v1, q2, a10} := by
    have h := hfcol ik1; rw [range_diag4 (by omega)] at h
    have e0 : (⟨(ik1.val + 0) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ik1 := Fin.ext (Nat.mod_eq_of_lt (by omega))
    have e1 : (⟨(ik1.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i0 :=
      Fin.ext (by dsimp [ik1, i0, k]; rw [Nat.mod_self])
    have e2 : (⟨(ik1.val + 2) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i1 :=
      Fin.ext (by dsimp [ik1, i1, k]; rw [show m + 2 = 1 + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
    have e3 : (⟨(ik1.val + 3) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i2 :=
      Fin.ext (by dsimp [ik1, i2, k]; rw [show m + 3 = 2 + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
    rw [e0, e1, e2, e3] at h; exact h
  have hB0 : M.IsBase {p, v1, v2, v3} := by
    have hr := (hfrow i0).2; rw [range_fin4_eq, hp_eq i0 (by dsimp [i0]; omega)] at hr
    rw [hr]; exact hB ⟨0, by omega⟩
  have hrow_ind : ∀ i : Fin k, M.Indep (Set.range (f i)) := fun i => (hfrow i).2.symm ▸ (hB ⟨i.val, by omega⟩).indep
  have hu_ind : Indep3 M u0 u1 u2 :=
    ⟨(hrow_ind ik1).subset (by rintro _ (rfl | rfl | rfl); exact ⟨d0, rfl⟩; exact ⟨d1, rfl⟩; exact ⟨d2, rfl⟩),
     fun h => absurd ((hfrow ik1).1 h) (by decide),
     fun h => absurd ((hfrow ik1).1 h) (by decide),
     fun h => absurd ((hfrow ik1).1 h) (by decide)⟩
  have hq_ind : Indep3 M p q2 q3 := by
    rw [← hp_eq i1 (by dsimp [i1]; omega)]
    exact ⟨(hrow_ind i1).subset (by rintro _ (rfl | rfl | rfl); exact ⟨d0, rfl⟩; exact ⟨d2, rfl⟩; exact ⟨d3, rfl⟩),
      fun h => absurd ((hfrow i1).1 h) (by decide),
      fun h => absurd ((hfrow i1).1 h) (by decide),
      fun h => absurd ((hfrow i1).1 h) (by decide)⟩
  obtain ⟨u0', u1', u2', v1', v2', v3', q2', q3', x0, x1, x2, x3,
    hu_eq, hv_eq, hq_eq, hx_eq, hN0, hN1, hN2, hN3⟩ :=
    hP2 p a1 u0 u1 u2 v1 v2 v3 q2 q3 a10 (B ⟨k, by omega⟩) hD1 hD2 hD3 (hB ⟨k, by omega⟩) hB0 hu_ind hq_ind
  -- Cell-disjoint updates: row ik1 (= m, UNPINNED) cols 0,1,2; row i0 cols 1,2,3; row i1 cols 2,3
  let f1 : Fin k → Fin 4 → α := fun i d =>
    if i = ik1 then if d = d0 then u0' else if d = d1 then u1' else if d = d2 then u2' else f i d else f i d
  let f2 : Fin k → Fin 4 → α := fun i d =>
    if i = i0 then if d = d1 then v1' else if d = d2 then v2' else if d = d3 then v3' else f1 i d else f1 i d
  let f3 : Fin k → Fin 4 → α := fun i d =>
    if i = i1 then if d = d2 then q2' else if d = d3 then q3' else f2 i d else f2 i d
  let f' : Fin (m + 2) → Fin 4 → α := fun i d =>
    if hi : i.val < k then f3 ⟨i.val, hi⟩ d
    else match d.val with | 0 => x0 | 1 => x1 | 2 => x2 | _ => x3
  have hr1 : ∀ i, Set.range (f1 i) = Set.range (f i) := by
    intro i; by_cases hi : i = ik1
    · subst hi; rw [range_fin4_eq, range_fin4_eq]
      change ({f1 ik1 d0, f1 ik1 d1, f1 ik1 d2, f1 ik1 d3} : Set α) = {f ik1 d0, f ik1 d1, f ik1 d2, f ik1 d3}
      have c0 : f1 ik1 d0 = u0' := by simp [f1]
      have c1 : f1 ik1 d1 = u1' := by simp [f1, d0, d1]
      have c2 : f1 ik1 d2 = u2' := by simp [f1, d0, d1, d2]
      have c3 : f1 ik1 d3 = f ik1 d3 := by simp [f1, d0, d1, d2, d3]
      rw [c0, c1, c2, c3, quad_union31, quad_union31, hu_eq]
    · simp [f1, hi]
  have hr2 : ∀ i, Set.range (f2 i) = Set.range (f1 i) := by
    intro i; by_cases hi : i = i0
    · subst hi; rw [range_fin4_eq, range_fin4_eq]
      have hne : i0 ≠ ik1 := fun h => by have := congrArg Fin.val h; dsimp [i0, ik1] at this; omega
      have hf1 : ∀ d, f1 i0 d = f i0 d := fun d => by simp [f1, hne]
      change ({f2 i0 d0, f2 i0 d1, f2 i0 d2, f2 i0 d3} : Set α) = {f1 i0 d0, f1 i0 d1, f1 i0 d2, f1 i0 d3}
      have c0 : f2 i0 d0 = f1 i0 d0 := by simp [f2, d0, d1, d2, d3]
      have c1 : f2 i0 d1 = v1' := by simp [f2]
      have c2 : f2 i0 d2 = v2' := by simp [f2, d1, d2]
      have c3 : f2 i0 d3 = v3' := by simp [f2, d1, d2, d3]
      rw [c0, c1, c2, c3, hf1 d1, hf1 d2, hf1 d3, quad_union13, quad_union13, hv_eq]
    · simp [f2, hi]
  have hr3 : ∀ i, Set.range (f3 i) = Set.range (f2 i) := by
    intro i; by_cases hi : i = i1
    · subst hi; rw [range_fin4_eq, range_fin4_eq]
      have hne0 : i1 ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [i1, i0] at this; omega
      have hne1 : i1 ≠ ik1 := fun h => by have := congrArg Fin.val h; dsimp [i1, ik1] at this; omega
      have hf2_2 : f2 i1 d2 = q2 := by simp [f2, f1, hne0, hne1, q2]
      have hf2_3 : f2 i1 d3 = q3 := by simp [f2, f1, hne0, hne1, q3]
      change ({f3 i1 d0, f3 i1 d1, f3 i1 d2, f3 i1 d3} : Set α) = {f2 i1 d0, f2 i1 d1, f2 i1 d2, f2 i1 d3}
      have c0 : f3 i1 d0 = f2 i1 d0 := by simp [f3, d0, d2, d3]
      have c1 : f3 i1 d1 = f2 i1 d1 := by simp [f3, d1, d2, d3]
      have c2 : f3 i1 d2 = q2' := by simp [f3]
      have c3 : f3 i1 d3 = q3' := by simp [f3, d2, d3]
      rw [c0, c1, c2, c3, hf2_2, hf2_3, quad_union22, quad_union22, hq_eq]
    · simp [f3, hi]
  have hf'row : ∀ i, Set.range (f' i) = B i := by
    intro i; by_cases hi : i.val < k
    · have hfeq : f' i = f3 ⟨i.val, hi⟩ := by funext d; simp [f', hi]
      rw [hfeq, hr3, hr2, hr1, (hfrow ⟨i.val, hi⟩).2]
    · have hik : i = ⟨k, by omega⟩ := Fin.ext (by have := i.isLt; dsimp [k]; omega)
      rw [hik, range_fin4_eq]
      have heq : ({f' ⟨k, by omega⟩ 0, f' ⟨k, by omega⟩ 1, f' ⟨k, by omega⟩ 2, f' ⟨k, by omega⟩ 3} : Set α) =
          {x0, x1, x2, x3} := by simp [f']
      rw [heq, hx_eq]
  have hf3_0 : ∀ i : Fin k, i.val < m → f3 i d0 = p := fun i hi => by
    have hne : i ≠ ik1 := fun h => by have := congrArg Fin.val h; dsimp [ik1] at this; omega
    have h01 : d0 ≠ d1 := by decide
    have h02 : d0 ≠ d2 := by decide
    have h03 : d0 ≠ d3 := by decide
    simp only [f3, f2, f1, hne, h01, h02, h03, ite_false, ite_self]
    exact hp_eq i hi
  refine ⟨f', fun i => ⟨injective_of_range_encard (hf'row i) ((hB i).encard_eq_eRank.trans hM), hf'row i⟩,
    fun _ i hi => by dsimp only [f']; rw [dite_eq_left (by omega)]; exact hf3_0 ⟨i.val, by omega⟩ hi, fun j => ?_⟩
  have hne_0_1 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have hne_2_0 : i2 ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [i2, i0] at this; omega
  have hne_2_1 : i2 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i2, i1] at this; omega
  have hne_k1_0 : ik1 ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [ik1, i0] at this; omega
  have hne_k1_1 : ik1 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [ik1, i1] at this; omega
  have hne_k2_0 : ik2 ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [ik2, i0] at this; omega
  have hne_k2_k1 : ik2 ≠ ik1 := fun h => by have := congrArg Fin.val h; dsimp [ik2, ik1] at this; omega
  by_cases hj_old : j.val + 3 < k
  · let j0 : Fin k := ⟨j.val, by omega⟩
    have heq : Set.range (fun d : Fin 4 =>
        f' ⟨(j.val + d.val) % (m + 2), Nat.mod_lt _ (by omega)⟩ d) =
        Set.range (fun d : Fin 4 => f ⟨(j0.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ d) := by
      congr 1; funext d
      have hmod1 : (j.val + d.val) % (m + 2) = j.val + d.val := Nat.mod_eq_of_lt (by have := d.isLt; omega)
      have hmod2 : (j0.val + d.val) % k = j.val + d.val := Nat.mod_eq_of_lt (by dsimp [j0]; have := d.isLt; omega)
      have hlt_jd : j.val + d.val < k := by have := d.isLt; omega
      simp only [f', hmod1, hlt_jd, ↓reduceDIte, hmod2]
      set r : Fin k := ⟨j.val + d.val, hlt_jd⟩
      fin_cases d
      · have hr_k1 : r ≠ ik1 := fun h => by have := congrArg Fin.val h; dsimp [r, ik1, k] at this; omega
        simp [f3, f2, f1, hr_k1, d0, d1, d2, d3]
      · have hr_0 : r ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [r, i0] at this; omega
        have hr_k1 : r ≠ ik1 := fun h => by have := congrArg Fin.val h; dsimp [r, ik1, k] at this; omega
        simp [f3, f2, f1, hr_0, hr_k1, d0, d1, d2, d3]
      · have hr_0 : r ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [r, i0] at this; omega
        have hr_1 : r ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [r, i1] at this; omega
        have hr_k1 : r ≠ ik1 := fun h => by have := congrArg Fin.val h; dsimp [r, ik1, k] at this; omega
        simp [f3, f2, f1, hr_0, hr_1, hr_k1, d0, d1, d2, d3]
      · have hr_0 : r ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [r, i0] at this; omega
        have hr_1 : r ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [r, i1] at this; omega
        simp [f3, f2, f1, hr_0, hr_1, d0, d1, d2, d3]
    rw [heq]; exact hfcol j0
  · rw [range_diag4 (by omega)]
    have hj_cases : j.val = m - 2 ∨ j.val = m - 1 ∨ j.val = m ∨ j.val = m + 1 := by
      have := j.isLt; dsimp [k] at hj_old; omega
    rcases hj_cases with hj | hj | hj | hj
    · have e0 : (⟨(j.val + 0) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = ⟨m - 2, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj]; exact Nat.mod_eq_of_lt (by omega))
      have e1 : (⟨(j.val + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = ⟨m - 1, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m - 2 + 1 = m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
      have e2 : (⟨(j.val + 2) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = ⟨m, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m - 2 + 2 = m by omega]; exact Nat.mod_eq_of_lt (by omega))
      have e3 : (⟨(j.val + 3) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = ⟨m + 1, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m - 2 + 3 = m + 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
      rw [e0, e1, e2, e3]
      have c0 : f' ⟨m - 2, by omega⟩ 0 = p := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; exact hf3_0 ik3 (by dsimp [ik3]; omega)
      have c1 : f' ⟨m - 1, by omega⟩ 1 = a1 := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; change f3 ik2 d1 = a1
        simp [f3, f2, f1, hne_k2_0, hne_k2_k1, a1, d1, d2, d3]
      have c2 : f' ⟨m, by omega⟩ 2 = u2' := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; change f3 ik1 d2 = u2'
        simp [f3, f2, f1, hne_k1_1, hne_k1_0, d0, d1, d2, d3]
      have c3 : f' ⟨m + 1, by omega⟩ 3 = x3 := by simp [f', k]
      rw [c0, c1, c2, c3]; exact hN0
    · have e0 : (⟨(j.val + 0) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = ⟨m - 1, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj]; exact Nat.mod_eq_of_lt (by omega))
      have e1 : (⟨(j.val + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = ⟨m, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m - 1 + 1 = m by omega]; exact Nat.mod_eq_of_lt (by omega))
      have e2 : (⟨(j.val + 2) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = ⟨m + 1, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m - 1 + 2 = m + 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
      have e3 : (⟨(j.val + 3) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m - 1 + 3 = m + 2 by omega, Nat.mod_self])
      rw [e0, e1, e2, e3]
      have c0 : f' ⟨m - 1, by omega⟩ 0 = p := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; exact hf3_0 ik2 (by dsimp [ik2]; omega)
      have c1 : f' ⟨m, by omega⟩ 1 = u1' := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; change f3 ik1 d1 = u1'
        simp [f3, f2, f1, hne_k1_0, d0, d1, d2, d3]
      have c2 : f' ⟨m + 1, by omega⟩ 2 = x2 := by simp [f', k]
      have c3 : f' ⟨0, by omega⟩ 3 = v3' := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; change f3 i0 d3 = v3'
        simp [f3, f2, hne_0_1, d1, d2, d3]
      rw [c0, c1, c2, c3, quad_swap34]; exact hN1
    · have e0 : (⟨(j.val + 0) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = ⟨m, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj]; exact Nat.mod_eq_of_lt (by omega))
      have e1 : (⟨(j.val + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = ⟨m + 1, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj]; exact Nat.mod_eq_of_lt (by omega))
      have e2 : (⟨(j.val + 2) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, Nat.mod_self])
      have e3 : (⟨(j.val + 3) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = ⟨1, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m + 3 = 1 + (m + 2) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
      rw [e0, e1, e2, e3]
      have c0 : f' ⟨m, by omega⟩ 0 = u0' := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; change f3 ik1 d0 = u0'
        simp [f3, f2, f1, d0, d1, d2, d3]
      have c1 : f' ⟨m + 1, by omega⟩ 1 = x1 := by simp [f', k]
      have c2 : f' ⟨0, by omega⟩ 2 = v2' := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; change f3 i0 d2 = v2'
        simp [f3, f2, hne_0_1, d1, d2, d3]
      have c3 : f' ⟨1, by omega⟩ 3 = q3' := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; change f3 i1 d3 = q3'
        simp [f3, d2, d3]
      rw [c0, c1, c2, c3, quad_perm_1342]; exact hN2
    · have e0 : (⟨(j.val + 0) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = ⟨m + 1, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj]; exact Nat.mod_eq_of_lt (by omega))
      have e1 : (⟨(j.val + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, Nat.mod_self])
      have e2 : (⟨(j.val + 2) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = ⟨1, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m + 1 + 2 = 1 + (m + 2) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
      have e3 : (⟨(j.val + 3) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = ⟨2, by omega⟩ :=
        Fin.ext (by dsimp; rw [hj, show m + 1 + 3 = 2 + (m + 2) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
      rw [e0, e1, e2, e3]
      have c0 : f' ⟨m + 1, by omega⟩ 0 = x0 := by simp [f', k]
      have c1 : f' ⟨0, by omega⟩ 1 = v1' := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; change f3 i0 d1 = v1'
        simp [f3, f2, d1, d2, d3]
      have c2 : f' ⟨1, by omega⟩ 2 = q2' := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; change f3 i1 d2 = q2'
        simp [f3, d2, d3]
      have c3 : f' ⟨2, by omega⟩ 3 = a10 := by
        dsimp only [f']; rw [dite_eq_left (by omega)]; change f3 i2 d3 = a10
        simp [f3, f2, f1, hne_2_1, hne_2_0, a10, d0, d1, d2, d3]
      rw [c0, c1, c2, c3]; exact hN3

/-- Helper: inductive extension from `k₀ ≥ m + 2` (with `k₀ ≥ 4`) to any `k ≥ k₀` via `Rank4BasisInsertion`. -/
private lemma rank4_pinned_induct_tail {M : Matroid α} (hM : M.eRank = 4)
    (hins : Rank4BasisInsertion M) {m k0 k : ℕ} (hk0 : 4 ≤ k0) (hm : m + 2 ≤ k0) (hkk : k0 ≤ k) (p : α)
    (hbase : HasContiguousPinnedCyclicBand M 4 p k0 m) :
    HasContiguousPinnedCyclicBand M 4 p k m := by
  induction k, hkk using Nat.le_induction with
  | base => exact hbase
  | succ k hk ih =>
    intro B hB hpin
    obtain ⟨f, hfrow, hfpin, hfcol⟩ :=
      ih (fun i => B ⟨i.val, by omega⟩) (fun i => hB ⟨i.val, by omega⟩)
        (fun i hi => hpin ⟨i.val, by omega⟩ hi)
    obtain ⟨f', hf'sub, hf'k, hf'pin, hf'col⟩ :=
      rank4_insert_preserving_pins hM hins (by omega) (fun i => B ⟨i.val, by omega⟩)
        (fun i => hB ⟨i.val, by omega⟩) (B ⟨k, by omega⟩) (hB ⟨k, by omega⟩)
        f (fun i => (hfrow i).2) hfcol
    have hf'row : ∀ i, Set.range (f' i) = B i := fun i => by
      by_cases hi : i.val < k
      · exact hf'sub ⟨i.val, hi⟩
      · have hik : i = ⟨k, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega); rw [hik]; exact hf'k
    refine ⟨f', fun i => ⟨injective_of_range_encard (hf'row i) ((hB i).encard_eq_eRank.trans hM), hf'row i⟩,
      fun _ i hi => ?_, hf'col⟩
    have hilt : i.val < k := by omega
    have hilt2 : i.val < k - 2 := by omega
    calc f' i 0 = f' ⟨i.val, by omega⟩ 0 := rfl
      _ = f ⟨i.val, hilt⟩ 0 := hf'pin ⟨i.val, hilt⟩ hilt2
      _ = p := hfpin (by decide) ⟨i.val, hilt⟩ hi

/-- **Theorem B3 (`rank4_pinned_cyclic_band`):**
For EVERY rank-4 matroid `M` (finite or infinite, simple or non-simple, representable or not),
every element `p`, every `k ≥ 4`, and every `m ≤ k`, `M` admits a contiguous `m`-pinned cyclic
4-band of length `k` at `p`, reduced formally to `Rank4LratBundle`. -/
theorem rank4_pinned_cyclic_band {M : Matroid α} (hM : M.eRank = 4) (hcert : Rank4LratBundle)
    {k m : ℕ} (hk : 4 ≤ k) (hm : m ≤ k) (p : α) :
    HasContiguousPinnedCyclicBand M 4 p k m := by
  have hins := rank4_insertion_of_unsat hcert.hIns hM
  -- Case 1: m = 0 (unpinned)
  by_cases hm0 : m = 0
  · subst hm0; intro B hB _
    obtain ⟨f, hrow, hcol⟩ := rank4_cyclic_band hM hcert (by omega) B hB
    exact ⟨f, hrow, fun _ i hi => absurd hi (Nat.not_lt_zero _), hcol⟩
  -- Case 2: m = k (all-pinned: 100% ANALYTIC via M / {p} + Rank-3 Cyclic Band!)
  by_cases hmk : m = k
  · subst hmk
    exact all_pinned_of_contract_cyclic_band hM (by decide) (by omega)
      (fun hp => rank3_cyclic_band (eRank_contract_singleton hp hM (by decide)) (by omega))
  -- Case 3: m = 1 (base k = 4 via 4×4 cyclic column shift, then induct k ≥ 4)
  by_cases hm1 : m = 1
  · subst hm1
    have hbase4 : HasContiguousPinnedCyclicBand M 4 p 4 1 := by
      intro B hB hpin
      obtain ⟨f, hfrow, hfcol⟩ := rank4_cyclic_band hM hcert (by decide) B hB
      have hp0 : p ∈ Set.range (f 0) := by rw [(hfrow 0).2]; exact hpin 0 (by decide)
      obtain ⟨c, hc⟩ := hp0
      let g : Fin 4 → Fin 4 → α := fun i d => f i ⟨(d.val + c.val) % 4, Nat.mod_lt _ (by decide)⟩
      have hgrow : ∀ i, Set.range (g i) = B i := by
        intro i; rw [← (hfrow i).2]; ext a; simp only [mem_range, g]
        constructor
        · rintro ⟨d, rfl⟩; exact ⟨_, rfl⟩
        · rintro ⟨u, rfl⟩
          refine ⟨⟨(u.val + 4 - c.val) % 4, Nat.mod_lt _ (by decide)⟩, ?_⟩
          congr 1; apply Fin.ext; dsimp; have := u.isLt; have := c.isLt; omega
      refine ⟨g, fun i => ⟨injective_of_range_encard (hgrow i) ((hB i).encard_eq_eRank.trans hM), hgrow i⟩,
        fun _ i hi => ?_, fun j => ?_⟩
      · have hi0 : i = 0 := Fin.ext (by dsimp at hi ⊢; omega)
        rw [hi0]; dsimp only [g]
        have hfin : (⟨(0 + c.val) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = c :=
          Fin.ext (by simp [Nat.mod_eq_of_lt c.isLt])
        rw [hfin, hc]
      · let j0 : Fin 4 := ⟨(j.val + 4 - c.val) % 4, Nat.mod_lt _ (by decide)⟩
        have hdiag : Set.range (fun d : Fin 4 =>
            g ⟨(j.val + d.val) % 4, Nat.mod_lt _ (by decide)⟩ d) =
            Set.range (fun u : Fin 4 =>
              f ⟨(j0.val + u.val) % 4, Nat.mod_lt _ (by decide)⟩ u) := by
          ext a; simp only [mem_range, g]
          constructor
          · rintro ⟨d, rfl⟩
            let u : Fin 4 := ⟨(d.val + c.val) % 4, Nat.mod_lt _ (by decide)⟩
            refine ⟨u, ?_⟩
            have h1 : (j0.val + u.val) % 4 = (j.val + d.val) % 4 := by
              dsimp only [j0, u]; have := j.isLt; have := c.isLt; have := d.isLt; omega
            congr 1; exact Fin.ext h1
          · rintro ⟨u, rfl⟩
            let d : Fin 4 := ⟨(u.val + 4 - c.val) % 4, Nat.mod_lt _ (by decide)⟩
            refine ⟨d, ?_⟩
            have h1 : (j.val + d.val) % 4 = (j0.val + u.val) % 4 := by
              dsimp only [j0, d]; have := j.isLt; have := c.isLt; have := u.isLt; omega
            have h2 : (d.val + c.val) % 4 = u.val := by
              dsimp only [d]; have := c.isLt; have := u.isLt; omega
            have hf1 : (⟨(j.val + d.val) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) =
                ⟨(j0.val + u.val) % 4, Nat.mod_lt _ (by decide)⟩ := Fin.ext h1
            have hf2 : (⟨(d.val + c.val) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = u := Fin.ext h2
            rw [hf1, hf2]
        rw [hdiag]; exact hfcol j0
    exact rank4_pinned_induct_tail hM hins (by decide) (by decide) hk p hbase4
  -- Case 4: m = 2 (P3 at k=3 -> P2 at k=4 -> 144-swap for all k ≥ 4)
  by_cases hm2 : m = 2
  · subst hm2
    have hk3 : HasContiguousPinnedCyclicBand M 4 p 3 2 :=
      rank4_p3_base hM (rank4_p3_of_unsat hcert.hP3 hM) p
    have hk4 : HasContiguousPinnedCyclicBand M 4 p 4 2 :=
      rank4_p2_step hM (rank4_p2_of_unsat hcert.hP2 hM) (by decide) p hk3
    exact rank4_pinned_induct_tail hM hins (by decide) (by decide) hk p hk4
  -- Case 5: 3 ≤ m ≤ k - 1 (M/{p} -> P1 at m+1 -> P2 at m+2 -> 144-swap for all k ≥ m+2)
  · have hm3 : 3 ≤ m := by omega
    have hkm1 : HasContiguousPinnedCyclicBand M 4 p (m + 1) m :=
      rank4_p1_step hM (rank4_p1_of_unsat hcert.hP1 hM) hm3 p
    by_cases hkeq : k = m + 1
    · subst hkeq; exact hkm1
    · have hkm2_le : m + 2 ≤ k := by omega
      have hkm2 : HasContiguousPinnedCyclicBand M 4 p (m + 2) m :=
        rank4_p2_step hM (rank4_p2_of_unsat hcert.hP2 hM) (by omega) p hkm1
      exact rank4_pinned_induct_tail hM hins (by omega) le_rfl hkm2_le p hkm2

/-- Unified cyclic-band theorem for all ranks `1 ≤ r ≤ 4` and `k ≥ r`. -/
theorem rank_le_four_cyclic_band {M : Matroid α} {r k : ℕ} (hcert : Rank4LratBundle)
    (hM : M.eRank = r) (hr1 : 1 ≤ r) (hr4 : r ≤ 4) (hrk : r ≤ k) :
    HasCyclicBand M r k := by
  by_cases h4 : r = 4
  · subst h4; exact rank4_cyclic_band hM hcert (by omega)
  · exact rank_le_three_cyclic_band hM hr1 (by omega) hrk

/-- Unified pinned cyclic-band theorem for ALL ranks `1 ≤ r ≤ 4`, `k ≥ r`, `m ≤ k`. -/
theorem rank_le_four_pinned_cyclic_band {M : Matroid α} {r k m : ℕ} (hcert : Rank4LratBundle)
    (hM : M.eRank = r) (hr1 : 1 ≤ r) (hr4 : r ≤ 4) (hrk : r ≤ k) (hm : m ≤ k) (p : α) :
    HasContiguousPinnedCyclicBand M r p k m := by
  by_cases h4 : r = 4
  · subst h4; exact rank4_pinned_cyclic_band hM hcert hrk hm p
  · exact rank_le_three_pinned_cyclic_band hM hr1 (by omega) hrk hm p

end TheoremB3

end Rota2Sum

end Papers.rota_2sum_rank5
