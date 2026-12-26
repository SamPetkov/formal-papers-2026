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

public import Papers.rota_2sum_rank5.Matroid2SumDefs

/-!
# Theorem B1: General-Rank Two-Sum Pinned Cyclic-Band Packing

Section 3 of `Matroid2SumCore`: `two_sum_pinned_cyclic_band_packing` and `twoSum_satisfiesRota`.
-/

namespace Papers.rota_2sum_rank5

@[expose] public section

open Set Matroid
open scoped BigOperators

namespace Rota2Sum

/-! ### Section 3: Theorem B1 — General-Rank 2-Sum Pinned Cyclic-Band Packing -/

section TheoremB1

private def twoSumPackingArray {α₁ α₂ : Type*} {r₁ r₂ k : ℕ}
    (P : Fin k → Prop) [DecidablePred P]
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (f₁ : Fin k → Fin r₁ → α₁) (f₂ : Fin k → Fin r₂ → α₂) :
    Fin k → Fin (r₁ + r₂ - 1) → α₁ ⊕ α₂ := fun i d =>
  if hlt : d.val < r₁ - 1 then
    Sum.inl (f₁ i ⟨r₁ - 1 - d.val,
      Nat.lt_of_le_of_lt (Nat.sub_le (r₁ - 1) d.val) (Nat.sub_lt hr₁ Nat.zero_lt_one)⟩)
  else if _heq : d.val = r₁ - 1 then
    if P i then Sum.inl (f₁ i ⟨0, hr₁⟩) else Sum.inr (f₂ i ⟨0, hr₂⟩)
  else
    Sum.inr (f₂ i ⟨d.val - (r₁ - 1),
      Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt)
        (Nat.lt_of_lt_of_eq d.isLt (Nat.sub_add_comm hr₁))⟩)

private lemma twoSumPacking_mod_sub {r₁ r₂ k : ℕ}
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hk : r₁ + r₂ - 1 ≤ k)
    (s : Fin k) (u : Fin r₁) (hu : u.val ≥ 1) :
    (s.val + (r₁ - 1 - u.val)) % k =
      ((s.val + (r₁ - 1)) % k + k - u.val % k) % k := by
  have hu_lt : u.val < k := by omega
  rw [Nat.mod_eq_of_lt hu_lt]
  set a := s.val + (r₁ - 1)
  have hdiv : k * (a / k) + a % k = a := Nat.div_add_mod a k
  have h1 : a + k - u.val = k * (a / k) + (a % k + k - u.val) := by omega
  have h2 : a + k - u.val = (s.val + (r₁ - 1 - u.val)) + k := by omega
  calc (s.val + (r₁ - 1 - u.val)) % k
      = (s.val + (r₁ - 1 - u.val) + k) % k := (Nat.add_mod_right _ k).symm
    _ = (a + k - u.val) % k := by rw [← h2]
    _ = (k * (a / k) + (a % k + k - u.val)) % k := by rw [h1]
    _ = (a % k + k - u.val) % k := Nat.mul_add_mod k (a / k) _

private lemma twoSumPacking_mod_add {r₁ r₂ k : ℕ} (s : Fin k) (v : Fin r₂) :
    (s.val + (r₁ - 1 + v.val)) % k = ((s.val + (r₁ - 1)) % k + v.val) % k := by
  calc (s.val + (r₁ - 1 + v.val)) % k
      = (s.val + (r₁ - 1) + v.val) % k := by rw [Nat.add_assoc]
    _ = ((s.val + (r₁ - 1)) % k + v.val) % k :=
        (Nat.mod_add_mod (s.val + (r₁ - 1)) k v.val).symm

private lemma twoSumPacking_diag_pos {α₁ α₂ : Type*}
    (IsB₁ : Set α₁ → Prop) (p₁ : α₁) (IsB₂ : Set α₂ → Prop) (p₂ : α₂)
    {r₁ r₂ k : ℕ} (P : Fin k → Prop) [DecidablePred P]
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hk : r₁ + r₂ - 1 ≤ k)
    (f₁ : Fin k → Fin r₁ → α₁) (f₂ : Fin k → Fin r₂ → α₂)
    (hpin₂ : ∀ i : Fin k, P i → f₂ i ⟨0, hr₂⟩ = p₂)
    (hdiag₁ : ∀ j : Fin k,
      IsB₁ (Set.range (fun u : Fin r₁ =>
        f₁ ⟨(j.val + k - u.val % k) % k, Nat.mod_lt _ (by omega)⟩ u)))
    (hdiag₂ : ∀ j : Fin k,
      IsB₂ (Set.range (fun v : Fin r₂ =>
        f₂ ⟨(j.val + v.val) % k, Nat.mod_lt _ (by omega)⟩ v)))
    (s : Fin k) (hj : P ⟨(s.val + (r₁ - 1)) % k, Nat.mod_lt _ (by omega)⟩) :
    IsTwoSumBase IsB₁ p₁ IsB₂ p₂
      (Set.range (fun d : Fin (r₁ + r₂ - 1) =>
        twoSumPackingArray P hr₁ hr₂ f₁ f₂
          ⟨(s.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ d)) := by
  let j : Fin k := ⟨(s.val + (r₁ - 1)) % k, Nat.mod_lt _ (by omega)⟩
  let S : Set (α₁ ⊕ α₂) := Set.range (fun d : Fin (r₁ + r₂ - 1) =>
    twoSumPackingArray P hr₁ hr₂ f₁ f₂ ⟨(s.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ d)
  have hidx_eq : ∀ d : Fin (r₁ + r₂ - 1), d.val = r₁ - 1 →
      (⟨(s.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j :=
    fun d hd => Fin.ext (by dsimp [j]; rw [hd])
  left; constructor
  · have hset : {x | Sum.inl x ∈ S} = Set.range (fun u : Fin r₁ =>
        f₁ ⟨(j.val + k - u.val % k) % k, Nat.mod_lt _ (by omega)⟩ u) := by
      ext x; constructor
      · rintro ⟨d, hd⟩; dsimp only [twoSumPackingArray] at hd
        by_cases hlt : d.val < r₁ - 1
        · simp only [hlt, ↓reduceDIte] at hd; cases hd
          let u : Fin r₁ := ⟨r₁ - 1 - d.val, by omega⟩
          refine ⟨u, ?_⟩; dsimp only
          have hidx := twoSumPacking_mod_sub hr₁ hr₂ hk s u (by dsimp [u]; omega)
          have hd_eq : r₁ - 1 - u.val = d.val := by dsimp [u]; omega
          rw [hd_eq] at hidx
          have hfin : (⟨(j.val + k - u.val % k) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
              ⟨(s.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext hidx.symm
          rw [hfin]
        · by_cases heq : d.val = r₁ - 1
          · have hPj : P ⟨(s.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ := by
              rw [hidx_eq d heq]; exact hj
            rw [dite_eq_right hlt, dite_eq_left heq, ite_eq_left hPj] at hd; cases hd
            refine ⟨⟨0, hr₁⟩, ?_⟩; dsimp only
            have h0 : (j.val + k - 0 % k) % k = j.val := by
              simp [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
            have hfin : (⟨(j.val + k - 0 % k) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
                ⟨(s.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ :=
              (Fin.ext h0).trans (hidx_eq d heq).symm
            rw [hfin]
          · simp only [hlt, heq, ↓reduceDIte] at hd; cases hd
      · rintro ⟨u, rfl⟩
        by_cases hu0 : u.val = 0
        · refine ⟨⟨r₁ - 1, by omega⟩, ?_⟩; dsimp only [twoSumPackingArray]
          have h1 : ¬ (r₁ - 1 < r₁ - 1) := Nat.lt_irrefl _
          have h3 : P ⟨(s.val + (r₁ - 1)) % k, Nat.mod_lt _ (by omega)⟩ := hj
          simp only [h1, h3, ↓reduceDIte, ↓reduceIte]
          have h0 : (j.val + k - u.val % k) % k = j.val := by
            rw [hu0]; simp [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
          have hfin1 : (⟨(s.val + (r₁ - 1)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
              ⟨(j.val + k - u.val % k) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext h0.symm
          have hfin2 : (⟨0, hr₁⟩ : Fin r₁) = u := Fin.ext hu0.symm
          rw [hfin1, hfin2]
        · refine ⟨⟨r₁ - 1 - u.val, by omega⟩, ?_⟩; dsimp only [twoSumPackingArray]
          have hlt : r₁ - 1 - u.val < r₁ - 1 := by omega
          simp only [hlt, ↓reduceDIte]
          have hfin1 : (⟨(s.val + (r₁ - 1 - u.val)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
              ⟨(j.val + k - u.val % k) % k, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (twoSumPacking_mod_sub hr₁ hr₂ hk s u (by omega))
          have hfin2 : (⟨r₁ - 1 - (r₁ - 1 - u.val), by omega⟩ : Fin r₁) = u :=
            Fin.ext (by dsimp; omega)
          rw [hfin1, hfin2]
    rw [hset]; exact hdiag₁ j
  · have hset : insert p₂ {y | Sum.inr y ∈ S} = Set.range (fun v : Fin r₂ =>
        f₂ ⟨(j.val + v.val) % k, Nat.mod_lt _ (by omega)⟩ v) := by
      ext y; constructor
      · rintro (rfl | ⟨d, hd⟩)
        · refine ⟨⟨0, hr₂⟩, ?_⟩; dsimp only
          have hfin : (⟨(j.val + 0) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j :=
            Fin.ext (by simp [Nat.mod_eq_of_lt j.isLt])
          rw [hfin]; exact hpin₂ j hj
        · dsimp only [twoSumPackingArray] at hd
          by_cases hlt : d.val < r₁ - 1
          · simp only [hlt, ↓reduceDIte] at hd; cases hd
          · by_cases heq : d.val = r₁ - 1
            · have hPj : P ⟨(s.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ := by
                rw [hidx_eq d heq]; exact hj
              rw [dite_eq_right hlt, dite_eq_left heq, ite_eq_left hPj] at hd; cases hd
            · simp only [hlt, heq, ↓reduceDIte] at hd; cases hd
              let v : Fin r₂ := ⟨d.val - (r₁ - 1), by omega⟩
              refine ⟨v, ?_⟩; dsimp only
              have hidx := twoSumPacking_mod_add (r₁ := r₁) s v
              have hd_eq : r₁ - 1 + v.val = d.val := by dsimp [v]; omega
              rw [hd_eq] at hidx
              have hfin : (⟨(j.val + v.val) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
                  ⟨(s.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext hidx.symm
              rw [hfin]
      · rintro ⟨v, rfl⟩
        by_cases hv0 : v.val = 0
        · left; have hv_fin : v = ⟨0, hr₂⟩ := Fin.ext hv0
          rw [hv_fin]; dsimp only
          have hfin : (⟨(j.val + 0) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j :=
            Fin.ext (by simp [Nat.mod_eq_of_lt j.isLt])
          rw [hfin, hpin₂ j hj]
        · right; refine ⟨⟨r₁ - 1 + v.val, by omega⟩, ?_⟩; dsimp only [twoSumPackingArray]
          have h1 : ¬ (r₁ - 1 + v.val < r₁ - 1) := by omega
          have h2 : ¬ (r₁ - 1 + v.val = r₁ - 1) := by omega
          simp only [h1, h2, ↓reduceDIte]
          have hfin1 : (⟨(s.val + (r₁ - 1 + v.val)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
              ⟨(j.val + v.val) % k, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (twoSumPacking_mod_add (r₁ := r₁) s v)
          have hfin2 : (⟨r₁ - 1 + v.val - (r₁ - 1), by omega⟩ : Fin r₂) = v :=
            Fin.ext (by dsimp; omega)
          rw [hfin1, hfin2]
    rw [hset]; exact hdiag₂ j

private lemma twoSumPacking_diag_neg {α₁ α₂ : Type*}
    (IsB₁ : Set α₁ → Prop) (p₁ : α₁) (IsB₂ : Set α₂ → Prop) (p₂ : α₂)
    {r₁ r₂ k : ℕ} (P : Fin k → Prop) [DecidablePred P]
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hk : r₁ + r₂ - 1 ≤ k)
    (f₁ : Fin k → Fin r₁ → α₁) (f₂ : Fin k → Fin r₂ → α₂)
    (hpin₁ : ∀ i : Fin k, ¬ P i → f₁ i ⟨0, hr₁⟩ = p₁)
    (hdiag₁ : ∀ j : Fin k,
      IsB₁ (Set.range (fun u : Fin r₁ =>
        f₁ ⟨(j.val + k - u.val % k) % k, Nat.mod_lt _ (by omega)⟩ u)))
    (hdiag₂ : ∀ j : Fin k,
      IsB₂ (Set.range (fun v : Fin r₂ =>
        f₂ ⟨(j.val + v.val) % k, Nat.mod_lt _ (by omega)⟩ v)))
    (s : Fin k) (hj : ¬ P ⟨(s.val + (r₁ - 1)) % k, Nat.mod_lt _ (by omega)⟩) :
    IsTwoSumBase IsB₁ p₁ IsB₂ p₂
      (Set.range (fun d : Fin (r₁ + r₂ - 1) =>
        twoSumPackingArray P hr₁ hr₂ f₁ f₂
          ⟨(s.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ d)) := by
  let j : Fin k := ⟨(s.val + (r₁ - 1)) % k, Nat.mod_lt _ (by omega)⟩
  let S : Set (α₁ ⊕ α₂) := Set.range (fun d : Fin (r₁ + r₂ - 1) =>
    twoSumPackingArray P hr₁ hr₂ f₁ f₂ ⟨(s.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ d)
  have hidx_eq : ∀ d : Fin (r₁ + r₂ - 1), d.val = r₁ - 1 →
      (⟨(s.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j :=
    fun d hd => Fin.ext (by dsimp [j]; rw [hd])
  right; constructor
  · have hset : insert p₁ {x | Sum.inl x ∈ S} = Set.range (fun u : Fin r₁ =>
        f₁ ⟨(j.val + k - u.val % k) % k, Nat.mod_lt _ (by omega)⟩ u) := by
      ext x; constructor
      · rintro (rfl | ⟨d, hd⟩)
        · refine ⟨⟨0, hr₁⟩, ?_⟩; dsimp only
          have hfin : (⟨(j.val + k - 0 % k) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j :=
            Fin.ext (by simp [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt])
          rw [hfin]; exact hpin₁ j hj
        · dsimp only [twoSumPackingArray] at hd
          by_cases hlt : d.val < r₁ - 1
          · simp only [hlt, ↓reduceDIte] at hd; cases hd
            let u : Fin r₁ := ⟨r₁ - 1 - d.val, by omega⟩
            refine ⟨u, ?_⟩; dsimp only
            have hidx := twoSumPacking_mod_sub hr₁ hr₂ hk s u (by dsimp [u]; omega)
            have hd_eq : r₁ - 1 - u.val = d.val := by dsimp [u]; omega
            rw [hd_eq] at hidx
            have hfin : (⟨(j.val + k - u.val % k) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
                ⟨(s.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext hidx.symm
            rw [hfin]
          · by_cases heq : d.val = r₁ - 1
            · have hPj : ¬ P ⟨(s.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ := by
                rw [hidx_eq d heq]; exact hj
              rw [dite_eq_right hlt, dite_eq_left heq, ite_eq_right hPj] at hd; cases hd
            · simp only [hlt, heq, ↓reduceDIte] at hd; cases hd
      · rintro ⟨u, rfl⟩
        by_cases hu0 : u.val = 0
        · left; have hu_fin : u = ⟨0, hr₁⟩ := Fin.ext hu0
          rw [hu_fin]; dsimp only
          have hfin : (⟨(j.val + k - 0 % k) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j :=
            Fin.ext (by simp [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt])
          rw [hfin, hpin₁ j hj]
        · right; refine ⟨⟨r₁ - 1 - u.val, by omega⟩, ?_⟩; dsimp only [twoSumPackingArray]
          have hlt : r₁ - 1 - u.val < r₁ - 1 := by omega
          simp only [hlt, ↓reduceDIte]
          have hfin1 : (⟨(s.val + (r₁ - 1 - u.val)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
              ⟨(j.val + k - u.val % k) % k, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (twoSumPacking_mod_sub hr₁ hr₂ hk s u (by omega))
          have hfin2 : (⟨r₁ - 1 - (r₁ - 1 - u.val), by omega⟩ : Fin r₁) = u :=
            Fin.ext (by dsimp; omega)
          rw [hfin1, hfin2]
    rw [hset]; exact hdiag₁ j
  · have hset : {y | Sum.inr y ∈ S} = Set.range (fun v : Fin r₂ =>
        f₂ ⟨(j.val + v.val) % k, Nat.mod_lt _ (by omega)⟩ v) := by
      ext y; constructor
      · rintro ⟨d, hd⟩; dsimp only [twoSumPackingArray] at hd
        by_cases hlt : d.val < r₁ - 1
        · simp only [hlt, ↓reduceDIte] at hd; cases hd
        · by_cases heq : d.val = r₁ - 1
          · have hPj : ¬ P ⟨(s.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ := by
              rw [hidx_eq d heq]; exact hj
            rw [dite_eq_right hlt, dite_eq_left heq, ite_eq_right hPj] at hd; cases hd
            refine ⟨⟨0, hr₂⟩, ?_⟩; dsimp only
            have h0 : (j.val + 0) % k = j.val := by simp [Nat.mod_eq_of_lt j.isLt]
            have hfin : (⟨(j.val + 0) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
                ⟨(s.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ :=
              (Fin.ext h0).trans (hidx_eq d heq).symm
            rw [hfin]
          · simp only [hlt, heq, ↓reduceDIte] at hd; cases hd
            let v : Fin r₂ := ⟨d.val - (r₁ - 1), by omega⟩
            refine ⟨v, ?_⟩; dsimp only
            have hidx := twoSumPacking_mod_add (r₁ := r₁) s v
            have hd_eq : r₁ - 1 + v.val = d.val := by dsimp [v]; omega
            rw [hd_eq] at hidx
            have hfin : (⟨(j.val + v.val) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
                ⟨(s.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext hidx.symm
            rw [hfin]
      · rintro ⟨v, rfl⟩
        by_cases hv0 : v.val = 0
        · refine ⟨⟨r₁ - 1, by omega⟩, ?_⟩; dsimp only [twoSumPackingArray]
          have h1 : ¬ (r₁ - 1 < r₁ - 1) := Nat.lt_irrefl _
          have h3 : ¬ P ⟨(s.val + (r₁ - 1)) % k, Nat.mod_lt _ (by omega)⟩ := hj
          simp only [h1, h3, ↓reduceDIte, ↓reduceIte]
          have h0 : (j.val + v.val) % k = j.val := by
            rw [hv0]; simp [Nat.mod_eq_of_lt j.isLt]
          have hfin1 : (⟨(s.val + (r₁ - 1)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
              ⟨(j.val + v.val) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext h0.symm
          have hfin2 : (⟨0, hr₂⟩ : Fin r₂) = v := Fin.ext hv0.symm
          rw [hfin1, hfin2]
        · refine ⟨⟨r₁ - 1 + v.val, by omega⟩, ?_⟩; dsimp only [twoSumPackingArray]
          have h1 : ¬ (r₁ - 1 + v.val < r₁ - 1) := by omega
          have h2 : ¬ (r₁ - 1 + v.val = r₁ - 1) := by omega
          simp only [h1, h2, ↓reduceDIte]
          have hfin1 : (⟨(s.val + (r₁ - 1 + v.val)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
              ⟨(j.val + v.val) % k, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (twoSumPacking_mod_add (r₁ := r₁) s v)
          have hfin2 : (⟨r₁ - 1 + v.val - (r₁ - 1), by omega⟩ : Fin r₂) = v :=
            Fin.ext (by dsimp; omega)
          rw [hfin1, hfin2]
    rw [hset]; exact hdiag₂ j

private lemma twoSumPacking_row_inj {α₁ α₂ : Type*} {r₁ r₂ k : ℕ}
    (P : Fin k → Prop) [DecidablePred P] (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (f₁ : Fin k → Fin r₁ → α₁) (f₂ : Fin k → Fin r₂ → α₂)
    (hinj₁ : ∀ i : Fin k, Function.Injective (f₁ i))
    (hinj₂ : ∀ i : Fin k, Function.Injective (f₂ i)) (i : Fin k) :
    Function.Injective (twoSumPackingArray P hr₁ hr₂ f₁ f₂ i) := by
  intro d₁ d₂ hEq
  dsimp only [twoSumPackingArray] at hEq
  split_ifs at hEq with h1 h2 h3 h4 h5 h6 h7 h8
  all_goals
    first
    | exact Fin.ext (by omega)
    | (have h := congrArg Fin.val (hinj₁ i (Sum.inl.inj hEq))
       dsimp at h; exact Fin.ext (by omega))
    | (have h := congrArg Fin.val (hinj₂ i (Sum.inr.inj hEq))
       dsimp at h; exact Fin.ext (by omega))

private lemma twoSumPacking_row_range_pos {α₁ α₂ : Type*} {r₁ r₂ k : ℕ}
    (p₂ : α₂) (P : Fin k → Prop) [DecidablePred P] (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (f₁ : Fin k → Fin r₁ → α₁) (f₂ : Fin k → Fin r₂ → α₂)
    (hinj₂ : ∀ i : Fin k, Function.Injective (f₂ i))
    (hpin₂ : ∀ i : Fin k, P i → f₂ i ⟨0, hr₂⟩ = p₂) (i : Fin k) (hi : P i) :
    Set.range (twoSumPackingArray P hr₁ hr₂ f₁ f₂ i) =
      (Sum.inl '' Set.range (f₁ i)) ∪ (Sum.inr '' (Set.range (f₂ i) \ {p₂})) := by
  ext z; constructor
  · rintro ⟨d, rfl⟩; dsimp only [twoSumPackingArray]
    split_ifs with hlt heq
    · left; exact ⟨_, ⟨_, rfl⟩, rfl⟩
    · left; exact ⟨_, ⟨_, rfl⟩, rfl⟩
    · right
      refine ⟨f₂ i ⟨d.val - (r₁ - 1), by omega⟩, ⟨⟨_, rfl⟩, ?_⟩, rfl⟩
      intro hne
      rw [Set.mem_singleton_iff, ← hpin₂ i hi] at hne
      have h := congrArg Fin.val (hinj₂ i hne); dsimp at h; omega
  · rintro (⟨x, ⟨u, rfl⟩, rfl⟩ | ⟨y, ⟨⟨v, rfl⟩, hne⟩, rfl⟩)
    · by_cases hu : u.val = 0
      · refine ⟨⟨r₁ - 1, by omega⟩, ?_⟩; dsimp only [twoSumPackingArray]
        have h1 : ¬ (r₁ - 1 < r₁ - 1) := Nat.lt_irrefl _
        have huf : u = ⟨0, hr₁⟩ := Fin.ext hu
        simp only [h1, hi, ↓reduceDIte, ↓reduceIte, huf]
      · refine ⟨⟨r₁ - 1 - u.val, by omega⟩, ?_⟩; dsimp only [twoSumPackingArray]
        have hlt : r₁ - 1 - u.val < r₁ - 1 := by omega
        simp only [hlt, ↓reduceDIte]
        have hfin : (⟨r₁ - 1 - (r₁ - 1 - u.val), by omega⟩ : Fin r₁) = u :=
          Fin.ext (by dsimp; omega)
        rw [hfin]
    · have hv : v.val ≠ 0 := by
        intro hv0; apply hne
        have hvf : v = ⟨0, hr₂⟩ := Fin.ext hv0
        rw [hvf, hpin₂ i hi]; exact Set.mem_singleton p₂
      refine ⟨⟨r₁ - 1 + v.val, by omega⟩, ?_⟩; dsimp only [twoSumPackingArray]
      have h1 : ¬ (r₁ - 1 + v.val < r₁ - 1) := by omega
      have h2 : ¬ (r₁ - 1 + v.val = r₁ - 1) := by omega
      simp only [h1, h2, ↓reduceDIte]
      have hfin : (⟨r₁ - 1 + v.val - (r₁ - 1), by omega⟩ : Fin r₂) = v :=
        Fin.ext (by dsimp; omega)
      rw [hfin]

private lemma twoSumPacking_row_range_neg {α₁ α₂ : Type*} {r₁ r₂ k : ℕ}
    (p₁ : α₁) (P : Fin k → Prop) [DecidablePred P] (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (f₁ : Fin k → Fin r₁ → α₁) (f₂ : Fin k → Fin r₂ → α₂)
    (hinj₁ : ∀ i : Fin k, Function.Injective (f₁ i))
    (hpin₁ : ∀ i : Fin k, ¬ P i → f₁ i ⟨0, hr₁⟩ = p₁) (i : Fin k) (hi : ¬ P i) :
    Set.range (twoSumPackingArray P hr₁ hr₂ f₁ f₂ i) =
      (Sum.inl '' (Set.range (f₁ i) \ {p₁})) ∪ (Sum.inr '' Set.range (f₂ i)) := by
  ext z; constructor
  · rintro ⟨d, rfl⟩; dsimp only [twoSumPackingArray]
    split_ifs with hlt heq
    · left
      refine ⟨f₁ i ⟨r₁ - 1 - d.val, by omega⟩, ⟨⟨_, rfl⟩, ?_⟩, rfl⟩
      intro hne
      rw [Set.mem_singleton_iff, ← hpin₁ i hi] at hne
      have h := congrArg Fin.val (hinj₁ i hne); dsimp at h; omega
    · right; exact ⟨_, ⟨_, rfl⟩, rfl⟩
    · right; exact ⟨_, ⟨_, rfl⟩, rfl⟩
  · rintro (⟨x, ⟨⟨u, rfl⟩, hne⟩, rfl⟩ | ⟨y, ⟨v, rfl⟩, rfl⟩)
    · have hu : u.val ≠ 0 := by
        intro hu0; apply hne
        have huf : u = ⟨0, hr₁⟩ := Fin.ext hu0
        rw [huf, hpin₁ i hi]; exact Set.mem_singleton p₁
      refine ⟨⟨r₁ - 1 - u.val, by omega⟩, ?_⟩; dsimp only [twoSumPackingArray]
      have hlt : r₁ - 1 - u.val < r₁ - 1 := by omega
      simp only [hlt, ↓reduceDIte]
      have hfin : (⟨r₁ - 1 - (r₁ - 1 - u.val), by omega⟩ : Fin r₁) = u :=
        Fin.ext (by dsimp; omega)
      rw [hfin]
    · by_cases hv : v.val = 0
      · refine ⟨⟨r₁ - 1, by omega⟩, ?_⟩; dsimp only [twoSumPackingArray]
        have h1 : ¬ (r₁ - 1 < r₁ - 1) := Nat.lt_irrefl _
        have hvf : v = ⟨0, hr₂⟩ := Fin.ext hv
        simp only [h1, hi, ↓reduceDIte, ↓reduceIte, hvf]
      · refine ⟨⟨r₁ - 1 + v.val, by omega⟩, ?_⟩; dsimp only [twoSumPackingArray]
        have h1 : ¬ (r₁ - 1 + v.val < r₁ - 1) := by omega
        have h2 : ¬ (r₁ - 1 + v.val = r₁ - 1) := by omega
        simp only [h1, h2, ↓reduceDIte]
        have hfin : (⟨r₁ - 1 + v.val - (r₁ - 1), by omega⟩ : Fin r₂) = v :=
          Fin.ext (by dsimp; omega)
        rw [hfin]

/-- **Theorem B1 (General Arbitrary-Subset Form, Warning-Free):**
Given any `r₁, r₂ ≥ 1`, `k ≥ r₁ + r₂ - 1`, any predicate `P : Fin k → Prop` (identifying Type-I
rows vs Type-II rows), a backward cyclic band `f₁` pinned to `p₁` on `¬ P i`, and a forward
cyclic band `f₂` pinned to `p₂` on `P i`, the assembled `k × (r₁ + r₂ - 1)` array `g` satisfies:
1. Every cyclic `(r₁ + r₂ - 1)`-diagonal of `g` satisfies `IsTwoSumBase IsB₁ p₁ IsB₂ p₂`;
2. Every row of `g` is injective;
3. Every Type-I row (`P i`) has exact range
   `(Sum.inl '' range (f₁ i)) ∪ (Sum.inr '' (range (f₂ i) \ {p₂}))`,
   and every Type-II row (`¬ P i`) has exact range
   `(Sum.inl '' (range (f₁ i) \ {p₁})) ∪ (Sum.inr '' range (f₂ i))`. -/
theorem two_sum_arbitrary_pinned_packing
    {α₁ α₂ : Type*}
    (IsB₁ : Set α₁ → Prop) (p₁ : α₁)
    (IsB₂ : Set α₂ → Prop) (p₂ : α₂)
    {r₁ r₂ k : ℕ}
    (P : Fin k → Prop) [DecidablePred P]
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hk : r₁ + r₂ - 1 ≤ k)
    (f₁ : Fin k → Fin r₁ → α₁)
    (f₂ : Fin k → Fin r₂ → α₂)
    (hinj₁ : ∀ i : Fin k, Function.Injective (f₁ i))
    (hinj₂ : ∀ i : Fin k, Function.Injective (f₂ i))
    (hpin₁ : ∀ i : Fin k, ¬ P i → f₁ i ⟨0, hr₁⟩ = p₁)
    (hpin₂ : ∀ i : Fin k, P i → f₂ i ⟨0, hr₂⟩ = p₂)
    (hdiag₁ : ∀ j : Fin k,
      IsB₁ (Set.range (fun u : Fin r₁ =>
        f₁ ⟨(j.val + k - u.val % k) % k,
          Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.sub_pos_of_lt
            (Nat.lt_of_lt_of_le Nat.one_lt_two (Nat.add_le_add hr₁ hr₂))) hk)⟩ u)))
    (hdiag₂ : ∀ j : Fin k,
      IsB₂ (Set.range (fun v : Fin r₂ =>
        f₂ ⟨(j.val + v.val) % k,
          Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.sub_pos_of_lt
            (Nat.lt_of_lt_of_le Nat.one_lt_two (Nat.add_le_add hr₁ hr₂))) hk)⟩ v))) :
    let r := r₁ + r₂ - 1
    let g : Fin k → Fin r → α₁ ⊕ α₂ := fun i d =>
      if hlt : d.val < r₁ - 1 then
        Sum.inl (f₁ i ⟨r₁ - 1 - d.val,
          Nat.lt_of_le_of_lt (Nat.sub_le (r₁ - 1) d.val) (Nat.sub_lt hr₁ Nat.zero_lt_one)⟩)
      else if _heq : d.val = r₁ - 1 then
        if P i then Sum.inl (f₁ i ⟨0, hr₁⟩) else Sum.inr (f₂ i ⟨0, hr₂⟩)
      else
        Sum.inr (f₂ i ⟨d.val - (r₁ - 1),
          Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt)
            (Nat.lt_of_lt_of_eq d.isLt (Nat.sub_add_comm hr₁))⟩)
    (∀ s : Fin k,
      IsTwoSumBase IsB₁ p₁ IsB₂ p₂
        (Set.range (fun d : Fin r => g ⟨(s.val + d.val) % k,
          Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.sub_pos_of_lt
            (Nat.lt_of_lt_of_le Nat.one_lt_two (Nat.add_le_add hr₁ hr₂))) hk)⟩ d))) ∧
    (∀ i : Fin k, Function.Injective (g i)) ∧
    (∀ i : Fin k, P i →
      Set.range (g i) =
        (Sum.inl '' Set.range (f₁ i)) ∪ (Sum.inr '' (Set.range (f₂ i) \ {p₂}))) ∧
    (∀ i : Fin k, ¬ P i →
      Set.range (g i) =
        (Sum.inl '' (Set.range (f₁ i) \ {p₁})) ∪ (Sum.inr '' Set.range (f₂ i))) := by
  intro r g
  refine ⟨fun s => ?_, twoSumPacking_row_inj P hr₁ hr₂ f₁ f₂ hinj₁ hinj₂,
    twoSumPacking_row_range_pos p₂ P hr₁ hr₂ f₁ f₂ hinj₂ hpin₂,
    twoSumPacking_row_range_neg p₁ P hr₁ hr₂ f₁ f₂ hinj₁ hpin₁⟩
  by_cases hj : P ⟨(s.val + (r₁ - 1)) % k, Nat.mod_lt _ (by omega)⟩
  · exact twoSumPacking_diag_pos IsB₁ p₁ IsB₂ p₂ P hr₁ hr₂ hk f₁ f₂ hpin₂ hdiag₁ hdiag₂ s hj
  · exact twoSumPacking_diag_neg IsB₁ p₁ IsB₂ p₂ P hr₁ hr₂ hk f₁ f₂ hpin₁ hdiag₁ hdiag₂ s hj

/-- **Theorem B1 (Contiguous Form — Pinned Cyclic-Band Packing for 2-Sums):** -/
theorem two_sum_pinned_cyclic_band_packing
    {α₁ α₂ : Type*}
    (IsB₁ : Set α₁ → Prop) (p₁ : α₁)
    (IsB₂ : Set α₂ → Prop) (p₂ : α₂)
    {r₁ r₂ k k₁ : ℕ}
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hk : r₁ + r₂ - 1 ≤ k)
    (f₁ : Fin k → Fin r₁ → α₁)
    (f₂ : Fin k → Fin r₂ → α₂)
    (hinj₁ : ∀ i : Fin k, Function.Injective (f₁ i))
    (hinj₂ : ∀ i : Fin k, Function.Injective (f₂ i))
    (hpin₁ : ∀ i : Fin k, k₁ ≤ i.val → f₁ i ⟨0, hr₁⟩ = p₁)
    (hpin₂ : ∀ i : Fin k, i.val < k₁ → f₂ i ⟨0, hr₂⟩ = p₂)
    (hdiag₁ : ∀ j : Fin k,
      IsB₁ (Set.range (fun u : Fin r₁ =>
        f₁ ⟨(j.val + k - u.val % k) % k, Nat.mod_lt _ (by omega)⟩ u)))
    (hdiag₂ : ∀ j : Fin k,
      IsB₂ (Set.range (fun v : Fin r₂ =>
        f₂ ⟨(j.val + v.val) % k, Nat.mod_lt _ (by omega)⟩ v))) :
    let r := r₁ + r₂ - 1
    let g : Fin k → Fin r → α₁ ⊕ α₂ := fun i d =>
      if hlt : d.val < r₁ - 1 then
        Sum.inl (f₁ i ⟨r₁ - 1 - d.val, by omega⟩)
      else if _heq : d.val = r₁ - 1 then
        if i.val < k₁ then Sum.inl (f₁ i ⟨0, hr₁⟩) else Sum.inr (f₂ i ⟨0, hr₂⟩)
      else
        Sum.inr (f₂ i ⟨d.val - (r₁ - 1), by omega⟩)
    (∀ s : Fin k,
      IsTwoSumBase IsB₁ p₁ IsB₂ p₂
        (Set.range (fun d : Fin r => g ⟨(s.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ d))) ∧
    (∀ i : Fin k, Function.Injective (g i)) ∧
    (∀ i : Fin k, i.val < k₁ →
      Set.range (g i) =
        (Sum.inl '' Set.range (f₁ i)) ∪ (Sum.inr '' (Set.range (f₂ i) \ {p₂}))) ∧
    (∀ i : Fin k, k₁ ≤ i.val →
      Set.range (g i) =
        (Sum.inl '' (Set.range (f₁ i) \ {p₁})) ∪ (Sum.inr '' Set.range (f₂ i))) := by
  have h := two_sum_arbitrary_pinned_packing IsB₁ p₁ IsB₂ p₂ (fun i : Fin k => i.val < k₁)
    hr₁ hr₂ hk f₁ f₂ hinj₁ hinj₂
    (fun i hnot => hpin₁ i (Nat.le_of_not_lt hnot)) hpin₂ hdiag₁ hdiag₂
  exact ⟨h.1, h.2.1, h.2.2.1, fun i hi => h.2.2.2 i (Nat.not_lt.mpr hi)⟩

private lemma rev_mod_sub_eq {k : ℕ} (j : Fin k) (u : ℕ) (hu : u < k) :
    k - 1 - (j.val + k - u % k) % k = (k - 1 - j.val + u) % k := by
  have hj := j.isLt
  rw [Nat.mod_eq_of_lt hu]
  by_cases h : u ≤ j.val
  · have h1 : (j.val + k - u) % k = j.val - u := by
      rw [show j.val + k - u = (j.val - u) + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, Nat.mod_eq_of_lt (by omega)]; omega
  · have h1 : (j.val + k - u) % k = j.val + k - u := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : k - 1 - j.val + u = (u - j.val - 1) + k := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega

/-- **Order-Preserving 2-Sum Cyclic-Band Packing on Cyclically Contiguous Type-I Arcs:**
Given bases `B : Fin k → Set (α₁ ⊕ α₂)` of `twoSum M₁ p₁ M₂ p₂` whose Type-I bases form a
cyclically contiguous arc `(i.val + k - off % k) % k < k₁`, contiguous pinned cyclic bands
on `M₁` and `M₂` assemble directly into an **order-preserving** cyclic `(r₁ + r₂ - 1)`-band
on `B`. -/
theorem twoSum_hasCyclicBand_of_contiguous_arc
    {α₁ α₂ : Type*}
    (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
    (hp₂ : M₂.IsNonloop p₂) (hnc₂ : ¬ M₂.IsColoop p₂)
    {r₁ r₂ k : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hk : r₁ + r₂ - 1 ≤ k)
    (hpin₁ : ∀ m ≤ k, HasContiguousPinnedCyclicBand M₁ r₁ p₁ k m)
    (hpin₂ : ∀ m ≤ k, HasContiguousPinnedCyclicBand M₂ r₂ p₂ k m)
    (B : Fin k → Set (α₁ ⊕ α₂))
    (hB : ∀ i, (twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂).IsBase (B i))
    (off k₁ : ℕ) (hk₁ : k₁ ≤ k)
    (harc : ∀ i : Fin k,
      ((i.val + k - off % k) % k < k₁ →
        M₁.IsBase {x | Sum.inl x ∈ B i} ∧ M₂.IsBase (insert p₂ {y | Sum.inr y ∈ B i})) ∧
      (k₁ ≤ (i.val + k - off % k) % k →
        M₁.IsBase (insert p₁ {x | Sum.inl x ∈ B i}) ∧ M₂.IsBase {y | Sum.inr y ∈ B i})) :
    ∃ g : Fin k → Fin (r₁ + r₂ - 1) → α₁ ⊕ α₂,
      (∀ i, Function.Injective (g i) ∧ Set.range (g i) = B i) ∧
      (∀ s : Fin k, (twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂).IsBase
        (Set.range fun d : Fin (r₁ + r₂ - 1) =>
          g ⟨(s.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ d)) := by
  have hk_pos : 0 < k := by omega
  let o := off % k
  have ho_lt : o < k := Nat.mod_lt off hk_pos
  -- Shifted bases `B_sh i = B ((i + o) % k)` have Type-I on `i < k₁` and Type-II on `k₁ ≤ i`
  let sh : Fin k → Fin k := fun i => ⟨(i.val + o) % k, Nat.mod_lt _ hk_pos⟩
  let unsh : Fin k → Fin k := fun i => ⟨(i.val + k - o) % k, Nat.mod_lt _ hk_pos⟩
  have hunsh_sh : ∀ i : Fin k, unsh (sh i) = i := fun i => Fin.ext (by
    dsimp only [unsh, sh]
    exact shift_cancel_left ⟨o, ho_lt⟩ i |> fun h => by
      simpa [Nat.add_comm] using h)
  have hsh_unsh : ∀ i : Fin k, sh (unsh i) = i := fun i => Fin.ext (by
    dsimp only [sh, unsh]
    have hi := i.isLt
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    by_cases h : o ≤ i.val
    · have : i.val + k - o + o = i.val + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have : i.val + k - o + o = i.val + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi])
  let Bsh : Fin k → Set (α₁ ⊕ α₂) := fun i => B (sh i)
  have hBsh_type : ∀ i : Fin k,
      (i.val < k₁ →
        M₁.IsBase {x | Sum.inl x ∈ Bsh i} ∧ M₂.IsBase (insert p₂ {y | Sum.inr y ∈ Bsh i})) ∧
      (k₁ ≤ i.val →
        M₁.IsBase (insert p₁ {x | Sum.inl x ∈ Bsh i}) ∧ M₂.IsBase {y | Sum.inr y ∈ Bsh i}) := by
    intro i
    have hidx : ((sh i).val + k - off % k) % k = i.val := congrArg Fin.val (hunsh_sh i)
    simpa only [Bsh, hidx] using harc (sh i)
  -- Build M₁ backward band via row reversal `rev t = k - 1 - t`
  let rev : Fin k → Fin k := fun t => ⟨k - 1 - t.val, by omega⟩
  have hrev_rev : ∀ t : Fin k, rev (rev t) = t := fun t => Fin.ext (by dsimp [rev]; omega)
  let B₁_rev : Fin k → Set α₁ := fun t =>
    if (rev t).val < k₁ then {x | Sum.inl x ∈ Bsh (rev t)}
    else insert p₁ {x | Sum.inl x ∈ Bsh (rev t)}
  have hB₁_rev_base : ∀ t, M₁.IsBase (B₁_rev t) := fun t => by
    dsimp only [B₁_rev]
    split_ifs with hlt
    · exact ((hBsh_type (rev t)).1 hlt).1
    · exact ((hBsh_type (rev t)).2 (Nat.le_of_not_lt hlt)).1
  have hB₁_rev_pin : ∀ t : Fin k, t.val < k - k₁ → p₁ ∈ B₁_rev t := fun t ht => by
    have hnot : ¬ (rev t).val < k₁ := by dsimp [rev]; omega
    simp [B₁_rev, hnot]
  obtain ⟨f₁_rev, hf₁_row, hf₁_pin, hf₁_diag⟩ :=
    hpin₁ (k - k₁) (by omega) B₁_rev hB₁_rev_base hB₁_rev_pin
  let f₁ : Fin k → Fin r₁ → α₁ := fun i u => f₁_rev (rev i) u
  have hf₁_inj : ∀ i, Function.Injective (f₁ i) := fun i => (hf₁_row (rev i)).1
  have hf₁_p : ∀ i : Fin k, k₁ ≤ i.val → f₁ i ⟨0, hr₁⟩ = p₁ := fun i hi =>
    hf₁_pin hr₁ (rev i) (by dsimp [rev]; omega)
  have hf₁_bwd : ∀ j : Fin k, M₁.IsBase (Set.range (fun u : Fin r₁ =>
      f₁ ⟨(j.val + k - u.val % k) % k, Nat.mod_lt _ hk_pos⟩ u)) := by
    intro j
    have heq : Set.range (fun u : Fin r₁ =>
        f₁ ⟨(j.val + k - u.val % k) % k, Nat.mod_lt _ hk_pos⟩ u) =
        Set.range (fun u : Fin r₁ =>
          f₁_rev ⟨((rev j).val + u.val) % k, Nat.mod_lt _ hk_pos⟩ u) := by
      congr 1; funext u
      dsimp only [f₁]
      congr 1; apply Fin.ext
      dsimp only [rev]
      exact rev_mod_sub_eq j u.val (by omega)
    rw [heq]; exact hf₁_diag (rev j)
  -- Build M₂ forward band
  let B₂_sh : Fin k → Set α₂ := fun i =>
    if i.val < k₁ then insert p₂ {y | Sum.inr y ∈ Bsh i} else {y | Sum.inr y ∈ Bsh i}
  have hB₂_sh_base : ∀ i, M₂.IsBase (B₂_sh i) := fun i => by
    dsimp only [B₂_sh]
    split_ifs with hlt
    · exact ((hBsh_type i).1 hlt).2
    · exact ((hBsh_type i).2 (Nat.le_of_not_lt hlt)).2
  have hB₂_sh_pin : ∀ i : Fin k, i.val < k₁ → p₂ ∈ B₂_sh i := fun i hi => by
    simp [B₂_sh, hi]
  obtain ⟨f₂, hf₂_row, hf₂_pin, hf₂_diag⟩ :=
    hpin₂ k₁ hk₁ B₂_sh hB₂_sh_base hB₂_sh_pin
  -- Apply Theorem B1 on shifted rows
  have hpack := two_sum_pinned_cyclic_band_packing
    M₁.IsBase p₁ M₂.IsBase p₂ hr₁ hr₂ hk f₁ f₂
    hf₁_inj (fun i => (hf₂_row i).1) hf₁_p (fun i hi => hf₂_pin hr₂ i hi) hf₁_bwd hf₂_diag
  let gsh : Fin k → Fin (r₁ + r₂ - 1) → α₁ ⊕ α₂ := fun i d =>
    if hlt : d.val < r₁ - 1 then
      Sum.inl (f₁ i ⟨r₁ - 1 - d.val, by omega⟩)
    else if heq : d.val = r₁ - 1 then
      if i.val < k₁ then Sum.inl (f₁ i ⟨0, hr₁⟩) else Sum.inr (f₂ i ⟨0, hr₂⟩)
    else
      Sum.inr (f₂ i ⟨d.val - (r₁ - 1), by omega⟩)
  have hgsh_row : ∀ i : Fin k, Set.range (gsh i) = Bsh i := by
    intro i
    have hsub := (hB (sh i)).1
    have hp₁_not := notMem_left_of_subset_twoSumGround hsub
    have hp₂_not := notMem_right_of_subset_twoSumGround hsub
    by_cases hi : i.val < k₁
    · rw [hpack.2.2.1 i hi]
      have h1 : Set.range (f₁ i) = {x | Sum.inl x ∈ Bsh i} := by
        change Set.range (f₁_rev (rev i)) = _
        rw [(hf₁_row (rev i)).2]; simp [B₁_rev, hrev_rev, hi]
      have h2 : Set.range (f₂ i) \ {p₂} = {y | Sum.inr y ∈ Bsh i} := by
        rw [(hf₂_row i).2]; simp only [B₂_sh, hi, ↓reduceIte]
        ext y; simp only [mem_sdiff, mem_insert_iff, mem_ofPred_eq, mem_singleton_iff]
        constructor
        · rintro ⟨rfl | hy, hne⟩
          · exact absurd rfl hne
          · exact hy
        · intro hy; exact ⟨Or.inr hy, fun h => hp₂_not (h ▸ hy)⟩
      rw [h1, h2]
      ext z; cases z <;> simp
    · have hi_ge : k₁ ≤ i.val := Nat.le_of_not_lt hi
      rw [hpack.2.2.2 i hi_ge]
      have h1 : Set.range (f₁ i) \ {p₁} = {x | Sum.inl x ∈ Bsh i} := by
        change Set.range (f₁_rev (rev i)) \ {p₁} = _
        rw [(hf₁_row (rev i)).2]; simp only [B₁_rev, hrev_rev, hi, ↓reduceIte]
        ext x; simp only [mem_sdiff, mem_insert_iff, mem_ofPred_eq, mem_singleton_iff]
        constructor
        · rintro ⟨rfl | hx, hne⟩
          · exact absurd rfl hne
          · exact hx
        · intro hx; exact ⟨Or.inr hx, fun h => hp₁_not (h ▸ hx)⟩
      have h2 : Set.range (f₂ i) = {y | Sum.inr y ∈ Bsh i} := by
        rw [(hf₂_row i).2]; simp [B₂_sh, hi]
      rw [h1, h2]
      ext z; cases z <;> simp
  -- Unshift rows back to original ordering: `g i d = gsh (unsh i) d`
  let g : Fin k → Fin (r₁ + r₂ - 1) → α₁ ⊕ α₂ := fun i d => gsh (unsh i) d
  have hgrow : ∀ i, Set.range (g i) = B i := fun i => by
    change Set.range (gsh (unsh i)) = B i
    rw [hgsh_row (unsh i)]
    simp [Bsh, hsh_unsh]
  refine ⟨g, fun i => ⟨hpack.2.1 (unsh i), hgrow i⟩, fun s => ?_⟩
  have hdiag_eq : Set.range (fun d : Fin (r₁ + r₂ - 1) =>
      g ⟨(s.val + d.val) % k, Nat.mod_lt _ hk_pos⟩ d) =
      Set.range (fun d : Fin (r₁ + r₂ - 1) =>
        gsh ⟨((unsh s).val + d.val) % k, Nat.mod_lt _ hk_pos⟩ d) := by
    congr 1; funext d
    dsimp only [g]
    congr 1; apply Fin.ext
    dsimp only [unsh]
    have hs := s.isLt
    rw [Nat.mod_add_mod]
    have h1 : ((s.val + d.val) % k + k - o) % k = (s.val + d.val + k - o) % k := by
      have hlt_o : o < k := ho_lt
      have hdiv : (s.val + d.val) = k * ((s.val + d.val) / k) + (s.val + d.val) % k :=
        (Nat.div_add_mod (s.val + d.val) k).symm
      have hsub :
          s.val + d.val + k - o =
            k * ((s.val + d.val) / k) + ((s.val + d.val) % k + k - o) := by
        omega
      rw [hsub, Nat.mul_add_mod]
    rw [h1, show s.val + d.val + k - o = s.val + k - o + d.val by omega]
  rw [hdiag_eq, twoSum_isBase_iff]
  refine ⟨?_, hpack.1 (unsh s)⟩
  rintro _ ⟨d, rfl⟩
  have hmem : gsh ⟨((unsh s).val + d.val) % k, Nat.mod_lt _ hk_pos⟩ d ∈
      Set.range (gsh ⟨((unsh s).val + d.val) % k, Nat.mod_lt _ hk_pos⟩) := ⟨d, rfl⟩
  rw [hgsh_row] at hmem
  exact (hB _).1 hmem

/-- **Order-Preserving 2-Sum Cyclic Band from Arbitrary-Subset Pinned Bands:** -/
theorem twoSum_hasCyclicBand_of_arbitrary_pinned
    {α₁ α₂ : Type*}
    (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
    (hp₂ : M₂.IsNonloop p₂) (hnc₂ : ¬ M₂.IsColoop p₂)
    {r₁ r₂ k : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hk : r₁ + r₂ - 1 ≤ k)
    (hpin₁ : ∀ P : Fin k → Prop, HasArbitraryPinnedCyclicBand M₁ r₁ p₁ k P)
    (hpin₂ : ∀ P : Fin k → Prop, HasArbitraryPinnedCyclicBand M₂ r₂ p₂ k P) :
    HasCyclicBand (twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂) (r₁ + r₂ - 1) k := by
  classical
  intro B hB
  have hk_pos : 0 < k := by omega
  let P : Fin k → Prop := fun i =>
    M₁.IsBase {x | Sum.inl x ∈ B i} ∧ M₂.IsBase (insert p₂ {y | Sum.inr y ∈ B i})
  have hnotP : ∀ i, ¬ P i →
      M₁.IsBase (insert p₁ {x | Sum.inl x ∈ B i}) ∧ M₂.IsBase {y | Sum.inr y ∈ B i} :=
    fun i hnot => (hB i).2.resolve_left hnot
  let rev : Fin k → Fin k := fun t => ⟨k - 1 - t.val, by omega⟩
  have hrev_rev : ∀ t : Fin k, rev (rev t) = t := fun t => Fin.ext (by dsimp [rev]; omega)
  let B₁_rev : Fin k → Set α₁ := fun t =>
    if P (rev t) then {x | Sum.inl x ∈ B (rev t)} else insert p₁ {x | Sum.inl x ∈ B (rev t)}
  have hB₁_base : ∀ t, M₁.IsBase (B₁_rev t) := fun t => by
    dsimp only [B₁_rev]; split_ifs with hP
    · exact hP.1
    · exact (hnotP (rev t) hP).1
  obtain ⟨f₁_rev, hf₁_row, hf₁_pin, hf₁_diag⟩ :=
    hpin₁ (fun t => ¬ P (rev t)) B₁_rev hB₁_base (fun t ht => by simp [B₁_rev, ht])
  let f₁ : Fin k → Fin r₁ → α₁ := fun i u => f₁_rev (rev i) u
  have hf₁_bwd : ∀ j : Fin k, M₁.IsBase (Set.range (fun u : Fin r₁ =>
      f₁ ⟨(j.val + k - u.val % k) % k, Nat.mod_lt _ hk_pos⟩ u)) := by
    intro j
    have heq : Set.range (fun u : Fin r₁ =>
        f₁ ⟨(j.val + k - u.val % k) % k, Nat.mod_lt _ hk_pos⟩ u) =
        Set.range (fun u : Fin r₁ =>
          f₁_rev ⟨((rev j).val + u.val) % k, Nat.mod_lt _ hk_pos⟩ u) := by
      congr 1; funext u; dsimp only [f₁]; congr 1; apply Fin.ext
      dsimp only [rev]; exact rev_mod_sub_eq j u.val (by omega)
    rw [heq]; exact hf₁_diag (rev j)
  let B₂ : Fin k → Set α₂ := fun i =>
    if P i then insert p₂ {y | Sum.inr y ∈ B i} else {y | Sum.inr y ∈ B i}
  have hB₂_base : ∀ i, M₂.IsBase (B₂ i) := fun i => by
    dsimp only [B₂]; split_ifs with hP
    · exact hP.2
    · exact (hnotP i hP).2
  obtain ⟨f₂, hf₂_row, hf₂_pin, hf₂_diag⟩ :=
    hpin₂ P B₂ hB₂_base (fun i hi => by simp [B₂, hi])
  have hpack := two_sum_arbitrary_pinned_packing
    M₁.IsBase p₁ M₂.IsBase p₂ P hr₁ hr₂ hk f₁ f₂
    (fun i => (hf₁_row (rev i)).1) (fun i => (hf₂_row i).1)
    (fun i hi => hf₁_pin hr₁ (rev i) (by dsimp only; rwa [hrev_rev]))
    (fun i hi => hf₂_pin hr₂ i hi) hf₁_bwd hf₂_diag
  let g : Fin k → Fin (r₁ + r₂ - 1) → α₁ ⊕ α₂ := fun i d =>
    if hlt : d.val < r₁ - 1 then
      Sum.inl (f₁ i ⟨r₁ - 1 - d.val, by omega⟩)
    else if heq : d.val = r₁ - 1 then
      if P i then Sum.inl (f₁ i ⟨0, hr₁⟩) else Sum.inr (f₂ i ⟨0, hr₂⟩)
    else
      Sum.inr (f₂ i ⟨d.val - (r₁ - 1), by omega⟩)
  have hgrow : ∀ i, Set.range (g i) = B i := by
    intro i
    have hp₁_not := notMem_left_of_subset_twoSumGround (hB i).1
    have hp₂_not := notMem_right_of_subset_twoSumGround (hB i).1
    by_cases hi : P i
    · rw [hpack.2.2.1 i hi]
      have h1 : Set.range (f₁ i) = {x | Sum.inl x ∈ B i} := by
        change Set.range (f₁_rev (rev i)) = _; rw [(hf₁_row (rev i)).2]
        simp [B₁_rev, hrev_rev, hi]
      have h2 : Set.range (f₂ i) \ {p₂} = {y | Sum.inr y ∈ B i} := by
        rw [(hf₂_row i).2]; simp only [B₂, hi, ↓reduceIte]
        ext y; simp only [mem_sdiff, mem_insert_iff, mem_ofPred_eq, mem_singleton_iff]
        constructor
        · rintro ⟨rfl | hy, hne⟩
          · exact absurd rfl hne
          · exact hy
        · intro hy; exact ⟨Or.inr hy, fun h => hp₂_not (h ▸ hy)⟩
      rw [h1, h2]; ext z; cases z <;> simp
    · rw [hpack.2.2.2 i hi]
      have h1 : Set.range (f₁ i) \ {p₁} = {x | Sum.inl x ∈ B i} := by
        change Set.range (f₁_rev (rev i)) \ {p₁} = _; rw [(hf₁_row (rev i)).2]
        simp only [B₁_rev, hrev_rev, hi, ↓reduceIte]
        ext x; simp only [mem_sdiff, mem_insert_iff, mem_ofPred_eq, mem_singleton_iff]
        constructor
        · rintro ⟨rfl | hx, hne⟩
          · exact absurd rfl hne
          · exact hx
        · intro hx; exact ⟨Or.inr hx, fun h => hp₁_not (h ▸ hx)⟩
      have h2 : Set.range (f₂ i) = {y | Sum.inr y ∈ B i} := by
        rw [(hf₂_row i).2]; simp [B₂, hi]
      rw [h1, h2]; ext z; cases z <;> simp
  refine ⟨g, fun i => ⟨hpack.2.1 i, hgrow i⟩, fun s => ?_⟩
  refine ⟨?_, hpack.1 s⟩
  rintro _ ⟨d, rfl⟩
  have hmem : g ⟨(s.val + d.val) % k, Nat.mod_lt _ hk_pos⟩ d ∈
      Set.range (g ⟨(s.val + d.val) % k, Nat.mod_lt _ hk_pos⟩) := ⟨d, rfl⟩
  rw [hgrow] at hmem
  exact (hB _).1 hmem

/-- Sorting helper: for any predicate `P : Fin k → Prop`, there is a permutation `σ` of `Fin k`
and `k₁ ≤ k` such that `P (σ i) ↔ i.val < k₁`. -/
lemma exists_perm_contiguous_one {k : ℕ} (P : Fin k → Prop) :
    ∃ (σ : Equiv.Perm (Fin k)) (k₁ : ℕ), k₁ ≤ k ∧ ∀ i : Fin k, P (σ i) ↔ i.val < k₁ := by
  classical
  let key : Fin k → ℕ := fun i => if P i then 0 else 1
  let σ : Equiv.Perm (Fin k) := Tuple.sort key
  have hmono : Monotone (key ∘ σ) := Tuple.monotone_sort key
  let S : Finset (Fin k) := Finset.univ.filter (fun i => P (σ i))
  refine ⟨σ, S.card, S.card_le_univ.trans (by simp), fun i => ?_⟩
  have hdown : ∀ a b : Fin k, P (σ b) → a ≤ b → P (σ a) := by
    intro a b hb hab
    have hle : key (σ a) ≤ key (σ b) := hmono hab
    have hkb : key (σ b) = 0 := by simp [key, hb]
    rw [hkb] at hle
    by_contra ha
    have hka : key (σ a) = 1 := by simp [key, ha]
    omega
  have hS_eq : S = Finset.univ.filter (fun j : Fin k => j.val < S.card) := by
    by_cases hE : S = ∅
    · rw [hE]; ext j; simp
    · have hS_down : ∀ a b : Fin k, b ∈ S → a ≤ b → a ∈ S := fun a b hb hab =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdown a b (Finset.mem_filter.mp hb).2 hab⟩
      have hcard_lt : ∀ j : Fin k, j ∈ S → j.val < S.card := by
        intro j hj
        have hsub : Finset.univ.filter (fun a : Fin k => a.val ≤ j.val) ⊆ S := fun a ha =>
          hS_down a j hj (Finset.mem_filter.mp ha).2
        have hc : (Finset.univ.filter (fun a : Fin k => a.val ≤ j.val)).card = j.val + 1 := by
          have hinj : (Finset.univ.filter (fun a : Fin k => a.val ≤ j.val)).image Fin.val =
              Finset.range (j.val + 1) := by
            ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            constructor
            · rintro ⟨a, ha, rfl⟩; omega
            · intro hx; exact ⟨⟨x, by omega⟩, by dsimp; omega, rfl⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, hinj, Finset.card_range]
        have := Finset.card_le_card hsub
        omega
      apply Finset.eq_of_subset_of_card_le
      · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard_lt j hj⟩
      · have hc2 : (Finset.univ.filter (fun j : Fin k => j.val < S.card)).card = S.card := by
          have hS_le : S.card ≤ k := S.card_le_univ.trans (by simp)
          have hinj : (Finset.univ.filter (fun j : Fin k => j.val < S.card)).image Fin.val =
              Finset.range S.card := by
            ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            constructor
            · rintro ⟨a, ha, rfl⟩; exact ha
            · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, hinj, Finset.card_range]
        rw [hc2]
  have hmem : i ∈ S ↔ i.val < S.card := by
    conv_lhs => rw [hS_eq]
    simp
  simpa [S] using hmem

/-- **Venn-4 Simultaneous Contiguity Lemma:**
For ANY two predicates `P₁, P₂ : Fin k → Prop`, there is a single permutation `σ` of `Fin k`
making BOTH `P₁ ∘ σ` AND `P₂ ∘ σ` contiguous intervals:
- `P₁ (σ i) ↔ i.val < c₁` (arc starting at `0`, length `c₁`),
- `P₂ (σ i) ↔ off₂ ≤ i.val ∧ i.val < off₂ + c₂` (arc starting at `off₂`, length `c₂`)! -/
lemma exists_perm_contiguous_two {k : ℕ} (P₁ P₂ : Fin k → Prop) :
    ∃ (σ : Equiv.Perm (Fin k)) (c₁ off₂ c₂ : ℕ),
      c₁ ≤ k ∧ off₂ + c₂ ≤ k ∧
      (∀ i : Fin k, P₁ (σ i) ↔ i.val < c₁) ∧
      (∀ i : Fin k, P₂ (σ i) ↔ (i.val + k - off₂ % k) % k < c₂) := by
  classical
  -- 4-bucket Venn order: (T,F) -> 0, (T,T) -> 1, (F,T) -> 2, (F,F) -> 3
  let bkt : Fin k → ℕ := fun i =>
    if P₁ i then (if P₂ i then 1 else 0) else (if P₂ i then 2 else 3)
  let σ : Equiv.Perm (Fin k) := Tuple.sort bkt
  have hmono : Monotone (bkt ∘ σ) := Tuple.monotone_sort bkt
  -- Helper: any down-closed prefix `bkt (σ i) < t` equals `{i | i.val < card}`
  have hprefix : ∀ t : ℕ,
      let S := Finset.univ.filter (fun i : Fin k => bkt (σ i) < t)
      S.card ≤ k ∧ ∀ i : Fin k, bkt (σ i) < t ↔ i.val < S.card := by
    intro t S
    have hdown : ∀ a b : Fin k, bkt (σ b) < t → a ≤ b → bkt (σ a) < t :=
      fun a b hb hab => lt_of_le_of_lt (hmono hab) hb
    have hle_k : S.card ≤ k := S.card_le_univ.trans (by simp)
    have hS_eq : S = Finset.univ.filter (fun j : Fin k => j.val < S.card) := by
      have hcard_lt : ∀ j : Fin k, j ∈ S → j.val < S.card := by
        intro j hj
        have hsub : Finset.univ.filter (fun a : Fin k => a.val ≤ j.val) ⊆ S := fun a ha =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdown a j (Finset.mem_filter.mp hj).2
            (Finset.mem_filter.mp ha).2⟩
        have hc : (Finset.univ.filter (fun a : Fin k => a.val ≤ j.val)).card = j.val + 1 := by
          have hinj : (Finset.univ.filter (fun a : Fin k => a.val ≤ j.val)).image Fin.val =
              Finset.range (j.val + 1) := by
            ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            constructor
            · rintro ⟨a, ha, rfl⟩; omega
            · intro hx; exact ⟨⟨x, by omega⟩, by dsimp; omega, rfl⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, hinj, Finset.card_range]
        have := Finset.card_le_card hsub
        omega
      apply Finset.eq_of_subset_of_card_le
      · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard_lt j hj⟩
      · have hc2 : (Finset.univ.filter (fun j : Fin k => j.val < S.card)).card = S.card := by
          have hinj : (Finset.univ.filter (fun j : Fin k => j.val < S.card)).image Fin.val =
              Finset.range S.card := by
            ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            constructor
            · rintro ⟨a, ha, rfl⟩; exact ha
            · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, hinj, Finset.card_range]
        rw [hc2]
    refine ⟨hle_k, fun i => ?_⟩
    have hmem : i ∈ S ↔ i.val < S.card := by
      conv_lhs => rw [hS_eq]
      simp
    simpa [S] using hmem
  obtain ⟨hn0_le, hn0_iff⟩ := hprefix 1
  obtain ⟨hn1_le, hn1_iff⟩ := hprefix 2
  obtain ⟨hn2_le, hn2_iff⟩ := hprefix 3
  set n0 := (Finset.univ.filter (fun i : Fin k => bkt (σ i) < 1)).card
  set n1 := (Finset.univ.filter (fun i : Fin k => bkt (σ i) < 2)).card
  set n2 := (Finset.univ.filter (fun i : Fin k => bkt (σ i) < 3)).card
  have hn0_le_n2 : n0 ≤ n2 :=
    Finset.card_le_card (fun i hi => by
      have := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
  refine ⟨σ, n1, n0, n2 - n0, hn1_le, by omega, fun i => ?_, fun i => ?_⟩
  · -- P₁ (σ i) ↔ bkt (σ i) < 2 ↔ i.val < n1
    rw [← hn1_iff i]
    dsimp only [bkt]
    by_cases h1 : P₁ (σ i) <;> by_cases h2 : P₂ (σ i) <;> simp [h1, h2]
  · -- P₂ (σ i) ↔ n0 ≤ i.val ∧ i.val < n2 ↔ (i.val + k - n0 % k) % k < n2 - n0
    have hP2 : P₂ (σ i) ↔ n0 ≤ i.val ∧ i.val < n2 := by
      have hiff : P₂ (σ i) ↔ ¬ (bkt (σ i) < 1) ∧ bkt (σ i) < 3 := by
        dsimp only [bkt]
        by_cases h1 : P₁ (σ i) <;> by_cases h2 : P₂ (σ i) <;> simp [h1, h2]
      rw [hiff, hn0_iff i, hn2_iff i, not_lt]
    rw [hP2]
    have hi := i.isLt
    by_cases hk0 : k = 0
    · omega
    by_cases hn0_eq : n0 = k
    · have : n2 = k := by omega
      have hmod0 : n0 % k = 0 := by rw [hn0_eq, Nat.mod_self]
      rw [hmod0]; simp [hn0_eq, ‹n2 = k›]
    · have hn0_lt : n0 < k := by omega
      rw [Nat.mod_eq_of_lt hn0_lt]
      by_cases hge : n0 ≤ i.val
      · have hmod : (i.val + k - n0) % k = i.val - n0 := by
          rw [show i.val + k - n0 = (i.val - n0) + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; omega
      · have hmod : (i.val + k - n0) % k = i.val + k - n0 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]; omega

/-- **Unordered Cyclic-Band Packing for Any 2-Sum `twoSum M₁ p₁ M₂ p₂`:** -/
theorem twoSum_hasCyclicBandUpToPerm
    {α₁ α₂ : Type*}
    (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
    (hp₂ : M₂.IsNonloop p₂) (hnc₂ : ¬ M₂.IsColoop p₂)
    {r₁ r₂ k : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hk : r₁ + r₂ - 1 ≤ k)
    (hpin₁ : ∀ m ≤ k, HasContiguousPinnedCyclicBand M₁ r₁ p₁ k m)
    (hpin₂ : ∀ m ≤ k, HasContiguousPinnedCyclicBand M₂ r₂ p₂ k m) :
    HasCyclicBandUpToPerm (twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂) (r₁ + r₂ - 1) k := by
  classical
  intro B hB
  let P : Fin k → Prop := fun i =>
    M₁.IsBase {x | Sum.inl x ∈ B i} ∧ M₂.IsBase (insert p₂ {y | Sum.inr y ∈ B i})
  obtain ⟨σ, k₁, hk₁, hσ⟩ := exists_perm_contiguous_one P
  have harc : ∀ i : Fin k,
      ((i.val + k - 0 % k) % k < k₁ →
        M₁.IsBase {x | Sum.inl x ∈ B (σ i)} ∧ M₂.IsBase (insert p₂ {y | Sum.inr y ∈ B (σ i)})) ∧
      (k₁ ≤ (i.val + k - 0 % k) % k →
        M₁.IsBase (insert p₁ {x | Sum.inl x ∈ B (σ i)}) ∧ M₂.IsBase {y | Sum.inr y ∈ B (σ i)}) := by
    intro i
    have hm : (i.val + k - 0 % k) % k = i.val := by
      simp [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    rw [hm]
    refine ⟨fun hlt => (hσ i).mpr hlt, fun hge => ?_⟩
    have hnot : ¬ P (σ i) := fun hp => Nat.not_lt.mpr hge ((hσ i).mp hp)
    exact (hB (σ i)).2.resolve_left hnot
  obtain ⟨g, hgrow, hgcol⟩ :=
    twoSum_hasCyclicBand_of_contiguous_arc M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂ hr₁ hr₂ hk
      hpin₁ hpin₂ (fun i => B (σ i)) (fun i => hB (σ i)) 0 k₁ hk₁ harc
  exact ⟨σ, g, hgrow, hgcol⟩

/-- **Rota's Basis Conjecture for Any 2-Sum of Contiguous-Pinned-Cyclic-Band Matroids:** -/
theorem twoSum_satisfiesRota
    {α₁ α₂ : Type*}
    (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
    (hp₂ : M₂.IsNonloop p₂) (hnc₂ : ¬ M₂.IsColoop p₂)
    {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (hpin₁ : ∀ m ≤ r₁ + r₂ - 1, HasContiguousPinnedCyclicBand M₁ r₁ p₁ (r₁ + r₂ - 1) m)
    (hpin₂ : ∀ m ≤ r₁ + r₂ - 1, HasContiguousPinnedCyclicBand M₂ r₂ p₂ (r₁ + r₂ - 1) m) :
    SatisfiesRota (twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂) (r₁ + r₂ - 1) :=
  satisfiesRota_of_hasCyclicBandUpToPerm
    (twoSum_hasCyclicBandUpToPerm M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂ hr₁ hr₂ le_rfl hpin₁ hpin₂)

end TheoremB1

end Rota2Sum

end

end Papers.rota_2sum_rank5
