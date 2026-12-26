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

public import Papers.rota_2sum_rank5.Rank3HallBridge

/-!
# Theorem B2: Unconditional Analytic Rank-3 Pinned Cyclic Bands

Part 2 of Section 3 of `Rank2And3PinnedBands`: rank-3 cyclic band and Theorem B2
(`rank3_pinned_cyclic_band`).
-/

namespace Papers.rota_2sum_rank5

@[expose] public section

open Set Matroid
open scoped BigOperators

namespace Rota2Sum

/-! ### Section 3: Universal Rank-3 Basis Insertion, Rank-3 Cyclic Band & Hall on 3 Lines -/

section Rank3Analytic


variable {α : Type*} {M : Matroid α}

/-- Elementary symmetric single-element basis exchange for rank-3 matroids. -/
theorem rank3_symm_exchange (hM : M.eRank = 3) {B1 B2 : Set α}
    (hB1 : M.IsBase B1) (hB2 : M.IsBase B2) :
    ∃ x1 y1 z1 x2 y2 z2,
      {x1, y1, z1} = B1 ∧ {x2, y2, z2} = B2 ∧
      M.IsBase {z1, y2, x1} ∧ M.IsBase {z2, y1, x2} := by
  obtain ⟨a, b, c, _, _, _, hB1eq⟩ := isBase_rank3_exists hM hB1
  obtain ⟨d, e, f, _, _, _, hB2eq⟩ := isBase_rank3_exists hM hB2
  subst hB1eq hB2eq
  have hb_ind : M.Indep {b} := indep_singleton_of_isBase_mem hB1 (by simp)
  have hd_ind : M.Indep {d} := indep_singleton_of_isBase_mem hB2 (by simp)
  have he_ind : M.Indep {e} := indep_singleton_of_isBase_mem hB2 (by simp)
  have hf_ind : M.Indep {f} := indep_singleton_of_isBase_mem hB2 (by simp)
  have hB1_bac : M.IsBase {b, a, c} := triple_swap12 a b c ▸ hB1
  rcases par_or_indep2 hb_ind hd_ind with hpar | hbd
  · refine ⟨a, b, c, e, d, f, rfl, (triple_swap12 d e f).symm, ?_, ?_⟩
    · exact triple_rot2 d a c ▸ hpar.isBase_rank3_left hM hB1_bac
    · exact triple_rot2 b e f ▸ hpar.symm.isBase_rank3_left hM hB2
  rcases par_or_indep2 hb_ind he_ind with hpar | hbe
  · refine ⟨a, b, c, d, e, f, rfl, rfl, ?_, ?_⟩
    · exact triple_rot2 e a c ▸ hpar.isBase_rank3_left hM hB1_bac
    · exact triple_rot2 b d f ▸ hpar.symm.isBase_rank3_left hM (triple_swap12 d e f ▸ hB2)
  rcases par_or_indep2 hb_ind hf_ind with hpar | hbf
  · refine ⟨a, b, c, d, f, e, rfl, (triple_swap23 d e f).symm, ?_, ?_⟩
    · exact triple_rot2 f a c ▸ hpar.isBase_rank3_left hM hB1_bac
    · exact triple_rot2 b d e ▸ hpar.symm.isBase_rank3_left hM (triple_rot2 d e f ▸ hB2)
  have hac2 : Indep2 M a c := isBase_rank3_indep2_13 hM hB1
  have hde2 : Indep2 M d e := isBase_rank3_indep2_12 hM hB2
  have hdf2 : Indep2 M d f := isBase_rank3_indep2_13 hM hB2
  have hef2 : Indep2 M e f := isBase_rank3_indep2_23 hM hB2
  have hbE : b ∈ M.E := hB1.subset_ground (by simp)
  have hdE : d ∈ M.E := hB2.subset_ground (by simp)
  have heE : e ∈ M.E := hB2.subset_ground (by simp)
  have hfE : f ∈ M.E := hB2.subset_ground (by simp)
  by_cases hd_ok : d ∉ M.closure {a, c} ∧ b ∉ M.closure {e, f}
  · refine ⟨a, b, c, e, d, f, rfl, (triple_swap12 d e f).symm, ?_, ?_⟩
    · exact triple_rot1 a c d ▸ (isBase_rank3_iff hM hac2 hdE).mpr hd_ok.1
    · exact triple_rot1 e f b ▸ (isBase_rank3_iff hM hef2 hbE).mpr hd_ok.2
  by_cases he_ok : e ∉ M.closure {a, c} ∧ b ∉ M.closure {d, f}
  · refine ⟨a, b, c, d, e, f, rfl, rfl, ?_, ?_⟩
    · exact triple_rot1 a c e ▸ (isBase_rank3_iff hM hac2 heE).mpr he_ok.1
    · exact triple_rot1 d f b ▸ (isBase_rank3_iff hM hdf2 hbE).mpr he_ok.2
  by_cases hf_ok : f ∉ M.closure {a, c} ∧ b ∉ M.closure {d, e}
  · refine ⟨a, b, c, d, f, e, rfl, (triple_swap23 d e f).symm, ?_, ?_⟩
    · exact triple_rot1 a c f ▸ (isBase_rank3_iff hM hac2 hfE).mpr hf_ok.1
    · exact triple_rot1 d e b ▸ (isBase_rank3_iff hM hde2 hbE).mpr hf_ok.2
  exfalso
  have hnot_ef_df : ¬ (b ∈ M.closure {e, f} ∧ b ∈ M.closure {d, f}) := by
    rintro ⟨h1, h2⟩
    have hne : M.closure {e, f} ≠ M.closure {d, f} := fun heq =>
      isBase_rank3_notMem_closure hM (triple_rot1 d e f ▸ hB2)
        (heq ▸ M.mem_closure_of_mem' (by simp) hdf2.mem_ground_left)
    have hpar := par_of_mem_inter_ne hM hef2 hdf2 hne hb_ind hf_ind h1 h2
      (M.mem_closure_of_mem' (by simp) hef2.mem_ground_right)
      (M.mem_closure_of_mem' (by simp) hdf2.mem_ground_right)
    exact (indep2_iff_notMem_closure hb_ind hf_ind).mp hbf hpar.2.2
  have hnot_ef_de : ¬ (b ∈ M.closure {e, f} ∧ b ∈ M.closure {d, e}) := by
    rintro ⟨h1, h2⟩
    have hne : M.closure {e, f} ≠ M.closure {d, e} := fun heq =>
      isBase_rank3_notMem_closure hM (triple_rot1 d e f ▸ hB2)
        (heq ▸ M.mem_closure_of_mem' (by simp) hde2.mem_ground_left)
    have hpar := par_of_mem_inter_ne hM hef2 hde2 hne hb_ind he_ind h1 h2
      (M.mem_closure_of_mem' (by simp) hef2.mem_ground_left)
      (M.mem_closure_of_mem' (by simp) hde2.mem_ground_right)
    exact (indep2_iff_notMem_closure hb_ind he_ind).mp hbe hpar.2.2
  have hnot_df_de : ¬ (b ∈ M.closure {d, f} ∧ b ∈ M.closure {d, e}) := by
    rintro ⟨h1, h2⟩
    have hne : M.closure {d, f} ≠ M.closure {d, e} := fun heq =>
      isBase_rank3_notMem_closure hM (triple_swap23 d e f ▸ hB2)
        (heq ▸ M.mem_closure_of_mem' (by simp) hde2.mem_ground_right)
    have hpar := par_of_mem_inter_ne hM hdf2 hde2 hne hb_ind hd_ind h1 h2
      (M.mem_closure_of_mem' (by simp) hdf2.mem_ground_left)
      (M.mem_closure_of_mem' (by simp) hde2.mem_ground_left)
    exact (indep2_iff_notMem_closure hb_ind hd_ind).mp hbd hpar.2.2
  have hnot_all_ac := not_all_mem_line hM hac2 hB2
  have hb_not_ac : b ∉ M.closure {a, c} :=
    isBase_rank3_notMem_closure hM (triple_swap23 a b c ▸ hB1)
  by_cases hd_ac : d ∈ M.closure {a, c} <;> by_cases he_ac : e ∈ M.closure {a, c} <;>
    by_cases hf_ac : f ∈ M.closure {a, c}
  · exact hnot_all_ac ⟨hd_ac, he_ac, hf_ac⟩
  · exact hf_ok ⟨hf_ac, (closure_pair_eq_of_mem hM hac2 hde2 hd_ac he_ac) ▸ hb_not_ac⟩
  · exact he_ok ⟨he_ac, (closure_pair_eq_of_mem hM hac2 hdf2 hd_ac hf_ac) ▸ hb_not_ac⟩
  · exact hnot_df_de ⟨by_contra fun h => he_ok ⟨he_ac, h⟩, by_contra fun h => hf_ok ⟨hf_ac, h⟩⟩
  · exact hd_ok ⟨hd_ac, (closure_pair_eq_of_mem hM hac2 hef2 he_ac hf_ac) ▸ hb_not_ac⟩
  · exact hnot_ef_de ⟨by_contra fun h => hd_ok ⟨hd_ac, h⟩, by_contra fun h => hf_ok ⟨hf_ac, h⟩⟩
  · exact hnot_ef_df ⟨by_contra fun h => hd_ok ⟨hd_ac, h⟩, by_contra fun h => he_ok ⟨he_ac, h⟩⟩
  · exact hnot_ef_df ⟨by_contra fun h => hd_ok ⟨hd_ac, h⟩, by_contra fun h => he_ok ⟨he_ac, h⟩⟩

private lemma rank3_range3 (g : Fin 3 → α) : Set.range g = {g 0, g 1, g 2} := by
  ext a; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨d, rfl⟩; fin_cases d <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

private lemma rank3_range3_diag {n : ℕ} (hn : 0 < n) (g : Fin n → Fin 3 → α) (j : Fin n) :
    Set.range (fun d : Fin 3 => g ⟨(j.val + d.val) % n, Nat.mod_lt _ hn⟩ d) =
    {g ⟨(j.val + 0) % n, Nat.mod_lt _ hn⟩ 0,
     g ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩ 1,
     g ⟨(j.val + 2) % n, Nat.mod_lt _ hn⟩ 2} := by
  rw [rank3_range3]; rfl

/-- **Pin-Preserving Rank-3 Unpinned Insertion Step (`k → k + 1`, `k ≥ 3`):**
Given a valid `k × 3` cyclic band `f` for `B 0 .. B (k-1)` with `k ≥ 3` and any new basis `B_new`,
inserts `B_new` at row `k` by swapping ONLY cols `(0, 1)` of row `k - 1` and cols `(1, 2)`
of row `0`.
In particular, **column `0` of EVERY row `0 ≤ i < k - 1` is completely untouched**! -/
theorem rank3_insert_preserving_pins {k : ℕ} (hk : 3 ≤ k) (hM : M.eRank = 3)
    (B : Fin k → Set α) (hB : ∀ i, M.IsBase (B i)) (B_new : Set α) (hB_new : M.IsBase B_new)
    (f : Fin k → Fin 3 → α)
    (hfrow : ∀ i, Set.range (f i) = B i)
    (hfcol : ∀ j : Fin k, M.IsBase (Set.range fun d : Fin 3 =>
      f ⟨(j.val + d.val) % k, Nat.mod_lt _ (by omega)⟩ d)) :
    ∃ f' : Fin (k + 1) → Fin 3 → α,
      (∀ i : Fin k, Set.range (f' ⟨i.val, by omega⟩) = B i) ∧
      Set.range (f' ⟨k, by omega⟩) = B_new ∧
      (∀ i : Fin k, i.val < k - 1 → f' ⟨i.val, by omega⟩ 0 = f i 0) ∧
      (∀ j : Fin (k + 1), M.IsBase (Set.range fun d : Fin 3 =>
        f' ⟨(j.val + d.val) % (k + 1), Nat.mod_lt _ (by omega)⟩ d)) := by
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let ik1 : Fin k := ⟨k - 1, by omega⟩
  let ik2 : Fin k := ⟨k - 2, by omega⟩
  have hC1 : M.IsBase {f ik2 0, f ik1 1, f i0 2} := by
    have h := hfcol ik2
    rw [rank3_range3_diag (by omega)] at h
    have hm0 : (⟨(ik2.val + 0) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ik2 :=
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    have hm1 : (⟨(ik2.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ik1 :=
      Fin.ext (by
        dsimp only [ik2, ik1]; rw [show k - 2 + 1 = k - 1 by omega]
        exact Nat.mod_eq_of_lt (by omega))
    have hm2 : (⟨(ik2.val + 2) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i0 :=
      Fin.ext (by dsimp only [ik2, i0]; rw [show k - 2 + 2 = k by omega, Nat.mod_self])
    rw [hm0, hm1, hm2] at h; exact h
  have hC2 : M.IsBase {f ik1 0, f i0 1, f i1 2} := by
    have h := hfcol ik1
    rw [rank3_range3_diag (by omega)] at h
    have hm0 : (⟨(ik1.val + 0) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ik1 :=
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    have hm1 : (⟨(ik1.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i0 :=
      Fin.ext (by dsimp only [ik1, i0]; rw [show k - 1 + 1 = k by omega, Nat.mod_self])
    have hm2 : (⟨(ik1.val + 2) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i1 :=
      Fin.ext (by
        dsimp only [ik1, i1]; rw [show k - 1 + 2 = 1 + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
    rw [hm0, hm1, hm2] at h; exact h
  have hBik1 : M.IsBase {f ik1 0, f ik1 1, f ik1 2} := by
    rw [← rank3_range3 (f ik1), hfrow ik1]; exact hB ik1
  have hBi0 : M.IsBase {f i0 0, f i0 1, f i0 2} := by
    rw [← rank3_range3 (f i0), hfrow i0]; exact hB i0
  have hy1z1 : Indep2 M (f ik1 1) (f ik1 0) := (isBase_rank3_indep2_12 hM hBik1).symm
  have hx3y3 : Indep2 M (f i0 2) (f i0 1) := (isBase_rank3_indep2_23 hM hBi0).symm
  obtain ⟨y1', z1', x3', y3', x2, y2, z2, hsw1, hsw2, hrowk, hN1, hN2, hN3⟩ :=
    rank3_basis_insertion hM hC1 hC2 hB_new hy1z1 hx3y3
  let f' : Fin (k + 1) → Fin 3 → α := fun i d =>
    if h0 : i.val = 0 then
      match d.val with | 0 => f i0 0 | 1 => y3' | _ => x3'
    else if hk1 : i.val = k - 1 then
      match d.val with | 0 => z1' | 1 => y1' | _ => f ik1 2
    else if hlt : i.val < k then f ⟨i.val, hlt⟩ d
    else
      match d.val with | 0 => z2 | 1 => y2 | _ => x2
  refine ⟨f', ?_, ?_, ?_, ?_⟩
  · intro i
    rw [rank3_range3]
    by_cases h0 : i.val = 0
    · have hi0 : i = i0 := Fin.ext h0
      subst hi0
      have heq : ({f' ⟨0, by omega⟩ 0, f' ⟨0, by omega⟩ 1, f' ⟨0, by omega⟩ 2} : Set α) =
          {f i0 0, y3', x3'} := by simp [f']
      rw [heq, ← hfrow i0, rank3_range3]
      rcases hsw2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact triple_swap23 (f i0 0) (f i0 2) (f i0 1)
    · by_cases hk1 : i.val = k - 1
      · have hik1 : i = ik1 := Fin.ext hk1
        subst hik1
        have h0' : (k - 1 : ℕ) ≠ 0 := by omega
        have heq :
            ({f' ⟨k - 1, by omega⟩ 0, f' ⟨k - 1, by omega⟩ 1, f' ⟨k - 1, by omega⟩ 2} : Set α) =
            {z1', y1', f ik1 2} := by simp [f', h0']
        rw [heq, ← hfrow ik1, rank3_range3]
        rcases hsw1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact triple_swap12 (f ik1 1) (f ik1 0) (f ik1 2)
      · have heq :
          ({f' ⟨i.val, by omega⟩ 0, f' ⟨i.val, by omega⟩ 1, f' ⟨i.val, by omega⟩ 2} : Set α) =
            {f i 0, f i 1, f i 2} := by simp [f', h0, hk1, i.isLt]
        rw [heq, ← rank3_range3, hfrow i]
  · rw [rank3_range3]
    have heq :
        ({f' ⟨k, by omega⟩ 0, f' ⟨k, by omega⟩ 1, f' ⟨k, by omega⟩ 2} : Set α) = {z2, y2, x2} := by
      simp [f', show k ≠ 0 by omega, show k ≠ k - 1 by omega]
    rw [heq, triple_swap13, hrowk]
  · intro i hilt
    by_cases h0 : i.val = 0
    · have hi0 : i = i0 := Fin.ext h0; subst hi0; simp [f', i0]
    · have hk1 : i.val ≠ k - 1 := by omega
      simp [f', h0, hk1, i.isLt]
  · intro j
    rw [rank3_range3_diag (by omega)]
    have hjlt := j.isLt
    by_cases hjk2 : j.val < k - 2
    · have h0 : (⟨(j.val + 0) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) =
        ⟨j.val, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      have h1 :
          (⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) =
              ⟨j.val + 1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      have h2 :
          (⟨(j.val + 2) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) =
              ⟨j.val + 2, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      have hm0 : (⟨(j.val + 0) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨j.val, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      have hm1 : (⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨j.val + 1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      have hm2 : (⟨(j.val + 2) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨j.val + 2, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [h0, h1, h2]
      have e0 : f' ⟨j.val, by omega⟩ 0 = f ⟨j.val, by omega⟩ 0 := by
        by_cases hj0 : j.val = 0
        · have hfin : (⟨j.val, by omega⟩ : Fin k) = i0 := Fin.ext hj0
          rw [hfin]; dsimp only [f']; rw [dite_eq_left hj0]; rfl
        · dsimp only [f']; rw [dite_eq_right hj0, dite_eq_right (by omega), dite_eq_left (by omega)]
      have e1 : f' ⟨j.val + 1, by omega⟩ 1 = f ⟨j.val + 1, by omega⟩ 1 := by
        dsimp only [f']
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
      have e2 : f' ⟨j.val + 2, by omega⟩ 2 = f ⟨j.val + 2, by omega⟩ 2 := by
        by_cases hj2 : j.val + 2 = k - 1
        · have hfin : (⟨j.val + 2, by omega⟩ : Fin k) = ik1 := Fin.ext hj2
          rw [hfin]; dsimp only [f']; rw [dite_eq_right (by omega), dite_eq_left hj2]; rfl
        · dsimp only [f']; rw [dite_eq_right (by omega), dite_eq_right hj2, dite_eq_left (by omega)]
      rw [e0, e1, e2]
      have hc := hfcol ⟨j.val, by omega⟩
      rw [rank3_range3_diag (by omega)] at hc
      rw [hm0, hm1, hm2] at hc; exact hc
    · by_cases hjeq2 : j.val = k - 2
      · have h0 : (⟨(j.val + 0) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) =
          ⟨k - 2, by omega⟩ :=
          Fin.ext (by dsimp; rw [hjeq2]; exact Nat.mod_eq_of_lt (by omega))
        have h1 :
            (⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨k - 1, by omega⟩ :=
          Fin.ext (by
            dsimp; rw [hjeq2, show k - 2 + 1 = k - 1 by omega]
            exact Nat.mod_eq_of_lt (by omega))
        have h2 :
            (⟨(j.val + 2) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨k, by omega⟩ :=
          Fin.ext (by
            dsimp; rw [hjeq2, show k - 2 + 2 = k by omega]
            exact Nat.mod_eq_of_lt (by omega))
        rw [h0, h1, h2]
        have e0 : f' ⟨k - 2, by omega⟩ 0 = f ik2 0 := by
          simp [f', show k - 2 ≠ 0 by omega, show k - 2 ≠ k - 1 by omega,
            show k - 2 < k by omega, ik2]
        have e1 : f' ⟨k - 1, by omega⟩ 1 = y1' := by
          simp [f', show k - 1 ≠ 0 by omega]
        have e2 : f' ⟨k, by omega⟩ 2 = x2 := by
          simp [f', show k ≠ 0 by omega, show k ≠ k - 1 by omega]
        rw [e0, e1, e2]; exact hN1
      · by_cases hjeq1 : j.val = k - 1
        · have h0 : (⟨(j.val + 0) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) =
            ⟨k - 1, by omega⟩ :=
            Fin.ext (by dsimp; rw [hjeq1]; exact Nat.mod_eq_of_lt (by omega))
          have h1 :
              (⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨k, by omega⟩ :=
            Fin.ext (by
              dsimp; rw [hjeq1, show k - 1 + 1 = k by omega]
              exact Nat.mod_eq_of_lt (by omega))
          have h2 :
              (⟨(j.val + 2) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨0, by omega⟩ :=
            Fin.ext (by dsimp; rw [hjeq1, show k - 1 + 2 = k + 1 by omega, Nat.mod_self])
          rw [h0, h1, h2]
          have e0 : f' ⟨k - 1, by omega⟩ 0 = z1' := by
            simp [f', show k - 1 ≠ 0 by omega]
          have e1 : f' ⟨k, by omega⟩ 1 = y2 := by
            simp [f', show k ≠ 0 by omega, show k ≠ k - 1 by omega]
          have e2 : f' ⟨0, by omega⟩ 2 = x3' := by simp [f']
          rw [e0, e1, e2]; exact hN2
        · have hjeqk : j.val = k := by omega
          have h0 :
              (⟨(j.val + 0) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨k, by omega⟩ :=
            Fin.ext (by dsimp; rw [hjeqk]; exact Nat.mod_eq_of_lt (by omega))
          have h1 :
              (⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨0, by omega⟩ :=
            Fin.ext (by dsimp; rw [hjeqk, Nat.mod_self])
          have h2 :
              (⟨(j.val + 2) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨1, by omega⟩ :=
            Fin.ext (by
              dsimp; rw [hjeqk, show k + 2 = 1 + (k + 1) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
          rw [h0, h1, h2]
          have e0 : f' ⟨k, by omega⟩ 0 = z2 := by
            simp [f', show k ≠ 0 by omega, show k ≠ k - 1 by omega]
          have e1 : f' ⟨0, by omega⟩ 1 = y3' := by simp [f']
          have e2 : f' ⟨1, by omega⟩ 2 = f i1 2 := by
            simp [f', show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ k - 1 by omega,
              show 1 < k by omega, i1]
          rw [e0, e1, e2]; exact hN3

/-- **Rank-3 Cyclic-Band Theorem (`HasCyclicBand M 3 k` for all `k ≥ 2`, 100% Analytic):** -/
theorem rank3_cyclic_band (hM : M.eRank = 3) {k : ℕ} (hk : 2 ≤ k) :
    HasCyclicBand M 3 k := by
  have hrange3 : ∀ (g : Fin 3 → α), Set.range g = {g 0, g 1, g 2} := fun g => by
    ext a; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨d, rfl⟩; fin_cases d <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  -- First prove k = 2 and k = 3, then induct k ≥ 3 via `rank3_insert_preserving_pins`!
  have hk2 : HasCyclicBand M 3 2 := by
    apply hasCyclicBand_of_range hM
    intro B hB
    obtain ⟨x0, y0, z0, x1, y1, z1, h0, h1, hc0, hc1⟩ :=
      rank3_symm_exchange hM (hB 0) (hB 1)
    let f : Fin 2 → Fin 3 → α := fun i d =>
      if i.val = 0 then (match d.val with | 0 => z0 | 1 => y0 | _ => x0)
      else (match d.val with | 0 => z1 | 1 => y1 | _ => x1)
    refine ⟨f, fun i => ?_, fun j => ?_⟩
    · rw [hrange3]; fin_cases i
      · simpa [f, triple_swap13] using h0
      · simpa [f, triple_swap13] using h1
    · rw [hrange3]; fin_cases j
      · simpa [f] using hc0
      · simpa [f] using hc1
  by_cases heq2 : k = 2
  · subst heq2; exact hk2
  · have hk3 : 3 ≤ k := by omega
    clear heq2 hk
    induction k, hk3 using Nat.le_induction with
    | base =>
      apply hasCyclicBand_of_range hM
      intro B hB
      obtain ⟨f2, hf2row, hf2col⟩ :=
        hk2 (fun i => B ⟨i.val, by omega⟩) (fun i => hB ⟨i.val, by omega⟩)
      have hC1 : M.IsBase {f2 0 0, f2 1 1, f2 0 2} := by
        have h := hf2col 0; rw [hrange3] at h; simpa using h
      have hC2 : M.IsBase {f2 1 0, f2 0 1, f2 1 2} := by
        have h := hf2col 1; rw [hrange3] at h; simpa using h
      have hB1 : M.IsBase {f2 1 0, f2 1 1, f2 1 2} := by
        rw [← hrange3 (f2 1), (hf2row 1).2]; exact hB 1
      have hB0 : M.IsBase {f2 0 0, f2 0 1, f2 0 2} := by
        rw [← hrange3 (f2 0), (hf2row 0).2]; exact hB 0
      obtain ⟨y1', z1', x3', y3', x2, y2, z2, hsw1, hsw2, hrowk, hN1, hN2, hN3⟩ :=
        rank3_basis_insertion hM hC1 hC2 (hB 2)
          (isBase_rank3_indep2_12 hM hB1).symm (isBase_rank3_indep2_23 hM hB0).symm
      let f : Fin 3 → Fin 3 → α := fun i d =>
        match i.val, d.val with
        | 0, 0 => f2 0 0 | 0, 1 => y3' | 0, _ => x3'
        | 1, 0 => z1' | 1, 1 => y1' | 1, _ => f2 1 2
        | _, 0 => z2 | _, 1 => y2 | _, _ => x2
      refine ⟨f, fun i => ?_, fun j => ?_⟩
      · rw [hrange3]; fin_cases i
        · dsimp only [f]
          have hb0 : B ⟨0, by decide⟩ = Set.range (f2 0) := (hf2row 0).2.symm
          rw [hb0, hrange3]
          rcases hsw2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact triple_swap23 (f2 0 0) (f2 0 2) (f2 0 1)
        · dsimp only [f]
          have hb1 : B ⟨1, by decide⟩ = Set.range (f2 1) := (hf2row 1).2.symm
          rw [hb1, hrange3]
          rcases hsw1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact triple_swap12 (f2 1 1) (f2 1 0) (f2 1 2)
        · dsimp only [f]; rw [triple_swap13]; exact hrowk
      · rw [hrange3]; fin_cases j
        · exact hN1
        · exact hN2
        · exact hN3
    | succ k hk ih =>
      apply hasCyclicBand_of_range hM
      intro B hB
      obtain ⟨f, hfrow, hfcol⟩ := ih (fun i => B ⟨i.val, by omega⟩) (fun i => hB ⟨i.val, by omega⟩)
      obtain ⟨f', hf'sub, hf'k, _, hf'col⟩ :=
        rank3_insert_preserving_pins hk hM (fun i => B ⟨i.val, by omega⟩)
          (fun i => hB ⟨i.val, by omega⟩) (B ⟨k, by omega⟩) (hB ⟨k, by omega⟩)
          f (fun i => (hfrow i).2) hfcol
      refine ⟨f', fun i => ?_, hf'col⟩
      by_cases hi : i.val < k
      · exact hf'sub ⟨i.val, hi⟩
      · have hik : i = ⟨k, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
        rw [hik]; exact hf'k

/-- **Wendy Chan's 1995 Theorem (`rota_rank3`):** Rota's Basis Conjecture holds for every
rank-3 matroid. -/
theorem rota_rank3 (M : Matroid α) : SatisfiesRota M 3 := fun hM =>
  satisfiesRota_of_hasCyclicBand (rank3_cyclic_band hM (by omega)) hM

private lemma rank3_pinned_m1 {M : Matroid α} (hM : M.eRank = 3)
    {k : ℕ} (hk : 3 ≤ k) (p : α) :
    HasContiguousPinnedCyclicBand M 3 p k 1 := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro B hB hpin
    obtain ⟨f, hfrow, hfcol⟩ := rank3_cyclic_band hM (by decide) B hB
    have hp0 : p ∈ Set.range (f 0) := by rw [(hfrow 0).2]; exact hpin 0 (by decide)
    obtain ⟨c, hc⟩ := hp0
    let g : Fin 3 → Fin 3 → α := fun i d => f i ⟨(d.val + c.val) % 3, Nat.mod_lt _ (by decide)⟩
    have hgrow : ∀ i, Set.range (g i) = B i := by
      intro i; rw [← (hfrow i).2]; ext a; simp only [mem_range, g]
      constructor
      · rintro ⟨d, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨u, rfl⟩
        refine ⟨⟨(u.val + 3 - c.val) % 3, Nat.mod_lt _ (by decide)⟩, ?_⟩
        congr 1; apply Fin.ext; dsimp; have := u.isLt; have := c.isLt; omega
    refine ⟨g,
      fun i => ⟨injective_of_range_encard (hgrow i) ((hB i).encard_eq_eRank.trans hM), hgrow i⟩,
      fun _ i hi => ?_, fun j => ?_⟩
    · have hi0 : i = 0 := Fin.ext (by dsimp at hi ⊢; omega)
      rw [hi0]; dsimp only [g]
      have hfin : (⟨(0 + c.val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = c :=
        Fin.ext (by simp [Nat.mod_eq_of_lt c.isLt])
      rw [hfin, hc]
    · let j0 : Fin 3 := ⟨(j.val + 3 - c.val) % 3, Nat.mod_lt _ (by decide)⟩
      have hdiag : Set.range (fun d : Fin 3 =>
          g ⟨(j.val + d.val) % 3, Nat.mod_lt _ (by decide)⟩ d) =
          Set.range (fun u : Fin 3 =>
            f ⟨(j0.val + u.val) % 3, Nat.mod_lt _ (by decide)⟩ u) := by
        ext a; simp only [mem_range, g]
        constructor
        · rintro ⟨d, rfl⟩
          let u : Fin 3 := ⟨(d.val + c.val) % 3, Nat.mod_lt _ (by decide)⟩
          refine ⟨u, ?_⟩
          have h1 : (j0.val + u.val) % 3 = (j.val + d.val) % 3 := by
            dsimp only [j0, u]; have := j.isLt; have := c.isLt; have := d.isLt; omega
          congr 1; exact Fin.ext h1
        · rintro ⟨u, rfl⟩
          let d : Fin 3 := ⟨(u.val + 3 - c.val) % 3, Nat.mod_lt _ (by decide)⟩
          refine ⟨d, ?_⟩
          have h1 : (j.val + d.val) % 3 = (j0.val + u.val) % 3 := by
            dsimp only [j0, d]; have := j.isLt; have := c.isLt; have := u.isLt; omega
          have h2 : (d.val + c.val) % 3 = u.val := by
            dsimp only [d]; have := c.isLt; have := u.isLt; omega
          have hf1 : (⟨(j.val + d.val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) =
              ⟨(j0.val + u.val) % 3, Nat.mod_lt _ (by decide)⟩ := Fin.ext h1
          have hf2 : (⟨(d.val + c.val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = u := Fin.ext h2
          rw [hf1, hf2]
      rw [hdiag]; exact hfcol j0
  | succ k hk ih =>
    intro B hB hpin
    obtain ⟨f, hfrow, hfpin, hfcol⟩ :=
      ih (fun i => B ⟨i.val, by omega⟩) (fun i => hB ⟨i.val, by omega⟩)
        (fun i hi => hpin ⟨i.val, by omega⟩ hi)
    obtain ⟨f', hf'sub, hf'k, hf'pin, hf'col⟩ :=
      rank3_insert_preserving_pins hk hM (fun i => B ⟨i.val, by omega⟩)
        (fun i => hB ⟨i.val, by omega⟩) (B ⟨k, by omega⟩) (hB ⟨k, by omega⟩)
        f (fun i => (hfrow i).2) hfcol
    have hf'row : ∀ i, Set.range (f' i) = B i := fun i => by
      by_cases hi : i.val < k
      · exact hf'sub ⟨i.val, hi⟩
      · have hik : i = ⟨k, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
        rw [hik]; exact hf'k
    refine ⟨f',
      fun i => ⟨injective_of_range_encard (hf'row i) ((hB i).encard_eq_eRank.trans hM), hf'row i⟩,
      fun _ i hi => ?_, hf'col⟩
    have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by dsimp at hi ⊢; omega)
    rw [hi0]
    calc f' ⟨0, by omega⟩ 0 = f ⟨0, by omega⟩ 0 := hf'pin ⟨0, by omega⟩ (by omega)
      _ = p := hfpin (by decide) ⟨0, by omega⟩ (by omega)

private lemma rank3_pinned_m_ge2_base {M : Matroid α} (hM : M.eRank = 3)
    {m : ℕ} (hm2 : 2 ≤ m) (p : α) :
    HasContiguousPinnedCyclicBand M 3 p (m + 1) m := by
  intro B hB hpin
  -- First build all-pinned m × 3 cyclic band on rows 0..m-1 via M / {p}
  obtain ⟨f, hfrow, hfpin, hfcol⟩ :=
    all_pinned_of_contract_cyclic_band hM (by decide) (by omega)
      (fun hp => rank2_cyclic_band (eRank_contract_singleton hp hM (by decide)) hm2)
      (fun i : Fin m => B ⟨i.val, by omega⟩)
      (fun i => hB ⟨i.val, by omega⟩)
      (fun i hi => hpin ⟨i.val, by omega⟩ hi)
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let im1 : Fin m := ⟨m - 1, by omega⟩
  let im2 : Fin m := ⟨m - 2, by omega⟩
  have hp_eq : ∀ i : Fin m, f i 0 = p := fun i => hfpin (by decide) i i.isLt
  have hDm2 : M.IsBase {p, f im1 1, f i0 2} := by
    have h := hfcol im2
    rw [rank3_range3_diag (by omega)] at h
    have hm0 : (⟨(im2.val + 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = im2 :=
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    have hm1 : (⟨(im2.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = im1 :=
      Fin.ext (by
        dsimp only [im2, im1]; rw [show m - 2 + 1 = m - 1 by omega]
        exact Nat.mod_eq_of_lt (by omega))
    have hm2' : (⟨(im2.val + 2) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i0 :=
      Fin.ext (by dsimp only [im2, i0]; rw [show m - 2 + 2 = m by omega, Nat.mod_self])
    rw [hm0, hm1, hm2', hp_eq im2] at h; exact h
  have hDm1 : M.IsBase {p, f i0 1, f i1 2} := by
    have h := hfcol im1
    rw [rank3_range3_diag (by omega)] at h
    have hm0 : (⟨(im1.val + 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = im1 :=
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    have hm1 : (⟨(im1.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i0 :=
      Fin.ext (by dsimp only [im1, i0]; rw [show m - 1 + 1 = m by omega, Nat.mod_self])
    have hm2' : (⟨(im1.val + 2) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i1 :=
      Fin.ext (by
        dsimp only [im1, i1]; rw [show m - 1 + 2 = 1 + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
    rw [hm0, hm1, hm2', hp_eq im1] at h; exact h
  -- Verify the 3 lines L0 = cl{y0, z1}, L1 = cl{p, z0}, L2 = cl{p, y_{m-1}}
  -- satisfy Hall's conditions!
  have hI0 : Indep2 M (f i0 1) (f i1 2) := isBase_rank3_indep2_23 hM hDm1
  have hI1 : Indep2 M p (f i0 2) := isBase_rank3_indep2_13 hM hDm2
  have hI2 : Indep2 M p (f im1 1) := isBase_rank3_indep2_12 hM hDm2
  have hp_not0 : p ∉ M.closure {f i0 1, f i1 2} :=
    isBase_rank3_notMem_closure hM (triple_rot1 p (f i0 1) (f i1 2) ▸ hDm1)
  have hz0_not2 : f i0 2 ∉ M.closure {p, f im1 1} := isBase_rank3_notMem_closure hM hDm2
  have hne01 : M.closure {f i0 1, f i1 2} ≠ M.closure {p, f i0 2} := fun heq =>
    hp_not0 (heq ▸ M.mem_closure_of_mem' (by simp) hI1.mem_ground_left)
  have hne02 : M.closure {f i0 1, f i1 2} ≠ M.closure {p, f im1 1} := fun heq =>
    hp_not0 (heq ▸ M.mem_closure_of_mem' (by simp) hI2.mem_ground_left)
  have hne12 : M.closure {p, f i0 2} ≠ M.closure {p, f im1 1} := fun heq =>
    hz0_not2 (heq ▸ M.mem_closure_of_mem' (by simp) hI1.mem_ground_right)
  have htri : ∀ b, M.Indep {b} → b ∈ M.closure {f i0 1, f i1 2} →
      b ∈ M.closure {p, f i0 2} → b ∈ M.closure {p, f im1 1} → False := by
    intro b hb hb0 hb1 hb2
    have hbp : Par M b p := par_of_mem_inter_ne hM hI1 hI2 hne12 hb hI1.indep_left
      hb1 hb2 (M.mem_closure_of_mem' (by simp) hI1.mem_ground_left)
      (M.mem_closure_of_mem' (by simp) hI2.mem_ground_left)
    exact hp_not0 (M.closure_subset_closure_of_subset_closure
      (singleton_subset_iff.mpr hb0) hbp.symm.2.2)
  -- Apply Hall's Marriage Theorem on 3 lines!
  obtain ⟨xm, ym, zm, hBm_eq, hD_m, hD_m1, hD_m2⟩ :=
    rank3_hall_three_lines_insertion hM hI0 hI1 hI2 (hB ⟨m, by omega⟩) hne01 hne02 hne12 htri
  -- Append row m = (xm, ym, zm) with ZERO swaps on rows 0..m-1!
  let f' : Fin (m + 1) → Fin 3 → α := fun i d =>
    if hi : i.val < m then f ⟨i.val, hi⟩ d
    else match d.val with | 0 => xm | 1 => ym | _ => zm
  have hf'row : ∀ i, Set.range (f' i) = B i := by
    intro i; by_cases hi : i.val < m
    · have heq : Set.range (f' i) = Set.range (f ⟨i.val, hi⟩) := by
        congr 1; funext d; simp [f', hi]
      rw [heq, (hfrow ⟨i.val, hi⟩).2]
    · have him : i = ⟨m, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
      rw [him, rank3_range3]
      have heq :
          ({f' ⟨m, by omega⟩ 0, f' ⟨m, by omega⟩ 1, f' ⟨m, by omega⟩ 2} : Set α) =
            {xm, ym, zm} := by
        simp [f']
      rw [heq, hBm_eq]
  refine ⟨f',
    fun i => ⟨injective_of_range_encard (hf'row i) ((hB i).encard_eq_eRank.trans hM), hf'row i⟩,
    fun _ i hi => by
      dsimp only [f']; rw [dite_eq_left hi]; exact hp_eq ⟨i.val, hi⟩,
    fun j => ?_⟩
  rw [rank3_range3_diag (by omega)]
  have hjlt := j.isLt
  by_cases hjm2 : j.val < m - 2
  · have h0 : (⟨(j.val + 0) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) =
      ⟨j.val, by omega⟩ :=
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    have h1 :
        (⟨(j.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) =
            ⟨j.val + 1, by omega⟩ :=
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    have h2 :
        (⟨(j.val + 2) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) =
            ⟨j.val + 2, by omega⟩ :=
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    have hm0 : (⟨(j.val + 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨j.val, by omega⟩ :=
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    have hm1 : (⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨j.val + 1, by omega⟩ :=
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    have hm2' : (⟨(j.val + 2) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨j.val + 2, by omega⟩ :=
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [h0, h1, h2]
    have e0 : f' ⟨j.val, by omega⟩ 0 = f ⟨j.val, by omega⟩ 0 := by
      simp [f', show j.val < m by omega]
    have e1 : f' ⟨j.val + 1, by omega⟩ 1 = f ⟨j.val + 1, by omega⟩ 1 := by
      simp [f', show j.val + 1 < m by omega]
    have e2 : f' ⟨j.val + 2, by omega⟩ 2 = f ⟨j.val + 2, by omega⟩ 2 := by
      simp [f', show j.val + 2 < m by omega]
    rw [e0, e1, e2]
    have hc := hfcol ⟨j.val, by omega⟩
    rw [rank3_range3_diag (by omega)] at hc
    rw [hm0, hm1, hm2'] at hc; exact hc
  · by_cases hjeq2 : j.val = m - 2
    · have h0 : (⟨(j.val + 0) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) =
        ⟨m - 2, by omega⟩ :=
        Fin.ext (by rw [hjeq2]; exact Nat.mod_eq_of_lt (by omega))
      have h1 :
          (⟨(j.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) =
              ⟨m - 1, by omega⟩ :=
        Fin.ext (by
          rw [hjeq2, show m - 2 + 1 = m - 1 by omega]
          exact Nat.mod_eq_of_lt (by omega))
      have h2 :
          (⟨(j.val + 2) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨m, by omega⟩ :=
        Fin.ext (by rw [hjeq2, show m - 2 + 2 = m by omega]; exact Nat.mod_eq_of_lt (by omega))
      rw [h0, h1, h2]
      have e0 : f' ⟨m - 2, by omega⟩ 0 = p := by
        simp only [f', show m - 2 < m by omega, dite_true]; exact hp_eq im2
      have e1 : f' ⟨m - 1, by omega⟩ 1 = f im1 1 := by simp [f', show m - 1 < m by omega, im1]
      have e2 : f' ⟨m, by omega⟩ 2 = zm := by simp [f']
      rw [e0, e1, e2]; exact hD_m2
    · by_cases hjeq1 : j.val = m - 1
      · have h0 : (⟨(j.val + 0) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) =
          ⟨m - 1, by omega⟩ :=
          Fin.ext (by dsimp; rw [hjeq1]; exact Nat.mod_eq_of_lt (by omega))
        have h1 :
            (⟨(j.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨m, by omega⟩ :=
          Fin.ext (by
            dsimp; rw [hjeq1, show m - 1 + 1 = m by omega]
            exact Nat.mod_eq_of_lt (by omega))
        have h2 :
            (⟨(j.val + 2) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp; rw [hjeq1, show m - 1 + 2 = m + 1 by omega, Nat.mod_self])
        rw [h0, h1, h2]
        have e0 : f' ⟨m - 1, by omega⟩ 0 = p := by
          simp only [f', show m - 1 < m by omega, dite_true]; exact hp_eq im1
        have e1 : f' ⟨m, by omega⟩ 1 = ym := by simp [f']
        have e2 : f' ⟨0, by omega⟩ 2 = f i0 2 := by simp [f', show 0 < m by omega, i0]
        rw [e0, e1, e2]; exact triple_swap23 p (f i0 2) ym ▸ hD_m1
      · have hjeqm : j.val = m := by omega
        have h0 :
            (⟨(j.val + 0) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨m, by omega⟩ :=
          Fin.ext (by dsimp; rw [hjeqm]; exact Nat.mod_eq_of_lt (by omega))
        have h1 :
            (⟨(j.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp; rw [hjeqm, Nat.mod_self])
        have h2 :
            (⟨(j.val + 2) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = ⟨1, by omega⟩ :=
          Fin.ext (by
            dsimp; rw [hjeqm, show m + 2 = 1 + (m + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
        rw [h0, h1, h2]
        have e0 : f' ⟨m, by omega⟩ 0 = xm := by simp [f']
        have e1 : f' ⟨0, by omega⟩ 1 = f i0 1 := by simp [f', show 0 < m by omega, i0]
        have e2 : f' ⟨1, by omega⟩ 2 = f i1 2 := by simp [f', show 1 < m by omega, i1]
        rw [e0, e1, e2]; exact triple_rot2 (f i0 1) (f i1 2) xm ▸ hD_m

/-- **Theorem B2 (`rank3_pinned_cyclic_band`, 100% Purely Analytic, ZERO SAT):**
For EVERY rank-3 matroid `M` (finite or infinite, simple or non-simple, representable or not),
every element `p`, every `k ≥ 3`, and every `m ≤ k`, `M` admits a contiguous `m`-pinned cyclic
3-band of length `k` at `p`. -/
theorem rank3_pinned_cyclic_band {M : Matroid α} (hM : M.eRank = 3)
    {k m : ℕ} (hk : 3 ≤ k) (hm : m ≤ k) (p : α) :
    HasContiguousPinnedCyclicBand M 3 p k m := by
  -- Case 1: m = 0 (unpinned)
  by_cases hm0 : m = 0
  · subst hm0; intro B hB _
    obtain ⟨f, hrow, hcol⟩ := rank3_cyclic_band hM (by omega) B hB
    exact ⟨f, hrow, fun _ i hi => absurd hi (Nat.not_lt_zero _), hcol⟩
  -- Case 2: m = k (all-pinned via M / {p} + Rank-2 Cyclic Band)
  by_cases hmk : m = k
  · subst hmk
    exact all_pinned_of_contract_cyclic_band hM (by decide) (by omega)
      (fun hp => rank2_cyclic_band (eRank_contract_singleton hp hM (by decide)) (by omega))
  -- Case 3: m = 1
  by_cases hm1 : m = 1
  · subst hm1; exact rank3_pinned_m1 hM hk p
  -- Case 4: 2 ≤ m ≤ k - 1 (base k = m + 1 via M/{p} + Hall-on-3-lines, then induct k ≥ m + 1)
  · have hm2 : 2 ≤ m := by omega
    have hkm1 : m + 1 ≤ k := by omega
    induction k, hkm1 using Nat.le_induction with
    | base => exact rank3_pinned_m_ge2_base hM hm2 p
    | succ k hkm ih =>
      intro B hB hpin
      obtain ⟨f, hfrow, hfpin, hfcol⟩ :=
        ih (by omega) (by omega) (by omega) (fun i => B ⟨i.val, by omega⟩)
          (fun i => hB ⟨i.val, by omega⟩) (fun i hi => hpin ⟨i.val, by omega⟩ hi)
      obtain ⟨f', hf'sub, hf'k, hf'pin, hf'col⟩ :=
        rank3_insert_preserving_pins (by omega) hM (fun i => B ⟨i.val, by omega⟩)
          (fun i => hB ⟨i.val, by omega⟩) (B ⟨k, by omega⟩) (hB ⟨k, by omega⟩)
          f (fun i => (hfrow i).2) hfcol
      have hf'row : ∀ i, Set.range (f' i) = B i := fun i => by
        by_cases hi : i.val < k
        · exact hf'sub ⟨i.val, hi⟩
        · have hik : i = ⟨k, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
          rw [hik]; exact hf'k
      refine ⟨f',
        fun i => ⟨injective_of_range_encard (hf'row i) ((hB i).encard_eq_eRank.trans hM), hf'row i⟩,
        fun _ i hi => ?_, hf'col⟩
      have hilt : i.val < k := by omega
      have hilt1 : i.val < k - 1 := by omega
      calc f' i 0 = f' ⟨i.val, by omega⟩ 0 := rfl
        _ = f ⟨i.val, hilt⟩ 0 := hf'pin ⟨i.val, hilt⟩ hilt1
        _ = p := hfpin (by decide) ⟨i.val, hilt⟩ hi

/-- Unified cyclic-band theorem for all ranks `1 ≤ r ≤ 3` and `k ≥ r` (100% Analytic). -/
theorem rank_le_three_cyclic_band {M : Matroid α} {r k : ℕ}
    (hM : M.eRank = r) (hr1 : 1 ≤ r) (hr3 : r ≤ 3) (hrk : r ≤ k) :
    HasCyclicBand M r k := by
  interval_cases r
  · exact rank1_cyclic_band hM hrk
  · exact rank2_cyclic_band hM hrk
  · exact rank3_cyclic_band hM (by omega)

/-- Unified Theorem B2: contiguous pinned cyclic band for ALL ranks `1 ≤ r ≤ 3`,
`k ≥ r`, `m ≤ k`. -/
theorem rank_le_three_pinned_cyclic_band {M : Matroid α} {r k m : ℕ}
    (hM : M.eRank = r) (hr1 : 1 ≤ r) (hr3 : r ≤ 3) (hrk : r ≤ k) (hm : m ≤ k) (p : α) :
    HasContiguousPinnedCyclicBand M r p k m := by
  interval_cases r
  · exact rank1_pinned_cyclic_band hM hrk p m
  · exact rank2_pinned_cyclic_band hM hrk p m
  · exact rank3_pinned_cyclic_band hM hrk hm p

end Rank3Analytic

end Rota2Sum

end

end Papers.rota_2sum_rank5
