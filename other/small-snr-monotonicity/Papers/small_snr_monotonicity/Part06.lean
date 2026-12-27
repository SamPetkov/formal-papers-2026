module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Noise-Induced Spectral Outliers and Non-Monotonicity in SNR for High-Dimensional
Mixture Models",
Hexagon 2612.01055v1 (30 November 2026), https://hexagonmath.org/2612.01055v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/small-snr-monotonicity-lean/tree/e3628960cc343105228fad220a247d0ea617bd0f
-/

public import Papers.small_snr_monotonicity.Part05

/-!
# Noise-Induced Spectral Outliers and Non-Monotonicity in SNR for High-Dimensional Mixture Models
(Part 6)

Part 6 of 17 of the Lean 4 formalization of Hexagon `2612.01055v1`.
-/

namespace Papers.small_snr_monotonicity

@[expose] public section

open Filter Topology
open scoped BigOperators Matrix
namespace SolveAll.SmallSNRMonotonicity
section GaussianExpectation

lemma givensMat_mulVec {q : ℕ} {i j : Fin q} (hij : i ≠ j) (c s : ℝ) (g : Fin q → ℝ) (r : Fin q) :
    (givensMat i j c s *ᵥ g) r =
      if r = i then c * g i - s * g j
      else if r = j then s * g i + c * g j
      else g r := by
  simp only [Matrix.mulVec, dotProduct, givensMat]
  by_cases hri : r = i
  · subst hri; simp only [ite_true]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : ∑ col ∈ (Finset.univ.erase r).erase j,
        (if col = r then c else if col = j then -s else 0) * g col = 0 :=
      Finset.sum_eq_zero fun col hcol => by
        have h1 : col ≠ j := (Finset.mem_erase.mp hcol).1
        have h2 : col ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hcol).2).1
        simp [h1, h2]
    rw [hrest]; simp [hij.symm]; ring
  · simp only [ite_eq_right hri]
    by_cases hrj : r = j
    · subst hrj; simp only [ite_true]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ r⟩)]
      have hrest : ∑ col ∈ (Finset.univ.erase i).erase r,
          (if col = i then s else if col = r then c else 0) * g col = 0 :=
        Finset.sum_eq_zero fun col hcol => by
          have h1 : col ≠ r := (Finset.mem_erase.mp hcol).1
          have h2 : col ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hcol).2).1
          simp [h1, h2]
      rw [hrest]; simp [hij.symm]
    · simp only [ite_eq_right hrj]
      rw [Finset.sum_eq_single r (fun col _ hne => by simp [hne.symm]) (fun h =>
        absurd (Finset.mem_univ r) h)]
      simp

lemma givensMat_transpose {q : ℕ} {i j : Fin q} (hij : i ≠ j) (c s : ℝ) :
    (givensMat i j c s)ᵀ = givensMat i j c (-s) := by
  ext r col
  simp only [Matrix.transpose_apply, givensMat]
  by_cases hri : r = i <;> by_cases hrj : r = j <;> by_cases hci : col = i <;> by_cases hcj : col =
    j
  all_goals try (subst_vars; exact absurd rfl hij)
  all_goals simp [hri, hrj, hci, hcj, hij.symm, eq_comm]

lemma givensMat_orth {q : ℕ} {i j : Fin q} (hij : i ≠ j) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    (givensMat i j c s)ᵀ * givensMat i j c s = 1 := by
  ext r col
  rw [givensMat_transpose hij, Matrix.one_apply]
  have hcol : ∀ (M : Matrix (Fin q) (Fin q) ℝ), M r col = (M *ᵥ Pi.single col 1) r := fun M => by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hcol (givensMat i j c (-s) * givensMat i j c s),
    ← Matrix.mulVec_mulVec, givensMat_mulVec hij, givensMat_mulVec hij,
    givensMat_mulVec hij, givensMat_mulVec hij]
  simp only [Pi.single_apply, ite_true, ite_eq_right hij, ite_eq_right hij.symm]
  by_cases hri : r = i <;> by_cases hrj : r = j <;> by_cases hci : col = i <;> by_cases hcj : col =
    j
  · exact absurd (hri.symm.trans hrj) hij
  · exact absurd (hri.symm.trans hrj) hij
  · exact absurd (hri.symm.trans hrj) hij
  · exact absurd (hri.symm.trans hrj) hij
  · exact absurd (hci.symm.trans hcj) hij
  · subst hri; subst hci; simp only [ite_true, hij, ite_false]; linear_combination hcs
  · subst hri; subst hcj; simp only [ite_true, hij, ite_false]; ring
  · subst hri; simp only [ite_true, Ne.symm hci, Ne.symm hcj, ite_false]; ring
  · exact absurd (hci.symm.trans hcj) hij
  · subst hrj; subst hci; simp only [ite_true, hij.symm, ite_false]; ring
  · subst hrj; subst hcj; simp only [ite_true, hij.symm, ite_false]; linear_combination hcs
  · subst hrj; simp only [ite_true, hij.symm, Ne.symm hci, Ne.symm hcj, ite_false]; ring
  · exact absurd (hci.symm.trans hcj) hij
  · subst hci; simp only [hri, hrj, ite_false]
  · subst hcj; simp only [hri, hrj, ite_false]
  · simp only [hri, hrj, ite_false]

lemma gaussExpect_givens_zero_one {q : ℕ} {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    {h : (Fin (q + 2) → ℝ) → ℝ} (hh : PolyGrowth (q + 2) h) :
    gaussExpect (q + 2) (fun g => h (givensMat (0 : Fin (q + 2)) 1 c s *ᵥ g)) =
      gaussExpect (q + 2) h := by
  obtain ⟨hFc, C, hC, m, hFbd⟩ := polyGrowth_two_slice hh
  have h01 : (0 : Fin (q + 2)) ≠ 1 := Fin.ne_of_val_ne (by simp)
  have hmatch : ∀ x y : ℝ,
      gaussExpect q (fun v => h (givensMat (0 : Fin (q + 2)) 1 c s *ᵥ Fin.cons x (Fin.cons y v))) =
        gaussExpect q (fun v => h (Fin.cons (c * x - s * y) (Fin.cons (s * x + c * y) v))) :=
          fun x y =>
    gaussExpect_congr fun v => by
      congr 1; ext k
      rw [givensMat_mulVec h01]
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) k
      · simp
      · simp [h01.symm]
      · have h0 : l.succ.succ ≠ (0 : Fin (q + 2)) := Fin.succ_ne_zero _
        have h1 : l.succ.succ ≠ (1 : Fin (q + 2)) := fun heq => by
          have := congrArg Fin.val heq; simp at this
        simp [h0, h1]
  simp only [gaussExpect]
  rw [gaussExpect1D_congr fun x => gaussExpect1D_congr fun y => hmatch x y]
  exact gaussExpect2D_givens (H :=
    fun p => gaussExpect q (fun v => h (Fin.cons p.1 (Fin.cons p.2 v))))
    hFc hC hFbd hcs

lemma gaussExpect_givens {q : ℕ} {i j : Fin q} (hij : i ≠ j) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    {h : (Fin q → ℝ) → ℝ} (hh : PolyGrowth q h) :
    gaussExpect q (fun g => h (givensMat i j c s *ᵥ g)) = gaussExpect q h := by
  match q with
  | 0 => exact Fin.elim0 i
  | 1 => exact absurd (Subsingleton.elim i j) hij
  | q + 2 =>
    have h01 : (0 : Fin (q + 2)) ≠ 1 := Fin.ne_of_val_ne (by simp)
    set τ₁ : Equiv.Perm (Fin (q + 2)) := Equiv.swap 0 i
    set j' : Fin (q + 2) := τ₁ j
    have hj'_ne0 : j' ≠ 0 := by
      intro h0
      have : j = τ₁ 0 := by rw [← h0]; simp [j', τ₁]
      simp [τ₁] at this; exact hij this.symm
    set τ₂ : Equiv.Perm (Fin (q + 2)) := Equiv.swap 1 j'
    have hσ0 : τ₁ (τ₂ 0) = i := by
      rw [Equiv.swap_apply_of_ne_of_ne h01 hj'_ne0.symm]
      exact Equiv.swap_apply_left 0 i
    have hσ1 : τ₁ (τ₂ 1) = j := by
      rw [Equiv.swap_apply_left]; simp [j', τ₁]
    set σ : Equiv.Perm (Fin (q + 2)) := τ₂.trans τ₁
    have hσ_0 : σ 0 = i := hσ0
    have hσ_1 : σ 1 = j := hσ1
    have hconj : ∀ g : Fin (q + 2) → ℝ,
        givensMat i j c s *ᵥ g = (givensMat (0 : Fin (q + 2)) 1 c s *ᵥ (g ∘ σ)) ∘ σ.symm :=
          fun g => by
      ext r
      simp only [Function.comp_apply]
      rw [givensMat_mulVec hij, givensMat_mulVec h01]
      by_cases hri : r = i
      · rw [hri]
        have hsr : σ.symm i = 0 := σ.symm_apply_eq.mpr hσ_0.symm
        simp [hsr, hσ_0, hσ_1]
      · by_cases hrj : r = j
        · rw [hrj]
          have hsr : σ.symm j = 1 := σ.symm_apply_eq.mpr hσ_1.symm
          simp [hij.symm, hsr, hσ_0, hσ_1, h01.symm]
        · have hne0 : σ.symm r ≠ 0 := fun heq => hri (by rw [← hσ_0, ← heq, σ.apply_symm_apply])
          have hne1 : σ.symm r ≠ 1 := fun heq => hrj (by rw [← hσ_1, ← heq, σ.apply_symm_apply])
          simp [hri, hrj, hne0, hne1]
    have h_perm_inv : ∀ (f : (Fin (q + 2) → ℝ) → ℝ), PolyGrowth (q + 2) f →
        gaussExpect (q + 2) (fun g => f (g ∘ σ)) = gaussExpect (q + 2) f := fun f hf => by
      have h1 : ∀ g, f (g ∘ σ) = f ((g ∘ τ₁) ∘ τ₂) := fun g => rfl
      rw [gaussExpect_congr h1]
      calc gaussExpect (q + 2) (fun g => f ((g ∘ τ₁) ∘ τ₂))
          = gaussExpect (q + 2) (fun g => f (g ∘ τ₂)) :=
            gaussExpect_swap 0 i (h := fun g => f (g ∘ τ₂)) (polyGrowth_comp_perm τ₂ hf)
        _ = gaussExpect (q + 2) f := gaussExpect_swap 1 j' (h := f) hf
    have h_perm_symm : ∀ (f : (Fin (q + 2) → ℝ) → ℝ), PolyGrowth (q + 2) f →
        gaussExpect (q + 2) (fun g => f (g ∘ σ.symm)) = gaussExpect (q + 2) f := fun f hf => by
      have h := h_perm_inv (fun g => f (g ∘ σ.symm)) (polyGrowth_comp_perm σ.symm hf)
      have hid : ∀ g : Fin (q + 2) → ℝ, f ((g ∘ σ) ∘ σ.symm) = f g := fun g => by
        congr 1; ext k; simp
      rw [gaussExpect_congr hid] at h
      exact h.symm
    let h' : (Fin (q + 2) → ℝ) → ℝ := fun g => h (g ∘ σ.symm)
    have hh' : PolyGrowth (q + 2) h' := polyGrowth_comp_perm σ.symm hh
    calc gaussExpect (q + 2) (fun g => h (givensMat i j c s *ᵥ g))
        = gaussExpect (q + 2) (fun g => h' (givensMat (0 : Fin (q + 2)) 1 c s *ᵥ (g ∘ σ))) :=
          gaussExpect_congr fun g => by dsimp only [h']; rw [hconj g]
      _ = gaussExpect (q + 2) (fun g => h' (givensMat (0 : Fin (q + 2)) 1 c s *ᵥ g)) :=
          h_perm_inv (fun g => h' (givensMat (0 : Fin (q + 2)) 1 c s *ᵥ g))
            (polyGrowth_comp_mulVec _ hh')
      _ = gaussExpect (q + 2) h' := gaussExpect_givens_zero_one hcs hh'
      _ = gaussExpect (q + 2) h := h_perm_symm h hh

/-- Build an orthogonal matrix `G` (product of Givens rotations and optional sign flip) mapping
unit `u` to `e₀`
such that `gaussExpect` is invariant under `Gᵀ`. -/
lemma exists_orth_to_e0_preserving_gaussExpect {q : ℕ} (u : Fin (q + 1) → ℝ) (hu : u ⬝ᵥ u = 1) :
    ∃ G : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ,
      Gᵀ * G = 1 ∧ G *ᵥ u = Pi.single 0 1 ∧
      ∀ h : (Fin (q + 1) → ℝ) → ℝ, PolyGrowth (q + 1) h →
        gaussExpect (q + 1) (fun g => h (Gᵀ *ᵥ g)) = gaussExpect (q + 1) h := by
  have hstep : ∀ k : ℕ, k ≤ q →
      ∃ G : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ,
        Gᵀ * G = 1 ∧
        (∀ j : Fin (q + 1), 1 ≤ j.val → j.val ≤ k → (G *ᵥ u) j = 0) ∧
        ∀ h : (Fin (q + 1) → ℝ) → ℝ, PolyGrowth (q + 1) h →
          gaussExpect (q + 1) (fun g => h (Gᵀ *ᵥ g)) = gaussExpect (q + 1) h := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨1, by simp, fun j hj1 hj0 => by omega, fun h _ => gaussExpect_congr fun g => by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨G, hG_orth, hG_zero, hG_inv⟩ := ih (by omega)
      set j : Fin (q + 1) := ⟨k + 1, by omega⟩
      have h0j : (0 : Fin (q + 1)) ≠ j := Fin.ne_of_val_ne (by simp [j])
      set w : Fin (q + 1) → ℝ := G *ᵥ u
      set r : ℝ := Real.sqrt ((w 0) ^ 2 + (w j) ^ 2)
      by_cases hr : r = 0
      · have hsq0 : (w 0) ^ 2 + (w j) ^ 2 = 0 := by
          have hsq := Real.sq_sqrt (show 0 ≤ (w 0) ^ 2 + (w j) ^ 2 by positivity)
          dsimp only [r] at hr
          rw [hr] at hsq; linarith
        have hwj : w j = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w j)]
        refine ⟨G, hG_orth, fun j' hj'1 hj'k => ?_, hG_inv⟩
        by_cases heq : j'.val = k + 1
        · have : j' = j := Fin.ext heq
          rw [this]; exact hwj
        · exact hG_zero j' hj'1 (by omega)
      · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
        set c : ℝ := w 0 / r
        set s : ℝ := w j / r
        have hcs : c ^ 2 + s ^ 2 = 1 := by
          dsimp only [c, s]
          have hrsq : r ^ 2 = (w 0) ^ 2 + (w j) ^ 2 := Real.sq_sqrt (by positivity)
          field_simp [hr_pos.ne']; linarith
        set R : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ := givensMat 0 j c (-s)
        have hR_orth : Rᵀ * R = 1 := givensMat_orth h0j (by simpa [neg_sq] using hcs)
        refine ⟨R * G, ?_, ?_, ?_⟩
        · calc (R * G)ᵀ * (R * G) = Gᵀ * (Rᵀ * R) * G := by
                rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
            _ = Gᵀ * 1 * G := by rw [hR_orth]
            _ = Gᵀ * G := by rw [Matrix.mul_one]
            _ = 1 := hG_orth
        · intro j' hj'1 hj'k
          rw [← Matrix.mulVec_mulVec]
          change (R *ᵥ w) j' = 0
          rw [givensMat_mulVec h0j]
          have hj'0 : j' ≠ 0 := by intro h0; rw [h0] at hj'1; simp at hj'1
          simp only [ite_eq_right hj'0]
          by_cases heq : j' = j
          · subst heq; simp only [ite_true]; dsimp only [c, s]; field_simp [hr_pos.ne']; ring
          · simp only [ite_eq_right heq]
            have hne_val : j'.val ≠ k + 1 := fun hv => heq (Fin.ext hv)
            exact hG_zero j' hj'1 (by omega)
        · intro h hh
          have hT : (R * G)ᵀ = Gᵀ * givensMat 0 j c s := by
            rw [Matrix.transpose_mul, givensMat_transpose h0j, neg_neg]
          rw [hT]
          have hrew : ∀ g, h ((Gᵀ * givensMat 0 j c s) *ᵥ g) = h (Gᵀ *ᵥ (givensMat 0 j c s *ᵥ g)) :=
            fun g => by rw [Matrix.mulVec_mulVec]
          rw [gaussExpect_congr hrew]
          calc gaussExpect (q + 1) (fun g => h (Gᵀ *ᵥ (givensMat 0 j c s *ᵥ g)))
              = gaussExpect (q + 1) (fun g => h (Gᵀ *ᵥ g)) :=
                gaussExpect_givens h0j hcs (h :=
                  fun g => h (Gᵀ *ᵥ g)) (polyGrowth_comp_mulVec Gᵀ hh)
            _ = gaussExpect (q + 1) h := hG_inv h hh
  obtain ⟨G, hG_orth, hG_zero, hG_inv⟩ := hstep q le_rfl
  set w : Fin (q + 1) → ℝ := G *ᵥ u
  have hw_zero : ∀ j : Fin (q + 1), j ≠ 0 → w j = 0 := fun j hj =>
    hG_zero j (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj)) (Nat.lt_succ_iff.mp j.isLt)
  have hw_norm : w ⬝ᵥ w = 1 := by
    calc w ⬝ᵥ w = (G *ᵥ u) ⬝ᵥ (G *ᵥ u) := rfl
      _ = u ⬝ᵥ (Gᵀ *ᵥ (G *ᵥ u)) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      _ = u ⬝ᵥ ((Gᵀ * G) *ᵥ u) := by rw [Matrix.mulVec_mulVec]
      _ = u ⬝ᵥ u := by rw [hG_orth, Matrix.one_mulVec]
      _ = 1 := hu
  have hw0_sq : (w 0) ^ 2 = 1 := by
    have hsum : w ⬝ᵥ w = w 0 * w 0 := by
      unfold dotProduct
      rw [Finset.sum_eq_single (0 : Fin (q + 1)) (fun j _ hj => by rw [hw_zero j hj, mul_zero])
        (fun h => absurd (Finset.mem_univ 0) h)]
    nlinarith
  rcases sq_eq_one_iff.mp hw0_sq with hw0 | hw0
  · refine ⟨G, hG_orth, ?_, hG_inv⟩
    ext j
    by_cases hj : j = 0
    · subst hj; simp [w, hw0]
    · rw [Pi.single_apply, ite_eq_right hj]; exact hw_zero j hj
  · -- Flip sign of coordinate 0 via D = diag(-1, 1, ..., 1)
    let D : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
      Matrix.diagonal (fun i : Fin (q + 1) => if i = 0 then (-1 : ℝ) else 1)
    have hD_symm : Dᵀ = D := Matrix.diagonal_transpose _
    have hD_sq : D * D = 1 := by
      ext i j; simp only [D, Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; by_cases hi : i = 0 <;> simp [hi]
      · simp [hij]
    have hD_mv : ∀ g : Fin (q + 1) → ℝ, D *ᵥ g = Function.update g 0 (-g 0) := fun g => by
      ext i; simp only [D, Matrix.mulVec_diagonal]
      by_cases hi : i = 0
      · subst hi; simp
      · simp [Function.update, hi]
    refine ⟨D * G, ?_, ?_, ?_⟩
    · calc (D * G)ᵀ * (D * G) = Gᵀ * (Dᵀ * D) * G := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = Gᵀ * 1 * G := by rw [hD_symm, hD_sq]
        _ = 1 := by rw [Matrix.mul_one, hG_orth]
    · ext j
      rw [← Matrix.mulVec_mulVec]
      change (D *ᵥ w) j = (Pi.single 0 (1 : ℝ) : Fin (q + 1) → ℝ) j
      rw [hD_mv]
      by_cases hj : j = 0
      · subst hj; simp [hw0]
      · simp [Function.update, hj, hw_zero j hj]
    · intro h hh
      rw [Matrix.transpose_mul, hD_symm]
      have hrew : ∀ g, h ((Gᵀ * D) *ᵥ g) = h (Gᵀ *ᵥ Function.update g 0 (-g 0)) := fun g => by
        rw [← Matrix.mulVec_mulVec, hD_mv]
      rw [gaussExpect_congr hrew]
      calc gaussExpect (q + 1) (fun g => h (Gᵀ *ᵥ Function.update g 0 (-g 0)))
          = gaussExpect (q + 1) (fun g => h (Gᵀ *ᵥ g)) :=
            gaussExpect_neg_coord 0 (h := fun g => h (Gᵀ *ᵥ g)) (polyGrowth_comp_mulVec Gᵀ hh)
        _ = gaussExpect (q + 1) h := hG_inv h hh

/-- Full `O(q)` orthogonal invariance of standard multivariate Gaussian expectation `gaussExpect
q`. -/
theorem gaussExpect_orth : ∀ {q : ℕ} {Q : Matrix (Fin q) (Fin q) ℝ}, Qᵀ * Q = 1 →
    ∀ {h : (Fin q → ℝ) → ℝ}, PolyGrowth q h →
    gaussExpect q (fun g => h (Q *ᵥ g)) = gaussExpect q h := by
  intro q
  induction q with
  | zero =>
    intro Q _ h _
    exact gaussExpect_congr fun g => by congr 1; ext i; exact Fin.elim0 i
  | succ q ih =>
    intro Q hQ h hh
    set u : Fin (q + 1) → ℝ := Q *ᵥ Pi.single 0 1
    have hu : u ⬝ᵥ u = 1 := by
      have he0 : (Pi.single 0 (1 : ℝ) : Fin (q + 1) → ℝ) ⬝ᵥ Pi.single 0 1 = 1 := by
        simp [dotProduct, Pi.single_apply]
      calc u ⬝ᵥ u = (Q *ᵥ Pi.single 0 1) ⬝ᵥ (Q *ᵥ Pi.single 0 1) := rfl
        _ = Pi.single 0 1 ⬝ᵥ (Qᵀ *ᵥ (Q *ᵥ Pi.single 0 1)) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
        _ = Pi.single 0 1 ⬝ᵥ ((Qᵀ * Q) *ᵥ Pi.single 0 1) := by rw [Matrix.mulVec_mulVec]
        _ = 1 := by rw [hQ, Matrix.one_mulVec, he0]
    obtain ⟨G, hG_orth, hGu, hG_inv⟩ := exists_orth_to_e0_preserving_gaussExpect u hu
    have hG_right : G * Gᵀ = 1 := mul_eq_one_comm.mp hG_orth
    set R : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ := G * Q
    have hR_orth : Rᵀ * R = 1 := by
      calc Rᵀ * R = Qᵀ * (Gᵀ * G) * Q := by
            dsimp only [R]; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = Qᵀ * 1 * Q := by rw [hG_orth]
        _ = 1 := by rw [Matrix.mul_one, hQ]
    have hR_right : R * Rᵀ = 1 := mul_eq_one_comm.mp hR_orth
    have hRe0 : R *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
      dsimp only [R]; rw [← Matrix.mulVec_mulVec]; exact hGu
    have hR_col0 : ∀ i : Fin (q + 1), R i 0 = if i = 0 then 1 else 0 := fun i => by
      have hi := congrFun hRe0 i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hi
    have hR_row0 : ∀ j : Fin (q + 1), j ≠ 0 → R 0 j = 0 := by
      have h00 : (R * Rᵀ) 0 0 = 1 := by rw [hR_right]; simp
      rw [Matrix.mul_apply] at h00
      simp only [Matrix.transpose_apply] at h00
      rw [Fin.sum_univ_succ] at h00
      have hR00 : R 0 0 = 1 := by simpa using hR_col0 0
      rw [hR00, one_mul] at h00
      have hsum0 : ∑ k : Fin q, R 0 k.succ * R 0 k.succ = 0 := by linarith
      intro j hj
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj
      have hle : R 0 k.succ * R 0 k.succ ≤ ∑ l : Fin q, R 0 l.succ * R 0 l.succ :=
        Finset.single_le_sum (f := fun l => R 0 l.succ * R 0 l.succ)
          (fun l _ => mul_self_nonneg _) (Finset.mem_univ k)
      have hnn : 0 ≤ R 0 k.succ * R 0 k.succ := mul_self_nonneg _
      exact mul_self_eq_zero.mp (le_antisymm (hle.trans_eq hsum0) hnn)
    let R' : Matrix (Fin q) (Fin q) ℝ := fun i j => R i.succ j.succ
    have hR'_orth : R'ᵀ * R' = 1 := by
      ext i j
      have hij : (Rᵀ * R) i.succ j.succ =
        (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) i.succ j.succ := by
        rw [hR_orth]
      rw [Matrix.mul_apply, Fin.sum_univ_succ] at hij
      simp only [Matrix.transpose_apply, Matrix.one_apply, Fin.succ_inj] at hij ⊢
      rw [hR_row0 i.succ (Fin.succ_ne_zero i), zero_mul, zero_add] at hij
      rw [Matrix.mul_apply]; simp_rw [Matrix.transpose_apply]; simpa [R'] using hij
    have hR_cons : ∀ (x : ℝ) (v : Fin q → ℝ), R *ᵥ Fin.cons x v = Fin.cons x (R' *ᵥ v) :=
      fun x v => by
      ext i
      refine Fin.cases ?_ (fun k => ?_) i
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        rw [show R 0 0 = 1 by simpa using hR_col0 0, one_mul]
        have hz : ∑ l : Fin q, R 0 l.succ * v l = 0 :=
          Finset.sum_eq_zero fun l _ => by rw [hR_row0 l.succ (Fin.succ_ne_zero l), zero_mul]
        linarith
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, R']
        rw [show R k.succ 0 = 0 by simpa [Fin.succ_ne_zero] using hR_col0 k.succ, zero_mul,
          zero_add]
    have hQ_eq : Q = Gᵀ * R := by
      dsimp only [R]; rw [← Matrix.mul_assoc, hG_orth, Matrix.one_mul]
    let hG : (Fin (q + 1) → ℝ) → ℝ := fun w => h (Gᵀ *ᵥ w)
    have hhG : PolyGrowth (q + 1) hG := polyGrowth_comp_mulVec Gᵀ hh
    calc gaussExpect (q + 1) (fun g => h (Q *ᵥ g))
        = gaussExpect (q + 1) (fun g => hG (R *ᵥ g)) :=
          gaussExpect_congr fun g => by dsimp only [hG]; rw [hQ_eq, Matrix.mulVec_mulVec]
      _ = gaussExpect1D (fun x => gaussExpect q (fun v => hG (Fin.cons x (R' *ᵥ v)))) := by
          simp only [gaussExpect]
          exact gaussExpect1D_congr fun x => gaussExpect_congr fun v => by rw [hR_cons x v]
      _ = gaussExpect1D (fun x => gaussExpect q (fun v => hG (Fin.cons x v))) :=
          gaussExpect1D_congr fun x => ih hR'_orth (polyGrowth_cons_slice hhG x)
      _ = gaussExpect (q + 1) hG := rfl
      _ = gaussExpect (q + 1) h := hG_inv h hh

/-! #### Projections and Standard Moments of `g ~ N(0, I_q)` -/

/-- Projection of `g ~ N(0, I_q)` along any unit vector `u` (`u ⬝ᵥ u = 1`) has standard 1D normal
law. -/
lemma gaussExpect_dot_unit {q : ℕ} {u : Fin q → ℝ} (hu : u ⬝ᵥ u = 1)
    {f : ℝ → ℝ} (hf : PolyGrowth 1 (fun v => f (v 0))) :
    gaussExpect q (fun g => f (u ⬝ᵥ g)) = gaussExpect1D f := by
  cases q with
  | zero =>
    have : u ⬝ᵥ u = 0 := by simp [dotProduct]
    linarith
  | succ q =>
    obtain ⟨Q, hQ_orth, _, hQe0⟩ := exists_orth_mulVec_e0 u hu
    have hQ_right : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ_orth
    have hQT_orth : (Qᵀ)ᵀ * Qᵀ = 1 := by rwa [Matrix.transpose_transpose]
    have hdot : ∀ g : Fin (q + 1) → ℝ, u ⬝ᵥ g = (Qᵀ *ᵥ g) 0 := fun g => by
      have h1 : u ⬝ᵥ g = g ⬝ᵥ (Q *ᵥ Pi.single 0 1) := by rw [← hQe0, dotProduct_comm]
      rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simp [dotProduct, Pi.single_apply]
    have hf_first : PolyGrowth (q + 1) (fun g => f (g 0)) := by
      rcases hf with ⟨hfc, C, hC, m, hbd⟩
      have hf1 : Continuous f := hfc.comp (continuous_pi fun _ => continuous_id)
      refine ⟨hf1.comp (continuous_apply 0), C, hC, m, fun g => ?_⟩
      have h0 := hbd (fun _ => g 0)
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h0
      have hle : |g 0| ^ m ≤ ∑ i : Fin (q + 1), |g i| ^ m :=
        Finset.single_le_sum (f :=
          fun i => |g i| ^ m) (fun i _ => pow_nonneg (abs_nonneg _) m) (Finset.mem_univ 0)
      have h1 : 1 + |g 0| ^ m ≤ 1 + ∑ i : Fin (q + 1), |g i| ^ m := by linarith
      exact h0.trans (mul_le_mul_of_nonneg_left h1 hC)
    calc gaussExpect (q + 1) (fun g => f (u ⬝ᵥ g))
        = gaussExpect (q + 1) (fun g => f ((Qᵀ *ᵥ g) 0)) :=
          gaussExpect_congr fun g => by rw [hdot g]
      _ = gaussExpect (q + 1) (fun g => f (g 0)) :=
          gaussExpect_orth hQT_orth (h := fun g => f (g 0)) hf_first
      _ = gaussExpect1D f := gaussExpect_only_first hf

lemma gaussExpect_coord_sq {q : ℕ} (i : Fin q) : gaussExpect q (fun g => (g i) ^ 2) = 1 := by
  have hu : (Pi.single i (1 : ℝ) : Fin q → ℝ) ⬝ᵥ Pi.single i 1 = 1 := by
    simp [dotProduct, Pi.single_apply]
  have hf : PolyGrowth 1 (fun v => (v 0) ^ 2) := by
    have hc := polyGrowth_coord (q := 1) 0
    simpa [sq] using polyGrowth_mul hc hc
  have h := gaussExpect_dot_unit (f := fun t => t ^ 2) hu hf
  rw [gaussExpect1D_sq] at h
  refine (gaussExpect_congr fun g => ?_).trans h
  simp [dotProduct, Pi.single_apply]

lemma gaussExpect_coord_mul {q : ℕ} (i j : Fin q) :
    gaussExpect q (fun g => g i * g j) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; simp only [ite_true]
    simpa [sq] using gaussExpect_coord_sq i
  · simp only [ite_eq_right hij]
    have hh : PolyGrowth q (fun g => g i * g j) :=
      polyGrowth_mul (polyGrowth_coord i) (polyGrowth_coord j)
    have hneg := gaussExpect_neg_coord i hh
    have hrew : ∀ g : Fin q → ℝ,
        Function.update g i (-g i) i * Function.update g i (-g i) j = -(g i * g j) := fun g => by
      simp [Function.update, Ne.symm hij]
    rw [gaussExpect_congr hrew] at hneg
    have hm1 : gaussExpect q (fun g => -(g i * g j)) = -gaussExpect q (fun g => g i * g j) := by
      have := gaussExpect_const_mul (-1) hh
      simpa using this
    linarith

lemma gaussExpect_coord_eq_zero {q : ℕ} (i : Fin q) : gaussExpect q (fun g => g i) = 0 := by
  have hh := polyGrowth_coord (q := q) i
  have hneg := gaussExpect_neg_coord i hh
  have hrew : ∀ g : Fin q → ℝ, Function.update g i (-g i) i = -g i := fun g => by simp
  rw [gaussExpect_congr hrew] at hneg
  have hm1 : gaussExpect q (fun g => -g i) = -gaussExpect q (fun g => g i) := by
    simpa using gaussExpect_const_mul (-1) hh
  linarith

/-! ### 5.5 Exact 2D Cone Integrals and Off-Strip Limit Theorems -/

lemma sq_add_one_mul_gaussPdf_le_two (x : ℝ) : (x ^ 2 + 1) * gaussPdf x ≤ 2 := by
  unfold gaussPdf
  have h1 : 1 + x ^ 2 / 2 ≤ rexp (x ^ 2 / 2) := rexp_ge_one_add_of_nonneg (by positivity)
  have h2 : (x ^ 2 + 1) / 2 ≤ rexp (x ^ 2 / 2) := by linarith
  have hrew : -(x ^ 2) / 2 = -(x ^ 2 / 2) := by ring
  rw [hrew, rexp_neg]
  have hpos : 0 < rexp (x ^ 2 / 2) := rexp_pos _
  rw [← div_eq_mul_inv, div_le_iff₀ hpos]
  linarith

lemma gaussExpect2_eq_iter (h : ℝ → ℝ → ℝ) :
    gaussExpect 2 (fun u => h (u 0) (u 1)) =
      gaussExpect1D (fun x => gaussExpect1D (fun y => h x y)) := by
  simp only [gaussExpect, Fin.cons_zero, Fin.cons_one]

lemma gaussExpect3_drop_third (h : ℝ → ℝ → ℝ) :
    gaussExpect 3 (fun u => h (u 0) (u 1)) = gaussExpect 2 (fun u => h (u 0) (u 1)) := by
  simp only [gaussExpect, Fin.cons_zero, Fin.cons_one, gaussExpect1D_const]

/-- Smooth 3-class softmax cone indicator in `(U₀, U₁)` coordinates: equals `1/3` in expectation
for all `T`. -/
noncomputable def coneSmooth (T x y : ℝ) : ℝ :=
  (1 + rexp (-(T / Real.sqrt 2) * (Real.sqrt 3 * x - y)) +
       rexp (-(T / Real.sqrt 2) * (Real.sqrt 3 * x + y)))⁻¹

lemma coneSmooth_pos (T x y : ℝ) : 0 < coneSmooth T x y := by
  unfold coneSmooth
  have h1 := rexp_pos (-(T / Real.sqrt 2) * (Real.sqrt 3 * x - y))
  have h2 := rexp_pos (-(T / Real.sqrt 2) * (Real.sqrt 3 * x + y))
  exact inv_pos.mpr (by linarith)

lemma coneSmooth_le_one (T x y : ℝ) : coneSmooth T x y ≤ 1 := by
  unfold coneSmooth
  have hden : 1 ≤ 1 + rexp (-(T / Real.sqrt 2) * (Real.sqrt 3 * x - y)) +
      rexp (-(T / Real.sqrt 2) * (Real.sqrt 3 * x + y)) := by
    linarith [rexp_pos (-(T / Real.sqrt 2) * (Real.sqrt 3 * x - y)),
      rexp_pos (-(T / Real.sqrt 2) * (Real.sqrt 3 * x + y))]
  exact inv_le_one_of_one_le₀ hden

lemma continuous_coneSmooth (T : ℝ) : Continuous (fun p : ℝ × ℝ => coneSmooth T p.1 p.2) := by
  unfold coneSmooth
  refine ((continuous_const.add (continuous_rexp.comp
    (continuous_const.mul ((continuous_const.mul continuous_fst).sub continuous_snd)))).add
    (continuous_rexp.comp
    (continuous_const.mul ((continuous_const.mul continuous_fst).add continuous_snd)))).inv₀ fun
      p => ?_
  dsimp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Function.comp_apply]
  linarith [rexp_pos (-(T / Real.sqrt 2) * (Real.sqrt 3 * p.1 - p.2)),
    rexp_pos (-(T / Real.sqrt 2) * (Real.sqrt 3 * p.1 + p.2))]

lemma coneSmooth_inside_bound {T δ x y : ℝ} (hT : 0 ≤ T) (h : Real.sqrt 3 * x ≥ |y| + δ) :
    |coneSmooth T x y - 1| ≤ 2 * rexp (-(T / Real.sqrt 2) * δ) := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : δ ≤ Real.sqrt 3 * x - y := by linarith [le_abs_self y]
  have h2 : δ ≤ Real.sqrt 3 * x + y := by linarith [neg_abs_le y]
  have he1 : rexp (-(T / Real.sqrt 2) * (Real.sqrt 3 * x - y)) ≤ rexp (-(T / Real.sqrt 2) * δ) :=
    rexp_mono (by nlinarith [div_nonneg hT hs2.le])
  have he2 : rexp (-(T / Real.sqrt 2) * (Real.sqrt 3 * x + y)) ≤ rexp (-(T / Real.sqrt 2) * δ) :=
    rexp_mono (by nlinarith [div_nonneg hT hs2.le])
  set a := rexp (-(T / Real.sqrt 2) * (Real.sqrt 3 * x - y))
  set b := rexp (-(T / Real.sqrt 2) * (Real.sqrt 3 * x + y))
  have ha : 0 < a := rexp_pos _
  have hb : 0 < b := rexp_pos _
  have hdiff : coneSmooth T x y - 1 = -(a + b) / (1 + a + b) := by
    have hcs : coneSmooth T x y = (1 + a + b)⁻¹ := rfl
    rw [hcs]
    have hden : 1 + a + b ≠ 0 := by linarith
    field_simp [hden]; ring
  rw [hdiff, abs_div, abs_neg, abs_of_pos (by linarith : 0 < a + b), abs_of_pos (by
    linarith : 0 < 1 + a + b)]
  have hle1 : (a + b) / (1 + a + b) ≤ a + b := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

lemma coneSmooth_outside_bound {T δ x y : ℝ} (hT : 0 ≤ T) (h : Real.sqrt 3 * x ≤ |y| - δ) :
    |coneSmooth T x y| ≤ rexp (-(T / Real.sqrt 2) * δ) := by
  rw [abs_of_pos (coneSmooth_pos T x y)]
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hcase : -(Real.sqrt 3 * x - y) ≥ δ ∨ -(Real.sqrt 3 * x + y) ≥ δ := by
    rcases le_total 0 y with hy | hy
    · left; rw [abs_of_nonneg hy] at h; linarith
    · right; rw [abs_of_nonpos hy] at h; linarith
  unfold coneSmooth
  rcases hcase with hc | hc
  · have hexp : rexp ((T / Real.sqrt 2) * δ) ≤ rexp (-(T / Real.sqrt 2) * (Real.sqrt 3 * x - y)) :=
      rexp_mono (by nlinarith [div_nonneg hT hs2.le])
    have hden : rexp ((T / Real.sqrt 2) * δ) ≤
        1 + rexp (-(T / Real.sqrt 2) * (Real.sqrt 3 * x - y)) +
            rexp (-(T / Real.sqrt 2) * (Real.sqrt 3 * x + y)) := by
      linarith [rexp_pos (-(T / Real.sqrt 2) * (Real.sqrt 3 * x + y))]
    have hinv := inv_anti₀ (rexp_pos _) hden
    have hneg : -(T / Real.sqrt 2) * δ = -((T / Real.sqrt 2) * δ) := by ring
    rwa [hneg, rexp_neg]
  · have hexp : rexp ((T / Real.sqrt 2) * δ) ≤ rexp (-(T / Real.sqrt 2) * (Real.sqrt 3 * x + y)) :=
      rexp_mono (by nlinarith [div_nonneg hT hs2.le])
    have hden : rexp ((T / Real.sqrt 2) * δ) ≤
        1 + rexp (-(T / Real.sqrt 2) * (Real.sqrt 3 * x - y)) +
            rexp (-(T / Real.sqrt 2) * (Real.sqrt 3 * x + y)) := by
      linarith [rexp_pos (-(T / Real.sqrt 2) * (Real.sqrt 3 * x - y))]
    have hinv := inv_anti₀ (rexp_pos _) hden
    have hneg : -(T / Real.sqrt 2) * δ = -((T / Real.sqrt 2) * δ) := by ring
    rwa [hneg, rexp_neg]

/-- Exact symmetry identity `E[coneSmooth T (U₀, U₁)] = 1/3` for all `T : ℝ` via 3×3 orthogonal
rotation. -/
theorem gaussExpect_coneSmooth (T : ℝ) :
    gaussExpect 2 (fun u => coneSmooth T (u 0) (u 1)) = 1 / 3 := by
  let s : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i z =>
    rexp (T * z i) / (rexp (T * z 0) + rexp (T * z 1) + rexp (T * z 2))
  have hs_pg : ∀ i : Fin 3, PolyGrowth 3 (s i) := fun i => by
    have hden_pos : ∀ z : Fin 3 → ℝ, 0 < rexp (T * z 0) + rexp (T * z 1) + rexp (T * z 2) :=
      fun z => by
      linarith [rexp_pos (T * z 0), rexp_pos (T * z 1), rexp_pos (T * z 2)]
    have hc : Continuous (s i) := by
      refine (continuous_rexp.comp (continuous_const.mul (continuous_apply i))).div ?_ (fun z =>
        (hden_pos z).ne')
      exact ((continuous_rexp.comp (continuous_const.mul (continuous_apply 0))).add
        (continuous_rexp.comp (continuous_const.mul (continuous_apply 1)))).add
        (continuous_rexp.comp (continuous_const.mul (continuous_apply 2)))
    refine polyGrowth_of_bounded hc zero_le_one fun z => ?_
    have hpos : 0 < s i z := div_pos (rexp_pos _) (hden_pos z)
    rw [abs_of_pos hpos, div_le_one (hden_pos z)]
    have h0 := rexp_pos (T * z 0)
    have h1 := rexp_pos (T * z 1)
    have h2 := rexp_pos (T * z 2)
    fin_cases i
    · change rexp (T * z 0) ≤ _; linarith
    · change rexp (T * z 1) ≤ _; linarith
    · change rexp (T * z 2) ≤ _; linarith
  have hs01 : gaussExpect 3 (s 1) = gaussExpect 3 (s 0) := by
    have hrew : ∀ z : Fin 3 → ℝ, s 1 z = s 0 (z ∘ Equiv.swap 0 1) := fun z => by
      dsimp only [s, Function.comp_apply]
      have h01 : (0 : Fin 3) ≠ 1 := by decide
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne h20 h21]
      ring
    rw [gaussExpect_congr hrew]
    exact gaussExpect_swap 0 1 (hs_pg 0)
  have hs02 : gaussExpect 3 (s 2) = gaussExpect 3 (s 0) := by
    have hrew : ∀ z : Fin 3 → ℝ, s 2 z = s 0 (z ∘ Equiv.swap 0 2) := fun z => by
      dsimp only [s, Function.comp_apply]
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      have h12 : (1 : Fin 3) ≠ 2 := by decide
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne h10 h12]
      ring
    rw [gaussExpect_congr hrew]
    exact gaussExpect_swap 0 2 (hs_pg 0)
  have hs_sum : gaussExpect 3 (s 0) = 1 / 3 := by
    have h1 : ∀ z : Fin 3 → ℝ, s 0 z + s 1 z + s 2 z = 1 := fun z => by
      dsimp only [s]
      have hpos : rexp (T * z 0) + rexp (T * z 1) + rexp (T * z 2) ≠ 0 := by
        linarith [rexp_pos (T * z 0), rexp_pos (T * z 1), rexp_pos (T * z 2)]
      field_simp [hpos]
    have htot := gaussExpect_congr h1
    rw [gaussExpect_const, gaussExpect_add (polyGrowth_add (hs_pg 0) (hs_pg 1)) (hs_pg 2),
      gaussExpect_add (hs_pg 0) (hs_pg 1), hs01, hs02] at htot
    linarith
  -- Explicit 3×3 orthogonal matrix mapping (U₀, U₁, U₂) to (Z₀, Z₁, Z₂)
  set s2 : ℝ := Real.sqrt 2
  set s3 : ℝ := Real.sqrt 3
  set s6 : ℝ := Real.sqrt 6
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs6_sq : s6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs2_ne : s2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs3_ne : s3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs6_ne : s6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs6_eq : s6 = s2 * s3 := by
    dsimp only [s6, s2, s3]; rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  let Q₃ : Matrix (Fin 3) (Fin 3) ℝ :=
    ![![s2 / s3, 0, 1 / s3],
      ![-1 / s6, 1 / s2, 1 / s3],
      ![-1 / s6, -1 / s2, 1 / s3]]
  have hQ₃_orth : Q₃ᵀ * Q₃ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (rw [Matrix.mul_apply]; simp_rw [Matrix.transpose_apply]
       simp [Q₃, Fin.sum_univ_three]) <;>
      field_simp [hs2_ne, hs3_ne, hs6_ne] <;>
      nlinarith [hs2_sq, hs3_sq, hs6_sq, hs6_eq]
  have hmatch : ∀ u : Fin 3 → ℝ, s 0 (Q₃ *ᵥ u) = coneSmooth T (u 0) (u 1) := by
    intro u
    have hz0 : (Q₃ *ᵥ u) 0 = (s2 / s3) * u 0 + (1 / s3) * u 2 := by
      simp [Q₃, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hz1 : (Q₃ *ᵥ u) 1 = (-1 / s6) * u 0 + (1 / s2) * u 1 + (1 / s3) * u 2 := by
      simp [Q₃, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hz2 : (Q₃ *ᵥ u) 2 = (-1 / s6) * u 0 + (-1 / s2) * u 1 + (1 / s3) * u 2 := by
      simp [Q₃, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hd1 : (Q₃ *ᵥ u) 1 - (Q₃ *ᵥ u) 0 = -(s3 * u 0 - u 1) / s2 := by
      rw [hz0, hz1, hs6_eq]; field_simp [hs2_ne, hs3_ne]; linear_combination u 0 * (hs3_sq - hs2_sq)
    have hd2 : (Q₃ *ᵥ u) 2 - (Q₃ *ᵥ u) 0 = -(s3 * u 0 + u 1) / s2 := by
      rw [hz0, hz2, hs6_eq]; field_simp [hs2_ne, hs3_ne]; linear_combination u 0 * (hs3_sq - hs2_sq)
    dsimp only [s, coneSmooth]
    have he0 : rexp (T * (Q₃ *ᵥ u) 0) ≠ 0 := (rexp_pos _).ne'
    have hdiv1 : rexp (T * (Q₃ *ᵥ u) 1) / rexp (T * (Q₃ *ᵥ u) 0) =
        rexp (-(T / s2) * (s3 * u 0 - u 1)) := by
      rw [← rexp_sub]; congr 1
      calc T * (Q₃ *ᵥ u) 1 - T * (Q₃ *ᵥ u) 0 = T * ((Q₃ *ᵥ u) 1 - (Q₃ *ᵥ u) 0) := by ring
        _ = T * (-(s3 * u 0 - u 1) / s2) := by rw [hd1]
        _ = -(T / s2) * (s3 * u 0 - u 1) := by ring
    have hdiv2 : rexp (T * (Q₃ *ᵥ u) 2) / rexp (T * (Q₃ *ᵥ u) 0) =
        rexp (-(T / s2) * (s3 * u 0 + u 1)) := by
      rw [← rexp_sub]; congr 1
      calc T * (Q₃ *ᵥ u) 2 - T * (Q₃ *ᵥ u) 0 = T * ((Q₃ *ᵥ u) 2 - (Q₃ *ᵥ u) 0) := by ring
        _ = T * (-(s3 * u 0 + u 1) / s2) := by rw [hd2]
        _ = -(T / s2) * (s3 * u 0 + u 1) := by ring
    have hden_ne : rexp (T * (Q₃ *ᵥ u) 0) + rexp (T * (Q₃ *ᵥ u) 1) + rexp (T * (Q₃ *ᵥ u) 2) ≠ 0 :=
      by
      linarith [rexp_pos (T * (Q₃ *ᵥ u) 0), rexp_pos (T * (Q₃ *ᵥ u) 1), rexp_pos (T * (Q₃ *ᵥ u) 2)]
    rw [← hdiv1, ← hdiv2]
    field_simp [he0, hden_ne]
  rw [← gaussExpect3_drop_third (coneSmooth T)]
  rw [← gaussExpect_congr hmatch, gaussExpect_orth hQ₃_orth (hs_pg 0), hs_sum]

/-- Uniform off-strip bound for 2D Gaussian expectations around the cone boundary `√3 x = |y|`. -/
lemma gaussExpect2D_strip_bound {F : ℝ → ℝ → ℝ} (hFc : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    {B ε₀ δ : ℝ} (hB : 0 ≤ B) (hε₀ : 0 ≤ ε₀) (hδ : 0 < δ)
    (hglob : ∀ x y : ℝ, |F x y| ≤ B * (x ^ 2 + 1))
    (hoff : ∀ x y : ℝ, δ ≤ abs (Real.sqrt 3 * x - |y|) → |F x y| ≤ ε₀ * (x ^ 2 + 1)) :
    |gaussExpect 2 (fun u => F (u 0) (u 1))| ≤ 2 * ε₀ + 4 * B * δ / (Real.sqrt 3 * gaussZ) := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hpoly : ∀ x y : ℝ, |F x y| ≤ B * (1 + |x| ^ 2) * (1 + |y| ^ 2) := fun x y => by
    have h1 := hglob x y
    rw [sq_abs, sq_abs]
    have h2 : (x ^ 2 + 1) ≤ (1 + x ^ 2) * (1 + y ^ 2) := by nlinarith [sq_nonneg x, sq_nonneg y]
    have h3 := mul_le_mul_of_nonneg_left h2 hB
    linarith
  rw [gaussExpect2_eq_iter, gaussExpect1D_swap_of_poly hFc hB hpoly]
  -- Bound inner x-integral for each fixed y
  have hinner : ∀ y : ℝ,
    |gaussExpect1D (fun x => F x y)| ≤ 2 * ε₀ + 4 * B * δ / (Real.sqrt 3 * gaussZ) := by
    intro y
    set a : ℝ := |y| / Real.sqrt 3
    set h : ℝ := δ / Real.sqrt 3
    have hh_pos : 0 < h := div_pos hδ hs3_pos
    have hFx_c : Continuous (fun x => F x y) := hFc.comp (continuous_id.prodMk continuous_const)
    have hFx_imp : ImpIntegrable (fun x => F x y * gaussPdf x) :=
      impIntegrable_poly_gaussPdf hFx_c hB (m := 2) (fun x => by rw [sq_abs]; linarith [hglob x y])
    have hsq1_imp : ImpIntegrable (fun x => (x ^ 2 + 1) * gaussPdf x) :=
      impIntegrable_poly_gaussPdf ((continuous_pow 2).add continuous_const) zero_le_one (m := 2)
        (fun x => by rw [abs_of_pos (by positivity), sq_abs]; linarith)
    have hsq1_val : impInt (fun x => (x ^ 2 + 1) * gaussPdf x) = 2 * gaussZ := by
      have hsq_imp : ImpIntegrable (fun x => x ^ 2 * gaussPdf x) :=
        impIntegrable_poly_gaussPdf (continuous_pow 2) zero_le_one (m := 2)
          (fun x => by rw [abs_of_nonneg (sq_nonneg x), sq_abs]; linarith)
      have h1_imp : ImpIntegrable (fun x => (1 : ℝ) * gaussPdf x) :=
        ⟨gaussZ, by simpa [one_mul] using hasImpInt_gaussPdf⟩
      have hsum := gaussExpect1D_add hsq_imp h1_imp
      rw [gaussExpect1D_sq, gaussExpect1D_one] at hsum
      unfold gaussExpect1D at hsum
      have hmul : gaussZ * (gaussZ⁻¹ * impInt (fun x => (x ^ 2 + 1) * gaussPdf x)) =
        gaussZ * (1 + 1) :=
        congrArg (gaussZ * ·) hsum
      rw [← mul_assoc, mul_inv_cancel₀ gaussZ_pos.ne', one_mul] at hmul
      linarith
    have hR_bd : ∀ R : ℝ, |a| + h + 1 ≤ R →
        |rInt (-R) R (fun x => F x y * gaussPdf x)| ≤
          ε₀ * rInt (-R) R (fun x => (x ^ 2 + 1) * gaussPdf x) + 4 * B * h := by
      intro R hR
      have hR1 : -R ≤ a - h := by linarith [neg_abs_le a]
      have hR2 : a - h ≤ a + h := by linarith
      have hR3 : a + h ≤ R := by linarith [le_abs_self a]
      have hg_c : Continuous (fun x => F x y * gaussPdf x) := hFx_c.mul continuous_gaussPdf
      have hq_c : Continuous (fun x => (x ^ 2 + 1) * gaussPdf x) :=
        ((continuous_pow 2).add continuous_const).mul continuous_gaussPdf
      have hsp1 := rInt_add_adjacent_of_continuousOn hR1 (hR2.trans hR3) hg_c.continuousOn
      have hsp2 := rInt_add_adjacent_of_continuousOn hR2 hR3 hg_c.continuousOn
      have hqsp1 := rInt_add_adjacent_of_continuousOn hR1 (hR2.trans hR3) hq_c.continuousOn
      have hqsp2 := rInt_add_adjacent_of_continuousOn hR2 hR3 hq_c.continuousOn
      have hoff_x : ∀ x : ℝ, (x ≤ a - h ∨ a + h ≤ x) →
          |F x y * gaussPdf x| ≤ ε₀ * ((x ^ 2 + 1) * gaussPdf x) := fun x hx => by
        rw [abs_mul, abs_of_pos (gaussPdf_pos x)]
        have hdist : δ ≤ abs (Real.sqrt 3 * x - |y|) := by
          have hrew : Real.sqrt 3 * x - |y| = Real.sqrt 3 * (x - a) := by
            dsimp only [a]; field_simp [hs3_pos.ne']
          rw [hrew, abs_mul, abs_of_pos hs3_pos]
          have hxa : h ≤ |x - a| := by
            rcases hx with h1 | h2
            · rw [abs_of_nonpos (by linarith)]; linarith
            · rw [abs_of_nonneg (by linarith)]; linarith
          calc δ = Real.sqrt 3 * h := by dsimp only [h]; field_simp [hs3_pos.ne']
            _ ≤ Real.sqrt 3 * |x - a| := mul_le_mul_of_nonneg_left hxa hs3_pos.le
        have h1 := mul_le_mul_of_nonneg_right (hoff x y hdist) (gaussPdf_nonneg x)
        linarith
      have hb_left : |rInt (-R) (a - h) (fun x => F x y * gaussPdf x)| ≤
          ε₀ * rInt (-R) (a - h) (fun x => (x ^ 2 + 1) * gaussPdf x) :=
        abs_hasRInt_le_of_le hR1 (hasRInt_rInt (rIntegrable_of_continuousOn hR1 hg_c.continuousOn))
          (hasRInt_const_mul ε₀ (hasRInt_rInt (rIntegrable_of_continuousOn hR1 hq_c.continuousOn)))
          (fun x hx => hoff_x x (Or.inl hx.2))
      have hb_right : |rInt (a + h) R (fun x => F x y * gaussPdf x)| ≤
          ε₀ * rInt (a + h) R (fun x => (x ^ 2 + 1) * gaussPdf x) :=
        abs_hasRInt_le_of_le hR3 (hasRInt_rInt (rIntegrable_of_continuousOn hR3 hg_c.continuousOn))
          (hasRInt_const_mul ε₀ (hasRInt_rInt (rIntegrable_of_continuousOn hR3 hq_c.continuousOn)))
          (fun x hx => hoff_x x (Or.inr hx.1))
      have hb_mid : |rInt (a - h) (a + h) (fun x => F x y * gaussPdf x)| ≤ 4 * B * h := by
        have hpt : ∀ x ∈ Set.Icc (a - h) (a + h), |F x y * gaussPdf x| ≤ 2 * B := fun x _ => by
          rw [abs_mul, abs_of_pos (gaussPdf_pos x)]
          calc |F x y| * gaussPdf x ≤ B * (x ^ 2 + 1) * gaussPdf x :=
                mul_le_mul_of_nonneg_right (hglob x y) (gaussPdf_nonneg x)
            _ = B * ((x ^ 2 + 1) * gaussPdf x) := by ring
            _ ≤ B * 2 := mul_le_mul_of_nonneg_left (sq_add_one_mul_gaussPdf_le_two x) hB
            _ = 2 * B := by ring
        have hle :=
          abs_hasRInt_le_const hR2
          (hasRInt_rInt (rIntegrable_of_continuousOn hR2 hg_c.continuousOn)) hpt
        have hlen : (a + h) - (a - h) = 2 * h := by ring
        linarith
      have hq_mid_nn : 0 ≤ rInt (a - h) (a + h) (fun x => (x ^ 2 + 1) * gaussPdf x) := by
        simpa using hasRInt_mono hR2 (hasRInt_const 0 (a - h) (a + h))
          (hasRInt_rInt (rIntegrable_of_continuousOn hR2 hq_c.continuousOn))
          (fun x _ => mul_nonneg (by positivity) (gaussPdf_nonneg x))
      have htri : |rInt (-R) R (fun x => F x y * gaussPdf x)| ≤
          |rInt (-R) (a - h) (fun x => F x y * gaussPdf x)| +
          |rInt (a - h) (a + h) (fun x => F x y * gaussPdf x)| +
          |rInt (a + h) R (fun x => F x y * gaussPdf x)| := by
        rw [← hsp1, ← hsp2]
        have h1 := abs_add_le (rInt (-R) (a - h) (fun x => F x y * gaussPdf x))
          (rInt (a - h) (a + h) (fun x => F x y * gaussPdf x) +
            rInt (a + h) R (fun x => F x y * gaussPdf x))
        have h2 := abs_add_le (rInt (a - h) (a + h) (fun x => F x y * gaussPdf x))
          (rInt (a + h) R (fun x => F x y * gaussPdf x))
        linarith
      nlinarith
    have hlim_bd : |impInt (fun x => F x y * gaussPdf x)| ≤ ε₀ * (2 * gaussZ) + 4 * B * h := by
      have hlhs := continuous_abs.continuousAt.tendsto.comp (hasImpInt_impInt hFx_imp).2
      have hrhs :
        Tendsto (fun R : ℝ => ε₀ * rInt (-R) R (fun x => (x ^ 2 + 1) * gaussPdf x) + 4 * B * h)
          atTop (𝓝 (ε₀ * (2 * gaussZ) + 4 * B * h)) := by
        rw [← hsq1_val]
        exact ((hasImpInt_impInt hsq1_imp).2.const_mul ε₀).add tendsto_const_nhds
      exact le_of_tendsto_of_tendsto hlhs hrhs ((eventually_ge_atTop (|a| + h + 1)).mono hR_bd)
    unfold gaussExpect1D
    rw [abs_mul, abs_of_pos (inv_pos.mpr gaussZ_pos)]
    calc gaussZ⁻¹ * |impInt (fun x => F x y * gaussPdf x)|
        ≤ gaussZ⁻¹ * (ε₀ * (2 * gaussZ) + 4 * B * h) :=
          mul_le_mul_of_nonneg_left hlim_bd (inv_nonneg.mpr gaussZ_pos.le)
      _ = 2 * ε₀ + 4 * B * δ / (Real.sqrt 3 * gaussZ) := by
          dsimp only [h]; field_simp [gaussZ_pos.ne', hs3_pos.ne']
  -- Integrate uniform bound over outer variable y
  have houter_c : Continuous (fun y => gaussExpect1D (fun x => F x y)) := by
    have hmap : Continuous (fun p : ℝ × (Fin 1 → ℝ) => (p.2 0, p.1)) :=
      ((continuous_apply (0 : Fin 1)).comp continuous_snd).prodMk continuous_fst
    have h2 : Continuous (fun y => gaussExpect 1 (fun v => F (v 0) y)) :=
      continuous_gaussExpect_param 1 (H := fun p : ℝ × (Fin 1 → ℝ) => F (p.2 0) p.1)
        (hFc.comp hmap)
        (fun _ => ⟨Set.univ, Filter.univ_mem, B, hB, 2, fun y _ v => by
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, sq_abs]
          linarith [hglob (v 0) y]⟩)
    refine h2.congr fun y => ?_
    simp only [gaussExpect, Fin.cons_zero]
  have houter_imp : ImpIntegrable (fun y => gaussExpect1D (fun x => F x y) * gaussPdf y) :=
    impIntegrable_poly_gaussPdf houter_c (C := 2 * ε₀ + 4 * B * δ / (Real.sqrt 3 * gaussZ)) (m := 0)
      (by positivity [gaussZ_pos]) (fun y => by
        have := hinner y
        have hnn : 0 ≤ 2 * ε₀ + 4 * B * δ / (Real.sqrt 3 * gaussZ) := by positivity [gaussZ_pos]
        nlinarith)
  have hconst_imp :
    ImpIntegrable (fun y => (2 * ε₀ + 4 * B * δ / (Real.sqrt 3 * gaussZ)) * gaussPdf y) :=
    ⟨_, hasImpInt_const_mul _ hasImpInt_gaussPdf⟩
  have hres := abs_gaussExpect1D_le houter_imp hconst_imp hinner
  rwa [gaussExpect1D_const] at hres

/-- Limit theorem for 2D cone expectations `E[h_β(U₀, U₁)] → c₀ / 3` under uniform off-strip
convergence. -/
theorem gaussExpect2D_cone_const_limit {h : ℝ → ℝ → ℝ → ℝ} {M c₀ : ℝ} (hM : 0 ≤ M)
    (hcont : ∀ β > 0, Continuous (fun p : ℝ × ℝ => h β p.1 p.2))
    (hbd : ∀ β > 0, ∀ x y : ℝ, |h β x y| ≤ M)
    (hin : ∀ δ > 0, ∀ ε > 0, ∀ᶠ β in 𝓝[>] (0 : ℝ),
      ∀ x y : ℝ, Real.sqrt 3 * x ≥ |y| + δ → |h β x y - c₀| ≤ ε)
    (hout : ∀ δ > 0, ∀ ε > 0, ∀ᶠ β in 𝓝[>] (0 : ℝ),
      ∀ x y : ℝ, Real.sqrt 3 * x ≤ |y| - δ → |h β x y| ≤ ε) :
    Tendsto (fun β => gaussExpect 2 (fun u => h β (u 0) (u 1))) (𝓝[>] (0 : ℝ)) (𝓝 (c₀ / 3)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  set B : ℝ := M + |c₀| + 1
  have hB : 0 < B := by positivity
  set δ : ℝ := ε * Real.sqrt 3 * gaussZ / (16 * B)
  have hδ : 0 < δ := by positivity [gaussZ_pos]
  -- Pick T > 0 large enough that 2 * |c₀| * exp(-(T/√2)*δ) ≤ ε / 8
  have hexp_lim :
    Tendsto (fun T : ℝ => 2 * (|c₀| + 1) * rexp (-(T / Real.sqrt 2) * δ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => -(T / Real.sqrt 2) * δ) atTop atBot := by
      have hpos : 0 < δ / Real.sqrt 2 := div_pos hδ hs2
      have hrew : (fun T : ℝ => -(T / Real.sqrt 2) * δ) = fun T => -((δ / Real.sqrt 2) * T) := by
        ext T; ring
      rw [hrew]
      exact tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hpos)
    simpa using (tendsto_rexp_atBot.comp h1).const_mul (2 * (|c₀| + 1))
  have hT_ev := (Metric.tendsto_atTop.mp hexp_lim) (ε / 8) (by positivity)
  obtain ⟨T₀, hT₀⟩ := hT_ev
  set T : ℝ := max T₀ 1
  have hT_pos : 0 ≤ T := le_trans zero_le_one (le_max_right _ _)
  have hT_bd : 2 * (|c₀| + 1) * rexp (-(T / Real.sqrt 2) * δ) < ε / 8 := by
    have h := hT₀ T (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity [rexp_pos (-(T / Real.sqrt 2) * δ)])] at h
    exact h
  have h_in := hin δ hδ (ε / 8) (by positivity)
  have h_out := hout δ hδ (ε / 8) (by positivity)
  filter_upwards [self_mem_nhdsWithin, h_in, h_out] with β hβ hβ_in hβ_out
  rw [Real.dist_eq]
  have hβ_pos : 0 < β := hβ
  have hF_c : Continuous (fun p : ℝ × ℝ => h β p.1 p.2 - c₀ * coneSmooth T p.1 p.2) :=
    (hcont β hβ_pos).sub (continuous_const.mul (continuous_coneSmooth T))
  have hF_glob : ∀ x y : ℝ, |h β x y - c₀ * coneSmooth T x y| ≤ B * (x ^ 2 + 1) := fun x y => by
    have h1 := abs_sub (h β x y) (c₀ * coneSmooth T x y)
    have h2 : |c₀ * coneSmooth T x y| ≤ |c₀| := by
      rw [abs_mul, abs_of_pos (coneSmooth_pos T x y)]
      nlinarith [coneSmooth_le_one T x y, abs_nonneg c₀]
    have h3 : |h β x y - c₀ * coneSmooth T x y| ≤ B := by
      dsimp only [B]; linarith [hbd β hβ_pos x y]
    nlinarith [sq_nonneg x]
  have hF_off : ∀ x y : ℝ, δ ≤ abs (Real.sqrt 3 * x - |y|) →
      |h β x y - c₀ * coneSmooth T x y| ≤ (ε / 4) * (x ^ 2 + 1) := fun x y hdist => by
    have hdiff_le : |h β x y - c₀ * coneSmooth T x y| ≤ ε / 4 := by
      rcases le_total 0 (Real.sqrt 3 * x - |y|) with hpos | hneg
      · rw [abs_of_nonneg hpos] at hdist
        have hin1 := hβ_in x y (by linarith)
        have hin2 := coneSmooth_inside_bound hT_pos (by linarith : Real.sqrt 3 * x ≥ |y| + δ)
        have hrew : h β x y - c₀ * coneSmooth T x y =
          (h β x y - c₀) - c₀ * (coneSmooth T x y - 1) := by ring
        rw [hrew]
        have htri := abs_sub (h β x y - c₀) (c₀ * (coneSmooth T x y - 1))
        rw [abs_mul] at htri
        have hmul : |c₀| * |coneSmooth T x y - 1| ≤
          2 * (|c₀| + 1) * rexp (-(T / Real.sqrt 2) * δ) := by
          have h1 := mul_le_mul_of_nonneg_left hin2 (abs_nonneg c₀)
          nlinarith [rexp_pos (-(T / Real.sqrt 2) * δ)]
        linarith
      · rw [abs_of_nonpos hneg] at hdist
        have hout1 := hβ_out x y (by linarith)
        have hout2 := coneSmooth_outside_bound hT_pos (by linarith : Real.sqrt 3 * x ≤ |y| - δ)
        have htri := abs_sub (h β x y) (c₀ * coneSmooth T x y)
        rw [abs_mul] at htri
        have hmul : |c₀| * |coneSmooth T x y| ≤ 2 * (|c₀| + 1) * rexp (-(T / Real.sqrt 2) * δ) := by
          have h1 := mul_le_mul_of_nonneg_left hout2 (abs_nonneg c₀)
          have h2 : |c₀| * rexp (-(T / Real.sqrt 2) * δ) ≤
            2 * (|c₀| + 1) * rexp (-(T / Real.sqrt 2) * δ) :=
            mul_le_mul_of_nonneg_right (by linarith [abs_nonneg c₀]) (rexp_pos _).le
          linarith
        linarith
    nlinarith [sq_nonneg x]
  have hstrip := gaussExpect2D_strip_bound hF_c hB.le (by positivity) hδ hF_glob hF_off
  have hpair_c : Continuous (fun u : Fin 2 → ℝ => (u 0, u 1)) :=
    (continuous_apply 0).prodMk (continuous_apply 1)
  have hpg1 : PolyGrowth 2 (fun u => h β (u 0) (u 1)) :=
    polyGrowth_of_bounded (show Continuous (fun u : Fin 2 → ℝ =>
      h β (u 0) (u 1)) from (hcont β hβ_pos).comp hpair_c)
      hM (fun u => hbd β hβ_pos (u 0) (u 1))
  have hpg2 : PolyGrowth 2 (fun u => c₀ * coneSmooth T (u 0) (u 1)) :=
    polyGrowth_const_mul c₀ (polyGrowth_of_bounded
      (show Continuous (fun u : Fin 2 → ℝ =>
        coneSmooth T (u 0) (u 1)) from (continuous_coneSmooth T).comp hpair_c)
      zero_le_one (fun u =>
        by rw [abs_of_pos (coneSmooth_pos T _ _)]; exact coneSmooth_le_one T _ _))
  have hsub := gaussExpect_sub hpg1 hpg2
  have hcm := gaussExpect_const_mul c₀ (polyGrowth_of_bounded
    (show Continuous (fun u : Fin 2 → ℝ =>
      coneSmooth T (u 0) (u 1)) from (continuous_coneSmooth T).comp hpair_c)
    zero_le_one (fun u => by rw [abs_of_pos (coneSmooth_pos T _ _)]; exact coneSmooth_le_one T _ _))
  rw [hcm, gaussExpect_coneSmooth T] at hsub
  rw [hsub] at hstrip
  have hval : 4 * B * δ / (Real.sqrt 3 * gaussZ) = ε / 4 := by
    dsimp only [δ]; field_simp [hB.ne', hs3.ne', gaussZ_pos.ne']; ring
  have hrew : c₀ * (1 / 3) = c₀ / 3 := by ring
  rw [hrew] at hstrip
  linarith

/-- Exact inner 1D cone integral `∫_a^∞ (x^2 - 1) exp(-x^2/2) dx = a exp(-a^2/2)`. -/
lemma hasImpIntIci_sq_sub_one_gaussPdf (a : ℝ) :
    HasImpIntIci a (fun x => (x ^ 2 - 1) * gaussPdf x) (a * gaussPdf a) := by
  have hf : Continuous (fun x => (x ^ 2 - 1) * gaussPdf x) :=
    ((continuous_pow 2).sub continuous_const).mul continuous_gaussPdf
  have hF : Continuous (fun x => -x * gaussPdf x) := continuous_id.neg.mul continuous_gaussPdf
  have hlim : Tendsto (fun x : ℝ => -x * gaussPdf x) atTop (𝓝 0) := by
    have h := (tendsto_pow_mul_gaussPdf_atTop 1).const_mul (-1 : ℝ)
    simp only [pow_one, mul_zero] at h
    exact h.congr fun x => by ring
  have h := hasImpIntIci_of_hasDerivAt (a := a) hf.continuousOn hF.continuousOn
    (fun x _ => hasDerivAt_neg_id_mul_gaussPdf x) hlim
  convert h using 1; ring

/-- Exact outer 1D cone integral `∫_{-∞}^∞ (|y|/√3) exp(-y^2/6) exp(-y^2/2) dy = √3 / 2`. -/
lemma hasImpInt_cone_outer :
    HasImpInt (fun y : ℝ => (|y| / Real.sqrt 3 * gaussPdf (|y| / Real.sqrt 3)) * gaussPdf y)
      (Real.sqrt 3 / 2) := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let g : ℝ → ℝ := fun y => (|y| / Real.sqrt 3 * gaussPdf (|y| / Real.sqrt 3)) * gaussPdf y
  have hgc : Continuous g :=
    (((continuous_abs.div_const _).mul (continuous_gaussPdf.comp (continuous_abs.div_const _))).mul
      continuous_gaussPdf)
  have heven : ∀ y : ℝ, g (-y) = g y := fun y => by dsimp only [g]; rw [abs_neg, gaussPdf_neg]
  have hici : HasImpIntIci 0 g (Real.sqrt 3 / 4) := by
    let F : ℝ → ℝ := fun y => -(Real.sqrt 3 / 4) * rexp (-(2 * y ^ 2 / 3))
    let f : ℝ → ℝ := fun y => (y / Real.sqrt 3) * rexp (-(2 * y ^ 2 / 3))
    have hFc : Continuous F :=
      continuous_const.mul
        (continuous_rexp.comp (((continuous_const.mul (continuous_pow 2)).div_const 3).neg))
    have hfc : Continuous f :=
      (continuous_id.div_const _).mul
        (continuous_rexp.comp (((continuous_const.mul (continuous_pow 2)).div_const 3).neg))
    have hFd : ∀ y > (0 : ℝ), HasDerivAt F (f y) y := fun y _ => by
      have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
      have harg : HasDerivAt (fun t : ℝ => -(2 * t ^ 2 / 3)) (-(4 * y / 3)) y := by
        have hm := hasDerivAt_const_mul_real (-(2 / 3 : ℝ)) hp
        convert hm using 1
        · ext t; ring
        · ring
      have hc := (hasDerivAt_rexp (-(2 * y ^ 2 / 3))).comp y harg
      have htot := hasDerivAt_const_mul_real (-(Real.sqrt 3 / 4)) hc
      have hFeq : F = fun t => -(Real.sqrt 3 / 4) * (rexp ∘ fun y : ℝ => -(2 * y ^ 2 / 3)) t := rfl
      rw [hFeq]; convert htot using 1
      dsimp only [f]; field_simp [hs3.ne']; rw [hs3_sq]
    have hFlim : Tendsto F atTop (𝓝 0) := by
      have harg_bot : Tendsto (fun y : ℝ => -(2 * y ^ 2 / 3)) atTop atBot := by
        have hsq : Tendsto (fun y : ℝ => y ^ 2) atTop atTop := by
          rw [tendsto_atTop_atTop]
          intro b; refine ⟨max b 1, fun y hy => ?_⟩
          have h1 : 1 ≤ y := (le_max_right b 1).trans hy
          have h2 : b ≤ y := (le_max_left b 1).trans hy
          nlinarith
        have hrew : (fun y : ℝ => -(2 * y ^ 2 / 3)) = fun y => -((2 / 3 : ℝ) * y ^ 2) := by
          ext y; ring
        rw [hrew]
        exact tendsto_neg_atTop_atBot.comp (hsq.const_mul_atTop (by norm_num))
      have h := (tendsto_rexp_atBot.comp harg_bot).const_mul (-(Real.sqrt 3 / 4))
      rw [mul_zero] at h
      exact h
    have hici_f := hasImpIntIci_of_hasDerivAt hfc.continuousOn hFc.continuousOn hFd hFlim
    have hF0 : 0 - F 0 = Real.sqrt 3 / 4 := by dsimp only [F]; simp [rexp_zero]
    rw [hF0] at hici_f
    have hmatch : ∀ y ≥ (0 : ℝ), f y = g y := fun y hy => by
      dsimp only [f, g, gaussPdf]
      rw [abs_of_nonneg hy, mul_assoc, ← rexp_add]
      congr 1; congr 1
      field_simp [hs3.ne']; nlinarith [hs3_sq]
    refine ⟨fun R hR => rIntegrable_of_continuousOn hR hgc.continuousOn, ?_⟩
    refine hici_f.2.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have h1 := hasRInt_congr hR (fun y hy => hmatch y hy.1.le) (hasRInt_rInt (hici_f.1 R hR))
    exact (rInt_eq_of_hasRInt h1).symm
  have htot := hasImpInt_of_even_ici heven
    (fun R hR => rIntegrable_of_continuousOn (by linarith) hgc.continuousOn)
    (fun R hR => rInt_add_adjacent_of_continuousOn (a := -R) (c := 0) (b := R) (by linarith) (by
      linarith) hgc.continuousOn)
    hici
  convert htot using 1; ring

lemma impInt_sq_add_one_gaussPdf :
    impInt (fun x => (x ^ 2 + 1) * gaussPdf x) = 2 * gaussZ := by
  have hsq_imp : ImpIntegrable (fun x => x ^ 2 * gaussPdf x) :=
    impIntegrable_poly_gaussPdf (continuous_pow 2) zero_le_one (m := 2)
      (fun x => by rw [abs_of_nonneg (sq_nonneg x), sq_abs]; linarith)
  have h1_imp : ImpIntegrable (fun x => (1 : ℝ) * gaussPdf x) :=
    ⟨gaussZ, by simpa [one_mul] using hasImpInt_gaussPdf⟩
  have hsum := gaussExpect1D_add hsq_imp h1_imp
  rw [gaussExpect1D_sq, gaussExpect1D_one] at hsum
  unfold gaussExpect1D at hsum
  have hmul : gaussZ * (gaussZ⁻¹ * impInt (fun x => (x ^ 2 + 1) * gaussPdf x)) = gaussZ * (1 + 1) :=
    congrArg (gaussZ * ·) hsum
  rw [← mul_assoc, mul_inv_cancel₀ gaussZ_pos.ne', one_mul] at hmul
  linarith


end GaussianExpectation
end SolveAll.SmallSNRMonotonicity

end

end Papers.small_snr_monotonicity
