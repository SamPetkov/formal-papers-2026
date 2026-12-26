module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Finite-Sample Error-Rate Control, Exact Support Recovery, and Sharpness
Obstructions under the Linear Subspace Model",
Hexagon 2612.01056v1 (30 November 2026), https://hexagonmath.org/2612.01056v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/subspace-detection-fwer-lean/tree/bdd162c927c4953f0bd04006cdcbb2a1427ad6a1
-/

public import Papers.subspace_detection_fwer.Part05

/-!
# Finite-Sample Error-Rate Control, Exact Support Recovery, and Sharpness Obstructions under the
Linear Subspace Model (Part 6)

Part 6 of 14 of the Lean 4 formalization of Hexagon `2612.01056v1`.
-/

namespace Papers.subspace_detection_fwer

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology Matrix
open Filter Set Function
namespace SolveAll.LinearSubspaceFiniteSampleFWERPower

lemma separated_card_le_blockCount {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    {S : Finset (Fin (n - d + 1))}
    (hsep : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → d ≤ Int.natAbs ((t₁ : ℤ) - (t₂ : ℤ))) :
    S.card ≤ blockCount n d := by
  have hpart : S = Finset.univ.biUnion (fun j : Fin (blockCount n d) => S ∩ blockSet n d j) := by
    ext t
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, true_and]
    constructor
    · intro ht
      exact ⟨⟨t.val / d, blockSet_div_lt hd hdn t⟩, ht, by simp [mem_blockSet_iff]⟩
    · rintro ⟨_, ht, _⟩
      exact ht
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (blockCount n d)))
      (fun j => S ∩ blockSet n d j) := by
    intro j₁ _ j₂ _ hne
    exact (blockSet_disjoint hne).mono Finset.inter_subset_right Finset.inter_subset_right
  calc S.card
      = (Finset.univ.biUnion (fun j : Fin (blockCount n d) => S ∩ blockSet n d j)).card := by
        conv_lhs => rw [hpart]
    _ = ∑ j : Fin (blockCount n d), (S ∩ blockSet n d j).card :=
        Finset.card_biUnion hdisj
    _ ≤ ∑ _j : Fin (blockCount n d), 1 :=
        Finset.sum_le_sum fun j _ => separated_inter_blockSet_card_le_one hd hsep j
    _ = blockCount n d := by simp

lemma LinearSubspaceModel.K_le_blockCount {n d r K : ℕ} (M : LinearSubspaceModel n d r K) :
    K ≤ blockCount n d := by
  rw [← trueSet_card M]
  apply separated_card_le_blockCount M.hd M.hdn
  intro t₁ h1 t₂ h2 hne
  simp only [trueSet, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
  obtain ⟨j₁, rfl⟩ := h1
  obtain ⟨j₂, rfl⟩ := h2
  have hjne : j₁ ≠ j₂ := fun h => hne (by rw [h])
  exact le_trans M.hs_min (M.hsep j₁ j₂ hjne)

/-! ## Section 4: Concrete Greedy Peak Extraction -/

/-- Smallest-index maximizer of `s : Fin m → ℝ` over a nonempty subset `A`. -/
noncomputable def argmaxFin {m : ℕ} (s : Fin m → ℝ) (A : Finset (Fin m)) (hA : A.Nonempty) :
  Fin m :=
  (A.filter (fun t => s t = A.sup' hA s)).min' (by
    obtain ⟨t, htA, htmax⟩ := Finset.exists_mem_eq_sup' hA s
    exact ⟨t, Finset.mem_filter.mpr ⟨htA, htmax.symm⟩⟩)

lemma argmaxFin_mem {m : ℕ} (s : Fin m → ℝ) (A : Finset (Fin m)) (hA : A.Nonempty) :
    argmaxFin s A hA ∈ A :=
  (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

lemma argmaxFin_eq_sup' {m : ℕ} (s : Fin m → ℝ) (A : Finset (Fin m)) (hA : A.Nonempty) :
    s (argmaxFin s A hA) = A.sup' hA s := by
  unfold argmaxFin
  exact (Finset.mem_filter.mp (Finset.min'_mem (A.filter (fun t => s t = A.sup' hA s)) _)).2

lemma argmaxFin_ge {m : ℕ} (s : Fin m → ℝ) (A : Finset (Fin m)) (hA : A.Nonempty)
    {t : Fin m} (ht : t ∈ A) : s t ≤ s (argmaxFin s A hA) := by
  rw [argmaxFin_eq_sup' s A hA]
  exact Finset.le_sup' s ht

/-- Erase the `(2d - 1)`-neighborhood `{u | |u - t| ≤ d - 1}` from `A`. -/
def eraseNbhd {m : ℕ} (d : ℕ) (A : Finset (Fin m)) (t : Fin m) : Finset (Fin m) :=
  A.filter (fun u => d ≤ Int.natAbs ((u : ℤ) - (t : ℤ)))

lemma eraseNbhd_card_lt {m : ℕ} {d : ℕ} (hd : 1 ≤ d) {A : Finset (Fin m)} {t : Fin m}
    (ht : t ∈ A) : (eraseNbhd d A t).card < A.card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro heq
  have hmem : t ∈ eraseNbhd d A t := by rwa [heq]
  simp only [eraseNbhd, Finset.mem_filter, sub_self, Int.natAbs_zero] at hmem
  omega

/-- Iterative greedy peak extraction with erasure radius `d - 1`. -/
noncomputable def greedyPeaksAux {m : ℕ} (d : ℕ) (hd : 1 ≤ d) (s : Fin m → ℝ)
    (A : Finset (Fin m)) : List (Fin m) :=
  if hA : A.Nonempty then
    let t := argmaxFin s A hA
    t :: greedyPeaksAux d hd s (eraseNbhd d A t)
  else []
termination_by A.card
decreasing_by
  exact eraseNbhd_card_lt hd (argmaxFin_mem s A hA)

/-- Full ordered sequence of greedy candidate peaks on `{0, ..., m - 1}`. -/
noncomputable def greedyPeaksList {m : ℕ} (d : ℕ) (hd : 1 ≤ d) (s : Fin m → ℝ) : List (Fin m) :=
  greedyPeaksAux d hd s Finset.univ

lemma greedyPeaksAux_subset {m : ℕ} (d : ℕ) (hd : 1 ≤ d) (s : Fin m → ℝ) :
    ∀ (A : Finset (Fin m)) (t : Fin m), t ∈ greedyPeaksAux d hd s A → t ∈ A := by
  intro A
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | ind k ih =>
    intro t ht
    rw [greedyPeaksAux] at ht
    split_ifs at ht with hA
    · simp only [List.mem_cons] at ht
      rcases ht with rfl | htail
      · exact argmaxFin_mem s A hA
      · have hlt : (eraseNbhd d A (argmaxFin s A hA)).card < k := by
          rw [← hcard]; exact eraseNbhd_card_lt hd (argmaxFin_mem s A hA)
        exact Finset.filter_subset _ _ (ih _ hlt _ rfl t htail)
    · simp at ht

lemma greedyPeaksAux_pairwise_sep {m : ℕ} (d : ℕ) (hd : 1 ≤ d) (s : Fin m → ℝ) :
    ∀ (A : Finset (Fin m)),
      (greedyPeaksAux d hd s A).Pairwise (fun u v : Fin m => d ≤ Int.natAbs ((u : ℤ) - (v : ℤ))) :=
        by
  intro A
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | ind k ih =>
    rw [greedyPeaksAux]
    split_ifs with hA
    · rw [List.pairwise_cons]
      refine ⟨fun v hv => ?_, ?_⟩
      · have hv' := greedyPeaksAux_subset d hd s (eraseNbhd d A (argmaxFin s A hA)) v hv
        simp only [eraseNbhd, Finset.mem_filter] at hv'
        have hsym : Int.natAbs (((argmaxFin s A hA : Fin m) : ℤ) - (v : ℤ)) =
            Int.natAbs ((v : ℤ) - (argmaxFin s A hA : ℤ)) := by
          rw [← Int.natAbs_neg]; congr 1; ring
        rw [hsym]
        exact hv'.2
      · have hlt : (eraseNbhd d A (argmaxFin s A hA)).card < k := by
          rw [← hcard]; exact eraseNbhd_card_lt hd (argmaxFin_mem s A hA)
        exact ih _ hlt _ rfl
    · exact List.Pairwise.nil

lemma greedyPeaksAux_pairwise_ge {m : ℕ} (d : ℕ) (hd : 1 ≤ d) (s : Fin m → ℝ) :
    ∀ (A : Finset (Fin m)),
      (greedyPeaksAux d hd s A).Pairwise (fun u v => s v ≤ s u) := by
  intro A
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | ind k ih =>
    rw [greedyPeaksAux]
    split_ifs with hA
    · rw [List.pairwise_cons]
      refine ⟨fun v hv => ?_, ?_⟩
      · have hv' := Finset.filter_subset _ _
          (greedyPeaksAux_subset d hd s (eraseNbhd d A (argmaxFin s A hA)) v hv)
        exact argmaxFin_ge s A hA hv'
      · have hlt : (eraseNbhd d A (argmaxFin s A hA)).card < k := by
          rw [← hcard]; exact eraseNbhd_card_lt hd (argmaxFin_mem s A hA)
        exact ih _ hlt _ rfl
    · exact List.Pairwise.nil

lemma greedyPeaksList_nodup {m : ℕ} (d : ℕ) (hd : 1 ≤ d) (s : Fin m → ℝ) :
    (greedyPeaksList d hd s).Nodup := by
  apply (greedyPeaksAux_pairwise_sep d hd s Finset.univ).imp
  intro u v hsep heq
  subst heq
  simp only [sub_self, Int.natAbs_zero] at hsep
  omega

lemma greedyPeaksList_separated {m : ℕ} (d : ℕ) (hd : 1 ≤ d) (s : Fin m → ℝ)
    {t₁ t₂ : Fin m} (h1 : t₁ ∈ greedyPeaksList d hd s) (h2 : t₂ ∈ greedyPeaksList d hd s)
    (hne : t₁ ≠ t₂) : d ≤ Int.natAbs ((t₁ : ℤ) - (t₂ : ℤ)) := by
  have hp := greedyPeaksAux_pairwise_sep d hd s Finset.univ
  have : Std.Symm (fun u v : Fin m => d ≤ Int.natAbs ((u : ℤ) - (v : ℤ))) :=
    ⟨fun a b h => by
      have : Int.natAbs ((b : ℤ) - (a : ℤ)) = Int.natAbs ((a : ℤ) - (b : ℤ)) := by
        rw [← Int.natAbs_neg]; congr 1; ring
      rwa [this]⟩
  exact hp.forall h1 h2 hne

lemma greedyPeaksList_length_pos {n d : ℕ} (hd : 1 ≤ d) (_hdn : d ≤ n) (s : Fin (n - d + 1) → ℝ) :
    1 ≤ (greedyPeaksList d hd s).length := by
  unfold greedyPeaksList
  rw [greedyPeaksAux]
  have hne : (Finset.univ : Finset (Fin (n - d + 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rw [dite_eq_left hne]
  simp

lemma greedyPeaksList_length_le_blockCount {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (s : Fin (n - d + 1) → ℝ) :
    (greedyPeaksList d hd s).length ≤ blockCount n d := by
  rw [← List.toFinset_card_of_nodup (greedyPeaksList_nodup d hd s)]
  apply separated_card_le_blockCount hd hdn
  intro t₁ h1 t₂ h2 hne
  exact greedyPeaksList_separated d hd s (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2) hne

lemma greedyPeaksList_antitone {m : ℕ} (d : ℕ) (hd : 1 ≤ d) (s : Fin m → ℝ)
    {i j : ℕ} (hi : i < (greedyPeaksList d hd s).length)
    (hj : j < (greedyPeaksList d hd s).length) (hij : i ≤ j) :
    s ((greedyPeaksList d hd s)[j]) ≤ s ((greedyPeaksList d hd s)[i]) := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp (greedyPeaksAux_pairwise_ge d hd s Finset.univ) i j hi hj hlt

/-! ## Section 5: Lemma 1 (Shift-Overlap Decomposition & 3-Event Localization Induction) -/

/-- Lemma 1(1): Exact shift-overlap identity for `P_tᵀ P_τ v`. -/
lemma windowExtract_windowInsert {n d : ℕ} (hdn : d ≤ n)
    (t τ : Fin (n - d + 1)) (v : Fin d → ℝ) :
    windowExtract hdn t (windowInsert hdn τ v) =
      if t = τ then v
      else if τ.val < t.val ∧ t.val - τ.val < d then (shiftMatrix d (t.val - τ.val)).mulVec v
      else if t.val < τ.val ∧
        τ.val - t.val < d then (shiftMatrix d (τ.val - t.val)).transpose.mulVec v
      else 0 := by
  funext l
  by_cases h1 : t = τ
  · rw [ite_eq_left h1]
    subst h1
    simp only [windowExtract, windowInsert]
    have hcond : t.val ≤ t.val + l.val ∧ t.val + l.val < t.val + d :=
      ⟨by omega, by have := l.isLt; omega⟩
    rw [dite_eq_left hcond]
    congr 1; exact Fin.ext (by dsimp only; omega)
  · rw [ite_eq_right h1]
    by_cases h2 : τ.val < t.val ∧ t.val - τ.val < d
    · rw [ite_eq_left h2]
      simp only [windowExtract, windowInsert]
      rw [shiftMatrix_mulVec]
      by_cases hlt : l.val + (t.val - τ.val) < d
      · have hcond : τ.val ≤ t.val + l.val ∧ t.val + l.val < τ.val + d := ⟨by omega, by omega⟩
        rw [dite_eq_left hcond, dite_eq_left hlt]
        congr 1; exact Fin.ext (by dsimp only; omega)
      · have hcond : ¬(τ.val ≤ t.val + l.val ∧ t.val + l.val < τ.val + d) := by omega
        rw [dite_eq_right hcond, dite_eq_right hlt]
    · rw [ite_eq_right h2]
      by_cases h3 : t.val < τ.val ∧ τ.val - t.val < d
      · rw [ite_eq_left h3]
        simp only [windowExtract, windowInsert]
        rw [shiftMatrix_transpose_mulVec]
        by_cases hle : τ.val - t.val ≤ l.val
        · have hcond : τ.val ≤ t.val + l.val ∧ t.val + l.val < τ.val + d :=
            ⟨by omega, by have := l.isLt; omega⟩
          rw [dite_eq_left hcond, dite_eq_left hle]
          congr 1; exact Fin.ext (by dsimp only; omega)
        · have hcond : ¬(τ.val ≤ t.val + l.val ∧ t.val + l.val < τ.val + d) := by omega
          rw [dite_eq_right hcond, dite_eq_right hle]
      · rw [ite_eq_right h3]
        simp only [windowExtract, windowInsert]
        have hcond : ¬(τ.val ≤ t.val + l.val ∧ t.val + l.val < τ.val + d) := by
          have hne : t.val ≠ τ.val := fun h => h1 (Fin.ext h)
          have := l.isLt
          omega
        rw [dite_eq_right hcond]
        rfl

lemma projectedVec_add {n d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (hdn : d ≤ n)
    (t : Fin (n - d + 1)) (x y : Fin n → ℝ) :
    projectedVec U hdn t (x + y) = projectedVec U hdn t x + projectedVec U hdn t y := by
  unfold projectedVec windowExtract
  rw [← Matrix.mulVec_add]
  rfl

lemma projectedVec_cleanSignal_eq_sum {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (t : Fin (n - d + 1)) :
    projectedVec M.U M.hdn t (cleanSignal M) =
      ∑ j : Fin K, M.U.transpose.mulVec
        (windowExtract M.hdn t (windowInsert M.hdn (M.τ j) (M.U.mulVec (M.a j)))) := by
  funext i
  simp only [projectedVec, Matrix.mulVec, dotProduct, windowExtract, cleanSignal, Finset.sum_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Lemma 1(2a): At every true center `τ_j`, `z_x(τ_j) = a_j`. -/
lemma projectedVec_cleanSignal_center {n d r K : ℕ} (M : LinearSubspaceModel n d r K) (j : Fin K) :
    projectedVec M.U M.hdn (M.τ j) (cleanSignal M) = M.a j := by
  rw [projectedVec_cleanSignal_eq_sum, Finset.sum_eq_single j]
  · rw [windowExtract_windowInsert, ite_eq_left rfl, Matrix.mulVec_mulVec, M.hU, Matrix.one_mulVec]
  · intro l _ hlj
    have hsep := le_trans M.hs_min (M.hsep j l (Ne.symm hlj))
    rw [windowExtract_windowInsert]
    have hne : M.τ j ≠ M.τ l := fun h => hlj (M.τ_injective h.symm)
    have h1 : ¬((M.τ l).val < (M.τ j).val ∧ (M.τ j).val - (M.τ l).val < d) := by omega
    have h2 : ¬((M.τ j).val < (M.τ l).val ∧ (M.τ l).val - (M.τ j).val < d) := by omega
    rw [ite_eq_right hne, ite_eq_right h1, ite_eq_right h2, Matrix.mulVec_zero]
  · intro hnot; exact absurd (Finset.mem_univ j) hnot

/-- Lemma 1(3): When `K = 0` or `γ₁(U) = 0`, `z_x(t) = 0` for all `t ∉ T*`. -/
lemma projectedVec_cleanSignal_zero_of_no_leakage {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (h : K = 0 ∨ singleShiftIncoherence M.U = 0) {t : Fin (n - d + 1)} (ht : t ∉ trueSet M) :
    projectedVec M.U M.hdn t (cleanSignal M) = 0 := by
  rw [projectedVec_cleanSignal_eq_sum]
  apply Finset.sum_eq_zero
  intro j _
  rcases h with rfl | hγ1
  · exact Fin.elim0 j
  · have hne : t ≠ M.τ j := fun heq => ht (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq.symm⟩)
    rw [windowExtract_windowInsert, ite_eq_right hne]
    split_ifs with hL hR
    · have hs1 : 1 ≤ t.val - (M.τ j).val := by omega
      have hsd : t.val - (M.τ j).val < d := hL.2
      have hop : opNorm (M.U.transpose * shiftMatrix d (t.val - (M.τ j).val) * M.U) = 0 :=
        le_antisymm ((opNorm_le_singleShiftIncoherence M.U hs1 hsd).trans_eq hγ1) (opNorm_nonneg _)
      have hnorm :
        l2Norm (M.U.transpose.mulVec ((shiftMatrix d (t.val -
        (M.τ j).val)).mulVec (M.U.mulVec (M.a j)))) = 0 := by
        have hle :=
          l2Norm_mulVec_le_opNorm (M.U.transpose * shiftMatrix d (t.val - (M.τ j).val) *
            M.U) (M.a j)
        rw [hop, zero_mul] at hle
        have heq : (M.U.transpose * shiftMatrix d (t.val - (M.τ j).val) * M.U).mulVec (M.a j) =
            M.U.transpose.mulVec ((shiftMatrix d (t.val -
              (M.τ j).val)).mulVec (M.U.mulVec (M.a j))) :=
              by
          simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [heq] at hle
        exact le_antisymm hle (l2Norm_nonneg _)
      exact l2Norm_eq_zero.mp hnorm
    · have hs1 : 1 ≤ (M.τ j).val - t.val := by omega
      have hsd : (M.τ j).val - t.val < d := hR.2
      have hop : opNorm ((M.U.transpose * shiftMatrix d ((M.τ j).val - t.val) * M.U).transpose) =
        0 :=
        by
        rw [opNorm_transpose]
        exact le_antisymm ((opNorm_le_singleShiftIncoherence M.U hs1 hsd).trans_eq hγ1)
          (opNorm_nonneg _)
      have htr : (M.U.transpose * shiftMatrix d ((M.τ j).val - t.val) * M.U).transpose =
          M.U.transpose * (shiftMatrix d ((M.τ j).val - t.val)).transpose * M.U := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
      have hnorm :
        l2Norm (M.U.transpose.mulVec ((shiftMatrix d ((M.τ j).val -
        t.val)).transpose.mulVec (M.U.mulVec (M.a j)))) = 0 := by
        have hle :=
          l2Norm_mulVec_le_opNorm (M.U.transpose * (shiftMatrix d ((M.τ j).val - t.val)).transpose *
          M.U) (M.a j)
        rw [← htr, hop, zero_mul] at hle
        have heq :
          (M.U.transpose * shiftMatrix d ((M.τ j).val - t.val) * M.U).transpose.mulVec (M.a j) =
            M.U.transpose.mulVec ((shiftMatrix d ((M.τ j).val -
              t.val)).transpose.mulVec (M.U.mulVec (M.a j))) := by
          rw [htr]; simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [heq] at hle
        exact le_antisymm hle (l2Norm_nonneg _)
      exact l2Norm_eq_zero.mp hnorm
    · exact Matrix.mulVec_zero _

/-- Sidelobe set `S_side = {t ∉ T* | ∃ j, 1 ≤ |t - τ_j| ≤ d - 1}`. -/
def sidelobeSet {n d r K : ℕ} (M : LinearSubspaceModel n d r K) : Finset (Fin (n - d + 1)) :=
  (Finset.univ \ trueSet M).filter (fun t =>
    ∃ j : Fin K, 1 ≤ Int.natAbs ((t : ℤ) - (M.τ j : ℤ)) ∧ Int.natAbs ((t : ℤ) - (M.τ j : ℤ)) < d)

/-- Pure-null set `S_null = (I \ T*) \ S_side`. -/
def pureNullSet {n d r K : ℕ} (M : LinearSubspaceModel n d r K) : Finset (Fin (n - d + 1)) :=
  (Finset.univ \ trueSet M) \ sidelobeSet M

lemma sidelobeSet_card_le {n d r K : ℕ} (M : LinearSubspaceModel n d r K) :
    (sidelobeSet M).card ≤ min (n - d + 1 - K) (2 * (d - 1) * K) := by
  rw [le_min_iff]
  constructor
  · calc (sidelobeSet M).card
        ≤ (Finset.univ \ trueSet M).card := Finset.card_filter_le _ _
      _ = (Finset.univ : Finset (Fin (n - d + 1))).card - (trueSet M).card := by
          rw [Finset.card_sdiff, Finset.inter_univ]
      _ = n - d + 1 - K := by rw [Finset.card_fin, trueSet_card]
  · let nbhd : Fin K → Finset (Fin (n - d + 1)) := fun j =>
      Finset.univ.filter (fun t =>
        1 ≤ Int.natAbs ((t : ℤ) - (M.τ j : ℤ)) ∧ Int.natAbs ((t : ℤ) - (M.τ j : ℤ)) < d)
    have hsub : sidelobeSet M ⊆ Finset.univ.biUnion nbhd := by
      intro t ht
      simp only [sidelobeSet, Finset.mem_filter, Finset.mem_sdiff] at ht
      obtain ⟨j, hj⟩ := ht.2
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    have hnbhd : ∀ j : Fin K, (nbhd j).card ≤ 2 * (d - 1) := by
      intro j
      let leftSet : Finset (Fin (n - d + 1)) :=
        Finset.univ.filter (fun t => (t.val : ℕ) < (M.τ j).val ∧ (M.τ j).val - t.val < d)
      let rightSet : Finset (Fin (n - d + 1)) :=
        Finset.univ.filter (fun t => (M.τ j).val < t.val ∧ t.val - (M.τ j).val < d)
      have hunion : nbhd j ⊆ leftSet ∪ rightSet := by
        intro t ht
        simp only [nbhd, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp only [Finset.mem_union, leftSet, rightSet, Finset.mem_filter, Finset.mem_univ,
          true_and]
        omega
      have hleft : leftSet.card ≤ d - 1 := by
        have hinj : Set.InjOn (fun t : Fin (n - d + 1) => (M.τ j).val - t.val) leftSet := by
          intro t₁ h1 t₂ h2 heq
          dsimp only at heq
          simp only [leftSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact Fin.ext (by omega)
        have himg : leftSet.image (fun t => (M.τ j).val - t.val) ⊆ Finset.Ico 1 d := by
          intro s hs
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
          simp only [leftSet, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          exact Finset.mem_Ico.mpr ⟨by omega, ht.2⟩
        calc leftSet.card
            = (leftSet.image (fun t => (M.τ j).val - t.val)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.Ico 1 d).card := Finset.card_le_card himg
          _ = d - 1 := Nat.card_Ico 1 d
      have hright : rightSet.card ≤ d - 1 := by
        have hinj : Set.InjOn (fun t : Fin (n - d + 1) => t.val - (M.τ j).val) rightSet := by
          intro t₁ h1 t₂ h2 heq
          dsimp only at heq
          simp only [rightSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
            true_and] at h1 h2
          exact Fin.ext (by omega)
        have himg : rightSet.image (fun t => t.val - (M.τ j).val) ⊆ Finset.Ico 1 d := by
          intro s hs
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
          simp only [rightSet, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          exact Finset.mem_Ico.mpr ⟨by omega, ht.2⟩
        calc rightSet.card
            = (rightSet.image (fun t => t.val - (M.τ j).val)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.Ico 1 d).card := Finset.card_le_card himg
          _ = d - 1 := Nat.card_Ico 1 d
      calc (nbhd j).card ≤ (leftSet ∪ rightSet).card := Finset.card_le_card hunion
        _ ≤ leftSet.card + rightSet.card := Finset.card_union_le _ _
        _ ≤ (d - 1) + (d - 1) := Nat.add_le_add hleft hright
        _ = 2 * (d - 1) := by ring
    calc (sidelobeSet M).card
        ≤ (Finset.univ.biUnion nbhd).card := Finset.card_le_card hsub
      _ ≤ ∑ j : Fin K, (nbhd j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin K, 2 * (d - 1) := Finset.sum_le_sum fun j _ => hnbhd j
      _ = 2 * (d - 1) * K := by simp [mul_comm]

lemma sidelobe_pureNull_card_sum {n d r K : ℕ} (M : LinearSubspaceModel n d r K) :
    (sidelobeSet M).card + (pureNullSet M).card = n - d + 1 - K := by
  have hsub : sidelobeSet M ⊆ Finset.univ \ trueSet M := Finset.filter_subset _ _
  have hsum := Finset.card_sdiff_add_card_eq_card hsub
  rw [add_comm] at hsum
  calc (sidelobeSet M).card + (pureNullSet M).card
      = (Finset.univ \ trueSet M).card := hsum
    _ = (Finset.univ : Finset (Fin (n - d + 1))).card - (trueSet M).card := by
        rw [Finset.card_sdiff, Finset.inter_univ]
    _ = n - d + 1 - K := by rw [Finset.card_fin, trueSet_card]

lemma projectedVec_cleanSignal_pureNull {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    {t : Fin (n - d + 1)} (ht : t ∈ pureNullSet M) :
    projectedVec M.U M.hdn t (cleanSignal M) = 0 := by
  simp only [pureNullSet, sidelobeSet, Finset.mem_sdiff, Finset.mem_filter,
    Finset.mem_univ, true_and, not_and, not_exists] at ht
  rw [projectedVec_cleanSignal_eq_sum]
  apply Finset.sum_eq_zero
  intro j _
  have hne : t ≠ M.τ j := fun heq => ht.1 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq.symm⟩)
  have hdist : d ≤ Int.natAbs ((t : ℤ) - (M.τ j : ℤ)) := by
    have hnot := ht.2 ht.1 j
    have h1 : 1 ≤ Int.natAbs ((t : ℤ) - (M.τ j : ℤ)) := by
      have : t.val ≠ (M.τ j).val := fun h => hne (Fin.ext h)
      omega
    omega
  rw [windowExtract_windowInsert]
  have hL : ¬((M.τ j).val < t.val ∧ t.val - (M.τ j).val < d) := by omega
  have hR : ¬(t.val < (M.τ j).val ∧ (M.τ j).val - t.val < d) := by omega
  rw [ite_eq_right hne, ite_eq_right hL, ite_eq_right hR, Matrix.mulVec_zero]

/-- Unit direction `a_hat_j = a_j / ‖a_j‖₂`. -/
noncomputable def unitDir {n d r K : ℕ} (M : LinearSubspaceModel n d r K) (j : Fin K) : Fin r → ℝ :=
  (l2Norm (M.a j))⁻¹ • M.a j

lemma l2Norm_unitDir {n d r K : ℕ} (M : LinearSubspaceModel n d r K) (j : Fin K) :
    l2Norm (unitDir M j) = 1 := by
  have hpos : 0 < l2Norm (M.a j) := lt_of_lt_of_le M.hμ_min (M.ha j)
  rw [unitDir, l2Norm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ (ne_of_gt hpos)]

/-- Localization event `E_1(c₁, c₂, c₃)` from Lemma 1(4). -/
def locEvent {n d r K : ℕ} (M : LinearSubspaceModel n d r K) (c₁ c₂ c₃ : ℝ) : Set (Fin n → ℝ) :=
  {ε | (∀ j : Fin K, -dotProduct (unitDir M j) (projectedVec M.U M.hdn (M.τ j) ε) < c₁) ∧
       (∀ t ∈ sidelobeSet M, l2Norm (projectedVec M.U M.hdn t ε) < c₂) ∧
       (∀ t ∈ pureNullSet M, l2Norm (projectedVec M.U M.hdn t ε) < c₃)}

/-- Key geometric bound: for any `t ∉ T*` separated from a picked set `P` by `≥ d`,
`‖z_x(t)‖₂ ≤ γ(U, sMin) * max_{j ∈ R} ‖a_j‖₂`. -/
lemma l2Norm_projectedVec_cleanSignal_le {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    {R : Finset (Fin K)} {M_k : ℝ} (hMk : 0 ≤ M_k)
    (hRmax : ∀ j ∈ R, l2Norm (M.a j) ≤ M_k)
    {t : Fin (n - d + 1)} (ht : t ∉ trueSet M)
    (hpicked : ∀ j : Fin K, j ∉ R → d ≤ Int.natAbs ((t : ℤ) - (M.τ j : ℤ))) :
    l2Norm (projectedVec M.U M.hdn t (cleanSignal M)) ≤ shiftIncoherence M.U M.sMin * M_k := by
  -- Left-overlapping indices in R: `1 ≤ t - τ_j < d`; right-overlapping: `1 ≤ τ_j - t < d`
  let Lset : Finset (Fin K) := R.filter (fun j => (M.τ j).val < t.val ∧ t.val - (M.τ j).val < d)
  let Rset : Finset (Fin K) := R.filter (fun j => t.val < (M.τ j).val ∧ (M.τ j).val - t.val < d)
  have hLcard : Lset.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro j₁ h1 j₂ h2
    by_contra hne
    simp only [Lset, Finset.mem_filter] at h1 h2
    have hsep := le_trans M.hs_min (M.hsep j₁ j₂ hne)
    omega
  have hRcard : Rset.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro j₁ h1 j₂ h2
    by_contra hne
    simp only [Rset, Finset.mem_filter] at h1 h2
    have hsep := le_trans M.hs_min (M.hsep j₁ j₂ hne)
    omega
  have hdisj : Disjoint Lset Rset := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Lset, Rset, Finset.mem_filter] at h1 h2
    omega
  have hterm_zero : ∀ j : Fin K, j ∉ Lset ∪ Rset →
      M.U.transpose.mulVec
        (windowExtract M.hdn t (windowInsert M.hdn (M.τ j) (M.U.mulVec (M.a j)))) = 0 := by
    intro j hj
    have hne : t ≠ M.τ j := fun heq => ht (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq.symm⟩)
    rw [windowExtract_windowInsert, ite_eq_right hne]
    by_cases hjR : j ∈ R
    · simp only [Finset.mem_union, Lset, Rset, Finset.mem_filter, hjR, true_and, not_or] at hj
      rw [ite_eq_right hj.1, ite_eq_right hj.2, Matrix.mulVec_zero]
    · have hsep := hpicked j hjR
      have h1 : ¬((M.τ j).val < t.val ∧ t.val - (M.τ j).val < d) := by omega
      have h2 : ¬(t.val < (M.τ j).val ∧ (M.τ j).val - t.val < d) := by omega
      rw [ite_eq_right h1, ite_eq_right h2, Matrix.mulVec_zero]
  have hsum : projectedVec M.U M.hdn t (cleanSignal M) =
      (∑ j ∈ Lset,
        M.U.transpose.mulVec
        (windowExtract M.hdn t (windowInsert M.hdn (M.τ j) (M.U.mulVec (M.a j))))) +
      (∑ j ∈ Rset,
        M.U.transpose.mulVec
        (windowExtract M.hdn t (windowInsert M.hdn (M.τ j) (M.U.mulVec (M.a j))))) := by
    rw [projectedVec_cleanSignal_eq_sum, ← Finset.sum_subset (Finset.subset_univ (Lset ∪ Rset)),
      Finset.sum_union hdisj]
    intro j _ hj
    exact hterm_zero j hj
  have hLbound : ∀ j ∈ Lset,
      l2Norm (M.U.transpose.mulVec
        (windowExtract M.hdn t (windowInsert M.hdn (M.τ j) (M.U.mulVec (M.a j))))) ≤
        opNorm (M.U.transpose * shiftMatrix d (t.val - (M.τ j).val) * M.U) * M_k := by
    intro j hj
    simp only [Lset, Finset.mem_filter] at hj
    have hne : t ≠ M.τ j := fun heq => ht (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq.symm⟩)
    rw [windowExtract_windowInsert, ite_eq_right hne, ite_eq_left hj.2]
    have heq :
      M.U.transpose.mulVec ((shiftMatrix d (t.val - (M.τ j).val)).mulVec (M.U.mulVec (M.a j))) =
        (M.U.transpose * shiftMatrix d (t.val - (M.τ j).val) * M.U).mulVec (M.a j) := by
      simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [heq]
    exact (l2Norm_mulVec_le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left (hRmax j hj.1) (opNorm_nonneg _))
  have hRbound : ∀ j ∈ Rset,
      l2Norm (M.U.transpose.mulVec
        (windowExtract M.hdn t (windowInsert M.hdn (M.τ j) (M.U.mulVec (M.a j))))) ≤
        opNorm (M.U.transpose * shiftMatrix d ((M.τ j).val - t.val) * M.U) * M_k := by
    intro j hj
    simp only [Rset, Finset.mem_filter] at hj
    have hne : t ≠ M.τ j := fun heq => ht (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq.symm⟩)
    have hnotL : ¬((M.τ j).val < t.val ∧ t.val - (M.τ j).val < d) := by omega
    rw [windowExtract_windowInsert, ite_eq_right hne, ite_eq_right hnotL, ite_eq_left hj.2]
    have heq :
      M.U.transpose.mulVec ((shiftMatrix d ((M.τ j).val -
      t.val)).transpose.mulVec (M.U.mulVec (M.a j))) =
        (M.U.transpose * shiftMatrix d ((M.τ j).val - t.val) * M.U).transpose.mulVec (M.a j) := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [heq]
    calc l2Norm ((M.U.transpose * shiftMatrix d ((M.τ j).val - t.val) *
      M.U).transpose.mulVec (M.a j))
        ≤ opNorm ((M.U.transpose * shiftMatrix d ((M.τ j).val - t.val) * M.U).transpose) *
          l2Norm (M.a j) :=
          l2Norm_mulVec_le_opNorm _ _
      _ = opNorm (M.U.transpose * shiftMatrix d ((M.τ j).val - t.val) * M.U) * l2Norm (M.a j) := by
          rw [opNorm_transpose]
      _ ≤ opNorm (M.U.transpose * shiftMatrix d ((M.τ j).val - t.val) * M.U) * M_k :=
          mul_le_mul_of_nonneg_left (hRmax j hj.1) (opNorm_nonneg _)
  rw [hsum]
  by_cases hLne : Lset.Nonempty <;> by_cases hRne : Rset.Nonempty
  · obtain ⟨jL, hjL⟩ := hLne
    obtain ⟨jR, hjR⟩ := hRne
    have hLeq : Lset = {jL} := by
      ext x; simp only [Finset.mem_singleton]
      exact ⟨fun hx => Finset.card_le_one.mp hLcard x hx jL hjL, fun hx => hx ▸ hjL⟩
    have hReq : Rset = {jR} := by
      ext x; simp only [Finset.mem_singleton]
      exact ⟨fun hx => Finset.card_le_one.mp hRcard x hx jR hjR, fun hx => hx ▸ hjR⟩
    have hLb := hLbound jL hjL
    have hRb := hRbound jR hjR
    simp only [Lset, Rset, Finset.mem_filter] at hjL hjR
    have hjne : jL ≠ jR := fun heq => by subst heq; omega
    have hsep := M.hsep jL jR hjne
    have hsum_lags : M.sMin ≤ (t.val - (M.τ jL).val) + ((M.τ jR).val - t.val) := by omega
    have hγ := add_opNorm_le_shiftIncoherence M.U (by omega) hjL.2.2 (by omega) hjR.2.2 hsum_lags
    rw [hLeq, hReq, Finset.sum_singleton, Finset.sum_singleton]
    calc l2Norm (_ + _)
        ≤ l2Norm _ + l2Norm _ := l2Norm_add_le _ _
      _ ≤ opNorm _ * M_k + opNorm _ * M_k := add_le_add hLb hRb
      _ = (opNorm _ + opNorm _) * M_k := by ring
      _ ≤ shiftIncoherence M.U M.sMin * M_k := mul_le_mul_of_nonneg_right hγ hMk
  · obtain ⟨jL, hjL⟩ := hLne
    have hLeq : Lset = {jL} := by
      ext x; simp only [Finset.mem_singleton]
      exact ⟨fun hx => Finset.card_le_one.mp hLcard x hx jL hjL, fun hx => hx ▸ hjL⟩
    have hReq : Rset = ∅ := Finset.not_nonempty_iff_eq_empty.mp hRne
    have hLb := hLbound jL hjL
    simp only [Lset, Finset.mem_filter] at hjL
    have hγ := (opNorm_le_singleShiftIncoherence M.U (by omega) hjL.2.2).trans
      (singleShiftIncoherence_le_shiftIncoherence M.U M.sMin)
    rw [hLeq, hReq, Finset.sum_singleton, Finset.sum_empty, add_zero]
    exact hLb.trans (mul_le_mul_of_nonneg_right hγ hMk)
  · obtain ⟨jR, hjR⟩ := hRne
    have hLeq : Lset = ∅ := Finset.not_nonempty_iff_eq_empty.mp hLne
    have hReq : Rset = {jR} := by
      ext x; simp only [Finset.mem_singleton]
      exact ⟨fun hx => Finset.card_le_one.mp hRcard x hx jR hjR, fun hx => hx ▸ hjR⟩
    have hRb := hRbound jR hjR
    simp only [Rset, Finset.mem_filter] at hjR
    have hγ := (opNorm_le_singleShiftIncoherence M.U (by omega) hjR.2.2).trans
      (singleShiftIncoherence_le_shiftIncoherence M.U M.sMin)
    rw [hLeq, hReq, Finset.sum_empty, Finset.sum_singleton, zero_add]
    exact hRb.trans (mul_le_mul_of_nonneg_right hγ hMk)
  · have hLeq : Lset = ∅ := Finset.not_nonempty_iff_eq_empty.mp hLne
    have hReq : Rset = ∅ := Finset.not_nonempty_iff_eq_empty.mp hRne
    rw [hLeq, hReq, Finset.sum_empty, add_zero, l2Norm_zero]
    exact mul_nonneg (shiftIncoherence_nonneg M.U M.sMin) hMk

/-- Lemma 1(4): Deterministic 3-event greedy localization induction.
On `locEvent M c₁ c₂ c₃` with `c₁ + c₂ ≤ (1 - γ) μMin` and `c₁ + c₃ ≤ μMin`,
the first `K` greedy peaks are precisely `T*`, and every subsequent peak lies in `S_null`
with `S^Y(t_k) = S^ε(t_k)`. -/
lemma greedyPeaks_localization {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    {c₁ c₂ c₃ : ℝ}
    (hc12 : c₁ + c₂ ≤ (1 - shiftIncoherence M.U M.sMin) * M.μMin)
    (hc13 : c₁ + c₃ ≤ M.μMin)
    {ε : Fin n → ℝ} (hε : ε ∈ locEvent M c₁ c₂ c₃) :
    let L := greedyPeaksList d M.hd (scoreMap M.U M.hdn (observedSignal M ε))
    K ≤ L.length ∧
    (L.take K).toFinset = trueSet M ∧
    ∀ t ∈ L, t ∉ trueSet M →
      t ∈ pureNullSet M ∧
      scoreMap M.U M.hdn (observedSignal M ε) t = scoreMap M.U M.hdn ε t := by
  set s := scoreMap M.U M.hdn (observedSignal M ε)
  -- Stronger invariant by recursion on remaining unpicked objects `R : Finset (Fin K)`
  have hinv : ∀ (k : ℕ) (A : Finset (Fin (n - d + 1))) (R : Finset (Fin K)),
      R.card = k →
      (∀ j ∈ R, M.τ j ∈ A) →
      (∀ j : Fin K, j ∉ R → ∀ t ∈ A, d ≤ Int.natAbs ((t : ℤ) - (M.τ j : ℤ))) →
      let L := greedyPeaksAux d M.hd s A
      k ≤ L.length ∧
      (L.take k).toFinset = R.image M.τ ∧
      ∀ t ∈ L.drop k, t ∈ pureNullSet M := by
    intro k
    induction k with
    | zero =>
      intro A R hcard _ hpicked
      have hR0 : R = ∅ := Finset.card_eq_zero.mp hcard
      subst hR0
      refine ⟨Nat.zero_le _, by simp, fun t ht => ?_⟩
      have htA : t ∈ A := greedyPeaksAux_subset d M.hd s A t (by simpa using ht)
      have hdist : ∀ j : Fin K, d ≤ Int.natAbs ((t : ℤ) - (M.τ j : ℤ)) :=
        fun j => hpicked j (Finset.notMem_empty j) t htA
      simp only [pureNullSet, sidelobeSet, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_univ, true_and, not_and, not_exists]
      have hnotT : t ∉ trueSet M := by
        intro hmem
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hmem
        have := hdist j
        simp only [sub_self, Int.natAbs_zero] at this
        have := M.hd; omega
      refine ⟨hnotT, fun _ j h1 hlt => ?_⟩
      have := hdist j; omega
    | succ k ih =>
      intro A R hcard hRsub hpicked
      have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
      -- Pick `j* ∈ argmax_{j ∈ R} ‖a_j‖₂`
      obtain ⟨jstar, hjstarR, hjstar_max⟩ :=
        Finset.exists_max_image R (fun j => l2Norm (M.a j)) hRne
      set M_k := l2Norm (M.a jstar)
      have hMk_ge : M.μMin ≤ M_k := M.ha jstar
      have hMk_pos : 0 < M_k := lt_of_lt_of_le M.hμ_min hMk_ge
      have hAne : A.Nonempty := ⟨M.τ jstar, hRsub jstar hjstarR⟩
      -- Lower bound on `√S^Y(τ_{j*})`: `> M_k - c₁`
      have hcen_lb : M_k - c₁ < l2Norm (projectedVec M.U M.hdn (M.τ jstar) (observedSignal M ε)) :=
        by
        have hz : projectedVec M.U M.hdn (M.τ jstar) (observedSignal M ε) =
            M.a jstar + projectedVec M.U M.hdn (M.τ jstar) ε := by
          rw [observedSignal, projectedVec_add, projectedVec_cleanSignal_center]
        have hcs := dotProduct_le_l2Norm_mul (unitDir M jstar)
          (projectedVec M.U M.hdn (M.τ jstar) (observedSignal M ε))
        rw [l2Norm_unitDir, one_mul] at hcs
        have hdot :
          dotProduct (unitDir M jstar) (projectedVec M.U M.hdn (M.τ jstar) (observedSignal M ε)) =
            M_k + dotProduct (unitDir M jstar) (projectedVec M.U M.hdn (M.τ jstar) ε) := by
          rw [hz, dotProduct_add]
          congr 1
          rw [unitDir, smul_dotProduct, ← l2NormSq_eq_dotProduct, ← l2Norm_sq, smul_eq_mul]
          have hnz : M_k ≠ 0 := ne_of_gt hMk_pos
          change M_k⁻¹ * M_k ^ 2 = M_k
          field_simp [hnz]
        have hc1 := hε.1 jstar
        linarith
      -- Strict dominance over every surviving `t ∈ A \ T*`
      have hdom : ∀ t ∈ A, t ∉ trueSet M → s t < s (M.τ jstar) := by
        intro t htA htnotT
        have hlt_norm : l2Norm (projectedVec M.U M.hdn t (observedSignal M ε)) <
            l2Norm (projectedVec M.U M.hdn (M.τ jstar) (observedSignal M ε)) := by
          by_cases hside : t ∈ sidelobeSet M
          · have hclean := l2Norm_projectedVec_cleanSignal_le M (le_of_lt hMk_pos) hjstar_max htnotT
              (fun j hjR => hpicked j hjR t htA)
            have htri : l2Norm (projectedVec M.U M.hdn t (observedSignal M ε)) ≤
                l2Norm (projectedVec M.U M.hdn t (cleanSignal M)) +
                l2Norm (projectedVec M.U M.hdn t ε) := by
              rw [observedSignal, projectedVec_add]; exact l2Norm_add_le _ _
            have hnoise := hε.2.1 t hside
            have h1γ : 0 < 1 - shiftIncoherence M.U M.sMin := sub_pos.mpr M.hγ
            have hmul : (1 - shiftIncoherence M.U M.sMin) * M.μMin ≤
                (1 - shiftIncoherence M.U M.sMin) * M_k :=
              mul_le_mul_of_nonneg_left hMk_ge (le_of_lt h1γ)
            linarith
          · have hnull : t ∈ pureNullSet M := by
              simp only [pureNullSet, Finset.mem_sdiff, Finset.mem_univ, true_and]
              exact ⟨htnotT, hside⟩
            have hclean : projectedVec M.U M.hdn t (cleanSignal M) = 0 :=
              projectedVec_cleanSignal_pureNull M hnull
            have hobs : projectedVec M.U M.hdn t (observedSignal M ε) =
                projectedVec M.U M.hdn t ε := by
              rw [observedSignal, projectedVec_add, hclean, zero_add]
            rw [hobs]
            have hnoise := hε.2.2 t hnull
            linarith
        change l2NormSq (projectedVec M.U M.hdn t (observedSignal M ε)) <
          l2NormSq (projectedVec M.U M.hdn (M.τ jstar) (observedSignal M ε))
        rw [← l2Norm_sq, ← l2Norm_sq]
        exact sq_lt_sq' (by
          linarith [l2Norm_nonneg (projectedVec M.U M.hdn t (observedSignal M ε))]) hlt_norm
      -- Therefore `t_pick = argmaxFin s A hAne` MUST lie in `trueSet M`, hence `= M.τ j_pick` for
      -- some `j_pick ∈ R`
      set t_pick := argmaxFin s A hAne
      have ht_pick_A : t_pick ∈ A := argmaxFin_mem s A hAne
      have ht_pick_T : t_pick ∈ trueSet M := by
        by_contra hnot
        have hlt := hdom t_pick ht_pick_A hnot
        have hge := argmaxFin_ge s A hAne (hRsub jstar hjstarR)
        linarith
      obtain ⟨j_pick, _, hj_pick_eq⟩ := Finset.mem_image.mp ht_pick_T
      have hj_pick_R : j_pick ∈ R := by
        by_contra hnotR
        have hsep := hpicked j_pick hnotR t_pick ht_pick_A
        rw [← hj_pick_eq] at hsep
        simp only [sub_self, Int.natAbs_zero] at hsep
        have := M.hd; omega
      -- Apply IH to `A' = eraseNbhd d A t_pick` and `R' = R.erase j_pick`
      set A' := eraseNbhd d A t_pick
      set R' := R.erase j_pick
      have hR'card : R'.card = k := by
        rw [Finset.card_erase_of_mem hj_pick_R, hcard]; omega
      have hR'sub : ∀ j ∈ R', M.τ j ∈ A' := by
        intro j hj
        have hjR : j ∈ R := Finset.mem_of_mem_erase hj
        have hjne : j ≠ j_pick := Finset.ne_of_mem_erase hj
        simp only [A', eraseNbhd, Finset.mem_filter]
        refine ⟨hRsub j hjR, ?_⟩
        rw [← hj_pick_eq]
        exact le_trans M.hs_min (M.hsep j j_pick hjne)
      have hR'picked : ∀ j : Fin K, j ∉ R' → ∀ t ∈ A', d ≤ Int.natAbs ((t : ℤ) - (M.τ j : ℤ)) := by
        intro j hj t htA'
        simp only [A', eraseNbhd, Finset.mem_filter] at htA'
        by_cases hjeq : j = j_pick
        · subst hjeq; rw [hj_pick_eq]; exact htA'.2
        · have hjnotR : j ∉ R := fun hR => hj (Finset.mem_erase.mpr ⟨hjeq, hR⟩)
          exact hpicked j hjnotR t htA'.1
      have hrec := ih A' R' hR'card hR'sub hR'picked
      have hstep : greedyPeaksAux d M.hd s A = t_pick :: greedyPeaksAux d M.hd s A' := by
        rw [greedyPeaksAux, dite_eq_left hAne]
      rw [hstep]
      refine ⟨by simpa using Nat.succ_le_succ hrec.1, ?_, ?_⟩
      · simp only [List.take_succ_cons, List.toFinset_cons, hrec.2.1]
        ext u
        simp only [Finset.mem_insert, Finset.mem_image, R', Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨j, ⟨_, hjR⟩, rfl⟩)
          · exact ⟨j_pick, hj_pick_R, hj_pick_eq⟩
          · exact ⟨j, hjR, rfl⟩
        · rintro ⟨j, hjR, rfl⟩
          by_cases hjeq : j = j_pick
          · subst hjeq; exact Or.inl hj_pick_eq
          · exact Or.inr ⟨j, ⟨hjeq, hjR⟩, rfl⟩
      · simpa using hrec.2.2
  have hmain := hinv K Finset.univ Finset.univ (Finset.card_fin K)
    (fun _ _ => Finset.mem_univ _) (fun j hj => absurd (Finset.mem_univ j) hj)
  change K ≤ (greedyPeaksList d M.hd s).length ∧
    ((greedyPeaksList d M.hd s).take K).toFinset = trueSet M ∧
    ∀ t ∈ greedyPeaksList d M.hd s, t ∉ trueSet M →
      t ∈ pureNullSet M ∧ s t = scoreMap M.U M.hdn ε t
  refine ⟨hmain.1, hmain.2.1, fun t ht htnot => ?_⟩
  have hdrop : t ∈ (greedyPeaksList d M.hd s).drop K := by
    have hsplit := List.take_append_drop K (greedyPeaksList d M.hd s)
    rw [← hsplit, List.mem_append] at ht
    rcases ht with htake | hdrop
    · exfalso
      apply htnot
      unfold trueSet
      rw [← hmain.2.1]
      exact List.mem_toFinset.mpr htake
    · exact hdrop
  have hnull := hmain.2.2 t hdrop
  refine ⟨hnull, ?_⟩
  simp only [s, scoreMap, observedSignal, projectedVec_add,
    projectedVec_cleanSignal_pureNull M hnull, zero_add]

/-- Lemma 1(5): Degenerate exact cases `K = 0`, `K = n - d + 1`, or `d = 1` have zero
localization error deterministically everywhere. -/
lemma greedyPeaks_degenerate_exact {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (hdeg : K = 0 ∨ K = n - d + 1 ∨ d = 1) (ε : Fin n → ℝ) :
    let L := greedyPeaksList d M.hd (scoreMap M.U M.hdn (observedSignal M ε))
    trueSet M ⊆ L.toFinset ∧
    ∀ t ∈ L, t ∉ trueSet M →
      scoreMap M.U M.hdn (observedSignal M ε) t = scoreMap M.U M.hdn ε t := by
  set s := scoreMap M.U M.hdn (observedSignal M ε)
  have hd1_full : ∀ (hd1 : d = 1) (A : Finset (Fin (n - d + 1))),
      ∀ t ∈ A, t ∈ greedyPeaksAux d M.hd s A := by
    intro hd1 A
    induction hcard : A.card using Nat.strong_induction_on generalizing A with
    | ind k ih =>
      intro t htA
      rw [greedyPeaksAux, dite_eq_left ⟨t, htA⟩]
      by_cases heq : t = argmaxFin s A ⟨t, htA⟩
      · exact List.mem_cons.mpr (Or.inl heq)
      · apply List.mem_cons_of_mem
        have htA' : t ∈ eraseNbhd d A (argmaxFin s A ⟨t, htA⟩) := by
          simp only [eraseNbhd, Finset.mem_filter]
          refine ⟨htA, ?_⟩
          have hne : t.val ≠ (argmaxFin s A ⟨t, htA⟩).val := fun h => heq (Fin.ext h)
          omega
        exact ih _ (hcard ▸ eraseNbhd_card_lt M.hd (argmaxFin_mem s A ⟨t, htA⟩)) _ rfl t htA'
  rcases hdeg with rfl | hKm | hd1
  · refine ⟨by simp [trueSet], fun t _ htnot => ?_⟩
    simp only [s, scoreMap, observedSignal, projectedVec_add,
      projectedVec_cleanSignal_zero_of_no_leakage M (Or.inl rfl) htnot, zero_add]
  · -- `K = n - d + 1`: `trueSet M = univ`, so `T \ T* = ∅`, and either `n - d + 1 = 1` or `d = 1`
    have hTuniv : trueSet M = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [trueSet_card, Fintype.card_fin, hKm])
    refine ⟨?_, fun t _ htnot => absurd (hTuniv ▸ Finset.mem_univ t) htnot⟩
    by_cases hm1 : n - d + 1 = 1
    · intro t _
      have hne := greedyPeaksList_length_pos M.hd M.hdn s
      obtain ⟨u, L', hL⟩ := List.exists_cons_of_length_pos (by
        omega : 0 < (greedyPeaksList d M.hd s).length)
      have htu : t = u := Fin.ext (by have := t.isLt; have := u.isLt; omega)
      subst htu
      rw [List.mem_toFinset, hL]
      exact List.mem_cons_self
    · have hd1 : d = 1 := by
        have hm2 : 2 ≤ n - d + 1 := by have := M.hdn; omega
        have hle := M.K_le_blockCount
        have hmul := blockCount_mul_le (n := n) (d := d)
        have hhd := M.hd
        have hdn := M.hdn
        have h1 : d * (n - d + 1) ≤ n := by
          calc d * (n - d + 1) = d * K := by rw [hKm]
            _ ≤ d * blockCount n d := Nat.mul_le_mul_left d hle
            _ ≤ n := hmul
        have hsplit : n = (n - d) + d := by omega
        have hnd : 1 ≤ n - d := by omega
        by_contra hne1
        have hd2 : 2 ≤ d := by omega
        have h2 : d * (n - d) + d ≤ (n - d) + d := by
          have : d * (n - d + 1) = d * (n - d) + d := by ring
          omega
        nlinarith
      intro t _
      exact List.mem_toFinset.mpr (hd1_full hd1 Finset.univ t (Finset.mem_univ t))
  · refine ⟨fun t _ => List.mem_toFinset.mpr (hd1_full hd1 Finset.univ t (Finset.mem_univ t)),
      fun t _ htnot => ?_⟩
    have hγ1 : singleShiftIncoherence M.U = 0 := by
      unfold singleShiftIncoherence
      have hempty : ¬(Finset.Ico 1 d).Nonempty := by simp [hd1]
      rw [dite_eq_right hempty]
    simp only [s, scoreMap, observedSignal, projectedVec_add,
      projectedVec_cleanSignal_zero_of_no_leakage M (Or.inr hγ1) htnot, zero_add]

/-! ## Section 6: Lemma 2 (Block-Partition Pigeonhole Domination & BH Score-Threshold
Characterization) -/

/-- Null block maximum `Z_j(ε) = max_{t ∈ B_j} S^ε(t)`. -/
noncomputable def nullBlockMax {n d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (hd : 1 ≤ d) (hdn : d ≤ n)
    (j : Fin (blockCount n d)) (ε : Fin n → ℝ) : ℝ :=
  (blockSet n d j).sup' (blockSet_nonempty hd hdn j) (scoreMap U hdn ε)

/-- False-discovery count at score threshold `u`: `V(u) = |{t ∈ T \ T* | S^Y(t) ≥ u}|`. -/
noncomputable def falseDiscAtThresh {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (ε : Fin n → ℝ) (u : ℝ) : ℕ :=
  (((greedyPeaksList d M.hd (scoreMap M.U M.hdn (observedSignal M ε))).toFinset \ trueSet M).filter
    (fun t => u ≤ scoreMap M.U M.hdn (observedSignal M ε) t)).card

/-- Block-max exceedance count `U_≥(u) = ∑_j 1_{Z_j ≥ u}`. -/
noncomputable def blockExceedCount {n d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (hd : 1 ≤
  d) (hdn : d ≤ n)
    (ε : Fin n → ℝ) (u : ℝ) : ℕ :=
  (Finset.univ.filter (fun j : Fin (blockCount n d) => u ≤ nullBlockMax U hd hdn j ε)).card

/-- Lemma 2(1): Pigeonhole domination `V(u) ≤ U_≥(u)` uniformly for all `u` whenever
`S^Y(t) = S^ε(t)` for all `t ∈ T \ T*`. -/
lemma falseDiscAtThresh_le_blockExceedCount {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    {ε : Fin n → ℝ}
    (hnull : ∀ t ∈ greedyPeaksList d M.hd (scoreMap M.U M.hdn (observedSignal M ε)),
      t ∉ trueSet M → scoreMap M.U M.hdn (observedSignal M ε) t = scoreMap M.U M.hdn ε t)
    (u : ℝ) :
    falseDiscAtThresh M ε u ≤ blockExceedCount M.U M.hd M.hdn ε u := by
  set F :=
    ((greedyPeaksList d M.hd (scoreMap M.U M.hdn (observedSignal M ε))).toFinset \ trueSet M).filter
    (fun t => u ≤ scoreMap M.U M.hdn (observedSignal M ε) t)
  set G := Finset.univ.filter (fun j : Fin (blockCount n d) => u ≤ nullBlockMax M.U M.hd M.hdn j ε)
  change F.card ≤ G.card
  let blockOf : Fin (n - d + 1) → Fin (blockCount n d) :=
    fun t => ⟨t.val / d, blockSet_div_lt M.hd M.hdn t⟩
  have hmaps : Set.MapsTo blockOf F G := by
    intro t ht
    simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff, List.mem_toFinset] at ht
    simp only [G, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    have hscore := hnull t ht.1.1 ht.1.2
    have hmemB : t ∈ blockSet n d (blockOf t) := by simp [blockOf, mem_blockSet_iff]
    exact ht.2.trans (hscore.le.trans (Finset.le_sup' (scoreMap M.U M.hdn ε) hmemB))
  have hinj : Set.InjOn blockOf F := by
    intro t₁ h1 t₂ h2 heq
    by_contra hne
    simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff, List.mem_toFinset] at h1 h2
    have hsep := greedyPeaksList_separated d M.hd _ h1.1.1 h2.1.1 hne
    have h1B : t₁ ∈ blockSet n d (blockOf t₁) := by simp [blockOf, mem_blockSet_iff]
    have h2B : t₂ ∈ blockSet n d (blockOf t₁) := by rw [heq]; simp [blockOf, mem_blockSet_iff]
    have hlt := blockSet_dist_lt M.hd h1B h2B
    omega
  exact Finset.card_le_card_of_injOn blockOf hmaps hinj

/-- Lemma 2(2): Abstract BH score-threshold characterization (even under score ties). -/
lemma bh_take_eq_filter_ge {m : ℕ} (d : ℕ) (hd : 1 ≤ d) (s : Fin m → ℝ)
    (p : ℝ → ℝ) (hp_strictAnti : ∀ {x y : ℝ}, 0 ≤ x → x < y → p y < p x)
    (hs_nn : ∀ t, 0 ≤ s t)
    {M_n : ℕ} (hMn : 0 < M_n) {α : ℝ} (hα : 0 < α)
    {khat : ℕ} {u_BH : ℝ} (hu_nn : 0 ≤ u_BH)
    (hkhat_pos : 1 ≤ khat)
    (hkhat_le : khat ≤ (greedyPeaksList d hd s).length)
    (hp_uBH : p u_BH = (khat : ℝ) * α / (M_n : ℝ))
    (hkhat_ok : p (s ((greedyPeaksList d hd s)[khat - 1])) ≤ (khat : ℝ) * α / (M_n : ℝ))
    (hkhat_max : ∀ k : ℕ, (hk1 : 1 ≤ k) → (hkl : k ≤ (greedyPeaksList d hd s).length) →
      p (s ((greedyPeaksList d hd s)[k - 1])) ≤ (k : ℝ) * α / (M_n : ℝ) → k ≤ khat) :
    ((greedyPeaksList d hd s).take khat).toFinset =
      (greedyPeaksList d hd s).toFinset.filter (fun t => u_BH ≤ s t) := by
  set L := greedyPeaksList d hd s
  have hp_anti : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → p y ≤ p x := by
    intro x y hx hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hp_strictAnti hx hlt)
  have hp_ge_iff : ∀ {x : ℝ}, 0 ≤ x → (u_BH ≤ x ↔ p x ≤ p u_BH) := by
    intro x hx
    constructor
    · exact hp_anti hu_nn
    · intro hle
      by_contra hlt
      push Not at hlt
      have := hp_strictAnti hx hlt
      linarith
  ext t
  simp only [Finset.mem_filter, List.mem_toFinset]
  constructor
  · intro hmem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    have hilt : i < khat := by
      have : (L.take khat).length = khat := List.length_take_of_le hkhat_le
      omega
    have hiL : i < L.length := lt_of_lt_of_le hilt hkhat_le
    have hget : (L.take khat)[i] = L[i] := List.getElem_take
    rw [hget]
    refine ⟨List.getElem_mem hiL, ?_⟩
    have hmono : s (L[khat - 1]) ≤ s (L[i]) :=
      greedyPeaksList_antitone d hd s hiL (by omega) (by omega)
    rw [hp_ge_iff (hs_nn _), hp_uBH]
    exact (hp_anti (hs_nn _) hmono).trans hkhat_ok
  · rintro ⟨hmemL, hge⟩
    obtain ⟨i, hiL, rfl⟩ := List.mem_iff_getElem.mp hmemL
    have hk_le : i + 1 ≤ khat := by
      by_contra hgt
      push Not at hgt
      have hi1_le : i + 1 ≤ (greedyPeaksList d hd s).length := by change i + 1 ≤ L.length; omega
      have hMn_pos : (0 : ℝ) < (M_n : ℝ) := by exact_mod_cast hMn
      have hpu : p (s (L[i])) ≤ (khat : ℝ) * α / (M_n : ℝ) := by
        rw [← hp_uBH]; exact hp_anti hu_nn hge
      have hfrac : (khat : ℝ) * α / (M_n : ℝ) ≤ ((i + 1 : ℕ) : ℝ) * α / (M_n : ℝ) := by
        have hle_r : (khat : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast hgt.le
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle_r hα.le) hMn_pos.le
      have hle_max := hkhat_max (i + 1) (by omega) hi1_le (by
        simpa only [Nat.add_sub_cancel] using hpu.trans hfrac)
      omega
    have hilt : i < (L.take khat).length := by
      rw [List.length_take_of_le hkhat_le]; omega
    rw [← List.getElem_take (h := hilt)]
    exact List.getElem_mem hilt


/-! ## Section 6B: Givens Rotations and Orthogonal Reduction -/


/-- Givens rotation matrix acting on coordinates `(i, j)` (`i ≠ j`) by `(c, -s; s, c)`. -/
def givensMat (n : ℕ) (i j : Fin n) (c s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun a b =>
    if a = i ∧ b = i then c
    else if a = i ∧ b = j then -s
    else if a = j ∧ b = i then s
    else if a = j ∧ b = j then c
    else if a = b then 1 else 0

/-- Coordinate sign-flip matrix negating coordinate `i`. -/
def coordFlipMat (n : ℕ) (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fun a b => if a = b then (if a = i then -1 else 1) else 0

lemma coordFlipMat_mulVec {n : ℕ} (i : Fin n) (v : Fin n → ℝ) (a : Fin n) :
    (coordFlipMat n i).mulVec v a = if a = i then -v a else v a := by
  simp only [Matrix.mulVec, dotProduct, coordFlipMat]
  rw [Finset.sum_eq_single a]
  · rw [ite_eq_left rfl]; split_ifs <;> ring
  · intro b _ hba; rw [ite_eq_right (Ne.symm hba), zero_mul]
  · intro h; exact absurd (Finset.mem_univ a) h

lemma coordFlipMat_orth {n : ℕ} (i : Fin n) :
    (coordFlipMat n i).transpose * (coordFlipMat n i) = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, coordFlipMat, Matrix.one_apply]
  rw [Finset.sum_eq_single a]
  · by_cases hab : a = b
    · subst hab; split_ifs <;> norm_num
    · rw [ite_eq_right hab]; split_ifs <;> ring
  · intro k _ hka
    rw [ite_eq_right hka, zero_mul]
  · intro h; exact absurd (Finset.mem_univ a) h

lemma givensMat_mulVec {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c s : ℝ) (v : Fin n → ℝ) (a : Fin n) :
    (givensMat n i j c s).mulVec v a =
      if a = i then c * v i - s * v j
      else if a = j then s * v i + c * v j
      else v a := by
  simp only [Matrix.mulVec, dotProduct, givensMat]
  by_cases hai : a = i
  · subst hai
    rw [ite_eq_left rfl]
    have hsum : ∑ b : Fin n,
        (if a = a ∧ b = a then c
          else if a = a ∧ b = j then -s
          else if a = j ∧ b = a then s
          else if a = j ∧ b = j then c
          else if a = b then 1 else 0) * v b =
        ∑ b ∈ ({a, j} : Finset (Fin n)),
        (if a = a ∧ b = a then c
          else if a = a ∧ b = j then -s
          else if a = j ∧ b = a then s
          else if a = j ∧ b = j then c
          else if a = b then 1 else 0) * v b := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro b _ hb
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
      have h1 : b ≠ a := hb.1
      have h2 : b ≠ j := hb.2
      simp [h1, h2, h1.symm]
    rw [hsum, Finset.sum_pair hij]
    simp [hij.symm]; ring
  · rw [ite_eq_right hai]
    by_cases haj : a = j
    · subst haj
      rw [ite_eq_left rfl]
      have hsum : ∑ b : Fin n,
          (if a = i ∧ b = i then c
            else if a = i ∧ b = a then -s
            else if a = a ∧ b = i then s
            else if a = a ∧ b = a then c
            else if a = b then 1 else 0) * v b =
          ∑ b ∈ ({i, a} : Finset (Fin n)),
          (if a = i ∧ b = i then c
            else if a = i ∧ b = a then -s
            else if a = a ∧ b = i then s
            else if a = a ∧ b = a then c
            else if a = b then 1 else 0) * v b := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro b _ hb
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
        have h1 : b ≠ i := hb.1
        have h2 : b ≠ a := hb.2
        simp [h1, h2, h2.symm, hai]
      rw [hsum, Finset.sum_pair hij]
      simp [hij, hij.symm]
    · rw [ite_eq_right haj, Finset.sum_eq_single a]
      · simp [hai, haj]
      · intro b _ hba
        have h1 : a ≠ b := hba.symm
        simp [hai, haj, h1]
      · intro h; exact absurd (Finset.mem_univ a) h

lemma givensMat_transpose {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c s : ℝ) :
    (givensMat n i j c s).transpose = givensMat n i j c (-s) := by
  ext a b
  simp only [Matrix.transpose_apply, givensMat]
  by_cases ha_i : a = i <;> by_cases ha_j : a = j <;>
    by_cases hb_i : b = i <;> by_cases hb_j : b = j
  all_goals first | (exfalso; exact hij (ha_i.symm.trans ha_j))
                  | (exfalso; exact hij (hb_i.symm.trans hb_j))
                  | (simp [ha_i, ha_j, hb_i, hb_j, hij, hij.symm, Ne.symm, eq_comm])

lemma givensMat_orth {n : ℕ} {i j : Fin n} (hij : i ≠ j) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    (givensMat n i j c s).transpose * (givensMat n i j c s) = 1 := by
  rw [givensMat_transpose hij]
  apply Matrix.ext_of_mulVec_single
  intro b
  set e : Fin n → ℝ := Pi.single b 1
  funext a
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  rw [givensMat_mulVec hij c (-s), givensMat_mulVec hij c s,
    givensMat_mulVec hij c s, givensMat_mulVec hij c s]
  by_cases hai : a = i
  · subst hai
    simp only [↓reduceIte, hij.symm]
    have : c * (c * e a - s * e j) - -s * (s * e a + c * e j) = (c ^ 2 + s ^ 2) * e a := by ring
    rw [this, hcs, one_mul]
  · rw [ite_eq_right hai]
    by_cases haj : a = j
    · subst haj
      simp only [↓reduceIte, hij.symm]
      have : -s * (c * e i - s * e a) + c * (s * e i + c * e a) = (c ^ 2 + s ^ 2) * e a := by ring
      rw [this, hcs, one_mul]
    · simp [hai, haj]

/-- Subgroup of `O(n)` generated by Givens rotations and coordinate sign flips. -/
inductive IsGivensGen {n : ℕ} : Matrix (Fin n) (Fin n) ℝ → Prop
  | one : IsGivensGen 1
  | flip (i : Fin n) : IsGivensGen (coordFlipMat n i)
  | givens (i j : Fin n) (hij : i ≠ j) (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
      IsGivensGen (givensMat n i j c s)
  | mul {A B : Matrix (Fin n) (Fin n) ℝ} : IsGivensGen A → IsGivensGen B → IsGivensGen (A * B)

lemma IsGivensGen.orth {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : IsGivensGen G) :
    G.transpose * G = 1 := by
  induction hG with
  | one => simp
  | flip i => exact coordFlipMat_orth i
  | givens i j hij c s hcs => exact givensMat_orth hij hcs
  | @mul A B _ _ ihA ihB =>
    rw [Matrix.transpose_mul]
    calc B.transpose * A.transpose * (A * B)
        = B.transpose * ((A.transpose * A) * B) := by simp [Matrix.mul_assoc]
      _ = B.transpose * B := by rw [ihA, Matrix.one_mul]
      _ = 1 := ihB


end SolveAll.LinearSubspaceFiniteSampleFWERPower

end

end Papers.subspace_detection_fwer
