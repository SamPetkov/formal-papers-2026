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

public import Papers.subspace_detection_fwer.Part13

/-!
# Finite-Sample Error-Rate Control, Exact Support Recovery, and Sharpness Obstructions under the
Linear Subspace Model (Main Theorems)

Part 14 of 14 of the Lean 4 formalization of Hexagon `2612.01056v1`.
-/

namespace Papers.subspace_detection_fwer

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology Matrix
open Filter Set Function
namespace SolveAll.LinearSubspaceFiniteSampleFWERPower

attribute [local irreducible] unif01 shiftMeasure cantorProb expReal logReal
attribute [local irreducible] leb1 leb1Int leb2Int
attribute [local irreducible] stdNormalProb gaussZ

lemma witnessU10_singleShiftIncoherence : singleShiftIncoherence witnessU10 = 9 / 10 := by
  unfold singleShiftIncoherence
  rw [dite_eq_left ⟨1, by decide⟩]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun s hs => ?_
    have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
    have hs10 : s < 10 := (Finset.mem_Ico.mp hs).2
    rw [opNorm_fin1, witnessU10_shift_entry s (by omega), abs_of_nonneg (by positivity)]
    have hle : ((10 - s : ℕ) : ℝ) ≤ 9 := by exact_mod_cast (by omega : 10 - s ≤ 9)
    linarith
  · have hmem : (1 : ℕ) ∈ Finset.Ico 1 10 := by decide
    have hge :=
      Finset.le_sup' (fun s => opNorm (witnessU10.transpose * shiftMatrix 10 s * witnessU10)) hmem
    rw [opNorm_fin1, witnessU10_shift_entry 1 (by omega)] at hge
    simpa [abs_of_pos] using hge

/-- Concrete `d = 10, r = 1, n = 29, K = 1, σ = 1, α = 1/20` witness model for Theorem 3(a)(2). -/
noncomputable def witnessModel005 : LinearSubspaceModel 29 10 1 1 where
  hr := le_rfl
  hrd := by omega
  hdn := by omega
  σ := 1
  hσ := zero_lt_one
  α := 1 / 20
  hα0 := by norm_num
  hα1 := by norm_num
  U := witnessU10
  hU := witnessU10_orthonormal
  sMin := 19
  hs_min := by omega
  τ := fun _ => ⟨0, by omega⟩
  hsep := fun j l hne => absurd (Subsingleton.elim j l) hne
  a := fun _ _ => 20 * Real.sqrt 12 / 19
  μMin := 20 * Real.sqrt 12 / 19
  hμ_min := by positivity
  ha := fun _ => by
    unfold l2Norm l2NormSq
    rw [Fin.sum_univ_one, Real.sqrt_sq (by positivity)]
  hγ := by
    have htwo : twoShiftSet 10 19 = ∅ := by
      ext p; simp only [twoShiftSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico,
        Finset.notMem_empty, iff_false]; omega
    unfold shiftIncoherence
    rw [witnessU10_singleShiftIncoherence, htwo]; simp; norm_num

/-- Theorem 3(a)(2): Concrete pure-rational witness at `α = 1/20 = 0.05` (`d = 10, r = 1, n = 29,
K = 1, σ = 1`)
showing `bonferroniFWER witnessModel005 mode > 1 / 20 = witnessModel005.α` for BOTH Mode A and
Mode B,
proving exact zero-slack Bonferroni FWER control (`δ_n = 0`) is impossible whenever `γ₁(U) > 0`. -/
theorem bonferroni_fwer_strict_exceedance_alpha_005 (mode : CalibrationMode) :
    witnessModel005.α < bonferroniFWER witnessModel005 mode := by
  set M := witnessModel005
  have hMn2 : blockCount 29 10 = 2 := by unfold blockCount; norm_num
  have hq0 : 0 < M.α / (blockCount 29 10 : ℝ) := by rw [hMn2]; change 0 < (1 / 20 : ℝ) / 2; norm_num
  have hq1 : M.α / (blockCount 29 10 : ℝ) ≤ 1 := by rw [hMn2]; change (1 / 20 : ℝ) / 2 ≤ 1; norm_num
  have hq_val : M.α / (blockCount 29 10 : ℝ) = 1 / 40 := by
    rw [hMn2]; change (1 / 20 : ℝ) / 2 = 1 / 40; norm_num
  set uB := nullThreshold mode M.U M.hU M.hr M.hd M.hσ hq0 hq1
  -- Step 1: Because `r = 1`, Mode A and Mode B coincide identically, so `uB < 12`
  have hmode_eq : ∀ u : ℝ,
    nullPValue mode M.U M.hr M.hd M.σ u = nullPValue .coordMax M.U M.hr M.hd M.σ u := by
    intro u; cases mode
    · unfold nullPValue blockMaxScore blockScoreA blockScoreB
      have hsc : ∀ z : Fin (2 * 10 - 1) → ℝ, ∀ t : Fin 10,
          l2NormSq (blockProj M.U M.hd t z) =
            ((1 : ℕ) : ℝ) *
              Finset.univ.sup' ⟨⟨0, M.hr⟩, Finset.mem_univ _⟩ (fun l : Fin 1 =>
              (blockProj M.U M.hd t z l) ^ 2) := by
        intro z t
        rw [Nat.cast_one, one_mul, l2NormSq, Fin.sum_univ_one]
        refine le_antisymm
          (Finset.le_sup' (fun l : Fin 1 => (blockProj M.U M.hd t z l) ^ 2) (Finset.mem_univ _))
          (Finset.sup'_le _ _ fun l _ => by have hl : l = 0 := Fin.ext (by omega); rw [hl])
      simp_rw [hsc]
    · rfl
  have huB_lt12 : uB < 12 := by
    have hp12 : nullPValue mode M.U M.hr M.hd M.σ 12 < 1 / 40 := by
      rw [hmode_eq]
      have hB := nullPValue_modeB_le M.U M.hU M.hr M.hd M.hσ (u := 12) (by norm_num)
      have hexp6 : (400 : ℝ) < expReal 6 := by
        have he1 := expReal_one_gt_163_div_60
        have hpow : ((163 : ℝ) / 60) ^ 6 < (expReal 1) ^ 6 := pow_lt_pow_left₀ he1 (by
          norm_num) (by norm_num)
        have he6 : (expReal 1) ^ 6 = expReal 6 := by
          have hnp : ∀ (m : ℕ) (a : ℝ), (expReal a) ^ m = expReal ((m : ℝ) * a) := by
            intro m a; induction m with
            | zero => simp [expReal_zero]
            | succ m ih => rw [pow_succ, ih, ← expReal_add]; congr 1; push_cast; ring
          rw [hnp]; norm_num
        rw [he6] at hpow
        have hrat : (400 : ℝ) < ((163 : ℝ) / 60) ^ 6 := by norm_num
        linarith
      have hprod : expReal (-6) * expReal 6 = 1 := by
        rw [← expReal_add, neg_add_cancel, expReal_zero]
      have hexp_neg6 : expReal (-6) < 1 / 400 := by nlinarith [expReal_pos (-6)]
      have hσ1 : M.σ = 1 := rfl
      rw [hσ1] at hB ⊢
      have hsimp : -((12 : ℝ)) / (2 * ((1 : ℕ) : ℝ) * (1 : ℝ) ^ 2) = -6 := by norm_num
      rw [hsimp] at hB
      push_cast at hB
      linarith
    have hu_le : uB ≤ 12 :=
      (nullThreshold_le_iff mode M.U M.hU M.hr M.hd M.hσ hq0 hq1 (by norm_num)).mpr (by
        linarith [hq_val])
    refine lt_of_le_of_ne hu_le fun heq => ?_
    have hp_eq : nullPValue mode M.U M.hr M.hd M.σ 12 = 1 / 40 := by
      rw [← heq, nullPValue_nullThreshold, hq_val]
    linarith
  -- Step 2: Orthonormal `29 × 2` frame `Q = [qP, qM]` for `(g₁ + g₀)/√(19/5)` and `(g₁ -
  -- g₀)/√(1/5)`
  let v₀ : Fin 29 → ℝ := fun i => if i.val < 10 then 1 / Real.sqrt 10 else 0
  let v₁ : Fin 29 → ℝ := fun i => if 1 ≤ i.val ∧ i.val < 11 then 1 / Real.sqrt 10 else 0
  have hs10_pos : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  have hs10_sq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hv00 : dotProduct v₀ v₀ = 1 := by
    unfold dotProduct
    have h0 : ∑ i : Fin 29, v₀ i * v₀ i = ∑ i ∈ Finset.univ.filter (fun i : Fin 29 => i.val < 10),
      (1 / Real.sqrt 10) ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 29 => i.val < 10)]
      have ht : ∑ i ∈ Finset.univ.filter (fun i : Fin 29 => ¬ i.val < 10), v₀ i * v₀ i = 0 :=
        Finset.sum_eq_zero fun i hi =>
          by dsimp only [v₀]; rw [ite_eq_right (Finset.mem_filter.mp hi).2, mul_zero]
      rw [ht, add_zero]
      exact Finset.sum_congr rfl fun i hi =>
        by dsimp only [v₀]; rw [ite_eq_left (Finset.mem_filter.mp hi).2, sq]
    have hc : (Finset.univ.filter (fun i : Fin 29 => i.val < 10)).card = 10 := by decide
    rw [h0, Finset.sum_const, hc, nsmul_eq_mul, div_pow, one_pow, hs10_sq]; norm_num
  have hv11 : dotProduct v₁ v₁ = 1 := by
    unfold dotProduct
    have h0 : ∑ i : Fin 29,
      v₁ i * v₁ i = ∑ i ∈ Finset.univ.filter (fun i : Fin 29 => 1 ≤ i.val ∧ i.val < 11),
      (1 / Real.sqrt 10) ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 29 =>
        1 ≤ i.val ∧ i.val < 11)]
      have ht : ∑ i ∈ Finset.univ.filter (fun i : Fin 29 => ¬ (1 ≤ i.val ∧ i.val < 11)),
        v₁ i * v₁ i = 0 :=
        Finset.sum_eq_zero fun i hi =>
          by dsimp only [v₁]; rw [ite_eq_right (Finset.mem_filter.mp hi).2, mul_zero]
      rw [ht, add_zero]
      exact Finset.sum_congr rfl fun i hi =>
        by dsimp only [v₁]; rw [ite_eq_left (Finset.mem_filter.mp hi).2, sq]
    have hc : (Finset.univ.filter (fun i : Fin 29 => 1 ≤ i.val ∧ i.val < 11)).card = 10 := by decide
    rw [h0, Finset.sum_const, hc, nsmul_eq_mul, div_pow, one_pow, hs10_sq]; norm_num
  have hv01 : dotProduct v₀ v₁ = 9 / 10 := by
    unfold dotProduct
    have h0 : ∑ i : Fin 29,
      v₀ i * v₁ i = ∑ i ∈ Finset.univ.filter (fun i : Fin 29 => 1 ≤ i.val ∧ i.val < 10),
      (1 / Real.sqrt 10) ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 29 =>
        1 ≤ i.val ∧ i.val < 10)]
      have ht : ∑ i ∈ Finset.univ.filter (fun i : Fin 29 => ¬ (1 ≤ i.val ∧ i.val < 10)),
        v₀ i * v₁ i = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hnot := (Finset.mem_filter.mp hi).2
          dsimp only [v₀, v₁]; split_ifs <;> first | omega | ring
      rw [ht, add_zero]
      exact Finset.sum_congr rfl fun i hi => by
        have hm := (Finset.mem_filter.mp hi).2
        dsimp only [v₀, v₁]; rw [ite_eq_left hm.2, ite_eq_left ⟨hm.1, by omega⟩, sq]
    have hc : (Finset.univ.filter (fun i : Fin 29 => 1 ≤ i.val ∧ i.val < 10)).card = 9 := by decide
    rw [h0, Finset.sum_const, hc, nsmul_eq_mul, div_pow, one_pow, hs10_sq]; norm_num
  set cP : ℝ := Real.sqrt (19 / 5)
  set cM : ℝ := Real.sqrt (1 / 5)
  have hcP_pos : 0 < cP := Real.sqrt_pos.mpr (by norm_num)
  have hcM_pos : 0 < cM := Real.sqrt_pos.mpr (by norm_num)
  have hcP_sq : cP ^ 2 = 19 / 5 := Real.sq_sqrt (by norm_num)
  have hcM_sq : cM ^ 2 = 1 / 5 := Real.sq_sqrt (by norm_num)
  let Q : Matrix (Fin 29) (Fin 2) ℝ := fun i j =>
    if j = 0 then (v₁ i + v₀ i) / cP else (v₁ i - v₀ i) / cM
  have hQ : Q.transpose * Q = 1 := by
    ext j l
    have h0eq : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
    have h1ne : (⟨1, by omega⟩ : Fin 2) ≠ 0 := by decide
    fin_cases j <;> fin_cases l
    · rw [Matrix.mul_apply]; simp_rw [Matrix.transpose_apply]
      simp only [Matrix.one_apply_eq, Q, h0eq, ↓reduceIte]
      have hrew : ∑ i : Fin 29, (v₁ i + v₀ i) / cP * ((v₁ i + v₀ i) / cP) =
          (dotProduct v₁ v₁ + 2 * dotProduct v₀ v₁ + dotProduct v₀ v₀) * (cP ^ 2)⁻¹ := by
        unfold dotProduct
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by field_simp [ne_of_gt hcP_pos]; ring
      rw [hrew, hv11, hv01, hv00, hcP_sq]; norm_num
    · rw [Matrix.mul_apply]; simp_rw [Matrix.transpose_apply]
      simp only [Matrix.one_apply, Q, h0eq, ↓reduceIte, Fin.mk_one, Fin.isValue, Fin.reduceEq]
      have hrew : ∑ i : Fin 29, (v₁ i + v₀ i) / cP * ((v₁ i - v₀ i) / cM) =
          (dotProduct v₁ v₁ - dotProduct v₀ v₀) * (cP * cM)⁻¹ := by
        unfold dotProduct
        rw [← Finset.sum_sub_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ =>
          by field_simp [ne_of_gt hcP_pos, ne_of_gt hcM_pos]; ring
      rw [hrew, hv11, hv00]; norm_num
    · rw [Matrix.mul_apply]; simp_rw [Matrix.transpose_apply]
      simp only [Matrix.one_apply, Q, h0eq, ↓reduceIte, Fin.mk_one, Fin.isValue, Fin.reduceEq]
      have hrew : ∑ i : Fin 29, (v₁ i - v₀ i) / cM * ((v₁ i + v₀ i) / cP) =
          (dotProduct v₁ v₁ - dotProduct v₀ v₀) * (cP * cM)⁻¹ := by
        unfold dotProduct
        rw [← Finset.sum_sub_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ =>
          by field_simp [ne_of_gt hcP_pos, ne_of_gt hcM_pos]; ring
      rw [hrew, hv11, hv00]; norm_num
    · rw [Matrix.mul_apply]; simp_rw [Matrix.transpose_apply]
      simp only [Matrix.one_apply_eq, Q, h1ne, ↓reduceIte]
      have hrew : ∑ i : Fin 29, (v₁ i - v₀ i) / cM * ((v₁ i - v₀ i) / cM) =
          (dotProduct v₁ v₁ - 2 * dotProduct v₀ v₁ + dotProduct v₀ v₀) * (cM ^ 2)⁻¹ := by
        unfold dotProduct
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by field_simp [ne_of_gt hcM_pos]; ring
      rw [hrew, hv11, hv01, hv00, hcM_sq]; norm_num
  -- Step 3: Event `E_wit = {ε | 0 ≤ (Qᵀ ε)_0 ∧ 5/6 ≤ (Qᵀ ε)_1}` implies `V_Bon ≥ 1`
  set E_wit : Set (Fin 29 → ℝ) := (fun ε => Q.transpose.mulVec ε) ⁻¹'
    Set.univ.pi (fun j : Fin 2 => if j = 0 then Set.Ici (0 : ℝ) else Set.Ici (5 / 6 : ℝ))
  have hm_wit : MeasurableSet E_wit := measurable_mulVec Q.transpose
    (MeasurableSet.univ_pi fun j =>
      by
        split_ifs
        · exact measurableSet_Ici_real 0
        · exact measurableSet_Ici_real (5 / 6))
  have hsub_fwer :
    E_wit ⊆ {ε : Fin 29 → ℝ | 1 ≤ detV M (bonferroniDetect M mode (observedSignal M ε))} := by
    intro ε hε
    have huP : 0 ≤ (Q.transpose.mulVec ε) 0 := by simpa using hε 0 (Set.mem_univ _)
    have huM : (5 / 6 : ℝ) ≤ (Q.transpose.mulVec ε) 1 := by simpa using hε 1 (Set.mem_univ _)
    set μ : ℝ := 20 * Real.sqrt 12 / 19
    have hclean : cleanSignal M = fun i => μ * v₀ i := by
      ext i
      simp only [cleanSignal, Fin.sum_univ_one, windowInsert, M, witnessModel005, witnessU10,
        Matrix.mulVec, dotProduct, Fin.sum_univ_one, v₀]
      dsimp only [μ]
      by_cases hi : i.val < 10
      · rw [dite_eq_left ⟨Nat.zero_le _, by omega⟩, ite_eq_left hi]; ring
      · rw [dite_eq_right (by omega), ite_eq_right hi, mul_zero]
    have hz0 : projectedVec M.U M.hdn ⟨0, by omega⟩ (observedSignal M ε) 0 = μ + dotProduct v₀ ε :=
      by
      unfold projectedVec windowExtract observedSignal
      rw [hclean]
      have hsplit : ∑ k : Fin 10,
        (1 / Real.sqrt 10) * (μ * v₀ ⟨0 + k.val, by omega⟩ + ε ⟨0 + k.val, by omega⟩) =
          μ * dotProduct v₀ v₀ + dotProduct v₀ ε := by
        have hr1 : dotProduct v₀ v₀ = ∑ k : Fin 10, (1 / Real.sqrt 10) * v₀ ⟨0 + k.val, by omega⟩ :=
          by
          unfold dotProduct
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 29 => i.val < 10)]
          have ht : ∑ i ∈ Finset.univ.filter (fun i : Fin 29 => ¬ i.val < 10), v₀ i * v₀ i = 0 :=
            Finset.sum_eq_zero fun i hi =>
              by dsimp only [v₀]; rw [ite_eq_right (Finset.mem_filter.mp hi).2, mul_zero]
          rw [ht, add_zero]
          symm
          refine Finset.sum_bij (fun (k : Fin 10) _ => (⟨k.val, by omega⟩ : Fin 29)) ?_ ?_ ?_ ?_
          · intro k _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · intro k₁ _ k₂ _ h; exact Fin.ext (congrArg (Fin.val (n := 29)) h)
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact ⟨⟨i.val, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro k _; dsimp only [v₀]; simp [k.isLt]
        have hr2 : dotProduct v₀ ε = ∑ k : Fin 10, (1 / Real.sqrt 10) * ε ⟨0 + k.val, by omega⟩ :=
          by
          unfold dotProduct
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 29 => i.val < 10)]
          have ht : ∑ i ∈ Finset.univ.filter (fun i : Fin 29 => ¬ i.val < 10), v₀ i * ε i = 0 :=
            Finset.sum_eq_zero fun i hi =>
              by dsimp only [v₀]; rw [ite_eq_right (Finset.mem_filter.mp hi).2, zero_mul]
          rw [ht, add_zero]
          symm
          refine Finset.sum_bij (fun (k : Fin 10) _ => (⟨k.val, by omega⟩ : Fin 29)) ?_ ?_ ?_ ?_
          · intro k _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · intro k₁ _ k₂ _ h; exact Fin.ext (congrArg (Fin.val (n := 29)) h)
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact ⟨⟨i.val, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro k _; dsimp only [v₀]; simp [k.isLt]
        rw [hr1, hr2, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hv00, mul_one] at hsplit
      simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, witnessModel005,
        witnessU10, Pi.add_apply] using hsplit
    have hz1 : projectedVec M.U M.hdn ⟨1, by omega⟩ (observedSignal M ε) 0 =
      (9 / 10 : ℝ) * μ + dotProduct v₁ ε := by
      unfold projectedVec windowExtract observedSignal
      rw [hclean]
      have hsplit : ∑ k : Fin 10,
        (1 / Real.sqrt 10) * (μ * v₀ ⟨1 + k.val, by omega⟩ + ε ⟨1 + k.val, by omega⟩) =
          μ * dotProduct v₀ v₁ + dotProduct v₁ ε := by
        have hr1 : dotProduct v₀ v₁ = ∑ k : Fin 10, (1 / Real.sqrt 10) * v₀ ⟨1 + k.val, by omega⟩ :=
          by
          unfold dotProduct
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 29 =>
            1 ≤ i.val ∧ i.val < 11)]
          have ht : ∑ i ∈ Finset.univ.filter (fun i : Fin 29 => ¬ (1 ≤ i.val ∧ i.val < 11)),
            v₀ i * v₁ i = 0 :=
            Finset.sum_eq_zero fun i hi =>
              by dsimp only [v₁]; rw [ite_eq_right (Finset.mem_filter.mp hi).2, mul_zero]
          rw [ht, add_zero]
          symm
          refine Finset.sum_bij (fun (k : Fin 10) _ => (⟨1 + k.val, by omega⟩ : Fin 29)) ?_ ?_ ?_ ?_
          · intro k _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · intro k₁ _ k₂ _ h; exact Fin.ext (by
              have := congrArg (Fin.val (n := 29)) h; dsimp at this; omega)
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact ⟨⟨i.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
          · intro k _; dsimp only [v₁]; rw [ite_eq_left ⟨by omega, by omega⟩, mul_comm]
        have hr2 : dotProduct v₁ ε = ∑ k : Fin 10, (1 / Real.sqrt 10) * ε ⟨1 + k.val, by omega⟩ :=
          by
          unfold dotProduct
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 29 =>
            1 ≤ i.val ∧ i.val < 11)]
          have ht : ∑ i ∈ Finset.univ.filter (fun i : Fin 29 => ¬ (1 ≤ i.val ∧ i.val < 11)),
            v₁ i * ε i = 0 :=
            Finset.sum_eq_zero fun i hi =>
              by dsimp only [v₁]; rw [ite_eq_right (Finset.mem_filter.mp hi).2, zero_mul]
          rw [ht, add_zero]
          symm
          refine Finset.sum_bij (fun (k : Fin 10) _ => (⟨1 + k.val, by omega⟩ : Fin 29)) ?_ ?_ ?_ ?_
          · intro k _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · intro k₁ _ k₂ _ h; exact Fin.ext (by
              have := congrArg (Fin.val (n := 29)) h; dsimp at this; omega)
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact ⟨⟨i.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
          · intro k _; dsimp only [v₁]; rw [ite_eq_left ⟨by omega, by omega⟩]
        rw [hr1, hr2, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      have h1 : μ * dotProduct v₀ v₁ + dotProduct v₁ ε = (9 / 10 : ℝ) * μ + dotProduct v₁ ε := by
        rw [hv01]; ring
      rw [h1] at hsplit
      simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, witnessModel005,
        witnessU10, Pi.add_apply] using hsplit
    have hQ0 : (Q.transpose.mulVec ε) 0 = (dotProduct v₁ ε + dotProduct v₀ ε) / cP := by
      simp only [Matrix.mulVec, dotProduct]; simp_rw [Matrix.transpose_apply]
      simp only [Q, ↓reduceIte]
      rw [div_eq_mul_inv, ← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hQ1 : (Q.transpose.mulVec ε) 1 = (dotProduct v₁ ε - dotProduct v₀ ε) / cM := by
      have h1ne0 : (1 : Fin 2) ≠ 0 := by decide
      simp only [Matrix.mulVec, dotProduct]; simp_rw [Matrix.transpose_apply]
      simp only [Q, h1ne0, ↓reduceIte]
      rw [div_eq_mul_inv, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    set y₀ : ℝ := projectedVec M.U M.hdn ⟨0, by omega⟩ (observedSignal M ε) 0
    set y₁ : ℝ := projectedVec M.U M.hdn ⟨1, by omega⟩ (observedSignal M ε) 0
    have hy_sum : 2 * Real.sqrt 12 ≤ y₁ + y₀ := by
      have hdot : 0 ≤ dotProduct v₁ ε + dotProduct v₀ ε := by
        rw [hQ0] at huP;
          exact (div_nonneg_iff.mp huP).resolve_right (fun h => not_lt_of_ge h.2 hcP_pos) |>.1
      have : y₁ + y₀ = 2 * Real.sqrt 12 + (dotProduct v₁ ε + dotProduct v₀ ε) := by
        rw [hz0, hz1]; dsimp only [μ]; ring
      linarith
    have hy_diff : 0 < y₁ - y₀ := by
      have hdot : (5 / 6 : ℝ) * cM ≤ dotProduct v₁ ε - dotProduct v₀ ε := by
        rw [hQ1] at huM; exact (le_div_iff₀ hcM_pos).mp huM
      have hcmp : (1 / 10 : ℝ) * μ < (5 / 6 : ℝ) * cM := by
        have hlhs_nn : 0 ≤ (1 / 10 : ℝ) * μ := by dsimp only [μ]; positivity
        have hrhs_nn : 0 ≤ (5 / 6 : ℝ) * cM := by positivity
        have hsq : ((1 / 10 : ℝ) * μ) ^ 2 < ((5 / 6 : ℝ) * cM) ^ 2 := by
          have hrhs_sq : ((5 / 6 : ℝ) * cM) ^ 2 = (5 / 6 : ℝ) ^ 2 * cM ^ 2 := mul_pow _ _ 2
          rw [hrhs_sq, hcM_sq]
          dsimp only [μ]
          have h12 : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
          have h1 : (1 / 10 * (20 * Real.sqrt 12 / 19)) ^ 2 = 4 * Real.sqrt 12 ^ 2 / 361 := by ring
          rw [h1, h12]; norm_num
        nlinarith
      have : y₁ - y₀ = -((1 / 10 : ℝ) * μ) + (dotProduct v₁ ε - dotProduct v₀ ε) := by
        rw [hz0, hz1]; ring
      linarith
    have hs1_gt_s0 : scoreMap M.U M.hdn (observedSignal M ε) ⟨0, by omega⟩ <
        scoreMap M.U M.hdn (observedSignal M ε) ⟨1, by omega⟩ := by
      unfold scoreMap l2NormSq; simp only [Fin.sum_univ_one]
      have hpos_sum : 0 < y₁ + y₀ := lt_of_lt_of_le (by positivity) hy_sum
      nlinarith
    have hs1_gt_uB : uB < scoreMap M.U M.hdn (observedSignal M ε) ⟨1, by omega⟩ := by
      unfold scoreMap l2NormSq; simp only [Fin.sum_univ_one]
      have hy1_gt : Real.sqrt 12 < y₁ := by linarith
      have hsq12 : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
      have h12_lt : 12 < y₁ ^ 2 := by nlinarith [Real.sqrt_nonneg 12]
      linarith
    -- First greedy peak `t₁` satisfies `t₁ ≠ 0` and `uB ≤ scoreMap t₁`, hence `t₁ ∈ detV`
    set s := scoreMap M.U M.hdn (observedSignal M ε)
    have hAne : (Finset.univ : Finset (Fin (29 - 10 + 1))).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    set t₁ := argmaxFin s Finset.univ hAne
    have ht₁_mem_L : t₁ ∈ (greedyPeaksList 10 M.hd s).toFinset := by
      rw [List.mem_toFinset]; unfold greedyPeaksList
      rw [greedyPeaksAux, dite_eq_left hAne]; exact List.mem_cons_self
    have ht₁_ge : s ⟨1, by omega⟩ ≤ s t₁ := argmaxFin_ge s Finset.univ hAne (Finset.mem_univ _)
    have ht₁_ne0 : t₁ ∉ trueSet M := by
      intro ht
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp ht
      have hj0 : M.τ j = ⟨0, by omega⟩ := rfl
      rw [hj0] at hj; rw [← hj] at ht₁_ge; linarith
    have ht₁_det : t₁ ∈ bonferroniDetect M mode (observedSignal M ε) := by
      rw [bonferroniDetect_eq_filter_ge M mode (observedSignal M ε)]
      exact Finset.mem_filter.mpr ⟨ht₁_mem_L, le_of_lt (lt_of_lt_of_le hs1_gt_uB ht₁_ge)⟩
    have ht₁_v : t₁ ∈ bonferroniDetect M mode (observedSignal M ε) \ trueSet M :=
      Finset.mem_sdiff.mpr ⟨ht₁_det, ht₁_ne0⟩
    exact Finset.one_le_card.mpr ⟨t₁, ht₁_v⟩
  -- Step 4: Evaluate `P(E_wit) = (1/2) * P(Z ≥ 5/6) > 1/20 = M.α`
  have hPwit : ENNReal.ofReal (1 / 20) < noiseProb 29 1 E_wit := by
    rw [noiseProb_orthonormal_proj 1 Q hQ
      (MeasurableSet.univ_pi fun j =>
        by
        split_ifs
        · exact measurableSet_Ici_real 0
        · exact measurableSet_Ici_real (5 / 6)),
      noiseProb,
        finPiProb_univ_pi _ _ (fun j =>
        by
        split_ifs
        · exact measurableSet_Ici_real 0
        · exact measurableSet_Ici_real (5 / 6)),
      Fin.prod_univ_two]
    simp only [↓reduceIte, Fin.one_eq_zero_iff]
    have hn1 : ∀ E : Set ℝ, normalProb 1 E = stdNormalProb E := fun E => by
      change stdNormalProb ((fun z => 1 * z) ⁻¹' E) = stdNormalProb E; simp
    rw [hn1, hn1, stdNormalProb_Ici_zero]
    have hhalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    rw [hhalf]
    have hmul : ENNReal.ofReal (1 / 10) * ENNReal.ofReal (1 / 2) <
        stdNormalProb (Set.Ici (5 / 6 : ℝ)) * ENNReal.ofReal (1 / 2) :=
      ENNReal.mul_lt_mul_left (by simp) ENNReal.ofReal_ne_top stdNormalProb_Ici_5_div_6_gt_one_tenth
    rw [mul_comm (ENNReal.ofReal (1 / 10)), mul_comm (stdNormalProb _), ← ENNReal.ofReal_mul (by
      norm_num)] at hmul
    rwa [show (1 / 2 : ℝ) * (1 / 10) = 1 / 20 by norm_num] at hmul
  have hm_fwer :
    MeasurableSet {ε : Fin 29 → ℝ | 1 ≤ detV M (bonferroniDetect M mode (observedSignal M ε))} :=
    measurableSet_of_finset_detector_pred (measurableSet_bonferroniDetect_eq M mode) (fun D =>
      1 ≤ detV M D)
  have hlt_e : ENNReal.ofReal (1 / 20) <
      noiseProb 29 1 {ε : Fin 29 → ℝ | 1 ≤ detV M (bonferroniDetect M mode (observedSignal M ε))} :=
    lt_of_lt_of_le hPwit ((noiseProb 29 1).mono hm_wit hm_fwer hsub_fwer)
  have hnt :
    noiseProb 29 1 {ε : Fin 29 → ℝ | 1 ≤ detV M (bonferroniDetect M mode (observedSignal M ε))} ≠
    ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((noiseProb 29 1).le_one hm_fwer)
  unfold bonferroniFWER
  change (1 / 20 : ℝ) <
    (noiseProb 29 1 {ε : Fin 29 →
    ℝ | 1 ≤ detV M (bonferroniDetect M mode (observedSignal M ε))}).toReal
  have htr := ENNReal.toReal_strict_mono hnt hlt_e
  rwa [ENNReal.toReal_ofReal (by norm_num)] at htr

end SolveAll.LinearSubspaceFiniteSampleFWERPower

namespace SolveAll

open LinearSubspaceFiniteSampleFWERPower

/-- Main target theorem (`SolveAll.LinearSubspaceFiniteSampleFWERPower`):
Explicit finite-sample Bonferroni FWER (with exact zero slack when `K = 0` or `γ₁(U) = 0`)
and simultaneous exact support-recovery power, together with explicit finite-sample
Benjamini–Hochberg simultaneous exact support-recovery power, FDR, and mFDR control for `1 ≤ K`,
for both calibration modes (Mode A exact score block-max and Mode B coordinate-max surrogate). -/
theorem LinearSubspaceFiniteSampleFWERPower
    {n d r K : ℕ} (M : LinearSubspaceModel n d r K) (mode : CalibrationMode) :
    (bonferroniFWER M mode ≤ M.α + deltaFWER M) ∧
    ((K = 0 ∨ singleShiftIncoherence M.U = 0) → bonferroniFWER M mode ≤ M.α) ∧
    (1 - betaBon M mode ≤ bonferroniPower M mode) ∧
    (∀ (hK : 1 ≤ K) (ε : ℝ), 0 < ε →
      (1 - betaBH M mode hK ≤ bhPower M mode) ∧
      (bhFDR M mode ≤ bhFDRUpperBound M mode hK ε) ∧
      (bhMFDR M mode ≤ bhMFDRUpperBound M mode hK ε)) :=
  ⟨bonferroni_fwer_le M mode,
   bonferroni_fwer_exact_zero_slack M mode,
   bonferroni_power_ge M mode,
   fun hK _ hε => ⟨bh_power_ge M mode hK, bh_fdr_le M mode hK hε, bh_mfdr_le M mode hK hε⟩⟩

/-- Companion sharpness bundle (Theorem 3): certifies impossibility of zero-slack Bonferroni FWER
(`α = 0.05` concrete witness), impossibility of zero-slack BH mFDR (exact `(α + α²)/(1 + α²) > α`
at `d = 1, r = 1, K = 0, n = 2` for all `α ∈ (0, 1)`), universal subspace dimension obstruction
(`2r ≥ d + 2 → γ₁(U) = 1`), and the two-object bridge obstruction (`γ₁ = 1/2 < 1`, `γ(U, 2) = 1`).
-/
theorem LinearSubspaceSharpnessObstructions :
    (∀ mode : CalibrationMode, witnessModel005.α < bonferroniFWER witnessModel005 mode) ∧
    (∀ (σ α : ℝ) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α < 1) (mode : CalibrationMode),
      let M := counterexampleModelK0 σ α hσ hα0 hα1
      bhMFDR M mode = (α + α ^ 2) / (1 + α ^ 2) ∧ α < bhMFDR M mode) ∧
    (∀ {d r : ℕ} (_hr : 1 ≤ r) (_hrd : r ≤ d) (_hdim : d + 2 ≤ 2 * r)
      (U : Matrix (Fin d) (Fin r) ℝ) (_hU : U.transpose * U = 1),
      singleShiftIncoherence U = 1) ∧
    (∀ {σ μ u : ℝ} (_hσ : 0 < σ) (_hμ : 0 < μ) (_hu : u ≤ (μ / 2) ^ 2),
      let x : Fin 4 → ℝ := fun _ => μ / Real.sqrt 2
      singleShiftIncoherence bridgeU = 1 / 2 ∧
      shiftIncoherence bridgeU 2 = 1 ∧
      ENNReal.ofReal (1 / 4 - 4 * expReal (-μ ^ 2 / (16 * σ ^ 2))) ≤
        noiseProb 4 σ {ε : Fin 4 → ℝ |
          greedyPeaksList 2 (by omega) (scoreMap bridgeU (by omega) (x + ε)) = [⟨1, by omega⟩] ∧
          u ≤ scoreMap bridgeU (by omega) (x + ε) ⟨1, by omega⟩}) :=
  ⟨bonferroni_fwer_strict_exceedance_alpha_005,
   bh_mfdr_exact_counterexample_K0,
   fun hr hrd hdim U hU => dim_obstruction_singleShiftIncoherence hr hrd hdim U hU,
   fun hσ hμ hu => two_object_bridge_obstruction hσ hμ hu⟩

end SolveAll

end

end Papers.subspace_detection_fwer
