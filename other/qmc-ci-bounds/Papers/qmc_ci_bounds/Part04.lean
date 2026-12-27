module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Impossibility of Finite-Sample Valid Randomized Quasi-Monte Carlo Confidence
Intervals from Replicate Means Without Integrand Bounds",
Hexagon 2612.01053v1 (30 November 2026), https://hexagonmath.org/2612.01053v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/qmc-ci-bounds-lean/tree/035607762c6c9f3eec9af3a4f07bebdf4cd79d29
-/

public import Papers.qmc_ci_bounds.Part03

/-!
# Impossibility of Finite-Sample Valid Randomized Quasi-Monte Carlo Confidence Intervals from
Replicate Means Without Integrand Bounds (Part 4)

Part 4 of 9 of the Lean 4 formalization of Hexagon `2612.01053v1`.
-/

namespace Papers.qmc_ci_bounds

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology Matrix
open Filter Set Function
namespace SolveAll.QMCConfidenceIntervalsNoEnvelope

/-- Exact measure of every dyadic half-open cell `[k / 2^n, (k + 1) / 2^n)` under `unif01`. -/
lemma unif01_Ico_dyadic (n k : ℕ) (hk : k < 2 ^ n) :
    unif01 (Set.Ico ((k : ℝ) / ((2 ^ n : ℕ) : ℝ)) (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))) =
      ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
  let cyl : Set ShiftSpace := ((Finset.range n : Finset ℕ) : Set ℕ).pi
    (fun ℓ => if h : ℓ < n then {msbBit n k ⟨ℓ, h⟩} else Set.univ)
  have hcyl_m : MeasurableSet cyl :=
    MeasurableSet.pi (Finset.range n).countable_toSet fun _ _ => MeasurableSet.of_discrete
  have hcyl_prob : shiftMeasure cyl = ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [shiftMeasure, cantorProb_pi]
    have hterm : ∀ ℓ ∈ Finset.range n,
        ProbMeas.uniformFintype (ZMod 2) (if h : ℓ < n then {msbBit n k ⟨ℓ, h⟩} else Set.univ) =
        (2 : ℝ≥0∞)⁻¹ := by
      intro ℓ hℓ
      rw [dite_eq_left (Finset.mem_range.mp hℓ)]
      exact uniformFintype_zmod2_singleton _
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range,
      Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]
  -- Compare `dyadicReal ⁻¹' Ico (k/2^n) ((k+1)/2^n)` with `cyl`: they differ only on `dyadicReal
  -- ⁻¹' {k/2^n, (k+1)/2^n}`!
  let A := dyadicReal ⁻¹' Set.Ico ((k : ℝ) / ((2 ^ n : ℕ) : ℝ)) (((k + 1 : ℕ) : ℝ) /
    ((2 ^ n : ℕ) : ℝ))
  let E := (dyadicReal ⁻¹' {((k : ℝ) / ((2 ^ n : ℕ) : ℝ))}) ∪
           (dyadicReal ⁻¹' {(((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))})
  have hAm : MeasurableSet A := measurable_dyadicReal (measurableSet_Ico_real _ _)
  have hEm : MeasurableSet E :=
    (measurable_dyadicReal (measurableSet_singleton_real _)).union
    (measurable_dyadicReal (measurableSet_singleton_real _))
  have hE0 : shiftMeasure E = 0 := by
    apply le_antisymm _ (zero_le)
    have hsub := shiftMeasure.biUnion_finset_le ({0, 1} : Finset ℕ)
      (fun i => if i = 0 then dyadicReal ⁻¹' {((k : ℝ) / ((2 ^ n : ℕ) : ℝ))}
                else dyadicReal ⁻¹' {(((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))})
      (fun i _ =>
        by split_ifs <;> exact measurable_dyadicReal (measurableSet_singleton_real _))
    have hu : (⋃ i ∈ ({0, 1} : Finset ℕ),
        if i = 0 then dyadicReal ⁻¹' {((k : ℝ) / ((2 ^ n : ℕ) : ℝ))}
        else dyadicReal ⁻¹' {(((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))}) = E := by
      ext x; simp [E]
    rw [hu] at hsub
    refine hsub.trans ?_
    have h0 := unif01_singleton ((k : ℝ) / ((2 ^ n : ℕ) : ℝ))
    have h1 := unif01_singleton (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))
    simp only [Finset.sum_insert, Finset.mem_singleton, zero_ne_one, not_false_eq_true,
      Finset.sum_singleton, ↓reduceIte, one_ne_zero]
    change unif01 _ + unif01 _ ≤ 0
    rw [h0, h1, add_zero]
  have hdiff1 : A ⊆ cyl ∪ E := by
    intro b hb
    by_cases hcylb : b ∈ cyl
    · exact Or.inl hcylb
    · right
      have hne : prefixNat n b ≠ k := by
        intro heq; apply hcylb
        intro ℓ hℓ
        have hlt := Finset.mem_range.mp hℓ
        dsimp only
        rw [dite_eq_left hlt, Set.mem_singleton_iff]
        exact (prefixNat_eq_iff n b hk).mp heq ⟨ℓ, hlt⟩
      have hdecomp : dyadicReal b = ((prefixNat n b : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) +
          ∑' j : ℕ, ((b (j + n)).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + n + 1) := by
        unfold dyadicReal
        rw [← (summable_dyadicTerm b).sum_add_tsum_nat_add n, prefixNat_sum_real]
      have htail_nn : 0 ≤ ∑' j : ℕ, ((b (j + n)).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + n + 1) :=
        tsum_nonneg fun _ => by positivity
      have htail_le : ∑' j : ℕ, ((b (j + n)).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + n + 1) ≤
          ((2 ^ n : ℕ) : ℝ)⁻¹ := by
        have hs1 := (summable_dyadicTerm b).comp_injective (add_left_injective n)
        have hs2 := summable_inv_two_pow_succ.comp_injective (add_right_injective n)
        calc ∑' j : ℕ, ((b (j + n)).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + n + 1)
            ≤ ∑' j : ℕ, ((2 : ℝ)⁻¹) ^ (n + j + 1) := by
              refine hs1.tsum_le_tsum (fun j => ?_) hs2
              have : j + n + 1 = n + j + 1 := by omega
              rw [this]
              calc ((b (j + n)).val : ℝ) * ((2 : ℝ)⁻¹) ^ (n + j + 1)
                  ≤ 1 * ((2 : ℝ)⁻¹) ^ (n + j + 1) :=
                    mul_le_mul_of_nonneg_right (zmod2_val_le_one _) (by positivity)
                _ = ((2 : ℝ)⁻¹) ^ (n + j + 1) := one_mul _
          _ = ((2 : ℝ)⁻¹) ^ n := tsum_inv_two_pow_tail n
          _ = ((2 ^ n : ℕ) : ℝ)⁻¹ := by rw [inv_pow]; norm_cast
      have h2n_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left
        have hle1 : prefixNat n b + 1 ≤ k := hlt
        have hupper : dyadicReal b ≤ (k : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
          rw [hdecomp]
          calc ((prefixNat n b : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) +
                ∑' j : ℕ, ((b (j + n)).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + n + 1)
              ≤ ((prefixNat n b : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) + ((2 ^ n : ℕ) : ℝ)⁻¹ :=
                add_le_add_right htail_le _
            _ = ((prefixNat n b + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
                rw [Nat.cast_add, Nat.cast_one, add_div, one_div]
            _ ≤ (k : ℝ) / ((2 ^ n : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right (by exact_mod_cast hle1) h2n_pos.le
        exact le_antisymm hupper hb.1
      · exfalso
        have hge1 : k + 1 ≤ prefixNat n b := hgt
        have hlower : (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) ≤ dyadicReal b := by
          rw [hdecomp]
          calc (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))
              ≤ ((prefixNat n b : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right (by exact_mod_cast hge1) h2n_pos.le
            _ ≤ ((prefixNat n b : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) +
                ∑' j : ℕ, ((b (j + n)).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + n + 1) :=
                le_add_of_nonneg_right htail_nn
        exact not_le_of_gt hb.2 hlower
  have hdiff2 : cyl ⊆ A ∪ E := by
    intro b hcylb
    have heq_pre : prefixNat n b = k := (prefixNat_eq_iff n b hk).mpr fun ℓ => by
      have hmem := hcylb ℓ.val (Finset.mem_range.mpr ℓ.isLt)
      dsimp only at hmem
      rw [dite_eq_left ℓ.isLt, Set.mem_singleton_iff] at hmem
      exact hmem
    have hdecomp : dyadicReal b = (k : ℝ) / ((2 ^ n : ℕ) : ℝ) +
        ∑' j : ℕ, ((b (j + n)).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + n + 1) := by
      unfold dyadicReal
      rw [← (summable_dyadicTerm b).sum_add_tsum_nat_add n, prefixNat_sum_real, heq_pre]
    have htail_nn : 0 ≤ ∑' j : ℕ, ((b (j + n)).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + n + 1) :=
      tsum_nonneg fun _ => by positivity
    have htail_le : ∑' j : ℕ, ((b (j + n)).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + n + 1) ≤
        ((2 ^ n : ℕ) : ℝ)⁻¹ := by
      have hs1 := (summable_dyadicTerm b).comp_injective (add_left_injective n)
      have hs2 := summable_inv_two_pow_succ.comp_injective (add_right_injective n)
      calc ∑' j : ℕ, ((b (j + n)).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + n + 1)
          ≤ ∑' j : ℕ, ((2 : ℝ)⁻¹) ^ (n + j + 1) := by
            refine hs1.tsum_le_tsum (fun j => ?_) hs2
            have : j + n + 1 = n + j + 1 := by omega
            rw [this]
            calc ((b (j + n)).val : ℝ) * ((2 : ℝ)⁻¹) ^ (n + j + 1)
                ≤ 1 * ((2 : ℝ)⁻¹) ^ (n + j + 1) :=
                  mul_le_mul_of_nonneg_right (zmod2_val_le_one _) (by positivity)
              _ = ((2 : ℝ)⁻¹) ^ (n + j + 1) := one_mul _
        _ = ((2 : ℝ)⁻¹) ^ n := tsum_inv_two_pow_tail n
        _ = ((2 ^ n : ℕ) : ℝ)⁻¹ := by rw [inv_pow]; norm_cast
    have hlo : (k : ℝ) / ((2 ^ n : ℕ) : ℝ) ≤ dyadicReal b := by rw [hdecomp]; linarith
    have hhi : dyadicReal b ≤ ((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
      rw [hdecomp, Nat.cast_add, Nat.cast_one, add_div, one_div]; linarith
    rcases lt_or_eq_of_le hhi with hlt | heq_hi
    · exact Or.inl ⟨hlo, hlt⟩
    · exact Or.inr (Or.inr heq_hi)
  have hle1 : shiftMeasure A ≤ shiftMeasure cyl := by
    calc shiftMeasure A ≤ shiftMeasure (cyl ∪ E) := shiftMeasure.mono hAm (hcyl_m.union hEm) hdiff1
      _ = shiftMeasure (cyl ∪ (E \ cyl)) := by congr 1; ext x; by_cases h : x ∈ cyl <;> simp [h]
      _ = shiftMeasure cyl + shiftMeasure (E \ cyl) :=
          shiftMeasure.union_disjoint hcyl_m (hEm.diff hcyl_m) disjoint_sdiff_self_right
      _ ≤ shiftMeasure cyl + shiftMeasure E :=
          add_le_add_right (shiftMeasure.mono (hEm.diff hcyl_m) hEm Set.sdiff_subset) _
      _ = shiftMeasure cyl := by rw [hE0, add_zero]
  have hle2 : shiftMeasure cyl ≤ shiftMeasure A := by
    calc shiftMeasure cyl ≤ shiftMeasure (A ∪ E) := shiftMeasure.mono hcyl_m (hAm.union hEm) hdiff2
      _ = shiftMeasure (A ∪ (E \ A)) := by congr 1; ext x; by_cases h : x ∈ A <;> simp [h]
      _ = shiftMeasure A + shiftMeasure (E \ A) :=
          shiftMeasure.union_disjoint hAm (hEm.diff hAm) disjoint_sdiff_self_right
      _ ≤ shiftMeasure A + shiftMeasure E :=
          add_le_add_right (shiftMeasure.mono (hEm.diff hAm) hEm Set.sdiff_subset) _
      _ = shiftMeasure A := by rw [hE0, add_zero]
  exact (le_antisymm hle1 hle2).trans hcyl_prob

/-- Exact length formula for intervals inside `[0, 1]` under `unif01`. -/
lemma unif01_Ioo_of_subset {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unif01 (Set.Ioo a b) = ENNReal.ofReal (b - a) := by
  have hle_diff : ∀ ε : ℝ, 0 < ε →
      ENNReal.ofReal (b - a) ≤ unif01 (Set.Ioo a b) + ENNReal.ofReal ε ∧
      unif01 (Set.Ioo a b) ≤ ENNReal.ofReal (b - a) + ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (4 : ℝ) / ((2 ^ n : ℕ) : ℝ) < ε := by
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε / 4 by linarith)
      refine ⟨n + 1, ?_⟩
      have h1 : ((n : ℝ) + 1) ≤ ((2 ^ (n + 1) : ℕ) : ℝ) := by
        have hnat : n + 1 ≤ 2 ^ (n + 1) := le_of_lt (Nat.lt_two_pow_self (n := n + 1))
        exact_mod_cast hnat
      have h2 : (1 : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) h1
      have h4 : (4 : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ) = 4 * (1 / ((2 ^ (n + 1) : ℕ) : ℝ)) := by ring
      linarith
    have h2n_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
    have hb0 : 0 ≤ b := le_trans ha hab
    let K_hi : Finset ℕ := (Finset.range (2 ^ n)).filter fun k : ℕ =>
      a < (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) ∧ ((k : ℝ) / ((2 ^ n : ℕ) : ℝ)) < b
    let K_lo : Finset ℕ := (Finset.range (2 ^ n)).filter fun k : ℕ =>
      a < ((k : ℝ) / ((2 ^ n : ℕ) : ℝ)) ∧ (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) < b
    have hcov_hi : Set.Ioo a b ⊆ ⋃ k ∈ K_hi,
        Set.Ico ((k : ℝ) / ((2 ^ n : ℕ) : ℝ)) (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) := by
      intro x hx
      have hx0 : 0 ≤ x := le_trans ha hx.1.le
      have hx1 : x < 1 := lt_of_lt_of_le hx.2 hb
      let k : ℕ := Nat.floor (x * ((2 ^ n : ℕ) : ℝ))
      have hk_lt : k < 2 ^ n := by
        rw [Nat.floor_lt (by positivity)]
        have : x * ((2 ^ n : ℕ) : ℝ) < 1 * ((2 ^ n : ℕ) : ℝ) :=
          mul_lt_mul_of_pos_right hx1 h2n_pos
        simpa using this
      have hk_lo : (k : ℝ) / ((2 ^ n : ℕ) : ℝ) ≤ x := by
        rw [div_le_iff₀ h2n_pos]; exact Nat.floor_le (by positivity)
      have hk_hi : x < (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) := by
        rw [lt_div_iff₀ h2n_pos, Nat.cast_add, Nat.cast_one]
        exact Nat.lt_floor_add_one (x * ((2 ^ n : ℕ) : ℝ))
      refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt,
        lt_trans hx.1 hk_hi, lt_of_le_of_lt hk_lo hx.2⟩) ⟨hk_lo, hk_hi⟩
    have hcov_lo : (⋃ k ∈ K_lo,
        Set.Ico ((k : ℝ) / ((2 ^ n : ℕ) : ℝ)) (((k + 1 : ℕ) : ℝ) /
          ((2 ^ n : ℕ) : ℝ))) ⊆ Set.Ioo a b := by
      intro x hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨k, hk, hx1, hx2⟩ := hx
      have hkf := (Finset.mem_filter.mp hk).2
      exact ⟨lt_of_lt_of_le hkf.1 hx1, lt_trans hx2 hkf.2⟩
    have hdisj : ∀ (K : Finset ℕ), (K : Set ℕ).PairwiseDisjoint
        (fun k => Set.Ico ((k : ℝ) / ((2 ^ n : ℕ) : ℝ)) (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))) :=
          by
      intro K k1 _ k2 _ hne
      change Disjoint _ _
      rw [Set.disjoint_left]
      intro x h1 h2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((k1 + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) ≤ (k2 : ℝ) / ((2 ^ n : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hlt) h2n_pos.le
        linarith [h1.2, h2.1]
      · have hle : ((k2 + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) ≤ (k1 : ℝ) / ((2 ^ n : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hgt) h2n_pos.le
        linarith [h2.2, h1.1]
    have hmeas_union : ∀ K : Finset ℕ, K ⊆ Finset.range (2 ^ n) →
        unif01 (⋃ k ∈ K,
          Set.Ico ((k : ℝ) / ((2 ^ n : ℕ) : ℝ)) (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))) =
          ENNReal.ofReal ((K.card : ℝ) / ((2 ^ n : ℕ) : ℝ)) := by
      intro K hK
      rw [unif01.biUnion_finset_disjoint K _ (fun _ _ => measurableSet_Ico_real _ _) (hdisj K)]
      have hterm : ∀ k ∈ K,
          unif01 (Set.Ico ((k : ℝ) / ((2 ^ n : ℕ) : ℝ)) (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))) =
            ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ :=
        fun k hk => unif01_Ico_dyadic n k (Finset.mem_range.mp (hK hk))
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        ENNReal.ofReal_div_of_pos h2n_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
        div_eq_mul_inv]
    have hKhi_card : (K_hi.card : ℝ) / ((2 ^ n : ℕ) : ℝ) ≤ (b - a) + 4 / ((2 ^ n : ℕ) : ℝ) := by
      let lo := Nat.floor (a * ((2 ^ n : ℕ) : ℝ))
      let hi := Nat.floor (b * ((2 ^ n : ℕ) : ℝ)) + 1
      have hsub : K_hi ⊆ Finset.Ico lo hi := by
        intro k hk
        have hf := (Finset.mem_filter.mp hk).2
        rw [Finset.mem_Ico]
        constructor
        · by_contra hlt; push Not at hlt
          have h1 : ((k + 1 : ℕ) : ℝ) ≤ a * ((2 ^ n : ℕ) : ℝ) := by
            have hle : k + 1 ≤ lo := hlt
            exact (by
              exact_mod_cast hle : ((k + 1 : ℕ) : ℝ) ≤
              (lo : ℝ)).trans (Nat.floor_le (by positivity))
          have := (lt_div_iff₀ h2n_pos).mp hf.1; linarith
        · have h1 : (k : ℝ) < b * ((2 ^ n : ℕ) : ℝ) := (div_lt_iff₀ h2n_pos).mp hf.2
          have h2 : (k : ℝ) < (hi : ℝ) := by
            have := Nat.lt_floor_add_one (b * ((2 ^ n : ℕ) : ℝ))
            have hhi : (hi : ℝ) = (Nat.floor (b * ((2 ^ n : ℕ) : ℝ)) : ℝ) + 1 := by simp [hi]
            linarith
          exact_mod_cast h2
      have hcard : K_hi.card ≤ hi - lo := (Finset.card_le_card hsub).trans_eq (Nat.card_Ico lo hi)
      have hlo_ge : a * ((2 ^ n : ℕ) : ℝ) - 1 < (lo : ℝ) := by
        have := Nat.lt_floor_add_one (a * ((2 ^ n : ℕ) : ℝ)); linarith
      have hhi_le : (hi : ℝ) ≤ b * ((2 ^ n : ℕ) : ℝ) + 1 := by
        have hfl := Nat.floor_le (mul_nonneg hb0 h2n_pos.le)
        have hhi : (hi : ℝ) = (Nat.floor (b * ((2 ^ n : ℕ) : ℝ)) : ℝ) + 1 := by simp [hi]
        linarith
      have hcard_r : (K_hi.card : ℝ) ≤ (b - a) * ((2 ^ n : ℕ) : ℝ) + 4 := by
        by_cases hle : lo ≤ hi
        · have : (K_hi.card : ℝ) ≤ (hi : ℝ) - (lo : ℝ) := by
            have := Nat.cast_sub (R := ℝ) hle
            have h1 : (K_hi.card : ℝ) ≤ ((hi - lo : ℕ) : ℝ) := by exact_mod_cast hcard
            linarith
          linarith
        · have : hi - lo = 0 := Nat.sub_eq_zero_of_le (by omega)
          have hk0 : K_hi.card = 0 := by omega
          rw [hk0]
          simp only [CharP.cast_eq_zero, Nat.cast_pow, Nat.cast_ofNat]
          have hba0 : 0 ≤ (b - a) * ((2 ^ n : ℕ) : ℝ) := mul_nonneg (sub_nonneg.mpr hab) h2n_pos.le
          push_cast at hba0
          linarith
      rw [div_le_iff₀ h2n_pos]
      have : ((b - a) + 4 / ((2 ^ n : ℕ) : ℝ)) * ((2 ^ n : ℕ) : ℝ) =
          (b - a) * ((2 ^ n : ℕ) : ℝ) + 4 := by field_simp
      linarith
    have hKlo_card : (b - a) ≤ (K_lo.card : ℝ) / ((2 ^ n : ℕ) : ℝ) + 4 / ((2 ^ n : ℕ) : ℝ) := by
      let lo := Nat.floor (a * ((2 ^ n : ℕ) : ℝ)) + 1
      let hi := Nat.floor (b * ((2 ^ n : ℕ) : ℝ))
      by_cases hsmall : hi ≤ lo + 1
      · have h1 : b * ((2 ^ n : ℕ) : ℝ) < (hi : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (lo : ℝ) ≤ a * ((2 ^ n : ℕ) : ℝ) + 1 := by
          have := Nat.floor_le (show 0 ≤ a * ((2 ^ n : ℕ) : ℝ) by positivity)
          have hlo : (lo : ℝ) = (Nat.floor (a * ((2 ^ n : ℕ) : ℝ)) : ℝ) + 1 := by simp [lo]
          linarith
        have h3 : (hi : ℝ) ≤ (lo : ℝ) + 1 := by exact_mod_cast hsmall
        have hba : (b - a) * ((2 ^ n : ℕ) : ℝ) ≤ 4 := by linarith
        have hba' : b - a ≤ 4 / ((2 ^ n : ℕ) : ℝ) := (le_div_iff₀ h2n_pos).mpr hba
        have hnn : 0 ≤ (K_lo.card : ℝ) / ((2 ^ n : ℕ) : ℝ) := by positivity
        linarith
      · push Not at hsmall
        have hsub : Finset.Ico lo (hi - 1) ⊆ K_lo := by
          intro k hk
          rw [Finset.mem_Ico] at hk
          have hlt2n : k < 2 ^ n := by
            have hhi_le : (hi : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
              calc (hi : ℝ) ≤ b * ((2 ^ n : ℕ) : ℝ) := Nat.floor_le (mul_nonneg hb0 h2n_pos.le)
                _ ≤ 1 * ((2 ^ n : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hb h2n_pos.le
                _ = ((2 ^ n : ℕ) : ℝ) := one_mul _
            have hhi_nat : hi ≤ 2 ^ n := by exact_mod_cast hhi_le
            omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt2n, ?_, ?_⟩
          · rw [lt_div_iff₀ h2n_pos]
            have hlo_gt : a * ((2 ^ n : ℕ) : ℝ) < (lo : ℝ) := by
              have := Nat.lt_floor_add_one (a * ((2 ^ n : ℕ) : ℝ))
              have hlo : (lo : ℝ) = (Nat.floor (a * ((2 ^ n : ℕ) : ℝ)) : ℝ) + 1 := by simp [lo]
              linarith
            exact lt_of_lt_of_le hlo_gt (by exact_mod_cast hk.1)
          · rw [div_lt_iff₀ h2n_pos]
            have hhi_le : (hi : ℝ) ≤ b * ((2 ^ n : ℕ) : ℝ) :=
              Nat.floor_le (mul_nonneg hb0 h2n_pos.le)
            have hk_lt : k + 1 < hi := by omega
            exact lt_of_lt_of_le (by exact_mod_cast hk_lt) hhi_le
        have hcard : hi - 1 - lo ≤ K_lo.card := by
          simpa [Nat.card_Ico] using Finset.card_le_card hsub
        have h1 : b * ((2 ^ n : ℕ) : ℝ) < (hi : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (lo : ℝ) ≤ a * ((2 ^ n : ℕ) : ℝ) + 1 := by
          have := Nat.floor_le (show 0 ≤ a * ((2 ^ n : ℕ) : ℝ) by positivity)
          have hlo : (lo : ℝ) = (Nat.floor (a * ((2 ^ n : ℕ) : ℝ)) : ℝ) + 1 := by simp [lo]
          linarith
        have hcard_r : (hi : ℝ) - 1 - (lo : ℝ) ≤ (K_lo.card : ℝ) := by
          have hle1 : 1 ≤ hi := by omega
          have hle2 : lo ≤ hi - 1 := by omega
          have hc : ((hi - 1 - lo : ℕ) : ℝ) ≤ (K_lo.card : ℝ) := by exact_mod_cast hcard
          rw [Nat.cast_sub hle2, Nat.cast_sub hle1] at hc
          simpa using hc
        have hmul : (b - a) * ((2 ^ n : ℕ) : ℝ) ≤ (K_lo.card : ℝ) + 4 := by linarith
        rw [← mul_le_mul_iff_left₀ h2n_pos]
        have : ((K_lo.card : ℝ) / ((2 ^ n : ℕ) : ℝ) + 4 / ((2 ^ n : ℕ) : ℝ)) * ((2 ^ n : ℕ) : ℝ) =
            (K_lo.card : ℝ) + 4 := by field_simp
        linarith
    constructor
    · calc ENNReal.ofReal (b - a)
          ≤ ENNReal.ofReal ((K_lo.card : ℝ) / ((2 ^ n : ℕ) : ℝ) + 4 / ((2 ^ n : ℕ) : ℝ)) :=
            ENNReal.ofReal_le_ofReal hKlo_card
        _ = ENNReal.ofReal ((K_lo.card : ℝ) / ((2 ^ n : ℕ) : ℝ)) +
            ENNReal.ofReal (4 / ((2 ^ n : ℕ) : ℝ)) := ENNReal.ofReal_add (by positivity) (by
              positivity)
        _ = unif01 (⋃ k ∈ K_lo,
          Set.Ico ((k : ℝ) / ((2 ^ n : ℕ) : ℝ)) (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))) +
            ENNReal.ofReal (4 / ((2 ^ n : ℕ) : ℝ)) := by
            rw [hmeas_union K_lo (Finset.filter_subset _ _)]
        _ ≤ unif01 (Set.Ioo a b) + ENNReal.ofReal ε := by
            refine add_le_add (unif01.mono (MeasurableSet.biUnion K_lo.countable_toSet fun _ _ =>
              measurableSet_Ico_real _ _)
              (measurableSet_Ioo_real a b) hcov_lo) (ENNReal.ofReal_le_ofReal hn.le)
    · calc unif01 (Set.Ioo a b)
          ≤ unif01 (⋃ k ∈ K_hi,
            Set.Ico ((k : ℝ) / ((2 ^ n : ℕ) : ℝ)) (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))) :=
            unif01.mono (measurableSet_Ioo_real a b)
              (MeasurableSet.biUnion K_hi.countable_toSet fun _ _ =>
                measurableSet_Ico_real _ _) hcov_hi
        _ = ENNReal.ofReal ((K_hi.card : ℝ) / ((2 ^ n : ℕ) : ℝ)) :=
            hmeas_union K_hi (Finset.filter_subset _ _)
        _ ≤ ENNReal.ofReal ((b - a) + 4 / ((2 ^ n : ℕ) : ℝ)) := ENNReal.ofReal_le_ofReal hKhi_card
        _ = ENNReal.ofReal (b - a) + ENNReal.ofReal (4 / ((2 ^ n : ℕ) : ℝ)) :=
            ENNReal.ofReal_add (sub_nonneg.mpr hab) (by positivity)
        _ ≤ ENNReal.ofReal (b - a) + ENNReal.ofReal ε :=
            add_le_add_right (ENNReal.ofReal_le_ofReal hn.le) _
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have h := (hle_diff (ε : ℝ) (NNReal.coe_pos.mpr hε)).2
    simpa [ENNReal.ofReal_coe_nnreal] using h
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have h := (hle_diff (ε : ℝ) (NNReal.coe_pos.mpr hε)).1
    simpa [ENNReal.ofReal_coe_nnreal] using h

lemma unif01_Ioo (a b : ℝ) :
    unif01 (Set.Ioo a b) = ENNReal.ofReal (min 1 b - max 0 a) := by
  -- `dyadicReal` takes values in `[0, 1]`, and endpoints `{0}, {1}` have measure `0`
  have h01 : unif01 (Set.Ioo (0 : ℝ) 1) = 1 := by
    simpa using unif01_Ioo_of_subset le_rfl zero_le_one le_rfl
  have hcompl0 : unif01 (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
    rw [unif01.compl_eq (measurableSet_Ioo_real 0 1), h01, tsub_self]
  have hinter : unif01 (Set.Ioo a b) = unif01 (Set.Ioo a b ∩ Set.Ioo (0 : ℝ) 1) := by
    have hsplit : Set.Ioo a b =
      (Set.Ioo a b ∩ Set.Ioo (0 : ℝ) 1) ∪ (Set.Ioo a b ∩ (Set.Ioo (0 : ℝ) 1)ᶜ) := by
      ext x; by_cases h : x ∈ Set.Ioo (0 : ℝ) 1 <;> simp
    conv_lhs => rw [hsplit]
    rw [unif01.union_disjoint ((measurableSet_Ioo_real a b).inter (measurableSet_Ioo_real 0 1))
      ((measurableSet_Ioo_real a b).inter (measurableSet_Ioo_real 0 1).compl)
      (by rw [Set.disjoint_left]; rintro x ⟨_, h1⟩ ⟨_, h2⟩; exact h2 h1)]
    have hnull : unif01 (Set.Ioo a b ∩ (Set.Ioo (0 : ℝ) 1)ᶜ) = 0 :=
      le_antisymm
        ((unif01.mono ((measurableSet_Ioo_real a b).inter (measurableSet_Ioo_real 0 1).compl)
        (measurableSet_Ioo_real 0 1).compl Set.inter_subset_right).trans_eq hcompl0) (zero_le)
    rw [hnull, add_zero]
  rw [hinter]
  have heq : Set.Ioo a b ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (max 0 a) (min 1 b) := by
    ext x; simp; tauto
  rw [heq]
  by_cases hle : max 0 a ≤ min 1 b
  · exact unif01_Ioo_of_subset (le_max_left 0 a) hle (min_le_left 1 b)
  · have hempty : Set.Ioo (max 0 a) (min 1 b) = ∅ :=
      Set.Ioo_eq_empty (not_lt_of_ge (le_of_not_ge hle))
    rw [hempty, unif01.empty, ENNReal.ofReal_of_nonpos (by linarith)]

lemma unifHalf_Ioo (a b : ℝ) :
    unifHalf (Set.Ioo a b) = ENNReal.ofReal (min (1 / 2) b - max (-1 / 2) a) := by
  have hpre : (fun b0 : ShiftSpace => dyadicReal b0 - 1 / 2) ⁻¹' Set.Ioo a b =
      dyadicReal ⁻¹' Set.Ioo (a + 1 / 2) (b + 1 / 2) := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ioo];
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  change shiftMeasure ((fun b0 => dyadicReal b0 - 1 / 2) ⁻¹' Set.Ioo a b) = _
  rw [hpre]
  change unif01 (Set.Ioo (a + 1 / 2) (b + 1 / 2)) = _
  rw [unif01_Ioo]
  congr 1
  have h1 : min 1 (b + 1 / 2) = min (1 / 2) b + 1 / 2 := by
    rcases le_total (1 / 2 : ℝ) b with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]; ring
    · rw [min_eq_right h, min_eq_right (by linarith)]
  have h2 : max 0 (a + 1 / 2) = max (-1 / 2) a + 1 / 2 := by
    rcases le_total (-1 / 2 : ℝ) a with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]
    · rw [max_eq_left h, max_eq_left (by linarith)]; ring
  linarith

/-- 1D shift total-variation bound for `unifHalf` via Dynkin π-λ on open intervals. -/
lemma probExpect_unifHalf_shift (v : ℝ) {φ : ℝ → ℝ≥0∞} (hφ : IsUnitMeasurable φ) :
    probExpect unifHalf (fun x => φ (x + v)) ≤ probExpect unifHalf φ + ENNReal.ofReal |v| := by
  by_cases hv : 1 ≤ |v|
  · have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal |v| := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hv
    have hshift : IsUnitMeasurable (fun x => φ (x + v)) :=
      hφ.comp (measurable_of_continuous_borel (continuous_id.add continuous_const))
    exact (probExpect_le_one unifHalf hshift).trans (h1.trans le_add_self)
  · push Not at hv
    -- Open overlap interval `J = (max (-1/2) (-1/2 - v), min (1/2) (1/2 - v))` has length `L = 1
    -- - |v| > 0`
    let aJ : ℝ := max (-1 / 2) (-1 / 2 - v)
    let bJ : ℝ := min (1 / 2) (1 / 2 - v)
    let J : Set ℝ := Set.Ioo aJ bJ
    let Jv : Set ℝ := Set.Ioo (aJ + v) (bJ + v)
    have hL : bJ - aJ = 1 - |v| := by
      rcases le_total 0 v with hv0 | hv0
      · rw [abs_of_nonneg hv0]
        have ha : aJ = -1 / 2 := max_eq_left (by linarith)
        have hb : bJ = 1 / 2 - v := min_eq_right (by linarith)
        linarith
      · rw [abs_of_nonpos hv0]
        have ha : aJ = -1 / 2 - v := max_eq_right (by linarith)
        have hb : bJ = 1 / 2 := min_eq_left (by linarith)
        linarith
    have hLpos : 0 < 1 - |v| := by linarith
    have hJ_meas : unifHalf J = ENNReal.ofReal (1 - |v|) := by
      rw [unifHalf_Ioo]
      have ha1 : max (-1 / 2) aJ = aJ := max_eq_right (le_max_left _ _)
      have hb1 : min (1 / 2) bJ = bJ := min_eq_right (min_le_left _ _)
      rw [ha1, hb1, hL]
    have hJv_meas : unifHalf Jv = ENNReal.ofReal (1 - |v|) := by
      rw [unifHalf_Ioo]
      have ha_ge : -1 / 2 ≤ aJ + v := by
        have h : -1 / 2 - v ≤ aJ := le_max_right (-1 / 2 : ℝ) (-1 / 2 - v); linarith
      have hb_le : bJ + v ≤ 1 / 2 := by
        have h : bJ ≤ 1 / 2 - v := min_le_right (1 / 2 : ℝ) (1 / 2 - v); linarith
      rw [max_eq_right ha_ge, min_eq_right hb_le]
      congr 1; linarith
    have hJc : unifHalf Jᶜ = ENNReal.ofReal |v| := by
      rw [unifHalf.compl_eq (measurableSet_Ioo_real _ _), hJ_meas, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub 1 (by linarith)]
      congr 1; ring
    let c : ℝ≥0∞ := (ENNReal.ofReal (1 - |v|))⁻¹
    have hc_mul : c * ENNReal.ofReal (1 - |v|) = 1 :=
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hLpos).ne' ENNReal.ofReal_ne_top
    have hadd_v_m : Measurable (fun x : ℝ => x + v) :=
      measurable_of_continuous_borel (continuous_id.add continuous_const)
    let μ1 : ProbMeas ℝ :=
      { toFun := fun E => c * unifHalf (((· + v) ⁻¹' E) ∩ J)
        empty := by simp [unifHalf.empty]
        univ := by simpa [hJ_meas] using hc_mul
        m_iUnion := fun f hf hd => by
          have hu : ((· + v) ⁻¹' (⋃ n, f n)) ∩ J = ⋃ n, (((· + v) ⁻¹' f n) ∩ J) := by
            ext x; simp
          rw [hu, unifHalf.m_iUnion (fun n => ((· + v) ⁻¹' f n) ∩ J)
            (fun n => (hadd_v_m (hf n)).inter (measurableSet_Ioo_real _ _))
            (fun i j hij => by
              change Disjoint _ _; rw [Set.disjoint_left]
              rintro x ⟨h1, _⟩ ⟨h2, _⟩; exact Set.disjoint_left.mp (hd hij) h1 h2),
            ENNReal.tsum_mul_left] }
    let μ2 : ProbMeas ℝ :=
      { toFun := fun E => c * unifHalf (E ∩ Jv)
        empty := by simp [unifHalf.empty]
        univ := by simpa [hJv_meas] using hc_mul
        m_iUnion := fun f hf hd => by
          have hu : (⋃ n, f n) ∩ Jv = ⋃ n, (f n ∩ Jv) := by ext x; simp
          rw [hu, unifHalf.m_iUnion (fun n => f n ∩ Jv)
            (fun n => (hf n).inter (measurableSet_Ioo_real _ _))
            (fun i j hij => by
              change Disjoint _ _; rw [Set.disjoint_left]
              rintro x ⟨h1, _⟩ ⟨h2, _⟩; exact Set.disjoint_left.mp (hd hij) h1 h2),
            ENNReal.tsum_mul_left] }
    have heq_meas : ∀ E, MeasurableSet E → unifHalf (((· + v) ⁻¹' E) ∩ J) = unifHalf (E ∩ Jv) := by
      intro E hE
      have hμ : μ1 E = μ2 E := by
        refine ProbMeas.ext_of_piSystem generateFrom_Ioo_real isPiSystem_Ioo_real ?_ E hE
        rintro _ ⟨⟨a, b⟩, rfl⟩
        change c * unifHalf (((· + v) ⁻¹' Set.Ioo a b) ∩ J) = c * unifHalf (Set.Ioo a b ∩ Jv)
        congr 1
        have h1 : ((· + v) ⁻¹' Set.Ioo a b) ∩ J = Set.Ioo (max (a - v) aJ) (min (b - v) bJ) := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo, J, max_lt_iff,
            lt_min_iff]
          constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩,
            ⟨by linarith, by linarith⟩⟩
        have h2 : Set.Ioo a b ∩ Jv = Set.Ioo (max a (aJ + v)) (min b (bJ + v)) := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo, Jv, max_lt_iff, lt_min_iff]; tauto
        rw [h1, h2, unifHalf_Ioo, unifHalf_Ioo]
        congr 1
        have hlo1 : max (-1 / 2) (max (a - v) aJ) = max (a - v) aJ :=
          max_eq_right ((le_max_left _ _).trans (le_max_right _ _))
        have hhi1 : min (1 / 2) (min (b - v) bJ) = min (b - v) bJ :=
          min_eq_right ((min_le_right _ _).trans (min_le_left _ _))
        have ha_ge : -1 / 2 ≤ aJ + v := by
          have h : -1 / 2 - v ≤ aJ := le_max_right (-1 / 2 : ℝ) (-1 / 2 - v); linarith
        have hb_le : bJ + v ≤ 1 / 2 := by
          have h : bJ ≤ 1 / 2 - v := min_le_right (1 / 2 : ℝ) (1 / 2 - v); linarith
        have hlo2 : max (-1 / 2) (max a (aJ + v)) = max a (aJ + v) :=
          max_eq_right (ha_ge.trans (le_max_right _ _))
        have hhi2 : min (1 / 2) (min b (bJ + v)) = min b (bJ + v) :=
          min_eq_right ((min_le_right _ _).trans hb_le)
        rw [hlo1, hhi1, hlo2, hhi2]
        have hmax : max a (aJ + v) = max (a - v) aJ + v := by
          rcases le_total (a - v) aJ with h | h
          · rw [max_eq_right h, max_eq_right (by linarith)]
          · rw [max_eq_left h, max_eq_left (by linarith)]; ring
        have hmin : min b (bJ + v) = min (b - v) bJ + v := by
          rcases le_total (b - v) bJ with h | h
          · rw [min_eq_left h, min_eq_left (by linarith)]; ring
          · rw [min_eq_right h, min_eq_right (by linarith)]
        linarith
      have hcnz : c ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
      have hcnt : c ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hLpos).ne'
      exact (ENNReal.mul_right_inj hcnz hcnt).mp hμ
    refine iSup_le fun n => ?_
    refine le_trans ?_ (add_le_add_left (dyadicL_le_probExpect n unifHalf φ) _)
    unfold dyadicL
    have hterm : ∀ k ∈ Finset.range (2 ^ n),
        unifHalf {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ φ (x + v)} ≤
        unifHalf {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ φ y} + ENNReal.ofReal |v| := by
      intro k _
      let E := {y : ℝ | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ φ y}
      have hEm : MeasurableSet E := hφ.2.1 _
      have hpre_m : MeasurableSet ((· + v) ⁻¹' E) := hadd_v_m hEm
      have hsplit : ((· + v) ⁻¹' E) = (((· + v) ⁻¹' E) ∩ J) ∪ (((· + v) ⁻¹' E) ∩ Jᶜ) := by
        ext x; by_cases h : x ∈ J <;> simp
      change unifHalf ((· + v) ⁻¹' E) ≤ unifHalf E + ENNReal.ofReal |v|
      rw [hsplit, unifHalf.union_disjoint (hpre_m.inter (measurableSet_Ioo_real _ _))
        (hpre_m.inter (measurableSet_Ioo_real _ _).compl)
        (by rw [Set.disjoint_left]; rintro x ⟨_, h1⟩ ⟨_, h2⟩; exact h2 h1),
        heq_meas E hEm, ← hJc]
      exact add_le_add
        (unifHalf.mono (hEm.inter (measurableSet_Ioo_real _ _)) hEm Set.inter_subset_left)
        (unifHalf.mono (hpre_m.inter (measurableSet_Ioo_real _ _).compl)
          (measurableSet_Ioo_real _ _).compl Set.inter_subset_right)
    calc ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range (2 ^ n),
          unifHalf {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ φ (x + v)}
        ≤ ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range (2 ^ n),
          (unifHalf {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ φ y} + ENNReal.ofReal |v|) :=
          mul_le_mul_right (Finset.sum_le_sum hterm) _
      _ = ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * (∑ k ∈ Finset.range (2 ^ n),
          unifHalf {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ φ y}) +
          ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ((2 ^ n : ℕ) : ℝ≥0∞) * ENNReal.ofReal |v| := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            mul_add, mul_assoc]
      _ = ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * (∑ k ∈ Finset.range (2 ^ n),
          unifHalf {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ φ y}) + ENNReal.ofReal |v| :=
            by
          rw [ENNReal.inv_mul_cancel (ennreal_two_pow_ne_zero n) (ennreal_two_pow_ne_top n),
            one_mul]

/-- Uniform probability measure on the `r`-dimensional hypercube `[-1/2, 1/2]^r`. -/
noncomputable def unifBox (r : ℕ) : ProbMeas (Fin r → ℝ) :=
  finPiProb fun _ : Fin r => unifHalf

/-- `r`-dimensional hypercube shift-TV bound by coordinatewise telescoping via Tonelli. -/
lemma probExpect_unifBox_shift : ∀ (r : ℕ) (v : Fin r → ℝ) {ψ : (Fin r → ℝ) → ℝ≥0∞}
    (_hψ : IsUnitMeasurable ψ),
    probExpect (unifBox r) (fun θ => ψ (θ + v)) ≤
      probExpect (unifBox r) ψ + ∑ k : Fin r, ENNReal.ofReal |v k|
  | 0, v, ψ, _ => by
      simp only [unifBox, finPiProb, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      have h0 : ∀ θ : Fin 0 → ℝ, θ + v = θ := fun θ => funext fun i => Fin.elim0 i
      simp_rw [h0]; exact le_rfl
  | r + 1, v, ψ, hψ => by
      let consMap : ℝ × (Fin r → ℝ) → (Fin (r + 1) → ℝ) := fun p => Fin.cons p.1 p.2
      have hcons_m : Measurable consMap :=
        measurable_pi_iff.mpr fun i => Fin.cases measurable_fst
          (fun j => (measurable_pi_apply j).comp measurable_snd) i
      have hadd_cons : ∀ (x : ℝ) (y : Fin r → ℝ),
          consMap (x, y) + v = consMap (x + v 0, y + fun j : Fin r => v j.succ) := by
        intro x y; ext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp [consMap]
      let F : ℝ × (Fin r → ℝ) → ℝ≥0∞ := fun p => ψ (consMap p)
      let F1 : ℝ × (Fin r → ℝ) → ℝ≥0∞ := fun p => ψ (consMap (p.1 + v 0, p.2))
      let F2 : ℝ × (Fin r → ℝ) → ℝ≥0∞ := fun p => ψ (consMap (p.1 + v 0, p.2 + fun j => v j.succ))
      have hF : IsUnitMeasurable F := hψ.comp hcons_m
      have hadd_v0 : Measurable (fun x : ℝ => x + v 0) :=
        measurable_of_continuous_borel (continuous_id.add continuous_const)
      have hadd_vt : Measurable (fun y : Fin r → ℝ => y + fun j : Fin r => v j.succ) :=
        measurable_pi_iff.mpr fun j =>
          (measurable_of_continuous_borel (continuous_id.add continuous_const)).comp
            (measurable_pi_apply j)
      have hshift_x : Measurable (fun p : ℝ × (Fin r → ℝ) => (p.1 + v 0, p.2)) :=
        (hadd_v0.comp measurable_fst).prodMk measurable_snd
      have hshift_y :
        Measurable (fun p : ℝ × (Fin r → ℝ) => (p.1, p.2 + fun j : Fin r => v j.succ)) :=
        measurable_fst.prodMk (hadd_vt.comp measurable_snd)
      have hF1 : IsUnitMeasurable F1 := hF.comp hshift_x
      have hF2 : IsUnitMeasurable F2 := hF1.comp hshift_y
      have hstep_lhs : probExpect (unifBox (r + 1)) (fun θ => ψ (θ + v)) =
          probExpect (prodProb unifHalf (unifBox r)) F2 := by
        change probExpect ((prodProb unifHalf (unifBox r)).map consMap hcons_m) (fun θ =>
          ψ (θ + v)) = _
        rw [probExpect_map]
        congr 1; ext ⟨x, y⟩; exact congrArg ψ (hadd_cons x y)
      have hstep_rhs : probExpect (unifBox (r + 1)) ψ =
          probExpect (prodProb unifHalf (unifBox r)) F := by
        change probExpect ((prodProb unifHalf (unifBox r)).map consMap hcons_m) ψ = _
        exact probExpect_map (prodProb unifHalf (unifBox r)) consMap hcons_m ψ
      rw [hstep_lhs, hstep_rhs, Fin.sum_univ_succ]
      -- Step 1: shift the tail `y` using IH (conditioned on `x`)
      have h1 : probExpect (prodProb unifHalf (unifBox r)) F2 ≤
          probExpect (prodProb unifHalf (unifBox r)) F1 + ∑ j : Fin r, ENNReal.ofReal |v j.succ| :=
            by
        rw [probExpect_prodProb unifHalf (unifBox r) hF2,
          probExpect_prodProb unifHalf (unifBox r) hF1]
        have hpoint : ∀ x : ℝ, probExpect (unifBox r) (fun y => F2 (x, y)) ≤
            probExpect (unifBox r) (fun y => F1 (x, y)) + ∑ j : Fin r, ENNReal.ofReal |v j.succ| :=
              by
          intro x
          exact probExpect_unifBox_shift r (fun j => v j.succ) (ψ := fun y => F1 (x, y))
            (hF1.comp measurable_prodMk_left)
        by_cases hsum1 : (1 : ℝ≥0∞) ≤ ∑ j : Fin r, ENNReal.ofReal |v j.succ|
        · exact
            (probExpect_le_one unifHalf (isUnitMeasurable_probExpect_right (unifBox r) hF2)).trans
            (hsum1.trans le_add_self)
        · push Not at hsum1
          have hc_m : IsUnitMeasurable (fun _ : ℝ => ∑ j : Fin r, ENNReal.ofReal |v j.succ|) :=
            IsUnitMeasurable.of_const _ hsum1.le
          have hgoal := probExpect_le_add_of_le_add unifHalf
            (isUnitMeasurable_probExpect_right (unifBox r) hF2)
            (isUnitMeasurable_probExpect_right (unifBox r) hF1) hc_m hpoint
          rwa [probExpect_const unifHalf _ hsum1.le] at hgoal
      -- Step 2: shift coordinate `0` (`x`) using 1D shift bound (conditioned on `y`)
      have h2 : probExpect (prodProb unifHalf (unifBox r)) F1 ≤
          probExpect (prodProb unifHalf (unifBox r)) F + ENNReal.ofReal |v 0| := by
        rw [probExpect_prodProb_symm unifHalf (unifBox r) hF1,
            probExpect_prodProb_symm unifHalf (unifBox r) hF]
        have hpoint : ∀ y : Fin r → ℝ, probExpect unifHalf (fun x => F1 (x, y)) ≤
            probExpect unifHalf (fun x => F (x, y)) + ENNReal.ofReal |v 0| := by
          intro y
          exact probExpect_unifHalf_shift (v 0) (φ := fun x => F (x, y))
            (hF.comp measurable_prodMk_right)
        by_cases hv0 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal |v 0|
        · exact (probExpect_le_one (unifBox r)
            (isUnitMeasurable_probExpect_right unifHalf (hF1.comp measurable_swap))).trans
            (hv0.trans le_add_self)
        · push Not at hv0
          have hc_m : IsUnitMeasurable (fun _ : Fin r → ℝ => ENNReal.ofReal |v 0|) :=
            IsUnitMeasurable.of_const _ hv0.le
          have hgoal := probExpect_le_add_of_le_add (unifBox r)
            (isUnitMeasurable_probExpect_right unifHalf (hF1.comp measurable_swap))
            (isUnitMeasurable_probExpect_right unifHalf (hF.comp measurable_swap)) hc_m hpoint
          rwa [probExpect_const (unifBox r) _ hv0.le] at hgoal
      calc probExpect (prodProb unifHalf (unifBox r)) F2
          ≤ probExpect (prodProb unifHalf (unifBox r)) F1 + ∑ j : Fin r,
            ENNReal.ofReal |v j.succ| := h1
        _ ≤ probExpect (prodProb unifHalf (unifBox r)) F + ENNReal.ofReal |v 0| +
              ∑ j : Fin r, ENNReal.ofReal |v j.succ| := add_le_add_left h2 _
        _ = probExpect (prodProb unifHalf (unifBox r)) F +
              (ENNReal.ofReal |v 0| + ∑ j : Fin r, ENNReal.ofReal |v j.succ|) := add_assoc _ _ _

/-- `s`-dimensional Lebesgue probability measure on `[0, 1]^s`. -/
noncomputable def unitCubeMeas (s : ℕ) : ProbMeas (Fin s → ℝ) :=
  finPiProb fun _ : Fin s => unif01

/-- Lebesgue integral of a nonnegative function on a probability space via dyadic scaling. -/
noncomputable def nnIntegral {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ K : ℕ, ((2 ^ K : ℕ) : ℝ≥0∞) * probExpect μ (fun x => min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)))

/-- Exact Lebesgue integral `μ(f) = ∫_{[0,1]^s} f(x) dx`. -/
noncomputable def unitCubeIntegral (s : ℕ) (f : (Fin s → ℝ) → ℝ) : ℝ :=
  (nnIntegral (unitCubeMeas s) (fun x => ENNReal.ofReal (f x))).toReal -
  (nnIntegral (unitCubeMeas s) (fun x => ENNReal.ofReal (-f x))).toReal

/-! ### Section 4: Real-Analytic Exponential Series, Smooth Class, Witness Family, and Cube
Integrals -/

lemma measurable_pi_of_continuous {s : ℕ} {f : (Fin s → ℝ) → ℝ} (hf : Continuous f) :
    Measurable f := by
  have h := measurable_of_continuous_borel hf
  rwa [borelMS_pi_fin_eq s] at h

lemma measurable_add_real {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => f x + g x) := by
  let pair : α → (Fin 2 → ℝ) := fun x i => Fin.cases (f x) (fun _ => g x) i
  have hp : Measurable pair :=
    measurable_pi_iff.mpr fun i => Fin.cases hf (fun _ => hg) i
  have hsum : Measurable (fun v : Fin 2 → ℝ => v 0 + v 1) :=
    measurable_pi_of_continuous ((continuous_apply 0).add (continuous_apply 1))
  exact hsum.comp hp

lemma measurable_mul_real {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => f x * g x) := by
  let pair : α → (Fin 2 → ℝ) := fun x i => Fin.cases (f x) (fun _ => g x) i
  have hp : Measurable pair :=
    measurable_pi_iff.mpr fun i => Fin.cases hf (fun _ => hg) i
  have hmul : Measurable (fun v : Fin 2 → ℝ => v 0 * v 1) :=
    measurable_pi_of_continuous ((continuous_apply 0).mul (continuous_apply 1))
  exact hmul.comp hp

lemma measurable_neg_real {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) : Measurable (fun x => -f x) :=
  (measurable_of_continuous_borel continuous_neg).comp hf

lemma measurable_const_mul_real {α : Type*} [MeasurableSpace α] (c : ℝ) {f : α → ℝ}
    (hf : Measurable f) : Measurable (fun x => c * f x) :=
  (measurable_of_continuous_borel (continuous_const.mul continuous_id)).comp hf

lemma measurable_div_const_real {α : Type*} [MeasurableSpace α] (c : ℝ) {f : α → ℝ}
    (hf : Measurable f) : Measurable (fun x => f x / c) :=
  (measurable_of_continuous_borel (continuous_id.div_const c)).comp hf

lemma measurable_ite_real {α : Type*} [MeasurableSpace α] {S : Set α}
    [DecidablePred (· ∈ S)] (hS : MeasurableSet S) {f : α → ℝ} (hf : Measurable f) :
    Measurable (fun x => if x ∈ S then f x else 0) := by
  intro E hE
  have hpre : (fun x => if x ∈ S then f x else 0) ⁻¹' E =
      (f ⁻¹' E ∩ S) ∪ ((fun _ : α => (0 : ℝ)) ⁻¹' E ∩ Sᶜ) := by
    ext x; by_cases hx : x ∈ S
    · simp only [Set.mem_preimage, hx, ↓reduceIte, Set.mem_union, Set.mem_inter_iff,
        Set.mem_compl_iff,
        and_true, not_true_eq_false, and_false, or_false]
    · simp only [Set.mem_preimage, hx, ↓reduceIte, Set.mem_union, Set.mem_inter_iff,
        Set.mem_compl_iff,
        and_false, not_false_eq_true, and_true, false_or]
  rw [hpre]
  exact ((hf hE).inter hS).union ((measurable_const hE).inter hS.compl)

lemma measurable_finset_sum_real {α ι : Type*} [MeasurableSpace α] (I : Finset ι)
    (f : ι → α → ℝ) (hm : ∀ i ∈ I, Measurable (f i)) :
    Measurable (fun x => ∑ i ∈ I, f i x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [measurable_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact measurable_add_real (hm a (Finset.mem_insert_self a s))
      (ih fun i hi => hm i (Finset.mem_insert_of_mem hi))

/-- Summability of `|r|^j / j!` via elementary geometric tail comparison (no `Real.exp` import). -/
lemma summable_abs_pow_div_factorial (r : ℝ) :
    Summable (fun j : ℕ => |r| ^ j / (j.factorial : ℝ)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * |r|)
  have htail : ∀ k : ℕ, |r| ^ (N + k) / ((N + k).factorial : ℝ) ≤
      (|r| ^ N / (N.factorial : ℝ)) * ((1 / 2 : ℝ) ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hfac : ((N + (k + 1)).factorial : ℝ) =
        ((N + k + 1 : ℕ) : ℝ) * ((N + k).factorial : ℝ) := by
        rw [show N + (k + 1) = (N + k) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
      have hpos_nk : (0 : ℝ) < ((N + k + 1 : ℕ) : ℝ) := by positivity
      have hratio : |r| / ((N + k + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hpos_nk (by norm_num : (0 : ℝ) < 2)]
        have hle : (N : ℝ) ≤ ((N + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ N + k + 1)
        linarith
      calc |r| ^ (N + (k + 1)) / ((N + (k + 1)).factorial : ℝ)
          = (|r| / ((N + k + 1 : ℕ) : ℝ)) * (|r| ^ (N + k) / ((N + k).factorial : ℝ)) := by
            rw [hfac, show N + (k + 1) = (N + k) + 1 by omega, pow_succ']
            ring
        _ ≤ (1 / 2 : ℝ) * ((|r| ^ N / (N.factorial : ℝ)) * ((1 / 2 : ℝ) ^ k)) := by
            refine mul_le_mul hratio ih (by positivity) (by norm_num)
        _ = (|r| ^ N / (N.factorial : ℝ)) * ((1 / 2 : ℝ) ^ (k + 1)) := by
            rw [pow_succ']; ring
  have hgeom : Summable (fun k : ℕ => (|r| ^ N / (N.factorial : ℝ)) * ((1 / 2 : ℝ) ^ k)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hshift : Summable (fun k : ℕ => |r| ^ (N + k) / ((N + k).factorial : ℝ)) :=
    Summable.of_nonneg_of_le (fun k => by positivity) htail hgeom
  have hshift' : Summable (fun k : ℕ => |r| ^ (k + N) / ((k + N).factorial : ℝ)) := by
    simpa [Nat.add_comm] using hshift
  exact (summable_nat_add_iff N).mp hshift'

/-- Entire real power series `∑_{j=0}^∞ (c_j / j!) t^j`. -/
noncomputable def expSeries (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' j : ℕ, (c j / (j.factorial : ℝ)) * t ^ j

/-- Real exponential function `exp(t) = ∑_{j=0}^∞ t^j / j!`. -/
noncomputable def expReal (t : ℝ) : ℝ :=
  expSeries (fun _ => 1) t

lemma summable_expSeries {c : ℕ → ℝ} {B : ℝ} (_hB : 0 ≤ B) (hc : ∀ j, |c j| ≤ B) (t : ℝ) :
    Summable (fun j : ℕ => (c j / (j.factorial : ℝ)) * t ^ j) := by
  refine Summable.of_norm_bounded (g := fun j => B * (|t| ^ j / (j.factorial : ℝ)))
    ((summable_abs_pow_div_factorial t).mul_left B) fun j => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
  have h1 : |c j| / (j.factorial : ℝ) * |t| ^ j = |c j| * (|t| ^ j / (j.factorial : ℝ)) := by ring
  rw [h1]
  exact mul_le_mul_of_nonneg_right (hc j) (by positivity)

lemma summable_expReal (t : ℝ) :
    Summable (fun j : ℕ => (1 / (j.factorial : ℝ)) * t ^ j) :=
  summable_expSeries zero_le_one (fun _ => by norm_num) t

lemma expSeries_zero (c : ℕ → ℝ) : expSeries c 0 = c 0 := by
  unfold expSeries
  rw [tsum_eq_single 0]
  · simp
  · intro j hj; simp [zero_pow hj]

lemma expReal_zero : expReal 0 = 1 := expSeries_zero _

lemma one_le_expReal {t : ℝ} (ht : 0 ≤ t) : 1 ≤ expReal t := by
  unfold expReal expSeries
  have h0 : (1 : ℝ) = (1 / ((0 : ℕ).factorial : ℝ)) * t ^ 0 := by simp
  conv_lhs => rw [h0]
  exact (summable_expReal t).le_tsum 0 fun j _ => by positivity

lemma expReal_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : expReal a ≤ expReal b := by
  unfold expReal expSeries
  refine (summable_expReal a).tsum_le_tsum (fun j => ?_) (summable_expReal b)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab j) (by positivity)

lemma abs_expSeries_le {c : ℕ → ℝ} {B : ℝ} (_hB : 0 ≤ B) (hc : ∀ j, |c j| ≤ B) (t : ℝ) :
    |expSeries c t| ≤ B * expReal |t| := by
  unfold expReal; unfold expSeries
  have hterm : ∀ j : ℕ,
    ‖(c j / (j.factorial : ℝ)) * t ^ j‖ ≤ B * ((1 / (j.factorial : ℝ)) * |t| ^ j) := by
    intro j
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
    have h1 : |c j| / (j.factorial : ℝ) * |t| ^ j = |c j| * ((1 / (j.factorial : ℝ)) * |t| ^ j) :=
      by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right (hc j) (by positivity)
  have hs_rhs : Summable (fun j : ℕ => B * ((1 / (j.factorial : ℝ)) * |t| ^ j)) :=
    (summable_expReal |t|).mul_left B
  have hs_norm : Summable (fun j : ℕ => ‖(c j / (j.factorial : ℝ)) * t ^ j‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hs_rhs
  rw [← Real.norm_eq_abs, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hs_norm).trans (hs_norm.tsum_le_tsum hterm hs_rhs)

lemma expReal_one_lt_three : expReal 1 < 3 := by
  have h2pow : ∀ k : ℕ, 2 ^ k ≤ (k + 1).factorial := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Nat.factorial_succ]
      exact Nat.mul_le_mul (by omega) ih
  let g : ℕ → ℝ := fun j => if j = 0 then 1 else (1 / 2 : ℝ) ^ (j - 1)
  have hg_sum : Summable g := by
    rw [← summable_nat_add_iff 1]
    have heq : (fun k : ℕ => g (k + 1)) = fun k : ℕ => (1 / 2 : ℝ) ^ k := by
      ext k; simp [g]
    rw [heq]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hg_tsum : ∑' j : ℕ, g j = 3 := by
    rw [hg_sum.tsum_eq_zero_add]
    have heq : (fun k : ℕ => g (k + 1)) = fun k : ℕ => (1 / 2 : ℝ) ^ k := by
      ext k; simp [g]
    rw [heq, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    simp [g]; norm_num
  have hle : ∀ j : ℕ, (1 / (j.factorial : ℝ)) * (1 : ℝ) ^ j ≤ g j := by
    intro j
    cases j with
    | zero => simp [g]
    | succ k =>
      simp only [one_pow, mul_one, g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, one_div]
      rw [inv_pow]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hcast : (2 : ℝ) ^ k ≤ ((k + 1).factorial : ℝ) := by exact_mod_cast h2pow k
      exact inv_anti₀ hpos hcast
  have hlt3 : (1 / ((3 : ℕ).factorial : ℝ)) * (1 : ℝ) ^ 3 < g 3 := by
    simp only [g, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.factorial]
    norm_num
  rw [← hg_tsum]
  unfold expReal expSeries
  exact (summable_expReal 1).tsum_lt_tsum (i := 3) hle hlt3 hg_sum

/-- Every bounded-coefficient `expSeries c` has an entire power series on `ℝ`. -/
lemma hasFPowerSeriesOnBall_expSeries {c : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ j, |c j| ≤ B) :
    HasFPowerSeriesOnBall (expSeries c)
      (FormalMultilinearSeries.ofScalars ℝ (fun j => c j / (j.factorial : ℝ))) 0 ⊤ := by
  let p := FormalMultilinearSeries.ofScalars ℝ (fun j => c j / (j.factorial : ℝ))
  have hrad : p.radius = ⊤ := by
    by_contra hne
    have hlt : p.radius < ⊤ := lt_top_iff_ne_top.mpr hne
    obtain ⟨r, hr1, _⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    have hs : Summable (fun j : ℕ => ‖p j‖ * (r : ℝ) ^ j) := by
      refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
        ((summable_abs_pow_div_factorial (r : ℝ)).mul_left B)
      simp only [p, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, abs_div,
        Nat.abs_cast, abs_of_nonneg (NNReal.coe_nonneg r)]
      have h1 : |c j| / (j.factorial : ℝ) * (r : ℝ) ^ j =
          |c j| * ((r : ℝ) ^ j / (j.factorial : ℝ)) := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right (hc j) (by positivity)
    have hle : (r : ℝ≥0∞) ≤ p.radius := FormalMultilinearSeries.le_radius_of_summable_norm p hs
    exact not_le_of_gt hr1 hle
  refine ⟨by rw [hrad], by simp, fun {y} _ => ?_⟩
  simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  exact (summable_expSeries hB hc y).hasSum

lemma analyticOnNhd_expSeries {c : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hc : ∀ j, |c j| ≤ B) :
    AnalyticOnNhd ℝ (expSeries c) Set.univ :=
  fun t _ => (hasFPowerSeriesOnBall_expSeries hB hc).analyticAt_of_mem (by simp)

lemma analyticOnNhd_expReal : AnalyticOnNhd ℝ expReal Set.univ :=
  analyticOnNhd_expSeries zero_le_one fun _ => by norm_num

/-- Elementary quadratic remainder bound for the binomial expansion of `(t + h)^(m+2)`. -/
lemma pow_taylor_rem_bound (m : ℕ) (t h : ℝ) :
    |(t + h) ^ (m + 2) - t ^ (m + 2) - ((m + 2 : ℕ) : ℝ) * t ^ (m + 1) * h| ≤
      ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (|t| + |h|) ^ m * h ^ 2 := by
  induction m with
  | zero =>
    have hid : (t + h) ^ 2 - t ^ 2 - ((2 : ℕ) : ℝ) * t ^ 1 * h = h ^ 2 := by push_cast; ring
    rw [show 0 + 2 = 2 by rfl, show 0 + 1 = 1 by rfl, hid, abs_of_nonneg (sq_nonneg h)]
    push_cast; nlinarith [sq_nonneg h]
  | succ m ih =>
    have hid : (t + h) ^ (m + 3) - t ^ (m + 3) - ((m + 3 : ℕ) : ℝ) * t ^ (m + 2) * h =
        (t + h) * ((t + h) ^ (m + 2) - t ^ (m + 2) - ((m + 2 : ℕ) : ℝ) * t ^ (m + 1) * h) +
        ((m + 2 : ℕ) : ℝ) * t ^ (m + 1) * h ^ 2 := by
      push_cast; ring
    rw [show m + 1 + 2 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega, hid]
    have hth : |t + h| ≤ |t| + |h| := abs_add_le t h
    have htpow : |t| ^ (m + 1) ≤ (|t| + |h|) ^ (m + 1) :=
      pow_le_pow_left₀ (abs_nonneg t) (le_add_of_nonneg_right (abs_nonneg h)) (m + 1)
    calc |(t + h) * ((t + h) ^ (m + 2) - t ^ (m + 2) - ((m + 2 : ℕ) : ℝ) * t ^ (m + 1) * h) +
            ((m + 2 : ℕ) : ℝ) * t ^ (m + 1) * h ^ 2|
        ≤ |(t + h) * ((t + h) ^ (m + 2) - t ^ (m + 2) - ((m + 2 : ℕ) : ℝ) * t ^ (m + 1) * h)| +
          |((m + 2 : ℕ) : ℝ) * t ^ (m + 1) * h ^ 2| := abs_add_le _ _
      _ = |t + h| * |(t + h) ^ (m + 2) - t ^ (m + 2) - ((m + 2 : ℕ) : ℝ) * t ^ (m + 1) * h| +
          ((m + 2 : ℕ) : ℝ) * |t| ^ (m + 1) * h ^ 2 := by
            rw [abs_mul, abs_mul, abs_mul, abs_pow, Nat.abs_cast,
              abs_of_nonneg (sq_nonneg h)]
      _ ≤ (|t| + |h|) * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (|t| + |h|) ^ m * h ^ 2) +
          ((m + 2 : ℕ) : ℝ) * (|t| + |h|) ^ (m + 1) * h ^ 2 := by
            refine add_le_add (mul_le_mul hth ih (abs_nonneg _) (by positivity)) ?_
            have hnn : 0 ≤ ((m + 2 : ℕ) : ℝ) * h ^ 2 := by positivity
            have h1 : ((m + 2 : ℕ) : ℝ) * |t| ^ (m + 1) * h ^ 2 =
                ((m + 2 : ℕ) : ℝ) * h ^ 2 * |t| ^ (m + 1) := by ring
            have h2 : ((m + 2 : ℕ) : ℝ) * (|t| + |h|) ^ (m + 1) * h ^ 2 =
                ((m + 2 : ℕ) : ℝ) * h ^ 2 * (|t| + |h|) ^ (m + 1) := by ring
            rw [h1, h2]; exact mul_le_mul_of_nonneg_left htpow hnn
      _ = ((m + 2 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * (|t| + |h|) ^ (m + 1) * h ^ 2 := by
            rw [pow_succ']; push_cast; ring
      _ ≤ ((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * (|t| + |h|) ^ (m + 1) * h ^ 2 := by
            have hle : ((m + 2 : ℕ) : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast (by
              omega : m + 2 ≤ m + 3)
            have hnn : 0 ≤ ((m + 2 : ℕ) : ℝ) * (|t| + |h|) ^ (m + 1) * h ^ 2 := by positivity
            nlinarith

/-- Termwise differentiation of `expSeries c` for bounded coefficients `c`. -/
lemma hasDerivAt_expSeries {c : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hc : ∀ j, |c j| ≤ B) (t : ℝ) :
    HasDerivAt (expSeries c) (expSeries (fun j => c (j + 1)) t) t := by
  let L := expSeries (fun j => c (j + 1)) t
  have hrem : ∀ h : ℝ, |h| ≤ 1 →
      |expSeries c (t + h) - expSeries c t - h * L| ≤ (B * expReal (|t| + 1)) * h ^ 2 := by
    intro h hh
    have hs1 := summable_expSeries hB hc (t + h)
    have hs2 := summable_expSeries hB hc t
    have hs3 := summable_expSeries hB (fun j => hc (j + 1)) t
    have hs1_1 :
      Summable (fun j : ℕ => (c (j + 1) / ((j + 1).factorial : ℝ)) * (t + h) ^ (j + 1)) :=
      hs1.comp_injective (add_left_injective 1)
    have hs2_1 : Summable (fun j : ℕ => (c (j + 1) / ((j + 1).factorial : ℝ)) * t ^ (j + 1)) :=
      hs2.comp_injective (add_left_injective 1)
    have hs1_2 :
      Summable (fun m : ℕ => (c (m + 2) / ((m + 2).factorial : ℝ)) * (t + h) ^ (m + 2)) :=
      hs1.comp_injective (add_left_injective 2)
    have hs2_2 : Summable (fun m : ℕ => (c (m + 2) / ((m + 2).factorial : ℝ)) * t ^ (m + 2)) :=
      hs2.comp_injective (add_left_injective 2)
    have hs3_1 : Summable (fun m : ℕ => (c (m + 2) / ((m + 1).factorial : ℝ)) * t ^ (m + 1)) :=
      hs3.comp_injective (add_left_injective 1)
    have heq1 : expSeries c (t + h) =
        c 0 + c 1 * (t + h) + ∑' m : ℕ,
          (c (m + 2) / ((m + 2).factorial : ℝ)) * (t + h) ^ (m + 2) := by
      unfold expSeries
      rw [hs1.tsum_eq_zero_add, hs1_1.tsum_eq_zero_add]; simp [add_assoc]
    have heq2 : expSeries c t =
        c 0 + c 1 * t + ∑' m : ℕ, (c (m + 2) / ((m + 2).factorial : ℝ)) * t ^ (m + 2) := by
      unfold expSeries
      rw [hs2.tsum_eq_zero_add, hs2_1.tsum_eq_zero_add]; simp [add_assoc]
    have heq3 : h * L =
        h * c 1 + ∑' m : ℕ, h * ((c (m + 2) / ((m + 1).factorial : ℝ)) * t ^ (m + 1)) := by
      change h * expSeries (fun j => c (j + 1)) t = _
      unfold expSeries
      rw [hs3.tsum_eq_zero_add, mul_add, tsum_mul_left]; simp
    have hdiff : expSeries c (t + h) - expSeries c t - h * L =
        ∑' m : ℕ, (c (m + 2) / ((m + 2).factorial : ℝ)) *
          ((t + h) ^ (m + 2) - t ^ (m + 2) - ((m + 2 : ℕ) : ℝ) * t ^ (m + 1) * h) := by
      rw [heq1, heq2, heq3]
      have hcancel :
        (c 0 + c 1 * (t + h) + ∑' m, (c (m + 2) / ((m + 2).factorial : ℝ)) * (t + h) ^ (m + 2)) -
          (c 0 + c 1 * t + ∑' m, (c (m + 2) / ((m + 2).factorial : ℝ)) * t ^ (m + 2)) -
          (h * c 1 + ∑' m, h * ((c (m + 2) / ((m + 1).factorial : ℝ)) * t ^ (m + 1))) =
          ((∑' m, (c (m + 2) / ((m + 2).factorial : ℝ)) * (t + h) ^ (m + 2)) -
           (∑' m, (c (m + 2) / ((m + 2).factorial : ℝ)) * t ^ (m + 2))) -
          (∑' m, h * ((c (m + 2) / ((m + 1).factorial : ℝ)) * t ^ (m + 1))) := by ring
      rw [hcancel, ← hs1_2.tsum_sub hs2_2, ← (hs1_2.sub hs2_2).tsum_sub (hs3_1.mul_left h)]
      refine tsum_congr fun m => ?_
      have hfac : ((m + 2).factorial : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hm1 : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
      rw [hfac]; field_simp
    rw [hdiff]
    have hterm_le : ∀ m : ℕ,
        ‖(c (m + 2) / ((m + 2).factorial : ℝ)) *
          ((t + h) ^ (m + 2) - t ^ (m + 2) - ((m + 2 : ℕ) : ℝ) * t ^ (m + 1) * h)‖ ≤
        (B * h ^ 2) * ((1 / (m.factorial : ℝ)) * (|t| + 1) ^ m) := by
      intro m
      rw [Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_cast]
      have hfac : ((m + 2).factorial : ℝ) =
          ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, mul_assoc]
      have hrem_m := pow_taylor_rem_bound m t h
      have hth1 : (|t| + |h|) ^ m ≤ (|t| + 1) ^ m :=
        pow_le_pow_left₀ (by positivity) (by linarith) m
      calc |c (m + 2)| / ((m + 2).factorial : ℝ) *
              |(t + h) ^ (m + 2) - t ^ (m + 2) - ((m + 2 : ℕ) : ℝ) * t ^ (m + 1) * h|
          ≤ (B / ((m + 2).factorial : ℝ)) *
              (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (|t| + |h|) ^ m * h ^ 2) := by
            exact mul_le_mul (div_le_div_of_nonneg_right (hc _) (Nat.cast_nonneg _))
              hrem_m (abs_nonneg _) (by positivity)
        _ ≤ (B / ((m + 2).factorial : ℝ)) *
              (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (|t| + 1) ^ m * h ^ 2) := by
            have hnn : 0 ≤ (B / ((m + 2).factorial : ℝ)) *
                (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) * h ^ 2 := by positivity
            have h1 : (B / ((m + 2).factorial : ℝ)) *
                (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (|t| + |h|) ^ m * h ^ 2) =
                ((B / ((m + 2).factorial : ℝ)) * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) * h ^ 2) *
                  (|t| + |h|) ^ m := by ring
            have h2 : (B / ((m + 2).factorial : ℝ)) *
                (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (|t| + 1) ^ m * h ^ 2) =
                ((B / ((m + 2).factorial : ℝ)) * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) * h ^ 2) *
                  (|t| + 1) ^ m := by ring
            rw [h1, h2]; exact mul_le_mul_of_nonneg_left hth1 hnn
        _ = (B * h ^ 2) * ((1 / (m.factorial : ℝ)) * (|t| + 1) ^ m) := by
            rw [hfac]
            have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
            have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
            field_simp
    have hs_rhs : Summable (fun m : ℕ => (B * h ^ 2) * ((1 / (m.factorial : ℝ)) * (|t| + 1) ^ m)) :=
      (summable_expReal (|t| + 1)).mul_left _
    have hs_lhs_norm : Summable (fun m : ℕ => ‖(c (m + 2) / ((m + 2).factorial : ℝ)) *
        ((t + h) ^ (m + 2) - t ^ (m + 2) - ((m + 2 : ℕ) : ℝ) * t ^ (m + 1) * h)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hs_rhs
    rw [← Real.norm_eq_abs]
    calc ‖∑' m : ℕ, (c (m + 2) / ((m + 2).factorial : ℝ)) *
            ((t + h) ^ (m + 2) - t ^ (m + 2) - ((m + 2 : ℕ) : ℝ) * t ^ (m + 1) * h)‖
        ≤ ∑' m : ℕ, ‖(c (m + 2) / ((m + 2).factorial : ℝ)) *
            ((t + h) ^ (m + 2) - t ^ (m + 2) - ((m + 2 : ℕ) : ℝ) * t ^ (m + 1) * h)‖ :=
          norm_tsum_le_tsum_norm hs_lhs_norm
      _ ≤ ∑' m : ℕ, (B * h ^ 2) * ((1 / (m.factorial : ℝ)) * (|t| + 1) ^ m) :=
          hs_lhs_norm.tsum_le_tsum hterm_le hs_rhs
      _ = (B * h ^ 2) * expReal (|t| + 1) := by rw [tsum_mul_left]; rfl
      _ = (B * expReal (|t| + 1)) * h ^ 2 := by ring
  rw [hasDerivAt_iff_tendsto]
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C : ℝ := B * expReal (|t| + 1) + 1
  have hC_pos : 0 < C := by
    have : 1 ≤ expReal (|t| + 1) := one_le_expReal (by positivity)
    have : 0 ≤ B * expReal (|t| + 1) := mul_nonneg hB (by linarith)
    linarith
  have hδ_pos : 0 < min 1 (ε / C) := lt_min zero_lt_one (div_pos hε hC_pos)
  rw [Metric.eventually_nhds_iff]
  refine ⟨min 1 (ε / C), hδ_pos, fun x hx => ?_⟩
  rw [Real.dist_eq] at hx ⊢
  simp only [sub_zero, Real.norm_eq_abs, smul_eq_mul]
  have hxt_le1 : |x - t| ≤ 1 := (lt_of_lt_of_le hx (min_le_left _ _)).le
  have hxt_lt : |x - t| < ε / C := lt_of_lt_of_le hx (min_le_right _ _)
  have hval := hrem (x - t) hxt_le1
  have hadd : t + (x - t) = x := by ring
  rw [hadd] at hval
  rw [abs_of_nonneg (by positivity)]
  by_cases hxt0 : x - t = 0
  · rw [hxt0]; simpa using hε
  · have hpos : 0 < |x - t| := abs_pos.mpr hxt0
    calc |x - t|⁻¹ * |expSeries c x - expSeries c t - (x - t) * L|
        ≤ |x - t|⁻¹ * ((B * expReal (|t| + 1)) * (x - t) ^ 2) :=
          mul_le_mul_of_nonneg_left hval (by positivity)
      _ = (B * expReal (|t| + 1)) * |x - t| := by
          rw [← sq_abs]; field_simp
      _ ≤ C * |x - t| := mul_le_mul_of_nonneg_right (by linarith) hpos.le
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hxt_lt hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'

lemma deriv_expSeries {c : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hc : ∀ j, |c j| ≤ B) :
    deriv (expSeries c) = expSeries (fun j => c (j + 1)) :=
  funext fun t => (hasDerivAt_expSeries hB hc t).deriv

lemma iterate_deriv_expSeries {c : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hc : ∀ j, |c j| ≤ B) (m : ℕ) :
    deriv^[m] (expSeries c) = expSeries (fun j => c (j + m)) := by
  induction m generalizing c with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, deriv_expSeries hB hc, ih (fun j => hc (j + 1))]
    exact congrArg expSeries (funext fun j => congrArg c (Nat.add_assoc j m 1))

lemma hasDerivAt_expReal (t : ℝ) : HasDerivAt expReal (expReal t) t :=
  hasDerivAt_expSeries zero_le_one (fun _ => by norm_num) t

lemma deriv_expReal : deriv expReal = expReal :=
  funext fun t => (hasDerivAt_expReal t).deriv

/-- The closed unit cube `[0, 1]^s` in `Fin s → ℝ`. -/
def unitCube (s : ℕ) : Set (Fin s → ℝ) :=
  Set.univ.pi fun _ : Fin s => Set.Icc (0 : ℝ) 1

lemma measurableSet_unitCube (s : ℕ) : MeasurableSet (unitCube s) := by
  have heq : unitCube s = ⋂ b : Fin s, (fun y : Fin s → ℝ => y b) ⁻¹' Set.Icc (0 : ℝ) 1 := by
    ext y; simp only [unitCube, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_iInter,
      Set.mem_preimage]
  rw [heq]; exact MeasurableSet.iInter fun b => (measurable_pi_apply b) (measurableSet_Icc_real 0 1)

/-- Partial derivative of `g : (Fin s → ℝ) → ℝ` in coordinate `b`. -/
noncomputable def partialDeriv {s : ℕ} (b : Fin s) (g : (Fin s → ℝ) → ℝ)
    (x : Fin s → ℝ) : ℝ :=
  fderiv ℝ g x (Pi.single b 1)

/-- Mixed partial derivative `∂^κ f` of multi-index order `κ : Fin s → ℕ`. -/
noncomputable def mixedPartialDeriv {s : ℕ} (κ : Fin s → ℕ)
    (f : (Fin s → ℝ) → ℝ) : (Fin s → ℝ) → ℝ :=
  (List.finRange s).foldr (fun b g => (partialDeriv b)^[κ b] g) f


end SolveAll.QMCConfidenceIntervalsNoEnvelope

end

end Papers.qmc_ci_bounds
