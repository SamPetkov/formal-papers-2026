module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Two-Sided Non-Asymptotic Kraft Duality and Adaptive Minimax Testing over
Noncompact and Anisotropic Sobolev Classes",
Hexagon 2612.01046v1 (2 December 2026), https://hexagonmath.org/2612.01046v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/adaptive-minimax-testing-lean/tree/fb61616fd1f7e02d471cc3955397adea2d097ef3
-/

public import Papers.adaptive_minimax_testing.Part07

/-!
# Two-Sided Non-Asymptotic Kraft Duality and Adaptive Minimax Testing over Noncompact and
Anisotropic Sobolev Classes (Part 8)

Part 8 of 19 of the Lean 4 formalization of Hexagon `2612.01046v1`.
-/

namespace Papers.adaptive_minimax_testing

@[expose] public section

open scoped BigOperators ENNReal Topology
open Filter Set Finset
namespace SolveAll.AdaptiveMinimaxNonparametricTesting
section StatisticalEngines

/-- **Lemma L4 (Part 2 — Disjoint-Block Rademacher Le Cam Inequality):**
For any pairwise disjoint nonempty blocks `R_m` (`m ∈ M`), positive radii `ρ_m`, and any measurable
randomized test `ψ : (ι → ℝ) → [0, 1]` with Type I `≤ α` and Type II `≤ β` across all Rademacher
vertices
(`α + β < 1`), we have
`∑ m ∈ M, (exp(min(n² ρ_m⁴ / (2 |R_m|), n ρ_m²)) - 1)⁻¹ ≤ (4 (1 - α - β)²)⁻¹`. -/
theorem disjoint_block_rademacher_le_cam {ι μ : Type*} [Countable ι] [DecidableEq ι]
    {n α β : ℝ} (hn : 0 < n) (hαβ : α + β < 1)
    {M : Finset μ} (hM : M.Nonempty)
    (R : μ → Finset ι) (hR_ne : ∀ m ∈ M, (R m).Nonempty)
    (hR_disj : Set.PairwiseDisjoint (M : Set μ) R)
    (ρ : μ → ℝ) (hρ : ∀ m ∈ M, 0 < ρ m)
    {ψ : (ι → ℝ) → ℝ} (hψm : Measurable ψ) (hψ0 : ∀ y, 0 ≤ ψ y) (hψ1 : ∀ y, ψ y ≤ 1)
    (hI : expectTest (seqMeasure n 0) ψ ≤ α)
    (hII : ∀ m ∈ M, ∀ σ : R m → Bool,
      expectTest (seqMeasure n (radVec (R m) (ρ m) σ)) (fun y => 1 - ψ y) ≤ β) :
    ∑ m ∈ M, (rexp (min (n ^ 2 * (ρ m) ^ 4 / (2 * ((R m).card : ℝ))) (n * (ρ m) ^ 2)) - 1)⁻¹ ≤
      (4 * (1 - α - β) ^ 2)⁻¹ := by
  classical
  let v : μ → ℝ := fun m => (rcosh (n * (ρ m) ^ 2 / ((R m).card : ℝ))) ^ (R m).card - 1
  have hv_pos : ∀ m ∈ M, 0 < v m := by
    intro m hm
    dsimp only [v]
    have hK : (0 : ℝ) < ((R m).card : ℝ) := by exact_mod_cast (hR_ne m hm).card_pos
    have harg : n * (ρ m) ^ 2 / ((R m).card : ℝ) ≠ 0 :=
      (div_pos (mul_pos hn (sq_pos_of_pos (hρ m hm))) hK).ne'
    have hgt : 1 < rcosh (n * (ρ m) ^ 2 / ((R m).card : ℝ)) := one_lt_rcosh_of_ne_zero harg
    have hpow : 1 < (rcosh (n * (ρ m) ^ 2 / ((R m).card : ℝ))) ^ (R m).card :=
      one_lt_pow₀ hgt (hR_ne m hm).card_pos.ne'
    linarith
  let V := ∑ m ∈ M, (v m)⁻¹
  have hV_pos : 0 < V := Finset.sum_pos (fun m hm => inv_pos.mpr (hv_pos m hm)) hM
  let w : μ → ℝ := fun m => (v m)⁻¹ / V
  have hw_pos : ∀ m ∈ M, 0 < w m := fun m hm => div_pos (inv_pos.mpr (hv_pos m hm)) hV_pos
  have hw_sum : ∑ m ∈ M, w m = 1 := by
    dsimp only [w]; simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, mul_inv_cancel₀ hV_pos.ne']
  let Lπ : (ι → ℝ) → ℝ := fun y => ∑ m ∈ M, w m * blockLR n (R m) (ρ m) y
  have hLπ_nn : ∀ y, 0 ≤ Lπ y :=
    fun y => Finset.sum_nonneg fun m hm => mul_nonneg (hw_pos m hm).le (blockLR_nonneg _ _ _ _)
  have hLπ_m : Measurable Lπ :=
    measurable_finset_sum_real M _ fun m _ => measurable_const_mul_real _ (measurable_blockLR n _ _)
  -- Step 1: `∫ L_π dℙ_0 = 1`
  have hLπ_mean : lintegral (seqMeasure n 0) (fun y => ENNReal.ofReal (Lπ y)) = 1 := by
    have hfn : (fun y => ENNReal.ofReal (Lπ y)) =
        fun y => ∑ m ∈ M, ENNReal.ofReal (w m) * ENNReal.ofReal (blockLR n (R m) (ρ m) y) := by
      ext y; dsimp only [Lπ]
      rw [ENNReal.ofReal_sum_of_nonneg fun m hm =>
        mul_nonneg (hw_pos m hm).le (blockLR_nonneg _ _ _ _)]
      refine Finset.sum_congr rfl fun m hm => ENNReal.ofReal_mul (hw_pos m hm).le
    rw [hfn, lintegral_finset_sum (seqMeasure n 0) M _ (fun m hm => by
      have : (fun y => ENNReal.ofReal (w m) * ENNReal.ofReal (blockLR n (R m) (ρ m) y)) =
          fun y => ENNReal.ofReal (w m * blockLR n (R m) (ρ m) y) := by
        ext y; rw [ENNReal.ofReal_mul (hw_pos m hm).le]
      rw [this];
        exact measurable_ofReal_comp (measurable_const_mul_real _ (measurable_blockLR n _ _)))]
    have hterm : ∀ m ∈ M,
      lintegral (seqMeasure n 0) (fun y =>
      ENNReal.ofReal (w m) * ENNReal.ofReal (blockLR n (R m) (ρ m) y)) =
        ENNReal.ofReal (w m) := fun m hm => by
      rw [lintegral_const_mul (seqMeasure n 0) _
        (measurable_ofReal_comp (measurable_blockLR n _ _)),
        lintegral_blockLR_eq_one hn (R m) (ρ m), mul_one]
    rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg (fun m hm => (hw_pos m hm).le),
      hw_sum, ENNReal.ofReal_one]
  -- Step 2: `∫ L_π² dℙ_0 = 1 + V⁻¹`
  have hLπ_sq : lintegral (seqMeasure n 0) (fun y => ENNReal.ofReal ((Lπ y) ^ 2)) =
    ENNReal.ofReal (1 + V⁻¹) := by
    have hfn : (fun y => ENNReal.ofReal ((Lπ y) ^ 2)) =
        fun y => ∑ p ∈ M ×ˢ M, ENNReal.ofReal (w p.1 * w p.2) *
          ENNReal.ofReal (blockLR n (R p.1) (ρ p.1) y * blockLR n (R p.2) (ρ p.2) y) := by
      ext y; dsimp only [Lπ]
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_product',
        ENNReal.ofReal_sum_of_nonneg (fun p hp => by
          have hp' := Finset.mem_product.mp hp
          exact mul_nonneg (mul_nonneg (hw_pos _ hp'.1).le (blockLR_nonneg _ _ _ _))
            (mul_nonneg (hw_pos _ hp'.2).le (blockLR_nonneg _ _ _ _)))]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' := Finset.mem_product.mp hp
      rw [← ENNReal.ofReal_mul (mul_nonneg (hw_pos _ hp'.1).le (hw_pos _ hp'.2).le)]
      congr 1; ring
    rw [hfn, lintegral_finset_sum (seqMeasure n 0) (M ×ˢ M) _ (fun p hp => by
      have hp' := Finset.mem_product.mp hp
      have : (fun y =>
        ENNReal.ofReal (w p.1 * w p.2) *
        ENNReal.ofReal (blockLR n (R p.1) (ρ p.1) y * blockLR n (R p.2) (ρ p.2) y)) =
          fun y => ENNReal.ofReal ((w p.1 * w p.2) *
            (blockLR n (R p.1) (ρ p.1) y * blockLR n (R p.2) (ρ p.2) y)) := by
        ext y; rw [ENNReal.ofReal_mul (mul_nonneg (hw_pos _ hp'.1).le (hw_pos _ hp'.2).le)]
      rw [this]
      exact measurable_ofReal_comp
        (measurable_const_mul_real _
        (measurable_mul_real (measurable_blockLR n _ _) (measurable_blockLR n _ _))))]
    have hterm : ∀ p ∈ M ×ˢ M,
        lintegral (seqMeasure n 0) (fun y => ENNReal.ofReal (w p.1 * w p.2) *
            ENNReal.ofReal (blockLR n (R p.1) (ρ p.1) y * blockLR n (R p.2) (ρ p.2) y)) =
          ENNReal.ofReal (w p.1 * w p.2 * (if p.1 = p.2 then v p.1 + 1 else 1)) := by
      intro p hp
      have hp' := Finset.mem_product.mp hp
      rw [lintegral_const_mul (seqMeasure n 0) _
        (measurable_ofReal_comp
          (measurable_mul_real (measurable_blockLR n _ _) (measurable_blockLR n _ _)))]
      by_cases heq : p.1 = p.2
      · rw [ite_eq_left heq]
        have hsq :
          (fun y => ENNReal.ofReal (blockLR n (R p.1) (ρ p.1) y * blockLR n (R p.2) (ρ p.2) y)) =
            fun y => ENNReal.ofReal ((blockLR n (R p.1) (ρ p.1) y) ^ 2) := by
          ext y; rw [heq, sq]
        rw [hsq, lintegral_blockLR_sq hn (hR_ne p.1 hp'.1),
          ← ENNReal.ofReal_mul (mul_nonneg (hw_pos _ hp'.1).le (hw_pos _ hp'.2).le)]
        congr 1; dsimp only [v]; ring
      · rw [ite_eq_right heq, lintegral_blockLR_mul_disjoint hn (hR_disj hp'.1 hp'.2 heq), mul_one,
          mul_one]
    rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg (fun p hp => by
      have hp' := Finset.mem_product.mp hp
      refine mul_nonneg (mul_nonneg (hw_pos _ hp'.1).le (hw_pos _ hp'.2).le) ?_
      split_ifs
      · linarith [hv_pos p.1 hp'.1]
      · norm_num)]
    congr 1
    have hsplit : ∑ p ∈ M ×ˢ M, w p.1 * w p.2 * (if p.1 = p.2 then v p.1 + 1 else 1) =
        (∑ p ∈ M ×ˢ M, w p.1 * w p.2) + ∑ m ∈ M, (w m) ^ 2 * v m := by
      have hite : ∀ p ∈ M ×ˢ M, w p.1 * w p.2 * (if p.1 = p.2 then v p.1 + 1 else 1) =
          w p.1 * w p.2 + if p.1 = p.2 then w p.1 * w p.2 * v p.1 else 0 := by
        intro p _; split_ifs <;> ring
      rw [Finset.sum_congr rfl hite, Finset.sum_add_distrib]
      congr 1
      rw [← Finset.sum_filter]
      have hdiag : (M ×ˢ M).filter (fun p => p.1 = p.2) = M.image (fun m => (m, m)) := by
        ext ⟨a, b⟩;
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun ⟨⟨ha, _⟩, hab⟩ => ⟨a, ha, rfl, hab⟩, fun ⟨m, hm, h1, h2⟩ =>
          ⟨⟨h1 ▸ hm, h2 ▸ hm⟩, h1.symm.trans h2⟩⟩
      rw [hdiag, Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1)]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hsplit, Finset.sum_product, ← Finset.sum_mul_sum, hw_sum, mul_one]
    congr 1
    have hw2 : ∑ m ∈ M, (w m) ^ 2 * v m = (∑ m ∈ M, (v m)⁻¹) / V ^ 2 := by
      simp_rw [div_eq_mul_inv]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm => ?_
      dsimp only [w]
      have hne := (hv_pos m hm).ne'
      field_simp [hne, hV_pos.ne']
    rw [hw2]
    change V / V ^ 2 = V⁻¹
    field_simp [hV_pos.ne']
  -- Step 3: `∫ (L_π - 1)² dℙ_0 = V⁻¹` via `(L_π - 1)² + 2 L_π = L_π² + 1`
  have hLπ_var : lintegral (seqMeasure n 0) (fun y => ENNReal.ofReal ((Lπ y - 1) ^ 2)) =
    ENNReal.ofReal V⁻¹ := by
    have hid : ∀ y, ENNReal.ofReal ((Lπ y - 1) ^ 2) + 2 * ENNReal.ofReal (Lπ y) =
        ENNReal.ofReal ((Lπ y) ^ 2) + 1 := by
      intro y
      have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal (Lπ y) = ENNReal.ofReal (2 * Lπ y) := by
        rw [ENNReal.ofReal_mul (by norm_num)]; simp
      rw [h2, ← ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg (by norm_num) (hLπ_nn y)),
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (sq_nonneg _) zero_le_one]
      congr 1; ring
    have hint := congr_arg (lintegral (seqMeasure n 0)) (funext hid)
    have hm2 : Measurable (fun y => (2 : ℝ≥0∞) * ENNReal.ofReal (Lπ y)) := by
      have : (fun y => (2 : ℝ≥0∞) * ENNReal.ofReal (Lπ y)) = fun y => ENNReal.ofReal (2 * Lπ y) :=
        by
        ext y; rw [ENNReal.ofReal_mul (by norm_num)]; simp
      rw [this]; exact measurable_ofReal_comp (measurable_const_mul_real 2 hLπ_m)
    rw [lintegral_add (seqMeasure n 0)
      (measurable_ofReal_comp (measurable_sq_real (measurable_sub_real hLπ_m measurable_const)))
      hm2,
      lintegral_add (seqMeasure n 0) (measurable_ofReal_comp (measurable_sq_real hLπ_m))
        measurable_const,
      lintegral_const_mul (seqMeasure n 0) 2 (measurable_ofReal_comp hLπ_m),
      hLπ_mean, mul_one, hLπ_sq, lintegral_const] at hint
    have h2eq : ENNReal.ofReal (1 + V⁻¹) + 1 = ENNReal.ofReal V⁻¹ + 2 := by
      rw [ENNReal.ofReal_add zero_le_one (inv_nonneg.mpr hV_pos.le), ENNReal.ofReal_one]
      have : (1 : ℝ≥0∞) + 1 = 2 := by norm_num
      rw [add_comm (1 : ℝ≥0∞) (ENNReal.ofReal V⁻¹), add_assoc, this]
    rw [h2eq] at hint
    exact (ENNReal.add_left_inj (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mp hint
  -- Step 4: `1 - β ≤ ∫ ψ L_π dℙ_0` via Lemma L4 Part 1 averaged over `σ` and `w_m`
  have hψL_ge : 1 - β ≤
    (lintegral (seqMeasure n 0) (fun y => ENNReal.ofReal (ψ y * Lπ y))).toReal := by
    have h1mβ : ∀ m ∈ M,
      1 - β ≤ (lintegral (seqMeasure n 0) (fun y =>
      ENNReal.ofReal (ψ y * blockLR n (R m) (ρ m) y))).toReal := by
      intro m hm
      have hfn : (fun y => ENNReal.ofReal (ψ y * blockLR n (R m) (ρ m) y)) =
          fun y => ENNReal.ofReal ((2 : ℝ) ^ (R m).card)⁻¹ *
            ∑ σ : R m →
              Bool, ENNReal.ofReal (ψ y * likelihoodRatio n (R m) (radVec (R m) (ρ m) σ) y) := by
        ext y; unfold blockLR
        rw [← mul_assoc, mul_comm (ψ y), mul_assoc, Finset.mul_sum, ENNReal.ofReal_mul (by
          positivity),
          ENNReal.ofReal_sum_of_nonneg fun σ _ =>
            mul_nonneg (hψ0 y) (likelihoodRatio_nonneg _ _ _ _)]
      have hms :
        Measurable (fun y =>
        ∑ σ : R m →
        Bool, ENNReal.ofReal (ψ y * likelihoodRatio n (R m) (radVec (R m) (ρ m) σ) y)) := by
        have : (fun y =>
          ∑ σ : R m →
          Bool, ENNReal.ofReal (ψ y * likelihoodRatio n (R m) (radVec (R m) (ρ m) σ) y)) =
            fun y => ENNReal.ofReal (∑ σ : R m →
              Bool, ψ y * likelihoodRatio n (R m) (radVec (R m) (ρ m) σ) y) := by
          ext y; exact (ENNReal.ofReal_sum_of_nonneg fun σ _ =>
            mul_nonneg (hψ0 y) (likelihoodRatio_nonneg _ _ _ _)).symm
        rw [this]
        exact measurable_ofReal_comp (measurable_finset_sum_real Finset.univ _ fun σ _ =>
          measurable_mul_real hψm (measurable_likelihoodRatio n (R m) _))
      have heq_m :
        lintegral (seqMeasure n 0) (fun y => ENNReal.ofReal (ψ y * blockLR n (R m) (ρ m) y)) =
          ENNReal.ofReal ((2 : ℝ) ^ (R m).card)⁻¹ *
            ∑ σ : R m →
              Bool, lintegral (seqMeasure n 0) (fun y =>
              ENNReal.ofReal (ψ y * likelihoodRatio n (R m) (radVec (R m) (ρ m) σ) y)) := by
        rw [hfn, lintegral_const_mul (seqMeasure n 0) _ hms,
          lintegral_finset_sum (seqMeasure n 0) Finset.univ _ (fun σ _ =>
            measurable_ofReal_comp
            (measurable_mul_real hψm (measurable_likelihoodRatio n (R m) _)))]
      rw [heq_m]
      have hσ_ge : ∀ σ : R m → Bool,
          ENNReal.ofReal (1 - β) ≤
            lintegral (seqMeasure n 0) (fun y =>
            ENNReal.ofReal (ψ y * likelihoodRatio n (R m) (radVec (R m) (ρ m) σ) y)) := by
        intro σ
        have hlr :=
          lintegral_seqMeasure_eq_likelihood hn (R m) (fun i hi => radVec_supp (R m) (ρ m) σ hi)
          (measurable_ofReal_comp hψm)
        have hrew :
          (fun y =>
          ENNReal.ofReal (ψ y) *
          ENNReal.ofReal (likelihoodRatio n (R m) (radVec (R m) (ρ m) σ) y)) =
            fun y => ENNReal.ofReal (ψ y * likelihoodRatio n (R m) (radVec (R m) (ρ m) σ) y) := by
          ext y; rw [ENNReal.ofReal_mul (hψ0 y)]
        rw [hrew] at hlr
        rw [← hlr]
        have hβ' := hII m hm σ
        rw [expectTest_one_sub _ hψm hψ0 hψ1] at hβ'
        have hle1 :
          lintegral (seqMeasure n (radVec (R m) (ρ m) σ)) (fun y => ENNReal.ofReal (ψ y)) ≤ 1 :=
          (lintegral_mono _ fun y =>
            by simpa using ENNReal.ofReal_le_ofReal (hψ1 y)).trans (lintegral_const _ 1).le
        rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle1)]
        exact ENNReal.ofReal_le_ofReal (by unfold expectTest at hβ'; linarith)
      have hsum_ge : ENNReal.ofReal (1 - β) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (R m).card)⁻¹ *
            ∑ σ : R m →
              Bool, lintegral (seqMeasure n 0) (fun y =>
              ENNReal.ofReal (ψ y * likelihoodRatio n (R m) (radVec (R m) (ρ m) σ) y)) := by
        calc ENNReal.ofReal (1 - β)
            = ENNReal.ofReal ((2 : ℝ) ^ (R m).card)⁻¹ *
              (((2 : ℝ≥0∞) ^ (R m).card) * ENNReal.ofReal (1 - β)) := by
                rw [← mul_assoc]
                have hinv : ENNReal.ofReal ((2 : ℝ) ^ (R m).card)⁻¹ * ((2 : ℝ≥0∞) ^ (R m).card) =
                  1 := by
                  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
                  simp [ENNReal.inv_mul_cancel (pow_ne_zero _ (by
                    norm_num : (2 : ℝ≥0∞) ≠ 0)) (ENNReal.pow_ne_top (by norm_num))]
                rw [hinv, one_mul]
          _ = ENNReal.ofReal ((2 : ℝ) ^ (R m).card)⁻¹ * ∑ _σ : R m →
            Bool, ENNReal.ofReal (1 - β) := by
                congr 1;
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                  Fintype.card_coe,
                  nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hσ_ge σ) (zero_le)
      have hfin : ENNReal.ofReal ((2 : ℝ) ^ (R m).card)⁻¹ *
            ∑ σ : R m →
              Bool, lintegral (seqMeasure n 0) (fun y =>
              ENNReal.ofReal (ψ y * likelihoodRatio n (R m) (radVec (R m) (ρ m) σ) y)) ≠ ⊤ := by
        rw [← heq_m]
        exact ne_top_of_le_ne_top ENNReal.one_ne_top
          ((lintegral_mono _ fun y => ENNReal.ofReal_le_ofReal (by
            nlinarith [hψ1 y, blockLR_nonneg n (R m) (ρ m) y])).trans
            (lintegral_blockLR_eq_one hn (R m) (ρ m)).le)
      have hto := ENNReal.toReal_mono hfin hsum_ge
      by_cases h1β : 0 ≤ 1 - β
      · rwa [ENNReal.toReal_ofReal h1β] at hto
      · linarith [ENNReal.toReal_nonneg (a := ENNReal.ofReal ((2 : ℝ) ^ (R m).card)⁻¹ *
          ∑ σ : R m →
            Bool, lintegral (seqMeasure n 0) (fun y =>
            ENNReal.ofReal (ψ y * likelihoodRatio n (R m) (radVec (R m) (ρ m) σ) y)))]
    have hfn : (fun y => ENNReal.ofReal (ψ y * Lπ y)) =
        fun y => ∑ m ∈ M, ENNReal.ofReal (w m) * ENNReal.ofReal (ψ y * blockLR n (R m) (ρ m) y) :=
          by
      ext y; dsimp only [Lπ]
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun m hm =>
        mul_nonneg (hψ0 y) (mul_nonneg (hw_pos m hm).le (blockLR_nonneg _ _ _ _))]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [← ENNReal.ofReal_mul (hw_pos m hm).le]; congr 1; ring
    rw [hfn, lintegral_finset_sum (seqMeasure n 0) M _ (fun m hm => by
      have : (fun y => ENNReal.ofReal (w m) * ENNReal.ofReal (ψ y * blockLR n (R m) (ρ m) y)) =
          fun y => ENNReal.ofReal (w m * (ψ y * blockLR n (R m) (ρ m) y)) := by
        ext y; rw [ENNReal.ofReal_mul (hw_pos m hm).le]
      rw [this];
        exact measurable_ofReal_comp
        (measurable_const_mul_real _ (measurable_mul_real hψm (measurable_blockLR n _ _))))]
    have hfin_m : ∀ m ∈ M,
      lintegral (seqMeasure n 0) (fun y => ENNReal.ofReal (ψ y * blockLR n (R m) (ρ m) y)) ≠ ⊤ :=
      fun m _ =>
      ne_top_of_le_ne_top ENNReal.one_ne_top
        ((lintegral_mono _ fun y => ENNReal.ofReal_le_ofReal (by
          nlinarith [hψ1 y, blockLR_nonneg n (R m) (ρ m) y])).trans
          (lintegral_blockLR_eq_one hn (R m) (ρ m)).le)
    rw [ENNReal.toReal_sum (fun m hm => by
      rw [lintegral_const_mul _ _
        (measurable_ofReal_comp (measurable_mul_real hψm (measurable_blockLR n _ _)))]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin_m m hm))]
    calc 1 - β = ∑ m ∈ M, w m * (1 - β) := by rw [← Finset.sum_mul, hw_sum, one_mul]
      _ ≤ ∑ m ∈ M,
        (lintegral (seqMeasure n 0) (fun y =>
        ENNReal.ofReal (w m) * ENNReal.ofReal (ψ y * blockLR n (R m) (ρ m) y))).toReal := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [lintegral_const_mul _ _
            (measurable_ofReal_comp (measurable_mul_real hψm (measurable_blockLR n _ _))),
            ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw_pos m hm).le]
          exact mul_le_mul_of_nonneg_left (h1mβ m hm) (hw_pos m hm).le
  -- Step 5: Pointwise nonnegative Le Cam inequality `2(ψ L_π) + 1 ≤ 2 ψ + |L_π - 1| + L_π` +
  -- Cauchy–Schwarz!
  have hpt : ∀ y, ENNReal.ofReal (2 * (ψ y * Lπ y)) + 1 ≤
      ENNReal.ofReal (2 * ψ y) + ENNReal.ofReal |Lπ y - 1| + ENNReal.ofReal (Lπ y) := by
    intro y
    rw [← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (mul_nonneg (hψ0 y) (hLπ_nn y))) zero_le_one,
      ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (hψ0 y)) (abs_nonneg _),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (by
        norm_num) (hψ0 y)) (abs_nonneg _)) (hLπ_nn y)]
    apply ENNReal.ofReal_le_ofReal
    rcases le_total 1 (Lπ y) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; nlinarith [hψ1 y]
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]; nlinarith [hψ0 y]
  have hm_abs : Measurable (fun y => |Lπ y - 1|) :=
    (continuous_measurable_real continuous_abs).comp (measurable_sub_real hLπ_m measurable_const)
  have hle_int := lintegral_mono (seqMeasure n 0) hpt
  rw [lintegral_add (seqMeasure n 0)
    (measurable_ofReal_comp (measurable_const_mul_real 2 (measurable_mul_real hψm hLπ_m)))
    measurable_const,
    lintegral_add (seqMeasure n 0)
      (measurable_ennreal_add (measurable_ofReal_comp (measurable_const_mul_real 2 hψm))
      (measurable_ofReal_comp hm_abs)) (measurable_ofReal_comp hLπ_m),
    lintegral_add (seqMeasure n 0) (measurable_ofReal_comp (measurable_const_mul_real 2 hψm))
      (measurable_ofReal_comp hm_abs),
    lintegral_const, hLπ_mean] at hle_int
  have h2ψL : lintegral (seqMeasure n 0) (fun y => ENNReal.ofReal (2 * (ψ y * Lπ y))) =
      2 * lintegral (seqMeasure n 0) (fun y => ENNReal.ofReal (ψ y * Lπ y)) := by
    have : (fun y => ENNReal.ofReal (2 * (ψ y * Lπ y))) = fun y =>
      (2 : ℝ≥0∞) * ENNReal.ofReal (ψ y * Lπ y) := by
      ext y; rw [ENNReal.ofReal_mul (by norm_num)]; simp
    rw [this,
      lintegral_const_mul (seqMeasure n 0) 2
      (measurable_ofReal_comp (measurable_mul_real hψm hLπ_m))]
  have h2ψ : lintegral (seqMeasure n 0) (fun y => ENNReal.ofReal (2 * ψ y)) =
      2 * lintegral (seqMeasure n 0) (fun y => ENNReal.ofReal (ψ y)) := by
    have : (fun y => ENNReal.ofReal (2 * ψ y)) = fun y => (2 : ℝ≥0∞) * ENNReal.ofReal (ψ y) := by
      ext y; rw [ENNReal.ofReal_mul (by norm_num)]; simp
    rw [this, lintegral_const_mul (seqMeasure n 0) 2 (measurable_ofReal_comp hψm)]
  rw [h2ψL, h2ψ] at hle_int
  -- Finiteness of all terms in `hle_int`
  have hfin_ψ : lintegral (seqMeasure n 0) (fun y => ENNReal.ofReal (ψ y)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((lintegral_mono _ fun y =>
        by simpa using ENNReal.ofReal_le_ofReal (hψ1 y)).trans (lintegral_const _ 1).le)
  have hfin_abs : lintegral (seqMeasure n 0) (fun y => ENNReal.ofReal |Lπ y - 1|) ≠ ⊤ := by
    have hle : ∀ y, ENNReal.ofReal |Lπ y - 1| ≤ ENNReal.ofReal (Lπ y) + 1 := fun y => by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (hLπ_nn y) zero_le_one]
      apply ENNReal.ofReal_le_ofReal
      rcases le_total 1 (Lπ y) with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith [hLπ_nn y]
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.one_ne_top⟩) ?_
    calc _ ≤ lintegral (seqMeasure n 0) (fun y => ENNReal.ofReal (Lπ y) + 1) := lintegral_mono _ hle
      _ = 1 + 1 := by
        rw [lintegral_add _ (measurable_ofReal_comp hLπ_m) measurable_const, hLπ_mean,
        lintegral_const]
  have hfin_ψL : lintegral (seqMeasure n 0) (fun y => ENNReal.ofReal (ψ y * Lπ y)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((lintegral_mono _ fun y => ENNReal.ofReal_le_ofReal (by
        nlinarith [hψ1 y, hLπ_nn y])).trans hLπ_mean.le)
  have hfin_R : 2 * lintegral (seqMeasure n 0) (fun y => ENNReal.ofReal (ψ y)) +
      lintegral (seqMeasure n 0) (fun y => ENNReal.ofReal |Lπ y - 1|) + 1 ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by
      norm_num) hfin_ψ, hfin_abs⟩, ENNReal.one_ne_top⟩
  have hto := ENNReal.toReal_mono hfin_R hle_int
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) hfin_ψL) ENNReal.one_ne_top,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by
      norm_num) hfin_ψ, hfin_abs⟩) ENNReal.one_ne_top,
    ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) hfin_ψ) hfin_abs,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_one] at hto
  have hL1_ge : 2 * (1 - α - β) ≤
    (lintegral (seqMeasure n 0) (fun y => ENNReal.ofReal |Lπ y - 1|)).toReal := by
    unfold expectTest at hI; linarith
  -- Cauchy–Schwarz (`lintegral_mul_sq_le` with `f = |L_π - 1|`, `g = 1`)
  have hcs :=
    lintegral_mul_sq_le (seqMeasure n 0) hm_abs measurable_const (fun _ => abs_nonneg _) (fun _ =>
    zero_le_one)
    (by simp_rw [sq_abs]; rw [hLπ_var]; exact ENNReal.ofReal_ne_top)
    (by simp [lintegral_const])
  simp_rw [mul_one, sq_abs, one_pow, ENNReal.ofReal_one, lintegral_const, ENNReal.toReal_one,
    mul_one] at hcs
  rw [hLπ_var, ENNReal.toReal_ofReal (inv_nonneg.mpr hV_pos.le)] at hcs
  have hV_le : V ≤ (4 * (1 - α - β) ^ 2)⁻¹ := by
    have h4 : 4 * (1 - α - β) ^ 2 ≤ V⁻¹ := by
      have hsq : (2 * (1 - α - β)) ^ 2 ≤
        (lintegral (seqMeasure n 0) (fun y => ENNReal.ofReal |Lπ y - 1|)).toReal ^ 2 := by
        nlinarith [hαβ]
      linarith
    have hpos4 : 0 < 4 * (1 - α - β) ^ 2 := by nlinarith [hαβ]
    calc V = (V⁻¹)⁻¹ := (inv_inv V).symm
      _ ≤ (4 * (1 - α - β) ^ 2)⁻¹ := inv_anti₀ hpos4 h4
  -- Step 6: Compare `v m ≤ exp(min(n² ρ_m⁴ / (2 K_m), n ρ_m²)) - 1` via Lemma L1a
  -- (`rcosh_le_rexp_min`)
  refine le_trans ?_ hV_le
  refine Finset.sum_le_sum fun m hm => ?_
  have hK : (0 : ℝ) < ((R m).card : ℝ) := by exact_mod_cast (hR_ne m hm).card_pos
  have harg_pos : 0 < n * (ρ m) ^ 2 / ((R m).card : ℝ) :=
    div_pos (mul_pos hn (sq_pos_of_pos (hρ m hm))) hK
  have hcosh_le : (rcosh (n * (ρ m) ^ 2 / ((R m).card : ℝ))) ^ (R m).card ≤
      rexp (min (n ^ 2 * (ρ m) ^ 4 / (2 * ((R m).card : ℝ))) (n * (ρ m) ^ 2)) := by
    have h1 := rcosh_le_rexp_min (n * (ρ m) ^ 2 / ((R m).card : ℝ))
    rw [abs_of_pos harg_pos] at h1
    have hpow := pow_le_pow_left₀ (by
      linarith [one_le_rcosh (n * (ρ m) ^ 2 / ((R m).card : ℝ))]) h1 (R m).card
    rw [← rexp_nat_mul] at hpow
    refine hpow.trans_eq (congr_arg rexp ?_)
    rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
    congr 1
    · field_simp [hK.ne']
    · field_simp [hK.ne']
  exact inv_anti₀ (hv_pos m hm) (by dsimp only [v]; linarith)

end StatisticalEngines

/-! ## Section 5: Problem Formalization, Isometric Equivariance & Lemma L0 (Guardrails W1–W5) -/

section ProblemDefinitionsAndL0

lemma one_lt_rexp {x : ℝ} (hx : 0 < x) : 1 < rexp x := by
  rw [← rexp_zero]; exact rexp_lt_rexp.mpr hx

lemma one_le_rexp {x : ℝ} (hx : 0 ≤ x) : 1 ≤ rexp x := by
  rw [← rexp_zero]; exact rexp_mono hx

/-- Universal Le Cam constant `C_0(α, β) = (4 (1 - α - β)²)⁻¹`. -/
noncomputable def leCamC0 (α β : ℝ) : ℝ := (4 * (1 - α - β) ^ 2)⁻¹

/-- Universal Le Cam threshold `δ(α, β) = log(1 + 4 (1 - α - β)²)`. -/
noncomputable def leCamDelta (α β : ℝ) : ℝ := rlog (1 + 4 * (1 - α - β) ^ 2)

lemma leCamC0_pos {α β : ℝ} (hαβ : α + β < 1) : 0 < leCamC0 α β := by
  unfold leCamC0; have : 0 < 1 - α - β := by linarith
  positivity

lemma leCamDelta_pos {α β : ℝ} (hαβ : α + β < 1) : 0 < leCamDelta α β := by
  unfold leCamDelta; apply rlog_pos
  have : 0 < 1 - α - β := by linarith
  nlinarith

lemma leCamDelta_lt_two {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) :
    leCamDelta α β < 2 := by
  unfold leCamDelta
  have h1 : 1 + 4 * (1 - α - β) ^ 2 < 5 := by nlinarith
  have h0 : 0 < 1 + 4 * (1 - α - β) ^ 2 := by nlinarith
  exact (rlog_lt_rlog h0 h1).trans rlog_five_lt_two

lemma rexp_leCamDelta_sub_one {α β : ℝ} (_hαβ : α + β < 1) :
    rexp (leCamDelta α β) - 1 = (leCamC0 α β)⁻¹ := by
  unfold leCamDelta leCamC0
  have hpos : 0 < 1 + 4 * (1 - α - β) ^ 2 := by positivity
  rw [rexp_rlog hpos, inv_inv]; ring

lemma inv_rexp_sub_one_le_leCamC0_iff {α β t : ℝ} (hαβ : α + β < 1) (ht : 0 < t) :
    (rexp t - 1)⁻¹ ≤ leCamC0 α β ↔ leCamDelta α β ≤ t := by
  have hpos1 : 0 < rexp t - 1 := by linarith [one_lt_rexp ht]
  have hC0 : 0 < leCamC0 α β := leCamC0_pos hαβ
  have hpos2 : 0 < (leCamC0 α β)⁻¹ := inv_pos.mpr hC0
  constructor
  · intro h
    have h1 : (leCamC0 α β)⁻¹ ≤ rexp t - 1 := by
      have := inv_anti₀ (inv_pos.mpr hpos1) h
      rwa [inv_inv] at this
    rw [← rexp_leCamDelta_sub_one hαβ] at h1
    exact rexp_le_rexp.mp (by linarith)
  · intro h
    have h1 : rexp (leCamDelta α β) - 1 ≤ rexp t - 1 := by linarith [rexp_mono h]
    rw [rexp_leCamDelta_sub_one hαβ] at h1
    have := inv_anti₀ hpos2 h1
    rwa [inv_inv] at this

lemma min_half_sq_ge_delta_iff {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) (hx : 0 ≤
  x) :
    leCamDelta α β ≤ min (x ^ 2 / 2) x ↔ Real.sqrt (2 * leCamDelta α β) ≤ x := by
  have hδ0 : 0 < leCamDelta α β := leCamDelta_pos hαβ
  have hδ2 : leCamDelta α β < 2 := leCamDelta_lt_two hα hβ hαβ
  constructor
  · intro h
    have h1 : leCamDelta α β ≤ x ^ 2 / 2 := h.trans (min_le_left _ _)
    have h2 : 2 * leCamDelta α β ≤ x ^ 2 := by linarith
    calc Real.sqrt (2 * leCamDelta α β) ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt h2
      _ = x := Real.sqrt_sq hx
  · intro h
    have hsq : 2 * leCamDelta α β ≤ x ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      rwa [Real.sq_sqrt (by linarith)] at this
    have hδ_le_sqrt : leCamDelta α β ≤ Real.sqrt (2 * leCamDelta α β) := by
      have hsq2 : (leCamDelta α β) ^ 2 ≤ 2 * leCamDelta α β := by nlinarith
      calc leCamDelta α β = Real.sqrt ((leCamDelta α β) ^ 2) := (Real.sqrt_sq hδ0.le).symm
        _ ≤ Real.sqrt (2 * leCamDelta α β) := Real.sqrt_le_sqrt hsq2
    exact le_min (by linarith) (hδ_le_sqrt.trans h)

/-- Helper: general translation pushforward of `seqMeasure`. -/
lemma seqMeasure_map_add {ι : Type*} [Countable ι] (n : ℝ) (θ₁ θ₂ : ι → ℝ) :
    let T : (ι → ℝ) → (ι → ℝ) := fun y i => y i + θ₂ i
    have hT : Measurable T := measurable_pi_iff.mpr fun i =>
      measurable_add_real (measurable_pi_apply i) measurable_const
    ∀ s : Set (ι → ℝ), (seqMeasure n θ₁).map T hT s = seqMeasure n (fun i => θ₁ i + θ₂ i) s := by
  intro T hT s
  change coinProb ((T ∘ gaussMap n θ₁) ⁻¹' s) = coinProb ((gaussMap n (fun i => θ₁ i + θ₂ i)) ⁻¹' s)
  have hcomp : T ∘ gaussMap n θ₁ = gaussMap n (fun i => θ₁ i + θ₂ i) := by
    ext b i; simp only [Function.comp_apply, T, gaussMap]; ring
  rw [hcomp]

/-- Two `ProbMeasure`s agreeing on all measurable sets have identical `lintegral` on measurable
functions. -/
lemma lintegral_congr_probMeasure {Ω : Type*} [MeasurableSpace Ω] {μ₁ μ₂ : ProbMeasure Ω}
    (h : ∀ s : Set Ω, MeasurableSet s → μ₁ s = μ₂ s) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    lintegral μ₁ f = lintegral μ₂ f := by
  unfold lintegral dyadicApprox
  congr 1; ext k; congr 1; congr 1; ext j
  exact h _ (measurable_iff_Ioi_ennreal.mp hf _)

lemma expectTest_congr_probMeasure {Ω : Type*} [MeasurableSpace Ω] {μ₁ μ₂ : ProbMeasure Ω}
    (h : ∀ s : Set Ω, MeasurableSet s → μ₁ s = μ₂ s) {ψ : Ω → ℝ} (hψ : Measurable ψ) :
    expectTest μ₁ ψ = expectTest μ₂ ψ := by
  unfold expectTest
  rw [lintegral_congr_probMeasure h (measurable_ofReal_comp hψ)]

/-- Cylinder evaluation of `seqMeasure` on finite `Ioc` boxes. -/
lemma seqMeasure_piIoc {ι : Type*} [Countable ι] {n : ℝ} (hn : 0 < n) (η : ι → ℝ)
    (F : Finset ι) (a b : ι → ℝ) (hab : ∀ i ∈ F, a i ≤ b i) :
    seqMeasure n η {y | ∀ i ∈ F, y i ∈ Ioc (a i) (b i)} =
      ∏ i ∈ F,
        ENNReal.ofReal (gaussCDF (Real.sqrt n * (b i - η i)) -
        gaussCDF (Real.sqrt n * (a i - η i))) := by
  classical
  let A : Set (ι → ℝ) := {y | ∀ i ∈ F, y i ∈ Ioc (a i) (b i)}
  have hind : seqMeasure n η A =
    lintegral (seqMeasure n η) (fun y => if y ∈ A then (1 : ℝ≥0∞) else 0) := by
    have := lintegral_indicator (seqMeasure n η) A 1; rw [one_mul] at this; exact this.symm
  have hprod : (fun y : ι → ℝ => if y ∈ A then (1 : ℝ≥0∞) else 0) =
      fun y => ∏ i ∈ F, (if y i ∈ Ioc (a i) (b i) then (1 : ℝ≥0∞) else 0) := by
    ext y
    by_cases hy : y ∈ A
    · rw [ite_eq_left hy]
      symm; exact Finset.prod_eq_one fun i hi => ite_eq_left (hy i hi)
    · rw [ite_eq_right hy]
      have hex : ∃ i ∈ F, y i ∉ Ioc (a i) (b i) := by
        by_contra h; push Not at h; exact hy h
      rcases hex with ⟨i₀, hi₀, hnot⟩
      symm; exact Finset.prod_eq_zero hi₀ (ite_eq_right hnot)
  have hm_i : ∀ i ∈ F, Measurable (fun x : ℝ => if x ∈ Ioc (a i) (b i) then (1 : ℝ≥0∞) else 0) := by
    intro i _
    rw [measurable_iff_Ioi_ennreal]; intro c
    by_cases hc : c < 1
    · have : {x : ℝ | c < if x ∈ Ioc (a i) (b i) then (1 : ℝ≥0∞) else 0} = Ioc (a i) (b i) := by
        ext x; simp only [Set.mem_ofPred_eq]
        by_cases h : x ∈ Ioc (a i) (b i)
        · rw [ite_eq_left h]; simp [h, hc]
        · rw [ite_eq_right h]; simp [h]
      rw [this]; exact measurableSet_Ioc_real _ _
    · have : {x : ℝ | c < if x ∈ Ioc (a i) (b i) then (1 : ℝ≥0∞) else 0} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        by_cases h : x ∈ Ioc (a i) (b i)
        · rw [ite_eq_left h]; exact not_lt.mp hc
        · rw [ite_eq_right h]; exact zero_le
      rw [this]; exact MeasurableSet.empty
  rw [hind, hprod, lintegral_seqMeasure_prod n η F _ hm_i]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi1 := lintegral_indicator (seqMeasure n η) {y : ι → ℝ | y i ∈ Ioc (a i) (b i)} 1
  rw [one_mul] at hi1
  change lintegral (seqMeasure n η) (fun y =>
    if y ∈ {y : ι → ℝ | y i ∈ Ioc (a i) (b i)} then (1 : ℝ≥0∞) else 0) = _
  rw [hi1, seqMeasure_coord_Ioc hn η i (hab i hi)]

/-- Isometric pushforward of `seqMeasure` along any index bijection `e : ι₁ ≃ ι₂`. -/
lemma seqMeasure_map_equiv {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂] (e : ι₁ ≃ ι₂)
    {n : ℝ} (hn : 0 < n) (θ : ι₂ → ℝ) :
    let T : (ι₁ → ℝ) → (ι₂ → ℝ) := fun y j => y (e.symm j)
    have hT : Measurable T := measurable_pi_iff.mpr fun j => measurable_pi_apply (e.symm j)
    ∀ s : Set (ι₂ → ℝ), MeasurableSet s → (seqMeasure n (θ ∘ e)).map T hT s = seqMeasure n θ s := by
  classical
  intro T hT
  refine ProbMeasure.ext_of_piSystem ((seqMeasure n (θ ∘ e)).map T hT) (seqMeasure n θ)
    (isPiSystem_piIocSystem ι₂) (measurableSpace_pi_eq_generateFrom_piIoc ι₂) ?_
  rintro A (rfl | ⟨F, a, b, hab, rfl⟩)
  · simp
  · have hpre : T ⁻¹' {y : ι₂ → ℝ | ∀ j ∈ F, y j ∈ Ioc (a j) (b j)} =
        {x : ι₁ → ℝ | ∀ i ∈ F.image e.symm, x i ∈ Ioc (a (e i)) (b (e i))} := by
      ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_image, T]
      constructor
      · rintro h i ⟨j, hj, rfl⟩; simpa using h j hj
      · intro h j hj; simpa using h (e.symm j) ⟨j, hj, rfl⟩
    change seqMeasure n (θ ∘ e) (T ⁻¹' _) = _
    rw [hpre,
      seqMeasure_piIoc hn (θ ∘ e) (F.image e.symm) (fun i => a (e i)) (fun i =>
        b (e i)) (fun i hi => by
        rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩; simpa using (hab j hj).le),
      seqMeasure_piIoc hn θ F a b (fun j hj => (hab j hj).le),
      Finset.prod_image (fun x _ y _ h => e.symm.injective h)]
    refine Finset.prod_congr rfl fun j _ => by simp

/-- Squared `ℓ₂` norm in `ℝ≥0∞` (avoids Lean `tsum = 0` junk values on non-summable sequences). -/
noncomputable def l2Sq {ι : Type*} (θ : ι → ℝ) : ℝ≥0∞ :=
  ∑' i : ι, ENNReal.ofReal ((θ i) ^ 2)

/-- Weighted Sobolev ellipsoid in `ℝ≥0∞`. -/
def Ellipsoid {ι : Type*} (w : ι → ℝ) (L : ℝ) : Set (ι → ℝ) :=
  {θ | (∑' i : ι, ENNReal.ofReal (w i * (θ i) ^ 2)) ≤ ENNReal.ofReal (L ^ 2)}

/-- Centered alternative `H_1(w, L, ρ) = {θ ∈ Ellipsoid w L : ‖θ‖₂² ≥ ρ²}`. -/
def H1Centered {ι : Type*} (w : ι → ℝ) (L ρ : ℝ) : Set (ι → ℝ) :=
  {θ | θ ∈ Ellipsoid w L ∧ ENNReal.ofReal (ρ ^ 2) ≤ l2Sq θ}

/-- Unshifted alternative around arbitrary baseline `θ₀`. -/
def H1Unshifted {ι : Type*} (w : ι → ℝ) (L : ℝ) (θ₀ : ι → ℝ) (ρ : ℝ) : Set (ι → ℝ) :=
  {θ | θ ∈ Ellipsoid w L ∧ ENNReal.ofReal (ρ ^ 2) ≤ l2Sq (fun i => θ i - θ₀ i)}

/-- Shifted alternative `θ - θ₀ ∈ Ellipsoid w L, ‖θ - θ₀‖₂² ≥ ρ²`. -/
def H1Shifted {ι : Type*} (w : ι → ℝ) (L : ℝ) (θ₀ : ι → ℝ) (ρ : ℝ) : Set (ι → ℝ) :=
  {θ | (fun i => θ i - θ₀ i) ∈ Ellipsoid w L ∧ ENNReal.ofReal (ρ ^ 2) ≤ l2Sq (fun i => θ i - θ₀ i)}

lemma l2Sq_le_of_mem_ellipsoid {ι : Type*} {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i) {L : ℝ}
    {θ : ι → ℝ} (hθ : θ ∈ Ellipsoid w L) : l2Sq θ ≤ ENNReal.ofReal (L ^ 2) := by
  refine le_trans ?_ hθ
  refine tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal ?_
  nlinarith [hw i, sq_nonneg (θ i)]

lemma coord_sq_le_of_mem_ellipsoid {ι : Type*} {w : ι → ℝ} (_hw : ∀ i, 0 ≤ w i) {L : ℝ}
    {θ : ι → ℝ} (hθ : θ ∈ Ellipsoid w L) (i : ι) :
    w i * (θ i) ^ 2 ≤ L ^ 2 := by
  have h1 : ENNReal.ofReal (w i * (θ i) ^ 2) ≤ ENNReal.ofReal (L ^ 2) :=
    (le_tsum (fun j => ENNReal.ofReal (w j * (θ j) ^ 2)) i).trans hθ
  by_cases hL0 : L ^ 2 = 0
  · rw [hL0, ENNReal.ofReal_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h1
    linarith
  · exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg L)).mp h1

/-- Tail-energy bound on any finite block `B` for `θ ∈ H1Centered w L ρ`. -/
lemma sum_sq_block_ge_of_mem_H1 {ι : Type*} {w : ι → ℝ} (_hw : ∀ i, 0 ≤ w i)
    {L ρ Λ : ℝ} (hΛ : 0 < Λ) {B : Finset ι} (houter : ∀ i ∉ B, Λ ≤ w i)
    {θ : ι → ℝ} (hθ : θ ∈ H1Centered w L ρ) :
    ρ ^ 2 - L ^ 2 / Λ ≤ ∑ i ∈ B, (θ i) ^ 2 := by
  classical
  have hsplit : l2Sq θ = ENNReal.ofReal (∑ i ∈ B, (θ i) ^ 2) +
      ∑' i : ι, (if i ∈ B then 0 else ENNReal.ofReal ((θ i) ^ 2)) := by
    unfold l2Sq
    have hpt : (fun i : ι => ENNReal.ofReal ((θ i) ^ 2)) =
        fun i => (if i ∈ B then ENNReal.ofReal ((θ i) ^ 2) else 0) +
          (if i ∈ B then 0 else ENNReal.ofReal ((θ i) ^ 2)) := by
      ext i; by_cases hi : i ∈ B <;> simp [hi]
    rw [hpt, tsum_add, tsum_eq_sum (s := B) (fun i hi => by simp [hi])]
    congr 1
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    exact Finset.sum_congr rfl fun i hi => by simp [hi]
  have htail : (∑' i : ι, (if i ∈ B then 0 else ENNReal.ofReal ((θ i) ^ 2))) ≤
    ENNReal.ofReal (L ^ 2 / Λ) := by
    have hmul : ENNReal.ofReal Λ * (∑' i : ι, (if i ∈ B then 0 else ENNReal.ofReal ((θ i) ^ 2))) ≤
        ENNReal.ofReal (L ^ 2) := by
      rw [← ENNReal.tsum_mul_left]
      refine (tsum_le_tsum fun i => ?_).trans hθ.1
      by_cases hi : i ∈ B
      · simp [hi]
      · simp only [ite_eq_right hi, ← ENNReal.ofReal_mul hΛ.le]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (houter i hi) (sq_nonneg _))
    have hinv := mul_le_mul_of_nonneg_left hmul (zero_le (a := ENNReal.ofReal Λ⁻¹))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hΛ.le), inv_mul_cancel₀ hΛ.ne',
      ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hΛ.le),
      mul_comm Λ⁻¹, ← div_eq_mul_inv] at hinv
    exact hinv
  have hle : ENNReal.ofReal (ρ ^ 2) ≤ ENNReal.ofReal ((∑ i ∈ B, (θ i) ^ 2) + L ^ 2 / Λ) := by
    rw [ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ =>
      sq_nonneg _) (div_nonneg (sq_nonneg L) hΛ.le)]
    calc ENNReal.ofReal (ρ ^ 2) ≤ l2Sq θ := hθ.2
      _ = ENNReal.ofReal (∑ i ∈ B, (θ i) ^ 2) + ∑' i : ι,
        (if i ∈ B then 0 else ENNReal.ofReal ((θ i) ^ 2)) := hsplit
      _ ≤ ENNReal.ofReal (∑ i ∈ B, (θ i) ^ 2) + ENNReal.ofReal (L ^ 2 / Λ) :=
        add_le_add le_rfl htail
  have hreal := (ENNReal.ofReal_le_ofReal_iff (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (div_nonneg (sq_nonneg L) hΛ.le))).mp hle
  linarith

lemma radVec_mem_H1Centered {ι : Type*} [DecidableEq ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {L ρ : ℝ} {R : Finset ι} (hR : R.Nonempty) (hbd : ∀ i ∈ R, w i * ρ ^ 2 ≤ L ^ 2)
    (σ : R → Bool) : radVec R ρ σ ∈ H1Centered w L ρ := by
  have hK : (0 : ℝ) < (R.card : ℝ) := by exact_mod_cast hR.card_pos
  constructor
  · change (∑' i : ι, ENNReal.ofReal (w i * (radVec R ρ σ i) ^ 2)) ≤ ENNReal.ofReal (L ^ 2)
    rw [tsum_eq_sum (s := R) (fun i hi => by rw [radVec_supp R ρ σ hi]; simp)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    calc ∑ i ∈ R, w i * (radVec R ρ σ i) ^ 2
        = ∑ i ∈ R, (w i * ρ ^ 2) / (R.card : ℝ) := Finset.sum_congr rfl fun i hi => by
            rw [radVec_sq R ρ σ hi]; ring
      _ ≤ ∑ _i ∈ R, L ^ 2 / (R.card : ℝ) := Finset.sum_le_sum fun i hi =>
            div_le_div_of_nonneg_right (hbd i hi) hK.le
      _ = L ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hK.ne']
  · unfold l2Sq
    rw [tsum_eq_sum (s := R) (fun i hi => by rw [radVec_supp R ρ σ hi]; simp),
      ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), radVec_sum_sq hR]

/-- A measurable (possibly randomized) test `ψ : (ι → ℝ) → [0, 1]`. -/
def IsTest {ι : Type*} (ψ : (ι → ℝ) → ℝ) : Prop :=
  Measurable ψ ∧ (∀ y, 0 ≤ ψ y) ∧ (∀ y, ψ y ≤ 1)

lemma isTest_indicator {ι : Type*} {A : Set (ι → ℝ)} [DecidablePred (· ∈ A)] (hA :
  MeasurableSet A) :
    IsTest (fun y => if y ∈ A then (1 : ℝ) else 0) := by
  refine ⟨?_, fun y => by dsimp only; split_ifs <;> norm_num, fun y =>
    by dsimp only; split_ifs <;> norm_num⟩
  rw [measurable_iff_Ioi_real]; intro a
  by_cases ha0 : a < 0
  · have : {y : ι → ℝ | a < if y ∈ A then (1 : ℝ) else 0} = Set.univ := by
      ext y; by_cases h : y ∈ A <;> simp [h] <;> linarith
    rw [this]; exact MeasurableSet.univ
  · by_cases ha1 : a < 1
    · have : {y : ι → ℝ | a < if y ∈ A then (1 : ℝ) else 0} = A := by
        ext y; by_cases h : y ∈ A <;> simp [h] <;> linarith
      rw [this]; exact hA
    · have : {y : ι → ℝ | a < if y ∈ A then (1 : ℝ) else 0} = ∅ := by
        ext y; by_cases h : y ∈ A <;> simp [h] <;> linarith
      rw [this]; exact MeasurableSet.empty

lemma expectTest_indicator_one_sub {Ω : Type*} [MeasurableSpace Ω] (μ : ProbMeasure Ω)
    {A : Set Ω} [DecidablePred (· ∈ A)] (_hA : MeasurableSet A) :
    expectTest μ (fun ω => 1 - if ω ∈ A then (1 : ℝ) else 0) = (μ Aᶜ).toReal := by
  classical
  have hfn : (fun ω => 1 - if ω ∈ A then (1 : ℝ) else 0) = fun ω =>
    if ω ∈ Aᶜ then (1 : ℝ) else 0 := by
    ext ω; by_cases h : ω ∈ A <;> simp [h]
  rw [hfn]
  exact expectTest_indicator μ Aᶜ

/-- `(α, β)`-achievability of radius profile `ρ` over parameter set `𝒮` by a (possibly randomized)
test. -/
def Achievable {ι S : Type*} [Countable ι] (n L α β : ℝ) (w : S → ι → ℝ) (𝒮 : Set S) (ρ : S → ℝ) :
  Prop :=
  ∃ ψ : (ι → ℝ) → ℝ, IsTest ψ ∧
    expectTest (seqMeasure n 0) ψ ≤ α ∧
    ∀ s ∈ 𝒮, ∀ θ ∈ H1Centered (w s) L (ρ s), expectTest (seqMeasure n θ) (fun y => 1 - ψ y) ≤ β

/-- `(α, β)`-achievability via a **deterministic** measurable rejection region `A`. -/
def AchievableDet {ι S : Type*} [Countable ι] (n L α β : ℝ) (w : S → ι → ℝ) (𝒮 : Set S) (ρ : S →
  ℝ) : Prop :=
  ∃ A : Set (ι → ℝ), MeasurableSet A ∧
    seqMeasure n 0 A ≤ ENNReal.ofReal α ∧
    ∀ s ∈ 𝒮, ∀ θ ∈ H1Centered (w s) L (ρ s), seqMeasure n θ Aᶜ ≤ ENNReal.ofReal β

lemma AchievableDet.toAchievable {ι S : Type*} [Countable ι] {n L α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {w : S → ι → ℝ} {𝒮 : Set S} {ρ : S → ℝ} (h : AchievableDet n L α β w 𝒮 ρ) :
    Achievable n L α β w 𝒮 ρ := by
  classical
  rcases h with ⟨A, hA, hI, hII⟩
  refine ⟨fun y => if y ∈ A then (1 : ℝ) else 0, isTest_indicator hA, ?_, ?_⟩
  · rw [expectTest_indicator]
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hI
    rwa [ENNReal.toReal_ofReal hα] at this
  · intro s hs θ hθ
    rw [expectTest_indicator_one_sub _ hA]
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hII s hs θ hθ)
    rwa [ENNReal.toReal_ofReal hβ] at this

lemma Achievable.mono_radius {ι S : Type*} [Countable ι] {n L α β : ℝ} {w : S → ι → ℝ}
    {𝒮 : Set S} {ρ₁ ρ₂ : S → ℝ} (h : Achievable n L α β w 𝒮 ρ₁)
    (hle : ∀ s ∈ 𝒮, 0 ≤ ρ₁ s ∧ ρ₁ s ≤ ρ₂ s) : Achievable n L α β w 𝒮 ρ₂ := by
  rcases h with ⟨ψ, hψ, hI, hII⟩
  refine ⟨ψ, hψ, hI, fun s hs θ hθ => hII s hs θ ⟨hθ.1, ?_⟩⟩
  have ⟨h1, h2⟩ := hle s hs
  exact (ENNReal.ofReal_le_ofReal (by nlinarith)).trans hθ.2

lemma achievable_congr_equiv_mp {ι₁ ι₂ S : Type*} [Countable ι₁] [Countable ι₂] (e : ι₁ ≃ ι₂)
    {n L α β : ℝ} (hn : 0 < n) (w : S → ι₂ → ℝ) (𝒮 : Set S) (ρ : S → ℝ)
    (h : Achievable n L α β (fun s => w s ∘ e) 𝒮 ρ) : Achievable n L α β w 𝒮 ρ := by
  rcases h with ⟨ψ, ⟨hψm, hψ0, hψ1⟩, hI, hII⟩
  let T : (ι₁ → ℝ) → (ι₂ → ℝ) := fun y j => y (e.symm j)
  let Tinv : (ι₂ → ℝ) → (ι₁ → ℝ) := fun y i => y (e i)
  have hT : Measurable T := measurable_pi_iff.mpr fun j => measurable_pi_apply (e.symm j)
  have hTinv : Measurable Tinv := measurable_pi_iff.mpr fun i => measurable_pi_apply (e i)
  have hψT : Measurable (fun y => ψ (Tinv y)) := hψm.comp hTinv
  refine ⟨fun y => ψ (Tinv y), ⟨hψT, fun y => hψ0 _, fun y => hψ1 _⟩, ?_, ?_⟩
  · have h0 : expectTest (seqMeasure n 0) (fun y => ψ (Tinv y)) = expectTest (seqMeasure n 0) ψ :=
      by
      have hm := seqMeasure_map_equiv e hn (0 : ι₂ → ℝ)
      rw [← expectTest_congr_probMeasure hm hψT, expectTest_map]
      have hcomp : (fun y : ι₁ → ℝ => ψ (Tinv (T y))) = ψ := by
        ext y; congr 1; ext i; simp [T, Tinv]
      rw [hcomp]; rfl
    rwa [h0]
  · intro s hs θ hθ
    have hθe : (θ ∘ e) ∈ H1Centered (w s ∘ e) L (ρ s) := by
      constructor
      · change (∑' i : ι₁, ENNReal.ofReal (w s (e i) * (θ (e i)) ^ 2)) ≤ ENNReal.ofReal (L ^ 2)
        rw [e.tsum_eq (fun j => ENNReal.ofReal (w s j * (θ j) ^ 2))]; exact hθ.1
      · change ENNReal.ofReal ((ρ s) ^ 2) ≤ ∑' i : ι₁, ENNReal.ofReal ((θ (e i)) ^ 2)
        rw [e.tsum_eq (fun j => ENNReal.ofReal ((θ j) ^ 2))]; exact hθ.2
    have hIIe := hII s hs (θ ∘ e) hθe
    have heq : expectTest (seqMeasure n θ) (fun y => 1 - ψ (Tinv y)) =
        expectTest (seqMeasure n (θ ∘ e)) (fun y => 1 - ψ y) := by
      have hm := seqMeasure_map_equiv e hn θ
      have hm1 : Measurable (fun y => 1 - ψ (Tinv y)) := measurable_sub_real measurable_const hψT
      rw [← expectTest_congr_probMeasure hm hm1, expectTest_map]
      have hcomp : (fun y : ι₁ → ℝ => 1 - ψ (Tinv (T y))) = fun y => 1 - ψ y := by
        ext y; congr 2; ext i; simp [T, Tinv]
      rw [hcomp]
    rwa [heq]

lemma achievable_congr_equiv {ι₁ ι₂ S : Type*} [Countable ι₁] [Countable ι₂] (e : ι₁ ≃ ι₂)
    {n L α β : ℝ} (hn : 0 < n) (w : S → ι₂ → ℝ) (𝒮 : Set S) (ρ : S → ℝ) :
    Achievable n L α β (fun s => w s ∘ e) 𝒮 ρ ↔ Achievable n L α β w 𝒮 ρ := by
  constructor
  · exact achievable_congr_equiv_mp e hn w 𝒮 ρ
  · intro h
    have heq : (fun s => (w s ∘ e) ∘ e.symm) = w := by ext s j; simp
    exact achievable_congr_equiv_mp e.symm hn (fun s => w s ∘ e) 𝒮 ρ (heq.symm ▸ h)

/-- Unshifted and shifted achievability around baseline `θ₀`. -/
def AchievableUnshifted {ι S : Type*} [Countable ι] (n L α β : ℝ) (w : S → ι → ℝ)
    (θ₀ : ι → ℝ) (𝒮 : Set S) (ρ : S → ℝ) : Prop :=
  ∃ ψ : (ι → ℝ) → ℝ, IsTest ψ ∧
    expectTest (seqMeasure n θ₀) ψ ≤ α ∧
    ∀ s ∈ 𝒮, ∀ θ ∈ H1Unshifted (w s) L θ₀ (ρ s), expectTest (seqMeasure n θ) (fun y => 1 - ψ y) ≤ β

/-- Auxiliary definition `AchievableShifted`. -/
def AchievableShifted {ι S : Type*} [Countable ι] (n L α β : ℝ) (w : S → ι → ℝ)
    (θ₀ : ι → ℝ) (𝒮 : Set S) (ρ : S → ℝ) : Prop :=
  ∃ ψ : (ι → ℝ) → ℝ, IsTest ψ ∧
    expectTest (seqMeasure n θ₀) ψ ≤ α ∧
    ∀ s ∈ 𝒮, ∀ θ ∈ H1Shifted (w s) L θ₀ (ρ s), expectTest (seqMeasure n θ) (fun y => 1 - ψ y) ≤ β

/-- Non-adaptive minimax separation radius `ρ_n^*(w)` (centered). -/
noncomputable def minimaxRadius {ι : Type*} [Countable ι] (n L α β : ℝ) (w : ι → ℝ) : ℝ :=
  sInf {ρ : ℝ | 0 < ρ ∧ Achievable n L α β (fun _ : Unit => w) Set.univ (fun _ => ρ)}

/-- Unshifted non-adaptive minimax separation radius around baseline `θ₀`. -/
noncomputable def minimaxRadiusUnshifted {ι : Type*} [Countable ι] (n L α β : ℝ) (w : ι → ℝ)
    (θ₀ : ι → ℝ) : ℝ :=
  sInf {ρ : ℝ | 0 < ρ ∧ AchievableUnshifted n L α β (fun _ : Unit => w) θ₀ Set.univ (fun _ => ρ)}

lemma achievable_above_L {ι : Type*} [Countable ι] {n L α β ρ : ℝ} (hL : 0 < L) (hα : 0 ≤ α)
    {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i) (hρ : L < ρ) :
    Achievable n L α β (fun _ : Unit => w) Set.univ (fun _ => ρ) := by
  refine ⟨fun _ => 0, ⟨measurable_const, fun _ => le_rfl, fun _ => zero_le_one⟩, ?_, ?_⟩
  · rw [expectTest_const _ le_rfl]; exact hα
  · intro _ _ θ hθ
    exfalso
    have hle : ENNReal.ofReal (ρ ^ 2) ≤ ENNReal.ofReal (L ^ 2) :=
      hθ.2.trans (l2Sq_le_of_mem_ellipsoid hw hθ.1)
    have hsq := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg L)).mp hle
    nlinarith

lemma minimaxRadius_nonneg {ι : Type*} [Countable ι] (n L α β : ℝ) (w : ι → ℝ) :
    0 ≤ minimaxRadius n L α β w := by
  apply Real.sInf_nonneg
  rintro ρ ⟨hρ, _⟩; exact hρ.le

lemma minimaxRadius_le_of_achievable {ι : Type*} [Countable ι] {n L α β ρ : ℝ} {w : ι → ℝ}
    (hρ : 0 < ρ) (h : Achievable n L α β (fun _ : Unit => w) Set.univ (fun _ => ρ)) :
    minimaxRadius n L α β w ≤ ρ :=
  csInf_le ⟨0, fun _r hr => hr.1.le⟩ ⟨hρ, h⟩

lemma minimaxRadius_le_L {ι : Type*} [Countable ι] {n L α β : ℝ} (hL : 0 < L) (hα : 0 ≤ α)
    {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i) : minimaxRadius n L α β w ≤ L := by
  by_contra hlt; push Not at hlt
  let ρ := (L + minimaxRadius n L α β w) / 2
  have h1 : L < ρ := by dsimp only [ρ]; linarith
  have h2 : ρ < minimaxRadius n L α β w := by dsimp only [ρ]; linarith
  have h3 : minimaxRadius n L α β w ≤ ρ :=
    minimaxRadius_le_of_achievable (by linarith) (achievable_above_L hL hα hw h1)
  linarith

lemma le_minimaxRadius_of_not_achievable {ι : Type*} [Countable ι] {n L α β r : ℝ} (hL : 0 < L)
    (hα : 0 ≤ α) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    (hnot : ∀ ρ : ℝ, 0 < ρ → ρ < r →
      ¬ Achievable n L α β (fun _ : Unit => w) Set.univ (fun _ => ρ)) :
    r ≤ minimaxRadius n L α β w := by
  have hne :
    {ρ : ℝ | 0 < ρ ∧ Achievable n L α β (fun _ : Unit => w) Set.univ (fun _ => ρ)}.Nonempty :=
    ⟨L + 1, by linarith, achievable_above_L hL hα hw (by linarith)⟩
  refine le_csInf hne ?_
  rintro ρ ⟨hρ, hach⟩
  by_contra hlt; push Not at hlt
  exact hnot ρ hρ hlt hach

lemma minimaxRadius_congr_equiv {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂] (e : ι₁ ≃ ι₂)
    {n L α β : ℝ} (hn : 0 < n) (w : ι₂ → ℝ) :
    minimaxRadius n L α β (w ∘ e) = minimaxRadius n L α β w := by
  unfold minimaxRadius
  congr 1; ext ρ
  exact and_congr_right fun _ =>
    achievable_congr_equiv e hn (fun _ : Unit => w) Set.univ (fun _ => ρ)

/-! ### Canonical Isotropic & Anisotropic Sobolev Weights on `ℤ^d` -/

/-- Squared Euclidean norm `‖k‖₂² = ∑_r k_r² ∈ ℕ` on `ℤ^d`. -/
def latNormSq {d : ℕ} (k : Fin d → ℤ) : ℕ :=
  ∑ r : Fin d, (k r).natAbs ^ 2

lemma latNormSq_zero (d : ℕ) : latNormSq (0 : Fin d → ℤ) = 0 := by simp [latNormSq]

lemma latNormSq_pos_of_ne_zero {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) : 1 ≤ latNormSq k := by
  have hex : ∃ r : Fin d, k r ≠ 0 := by
    by_contra h; push Not at h; exact hk (funext h)
  rcases hex with ⟨r, hr⟩
  have h1 : 1 ≤ (k r).natAbs ^ 2 := by
    have : 1 ≤ (k r).natAbs := Int.natAbs_pos.mpr hr
    nlinarith
  exact h1.trans (Finset.single_le_sum (f := fun j : Fin d => (k j).natAbs ^ 2)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))

/-- Isotropic Sobolev weight `w_s^{iso}(k) = (1 + ‖k‖₂²)^s`. -/
noncomputable def isoWeight {d : ℕ} (s : ℝ) (k : Fin d → ℤ) : ℝ :=
  rpow (1 + (latNormSq k : ℝ)) s

lemma one_le_isoWeight {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (k : Fin d → ℤ) : 1 ≤ isoWeight s k := by
  unfold isoWeight
  calc (1 : ℝ) = rpow 1 s := (one_rpow s).symm
    _ ≤ rpow (1 + (latNormSq k : ℝ)) s :=
        rpow_le_rpow zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) (latNormSq k)]) hs

lemma isoWeight_zero {d : ℕ} (s : ℝ) : isoWeight s (0 : Fin d → ℤ) = 1 := by
  simp [isoWeight, latNormSq_zero, one_rpow]

/-- Canonical anisotropic max weight Def (Max): `w_s^{max}(k) = max_r (1 + k_r²)^{s_r}`. -/
noncomputable def anisoMaxWeight {d : ℕ} (s : Fin d → ℝ) (k : Fin d → ℤ) : ℝ :=
  if h : 0 < d then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun r => rpow (1 + ((k r).natAbs : ℝ) ^ 2) (s r))
  else 1

lemma anisoMaxWeight_le_iff {d : ℕ} (hd : 0 < d) (s : Fin d → ℝ) (k : Fin d → ℤ) (Λ : ℝ) :
    anisoMaxWeight s k ≤ Λ ↔ ∀ r : Fin d, rpow (1 + ((k r).natAbs : ℝ) ^ 2) (s r) ≤ Λ := by
  unfold anisoMaxWeight; rw [dite_eq_left hd]
  exact ⟨fun h r => (Finset.le_sup' (fun j : Fin d =>
      rpow (1 + ((k j).natAbs : ℝ) ^ 2) (s j)) (Finset.mem_univ r)).trans h,
    fun h => Finset.sup'_le _ _ fun r _ => h r⟩

lemma le_anisoMaxWeight {d : ℕ} (hd : 0 < d) (s : Fin d → ℝ) (k : Fin d → ℤ) (r : Fin d) :
    rpow (1 + ((k r).natAbs : ℝ) ^ 2) (s r) ≤ anisoMaxWeight s k := by
  unfold anisoMaxWeight; rw [dite_eq_left hd]
  exact Finset.le_sup' (fun r : Fin d =>
    rpow (1 + ((k r).natAbs : ℝ) ^ 2) (s r)) (Finset.mem_univ r)

lemma one_le_anisoMaxWeight {d : ℕ} (hd : 0 < d) {s : Fin d → ℝ} (hs : ∀ r, 0 ≤ s r) (k : Fin d →
  ℤ) :
    1 ≤ anisoMaxWeight s k := by
  have r0 : Fin d := ⟨0, hd⟩
  calc (1 : ℝ) = rpow 1 (s r0) := (one_rpow _).symm
    _ ≤ rpow (1 + ((k r0).natAbs : ℝ) ^ 2) (s r0) :=
        rpow_le_rpow zero_lt_one (by linarith [sq_nonneg ((k r0).natAbs : ℝ)]) (hs r0)
    _ ≤ anisoMaxWeight s k := le_anisoMaxWeight hd s k r0

lemma anisoMaxWeight_zero {d : ℕ} (s : Fin d → ℝ) : anisoMaxWeight s (0 : Fin d → ℤ) = 1 := by
  unfold anisoMaxWeight
  split_ifs with h
  · refine le_antisymm ?_ ?_
    · exact Finset.sup'_le _ _ fun r _ => by simp [one_rpow]
    · exact le_trans (by simp [one_rpow])
        (Finset.le_sup' (fun r : Fin d => rpow (1 + (((0 : Fin d → ℤ) r).natAbs : ℝ) ^ 2) (s r))
          (Finset.mem_univ ⟨0, h⟩))
  · rfl

/-- Canonical anisotropic additive weight Def (B): `w_s^+(k) = 1 + ∑_r ((1 + k_r²)^{s_r} - 1)`. -/
noncomputable def anisoAddWeight {d : ℕ} (s : Fin d → ℝ) (k : Fin d → ℤ) : ℝ :=
  1 + ∑ r : Fin d, (rpow (1 + ((k r).natAbs : ℝ) ^ 2) (s r) - 1)

lemma anisoMaxWeight_le_anisoAddWeight {d : ℕ} (hd : 0 < d) {s : Fin d → ℝ} (hs : ∀ r, 0 ≤ s r)
    (k : Fin d → ℤ) : anisoMaxWeight s k ≤ anisoAddWeight s k := by
  rw [anisoMaxWeight_le_iff hd]
  intro r
  have hterm : ∀ j : Fin d, 0 ≤ rpow (1 + ((k j).natAbs : ℝ) ^ 2) (s j) - 1 := fun j => by
    have : (1 : ℝ) ≤ rpow (1 + ((k j).natAbs : ℝ) ^ 2) (s j) := by
      calc (1 : ℝ) = rpow 1 (s j) := (one_rpow (s j)).symm
        _ ≤ rpow (1 + ((k j).natAbs : ℝ) ^ 2) (s j) :=
            rpow_le_rpow zero_lt_one (by linarith [sq_nonneg ((k j).natAbs : ℝ)]) (hs j)
    linarith
  have h1 :=
    Finset.single_le_sum (f := fun j : Fin d => rpow (1 + ((k j).natAbs : ℝ) ^ 2) (s j) - 1)
    (fun j _ => hterm j) (Finset.mem_univ r)
  unfold anisoAddWeight; linarith

lemma anisoAddWeight_le_mul_anisoMaxWeight {d : ℕ} (hd : 0 < d) {s : Fin d → ℝ} (_hs : ∀ r, 0 ≤ s r)
    (k : Fin d → ℤ) : anisoAddWeight s k ≤ (d : ℝ) * anisoMaxWeight s k := by
  unfold anisoAddWeight
  have hsum : ∑ r : Fin d, (rpow (1 + ((k r).natAbs : ℝ) ^ 2) (s r) - 1) ≤
      ∑ _r : Fin d, (anisoMaxWeight s k - 1) :=
    Finset.sum_le_sum fun r _ => by linarith [le_anisoMaxWeight hd s k r]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  linarith

lemma one_le_anisoAddWeight {d : ℕ} (hd : 0 < d) {s : Fin d → ℝ} (hs : ∀ r, 0 ≤ s r)
    (k : Fin d → ℤ) : 1 ≤ anisoAddWeight s k :=
  (one_le_anisoMaxWeight hd hs k).trans (anisoMaxWeight_le_anisoAddWeight hd hs k)

lemma anisoAddWeight_zero {d : ℕ} (s : Fin d → ℝ) : anisoAddWeight s (0 : Fin d → ℤ) = 1 := by
  simp [anisoAddWeight, one_rpow]

/-- Naive anisotropic weight Def (A): `w_s^{(A)}(k) = 1 + ∑_r |k_r|^{2 s_r}` (pathological,
Witness W5). -/
noncomputable def anisoDefAWeight {d : ℕ} (s : Fin d → ℝ) (k : Fin d → ℤ) : ℝ :=
  1 + ∑ r : Fin d, if k r = 0 then 0 else rpow ((k r).natAbs : ℝ) (2 * s r)

/-- Harmonic mean smoothness `s̄ = d / (∑_r s_r⁻¹)`. -/
noncomputable def harmonicMean {d : ℕ} (s : Fin d → ℝ) : ℝ :=
  (d : ℝ) / (∑ r : Fin d, (s r)⁻¹)

lemma harmonicMean_pos {d : ℕ} (hd : 0 < d) {s : Fin d → ℝ} (hs : ∀ r, 0 < s r) :
    0 < harmonicMean s := by
  unfold harmonicMean
  have hsum : 0 < ∑ r : Fin d, (s r)⁻¹ :=
    Finset.sum_pos (fun r _ => inv_pos.mpr (hs r)) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
  exact div_pos (by exact_mod_cast hd) hsum

lemma sum_inv_eq_div_harmonicMean {d : ℕ} (hd : 0 < d) {s : Fin d → ℝ} (hs : ∀ r, 0 < s r) :
    ∑ r : Fin d, (s r)⁻¹ = (d : ℝ) / harmonicMean s := by
  unfold harmonicMean
  have hsum : (∑ r : Fin d, (s r)⁻¹) ≠ 0 :=
    (Finset.sum_pos (fun r _ => inv_pos.mpr (hs r)) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)).ne'
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp [hsum, hd_ne]

/-! ### Lemma L0: Structural Guardrails (W1–W5) -/

/-- **Lemma L0(a) (Shifted Alternative Equivalence):**
Testing `H_0: θ = θ₀` vs `H_1^{shift}` has the exact same achievable radius profiles as `θ₀ = 0`. -/
theorem guardrail_shifted_equiv {ι S : Type*} [Countable ι] (n L α β : ℝ) (w : S → ι → ℝ)
    (θ₀ : ι → ℝ) (𝒮 : Set S) (ρ : S → ℝ) :
    AchievableShifted n L α β w θ₀ 𝒮 ρ ↔ Achievable n L α β w 𝒮 ρ := by
  let T : (ι → ℝ) → (ι → ℝ) := fun y i => y i + θ₀ i
  let Tinv : (ι → ℝ) → (ι → ℝ) := fun y i => y i - θ₀ i
  have hT : Measurable T :=
    measurable_pi_iff.mpr fun i => measurable_add_real (measurable_pi_apply i) measurable_const
  have hTinv : Measurable Tinv :=
    measurable_pi_iff.mpr fun i => measurable_sub_real (measurable_pi_apply i) measurable_const
  constructor
  · rintro ⟨ψ, ⟨hψm, hψ0, hψ1⟩, hI, hII⟩
    refine ⟨fun y => ψ (T y), ⟨hψm.comp hT, fun _ => hψ0 _, fun _ => hψ1 _⟩, ?_, ?_⟩
    · have h0 := seqMeasure_map_add n 0 θ₀
      have h0' : ∀ s, (seqMeasure n 0).map T hT s = seqMeasure n θ₀ s := fun s => by
        simpa [T, zero_add] using h0 s
      rw [← expectTest_map (seqMeasure n 0) T hT ψ,
        expectTest_congr_probMeasure (fun s _ => h0' s) hψm]
      exact hI
    · intro s hs h hh
      let θ : ι → ℝ := fun i => h i + θ₀ i
      have hθ : θ ∈ H1Shifted (w s) L θ₀ (ρ s) := by
        have hsub : (fun i => θ i - θ₀ i) = h := by ext i; simp [θ]
        exact ⟨hsub ▸ hh.1, hsub ▸ hh.2⟩
      have hm := seqMeasure_map_add n h θ₀
      have hEq : expectTest (seqMeasure n h) (fun y => 1 - ψ (T y)) =
          expectTest (seqMeasure n θ) (fun y => 1 - ψ y) := by
        rw [← expectTest_map (seqMeasure n h) T hT (fun y => 1 - ψ y),
          expectTest_congr_probMeasure (fun s _ => hm s) (measurable_sub_real measurable_const hψm)]
      rw [hEq]; exact hII s hs θ hθ
  · rintro ⟨ψ, ⟨hψm, hψ0, hψ1⟩, hI, hII⟩
    refine ⟨fun y => ψ (Tinv y), ⟨hψm.comp hTinv, fun _ => hψ0 _, fun _ => hψ1 _⟩, ?_, ?_⟩
    · have h0 := seqMeasure_map_add n θ₀ (fun i => -θ₀ i)
      have h0' : ∀ s, (seqMeasure n θ₀).map Tinv hTinv s = seqMeasure n 0 s := fun s => by
        have hfun : (fun y : ι → ℝ => fun i => y i + -θ₀ i) = Tinv := by
          ext y i; simp [Tinv, sub_eq_add_neg]
        have hθz : (fun i : ι => θ₀ i + -θ₀ i) = 0 := by ext i; simp
        have h0s := h0 s
        simp only [ProbMeasure.map, hfun, hθz] at h0s ⊢
        exact h0s
      rw [← expectTest_map (seqMeasure n θ₀) Tinv hTinv ψ,
        expectTest_congr_probMeasure (fun s _ => h0' s) hψm]
      exact hI
    · intro s hs θ hθ
      let h : ι → ℝ := fun i => θ i - θ₀ i
      have hh : h ∈ H1Centered (w s) L (ρ s) := ⟨hθ.1, hθ.2⟩
      have hm := seqMeasure_map_add n θ (fun i => -θ₀ i)
      have hm' : ∀ s, (seqMeasure n θ).map Tinv hTinv s = seqMeasure n h s := fun s => by
        have hfun : (fun y : ι → ℝ => fun i => y i + -θ₀ i) = Tinv := by
          ext y i; simp [Tinv, sub_eq_add_neg]
        have hθh : (fun i : ι => θ i + -θ₀ i) = h := by ext i; simp [h, sub_eq_add_neg]
        simpa [hfun, hθh] using hm s
      rw [← expectTest_map (seqMeasure n θ) Tinv hTinv (fun y => 1 - ψ y),
        expectTest_congr_probMeasure (fun s _ => hm' s) (measurable_sub_real measurable_const hψm)]
      exact hII s hs h hh

/-- Helper for L0(b–c): if a single coordinate `k₀` separates `θ₀ k₀` from every `θ ∈ Ellipsoid w L`
by at least `Δ > 0`, then for `n ≥ 2 (√log(1/α) + √log(1/β))² / Δ²`, `minimaxRadiusUnshifted = 0`.
-/
lemma guardrail_single_coord_exit {ι : Type*} [Countable ι] {n L α β Δ : ℝ}
    (hn : 0 < n) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hΔ : 0 < Δ)
    {w : ι → ℝ} {θ₀ : ι → ℝ} (k₀ : ι) (σ : ℝ) (hσ : σ ^ 2 = 1)
    (hsep : ∀ θ ∈ Ellipsoid w L, Δ ≤ σ * (θ₀ k₀ - θ k₀))
    (hn_ge : 2 * (Real.sqrt (rlog (1 / α)) + Real.sqrt (rlog (1 / β))) ^ 2 / Δ ^ 2 ≤ n) :
    (∀ ρ : ℝ, 0 < ρ → AchievableUnshifted n L α β (fun _ : Unit => w) θ₀ Set.univ (fun _ => ρ)) ∧
      minimaxRadiusUnshifted n L α β w θ₀ = 0 := by
  classical
  have hlα : 0 < rlog (1 / α) := rlog_pos (by rw [one_lt_div hα0]; exact hα1)
  have hlβ : 0 < rlog (1 / β) := rlog_pos (by rw [one_lt_div hβ0]; exact hβ1)
  let t₁ : ℝ := Real.sqrt (2 * rlog (1 / α) / n)
  let t₂ : ℝ := Real.sqrt (2 * rlog (1 / β) / n)
  have ht1 : 0 ≤ t₁ := Real.sqrt_nonneg _
  have ht2 : 0 ≤ t₂ := Real.sqrt_nonneg _
  have hsum_le : t₁ + t₂ ≤ Δ := by
    have h1 : (Real.sqrt (2 * rlog (1 / α)) + Real.sqrt (2 * rlog (1 / β))) / Real.sqrt n =
      t₁ + t₂ := by
      dsimp only [t₁, t₂]
      rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity), add_div]
    rw [← h1, div_le_iff₀ (Real.sqrt_pos.mpr hn)]
    have hsq : (Real.sqrt (2 * rlog (1 / α)) + Real.sqrt (2 * rlog (1 / β))) ^ 2 ≤
      (Δ * Real.sqrt n) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hn.le]
      have hmul := (div_le_iff₀ (sq_pos_of_pos hΔ)).mp hn_ge
      have hs1 : Real.sqrt (2 * rlog (1 / α)) = Real.sqrt 2 * Real.sqrt (rlog (1 / α)) :=
        Real.sqrt_mul (by norm_num) _
      have hs2 : Real.sqrt (2 * rlog (1 / β)) = Real.sqrt 2 * Real.sqrt (rlog (1 / β)) :=
        Real.sqrt_mul (by norm_num) _
      rw [hs1, hs2, ← mul_add, mul_pow, Real.sq_sqrt (by norm_num)]
      linarith
    have hnn : 0 ≤ Real.sqrt (2 * rlog (1 / α)) + Real.sqrt (2 * rlog (1 / β)) := by positivity
    nlinarith [mul_nonneg hΔ.le (Real.sqrt_nonneg n)]
  let A : Set (ι → ℝ) := {y | t₁ ≤ (-σ) * (y k₀ - θ₀ k₀)}
  have hA : MeasurableSet A := by
    have hm : Measurable (fun y : ι → ℝ => (-σ) * (y k₀ - θ₀ k₀)) :=
      measurable_const_mul_real _ (measurable_sub_real (measurable_pi_apply k₀) measurable_const)
    exact hm (measurableSet_Ici_real t₁)
  have hach : ∀ ρ : ℝ, AchievableUnshifted n L α β (fun _ : Unit => w) θ₀ Set.univ (fun _ => ρ) :=
    by
    intro ρ
    refine ⟨fun y => if y ∈ A then (1 : ℝ) else 0, isTest_indicator hA, ?_, ?_⟩
    · rw [expectTest_indicator]
      have ht := seqMeasure_coord_tail_le hn θ₀ k₀ (σ := -σ) (by nlinarith) ht1
      have hval : rexp (-(n * t₁ ^ 2 / 2)) = α := by
        dsimp only [t₁]; rw [Real.sq_sqrt (by positivity)]
        have : -(n * (2 * rlog (1 / α) / n) / 2) = -rlog (1 / α) := by field_simp [hn.ne']
        rw [this, one_div, rlog_inv hα0, neg_neg, rexp_rlog hα0]
      rw [hval] at ht
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
      rwa [ENNReal.toReal_ofReal hα0.le] at hto
    · intro _ _ θ hθ
      rw [expectTest_indicator_one_sub _ hA]
      have hsub : Aᶜ ⊆ {y : ι → ℝ | t₂ ≤ σ * (y k₀ - θ k₀)} := by
        intro y hy
        simp only [Set.mem_compl_iff, A, Set.mem_ofPred_eq, not_le] at hy
        have hsep_θ := hsep θ hθ.1
        change t₂ ≤ σ * (y k₀ - θ k₀)
        linarith [show σ * (y k₀ - θ k₀) = σ * (θ₀ k₀ - θ k₀) - (-σ) * (y k₀ - θ₀ k₀) by ring]
      have ht := ((seqMeasure n θ).mono hsub).trans (seqMeasure_coord_tail_le hn θ k₀ hσ ht2)
      have hval : rexp (-(n * t₂ ^ 2 / 2)) = β := by
        dsimp only [t₂]; rw [Real.sq_sqrt (by positivity)]
        have : -(n * (2 * rlog (1 / β) / n) / 2) = -rlog (1 / β) := by field_simp [hn.ne']
        rw [this, one_div, rlog_inv hβ0, neg_neg, rexp_rlog hβ0]
      rw [hval] at ht
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
      rwa [ENNReal.toReal_ofReal hβ0.le] at hto
  refine ⟨fun ρ _ => hach ρ, le_antisymm ?_ (Real.sInf_nonneg fun ρ hρ => hρ.1.le)⟩
  by_contra hpos; push Not at hpos
  let ρ := minimaxRadiusUnshifted n L α β w θ₀ / 2
  have hle : minimaxRadiusUnshifted n L α β w θ₀ ≤ ρ :=
    csInf_le ⟨0, fun r hr => hr.1.le⟩ ⟨by dsimp only [ρ]; linarith, hach ρ⟩
  dsimp only [ρ] at hle; linarith

/-- **Lemma L0(b) (Witness W1 — Non-constant baseline `f₀` exit):**
For any non-constant `θ₀` (`θ₀ kStar ≠ 0` at `kStar ≠ 0`), for all `s > s_crit` and sufficiently
large `n`,
every `ρ > 0` is unshifted-achievable and `minimaxRadiusUnshifted n L α β (isoWeight s) θ₀ = 0`. -/
theorem guardrail_nonconst_exit {d : ℕ} {n L α β s : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (θ₀ : (Fin d → ℤ) → ℝ) (kStar : Fin d → ℤ) (hkne : kStar ≠ 0) (hθne : θ₀ kStar ≠ 0)
    (hs : max 0 (rlog (L ^ 2 / (θ₀ kStar) ^ 2) / rlog (1 + (latNormSq kStar : ℝ))) < s)
    (hn_ge : 2 * (Real.sqrt (rlog (1 / α)) + Real.sqrt (rlog (1 / β))) ^ 2 /
      (|θ₀ kStar| - L * rpow (1 + (latNormSq kStar : ℝ)) (-s / 2)) ^ 2 ≤ n) :
    (∀ ρ : ℝ, 0 < ρ →
      AchievableUnshifted n L α β (fun _ : Unit => isoWeight s) θ₀ Set.univ (fun _ => ρ)) ∧
      minimaxRadiusUnshifted n L α β (isoWeight s) θ₀ = 0 := by
  have hs0 : 0 < s := lt_of_le_of_lt (le_max_left _ _) hs
  have hs_gt : rlog (L ^ 2 / (θ₀ kStar) ^ 2) / rlog (1 + (latNormSq kStar : ℝ)) < s :=
    lt_of_le_of_lt (le_max_right _ _) hs
  have hnorm1 : (1 : ℝ) ≤ (latNormSq kStar : ℝ) := by exact_mod_cast latNormSq_pos_of_ne_zero hkne
  have hbase_gt1 : 1 < 1 + (latNormSq kStar : ℝ) := by linarith
  have hlog_pos : 0 < rlog (1 + (latNormSq kStar : ℝ)) := rlog_pos hbase_gt1
  have hΔ_pos : 0 < |θ₀ kStar| - L * rpow (1 + (latNormSq kStar : ℝ)) (-s / 2) := by
    have h1 : rlog (L ^ 2 / (θ₀ kStar) ^ 2) < s * rlog (1 + (latNormSq kStar : ℝ)) :=
      (div_lt_iff₀ hlog_pos).mp hs_gt
    have h2 : L ^ 2 / (θ₀ kStar) ^ 2 < rpow (1 + (latNormSq kStar : ℝ)) s := by
      rw [rpow_of_pos (by
        linarith),
        ← rexp_rlog
        (div_pos (sq_pos_of_pos hL) (sq_pos_of_pos (abs_pos.mpr hθne) |>.trans_eq (sq_abs _)))]
      exact rexp_lt_rexp.mpr h1
    have h3 : L ^ 2 * rpow (1 + (latNormSq kStar : ℝ)) (-s) < (θ₀ kStar) ^ 2 := by
      rw [rpow_neg (by linarith)]
      have h2' := (div_lt_iff₀ (sq_pos_of_ne_zero hθne)).mp h2
      have hpos := rpow_pos (by linarith : 0 < 1 + (latNormSq kStar : ℝ)) s
      have := mul_lt_mul_of_pos_right h2' (inv_pos.mpr hpos)
      have hrew : rpow (1 + (latNormSq kStar : ℝ)) s * (θ₀ kStar) ^ 2 *
        (rpow (1 + (latNormSq kStar : ℝ)) s)⁻¹ =
          (θ₀ kStar) ^ 2 := by field_simp [hpos.ne']
      linarith
    have hsq : (L * rpow (1 + (latNormSq kStar : ℝ)) (-s / 2)) ^ 2 < |θ₀ kStar| ^ 2 := by
      rw [mul_pow, ← rpow_two (rpow_pos (by linarith) _), rpow_mul (by linarith), sq_abs]
      have : (-s / 2) * 2 = -s := by ring
      rwa [this]
    have hnn : 0 ≤ L * rpow (1 + (latNormSq kStar : ℝ)) (-s / 2) :=
      mul_nonneg hL.le (rpow_nonneg (by linarith) _)
    nlinarith [abs_nonneg (θ₀ kStar)]
  let σ : ℝ := if 0 < θ₀ kStar then 1 else -1
  have hσ2 : σ ^ 2 = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hσabs : σ * θ₀ kStar = |θ₀ kStar| := by
    dsimp only [σ]; split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hθne)]
  refine guardrail_single_coord_exit hn hα0 hα1 hβ0 hβ1 hΔ_pos kStar σ hσ2 (fun θ hθ => ?_) hn_ge
  have hcoord :=
    coord_sq_le_of_mem_ellipsoid (fun k => (one_le_isoWeight hs0.le k).trans' zero_le_one) hθ kStar
  have hbound : |θ kStar| ≤ L * rpow (1 + (latNormSq kStar : ℝ)) (-s / 2) := by
    have hsq : |θ kStar| ^ 2 ≤ (L * rpow (1 + (latNormSq kStar : ℝ)) (-s / 2)) ^ 2 := by
      rw [sq_abs, mul_pow, ← rpow_two (rpow_pos (by linarith) _), rpow_mul (by linarith),
        show (-s / 2) * 2 = -s by ring, rpow_neg (by linarith)]
      have hpos := rpow_pos (by linarith : 0 < 1 + (latNormSq kStar : ℝ)) s
      unfold isoWeight at hcoord
      have := mul_le_mul_of_nonneg_right hcoord (inv_nonneg.mpr hpos.le)
      have hrew : rpow (1 + (latNormSq kStar : ℝ)) s * θ kStar ^ 2 *
        (rpow (1 + (latNormSq kStar : ℝ)) s)⁻¹ =
          θ kStar ^ 2 := by field_simp [hpos.ne']
      rwa [hrew] at this
    have hnn :=
      mul_nonneg hL.le (rpow_nonneg (by linarith : 0 < 1 + (latNormSq kStar : ℝ)) (-s / 2))
    nlinarith [abs_nonneg (θ kStar)]
  have hσθ : σ * θ kStar ≤ |θ kStar| := by
    dsimp only [σ]; split_ifs
    · rw [one_mul]; exact le_abs_self _
    · rw [neg_one_mul]; exact neg_le_abs _
  linarith [show σ * (θ₀ kStar - θ kStar) = σ * θ₀ kStar - σ * θ kStar by ring]


end ProblemDefinitionsAndL0
end SolveAll.AdaptiveMinimaxNonparametricTesting

end

end Papers.adaptive_minimax_testing
