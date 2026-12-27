module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Underparameterized Optimal Subsample Sizes in Infinite-Ensemble M-Estimator
Subagging",
Hexagon 2612.01042v1 (9 December 2026), https://hexagonmath.org/2612.01042v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/subagging-optimal-k-lean/tree/fbb1cfba74831159484aba0ef6ad7c68fb8976ab
-/

public import Papers.subagging_optimal_k.Part09

/-!
# Underparameterized Optimal Subsample Sizes in Infinite-Ensemble M-Estimator Subagging (Part 10)

Part 10 of 14 of the Lean 4 formalization of Hexagon `2612.01042v1`.
-/

namespace Papers.subagging_optimal_k

@[expose] public section

noncomputable section
open Filter Topology BigOperators Matrix
namespace SolveAll.SubaggingOptimalSubsampleSize

lemma dataPolyGrowth_ridgeTestVec_absDot {n m p : ℕ} (hmn : m ≤
  n) {ε : ℝ} (hε : 0 < ε) (i : Fin n) :
    DataPolyGrowth n p (fun X _ z => |dot (X i) (ridgeTestVec hmn ε X z)|) := by
  have hcont : Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin p → ℝ) × (Fin n → ℝ) =>
      |dot (q.1 i) (ridgeTestVec hmn ε q.1 q.2.2)|) :=
    continuous_abs.comp (continuous_dot.comp (((continuous_apply i).comp continuous_fst).prodMk
      (continuous_ridgeTestVec hmn hε)))
  refine ⟨hcont, 1 + ε⁻¹, 2, by positivity, fun X θ z => ?_⟩
  rw [abs_abs]
  have hcs : |dot (X i) (ridgeTestVec hmn ε X z)| ≤
    sqNorm (X i) + sqNorm (ridgeTestVec hmn ε X z) := by
    have ha := abs_dot_le_sqrt_mul_sqrt (X i) (ridgeTestVec hmn ε X z)
    have hsq := sq_nonneg (Real.sqrt (sqNorm (X i)) - Real.sqrt (sqNorm (ridgeTestVec hmn ε X z)))
    have hA := Real.sq_sqrt (sqNorm_nonneg (X i))
    have hB := Real.sq_sqrt (sqNorm_nonneg (ridgeTestVec hmn ε X z))
    nlinarith [sqNorm_nonneg (X i), sqNorm_nonneg (ridgeTestVec hmn ε X z)]
  have hXi : sqNorm (X i) ≤ matProdPoly 2 X * prodPoly 2 θ * prodPoly 2 z := by
    have ha := le_trans (sqNorm_le_prodPoly_two (X i)) (prodPoly_row_le_matProdPoly 2 X i)
    have hb := one_le_prodPoly 2 θ; have hc := one_le_prodPoly 2 z
    have h1' : matProdPoly 2 X ≤ matProdPoly 2 X * prodPoly 2 θ := by
      nlinarith [matProdPoly_nonneg 2 X]
    nlinarith [mul_nonneg (matProdPoly_nonneg 2 X) (prodPoly_nonneg 2 θ)]
  have hd : sqNorm (ridgeTestVec hmn ε X z) ≤
    ε⁻¹ * (matProdPoly 2 X * prodPoly 2 θ * prodPoly 2 z) := by
    have hb : sqNorm (ridgeTestVec hmn ε X z) ≤
      ε⁻¹ * sqNorm (fun l : Fin m => z ⟨l.val, lt_of_lt_of_le l.isLt hmn⟩) :=
      (gramEps_inv_bounds hε (subRows hmn X) (fun l : Fin m =>
        z ⟨l.val, lt_of_lt_of_le l.isLt hmn⟩)).2.2.1
    exact le_trans
      (le_trans hb
      (mul_le_mul_of_nonneg_left (sqNorm_subNoise_le_prodPoly_two hmn z)
      (inv_nonneg.mpr (le_of_lt hε))))
      (mul_le_mul_of_nonneg_left (prodPoly_le_data_prod 2 X θ z) (inv_nonneg.mpr (le_of_lt hε)))
  linarith

/-- **Part 2a Main Lemma**: For `p ≥ 100`, `p / 4 < k`, `100 * k ≤ 101 * p`, `k ≤ n`, `0 < λ ≤ λ₀`,
    the expected absolute residual on row `0` of `baseLearner (firstK n k)` satisfies `E[|r₀|] ≤
    40000`. -/
lemma dataE_abs_resid_firstK_le {n p k : ℕ} (hp : 100 ≤ p) (hkn : k ≤ n)
    (hk_lo : p < 4 * k) (hk_hi : 100 * k ≤ 101 * p) {lam : ℝ} (hlam : 0 < lam) (hlam_le : lam ≤
      lam0) :
    let I0 := firstK n k
    let r0 : (Fin n → Fin p → ℝ) → (Fin p → ℝ) → (Fin n → ℝ) → ℝ := fun X θ z =>
      responseVec X θ z ⟨0, by omega⟩ -
        dot (X ⟨0, by omega⟩) (baseLearner I0 lam X (responseVec X θ z))
    dataE n p (fun X θ z => |r0 X θ z|) ≤ 40000 := by
  intro I0 r0
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos_nat : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let m : ℕ := min k (96 * p / 100)
  have hmk : m ≤ k := min_le_left _ _
  have hmn : m ≤ n := le_trans hmk hkn
  have hm96 : 100 * m ≤ 96 * p := by
    have : m ≤ 96 * p / 100 := min_le_right _ _
    omega
  have hmp2 : m + 2 ≤ p := by omega
  let ε : ℝ := 1 / 10 ^ 6
  have hε : 0 < ε := by dsimp [ε]; positivity
  -- Helper: `DataPolyGrowth` for `|r_i|` for any `i : Fin n`
  have hpg_abs_r : ∀ i : Fin n,
      DataPolyGrowth n p (fun X θ z =>
        |responseVec X θ z i - dot (X i) (baseLearner I0 lam X (responseVec X θ z))|) := by
    intro i
    have hcont : Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin p → ℝ) × (Fin n → ℝ) =>
        |responseVec q.1 q.2.1 q.2.2 i -
          dot (q.1 i) (baseLearner I0 lam q.1 (responseVec q.1 q.2.1 q.2.2))|) :=
      continuous_abs.comp (((continuous_apply i).comp continuous_responseVec_triple).sub
        (continuous_dot.comp
          (((continuous_apply i).comp continuous_fst).prodMk
          (continuous_baseLearner_triple I0 hlam))))
    refine ⟨hcont, 2 + (1 + (2 / lam) * (2 * (n : ℝ))), 2, by positivity, fun X θ z => ?_⟩
    rw [abs_abs]
    have h1 : |responseVec X θ z i| ≤ 2 * matProdPoly 1 X * prodPoly 1 θ * prodPoly 1 z := by
      have htri : |responseVec X θ z i| ≤ |dot (X i) θ| + |z i| := abs_add_le _ _
      have hd := le_trans (abs_dot_le_prodPoly (X i) θ)
        (mul_le_mul_of_nonneg_right (prodPoly_row_le_matProdPoly 1 X i) (prodPoly_nonneg 1 θ))
      have hz := le_trans (abs_apply_le_prodPoly_one z i) (prodPoly_le_data_prod 1 X θ z)
      have h1z := one_le_prodPoly 1 z
      have hA : matProdPoly 1 X * prodPoly 1 θ ≤ matProdPoly 1 X * prodPoly 1 θ * prodPoly 1 z := by
        nlinarith [mul_nonneg (matProdPoly_nonneg 1 X) (prodPoly_nonneg 1 θ)]
      linarith
    have h2 : |dot (X i) (baseLearner I0 lam X (responseVec X θ z))|
        ≤ (1 + (2 / lam) * (2 * (n : ℝ))) * matProdPoly 2 X * prodPoly 2 θ * prodPoly 2 z := by
      have hcs : |dot (X i) (baseLearner I0 lam X (responseVec X θ z))|
          ≤ sqNorm (X i) + sqNorm (baseLearner I0 lam X (responseVec X θ z)) := by
        have ha := abs_dot_le_sqrt_mul_sqrt (X i) (baseLearner I0 lam X (responseVec X θ z))
        have hsq :=
          sq_nonneg (Real.sqrt (sqNorm (X i)) -
          Real.sqrt (sqNorm (baseLearner I0 lam X (responseVec X θ z))))
        have hA := Real.sq_sqrt (sqNorm_nonneg (X i))
        have hB := Real.sq_sqrt (sqNorm_nonneg (baseLearner I0 lam X (responseVec X θ z)))
        nlinarith [sqNorm_nonneg (X i), sqNorm_nonneg (baseLearner I0 lam X (responseVec X θ z))]
      have hXi : sqNorm (X i) ≤ matProdPoly 2 X * prodPoly 2 θ * prodPoly 2 z := by
        have ha := le_trans (sqNorm_le_prodPoly_two (X i)) (prodPoly_row_le_matProdPoly 2 X i)
        have hb := one_le_prodPoly 2 θ; have hc := one_le_prodPoly 2 z
        have h1' : matProdPoly 2 X ≤ matProdPoly 2 X * prodPoly 2 θ := by
          nlinarith [matProdPoly_nonneg 2 X]
        nlinarith [mul_nonneg (matProdPoly_nonneg 2 X) (prodPoly_nonneg 2 θ)]
      have hbL : sqNorm (baseLearner I0 lam X (responseVec X θ z))
          ≤ (2 / lam) * (2 * (n : ℝ)) * matProdPoly 2 X * prodPoly 2 θ * prodPoly 2 z := by
        have hsq := baseLearner_sqNorm_le I0 hlam X (responseVec X θ z)
        have hsum := sum_abs_responseVec_le I0 X θ z
        have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 / lam)
        have hm12 := mul_le_mul (matProdPoly_mono (by norm_num : 1 ≤ 2) X)
          (prodPoly_mono (by norm_num : 1 ≤ 2) θ) (prodPoly_nonneg 1 θ) (matProdPoly_nonneg 2 X)
        have hm123 := mul_le_mul hm12 (prodPoly_mono (by norm_num : 1 ≤ 2) z) (prodPoly_nonneg 1 z)
          (mul_nonneg (matProdPoly_nonneg 2 X) (prodPoly_nonneg 2 θ))
        have hm := mul_le_mul_of_nonneg_left hm123 (by positivity : 0 ≤ (2 / lam) * (2 * (n : ℝ)))
        linarith
      linarith
    have h1_2 : matProdPoly 1 X * prodPoly 1 θ * prodPoly 1 z
        ≤ matProdPoly 2 X * prodPoly 2 θ * prodPoly 2 z := by
      have hm12 := mul_le_mul (matProdPoly_mono (by norm_num : 1 ≤ 2) X)
        (prodPoly_mono (by norm_num : 1 ≤ 2) θ) (prodPoly_nonneg 1 θ) (matProdPoly_nonneg 2 X)
      exact mul_le_mul hm12 (prodPoly_mono (by norm_num : 1 ≤ 2) z) (prodPoly_nonneg 1 z)
        (mul_nonneg (matProdPoly_nonneg 2 X) (prodPoly_nonneg 2 θ))
    have htri :=
      abs_sub (responseVec X θ z i) (dot (X i) (baseLearner I0 lam X (responseVec X θ z)))
    linarith
  -- Step 1: By row-swap symmetry fixing `I0`, `E[|r_i|] = E[|r_0|]` for every `i ∈ I0`
  have hsymm : ∀ i ∈ I0,
      dataE n p (fun X θ z =>
        |responseVec X θ z i - dot (X i) (baseLearner I0 lam X (responseVec X θ z))|)
        = dataE n p (fun X θ z => |r0 X θ z|) := by
    intro i hi
    let z0 : Fin n := ⟨0, by omega⟩
    let σ := Equiv.swap z0 i
    have hmap : I0.map σ.symm.toEmbedding = I0 := by
      ext j
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨a, ha, rfl⟩
        have ha' : a.val < k := (Finset.mem_filter.mp ha).2
        have hi' : i.val < k := (Finset.mem_filter.mp hi).2
        by_cases h1 : a = z0
        · subst h1; simpa [σ, Equiv.swap_apply_left] using hi
        · by_cases h2 : a = i
          · subst h2; simp [σ, Equiv.swap_apply_right, I0, firstK, z0]; omega
          · simpa [σ, Equiv.swap_apply_of_ne_of_ne h1 h2] using ha
      · intro hj
        refine ⟨σ j, ?_, by simp [σ]⟩
        have hj' : j.val < k := (Finset.mem_filter.mp hj).2
        have hi' : i.val < k := (Finset.mem_filter.mp hi).2
        by_cases h1 : j = z0
        · subst h1; simpa [σ, Equiv.swap_apply_left] using hi
        · by_cases h2 : j = i
          · subst h2; simp [σ, Equiv.swap_apply_right, I0, firstK, z0]; omega
          · simpa [σ, Equiv.swap_apply_of_ne_of_ne h1 h2] using hj
    have heq_f : ∀ (X : Fin n → Fin p → ℝ) (θ : Fin p → ℝ) (z : Fin n → ℝ),
        |responseVec (X ∘ σ) θ (z ∘ σ) z0 -
          dot ((X ∘ σ) z0) (baseLearner I0 lam (X ∘ σ) (responseVec (X ∘ σ) θ (z ∘ σ)))|
          = |responseVec X θ z i - dot (X i) (baseLearner I0 lam X (responseVec X θ z))| := by
      intro X θ z
      have hresp : responseVec (X ∘ σ) θ (z ∘ σ) = (responseVec X θ z) ∘ σ := by ext l; rfl
      rw [hresp]
      have hbl := baseLearner_comp_perm I0 hlam σ X (responseVec X θ z)
      rw [hmap] at hbl
      rw [hbl]
      simp [Function.comp, σ, Equiv.swap_apply_left]
    have hperm := dataE_perm σ (hpg_abs_r z0)
    have hrew :
      (fun (X : Fin n → Fin p → ℝ) (θ : Fin p → ℝ) (z : Fin n → ℝ) =>
      |responseVec (X ∘ σ) θ (z ∘ σ) z0
          - dot ((X ∘ σ) z0) (baseLearner I0 lam (X ∘ σ) (responseVec (X ∘ σ) θ (z ∘ σ)))|)
        = fun (X : Fin n → Fin p → ℝ) (θ : Fin p → ℝ) (z : Fin n → ℝ) =>
          |responseVec X θ z i - dot (X i) (baseLearner I0 lam X (responseVec X θ z))| := by
      ext X θ z; exact heq_f X θ z
    rw [hrew] at hperm
    exact hperm
  -- Step 2: Deterministic optimality bound comparing `baseLearner I0` with `b* = θ + ridgeTestVec
  -- hmn ε X z`
  have hdet_obj : ∀ (X : Fin n → Fin p → ℝ) (θ : Fin p → ℝ) (z : Fin n → ℝ),
      ∑ i ∈ I0, |responseVec X θ z i - dot (X i) (baseLearner I0 lam X (responseVec X θ z))|
        ≤ (k : ℝ) / 2
          + (∑ i : Fin m,
            |z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩ -
            dot (X ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) (ridgeTestVec hmn ε X z)|)
          + (∑ i ∈ I0.filter (fun i : Fin n => m ≤ i.val),
            (|z i| + |dot (X i) (ridgeTestVec hmn ε X z)|))
          + lam * sqNorm θ + lam * sqNorm (ridgeTestVec hmn ε X z) := by
    intro X θ z
    let bStar := θ + ridgeTestVec hmn ε X z
    have hopt : mEstObj I0 lam X (responseVec X θ z) (baseLearner I0 lam X (responseVec X θ z))
        ≤ mEstObj I0 lam X (responseVec X θ z) bStar :=
      baseLearner_isMinOn I0 hlam X (responseVec X θ z) (Set.mem_univ bStar)
    rw [mEstObj_eq_sqNorm, mEstObj_eq_sqNorm] at hopt
    have h1 :
      (∑ i ∈ I0, |responseVec X θ z i - dot (X i) (baseLearner I0 lam X (responseVec X θ z))|) -
      (k : ℝ) / 2
        ≤ ∑ i ∈ I0,
          huberLoss (responseVec X θ z i - dot (X i) (baseLearner I0 lam X (responseVec X θ z))) :=
          by
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ I0) =>
        abs_sub_half_le_huberLoss (responseVec X θ z i -
          dot (X i) (baseLearner I0 lam X (responseVec X θ z)))
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_firstK hkn] at hsum
      linarith
    have hpen_nn : 0 ≤ (lam / 2) * sqNorm (baseLearner I0 lam X (responseVec X θ z)) :=
      mul_nonneg (by positivity) (sqNorm_nonneg _)
    have hbStar_pen : (lam / 2) * sqNorm bStar ≤
      lam * sqNorm θ + lam * sqNorm (ridgeTestVec hmn ε X z) := by
      have htri : sqNorm bStar ≤ 2 * sqNorm θ + 2 * sqNorm (ridgeTestVec hmn ε X z) := by
        have hnn := sqNorm_nonneg (θ - ridgeTestVec hmn ε X z)
        dsimp [bStar]; rw [sqNorm_add]; rw [sqNorm_sub] at hnn; linarith
      have := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ lam / 2)
      linarith
    have hbStar_loss : ∑ i ∈ I0, huberLoss (responseVec X θ z i - dot (X i) bStar)
        ≤ (∑ i : Fin m,
          |z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩ -
          dot (X ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) (ridgeTestVec hmn ε X z)|)
          + ∑ i ∈ I0.filter (fun i : Fin n => m ≤ i.val),
            (|z i| + |dot (X i) (ridgeTestVec hmn ε X z)|) := by
      have hres_eq : ∀ i : Fin n, responseVec X θ z i - dot (X i) bStar
          = z i - dot (X i) (ridgeTestVec hmn ε X z) := by
        intro i; unfold responseVec; dsimp [bStar]; rw [dot_add_right]; ring
      have hsplit : ∑ i ∈ I0, huberLoss (responseVec X θ z i - dot (X i) bStar)
          = (∑ i ∈ I0.filter (fun i : Fin n => i.val < m),
            huberLoss (z i - dot (X i) (ridgeTestVec hmn ε X z)))
            + ∑ i ∈ I0.filter (fun i : Fin n => ¬ i.val < m),
              huberLoss (z i - dot (X i) (ridgeTestVec hmn ε X z)) := by
        rw [← Finset.sum_filter_add_sum_filter_not I0 (fun i : Fin n => i.val < m)]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ => by rw [hres_eq i]
      rw [hsplit]
      have hA : ∑ i ∈ I0.filter (fun i : Fin n => i.val < m),
        huberLoss (z i - dot (X i) (ridgeTestVec hmn ε X z))
          ≤ ∑ i : Fin m,
            |z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩ -
            dot (X ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) (ridgeTestVec hmn ε X z)| := by
        have hle := Finset.sum_le_sum fun i (_ : i ∈ I0.filter (fun i : Fin n => i.val < m)) =>
          huberLoss_le_abs (z i - dot (X i) (ridgeTestVec hmn ε X z))
        have hbij : ∑ i ∈ I0.filter (fun i : Fin n => i.val < m),
          |z i - dot (X i) (ridgeTestVec hmn ε X z)|
            = ∑ i : Fin m,
              |z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩ -
              dot (X ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) (ridgeTestVec hmn ε X z)| := by
          refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
            (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hmn⟩, by
              simp only [Finset.mem_filter, I0, firstK, Finset.mem_univ, true_and]
              exact ⟨lt_of_lt_of_le j.isLt hmk, j.isLt⟩, Fin.ext rfl⟩)
            (fun _ _ => rfl)
        linarith
      have hB : ∑ i ∈ I0.filter (fun i : Fin n => ¬ i.val < m),
        huberLoss (z i - dot (X i) (ridgeTestVec hmn ε X z))
          ≤ ∑ i ∈ I0.filter (fun i : Fin n => m ≤ i.val),
            (|z i| + |dot (X i) (ridgeTestVec hmn ε X z)|) := by
        have hfilt : I0.filter (fun i : Fin n => ¬ i.val < m) =
          I0.filter (fun i : Fin n => m ≤ i.val) := by
          ext i; simp [not_lt]
        rw [hfilt]
        refine Finset.sum_le_sum fun i _ => le_trans (huberLoss_le_abs _) (abs_sub _ _)
      linarith
    have hstep1 :
      (∑ i ∈ I0, |responseVec X θ z i - dot (X i) (baseLearner I0 lam X (responseVec X θ z))|) -
      (k : ℝ) / 2
        ≤ ∑ i ∈ I0, huberLoss (responseVec X θ z i - dot (X i) bStar) + (lam / 2) * sqNorm bStar :=
          by
      have h12 :
        (∑ i ∈ I0, |responseVec X θ z i - dot (X i) (baseLearner I0 lam X (responseVec X θ z))|) -
        (k : ℝ) / 2
          ≤ ∑ i ∈ I0,
            huberLoss (responseVec X θ z i - dot (X i) (baseLearner I0 lam X (responseVec X θ z)))
            + (lam / 2) * sqNorm (baseLearner I0 lam X (responseVec X θ z)) := by
              linarith [h1, hpen_nn]
      exact le_trans h12 hopt
    have hstep2 : ∑ i ∈ I0,
      huberLoss (responseVec X θ z i - dot (X i) bStar) + (lam / 2) * sqNorm bStar
        ≤ (∑ i : Fin m,
          |z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩ -
          dot (X ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) (ridgeTestVec hmn ε X z)|)
          + (∑ i ∈ I0.filter (fun i : Fin n => m ≤ i.val),
            (|z i| + |dot (X i) (ridgeTestVec hmn ε X z)|))
          + (lam * sqNorm θ + lam * sqNorm (ridgeTestVec hmn ε X z)) :=
      add_le_add hbStar_loss hbStar_pen
    have hstep3 := le_trans hstep1 hstep2
    linarith [hstep3]
  -- Step 3: Bound expectations of all terms on the RHS of `hdet_obj`!
  have hden_pos : (0 : ℝ) < ((p - m : ℕ) : ℝ) - 1 := by
    have : (2 : ℝ) ≤ ((p - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ p - m)
    linarith
  have hratio : (p : ℝ) / (((p - m : ℕ) : ℝ) - 1) ≤ 100 / 3 := by
    have hden_ge : 3 * (p : ℝ) ≤ 100 * (((p - m : ℕ) : ℝ) - 1) := by
      have hnat : 3 * p + 100 ≤ 100 * (p - m) := by omega
      have hreal : 3 * (p : ℝ) + 100 ≤ 100 * ((p - m : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hm_ratio : (m : ℝ) * ((p : ℝ) / (((p - m : ℕ) : ℝ) - 1)) ≤ 32 * (p : ℝ) := by
    have hm_real : (m : ℝ) ≤ 96 / 100 * (p : ℝ) := by
      have : 100 * (m : ℝ) ≤ 96 * (p : ℝ) := by exact_mod_cast hm96
      linarith
    have h1 := mul_le_mul hm_real hratio (div_nonneg (Nat.cast_nonneg p) (le_of_lt hden_pos)) (by
      positivity)
    linarith
  have hrb := dataE_ridgeTestVec_bounds hmn hmp2 hε
  have hEd : dataE n p (fun X _ z => sqNorm (ridgeTestVec hmn ε X z)) ≤ 32 * (p : ℝ) * sigmaSq :=
    le_trans hrb.1 (mul_le_mul_of_nonneg_right hm_ratio (le_of_lt sigmaSq_pos))
  have hEres : dataE n p (fun X _ z => ∑ i : Fin m, (z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
        - dot (X ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) (ridgeTestVec hmn ε X z)) ^ 2)
      ≤ ε * (32 * (p : ℝ) * sigmaSq) := by
    have h1 :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm_ratio (le_of_lt sigmaSq_pos))
      (le_of_lt hε)
    have h2 : ε * (m : ℝ) * ((p : ℝ) / (((p - m : ℕ) : ℝ) - 1)) * sigmaSq
        = ε * ((m : ℝ) * ((p : ℝ) / (((p - m : ℕ) : ℝ) - 1)) * sigmaSq) := by ring
    exact le_trans hrb.2 (by rwa [h2])
  -- Bound `E[∑_{i < m} |z_i - ⟨x_i, d_ε⟩|] ≤ 1200 * k`
  let fIn : (Fin n → Fin p → ℝ) → (Fin p → ℝ) → (Fin n → ℝ) → ℝ := fun X _ z =>
    ∑ i : Fin m,
      |z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩ -
      dot (X ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) (ridgeTestVec hmn ε X z)|
  have hpg_fIn : DataPolyGrowth n p fIn := dataPolyGrowth_ridgeTestVec_fIn hmn hε
  have hpg_res := dataPolyGrowth_ridgeTestVec_resSq (p := p) hmn hε
  have hEfIn_le : dataE n p fIn ≤ 1200 * (k : ℝ) := by
    have hcs := dataE_cauchy_schwarz hpg_fIn (dataPolyGrowth_const 1)
    simp only [mul_one, one_pow, dataE_const] at hcs
    have hsq_pt : ∀ (X : Fin n → Fin p → ℝ) (θ : Fin p → ℝ) (z : Fin n → ℝ),
        (fIn X θ z) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, (z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
          - dot (X ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) (ridgeTestVec hmn ε X z)) ^ 2 :=
            fun X _ z => by
      have h1 := sq_sum_fin_le (fun i : Fin m => |z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
        - dot (X ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) (ridgeTestVec hmn ε X z)|)
      simpa [fIn, sq_abs] using h1
    have hmono :=
      dataE_mono (dataPolyGrowth_pow hpg_fIn 2) (dataPolyGrowth_const_mul (m : ℝ) hpg_res) hsq_pt
    rw [dataE_const_mul (m : ℝ) hpg_res] at hmono
    have hsq_le : (dataE n p fIn) ^ 2 ≤ (1200 * (k : ℝ)) ^ 2 := by
      have hm_le_k : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
      have hp_le_4k : (p : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast (le_of_lt hk_lo)
      have h1 : (m : ℝ) * (ε * (32 * (p : ℝ) * sigmaSq)) ≤
        (k : ℝ) * (ε * (32 * (4 * (k : ℝ)) * (100001 : ℝ) ^ 2)) := by
        have ha : 32 * (p : ℝ) * sigmaSq ≤ 32 * (4 * (k : ℝ)) * (100001 : ℝ) ^ 2 := by
          have := mul_le_mul hp_le_4k sigmaSq_le (le_of_lt sigmaSq_pos) (by positivity)
          have := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 32)
          linarith
        exact mul_le_mul hm_le_k (mul_le_mul_of_nonneg_left ha (le_of_lt hε))
          (mul_nonneg (le_of_lt hε) (mul_nonneg (by
            positivity) (le_of_lt sigmaSq_pos))) (Nat.cast_nonneg k)
      have hnum : ε * (32 * 4 * (100001 : ℝ) ^ 2) ≤ 1200 ^ 2 := by dsimp [ε]; norm_num
      have h2 : (k : ℝ) * (ε * (32 * (4 * (k : ℝ)) * (100001 : ℝ) ^ 2)) ≤ (1200 * (k : ℝ)) ^ 2 := by
        have hrew : (k : ℝ) * (ε * (32 * (4 * (k : ℝ)) * (100001 : ℝ) ^ 2))
            = (ε * (32 * 4 * (100001 : ℝ) ^ 2)) * (k : ℝ) ^ 2 := by ring
        rw [hrew, mul_pow]
        exact mul_le_mul_of_nonneg_right hnum (sq_nonneg _)
      have h3 : dataE n p (fun X θ z => (fIn X θ z) ^ 2) ≤
        (m : ℝ) * (ε * (32 * (p : ℝ) * sigmaSq)) :=
        le_trans hmono (mul_le_mul_of_nonneg_left hEres (Nat.cast_nonneg m))
      exact le_trans (le_trans hcs (le_trans h3 h1)) h2
    have hR : 0 ≤ 1200 * (k : ℝ) := by positivity
    have hrt := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq hR] at hrt
    exact le_trans (le_abs_self _) (by rwa [← Real.sqrt_sq_eq_abs])
  -- Bound out-of-block sum: `E[∑_{m ≤ i < k} (|z_i| + |⟨x_i, d_ε⟩|)] ≤ 38600 * k`
  let SOut := I0.filter (fun i : Fin n => m ≤ i.val)
  have hSOut_card : (SOut.card : ℝ) ≤ (1 / 16 : ℝ) * (k : ℝ) := by
    have hcard_eq : SOut.card = k - m := by
      have hdisj : (I0.filter (fun i : Fin n => i.val < m)).card + SOut.card = I0.card := by
        have h := Finset.card_filter_add_card_filter_not (s := I0) (p := fun i : Fin n => i.val < m)
        have hfilt : I0.filter (fun i : Fin n => ¬ i.val < m) = SOut := by
          ext i; simp [SOut, not_lt]
        rwa [hfilt] at h
      have hlt_card : (I0.filter (fun i : Fin n => i.val < m)).card = m := by
        have hbij : (I0.filter (fun i : Fin n => i.val < m)).card =
          (Finset.univ : Finset (Fin m)).card := by
          refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
            (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hmn⟩, by
              simp only [Finset.mem_filter, I0, firstK, Finset.mem_univ, true_and]
              exact ⟨lt_of_lt_of_le j.isLt hmk, j.isLt⟩, Fin.ext rfl⟩)
        simpa using hbij
      rw [hlt_card, card_firstK hkn] at hdisj
      omega
    rw [hcard_eq]
    by_cases hkm : k ≤ 96 * p / 100
    · have hm_eq : m = k := min_eq_left hkm
      rw [hm_eq, Nat.sub_self, Nat.cast_zero]; positivity
    · push Not at hkm
      have hm_eq : m = 96 * p / 100 := min_eq_right (le_of_lt hkm)
      have hnat : 16 * (k - m) ≤ k := by omega
      have hreal : 16 * ((k - m : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnat
      linarith
  have hpg_out_term : ∀ i ∈ SOut,
      DataPolyGrowth n p (fun X _ z => |z i| + |dot (X i) (ridgeTestVec hmn ε X z)|) := fun i _ =>
    dataPolyGrowth_add (dataPolyGrowth_abs_noise_coord i)
      (dataPolyGrowth_ridgeTestVec_absDot hmn hε i)
  have hEOut_le :
    dataE n p (fun X _ z => ∑ i ∈ SOut, (|z i| + |dot (X i) (ridgeTestVec hmn ε X z)|))
      ≤ 38600 * (k : ℝ) := by
    rw [dataE_finset_sum SOut _ hpg_out_term]
    have hterm_le : ∀ i ∈ SOut,
        dataE n p (fun X _ z => |z i| + |dot (X i) (ridgeTestVec hmn ε X z)|) ≤ 617600 := by
      intro i hi
      have him : m ≤ i.val := (Finset.mem_filter.mp hi).2
      rw [dataE_add (dataPolyGrowth_abs_noise_coord (p :=
        p) i) (dataPolyGrowth_ridgeTestVec_absDot (p := p) hmn hε i)]
      have hEz : dataE n p (fun _ _ z => |z i|) ≤ 50001 := by
        unfold dataE noiseE signalE gaussStdE
        simp only [piE_coord isLaw1_noise1E law1Swap_noise1E_noise1E i polyGrowth1_abs,
          piE_const isLaw1_g1E, designE_const]
        exact noise1E_abs_le
      have hEdot : dataE n p (fun X _ z => |dot (X i) (ridgeTestVec hmn ε X z)|) ≤ 567599 := by
        have hcs :=
          dataE_cauchy_schwarz (dataPolyGrowth_ridgeTestVec_absDot (p :=
          p) hmn hε i) (dataPolyGrowth_const 1)
        simp only [mul_one, one_pow, dataE_const, sq_abs] at hcs
        rw [dataE_dot_out_row_sq hmn hε i him] at hcs
        have h1 : (p : ℝ)⁻¹ * dataE n p (fun X _ z => sqNorm (ridgeTestVec hmn ε X z))
            ≤ 32 * (100001 : ℝ) ^ 2 := by
          have ha := mul_le_mul_of_nonneg_left hEd (inv_nonneg.mpr (le_of_lt hp_pos))
          have hcancel : (p : ℝ)⁻¹ * (32 * (p : ℝ) * sigmaSq) = 32 * sigmaSq := by
            field_simp [hp_pos.ne']
          rw [hcancel] at ha
          linarith [sigmaSq_le]
        have hsq : (dataE n p (fun X _ z => |dot (X i) (ridgeTestVec hmn ε X z)|)) ^ 2 ≤
          (567599 : ℝ) ^ 2 := by
          have hnum : 32 * (100001 : ℝ) ^ 2 ≤ (567599 : ℝ) ^ 2 := by norm_num
          exact le_trans hcs (le_trans h1 hnum)
        have hrt := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 567599)] at hrt
        exact le_trans (le_abs_self _) (by rwa [← Real.sqrt_sq_eq_abs])
      linarith
    have hsum := Finset.sum_le_sum hterm_le
    simp only [Finset.sum_const, nsmul_eq_mul] at hsum
    have hmul := mul_le_mul_of_nonneg_right hSOut_card (by norm_num : (0 : ℝ) ≤ 617600)
    linarith
  -- Step 4: Combine everything via `dataE_mono` on `hdet_obj`!
  have hpg_d := dataPolyGrowth_ridgeTestVec_sqNorm (p := p) hmn hε
  have hpg_lhs := dataPolyGrowth_finset_sum I0 _ (fun i _ => hpg_abs_r i)
  have hpg_out_sum := dataPolyGrowth_finset_sum SOut _ hpg_out_term
  have hpg_rhs := dataPolyGrowth_add
    (dataPolyGrowth_add (dataPolyGrowth_add (dataPolyGrowth_add (dataPolyGrowth_const ((k : ℝ) /
      2)) hpg_fIn)
      hpg_out_sum) (dataPolyGrowth_const_mul lam dataPolyGrowth_sqNorm_theta))
    (dataPolyGrowth_const_mul lam hpg_d)
  have hmono := dataE_mono hpg_lhs hpg_rhs hdet_obj
  rw [dataE_finset_sum I0 _ (fun i _ => hpg_abs_r i),
    dataE_add
      (dataPolyGrowth_add (dataPolyGrowth_add (dataPolyGrowth_add (dataPolyGrowth_const ((k : ℝ) /
      2)) hpg_fIn)
      hpg_out_sum) (dataPolyGrowth_const_mul lam dataPolyGrowth_sqNorm_theta))
      (dataPolyGrowth_const_mul lam hpg_d),
    dataE_add (dataPolyGrowth_add (dataPolyGrowth_add (dataPolyGrowth_const ((k : ℝ) / 2)) hpg_fIn)
      hpg_out_sum) (dataPolyGrowth_const_mul lam dataPolyGrowth_sqNorm_theta),
    dataE_add (dataPolyGrowth_add (dataPolyGrowth_const ((k : ℝ) / 2)) hpg_fIn) hpg_out_sum,
    dataE_add (dataPolyGrowth_const ((k : ℝ) / 2)) hpg_fIn,
    dataE_const, dataE_const_mul lam dataPolyGrowth_sqNorm_theta,
      dataE_const_mul lam hpg_d] at hmono
  have hlhs_eq : ∑ i ∈ I0, dataE n p (fun X θ z =>
        |responseVec X θ z i - dot (X i) (baseLearner I0 lam X (responseVec X θ z))|)
      = (k : ℝ) * dataE n p (fun X θ z => |r0 X θ z|) := by
    rw [Finset.sum_congr rfl hsymm, Finset.sum_const, nsmul_eq_mul, card_firstK hkn]
  have hEtheta : dataE n p (fun _ θ _ => sqNorm θ) = (p : ℝ) * rhoVal ^ 2 := by
    unfold dataE noiseE; simp only [piE_const isLaw1_noise1E, signalE_sqNorm, designE_const]
  have hpen_le : lam * ((p : ℝ) * rhoVal ^ 2) + lam * (32 * (p : ℝ) * sigmaSq) ≤ (k : ℝ) := by
    have hp_le_4k : (p : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast (le_of_lt hk_lo)
    have hlam0 : lam0 = 1 / 10 ^ 14 := rfl
    have hrho : rhoVal = 100 := rfl
    have ha : (p : ℝ) * rhoVal ^ 2 + 32 * (p : ℝ) * sigmaSq
        ≤ 4 * (k : ℝ) * 100 ^ 2 + 32 * (4 * (k : ℝ)) * (100001 : ℝ) ^ 2 := by
      rw [hrho]
      have h1' : (p : ℝ) * sigmaSq ≤ 4 * (k : ℝ) * (100001 : ℝ) ^ 2 :=
        mul_le_mul hp_le_4k sigmaSq_le (le_of_lt sigmaSq_pos) (by positivity)
      linarith
    have h1 : lam * ((p : ℝ) * rhoVal ^ 2 + 32 * (p : ℝ) * sigmaSq)
        ≤ (1 / 10 ^ 14 : ℝ) * (4 * (k : ℝ) * 100 ^ 2 + 32 * (4 * (k : ℝ)) * (100001 : ℝ) ^ 2) :=
      mul_le_mul (by linarith) ha
        (add_nonneg (by positivity) (mul_nonneg (by positivity) (le_of_lt sigmaSq_pos))) (by
          positivity)
    have hnum : (1 / 10 ^ 14 : ℝ) * (4 * 100 ^ 2 + 32 * 4 * (100001 : ℝ) ^ 2) ≤ 1 := by norm_num
    have h2 : (1 / 10 ^ 14 : ℝ) * (4 * (k : ℝ) * 100 ^ 2 + 32 * (4 * (k : ℝ)) * (100001 : ℝ) ^ 2) ≤
      (k : ℝ) := by
      have hrew : (1 / 10 ^ 14 : ℝ) *
        (4 * (k : ℝ) * 100 ^ 2 + 32 * (4 * (k : ℝ)) * (100001 : ℝ) ^ 2)
          = ((1 / 10 ^ 14 : ℝ) * (4 * 100 ^ 2 + 32 * 4 * (100001 : ℝ) ^ 2)) * (k : ℝ) := by ring
      rw [hrew]
      have := mul_le_mul_of_nonneg_right hnum (le_of_lt hk_pos)
      rwa [one_mul] at this
    linarith
  have hlam_d := mul_le_mul_of_nonneg_left hEd (le_of_lt hlam)
  rw [hlhs_eq, hEtheta] at hmono
  have htot : (k : ℝ) * dataE n p (fun X θ z => |r0 X θ z|) ≤ (k : ℝ) * 40000 := by
    have hA : (k : ℝ) / 2 + dataE n p fIn
        + dataE n p (fun X _ z => ∑ i ∈ SOut, (|z i| + |dot (X i) (ridgeTestVec hmn ε X z)|))
        ≤ (k : ℝ) / 2 + 1200 * (k : ℝ) + 38600 * (k : ℝ) :=
      add_le_add (add_le_add le_rfl hEfIn_le) hEOut_le
    have hB : lam * ((p : ℝ) * rhoVal ^ 2) +
      lam * dataE n p (fun X _ z => sqNorm (ridgeTestVec hmn ε X z))
        ≤ (k : ℝ) :=
      le_trans (add_le_add le_rfl hlam_d) hpen_le
    have hAB : ((k : ℝ) / 2 + dataE n p fIn
          + dataE n p (fun X _ z => ∑ i ∈ SOut, (|z i| + |dot (X i) (ridgeTestVec hmn ε X z)|)))
          + lam * ((p : ℝ) * rhoVal ^ 2) +
            lam * dataE n p (fun X _ z => sqNorm (ridgeTestVec hmn ε X z))
        ≤ (k : ℝ) / 2 + 1200 * (k : ℝ) + 38600 * (k : ℝ) + (k : ℝ) := by
      have := add_le_add hA hB
      linarith
    have hle := le_trans hmono hAB
    linarith [hk_pos]
  exact le_of_mul_le_mul_left htot hk_pos

/-! ### Section 5b: Conditional Hajek Projection and Part 2 Lower Bound (`expectedRisk_ge_part2`) -/

/-- Smooth Huber gap inequality: for all `z, a : ℝ`, `|z| - 1/4 - |z - a| ≤ huberDeriv z * a`. -/
lemma abs_sub_quarter_sub_abs_le_huberDeriv (z a : ℝ) :
    |z| - 1 / 4 - |z - a| ≤ huberDeriv z * a := by
  have h1 : huberDeriv z * (z - a) ≤ |z - a| := by
    have habs : |huberDeriv z * (z - a)| ≤ |z - a| := by
      rw [abs_mul]
      have := mul_le_mul_of_nonneg_right (huberDeriv_abs_le_one z) (abs_nonneg (z - a))
      rwa [one_mul] at this
    exact le_trans (le_abs_self _) habs
  have h2 : |z| - 1 / 4 ≤ huberDeriv z * z := by
    unfold huberDeriv
    by_cases hz1 : z ≤ -1
    · have hmin : min 1 z = z := min_eq_right (by linarith)
      have hmax : max (-1) z = -1 := max_eq_left hz1
      rw [hmin, hmax, abs_of_nonpos (by linarith)]; linarith
    · push Not at hz1
      by_cases hz2 : z ≤ 1
      · have hmin : min 1 z = z := min_eq_right hz2
        have hmax : max (-1) z = z := max_eq_right (le_of_lt hz1)
        rw [hmin, hmax]
        have hsq : 0 ≤ (|z| - 1 / 2) ^ 2 := sq_nonneg _
        have hzz : z * z = |z| ^ 2 := by rw [sq_abs]; ring
        nlinarith
      · push Not at hz2
        have hmin : min 1 z = 1 := min_eq_left (le_of_lt hz2)
        have hmax : max (-1) (1 : ℝ) = 1 := max_eq_right (by norm_num)
        rw [hmin, hmax, abs_of_pos (by linarith)]; linarith
  linarith

lemma continuous_huberDeriv : Continuous huberDeriv := by
  unfold huberDeriv
  exact continuous_const.max (continuous_const.min continuous_id)

lemma polyGrowth1_huberDeriv : PolyGrowth1 huberDeriv :=
  ⟨continuous_huberDeriv, 1, 0, zero_le_one, fun r => by simpa using huberDeriv_abs_le_one r⟩

lemma noise1E_huberDeriv : noise1E huberDeriv = 0 := by
  have hneg := noise1E_neg_arg polyGrowth1_huberDeriv
  have hrew : (fun t => huberDeriv (-t)) = fun t => (-1 : ℝ) * huberDeriv t := by
    ext t; rw [huberDeriv_neg]; ring
  rw [hrew, noise1E_const_mul (-1) polyGrowth1_huberDeriv] at hneg
  linarith

lemma signalE_const (p : ℕ) (c : ℝ) : signalE p (fun _ => c) = c := piE_const isLaw1_g1E p c

lemma signalE_add {p : ℕ} {f g : (Fin p → ℝ) → ℝ} (hf : PolyGrowth p f) (hg : PolyGrowth p g) :
    signalE p (fun θ => f θ + g θ) = signalE p f + signalE p g :=
  piE_add isLaw1_g1E (polyGrowth_comp_smul _ hf) (polyGrowth_comp_smul _ hg)

lemma signalE_const_mul {p : ℕ} (c : ℝ) {f : (Fin p → ℝ) → ℝ} (hf : PolyGrowth p f) :
    signalE p (fun θ => c * f θ) = c * signalE p f :=
  piE_const_mul isLaw1_g1E c (polyGrowth_comp_smul _ hf)

lemma signalE_mono {p : ℕ} {f g : (Fin p → ℝ) → ℝ} (hf : PolyGrowth p f) (hg : PolyGrowth p g)
    (hle : ∀ θ, f θ ≤ g θ) : signalE p f ≤ signalE p g :=
  piE_mono isLaw1_g1E (polyGrowth_comp_smul _ hf) (polyGrowth_comp_smul _ hg) (fun _ => hle _)

lemma noise1E_abs_le_of_bound {h : ℝ → ℝ} {B : ℝ} {m : ℕ}
    (hh : PolyGrowth1 h) (_hB : 0 ≤ B) (hbd : ∀ z, |h z| ≤ B * (1 + |z|) ^ m) :
    |noise1E h| ≤ noise1E (fun t => (1 + |t|) ^ m) * B := by
  have hpm : PolyGrowth1 (fun t => (1 + |t|) ^ m) :=
    polyGrowth1_pow (polyGrowth1_add (polyGrowth1_const 1) polyGrowth1_abs) m
  have hup := noise1E_mono hh (polyGrowth1_const_mul B hpm) (fun z => (abs_le.mp (hbd z)).2)
  have hlo := noise1E_mono (polyGrowth1_const_mul (-B) hpm) hh (fun z => by
    have := (abs_le.mp (hbd z)).1; linarith)
  rw [noise1E_const_mul B hpm] at hup
  rw [noise1E_const_mul (-B) hpm] at hlo
  rw [abs_le]; constructor <;> linarith

lemma gaussRowE_sqNorm {p : ℕ} (hp : 1 ≤ p) : gaussRowE p sqNorm = 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold gaussRowE
  have hrew : (fun u : Fin p → ℝ => sqNorm ((Real.sqrt (p : ℝ))⁻¹ • u))
      = fun u => (p : ℝ)⁻¹ * sqNorm u := by
    ext u; rw [sqNorm_smul, inv_pow, Real.sq_sqrt (le_of_lt hp_pos)]
  rw [hrew]
  unfold gaussStdE
  have hpg_sq : PolyGrowth p (sqNorm (p := p)) :=
    ⟨continuous_sqNorm, 1, 2, zero_le_one, fun u => by
      rw [abs_of_nonneg (sqNorm_nonneg u), one_mul]; exact sqNorm_le_prodPoly_two u⟩
  rw [piE_const_mul isLaw1_g1E (p : ℝ)⁻¹ hpg_sq]
  change (p : ℝ)⁻¹ * gaussStdE p sqNorm = 1
  rw [gaussStdE_sqNorm p]
  exact inv_mul_cancel₀ hp_pos.ne'

/-- Expectation over `(X, z)` given fixed `θ`. -/
def xzE (n p : ℕ) (F : (Fin n → Fin p → ℝ) → (Fin n → ℝ) → ℝ) : ℝ :=
  designE n p (fun X => noiseE n (fun z => F X z))

/-- Integrability predicate for functions of `(X, z)`. -/
def XZPolyGrowth (n p : ℕ) (F : (Fin n → Fin p → ℝ) → (Fin n → ℝ) → ℝ) : Prop :=
  Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin n → ℝ) => F q.1 q.2) ∧
  ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ X z, |F X z| ≤ C * matProdPoly m X * prodPoly m z

/-- Expectation over one sample `(x₀, z₀) ~ N(0, I_p/p) ⊗ F_z`. -/
def rnE (p : ℕ) (g : (Fin p → ℝ) → ℝ → ℝ) : ℝ :=
  gaussRowE p (fun x => noise1E (fun z => g x z))

/-- Integrability predicate for functions of one sample `(x₀, z₀)`. -/
def RNPolyGrowth (p : ℕ) (g : (Fin p → ℝ) → ℝ → ℝ) : Prop :=
  Continuous (fun q : (Fin p → ℝ) × ℝ => g q.1 q.2) ∧
  ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ x z, |g x z| ≤ C * prodPoly m x * (1 + |z|) ^ m

lemma xzPolyGrowth_const {n p : ℕ} (c : ℝ) : XZPolyGrowth n p (fun _ _ => c) :=
  ⟨continuous_const, |c|, 0, abs_nonneg c, fun X z => by
    simp [matProdPoly, prodPoly_zero]⟩

lemma xzPolyGrowth_add {n p : ℕ} {F G : (Fin n → Fin p → ℝ) → (Fin n → ℝ) → ℝ}
    (hF : XZPolyGrowth n p F) (hG : XZPolyGrowth n p G) :
    XZPolyGrowth n p (fun X z => F X z + G X z) := by
  rcases hF with ⟨hFc, C1, m1, hC1, hbd1⟩
  rcases hG with ⟨hGc, C2, m2, hC2, hbd2⟩
  refine ⟨hFc.add hGc, C1 + C2, max m1 m2, by linarith, fun X z => ?_⟩
  have h1 : |F X z| ≤ C1 * matProdPoly (max m1 m2) X * prodPoly (max m1 m2) z := by
    have hm :=
      mul_le_mul (matProdPoly_mono (le_max_left m1 m2) X) (prodPoly_mono (le_max_left m1 m2) z)
      (prodPoly_nonneg m1 z) (matProdPoly_nonneg (max m1 m2) X)
    have := mul_le_mul_of_nonneg_left hm hC1
    linarith [hbd1 X z]
  have h2 : |G X z| ≤ C2 * matProdPoly (max m1 m2) X * prodPoly (max m1 m2) z := by
    have hm :=
      mul_le_mul (matProdPoly_mono (le_max_right m1 m2) X) (prodPoly_mono (le_max_right m1 m2) z)
      (prodPoly_nonneg m2 z) (matProdPoly_nonneg (max m1 m2) X)
    have := mul_le_mul_of_nonneg_left hm hC2
    linarith [hbd2 X z]
  exact le_trans (abs_add_le _ _) (by linarith)

lemma xzPolyGrowth_const_mul {n p : ℕ} (c : ℝ) {F : (Fin n → Fin p → ℝ) → (Fin n → ℝ) → ℝ}
    (hF : XZPolyGrowth n p F) : XZPolyGrowth n p (fun X z => c * F X z) := by
  rcases hF with ⟨hFc, C, m, hC, hbd⟩
  refine ⟨continuous_const.mul hFc, |c| * C, m, mul_nonneg (abs_nonneg c) hC, fun X z => ?_⟩
  rw [abs_mul]
  have := mul_le_mul_of_nonneg_left (hbd X z) (abs_nonneg c)
  linarith

lemma xzPolyGrowth_sub {n p : ℕ} {F G : (Fin n → Fin p → ℝ) → (Fin n → ℝ) → ℝ}
    (hF : XZPolyGrowth n p F) (hG : XZPolyGrowth n p G) :
    XZPolyGrowth n p (fun X z => F X z - G X z) := by
  have heq : (fun X z => F X z - G X z) = fun X z => F X z + (-1) * G X z := by ext X z; ring
  rw [heq]; exact xzPolyGrowth_add hF (xzPolyGrowth_const_mul (-1) hG)

lemma xzPolyGrowth_mul {n p : ℕ} {F G : (Fin n → Fin p → ℝ) → (Fin n → ℝ) → ℝ}
    (hF : XZPolyGrowth n p F) (hG : XZPolyGrowth n p G) :
    XZPolyGrowth n p (fun X z => F X z * G X z) := by
  rcases hF with ⟨hFc, C1, m1, hC1, hbd1⟩
  rcases hG with ⟨hGc, C2, m2, hC2, hbd2⟩
  refine ⟨hFc.mul hGc, C1 * C2, m1 + m2, mul_nonneg hC1 hC2, fun X z => ?_⟩
  rw [abs_mul]
  have hmul := mul_le_mul (hbd1 X z) (hbd2 X z) (abs_nonneg _)
    (mul_nonneg (mul_nonneg hC1 (matProdPoly_nonneg m1 X)) (prodPoly_nonneg m1 z))
  have hmp : matProdPoly m1 X * matProdPoly m2 X = matProdPoly (m1 + m2) X := by
    unfold matProdPoly; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => (prodPoly_add m1 m2 (X i)).symm
  have hpp : prodPoly m1 z * prodPoly m2 z = prodPoly (m1 + m2) z := (prodPoly_add m1 m2 z).symm
  have hrew : (C1 * matProdPoly m1 X * prodPoly m1 z) * (C2 * matProdPoly m2 X * prodPoly m2 z)
      = C1 * C2 * matProdPoly (m1 + m2) X * prodPoly (m1 + m2) z := by
    rw [← hmp, ← hpp]; ring
  linarith

lemma xzPolyGrowth_finset_sum {ι : Type*} {n p : ℕ} (s : Finset ι)
    (F : ι → (Fin n → Fin p → ℝ) → (Fin n → ℝ) → ℝ)
    (hF : ∀ i ∈ s, XZPolyGrowth n p (F i)) :
    XZPolyGrowth n p (fun X z => ∑ i ∈ s, F i X z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (xzPolyGrowth_const (n := n) (p := p) 0)
  | insert a s has ih =>
    have heq : (fun X z => ∑ i ∈ insert a s, F i X z) = fun X z => F a X z + ∑ i ∈ s, F i X z := by
      ext X z; exact Finset.sum_insert has
    rw [heq]
    exact xzPolyGrowth_add (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

lemma xzPolyGrowth_comp_perm {n p : ℕ} (σ : Equiv.Perm (Fin n))
    {F : (Fin n → Fin p → ℝ) → (Fin n → ℝ) → ℝ} (hF : XZPolyGrowth n p F) :
    XZPolyGrowth n p (fun X z => F (X ∘ σ) (z ∘ σ)) := by
  rcases hF with ⟨hFc, C, m, hC, hbd⟩
  have harg : Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin n → ℝ) => (q.1 ∘ σ, q.2 ∘ σ)) :=
    (continuous_pi fun i => (continuous_apply (σ i)).comp continuous_fst).prodMk
      (continuous_pi fun i => (continuous_apply (σ i)).comp continuous_snd)
  refine ⟨(hFc.comp harg).congr (fun _ => rfl), C, m, hC, fun X z => ?_⟩
  have h1 := hbd (X ∘ σ) (z ∘ σ)
  have hX : matProdPoly m (X ∘ σ) = matProdPoly m X := by
    unfold matProdPoly; exact Equiv.prod_comp σ fun i => prodPoly m (X i)
  have hz : prodPoly m (z ∘ σ) = prodPoly m z := by
    unfold prodPoly; exact Equiv.prod_comp σ fun i => (1 + |z i|) ^ m
  rwa [hX, hz] at h1

lemma matPolyGrowth_noiseE_of_xz {n p : ℕ} {F : (Fin n → Fin p → ℝ) → (Fin n → ℝ) → ℝ}
    (hF : XZPolyGrowth n p F) :
    MatPolyGrowth n p (fun X => noiseE n (fun z => F X z)) := by
  rcases hF with ⟨hFc, C, m, hC, hbd⟩
  have hG := continuous_piE_param isLaw1_noise1E
    (F := fun q : (Fin n → Fin p → ℝ) × (Fin n → ℝ) => F q.1 q.2)
    (B := fun X => C * matProdPoly m X) (m := m)
    hFc (continuous_const.mul (continuous_matProdPoly m))
    (fun X => mul_nonneg hC (matProdPoly_nonneg m X))
    (fun X z => hbd X z)
  have hMn : 0 ≤ noise1E (fun t => (1 + |t|) ^ m) :=
    noise1E_nonneg (polyGrowth1_pow (polyGrowth1_add (polyGrowth1_const 1) polyGrowth1_abs) m)
      (fun _ => by positivity)
  refine ⟨hG.1, (noise1E (fun t => (1 + |t|) ^ m)) ^ n * C, m, mul_nonneg (pow_nonneg hMn n) hC,
    fun X => ?_⟩
  have h1 := hG.2 X; dsimp only [noiseE] at h1 ⊢; linarith

lemma polyGrowth_noise_slice_of_xz {n p : ℕ} {F : (Fin n → Fin p → ℝ) → (Fin n → ℝ) → ℝ}
    (hF : XZPolyGrowth n p F) (X : Fin n → Fin p → ℝ) :
    PolyGrowth n (fun z => F X z) := by
  rcases hF with ⟨hFc, C, m, hC, hbd⟩
  have harg : Continuous (fun z : Fin n → ℝ => (X, z)) := continuous_const.prodMk continuous_id
  exact ⟨(hFc.comp harg).congr (fun _ => rfl),
    C * matProdPoly m X, m, mul_nonneg hC (matProdPoly_nonneg m X), fun z => hbd X z⟩

lemma xzE_const (n p : ℕ) (c : ℝ) : xzE n p (fun _ _ => c) = c := by
  unfold xzE noiseE; simp only [piE_const isLaw1_noise1E, designE_const]

lemma xzE_add {n p : ℕ} {F G : (Fin n → Fin p → ℝ) → (Fin n → ℝ) → ℝ}
    (hF : XZPolyGrowth n p F) (hG : XZPolyGrowth n p G) :
    xzE n p (fun X z => F X z + G X z) = xzE n p F + xzE n p G := by
  unfold xzE
  have heq : (fun X => noiseE n (fun z => F X z + G X z))
      = fun X => noiseE n (fun z => F X z) + noiseE n (fun z => G X z) := by
    ext X; exact piE_add isLaw1_noise1E (polyGrowth_noise_slice_of_xz hF X)
      (polyGrowth_noise_slice_of_xz hG X)
  rw [heq]
  exact designE_add (matPolyGrowth_noiseE_of_xz hF) (matPolyGrowth_noiseE_of_xz hG)

lemma xzE_const_mul {n p : ℕ} (c : ℝ) {F : (Fin n → Fin p → ℝ) → (Fin n → ℝ) → ℝ}
    (hF : XZPolyGrowth n p F) :
    xzE n p (fun X z => c * F X z) = c * xzE n p F := by
  unfold xzE
  have heq : (fun X => noiseE n (fun z => c * F X z)) = fun X => c * noiseE n (fun z => F X z) := by
    ext X; exact piE_const_mul isLaw1_noise1E c (polyGrowth_noise_slice_of_xz hF X)
  rw [heq]
  exact designE_const_mul c (matPolyGrowth_noiseE_of_xz hF)

lemma xzE_sub {n p : ℕ} {F G : (Fin n → Fin p → ℝ) → (Fin n → ℝ) → ℝ}
    (hF : XZPolyGrowth n p F) (hG : XZPolyGrowth n p G) :
    xzE n p (fun X z => F X z - G X z) = xzE n p F - xzE n p G := by
  have heq : (fun X z => F X z - G X z) = fun X z => F X z + (-1) * G X z := by ext X z; ring
  rw [heq, xzE_add hF (xzPolyGrowth_const_mul (-1) hG), xzE_const_mul (-1) hG]; ring

lemma xzE_nonneg {n p : ℕ} {F : (Fin n → Fin p → ℝ) → (Fin n → ℝ) → ℝ}
    (hF : XZPolyGrowth n p F) (hnn : ∀ X z, 0 ≤ F X z) :
    0 ≤ xzE n p F := by
  unfold xzE
  have h0 : MatPolyGrowth n p (fun _ => (0 : ℝ)) :=
    ⟨continuous_const, 0, 0, le_rfl, fun _ => by simp⟩
  have h1 : designE n p (fun _ => (0 : ℝ)) ≤ designE n p (fun X => noiseE n (fun z => F X z)) :=
    designE_mono h0 (matPolyGrowth_noiseE_of_xz hF) fun X =>
      piE_nonneg isLaw1_noise1E (polyGrowth_noise_slice_of_xz hF X) (fun z => hnn X z)
  rwa [designE_const] at h1

lemma xzE_finset_sum {ι : Type*} {n p : ℕ} (s : Finset ι)
    (F : ι → (Fin n → Fin p → ℝ) → (Fin n → ℝ) → ℝ)
    (hF : ∀ i ∈ s, XZPolyGrowth n p (F i)) :
    xzE n p (fun X z => ∑ i ∈ s, F i X z) = ∑ i ∈ s, xzE n p (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [xzE_const]
  | insert a s has ih =>
    have heq : (fun X z => ∑ i ∈ insert a s, F i X z) = fun X z => F a X z + ∑ i ∈ s, F i X z := by
      ext X z; exact Finset.sum_insert has
    rw [heq, xzE_add (hF a (Finset.mem_insert_self a s))
      (xzPolyGrowth_finset_sum s F fun i hi => hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi), Finset.sum_insert has]

lemma xzE_perm {n p : ℕ} (σ : Equiv.Perm (Fin n))
    {F : (Fin n → Fin p → ℝ) → (Fin n → ℝ) → ℝ} (hF : XZPolyGrowth n p F) :
    xzE n p (fun X z => F (X ∘ σ) (z ∘ σ)) = xzE n p F := by
  unfold xzE
  have hinner : (fun X => noiseE n (fun z => F (X ∘ σ) (z ∘ σ)))
      = fun X => noiseE n (fun z => F (X ∘ σ) z) := by
    ext X
    exact piE_perm isLaw1_noise1E law1Swap_noise1E_noise1E σ
      (polyGrowth_noise_slice_of_xz hF (X ∘ σ))
  rw [hinner]
  exact designE_perm σ (matPolyGrowth_noiseE_of_xz hF)

lemma continuous_xzE_param {α : Type} [TopologicalSpace α] {n p : ℕ}
    {F : α × (Fin n → Fin p → ℝ) × (Fin n → ℝ) → ℝ} {B : α → ℝ} {m : ℕ}
    (hFc : Continuous F) (hBc : Continuous B) (hBnn : ∀ a, 0 ≤ B a)
    (hbd : ∀ a X z, |F (a, X, z)| ≤ B a * matProdPoly m X * prodPoly m z) :
    Continuous (fun a => xzE n p (fun X z => F (a, X, z))) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a, |xzE n p (fun X z => F (a, X, z))| ≤ K * B a := by
  have harg1 :
    Continuous (fun q : (α × (Fin n → Fin p → ℝ)) × (Fin n → ℝ) => (q.1.1, q.1.2, q.2)) :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hN := continuous_piE_param isLaw1_noise1E
    (F := fun q : (α × (Fin n → Fin p → ℝ)) × (Fin n → ℝ) => F (q.1.1, q.1.2, q.2))
    (B := fun q : α × (Fin n → Fin p → ℝ) => B q.1 * matProdPoly m q.2) (m := m)
    ((hFc.comp harg1).congr fun _ => rfl)
    ((hBc.comp continuous_fst).mul ((continuous_matProdPoly m).comp continuous_snd))
    (fun q => mul_nonneg (hBnn q.1) (matProdPoly_nonneg m q.2))
    (fun q z => hbd q.1 q.2 z)
  have hMn : 0 ≤ noise1E (fun t => (1 + |t|) ^ m) :=
    noise1E_nonneg (polyGrowth1_pow (polyGrowth1_add (polyGrowth1_const 1) polyGrowth1_abs) m)
      (fun _ => by positivity)
  set Kn : ℝ := (noise1E (fun t => (1 + |t|) ^ m)) ^ n
  have hKn : 0 ≤ Kn := pow_nonneg hMn n
  have hD := continuous_designE_param (p := p) (n := n)
    (F := fun q : α × (Fin n → Fin p → ℝ) => noiseE n (fun z => F (q.1, q.2, z)))
    (B := fun a => Kn * B a) (m := m)
    hN.1 (continuous_const.mul hBc) (fun a => mul_nonneg hKn (hBnn a))
    (fun a X => by have h1 := hN.2 (a, X); dsimp only [noiseE] at h1 ⊢; linarith)
  have hM1 : 0 ≤ g1E (fun t => (1 + |t|) ^ m) :=
    g1E_nonneg (polyGrowth1_pow (polyGrowth1_add (polyGrowth1_const 1) polyGrowth1_abs) m)
      (fun _ => by positivity)
  set Kd : ℝ := ((g1E (fun t => (1 + |t|) ^ m) * (1 + |(Real.sqrt (p : ℝ))⁻¹|) ^ m) ^ p) ^ n
  have hKd : 0 ≤ Kd := pow_nonneg (pow_nonneg (mul_nonneg hM1 (by positivity)) p) n
  refine ⟨hD.1, Kd * Kn, mul_nonneg hKd hKn, fun a => ?_⟩
  have h1 := hD.2 a; dsimp only [xzE] at h1 ⊢; linarith

lemma rnPolyGrowth_const {p : ℕ} (c : ℝ) : RNPolyGrowth p (fun _ _ => c) :=
  ⟨continuous_const, |c|, 0, abs_nonneg c, fun x _ => by simp [prodPoly_zero]⟩

lemma rnPolyGrowth_add {p : ℕ} {f g : (Fin p → ℝ) → ℝ → ℝ}
    (hf : RNPolyGrowth p f) (hg : RNPolyGrowth p g) :
    RNPolyGrowth p (fun x z => f x z + g x z) := by
  rcases hf with ⟨hfc, C1, m1, hC1, hbd1⟩
  rcases hg with ⟨hgc, C2, m2, hC2, hbd2⟩
  refine ⟨hfc.add hgc, C1 + C2, max m1 m2, by linarith, fun x z => ?_⟩
  have h1 : |f x z| ≤ C1 * prodPoly (max m1 m2) x * (1 + |z|) ^ (max m1 m2) := by
    have hp := prodPoly_mono (le_max_left m1 m2) x
    have hz : (1 + |z|) ^ m1 ≤ (1 + |z|) ^ (max m1 m2) :=
      pow_le_pow_right₀ (by linarith [abs_nonneg z]) (le_max_left m1 m2)
    have hm := mul_le_mul hp hz (by positivity) (prodPoly_nonneg (max m1 m2) x)
    have := mul_le_mul_of_nonneg_left hm hC1
    linarith [hbd1 x z]
  have h2 : |g x z| ≤ C2 * prodPoly (max m1 m2) x * (1 + |z|) ^ (max m1 m2) := by
    have hp := prodPoly_mono (le_max_right m1 m2) x
    have hz : (1 + |z|) ^ m2 ≤ (1 + |z|) ^ (max m1 m2) :=
      pow_le_pow_right₀ (by linarith [abs_nonneg z]) (le_max_right m1 m2)
    have hm := mul_le_mul hp hz (by positivity) (prodPoly_nonneg (max m1 m2) x)
    have := mul_le_mul_of_nonneg_left hm hC2
    linarith [hbd2 x z]
  exact le_trans (abs_add_le _ _) (by linarith)

lemma rnPolyGrowth_const_mul {p : ℕ} (c : ℝ) {f : (Fin p → ℝ) → ℝ → ℝ}
    (hf : RNPolyGrowth p f) : RNPolyGrowth p (fun x z => c * f x z) := by
  rcases hf with ⟨hfc, C, m, hC, hbd⟩
  refine ⟨continuous_const.mul hfc, |c| * C, m, mul_nonneg (abs_nonneg c) hC, fun x z => ?_⟩
  rw [abs_mul]
  have := mul_le_mul_of_nonneg_left (hbd x z) (abs_nonneg c)
  linarith

lemma rnPolyGrowth_sub {p : ℕ} {f g : (Fin p → ℝ) → ℝ → ℝ}
    (hf : RNPolyGrowth p f) (hg : RNPolyGrowth p g) :
    RNPolyGrowth p (fun x z => f x z - g x z) := by
  have heq : (fun x z => f x z - g x z) = fun x z => f x z + (-1) * g x z := by ext x z; ring
  rw [heq]; exact rnPolyGrowth_add hf (rnPolyGrowth_const_mul (-1) hg)

lemma rnPolyGrowth_mul {p : ℕ} {f g : (Fin p → ℝ) → ℝ → ℝ}
    (hf : RNPolyGrowth p f) (hg : RNPolyGrowth p g) :
    RNPolyGrowth p (fun x z => f x z * g x z) := by
  rcases hf with ⟨hfc, C1, m1, hC1, hbd1⟩
  rcases hg with ⟨hgc, C2, m2, hC2, hbd2⟩
  refine ⟨hfc.mul hgc, C1 * C2, m1 + m2, mul_nonneg hC1 hC2, fun x z => ?_⟩
  rw [abs_mul]
  have hmul := mul_le_mul (hbd1 x z) (hbd2 x z) (abs_nonneg _)
    (mul_nonneg (mul_nonneg hC1 (prodPoly_nonneg m1 x)) (by positivity))
  have hpp : prodPoly m1 x * prodPoly m2 x = prodPoly (m1 + m2) x := (prodPoly_add m1 m2 x).symm
  have hrew : (C1 * prodPoly m1 x * (1 + |z|) ^ m1) * (C2 * prodPoly m2 x * (1 + |z|) ^ m2)
      = C1 * C2 * prodPoly (m1 + m2) x * (1 + |z|) ^ (m1 + m2) := by
    rw [← hpp, pow_add]; ring
  linarith

lemma rnPolyGrowth_finset_sum {ι : Type*} {p : ℕ} (s : Finset ι)
    (f : ι → (Fin p → ℝ) → ℝ → ℝ) (hf : ∀ i ∈ s, RNPolyGrowth p (f i)) :
    RNPolyGrowth p (fun x z => ∑ i ∈ s, f i x z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (rnPolyGrowth_const (p := p) 0)
  | insert a s has ih =>
    have heq : (fun x z => ∑ i ∈ insert a s, f i x z) = fun x z => f a x z + ∑ i ∈ s, f i x z := by
      ext x z; exact Finset.sum_insert has
    rw [heq]
    exact rnPolyGrowth_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma polyGrowth_noise1_slice_of_rn {p : ℕ} {g : (Fin p → ℝ) → ℝ → ℝ}
    (hg : RNPolyGrowth p g) (x : Fin p → ℝ) :
    PolyGrowth1 (fun z => g x z) := by
  rcases hg with ⟨hgc, C, m, hC, hbd⟩
  have harg : Continuous (fun z : ℝ => (x, z)) := continuous_const.prodMk continuous_id
  exact ⟨(hgc.comp harg).congr (fun _ => rfl),
    C * prodPoly m x, m, mul_nonneg hC (prodPoly_nonneg m x), fun z => hbd x z⟩

lemma polyGrowth_gaussRow_of_rn {p : ℕ} {g : (Fin p → ℝ) → ℝ → ℝ}
    (hg : RNPolyGrowth p g) :
    PolyGrowth p (fun x => noise1E (fun z => g x z)) := by
  rcases hg with ⟨hgc, C, m, hC, hbd⟩
  have hN := isLaw1_noise1E.cont_param (F := fun q : (Fin p → ℝ) × ℝ => g q.1 q.2)
    (B := fun x => C * prodPoly m x) (m := m)
    hgc (continuous_const.mul (continuous_prodPoly m))
    (fun x => mul_nonneg hC (prodPoly_nonneg m x)) (fun x z => hbd x z)
  have hMn : 0 ≤ noise1E (fun t => (1 + |t|) ^ m) :=
    noise1E_nonneg (polyGrowth1_pow (polyGrowth1_add (polyGrowth1_const 1) polyGrowth1_abs) m)
      (fun _ => by positivity)
  refine ⟨hN, noise1E (fun t => (1 + |t|) ^ m) * C, m, mul_nonneg hMn hC, fun x => ?_⟩
  have hslice : PolyGrowth1 (fun z => g x z) :=
    polyGrowth_noise1_slice_of_rn ⟨hgc, C, m, hC, hbd⟩ x
  have h1 := noise1E_abs_le_of_bound hslice (mul_nonneg hC (prodPoly_nonneg m x)) (fun z => hbd x z)
  dsimp only; linarith

lemma rnE_const (p : ℕ) (c : ℝ) : rnE p (fun _ _ => c) = c := by
  unfold rnE; simp only [noise1E_const, gaussRowE_const]

lemma rnE_add {p : ℕ} {f g : (Fin p → ℝ) → ℝ → ℝ}
    (hf : RNPolyGrowth p f) (hg : RNPolyGrowth p g) :
    rnE p (fun x z => f x z + g x z) = rnE p f + rnE p g := by
  unfold rnE
  have heq : (fun x => noise1E (fun z => f x z + g x z))
      = fun x => noise1E (fun z => f x z) + noise1E (fun z => g x z) := by
    ext x; exact noise1E_add (polyGrowth_noise1_slice_of_rn hf x)
      (polyGrowth_noise1_slice_of_rn hg x)
  rw [heq]
  exact gaussRowE_add (polyGrowth_gaussRow_of_rn hf) (polyGrowth_gaussRow_of_rn hg)

lemma rnE_const_mul {p : ℕ} (c : ℝ) {f : (Fin p → ℝ) → ℝ → ℝ}
    (hf : RNPolyGrowth p f) :
    rnE p (fun x z => c * f x z) = c * rnE p f := by
  unfold rnE
  have heq : (fun x => noise1E (fun z => c * f x z)) = fun x => c * noise1E (fun z => f x z) := by
    ext x; exact noise1E_const_mul c (polyGrowth_noise1_slice_of_rn hf x)
  rw [heq]
  exact gaussRowE_const_mul c (polyGrowth_gaussRow_of_rn hf)

lemma rnE_mono {p : ℕ} {f g : (Fin p → ℝ) → ℝ → ℝ}
    (hf : RNPolyGrowth p f) (hg : RNPolyGrowth p g) (hle : ∀ x z, f x z ≤ g x z) :
    rnE p f ≤ rnE p g := by
  unfold rnE
  exact gaussRowE_mono (polyGrowth_gaussRow_of_rn hf) (polyGrowth_gaussRow_of_rn hg) fun x =>
    noise1E_mono (polyGrowth_noise1_slice_of_rn hf x) (polyGrowth_noise1_slice_of_rn hg x)
      (fun z => hle x z)

lemma rnE_finset_sum {ι : Type*} {p : ℕ} (s : Finset ι)
    (f : ι → (Fin p → ℝ) → ℝ → ℝ) (hf : ∀ i ∈ s, RNPolyGrowth p (f i)) :
    rnE p (fun x z => ∑ i ∈ s, f i x z) = ∑ i ∈ s, rnE p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rnE_const]
  | insert a s has ih =>
    have heq : (fun x z => ∑ i ∈ insert a s, f i x z) = fun x z => f a x z + ∑ i ∈ s, f i x z := by
      ext x z; exact Finset.sum_insert has
    rw [heq, rnE_add (hf a (Finset.mem_insert_self a s))
      (rnPolyGrowth_finset_sum s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert has]

lemma continuous_rnE_param {α : Type} [TopologicalSpace α] {p : ℕ}
    {F : α × (Fin p → ℝ) × ℝ → ℝ} {B : α → ℝ} {m : ℕ}
    (hFc : Continuous F) (hBc : Continuous B) (hBnn : ∀ a, 0 ≤ B a)
    (hbd : ∀ a x z, |F (a, x, z)| ≤ B a * prodPoly m x * (1 + |z|) ^ m) :
    Continuous (fun a => rnE p (fun x z => F (a, x, z))) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a, |rnE p (fun x z => F (a, x, z))| ≤ K * B a := by
  have harg1 : Continuous (fun q : (α × (Fin p → ℝ)) × ℝ => (q.1.1, q.1.2, q.2)) :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hN := isLaw1_noise1E.cont_param
    (F := fun q : (α × (Fin p → ℝ)) × ℝ => F (q.1.1, q.1.2, q.2))
    (B := fun q : α × (Fin p → ℝ) => B q.1 * prodPoly m q.2) (m := m)
    ((hFc.comp harg1).congr fun _ => rfl)
    ((hBc.comp continuous_fst).mul ((continuous_prodPoly m).comp continuous_snd))
    (fun q => mul_nonneg (hBnn q.1) (prodPoly_nonneg m q.2))
    (fun q z => hbd q.1 q.2 z)
  have hMn : 0 ≤ noise1E (fun t => (1 + |t|) ^ m) :=
    noise1E_nonneg (polyGrowth1_pow (polyGrowth1_add (polyGrowth1_const 1) polyGrowth1_abs) m)
      (fun _ => by positivity)
  set Kn : ℝ := noise1E (fun t => (1 + |t|) ^ m)
  have hG := continuous_gaussRowE_param (p := p)
    (F := fun q : α × (Fin p → ℝ) => noise1E (fun z => F (q.1, q.2, z)))
    (B := fun a => Kn * B a) (m := m)
    hN (continuous_const.mul hBc) (fun a => mul_nonneg hMn (hBnn a))
    fun a x => by
      have harg_z : Continuous (fun z : ℝ => (a, x, z)) :=
        continuous_const.prodMk (continuous_const.prodMk continuous_id)
      have hslice : PolyGrowth1 (fun z => F (a, x, z)) :=
        ⟨(hFc.comp harg_z).congr (fun _ => rfl),
          B a * prodPoly m x, m, mul_nonneg (hBnn a) (prodPoly_nonneg m x), fun z => hbd a x z⟩
      have h1 :=
        noise1E_abs_le_of_bound hslice (mul_nonneg (hBnn a) (prodPoly_nonneg m x)) (fun z =>
        hbd a x z)
      dsimp only [Kn] at h1 ⊢; linarith
  have hM1 : 0 ≤ g1E (fun t => (1 + |t|) ^ m) :=
    g1E_nonneg (polyGrowth1_pow (polyGrowth1_add (polyGrowth1_const 1) polyGrowth1_abs) m)
      (fun _ => by positivity)
  set Kg : ℝ := (g1E (fun t => (1 + |t|) ^ m) * (1 + |(Real.sqrt (p : ℝ))⁻¹|) ^ m) ^ p
  have hKg : 0 ≤ Kg := pow_nonneg (mul_nonneg hM1 (by positivity)) p
  refine ⟨hG.1, Kg * Kn, mul_nonneg hKg hMn, fun a => ?_⟩
  have h1 := hG.2 a; dsimp only [rnE] at h1 ⊢; linarith

/-- Splitting off the head sample `(x₀, z₀)` from `xzE (n' + 1) p F`. -/
lemma xzE_cons {n' p : ℕ} {F : (Fin (n' + 1) → Fin p → ℝ) → (Fin (n' + 1) → ℝ) → ℝ}
    (hF : XZPolyGrowth (n' + 1) p F) :
    xzE (n' + 1) p F =
      rnE p (fun x₀ z₀ => xzE n' p (fun X' z' => F (Fin.cons x₀ X') (Fin.cons z₀ z'))) := by
  rcases hF with ⟨hFc, C, m, hC, hbd⟩
  unfold xzE rnE
  change gaussRowE p (fun x₀ => designE n' p (fun X' =>
      noise1E (fun z₀ => noiseE n' (fun z' => F (Fin.cons x₀ X') (Fin.cons z₀ z')))))
    = gaussRowE p (fun x₀ => noise1E (fun z₀ =>
        designE n' p (fun X' => noiseE n' (fun z' => F (Fin.cons x₀ X') (Fin.cons z₀ z')))))
  congr 1; ext x₀
  -- Swap `designE n' p` and `noise1E` via `designE_swap_piE` at `d2 = 1`
  have harg : Continuous (fun q : ((Fin n' → Fin p → ℝ) × (Fin 1 → ℝ)) × (Fin n' → ℝ) =>
      (Fin.cons (α := fun _ => Fin p → ℝ) x₀ q.1.1, Fin.cons (α := fun _ => ℝ) (q.1.2 0) q.2)) :=
    (continuous_fin_cons continuous_const (continuous_fst.comp continuous_fst)).prodMk
      (continuous_fin_cons ((continuous_apply 0).comp (continuous_snd.comp continuous_fst))
        continuous_snd)
  have hN := continuous_piE_param isLaw1_noise1E
    (F := fun q : ((Fin n' → Fin p → ℝ) × (Fin 1 → ℝ)) × (Fin n' → ℝ) =>
      F (Fin.cons x₀ q.1.1) (Fin.cons (q.1.2 0) q.2))
    (B := fun q : (Fin n' → Fin p → ℝ) × (Fin 1 → ℝ) =>
      C * prodPoly m x₀ * matProdPoly m q.1 * prodPoly m q.2) (m := m)
    ((hFc.comp harg).congr fun _ => rfl)
    (((continuous_const.mul ((continuous_matProdPoly m).comp continuous_fst)).mul
      ((continuous_prodPoly m).comp continuous_snd)))
    (fun q =>
      mul_nonneg (mul_nonneg (mul_nonneg hC (prodPoly_nonneg m x₀)) (matProdPoly_nonneg m q.1))
      (prodPoly_nonneg m q.2))
    (fun q z' => by
      have h1 := hbd (Fin.cons x₀ q.1) (Fin.cons (q.2 0) z')
      rw [matProdPoly_cons, prodPoly_cons] at h1
      have hq2 : prodPoly m q.2 = (1 + |q.2 0|) ^ m := by
        unfold prodPoly; simp
      dsimp only
      rw [hq2]; linarith)
  have hMn : 0 ≤ noise1E (fun t => (1 + |t|) ^ m) :=
    noise1E_nonneg (polyGrowth1_pow (polyGrowth1_add (polyGrowth1_const 1) polyGrowth1_abs) m)
      (fun _ => by positivity)
  have hswap := designE_swap_piE isLaw1_noise1E law1Swap_g1E_noise1E (p := p) (d2 := 1) (n := n')
    (F := fun q : (Fin n' → Fin p → ℝ) × (Fin 1 → ℝ) =>
      noiseE n' (fun z' => F (Fin.cons x₀ q.1) (Fin.cons (q.2 0) z')))
    (C := (noise1E (fun t => (1 + |t|) ^ m)) ^ n' * (C * prodPoly m x₀)) (m := m)
    hN.1 (mul_nonneg (pow_nonneg hMn n') (mul_nonneg hC (prodPoly_nonneg m x₀)))
    (fun X' v => by have h1 := hN.2 (X', v); dsimp only [noiseE] at h1 ⊢; linarith)
  have hpi1_eq : ∀ (h : ℝ → ℝ), piE noise1E 1 (fun v => h (v 0)) = noise1E h := fun h => by
    simp only [piE, Fin.cons_zero]
  have hL :
    designE n' p (fun X' =>
    noise1E (fun z₀ => noiseE n' (fun z' => F (Fin.cons x₀ X') (Fin.cons z₀ z'))))
      = designE n' p (fun X' =>
        piE noise1E 1 (fun v => noiseE n' (fun z' => F (Fin.cons x₀ X') (Fin.cons (v 0) z')))) :=
    congrArg (designE n' p) (funext fun X' =>
      (hpi1_eq (fun z₀ => noiseE n' (fun z' => F (Fin.cons x₀ X') (Fin.cons z₀ z')))).symm)
  have hR :
    noise1E (fun z₀ =>
    designE n' p (fun X' => noiseE n' (fun z' => F (Fin.cons x₀ X') (Fin.cons z₀ z'))))
      = piE noise1E 1 (fun v =>
        designE n' p (fun X' => noiseE n' (fun z' => F (Fin.cons x₀ X') (Fin.cons (v 0) z')))) :=
    (hpi1_eq (fun z₀ =>
      designE n' p (fun X' => noiseE n' (fun z' => F (Fin.cons x₀ X') (Fin.cons z₀ z'))))).symm
  rw [hL, hR]; exact hswap

/-- Integrability of the head-row conditional expectation `(x₀, z₀) ↦ xzE n' p (F (cons x₀ ·)
(cons z₀ ·))`. -/
lemma rnPolyGrowth_xzE_cons {n' p : ℕ} {F : (Fin (n' + 1) → Fin p → ℝ) → (Fin (n' + 1) → ℝ) → ℝ}
    (hF : XZPolyGrowth (n' + 1) p F) :
    RNPolyGrowth p (fun x₀ z₀ => xzE n' p (fun X' z' => F (Fin.cons x₀ X') (Fin.cons z₀ z'))) := by
  rcases hF with ⟨hFc, C, m, hC, hbd⟩
  have harg : Continuous (fun q : ((Fin p → ℝ) × ℝ) × (Fin n' → Fin p → ℝ) × (Fin n' → ℝ) =>
      (Fin.cons (α := fun _ => Fin p → ℝ) q.1.1 q.2.1, Fin.cons (α := fun _ => ℝ) q.1.2 q.2.2)) :=
    (continuous_fin_cons (continuous_fst.comp continuous_fst)
      (continuous_fst.comp continuous_snd)).prodMk
      (continuous_fin_cons (continuous_snd.comp continuous_fst)
        (continuous_snd.comp continuous_snd))
  have hG := continuous_xzE_param (n := n') (p := p)
    (F := fun q : ((Fin p → ℝ) × ℝ) × (Fin n' → Fin p → ℝ) × (Fin n' → ℝ) =>
      F (Fin.cons q.1.1 q.2.1) (Fin.cons q.1.2 q.2.2))
    (B := fun q : (Fin p → ℝ) × ℝ => C * prodPoly m q.1 * (1 + |q.2|) ^ m) (m := m)
    ((hFc.comp harg).congr fun _ => rfl)
    ((continuous_const.mul ((continuous_prodPoly m).comp continuous_fst)).mul
      ((continuous_const.add (continuous_abs.comp continuous_snd)).pow m))
    (fun q => mul_nonneg (mul_nonneg hC (prodPoly_nonneg m q.1)) (by positivity))
    (fun q X' z' => by
      have h1 := hbd (Fin.cons q.1 X') (Fin.cons q.2 z')
      rw [matProdPoly_cons, prodPoly_cons] at h1; linarith)
  rcases hG.2 with ⟨K, hK, hKbd⟩
  refine ⟨hG.1, K * C, m, mul_nonneg hK hC, fun x₀ z₀ => ?_⟩
  have := hKbd (x₀, z₀); linarith

lemma xzPolyGrowth_eval_row {n p : ℕ} {g : (Fin p → ℝ) → ℝ → ℝ}
    (hg : RNPolyGrowth p g) (i : Fin n) :
    XZPolyGrowth n p (fun X z => g (X i) (z i)) := by
  rcases hg with ⟨hgc, C, m, hC, hbd⟩
  have harg : Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin n → ℝ) => (q.1 i, q.2 i)) :=
    ((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd)
  refine ⟨(hgc.comp harg).congr (fun _ => rfl), C, m, hC, fun X z => ?_⟩
  have h1 := hbd (X i) (z i)
  have hX : prodPoly m (X i) ≤ matProdPoly m X := prodPoly_row_le_matProdPoly m X i
  have hz : (1 + |z i|) ^ m ≤ prodPoly m z := by
    unfold prodPoly
    exact single_le_finset_prod Finset.univ (fun l : Fin n => (1 + |z l|) ^ m)
      (fun l _ => one_le_pow₀ (by linarith [abs_nonneg (z l)])) (Finset.mem_univ i)
  have hm := mul_le_mul hX hz (by positivity) (matProdPoly_nonneg m X)
  have := mul_le_mul_of_nonneg_left hm hC
  linarith


end SolveAll.SubaggingOptimalSubsampleSize
end

end

end Papers.subagging_optimal_k
