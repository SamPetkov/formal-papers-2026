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

public import Papers.subagging_optimal_k.Part13

/-!
# Underparameterized Optimal Subsample Sizes in Infinite-Ensemble M-Estimator Subagging (Main
Theorems)

Part 14 of 14 of the Lean 4 formalization of Hexagon `2612.01042v1`.
-/

namespace Papers.subagging_optimal_k

@[expose] public section

noncomputable section
open Filter Topology BigOperators Matrix
namespace SolveAll.SubaggingOptimalSubsampleSize

lemma dataE_part3T3_le {p : ℕ} (hp : 1 ≤ p) :
    dataE (delta * p) p (fun X _ z => part3T3 p X z) ≤ (5 / 9 : ℝ) ^ p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (delta : ℝ) := by norm_num [delta]
  set n : ℕ := delta * p
  set C : ℝ := expR (p : ℝ)
  have hC1 : 1 ≤ C := by dsimp [C]; rw [← expR_zero]; exact monotone_expR (Nat.cast_nonneg p)
  have hC0 : 0 ≤ C := le_trans zero_le_one hC1
  have hc_pair : Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin n → ℝ) => part3T3 p q.1 q.2) := by
    rcases dataPolyGrowth_part3T3 p with ⟨hc, _, _, _, _⟩
    have harg :
      Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin n → ℝ) => (q.1, (0 : Fin p → ℝ), q.2)) :=
      continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
    exact (hc.comp harg).congr fun _ => rfl
  have hT3_abs_le : ∀ X z, |part3T3 p X z| ≤ 1 := fun X z => by
    unfold part3T3
    rw [abs_of_nonneg (le_min zero_le_one (le_of_lt (expR_pos _)))]; exact min_le_left _ _
  rw [dataE_xz_only]
  unfold xzE noiseE
  have hswap := designE_swap_piE isLaw1_noise1E law1Swap_g1E_noise1E
    (F := fun q : (Fin n → Fin p → ℝ) × (Fin n → ℝ) => part3T3 p q.1 q.2) (C := 1) (m := 0)
    hc_pair zero_le_one (fun X z => by
      simp only [matProdPoly, prodPoly, pow_zero, Finset.prod_const_one, mul_one];
        exact hT3_abs_le X z)
  rw [hswap]
  have hinner_le : ∀ z : Fin n → ℝ, designE n p (fun X => part3T3 p X z) ≤ (5 / 9 : ℝ) ^ p := by
    intro z
    let colF : (Fin n → ℝ) → ℝ := fun u =>
      min C (expR ((1 / (4 * (delta : ℝ))) * (∑ i : Fin n, huberDeriv (z i) * u i) ^ 2))
    have hcol_pg : PolyGrowth n colF := by
      refine ⟨continuous_const.min (continuous_expR.comp (continuous_const.mul
          ((continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)).pow 2))),
        C, 0, hC0, fun u => ?_⟩
      rw [prodPoly_zero, mul_one, abs_of_nonneg (le_min hC0 (le_of_lt (expR_pos _)))]
      exact min_le_left _ _
    have hpt : ∀ X : Fin n → Fin p → ℝ, part3T3 p X z ≤ C⁻¹ * ∏ j : Fin p, colF (fun i => X i j) :=
      by
      intro X
      unfold part3T3 sqNorm
      have hexp_eq :
        expR ((1 / (4 * (delta : ℝ))) *
        (∑ j : Fin p, (∑ i : Fin n, huberDeriv (z i) * X i j) ^ 2) - (p : ℝ))
          = C⁻¹ * ∏ j : Fin p,
            expR ((1 / (4 * (delta : ℝ))) * (∑ i : Fin n, huberDeriv (z i) * X i j) ^ 2) := by
        have hsub : (1 / (4 * (delta : ℝ))) *
          (∑ j : Fin p, (∑ i : Fin n, huberDeriv (z i) * X i j) ^ 2) - (p : ℝ)
            = -(p : ℝ) + ∑ j : Fin p,
              (1 / (4 * (delta : ℝ))) * (∑ i : Fin n, huberDeriv (z i) * X i j) ^ 2 := by
          rw [Finset.mul_sum]; ring
        rw [hsub, expR_add, expR_neg, expR_finset_sum]
      rw [hexp_eq]
      refine min_one_mul_prod_le hC1 fun j => ?_
      calc (1 : ℝ) = expR 0 := expR_zero.symm
        _ ≤ expR _ := monotone_expR (by positivity)
    have hmg_lhs : MatPolyGrowth n p (fun X => part3T3 p X z) := by
      have harg : Continuous (fun X : Fin n → Fin p → ℝ => (X, z)) :=
        continuous_id.prodMk continuous_const
      refine ⟨(hc_pair.comp harg).congr (fun _ => rfl), 1, 0, zero_le_one,
        fun X => ?_⟩
      simp only [matProdPoly, prodPoly_zero, Finset.prod_const_one, mul_one]; exact hT3_abs_le X z
    have hmg_prod : MatPolyGrowth n p (fun X => ∏ j : Fin p, colF (fun i => X i j)) := by
      have hc_prod :
        Continuous (fun X : Fin n → Fin p → ℝ => ∏ j : Fin p, colF (fun i => X i j)) := by
        refine continuous_finsetProd _ fun j _ => ?_
        have harg : Continuous (fun X : Fin n → Fin p → ℝ => fun i => X i j) :=
          continuous_pi fun i => (continuous_apply j).comp (continuous_apply i)
        exact (hcol_pg.1.comp harg).congr fun _ => rfl
      refine ⟨hc_prod, C ^ p, 0, pow_nonneg hC0 p, fun X => ?_⟩
      simp only [matProdPoly, prodPoly_zero, Finset.prod_const_one, mul_one]
      rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => le_min hC0 (le_of_lt (expR_pos _)))]
      have h : (∏ j : Fin p, colF (fun i => X i j)) ≤ ∏ _j : Fin p, C :=
        Finset.prod_le_prod₀ (fun _ _ => le_min hC0 (le_of_lt (expR_pos _)))
          (fun j _ => min_le_left C _)
      rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    have hmg_rhs : MatPolyGrowth n p (fun X => C⁻¹ * ∏ j : Fin p, colF (fun i => X i j)) := by
      rcases hmg_prod with ⟨hc', K, m, hK, hbd⟩
      refine ⟨continuous_const.mul hc', C⁻¹ * K, m, mul_nonneg (inv_nonneg.mpr hC0) hK, fun X => ?_⟩
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hC0)]
      have := mul_le_mul_of_nonneg_left (hbd X) (inv_nonneg.mpr hC0); linarith
    have hmono := designE_mono hmg_lhs hmg_rhs hpt
    rw [designE_const_mul C⁻¹ hmg_prod,
      designE_prod_cols (fun _ => colF) (fun _ => hcol_pg)] at hmono
    let a : Fin n → ℝ := fun i => (Real.sqrt (p : ℝ))⁻¹ * huberDeriv (z i)
    have ha_sq : sqNorm a ≤ (delta : ℝ) := by
      unfold sqNorm; dsimp [a]
      have hterm : ∀ i : Fin n, ((Real.sqrt (p : ℝ))⁻¹ * huberDeriv (z i)) ^ 2 ≤ (p : ℝ)⁻¹ := by
        intro i
        rw [mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hp_pos)]
        have hhd : (huberDeriv (z i)) ^ 2 ≤ 1 := by
          have := pow_le_pow_left₀ (abs_nonneg _) (huberDeriv_abs_le_one (z i)) 2
          simpa [sq_abs] using this
        have := mul_le_mul_of_nonneg_left hhd (inv_nonneg.mpr (le_of_lt hp_pos))
        linarith
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      have hnp : (n : ℝ) * (p : ℝ)⁻¹ = (delta : ℝ) := by
        dsimp [n]; push_cast; field_simp [hp_pos.ne']
      linarith
    have hcol_le : gaussStdE n (fun u => colF ((Real.sqrt (p : ℝ))⁻¹ • u)) ≤ Real.sqrt 2 := by
      have hrew : (fun u : Fin n → ℝ => colF ((Real.sqrt (p : ℝ))⁻¹ • u))
          = (fun u => (fun t : ℝ => min C (expR ((1 / (4 * (delta : ℝ))) * t ^ 2))) (dot a u)) := by
        ext u; dsimp [colF, a]; unfold dot; congr 4
        refine Finset.sum_congr rfl fun i _ => by ring
      have hpg1 : PolyGrowth1 (fun t : ℝ => min C (expR ((1 / (4 * (delta : ℝ))) * t ^ 2))) := by
        refine ⟨continuous_const.min
          (continuous_expR.comp (continuous_const.mul (continuous_id.pow 2))),
          C, 0, hC0, fun t => ?_⟩
        simp only [pow_zero, mul_one]; rw [abs_of_nonneg (le_min hC0 (le_of_lt (expR_pos _)))];
          exact min_le_left _ _
      rw [hrew, gaussStdE_dot a hpg1]
      have hrew2 :
        (fun g : ℝ => min C (expR ((1 / (4 * (delta : ℝ))) * (Real.sqrt (sqNorm a) * g) ^ 2)))
          = (fun g => min C (expR ((sqNorm a / (4 * (delta : ℝ))) * g ^ 2))) := by
        ext g; congr 2; rw [mul_pow, Real.sq_sqrt (sqNorm_nonneg a)]; ring
      rw [hrew2]
      have hc_le : sqNorm a / (4 * (delta : ℝ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      exact g1E_min_exp_mul_sq_le hC0 hc_le
    have hcol_nn : 0 ≤ gaussStdE n (fun u => colF ((Real.sqrt (p : ℝ))⁻¹ • u)) :=
      piE_nonneg isLaw1_g1E (polyGrowth_comp_smul _ hcol_pg) (fun _ =>
        le_min hC0 (le_of_lt (expR_pos _)))
    have hprod_le : (∏ _j : Fin p, gaussStdE n (fun u => colF ((Real.sqrt (p : ℝ))⁻¹ • u))) ≤
      (Real.sqrt 2) ^ p := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ hcol_nn hcol_le p
    have hC_eq : C = (expR 1) ^ p := by dsimp [C]; simpa using expR_nat_mul p 1
    calc
      designE n p (fun X => part3T3 p X z)
          ≤ C⁻¹ * ∏ _j : Fin p, gaussStdE n (fun u => colF ((Real.sqrt (p : ℝ))⁻¹ • u)) := hmono
      _ ≤ C⁻¹ * (Real.sqrt 2) ^ p := mul_le_mul_of_nonneg_left hprod_le (inv_nonneg.mpr hC0)
      _ = (Real.sqrt 2 / expR 1) ^ p := by rw [hC_eq, div_pow, div_eq_inv_mul]
      _ ≤ (5 / 9 : ℝ) ^ p :=
        pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) (le_of_lt (expR_pos 1)))
            sqrt_two_div_expR_one_le p
  have hpg_outer : PolyGrowth n (fun z => designE n p (fun X => part3T3 p X z)) := by
    have harg_sw : Continuous (fun q : (Fin n → ℝ) × (Fin n → Fin p → ℝ) => (q.2, q.1)) :=
      continuous_snd.prodMk continuous_fst
    have hD := continuous_designE_param (p := p) (n := n)
      (F := fun q : (Fin n → ℝ) × (Fin n → Fin p → ℝ) => part3T3 p q.2 q.1)
      (B := fun _ => (1 : ℝ)) (m := 0)
      ((hc_pair.comp harg_sw).congr fun _ => rfl) continuous_const (fun _ =>
            zero_le_one)
      (fun z X => by
        simp only [matProdPoly, prodPoly_zero, Finset.prod_const_one, mul_one];
          exact hT3_abs_le X z)
    refine ⟨hD.1, ((g1E (fun t => (1 + |t|) ^ 0) * (1 + |(Real.sqrt (p : ℝ))⁻¹|) ^ 0) ^ p) ^ n * 1,
      0, ?_, fun z => ?_⟩
    · simp only [pow_zero, g1E_const, mul_one, one_pow]; norm_num
    · rw [prodPoly_zero, mul_one]; exact hD.2 z
  simpa [piE_const isLaw1_noise1E] using
    piE_mono isLaw1_noise1E hpg_outer (polyGrowth_const ((5 / 9 : ℝ) ^ p)) hinner_le

lemma dataPolyGrowth_part3T4 (p : ℕ) :
    DataPolyGrowth (delta * p) p (fun _ θ _ => part3T4 p θ) := by
  have hc :
    Continuous (fun q : (Fin (delta * p) → Fin p → ℝ) × (Fin p → ℝ) × (Fin (delta * p) → ℝ) =>
      part3T4 p q.2.1) := by
    unfold part3T4
    exact continuous_const.min (continuous_expR.comp
      ((continuous_const.mul (continuous_sqNorm.comp (continuous_fst.comp continuous_snd))).sub
        continuous_const))
  refine ⟨hc, 1, 0, zero_le_one, fun _ θ _ => ?_⟩
  simp only [matProdPoly, prodPoly, pow_zero, Finset.prod_const_one, mul_one]
  unfold part3T4
  rw [abs_of_nonneg (le_min zero_le_one (le_of_lt (expR_pos _)))]
  exact min_le_left _ _

lemma dataE_part3T4_le {p : ℕ} :
    dataE (delta * p) p (fun _ θ _ => part3T4 p θ) ≤ (5 / 9 : ℝ) ^ p := by
  set C : ℝ := expR (p : ℝ)
  have hC1 : 1 ≤ C := by dsimp [C]; rw [← expR_zero]; exact monotone_expR (Nat.cast_nonneg p)
  have hC0 : 0 ≤ C := le_trans zero_le_one hC1
  rw [dataE_signal_only]
  unfold signalE gaussStdE
  have hrew : (fun u : Fin p → ℝ => part3T4 p (rhoVal • u))
      = (fun u => min 1 (expR ((1 / 4) * sqNorm u - (p : ℝ)))) := by
    ext u; unfold part3T4; rw [sqNorm_smul]
    congr 2; have hr : rhoVal = 100 := rfl; rw [hr]; ring
  rw [hrew]
  have hpt : ∀ u : Fin p → ℝ,
      min 1 (expR ((1 / 4) * sqNorm u - (p : ℝ))) ≤ C⁻¹ * ∏ j : Fin p,
        min C (expR ((1 / 4) * (u j) ^ 2)) := by
    intro u
    have hexp_eq : expR ((1 / 4) * sqNorm u - (p : ℝ)) = C⁻¹ * ∏ j : Fin p,
      expR ((1 / 4) * (u j) ^ 2) := by
      unfold sqNorm
      have hsub : (1 / 4) * (∑ j : Fin p, (u j) ^ 2) - (p : ℝ) = -(p : ℝ) + ∑ j : Fin p,
        (1 / 4) * (u j) ^ 2 := by
        rw [Finset.mul_sum]; ring
      rw [hsub, expR_add, expR_neg, expR_finset_sum]
    rw [hexp_eq]
    refine min_one_mul_prod_le hC1 fun j => ?_
    calc (1 : ℝ) = expR 0 := expR_zero.symm
      _ ≤ expR _ := monotone_expR (by positivity)
  have hpg_lhs : PolyGrowth p (fun u => min 1 (expR ((1 / 4) * sqNorm u - (p : ℝ)))) :=
    ⟨continuous_const.min
      (continuous_expR.comp ((continuous_const.mul continuous_sqNorm).sub continuous_const)),
      1, 0, zero_le_one, fun u => by
        rw [prodPoly_zero, mul_one, abs_of_nonneg (le_min zero_le_one (le_of_lt (expR_pos _)))]
        exact min_le_left _ _⟩
  have hpg1 : PolyGrowth1 (fun g : ℝ => min C (expR ((1 / 4) * g ^ 2))) :=
    ⟨continuous_const.min (continuous_expR.comp (continuous_const.mul (continuous_id.pow 2))),
      C, 0, hC0, fun g => by
        simp only [pow_zero, mul_one]; rw [abs_of_nonneg (le_min hC0 (le_of_lt (expR_pos _)))];
          exact min_le_left _ _⟩
  have hpg_prod : PolyGrowth p (fun u => ∏ j : Fin p, min C (expR ((1 / 4) * (u j) ^ 2))) := by
    refine ⟨continuous_finsetProd _ fun j _ => hpg1.1.comp (continuous_apply j),
      C ^ p, 0, pow_nonneg hC0 p, fun u => ?_⟩
    rw [prodPoly_zero, mul_one,
      abs_of_nonneg (Finset.prod_nonneg fun _ _ => le_min hC0 (le_of_lt (expR_pos _)))]
    have h := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin p)))
      (fun _ _ => le_min hC0 (le_of_lt (expR_pos _)))
      (fun j _ => min_le_left C (expR ((1 / 4) * (u j) ^ 2)))
    rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  have hmono := piE_mono isLaw1_g1E hpg_lhs (polyGrowth_const_mul C⁻¹ hpg_prod) hpt
  rw [piE_const_mul isLaw1_g1E C⁻¹ hpg_prod,
    piE_prod isLaw1_g1E (fun _ => _) (fun _ => hpg1)] at hmono
  have hg1_le := g1E_min_exp_mul_sq_le hC0 (c := 1 / 4) le_rfl
  have hg1_nn : 0 ≤ g1E (fun g => min C (expR ((1 / 4) * g ^ 2))) :=
    g1E_nonneg hpg1 (fun _ => le_min hC0 (le_of_lt (expR_pos _)))
  have hprod_le : (∏ _j : Fin p, g1E (fun g => min C (expR ((1 / 4) * g ^ 2)))) ≤
    (Real.sqrt 2) ^ p := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ hg1_nn hg1_le p
  have hC_eq : C = (expR 1) ^ p := by dsimp [C]; simpa using expR_nat_mul p 1
  calc
    piE g1E p (fun u => min 1 (expR ((1 / 4) * sqNorm u - (p : ℝ))))
        ≤ C⁻¹ * ∏ _j : Fin p, g1E (fun g => min C (expR ((1 / 4) * g ^ 2))) := hmono
    _ ≤ C⁻¹ * (Real.sqrt 2) ^ p := mul_le_mul_of_nonneg_left hprod_le (inv_nonneg.mpr hC0)
    _ = (Real.sqrt 2 / expR 1) ^ p := by rw [hC_eq, div_pow, div_eq_inv_mul]
    _ ≤ (5 / 9 : ℝ) ^ p :=
      pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) (le_of_lt (expR_pos 1)))
          sqrt_two_div_expR_one_le p

/-! #### Fourth-Moment Risk Bound & `expectedRisk_le_part3` -/

lemma dataPolyGrowth_part3_risk {p : ℕ} (hp : 1 ≤ p) :
    DataPolyGrowth (delta * p) p
      (fun X θ z =>
        (p : ℝ)⁻¹ * sqNorm (baseLearner Finset.univ (regSeq p) X (responseVec X θ z) - θ)) := by
  have hlam : 0 < regSeq p := regSeq_pos (by omega)
  have h1 := dataPolyGrowth_sqNorm_baseLearner (n := delta * p) (p := p) Finset.univ hlam
  have h2 : DataPolyGrowth (delta * p) p (fun _ θ _ => sqNorm θ) := by
    refine ⟨continuous_sqNorm.comp (continuous_fst.comp continuous_snd), 1, 2, zero_le_one,
      fun X θ z => ?_⟩
    rw [abs_of_nonneg (sqNorm_nonneg θ), one_mul]
    have hsq := sqNorm_le_prodPoly_two θ
    have hX := one_le_matProdPoly 2 X
    have hz := one_le_prodPoly 2 z
    have hnn := prodPoly_nonneg 2 θ
    have h1' : prodPoly 2 θ ≤ matProdPoly 2 X * prodPoly 2 θ := by nlinarith
    have h2' : matProdPoly 2 X * prodPoly 2 θ ≤ matProdPoly 2 X * prodPoly 2 θ * prodPoly 2 z := by
      have := mul_nonneg (matProdPoly_nonneg 2 X) hnn; nlinarith
    linarith
  have hdom := dataPolyGrowth_add (dataPolyGrowth_const_mul 2 h1) (dataPolyGrowth_const_mul 2 h2)
  rcases hdom with ⟨_, C, m, hC, hbd⟩
  have hcont :
    Continuous (fun q : (Fin (delta * p) → Fin p → ℝ) × (Fin p → ℝ) × (Fin (delta * p) → ℝ) =>
      (p : ℝ)⁻¹ *
        sqNorm (baseLearner Finset.univ (regSeq p) q.1 (responseVec q.1 q.2.1 q.2.2) - q.2.1)) :=
    continuous_const.mul (continuous_sqNorm.comp
      ((continuous_baseLearner_triple Finset.univ hlam).sub (continuous_fst.comp continuous_snd)))
  refine ⟨hcont, (p : ℝ)⁻¹ * C, m, mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) hC, fun X θ z =>
    ?_⟩
  rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) (sqNorm_nonneg _))]
  have hsub := sqNorm_sub_le (baseLearner Finset.univ (regSeq p) X (responseVec X θ z)) θ
  have hbd' := hbd X θ z
  rw [abs_of_nonneg (add_nonneg (mul_nonneg (by norm_num) (sqNorm_nonneg _)) (mul_nonneg (by
    norm_num) (sqNorm_nonneg _)))] at hbd'
  have hmul := mul_le_mul_of_nonneg_left (le_trans hsub hbd') (inv_nonneg.mpr (Nat.cast_nonneg p))
  linarith

lemma dataPolyGrowth_sum_dot_sq (n p : ℕ) :
    DataPolyGrowth n p (fun X θ _ => ∑ i : Fin n, (dot (X i) θ) ^ 2) := by
  refine dataPolyGrowth_finset_sum Finset.univ (fun i X θ _ => (dot (X i) θ) ^ 2) fun i _ => ?_
  have harg :
    Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin p → ℝ) × (Fin n → ℝ) => (q.1 i, q.2.1)) :=
    ((continuous_apply i).comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)
  have hdot :
    Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin p → ℝ) × (Fin n → ℝ) => dot (q.1 i) q.2.1) := by
    exact (continuous_dot.comp harg).congr fun _ => rfl
  refine ⟨hdot.pow 2, 1, 2, zero_le_one, fun X θ z => ?_⟩
  rw [abs_of_nonneg (sq_nonneg _), one_mul]
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_dot_le_prodPoly (X i) θ) 2
  have hpp1 : (prodPoly 1 (X i)) ^ 2 = prodPoly 2 (X i) := by rw [sq, ← prodPoly_add]
  have hpp2 : (prodPoly 1 θ) ^ 2 = prodPoly 2 θ := by rw [sq, ← prodPoly_add]
  rw [sq_abs, mul_pow, hpp1, hpp2] at h1
  have hrow := prodPoly_row_le_matProdPoly 2 X i
  have h2 : prodPoly 2 (X i) * prodPoly 2 θ ≤ matProdPoly 2 X * prodPoly 2 θ :=
    mul_le_mul_of_nonneg_right hrow (prodPoly_nonneg 2 θ)
  have h3 : matProdPoly 2 X * prodPoly 2 θ ≤ matProdPoly 2 X * prodPoly 2 θ * prodPoly 2 z := by
    have := mul_nonneg (matProdPoly_nonneg 2 X) (prodPoly_nonneg 2 θ)
    have := one_le_prodPoly 2 z; nlinarith
  linarith

lemma dataPolyGrowth_sum_noise_sq (n p : ℕ) :
    DataPolyGrowth n p (fun _ _ z => ∑ i : Fin n, (z i) ^ 2) := by
  refine dataPolyGrowth_finset_sum Finset.univ (fun i _ _ z => (z i) ^ 2) fun i _ => ?_
  refine ⟨((continuous_apply i).comp (continuous_snd.comp continuous_snd)).pow 2, 1, 2,
    zero_le_one, fun X θ z => ?_⟩
  rw [abs_of_nonneg (sq_nonneg _), one_mul]
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_prodPoly_one z i) 2
  have hpp : (prodPoly 1 z) ^ 2 = prodPoly 2 z := by rw [sq, ← prodPoly_add]
  rw [sq_abs, hpp] at h1
  have hX := one_le_matProdPoly 2 X
  have hθ := one_le_prodPoly 2 θ
  have hXθ : 1 ≤ matProdPoly 2 X * prodPoly 2 θ := by nlinarith
  have h2 : prodPoly 2 z ≤ matProdPoly 2 X * prodPoly 2 θ * prodPoly 2 z := by
    have := prodPoly_nonneg 2 z; nlinarith
  linarith

lemma dataPolyGrowth_sum_signal_pow_four (n p : ℕ) :
    DataPolyGrowth n p (fun _ θ _ => ∑ j : Fin p, (θ j) ^ 4) := by
  refine dataPolyGrowth_finset_sum Finset.univ (fun j _ θ _ => (θ j) ^ 4) fun j _ => ?_
  refine ⟨((continuous_apply j).comp (continuous_fst.comp continuous_snd)).pow 4, 1, 4,
    zero_le_one, fun X θ z => ?_⟩
  rw [abs_of_nonneg (by positivity), one_mul]
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_prodPoly_one θ j) 4
  have h4 : |θ j| ^ 4 = (θ j) ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  have hpp : (prodPoly 1 θ) ^ 4 = prodPoly 4 θ := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq, ← prodPoly_add, ← prodPoly_add]
  rw [h4, hpp] at h1
  have hX := one_le_matProdPoly 4 X
  have hz := one_le_prodPoly 4 z
  have hnn := prodPoly_nonneg 4 θ
  have h2 : prodPoly 4 θ ≤ matProdPoly 4 X * prodPoly 4 θ := by nlinarith
  have h3 : matProdPoly 4 X * prodPoly 4 θ ≤ matProdPoly 4 X * prodPoly 4 θ * prodPoly 4 z := by
    have := mul_nonneg (matProdPoly_nonneg 4 X) hnn; nlinarith
  linarith

lemma dataE_sum_dot_sq {n p : ℕ} (hp : 1 ≤ p) :
    dataE n p (fun X θ _ => ∑ i : Fin n, (dot (X i) θ) ^ 2) = (n : ℝ) * rhoVal ^ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [dataE_swap_X_theta (dataPolyGrowth_sum_dot_sq n p)]
  have hinner : ∀ θ : Fin p → ℝ,
      designE n p (fun X => noiseE n (fun _ => ∑ i : Fin n, (dot (X i) θ) ^ 2))
        = (n : ℝ) * ((p : ℝ)⁻¹ * sqNorm θ) := by
    intro θ
    simp only [noiseE, piE_const isLaw1_noise1E]
    have hdot_pg : PolyGrowth p (fun x : Fin p → ℝ => (dot x θ) ^ 2) := by
      have harg : Continuous (fun x : Fin p → ℝ => (x, θ)) := continuous_id.prodMk continuous_const
      have hdot : Continuous (fun x : Fin p → ℝ => dot x θ) := by
        exact (continuous_dot.comp harg).congr fun _ => rfl
      refine ⟨hdot.pow 2, prodPoly 2 θ, 2, prodPoly_nonneg 2 θ, fun x => ?_⟩
      rw [abs_of_nonneg (sq_nonneg _)]
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_dot_le_prodPoly x θ) 2
      have hpp1 : (prodPoly 1 x) ^ 2 = prodPoly 2 x := by rw [sq, ← prodPoly_add]
      have hpp2 : (prodPoly 1 θ) ^ 2 = prodPoly 2 θ := by rw [sq, ← prodPoly_add]
      rw [sq_abs, mul_pow, hpp1, hpp2] at h1; linarith
    have hrow_val : gaussRowE p (fun x : Fin p → ℝ => (dot x θ) ^ 2) = (p : ℝ)⁻¹ * sqNorm θ := by
      have hcomm : (fun x : Fin p → ℝ => (dot x θ) ^ 2) = fun x => (fun t => t ^ 2) (dot θ x) := by
        ext x; rw [dot_comm]
      rw [hcomm, gaussRowE_dot θ (polyGrowth1_pow polyGrowth1_id 2)]
      have hrew : (fun g : ℝ => ((Real.sqrt (p : ℝ))⁻¹ * Real.sqrt (sqNorm θ) * g) ^ 2)
          = fun g => ((p : ℝ)⁻¹ * sqNorm θ) * g ^ 2 := by
        ext g; rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hp_pos),
          Real.sq_sqrt (sqNorm_nonneg θ)]
      rw [hrew, g1E_const_mul _ (polyGrowth1_pow polyGrowth1_id 2), g1E_sq, mul_one]
    have hsum : ∀ (s : Finset (Fin n)),
        designE n p (fun X => ∑ i ∈ s, (dot (X i) θ) ^ 2) =
          (s.card : ℝ) * ((p : ℝ)⁻¹ * sqNorm θ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [designE_const]
      | insert a s has ih =>
        have heq : (fun X : Fin n → Fin p → ℝ => ∑ i ∈ insert a s, (dot (X i) θ) ^ 2)
            = fun X => (dot (X a) θ) ^ 2 + ∑ i ∈ s, (dot (X i) θ) ^ 2 := by
          ext X; exact Finset.sum_insert has
        have hmg_a : MatPolyGrowth n p (fun X => (dot (X a) θ) ^ 2) := by
          rcases hdot_pg with ⟨hc, K, m, hK, hbd⟩
          exact ⟨hc.comp (continuous_apply a), K, m, hK, fun X =>
            le_trans (hbd (X a)) (mul_le_mul_of_nonneg_left (prodPoly_row_le_matProdPoly m X a) hK)⟩
        have hmg_s : MatPolyGrowth n p (fun X => ∑ i ∈ s, (dot (X i) θ) ^ 2) := by
          refine ⟨continuous_finsetSum _ fun i _ => hdot_pg.1.comp (continuous_apply i),
            (s.card : ℝ) * prodPoly 2 θ, 2, mul_nonneg (Nat.cast_nonneg _) (prodPoly_nonneg 2 θ),
              fun X => ?_⟩
          rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          have hle : ∑ i ∈ s, (dot (X i) θ) ^ 2 ≤ ∑ _i ∈ s, (prodPoly 2 θ * matProdPoly 2 X) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_dot_le_prodPoly (X i) θ) 2
            have hpp1 : (prodPoly 1 (X i)) ^ 2 = prodPoly 2 (X i) := by rw [sq, ← prodPoly_add]
            have hpp2 : (prodPoly 1 θ) ^ 2 = prodPoly 2 θ := by rw [sq, ← prodPoly_add]
            rw [sq_abs, mul_pow, hpp1, hpp2] at h1
            have h2 :=
              mul_le_mul_of_nonneg_right (prodPoly_row_le_matProdPoly 2 X i) (prodPoly_nonneg 2 θ)
            linarith
          rw [Finset.sum_const, nsmul_eq_mul] at hle; linarith
        rw [heq, designE_add hmg_a hmg_s, designE_row a hdot_pg, hrow_val, ih,
          Finset.card_insert_of_notMem has]
        push_cast; ring
    have h1 := hsum Finset.univ
    rwa [Finset.card_univ, Fintype.card_fin] at h1
  have hrew : (fun θ => designE n p (fun X => noiseE n (fun _ => ∑ i : Fin n, (dot (X i) θ) ^ 2)))
      = fun θ => ((n : ℝ) * (p : ℝ)⁻¹) * sqNorm θ := by
    ext θ; rw [hinner θ]; ring
  rw [hrew, signalE_const_mul _ ⟨continuous_sqNorm, 1, 2, zero_le_one, fun θ => by
    rw [abs_of_nonneg (sqNorm_nonneg θ), one_mul]; exact sqNorm_le_prodPoly_two θ⟩, signalE_sqNorm]
  field_simp [hp_pos.ne']

lemma dataE_sum_noise_sq (n p : ℕ) :
    dataE n p (fun _ _ z => ∑ i : Fin n, (z i) ^ 2) = (n : ℝ) * sigmaSq := by
  rw [dataE_noise_only]
  unfold noiseE
  rw [piE_finset_sum isLaw1_noise1E Finset.univ (fun i z => (z i) ^ 2) fun i _ =>
    ⟨(continuous_apply i).pow 2, 1, 2, zero_le_one, fun z => by
      rw [abs_of_nonneg (sq_nonneg _), one_mul]
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_prodPoly_one z i) 2
      have hpp : (prodPoly 1 z) ^ 2 = prodPoly 2 z := by rw [sq, ← prodPoly_add]
      rwa [sq_abs, hpp] at h1⟩]
  have hterm : ∀ i : Fin n, piE noise1E n (fun z => (z i) ^ 2) = sigmaSq := fun i => by
    rw [piE_coord isLaw1_noise1E law1Swap_noise1E_noise1E i (polyGrowth1_pow polyGrowth1_id 2),
      noise1E_sq]
  simp [hterm]

lemma dataE_sum_signal_pow_four (n p : ℕ) :
    dataE n p (fun _ θ _ => ∑ j : Fin p, (θ j) ^ 4) = 3 * (p : ℝ) * rhoVal ^ 4 := by
  rw [dataE_signal_only]
  unfold signalE gaussStdE
  have hrew : (fun u : Fin p → ℝ => ∑ j : Fin p, ((rhoVal • u) j) ^ 4)
      = fun u => rhoVal ^ 4 * ∑ j : Fin p, (u j) ^ 4 := by
    ext u; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp [mul_pow]
  have hpg_j : ∀ j : Fin p, PolyGrowth p (fun u : Fin p → ℝ => (u j) ^ 4) := fun j =>
    ⟨(continuous_apply j).pow 4, 1, 4, zero_le_one, fun u => by
      rw [abs_of_nonneg (by positivity), one_mul]
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_prodPoly_one u j) 4
      have h4 : |u j| ^ 4 = (u j) ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      have hpp : (prodPoly 1 u) ^ 4 = prodPoly 4 u := by
        rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq, ← prodPoly_add, ← prodPoly_add]
      rwa [h4, hpp] at h1⟩
  have hpg_sum : PolyGrowth p (fun u : Fin p → ℝ => ∑ j : Fin p, (u j) ^ 4) :=
    polyGrowth_finset_sum Finset.univ (fun j u => (u j) ^ 4) (fun j _ => hpg_j j)
  rw [hrew, piE_const_mul isLaw1_g1E _ hpg_sum,
    piE_finset_sum isLaw1_g1E Finset.univ (fun j u => (u j) ^ 4) (fun j _ => hpg_j j)]
  have hterm : ∀ j : Fin p, piE g1E p (fun u => (u j) ^ 4) = 3 := fun j => by
    rw [piE_coord isLaw1_g1E law1Swap_g1E_g1E j (polyGrowth1_pow polyGrowth1_id 4), g1E_pow_four]
  simp [hterm]; ring

lemma dataE_part3_risk_sq_le {p : ℕ} (hp : 1 ≤ p) :
    dataE (delta * p) p
        (fun X θ z =>
          ((p : ℝ)⁻¹ * sqNorm (baseLearner Finset.univ (regSeq p) X (responseVec X θ z) - θ)) ^ 2)
      ≤ (10 ^ 25 * (p : ℝ)) ^ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlam : 0 < regSeq p := regSeq_pos (by omega)
  set n : ℕ := delta * p
  set cA : ℝ := 4 * 10 ^ 14
  let g1 : (Fin n → Fin p → ℝ) → (Fin p → ℝ) → (Fin n → ℝ) → ℝ :=
    fun X θ _ => ∑ i : Fin n, (dot (X i) θ) ^ 2
  let g2 : (Fin n → Fin p → ℝ) → (Fin p → ℝ) → (Fin n → ℝ) → ℝ :=
    fun _ _ z => ∑ i : Fin n, (z i) ^ 2
  let g3 : (Fin n → Fin p → ℝ) → (Fin p → ℝ) → (Fin n → ℝ) → ℝ :=
    fun _ θ _ => ∑ j : Fin p, (θ j) ^ 4
  have hpt : ∀ X θ z,
      ((p : ℝ)⁻¹ * sqNorm (baseLearner Finset.univ (regSeq p) X (responseVec X θ z) - θ)) ^ 2
        ≤ (3 * cA ^ 2 * (n : ℝ)) * g1 X θ z + (3 * cA ^ 2 * (n : ℝ)) * g2 X θ z +
          (12 * (p : ℝ)⁻¹) * g3 X θ z := by
    intro X θ z
    set b := baseLearner Finset.univ (regSeq p) X (responseVec X θ z)
    have hsub := sqNorm_sub_le b θ
    have hb_le := baseLearner_sqNorm_le Finset.univ hlam X (responseVec X θ z)
    have hcoeff : 2 * (p : ℝ)⁻¹ * (2 / regSeq p) = cA := by
      unfold regSeq lam0; dsimp [cA]; field_simp [hp_pos.ne']; norm_num
    have hres_sum : ∑ i : Fin n, |responseVec X θ z i|
        ≤ (∑ i : Fin n, |dot (X i) θ|) + (∑ i : Fin n, |z i|) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => abs_add_le (dot (X i) θ) (z i)
    have hR_le : (p : ℝ)⁻¹ * sqNorm (b - θ)
        ≤ cA * (∑ i : Fin n, |dot (X i) θ|) + cA * (∑ i : Fin n, |z i|) +
          2 * (p : ℝ)⁻¹ * sqNorm θ := by
      have h1 : (p : ℝ)⁻¹ * sqNorm (b - θ) ≤ 2 * (p : ℝ)⁻¹ * sqNorm b + 2 * (p : ℝ)⁻¹ * sqNorm θ :=
        by
        have := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr (le_of_lt hp_pos)); linarith
      have h2 : 2 * (p : ℝ)⁻¹ * sqNorm b ≤ cA * ∑ i : Fin n, |responseVec X θ z i| := by
        have := mul_le_mul_of_nonneg_left hb_le (by positivity : 0 ≤ 2 * (p : ℝ)⁻¹)
        rw [← mul_assoc, hcoeff] at this; exact this
      have h3 := mul_le_mul_of_nonneg_left hres_sum (by positivity : 0 ≤ cA)
      linarith
    have hsq1 :=
      pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr (le_of_lt hp_pos)) (sqNorm_nonneg _)) hR_le 2
    have h3sq : ∀ u v w : ℝ, (u + v + w) ^ 2 ≤ 3 * u ^ 2 + 3 * v ^ 2 + 3 * w ^ 2 := fun u v w => by
      nlinarith [sq_nonneg (u - v), sq_nonneg (v - w), sq_nonneg (w - u)]
    have hcs1 : (∑ i : Fin n, |dot (X i) θ|) ^ 2 ≤ (n : ℝ) * g1 X θ z := by
      simpa [g1, sq_abs] using sq_sum_fin_le (fun i : Fin n => |dot (X i) θ|)
    have hcs2 : (∑ i : Fin n, |z i|) ^ 2 ≤ (n : ℝ) * g2 X θ z := by
      simpa [g2, sq_abs] using sq_sum_fin_le (fun i : Fin n => |z i|)
    have hcs3 : (sqNorm θ) ^ 2 ≤ (p : ℝ) * g3 X θ z := by
      have h := sq_sum_fin_le (fun j : Fin p => (θ j) ^ 2)
      have hpow4 : ∀ j : Fin p, ((θ j) ^ 2) ^ 2 = (θ j) ^ 4 := fun j => by ring
      simpa [sqNorm, g3, hpow4] using h
    have ht1 : 3 * (cA * ∑ i : Fin n, |dot (X i) θ|) ^ 2 ≤ (3 * cA ^ 2 * (n : ℝ)) * g1 X θ z := by
      rw [mul_pow]; have := mul_le_mul_of_nonneg_left hcs1 (by
        positivity : 0 ≤ 3 * cA ^ 2); linarith
    have ht2 : 3 * (cA * ∑ i : Fin n, |z i|) ^ 2 ≤ (3 * cA ^ 2 * (n : ℝ)) * g2 X θ z := by
      rw [mul_pow]; have := mul_le_mul_of_nonneg_left hcs2 (by
        positivity : 0 ≤ 3 * cA ^ 2); linarith
    have ht3 : 3 * (2 * (p : ℝ)⁻¹ * sqNorm θ) ^ 2 ≤ (12 * (p : ℝ)⁻¹) * g3 X θ z := by
      have h1 : 3 * (2 * (p : ℝ)⁻¹ * sqNorm θ) ^ 2 = (12 * ((p : ℝ)⁻¹) ^ 2) * (sqNorm θ) ^ 2 := by
        ring
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_left hcs3 (by positivity : 0 ≤ 12 * ((p : ℝ)⁻¹) ^ 2)
      have h3 : (12 * ((p : ℝ)⁻¹) ^ 2) * ((p : ℝ) * g3 X θ z) = (12 * (p : ℝ)⁻¹) * g3 X θ z := by
        field_simp [hp_pos.ne']
      linarith
    have hmid :=
      h3sq (cA * ∑ i : Fin n, |dot (X i) θ|) (cA * ∑ i : Fin n, |z i|) (2 * (p : ℝ)⁻¹ * sqNorm θ)
    linarith
  have hg1_pg : DataPolyGrowth n p g1 := dataPolyGrowth_sum_dot_sq n p
  have hg2_pg : DataPolyGrowth n p g2 := dataPolyGrowth_sum_noise_sq n p
  have hg3_pg : DataPolyGrowth n p g3 := dataPolyGrowth_sum_signal_pow_four n p
  have hrhs_pg := dataPolyGrowth_add
    (dataPolyGrowth_add (dataPolyGrowth_const_mul (3 * cA ^ 2 * (n : ℝ)) hg1_pg)
      (dataPolyGrowth_const_mul (3 * cA ^ 2 * (n : ℝ)) hg2_pg))
    (dataPolyGrowth_const_mul (12 * (p : ℝ)⁻¹) hg3_pg)
  have hmono := dataE_mono (dataPolyGrowth_pow (dataPolyGrowth_part3_risk hp) 2) hrhs_pg hpt
  rw [dataE_add
    (dataPolyGrowth_add (dataPolyGrowth_const_mul _ hg1_pg) (dataPolyGrowth_const_mul _ hg2_pg))
        (dataPolyGrowth_const_mul _ hg3_pg),
      dataE_add (dataPolyGrowth_const_mul _ hg1_pg) (dataPolyGrowth_const_mul _ hg2_pg),
      dataE_const_mul _ hg1_pg, dataE_const_mul _ hg2_pg, dataE_const_mul _ hg3_pg,
      dataE_sum_dot_sq hp, dataE_sum_noise_sq, dataE_sum_signal_pow_four] at hmono
  -- Pure constant-factor arithmetic (zero `nlinarith` on large powers)
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp2_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by
    have := mul_le_mul hp1 hp1 zero_le_one (le_of_lt hp_pos); rwa [one_mul, ← sq] at this
  have hsig_le : sigmaSq ≤ 2 * 10 ^ 10 := by
    unfold sigmaSq inlierStd outlierShift; norm_num
  have hn_eq : (n : ℝ) = 6400 * (p : ℝ) := by dsimp [n, delta]; push_cast; ring
  have hrho_eq : rhoVal = 100 := rfl
  have hterm1 : 3 * cA ^ 2 * (n : ℝ) * ((n : ℝ) * rhoVal ^ 2) ≤ (10 ^ 48 : ℝ) * (p : ℝ) ^ 2 := by
    rw [hn_eq, hrho_eq]; dsimp [cA]
    have hrew : 3 * (4 * 10 ^ 14 : ℝ) ^ 2 * (6400 * (p : ℝ)) * (6400 * (p : ℝ) * 100 ^ 2)
        = (3 * (4 * 10 ^ 14 : ℝ) ^ 2 * 6400 * 6400 * 100 ^ 2) * (p : ℝ) ^ 2 := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg (p : ℝ))
  have hterm2 : 3 * cA ^ 2 * (n : ℝ) * ((n : ℝ) * sigmaSq) ≤ (10 ^ 48 : ℝ) * (p : ℝ) ^ 2 := by
    rw [hn_eq]; dsimp [cA]
    have hmul := mul_le_mul_of_nonneg_left hsig_le
      (by positivity : 0 ≤ 3 * (4 * 10 ^ 14 : ℝ) ^ 2 * (6400 * (p : ℝ)) * (6400 * (p : ℝ)))
    have hrew : 3 * (4 * 10 ^ 14 : ℝ) ^ 2 * (6400 * (p : ℝ)) * (6400 * (p : ℝ)) * (2 * 10 ^ 10)
        = (3 * (4 * 10 ^ 14 : ℝ) ^ 2 * 6400 * 6400 * (2 * 10 ^ 10)) * (p : ℝ) ^ 2 := by ring
    have hconst : (3 * (4 * 10 ^ 14 : ℝ) ^ 2 * 6400 * 6400 * (2 * 10 ^ 10)) * (p : ℝ) ^ 2
        ≤ (10 ^ 48 : ℝ) * (p : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by
          norm_num) (sq_nonneg (p : ℝ))
    have hassoc : 3 * (4 * 10 ^ 14 : ℝ) ^ 2 * (6400 * (p : ℝ)) * (6400 * (p : ℝ) * sigmaSq)
        = 3 * (4 * 10 ^ 14 : ℝ) ^ 2 * (6400 * (p : ℝ)) * (6400 * (p : ℝ)) * sigmaSq := by ring
    rw [hassoc]; exact le_trans hmul (by rwa [hrew])
  have hterm3 : 12 * (p : ℝ)⁻¹ * (3 * (p : ℝ) * rhoVal ^ 4) ≤ (10 ^ 48 : ℝ) * (p : ℝ) ^ 2 := by
    rw [hrho_eq]
    have hcancel : 12 * (p : ℝ)⁻¹ * (3 * (p : ℝ) * (100 : ℝ) ^ 4) = (36 * (100 : ℝ) ^ 4) * 1 := by
      field_simp [hp_pos.ne']; ring
    rw [hcancel]
    exact mul_le_mul (by norm_num) hp2_ge1 zero_le_one (by norm_num)
  have hsum_le : 3 * cA ^ 2 * (n : ℝ) * ((n : ℝ) * rhoVal ^ 2)
      + 3 * cA ^ 2 * (n : ℝ) * ((n : ℝ) * sigmaSq)
      + 12 * (p : ℝ)⁻¹ * (3 * (p : ℝ) * rhoVal ^ 4)
      ≤ (3 * 10 ^ 48 : ℝ) * (p : ℝ) ^ 2 := by
    have := add_le_add (add_le_add hterm1 hterm2) hterm3
    linarith
  have htot : (3 * 10 ^ 48 : ℝ) * (p : ℝ) ^ 2 ≤ (10 ^ 25 * (p : ℝ)) ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg (p : ℝ))
  exact le_trans hmono (le_trans hsum_le htot)

/-- Elementary binomial tail bound: for `p ≥ 2`, `(p : ℝ) * (3 / 4)^p ≤ 18 / (p - 1)`. -/
lemma mul_three_quarters_pow_le {p : ℕ} (hp2 : 2 ≤ p) :
    (p : ℝ) * (3 / 4 : ℝ) ^ p ≤ 18 / ((p : ℝ) - 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  have hbin : (p : ℝ) * ((p : ℝ) - 1) / 18 ≤ (4 / 3 : ℝ) ^ p := by
    have hpow := add_pow (1 / 3 : ℝ) (1 : ℝ) p
    have hterm_le : (1 / 3 : ℝ) ^ 2 * (1 : ℝ) ^ (p - 2) * (Nat.choose p 2 : ℝ)
        ≤ ∑ k ∈ Finset.range (p + 1), (1 / 3 : ℝ) ^ k * (1 : ℝ) ^ (p - k) * (Nat.choose p k : ℝ) :=
      Finset.single_le_sum
        (f := fun k => (1 / 3 : ℝ) ^ k * (1 : ℝ) ^ (p - k) * (Nat.choose p k : ℝ))
        (fun k _ => by positivity) (Finset.mem_range.mpr (show 2 < p + 1 by omega))
    have hch2 : (Nat.choose p 2 : ℝ) = (p : ℝ) * ((p : ℝ) - 1) / 2 := by
      have hdesc : Nat.descFactorial p 2 = 2 * Nat.choose p 2 := by
        simpa [Nat.factorial] using Nat.descFactorial_eq_factorial_mul_choose p 2
      have hd2 : Nat.descFactorial p 2 = p * (p - 1) := by
        simp [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.mul_comm]
      have hnat : p * (p - 1) = 2 * Nat.choose p 2 := hd2.symm.trans hdesc
      have hcast : ((p * (p - 1) : ℕ) : ℝ) = ((2 * Nat.choose p 2 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_mul] at hcast
      push_cast at hcast; linarith
    have hlhs : (1 / 3 : ℝ) ^ 2 * (1 : ℝ) ^ (p - 2) * (Nat.choose p 2 : ℝ) =
      (p : ℝ) * ((p : ℝ) - 1) / 18 := by
      rw [one_pow, mul_one, hch2]; ring
    have hrhs : (1 / 3 + 1 : ℝ) ^ p = (4 / 3 : ℝ) ^ p := by norm_num
    linarith
  have hinv : (3 / 4 : ℝ) ^ p = ((4 / 3 : ℝ) ^ p)⁻¹ := by
    rw [← inv_pow]; congr 1; norm_num
  rw [hinv, le_div_iff₀ hpm1_pos]
  have hmul := mul_le_mul_of_nonneg_left hbin (by positivity : 0 ≤ 18 * ((4 / 3 : ℝ) ^ p)⁻¹)
  have hcancel : 18 * ((4 / 3 : ℝ) ^ p)⁻¹ * ((4 / 3 : ℝ) ^ p) = 18 := by
    field_simp [(by positivity : (4 / 3 : ℝ) ^ p ≠ 0)]
  have hlhs_eq : 18 * ((4 / 3 : ℝ) ^ p)⁻¹ * ((p : ℝ) * ((p : ℝ) - 1) / 18)
      = (p : ℝ) * ((4 / 3 : ℝ) ^ p)⁻¹ * ((p : ℝ) - 1) := by ring
  linarith

/-- **Part 3 Master Theorem (`expectedRisk_le_part3`)**:
    for all sufficiently large `p` (`p ≥ 10^27`), the full-sample (`k = n = delta * p`) expected
    risk
    at vanishing regularization `regSeq p = lam0 / p` is at most `26`! -/
theorem expectedRisk_le_part3 :
    ∃ P0 : ℕ, ∀ p : ℕ, P0 ≤ p → expectedRisk (delta * p) p (regSeq p) (delta * p) ≤ 26 := by
  refine ⟨10 ^ 27, fun p hp0 => ?_⟩
  have hp1 : 1 ≤ p := by omega
  have hp2 : 2 ≤ p := by omega
  set n : ℕ := delta * p
  let R : (Fin n → Fin p → ℝ) → (Fin p → ℝ) → (Fin n → ℝ) → ℝ :=
    fun X θ z => (p : ℝ)⁻¹ * sqNorm (baseLearner Finset.univ (regSeq p) X (responseVec X θ z) - θ)
  have hR_pg : DataPolyGrowth n p R := dataPolyGrowth_part3_risk hp1
  have hT1_pg := dataPolyGrowth_part3T1 p
  have hT2_pg := dataPolyGrowth_part3T2 p
  have hT3_pg := dataPolyGrowth_part3T3 p
  have hT4_pg := dataPolyGrowth_part3T4 p
  have hexp_eq : expectedRisk n p (regSeq p) n = dataE n p R := by
    unfold expectedRisk; congr 1; ext X θ z; rw [fullEnsemble_self]
  rw [hexp_eq]
  -- Apply `part3_risk_decomp` + monotonicity + linearity
  have hdecomp : ∀ X θ z,
      R X θ z ≤ 25 + R X θ z * part3T1 p X + R X θ z * part3T2 p X z
        + R X θ z * part3T3 p X z + R X θ z * part3T4 p θ := fun X θ z => by
    have h := part3_risk_decomp hp1 X θ z
    dsimp only [R] at h ⊢; linarith
  have hRT1 := dataPolyGrowth_mul hR_pg hT1_pg
  have hRT2 := dataPolyGrowth_mul hR_pg hT2_pg
  have hRT3 := dataPolyGrowth_mul hR_pg hT3_pg
  have hRT4 := dataPolyGrowth_mul hR_pg hT4_pg
  have hrhs_pg := dataPolyGrowth_add
    (dataPolyGrowth_add
      (dataPolyGrowth_add (dataPolyGrowth_add (dataPolyGrowth_const 25) hRT1) hRT2) hRT3) hRT4
  have hmono := dataE_mono hR_pg hrhs_pg hdecomp
  rw [dataE_add
    (dataPolyGrowth_add
    (dataPolyGrowth_add (dataPolyGrowth_add (dataPolyGrowth_const 25) hRT1) hRT2) hRT3) hRT4,
      dataE_add (dataPolyGrowth_add (dataPolyGrowth_add (dataPolyGrowth_const 25) hRT1) hRT2) hRT3,
      dataE_add (dataPolyGrowth_add (dataPolyGrowth_const 25) hRT1) hRT2,
      dataE_add (dataPolyGrowth_const 25) hRT1, dataE_const] at hmono
  -- Helper: Cauchy-Schwarz bound for any `[0, 1]`-valued `T` with `dataE T ≤ (5 / 9)^p`
  have hcs_tail : ∀ (T : (Fin n → Fin p → ℝ) → (Fin p → ℝ) → (Fin n → ℝ) → ℝ),
      DataPolyGrowth n p T → (∀ X θ z, 0 ≤ T X θ z ∧ T X θ z ≤ 1) → dataE n p T ≤ (5 / 9 : ℝ) ^ p →
      dataE n p (fun X θ z => R X θ z * T X θ z) ≤ (10 ^ 25 * (p : ℝ)) * (3 / 4 : ℝ) ^ p := by
    intro T hT_pg hT01 hTE
    have hcs := dataE_cauchy_schwarz hR_pg hT_pg
    have hR2 := dataE_part3_risk_sq_le hp1
    have hT2_le : dataE n p (fun X θ z => (T X θ z) ^ 2) ≤ ((3 / 4 : ℝ) ^ p) ^ 2 := by
      have hsq_le : ∀ X θ z, (T X θ z) ^ 2 ≤ T X θ z := fun X θ z => by
        have h := hT01 X θ z; nlinarith
      have h1 := dataE_mono (dataPolyGrowth_pow hT_pg 2) hT_pg hsq_le
      have h59 : (5 / 9 : ℝ) ^ p ≤ ((3 / 4 : ℝ) ^ p) ^ 2 := by
        rw [← pow_mul, mul_comm p 2, pow_mul]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) p
      exact le_trans (le_trans h1 hTE) h59
    have hprod_le : (dataE n p (fun X θ z => R X θ z * T X θ z)) ^ 2
        ≤ ((10 ^ 25 * (p : ℝ)) * (3 / 4 : ℝ) ^ p) ^ 2 := by
      rw [mul_pow]
      have hT2_nn : 0 ≤ dataE n p (fun X θ z => (T X θ z) ^ 2) :=
        dataE_nonneg (dataPolyGrowth_pow hT_pg 2) (fun _ _ _ => sq_nonneg _)
      exact le_trans hcs (mul_le_mul hR2 hT2_le hT2_nn (sq_nonneg _))
    have hrt := Real.sqrt_le_sqrt hprod_le
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at hrt
    exact le_trans (le_abs_self _) hrt
  have h1 := hcs_tail (fun X _ _ => part3T1 p X) hT1_pg
    (fun X _ _ =>
      ⟨le_min zero_le_one (Finset.sum_nonneg fun _ _ => le_of_lt (expR_pos _)), min_le_left _ _⟩)
    (dataE_part3T1_le hp1)
  have h2 := hcs_tail (fun X _ z => part3T2 p X z) hT2_pg
    (fun X _ z =>
      ⟨le_min zero_le_one (Finset.sum_nonneg fun _ _ => le_of_lt (expR_pos _)), min_le_left _ _⟩)
    (dataE_part3T2_le hp1)
  have h3 := hcs_tail (fun X _ z => part3T3 p X z) hT3_pg
    (fun X _ z => ⟨le_min zero_le_one (le_of_lt (expR_pos _)), min_le_left _ _⟩)
    (dataE_part3T3_le hp1)
  have h4 := hcs_tail (fun _ θ _ => part3T4 p θ) hT4_pg
    (fun _ θ _ => ⟨le_min zero_le_one (le_of_lt (expR_pos _)), min_le_left _ _⟩)
    dataE_part3T4_le
  have htail_small : 4 * ((10 ^ 25 * (p : ℝ)) * (3 / 4 : ℝ) ^ p) ≤ 1 := by
    have hbin := mul_three_quarters_pow_le hp2
    have hmul := mul_le_mul_of_nonneg_left hbin (by positivity : 0 ≤ 4 * (10 ^ 25 : ℝ))
    have hpm1 : (72 * (10 ^ 25 : ℝ)) ≤ (p : ℝ) - 1 := by
      have hp_big : (10 ^ 27 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp0
      linarith
    have hdiv : 4 * (10 ^ 25 : ℝ) * (18 / ((p : ℝ) - 1)) ≤ 1 := by
      have hpos : 0 < (p : ℝ) - 1 := by linarith
      have heq : 4 * (10 ^ 25 : ℝ) * (18 / ((p : ℝ) - 1)) = (72 * (10 ^ 25 : ℝ)) / ((p : ℝ) - 1) :=
        by ring
      rw [heq, div_le_one hpos]; exact hpm1
    linarith
  linarith

/-! ## Section 7: Assembly of the Main Refutation Theorem
(`SolveAll.SubaggingOptimalSubsampleSize`) -/

lemma hasDerivAt_ridgeReg (b : ℝ) : HasDerivAt ridgeReg b b := by
  have h1 := hasDerivAt_const_mul' (1 / 2 : ℝ) (hasDerivAt_pow 2 b)
  have hfeq : (fun t : ℝ => (1 / 2 : ℝ) * t ^ 2) = ridgeReg := by ext t; unfold ridgeReg; ring
  rw [hfeq] at h1
  convert h1 using 1; ring

/-- Combining Parts 1 (`≥ 2500`), 2 (`≥ 586`), and 3 (`≤ 26`): for all sufficiently large `p`,
    EVERY minimizer `kStar` of `k ↦ expectedRisk (delta * p) p (regSeq p) k` on `1 ≤ k ≤ delta * p`
    satisfies `101 / 100 < kStar / p = kStar / min(delta * p, p)`. -/
lemma optimal_subsample_ratio_gt :
    ∃ P1 : ℕ, ∀ (p kStar : ℕ), P1 ≤ p → 1 ≤ kStar → kStar ≤ delta * p →
      (∀ k : ℕ, 1 ≤ k → k ≤ delta * p →
        expectedRisk (delta * p) p (regSeq p) kStar ≤ expectedRisk (delta * p) p (regSeq p) k) →
      (101 / 100 : ℝ) < (kStar : ℝ) / (p : ℝ) := by
  obtain ⟨P0, hP0⟩ := expectedRisk_le_part3
  refine ⟨max 100 P0, fun p kStar hp hk1 hkn hopt => ?_⟩
  have hp100 : 100 ≤ p := le_trans (le_max_left _ _) hp
  have hpP0 : P0 ≤ p := le_trans (le_max_right _ _) hp
  have hp1 : 1 ≤ p := by omega
  have hlam_pos : 0 < regSeq p := regSeq_pos (by omega)
  have hlam_le : regSeq p ≤ lam0 := regSeq_le_lam0 hp1
  have hdelta_ge1 : 1 ≤ delta * p := by dsimp [delta]; omega
  have hrisk_le26 : expectedRisk (delta * p) p (regSeq p) kStar ≤ 26 :=
    le_trans (hopt (delta * p) hdelta_ge1 le_rfl) (hP0 p hpP0)
  have hgt_nat : 101 * p < 100 * kStar := by
    by_contra hle
    push Not at hle
    by_cases h4k : 4 * kStar ≤ p
    · have hge := expectedRisk_ge_part1 (n := delta * p) (p := p) hp1 hkn h4k hlam_pos
      linarith
    · push Not at h4k
      have hge := expectedRisk_ge_part2 hp100 h4k hle hlam_pos hlam_le
      linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgt_real : (101 : ℝ) * (p : ℝ) < (100 : ℝ) * (kStar : ℝ) := by exact_mod_cast hgt_nat
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 100) hp_pos]
  linarith

/-- If `f : ℕ → ℝ` is eventually in `[c, M]`, then `c ≤ Filter.limsup f atTop`. -/
lemma le_limsup_of_eventually_ge_and_le {f : ℕ → ℝ} {c M : ℝ}
    (hge : ∀ᶠ p in atTop, c ≤ f p) (hle : ∀ᶠ p in atTop, f p ≤ M) :
    c ≤ Filter.limsup f atTop := by
  rw [Filter.limsup_eq]
  refine le_csInf ⟨M, hle⟩ ?_
  intro a ha
  rcases (hge.and ha).exists with ⟨p, hp_ge, hp_le⟩
  exact le_trans hp_ge hp_le

end SolveAll.SubaggingOptimalSubsampleSize

/-- Statement of the refutation of the overparameterized optimal subsample size conjecture for
infinite-ensemble subagging. -/
abbrev SolveAll.SubaggingOptimalSubsampleSizeStatement : Prop :=
    -- (1) Loss regularity: convex, differentiable everywhere, even, 1-Lipschitz derivative,
    -- minimized at 0
    ConvexOn ℝ Set.univ SolveAll.SubaggingOptimalSubsampleSize.huberLoss ∧
    (∀ r : ℝ, HasDerivAt SolveAll.SubaggingOptimalSubsampleSize.huberLoss
      (SolveAll.SubaggingOptimalSubsampleSize.huberDeriv r) r) ∧
    (∀ r : ℝ, SolveAll.SubaggingOptimalSubsampleSize.huberLoss (-r)
      = SolveAll.SubaggingOptimalSubsampleSize.huberLoss r) ∧
    (∀ r : ℝ, 0 ≤ SolveAll.SubaggingOptimalSubsampleSize.huberLoss r) ∧
    SolveAll.SubaggingOptimalSubsampleSize.huberLoss 0 = 0 ∧
    (∀ a b : ℝ, |SolveAll.SubaggingOptimalSubsampleSize.huberDeriv a
      - SolveAll.SubaggingOptimalSubsampleSize.huberDeriv b| ≤ |a - b|) ∧
    -- (2) Penalty regularity: convex, differentiable everywhere, minimized at 0
    ConvexOn ℝ Set.univ SolveAll.SubaggingOptimalSubsampleSize.ridgeReg ∧
    (∀ b : ℝ, HasDerivAt SolveAll.SubaggingOptimalSubsampleSize.ridgeReg b b) ∧
    (∀ b : ℝ, 0 ≤ SolveAll.SubaggingOptimalSubsampleSize.ridgeReg b) ∧
    SolveAll.SubaggingOptimalSubsampleSize.ridgeReg 0 = 0 ∧
    -- (3) Unique base-learner minimization for every subsample and positive regularization
    (∀ (n p : ℕ) (I : Finset (Fin n)) (lam : ℝ), 0 < lam →
      ∀ (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ),
        ∃! b : Fin p → ℝ, ∀ b' : Fin p → ℝ,
          SolveAll.SubaggingOptimalSubsampleSize.mEstObj I lam X y b
            ≤ SolveAll.SubaggingOptimalSubsampleSize.mEstObj I lam X y b') ∧
    -- (4) Signal and noise finite second moments, symmetry, and zero mean
    (∀ p : ℕ, SolveAll.SubaggingOptimalSubsampleSize.signalE p
      SolveAll.SubaggingOptimalSubsampleSize.sqNorm
        = (p : ℝ) * SolveAll.SubaggingOptimalSubsampleSize.rhoVal ^ 2) ∧
    SolveAll.SubaggingOptimalSubsampleSize.noise1E id = 0 ∧
    SolveAll.SubaggingOptimalSubsampleSize.noise1E (fun t => t ^ 2)
      = SolveAll.SubaggingOptimalSubsampleSize.sigmaSq ∧
    -- (5) Proportional underparameterized sequence `n(p) = 6400 * p`, `p < n(p)`, `p / n(p) = 1 /
    -- 6400`
    (∀ p : ℕ, 1 ≤ p → p < SolveAll.SubaggingOptimalSubsampleSize.delta * p ∧
      (p : ℝ) / ((SolveAll.SubaggingOptimalSubsampleSize.delta * p : ℕ) : ℝ) = 1 / 6400) ∧
    -- (6) Vanishing positive regularization `λ_p → 0⁺`
    (∀ p : ℕ, 1 ≤ p → 0 < SolveAll.SubaggingOptimalSubsampleSize.regSeq p) ∧
    Tendsto SolveAll.SubaggingOptimalSubsampleSize.regSeq atTop (nhds 0) ∧
    -- (7a) Non-vacuity: an optimal subsample-size selection `kStar` exists over `{1, ..., n(p)}`
    (∃ kStar : ℕ → ℕ, ∀ p : ℕ, 1 ≤ p →
      1 ≤ kStar p ∧ kStar p ≤ SolveAll.SubaggingOptimalSubsampleSize.delta * p ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ SolveAll.SubaggingOptimalSubsampleSize.delta * p →
        SolveAll.SubaggingOptimalSubsampleSize.expectedRisk
            (SolveAll.SubaggingOptimalSubsampleSize.delta * p) p
            (SolveAll.SubaggingOptimalSubsampleSize.regSeq p) (kStar p)
          ≤ SolveAll.SubaggingOptimalSubsampleSize.expectedRisk
              (SolveAll.SubaggingOptimalSubsampleSize.delta * p) p
              (SolveAll.SubaggingOptimalSubsampleSize.regSeq p) k) ∧
    -- (7b) Refutation for EVERY optimal subsample-size selection `kStar`
    (∀ kStar : ℕ → ℕ,
      (∀ p : ℕ, 1 ≤ p →
        1 ≤ kStar p ∧ kStar p ≤ SolveAll.SubaggingOptimalSubsampleSize.delta * p ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ SolveAll.SubaggingOptimalSubsampleSize.delta * p →
          SolveAll.SubaggingOptimalSubsampleSize.expectedRisk
              (SolveAll.SubaggingOptimalSubsampleSize.delta * p) p
              (SolveAll.SubaggingOptimalSubsampleSize.regSeq p) (kStar p)
            ≤ SolveAll.SubaggingOptimalSubsampleSize.expectedRisk
                (SolveAll.SubaggingOptimalSubsampleSize.delta * p) p
                (SolveAll.SubaggingOptimalSubsampleSize.regSeq p) k) →
      (∃ P1 : ℕ, ∀ p : ℕ, P1 ≤ p →
        (101 / 100 : ℝ) <
          (kStar p : ℝ) /
          min ((SolveAll.SubaggingOptimalSubsampleSize.delta * p : ℕ) : ℝ) (p : ℝ)) ∧
      (101 / 100 : ℝ) ≤ Filter.limsup
        (fun p : ℕ =>
          (kStar p : ℝ) / min ((SolveAll.SubaggingOptimalSubsampleSize.delta * p : ℕ) : ℝ) (p : ℝ))
        atTop ∧
      ¬ (Filter.limsup
          (fun p : ℕ =>
            (kStar p : ℝ) /
            min ((SolveAll.SubaggingOptimalSubsampleSize.delta * p : ℕ) : ℝ) (p : ℝ))
          atTop ≤ 1) ∧
      ¬ (Filter.limsup (fun p : ℕ => (kStar p : ℝ) / (p : ℝ)) atTop ≤ 1))

/-- **Refutation of the Overparameterized Optimal Subsample Size Conjecture for Infinite-Ensemble
Subagging**
    (`solveall:overparameterized-optimal-subsample-size-for-infinite-ensemble-subagging`).

    Constructs an explicit, fully regular M-estimation instance in the proportional
    underparameterized regime `n(p) = 6400 * p` (`p / n(p) = 1 / 6400 ∈ (0, 1)`, `p < n(p)`)
    and proves that for every optimal subsample-size selection `kStar`, eventually
    `kStar(p) / min(n(p), p) > 101 / 100` and `101 / 100 ≤ limsup kStar(p) / min(n(p), p)`. -/
theorem SolveAll.SubaggingOptimalSubsampleSize :
    SolveAll.SubaggingOptimalSubsampleSizeStatement := by
  refine ⟨SolveAll.SubaggingOptimalSubsampleSize.convexOn_huberLoss,
    SolveAll.SubaggingOptimalSubsampleSize.hasDerivAt_huberLoss,
    SolveAll.SubaggingOptimalSubsampleSize.huberLoss_neg,
    SolveAll.SubaggingOptimalSubsampleSize.huberLoss_nonneg,
    SolveAll.SubaggingOptimalSubsampleSize.huberLoss_zero,
    SolveAll.SubaggingOptimalSubsampleSize.abs_huberDeriv_sub_le,
    SolveAll.SubaggingOptimalSubsampleSize.convexOn_ridgeReg,
    SolveAll.SubaggingOptimalSubsampleSize.hasDerivAt_ridgeReg,
    SolveAll.SubaggingOptimalSubsampleSize.ridgeReg_nonneg,
    SolveAll.SubaggingOptimalSubsampleSize.ridgeReg_zero,
    fun n p I lam hlam X y => by
      obtain ⟨b, hb, huniq⟩ :=
        SolveAll.SubaggingOptimalSubsampleSize.existsUnique_mEstMin I hlam X y
      exact ⟨b, fun b' => hb (Set.mem_univ b'), fun b' hb' => huniq b' (fun x _ => hb' x)⟩,
    SolveAll.SubaggingOptimalSubsampleSize.signalE_sqNorm,
    SolveAll.SubaggingOptimalSubsampleSize.noise1E_id,
    SolveAll.SubaggingOptimalSubsampleSize.noise1E_sq,
    fun p hp => ?_,
    fun p hp => SolveAll.SubaggingOptimalSubsampleSize.regSeq_pos (by omega),
    SolveAll.SubaggingOptimalSubsampleSize.tendsto_regSeq,
    ?_,
    fun kStar hkStar => ?_⟩
  · constructor
    · dsimp [SolveAll.SubaggingOptimalSubsampleSize.delta]; omega
    · have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
      dsimp [SolveAll.SubaggingOptimalSubsampleSize.delta]
      push_cast; field_simp [hp_pos.ne']
  · have hex : ∀ p : ℕ, 1 ≤ p → ∃ kStar : ℕ, 1 ≤ kStar ∧
        kStar ≤ SolveAll.SubaggingOptimalSubsampleSize.delta * p ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ SolveAll.SubaggingOptimalSubsampleSize.delta * p →
          SolveAll.SubaggingOptimalSubsampleSize.expectedRisk
              (SolveAll.SubaggingOptimalSubsampleSize.delta * p) p
              (SolveAll.SubaggingOptimalSubsampleSize.regSeq p) kStar
            ≤ SolveAll.SubaggingOptimalSubsampleSize.expectedRisk
                (SolveAll.SubaggingOptimalSubsampleSize.delta * p) p
                (SolveAll.SubaggingOptimalSubsampleSize.regSeq p) k := by
      intro p hp
      have hne : (Finset.Icc 1 (SolveAll.SubaggingOptimalSubsampleSize.delta * p)).Nonempty :=
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl,
          by dsimp [SolveAll.SubaggingOptimalSubsampleSize.delta]; omega⟩⟩
      obtain ⟨kStar, hkStar_mem, hkStar_min⟩ :=
        Finset.exists_min_image (Finset.Icc 1 (SolveAll.SubaggingOptimalSubsampleSize.delta * p))
          (fun k => SolveAll.SubaggingOptimalSubsampleSize.expectedRisk
            (SolveAll.SubaggingOptimalSubsampleSize.delta * p) p
            (SolveAll.SubaggingOptimalSubsampleSize.regSeq p) k) hne
      exact ⟨kStar, (Finset.mem_Icc.mp hkStar_mem).1, (Finset.mem_Icc.mp hkStar_mem).2,
        fun k hk1 hkn => hkStar_min k (Finset.mem_Icc.mpr ⟨hk1, hkn⟩)⟩
    refine ⟨fun p => if h : 1 ≤ p then Classical.choose (hex p h) else 1, fun p hp => ?_⟩
    simp only [dite_eq_left hp]; exact Classical.choose_spec (hex p hp)
  · obtain ⟨P1, hP1⟩ := SolveAll.SubaggingOptimalSubsampleSize.optimal_subsample_ratio_gt
    have hmin_eq : ∀ p : ℕ,
        min ((SolveAll.SubaggingOptimalSubsampleSize.delta * p : ℕ) : ℝ) (p : ℝ) = (p : ℝ) := by
      intro p
      refine min_eq_right ?_
      have : p ≤ SolveAll.SubaggingOptimalSubsampleSize.delta * p := by
        dsimp [SolveAll.SubaggingOptimalSubsampleSize.delta]; omega
      exact_mod_cast this
    have hev_gt : ∃ P2 : ℕ, ∀ p : ℕ, P2 ≤ p →
        (101 / 100 : ℝ) < (kStar p : ℝ) / (p : ℝ) := by
      refine ⟨max 1 P1, fun p hp => ?_⟩
      have hp1 : 1 ≤ p := le_trans (le_max_left _ _) hp
      have hpP1 : P1 ≤ p := le_trans (le_max_right _ _) hp
      obtain ⟨hk1, hkn, hopt⟩ := hkStar p hp1
      exact hP1 p (kStar p) hpP1 hk1 hkn hopt
    obtain ⟨P2, hP2⟩ := hev_gt
    have hge_ev : ∀ᶠ p in atTop, (101 / 100 : ℝ) ≤ (kStar p : ℝ) / (p : ℝ) := by
      filter_upwards [eventually_ge_atTop P2] with p hp
      exact le_of_lt (hP2 p hp)
    have hle_ev : ∀ᶠ p in atTop,
      (kStar p : ℝ) / (p : ℝ) ≤ (SolveAll.SubaggingOptimalSubsampleSize.delta : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
      have hkn : (kStar p : ℝ) ≤ (SolveAll.SubaggingOptimalSubsampleSize.delta : ℝ) * (p : ℝ) := by
        have := (hkStar p hp).2.1
        have hcast : ((kStar p : ℕ) : ℝ) ≤
          ((SolveAll.SubaggingOptimalSubsampleSize.delta * p : ℕ) : ℝ) := by
          exact_mod_cast this
        simpa [Nat.cast_mul] using hcast
      exact (div_le_iff₀ hp_pos).mpr hkn
    have hlimsup_p : (101 / 100 : ℝ) ≤ Filter.limsup (fun p : ℕ => (kStar p : ℝ) / (p : ℝ)) atTop :=
      SolveAll.SubaggingOptimalSubsampleSize.le_limsup_of_eventually_ge_and_le hge_ev hle_ev
    have hfun_eq :
      (fun p : ℕ =>
      (kStar p : ℝ) / min ((SolveAll.SubaggingOptimalSubsampleSize.delta * p : ℕ) : ℝ) (p : ℝ))
        = (fun p : ℕ => (kStar p : ℝ) / (p : ℝ)) := by
      ext p; rw [hmin_eq p]
    refine ⟨⟨P2, fun p hp => by rw [hmin_eq p]; exact hP2 p hp⟩,
      by rw [hfun_eq]; exact hlimsup_p,
      by rw [hfun_eq]; linarith,
      by linarith⟩

end

end

end Papers.subagging_optimal_k
