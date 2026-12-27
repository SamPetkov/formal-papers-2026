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

public import Papers.subagging_optimal_k.Part11

/-!
# Underparameterized Optimal Subsample Sizes in Infinite-Ensemble M-Estimator Subagging (Part 12)

Part 12 of 14 of the Lean 4 formalization of Hexagon `2612.01042v1`.
-/

namespace Papers.subagging_optimal_k

@[expose] public section

noncomputable section
open Filter Topology BigOperators Matrix
namespace SolveAll.SubaggingOptimalSubsampleSize

/-- Smooth Huber-gap lower bound: `(39999 / 4)^2 ≤ E[‖part2V1‖²]`. -/
lemma signalE_rnE_sqNorm_part2V1_ge {n' p k : ℕ} (hp : 100 ≤ p) (hkn : k ≤ n' + 1)
    (hk_lo : p < 4 * k) (hk_hi : 100 * k ≤ 101 * p) {lam : ℝ} (hlam : 0 < lam) (hlam_le : lam ≤
      lam0) :
    (39999 / 4 : ℝ) ^ 2 ≤
      signalE p (fun θ => rnE p (fun x₀ z₀ => sqNorm (part2V1 n' p k lam x₀ z₀ θ))) := by
  let I0 : Finset (Fin (n' + 1)) := firstK (n' + 1) k
  let r0 : (Fin (n' + 1) → Fin p → ℝ) → (Fin p → ℝ) → (Fin (n' + 1) → ℝ) → ℝ := fun X θ z =>
    responseVec X θ z 0 - dot (X 0) (baseLearner I0 lam X (responseVec X θ z))
  have hgap_pt : ∀ (X : Fin (n' + 1) → Fin p → ℝ) (θ : Fin p → ℝ) (z : Fin (n' + 1) → ℝ),
      |z 0| - 1 / 4 - |r0 X θ z| ≤
        huberDeriv (z 0) * dot (X 0) (baseLearner I0 lam X (responseVec X θ z) - θ) := by
    intro X θ z
    have hr : z 0 - dot (X 0) (baseLearner I0 lam X (responseVec X θ z) - θ) = r0 X θ z := by
      dsimp [r0]; unfold responseVec; rw [dot_sub_right]; ring
    have h :=
      abs_sub_quarter_sub_abs_le_huberDeriv (z 0)
      (dot (X 0) (baseLearner I0 lam X (responseVec X θ z) - θ))
    rwa [hr] at h
  have hpg_dot_base :
    DataPolyGrowth (n' + 1) p (fun X θ z =>
    dot (X 0) (baseLearner I0 lam X (responseVec X θ z) - θ)) := by
    refine dataPolyGrowth_finset_sum Finset.univ _ fun j _ => ?_
    have hX0j : DataPolyGrowth (n' + 1) p (fun X _ _ => X 0 j) := by
      refine ⟨(continuous_apply j).comp ((continuous_apply 0).comp continuous_fst), 1, 1,
        zero_le_one, fun X θ z => ?_⟩
      rw [one_mul]
      have h1 := le_trans (abs_apply_le_prodPoly_one (X 0) j) (prodPoly_row_le_matProdPoly 1 X 0)
      have h2 := one_le_prodPoly 1 θ; have h3 := one_le_prodPoly 1 z
      have h23 : 1 ≤ prodPoly 1 θ * prodPoly 1 z := by nlinarith
      have hm := mul_le_mul h1 h23 zero_le_one (matProdPoly_nonneg 1 X)
      linarith
    exact dataPolyGrowth_mul hX0j (dataPolyGrowth_baseErr_coord I0 hlam j)
  have hpg_r0 : DataPolyGrowth (n' + 1) p (fun X θ z => |r0 X θ z|) := by
    have hcont :
      Continuous (fun q : (Fin (n' + 1) → Fin p → ℝ) × (Fin p → ℝ) × (Fin (n' + 1) → ℝ) =>
        |r0 q.1 q.2.1 q.2.2|) :=
      continuous_abs.comp (((continuous_apply 0).comp continuous_responseVec_triple).sub
        (continuous_dot.comp
          (((continuous_apply 0).comp continuous_fst).prodMk
          (continuous_baseLearner_triple I0 hlam))))
    rcases hpg_dot_base with ⟨_, Cd, md, hCd, hbdd⟩
    refine ⟨hcont, 1 + Cd, max 1 md, by positivity, fun X θ z => ?_⟩
    rw [abs_abs]
    have hr : r0 X θ z = z 0 - dot (X 0) (baseLearner I0 lam X (responseVec X θ z) - θ) := by
      dsimp [r0]; unfold responseVec; rw [dot_sub_right]; ring
    rw [hr]
    have hz := le_trans (abs_apply_le_prodPoly_one z 0) (prodPoly_le_data_prod 1 X θ z)
    have hzM : matProdPoly 1 X * prodPoly 1 θ * prodPoly 1 z
        ≤ matProdPoly (max 1 md) X * prodPoly (max 1 md) θ * prodPoly (max 1 md) z := by
      have hm12 := mul_le_mul (matProdPoly_mono (le_max_left 1 md) X)
        (prodPoly_mono (le_max_left 1 md) θ) (prodPoly_nonneg 1 θ) (matProdPoly_nonneg (max 1 md) X)
      exact mul_le_mul hm12 (prodPoly_mono (le_max_left 1 md) z) (prodPoly_nonneg 1 z)
        (mul_nonneg (matProdPoly_nonneg (max 1 md) X) (prodPoly_nonneg (max 1 md) θ))
    have hdM : matProdPoly md X * prodPoly md θ * prodPoly md z
        ≤ matProdPoly (max 1 md) X * prodPoly (max 1 md) θ * prodPoly (max 1 md) z := by
      have hm12 := mul_le_mul (matProdPoly_mono (le_max_right 1 md) X)
        (prodPoly_mono (le_max_right 1 md) θ) (prodPoly_nonneg md θ)
          (matProdPoly_nonneg (max 1 md) X)
      exact mul_le_mul hm12 (prodPoly_mono (le_max_right 1 md) z) (prodPoly_nonneg md z)
        (mul_nonneg (matProdPoly_nonneg (max 1 md) X) (prodPoly_nonneg (max 1 md) θ))
    have hbdd' : |dot (X 0) (baseLearner I0 lam X (responseVec X θ z) - θ)|
        ≤ Cd * matProdPoly (max 1 md) X * prodPoly (max 1 md) θ * prodPoly (max 1 md) z := by
      have h1 := hbdd X θ z; dsimp only at h1
      have h2 := mul_le_mul_of_nonneg_left hdM hCd
      linarith
    exact le_trans (abs_sub _ _) (by linarith)
  have hpg_psi_dot : DataPolyGrowth (n' + 1) p (fun X θ z =>
      huberDeriv (z 0) * dot (X 0) (baseLearner I0 lam X (responseVec X θ z) - θ)) := by
    have hpsi : DataPolyGrowth (n' + 1) p (fun _ _ z => huberDeriv (z 0)) :=
      ⟨continuous_huberDeriv.comp ((continuous_apply 0).comp (continuous_snd.comp continuous_snd)),
        1, 0, zero_le_one,
        fun X θ z => by simpa [matProdPoly, prodPoly_zero] using huberDeriv_abs_le_one (z 0)⟩
    exact dataPolyGrowth_mul hpsi hpg_dot_base
  have hpg_lhs := dataPolyGrowth_sub
    (dataPolyGrowth_sub (dataPolyGrowth_abs_noise_coord (n := n' + 1) (p :=
      p) 0) (dataPolyGrowth_const (1 / 4)))
    hpg_r0
  have hEgap := dataE_mono hpg_lhs hpg_psi_dot hgap_pt
  rw [dataE_sub (dataPolyGrowth_sub (dataPolyGrowth_abs_noise_coord (n := n' + 1) (p :=
    p) 0) (dataPolyGrowth_const (1 / 4))) hpg_r0,
    dataE_sub (dataPolyGrowth_abs_noise_coord (n := n' + 1) (p :=
      p) 0) (dataPolyGrowth_const (1 / 4)),
    dataE_const] at hEgap
  have hEz0 : (50000 : ℝ) ≤ dataE (n' + 1) p (fun _ _ z => |z 0|) := by
    unfold dataE noiseE signalE gaussStdE
    simp only [piE_coord isLaw1_noise1E law1Swap_noise1E_noise1E (0 : Fin (n' + 1)) polyGrowth1_abs,
      piE_const isLaw1_g1E, designE_const]
    exact noise1E_abs_ge
  have hEr0 : dataE (n' + 1) p (fun X θ z => |r0 X θ z|) ≤ 40000 :=
    dataE_abs_resid_firstK_le hp hkn hk_lo hk_hi hlam hlam_le
  have hErhs_ge : (39999 / 4 : ℝ)
      ≤ dataE (n' + 1) p (fun X θ z =>
        huberDeriv (z 0) * dot (X 0) (baseLearner I0 lam X (responseVec X θ z) - θ)) := by
    linarith
  rw [dataE_swap_X_theta hpg_psi_dot] at hErhs_ge
  -- Helper: `RNPolyGrowth p (fun x₀ z₀ => huberDeriv z₀ * dot x₀ (part2V1 ... θ))`
  have hpg_rn_V1 : ∀ θ : Fin p → ℝ,
      RNPolyGrowth p (fun x₀ z₀ => huberDeriv z₀ * dot x₀ (part2V1 n' p k lam x₀ z₀ θ)) := by
    intro θ
    have hpsi : RNPolyGrowth p (fun _ z₀ => huberDeriv z₀) :=
      ⟨continuous_huberDeriv.comp continuous_snd, 1, 0, zero_le_one,
        fun _ z₀ => by simpa [prodPoly_zero] using huberDeriv_abs_le_one z₀⟩
    have hdot : RNPolyGrowth p (fun x₀ z₀ => dot x₀ (part2V1 n' p k lam x₀ z₀ θ)) := by
      refine rnPolyGrowth_finset_sum Finset.univ _ fun j _ => ?_
      have hxj : RNPolyGrowth p (fun x₀ _ => x₀ j) :=
        ⟨(continuous_apply j).comp continuous_fst, 1, 1, zero_le_one, fun x₀ z₀ => by
          rw [one_mul, pow_one]
          have h1 := abs_apply_le_prodPoly_one x₀ j
          nlinarith [prodPoly_nonneg 1 x₀, abs_nonneg z₀]⟩
      rcases polyGrowth_part2V1_joint (n' := n') hkn hlam j with ⟨hc, C, m, hC, hbd⟩
      have harg : Continuous (fun q : (Fin p → ℝ) × ℝ => (θ, q.1, q.2)) :=
        continuous_const.prodMk (continuous_fst.prodMk continuous_snd)
      have hVj : RNPolyGrowth p (fun x₀ z₀ => part2V1 n' p k lam x₀ z₀ θ j) :=
        ⟨(hc.comp harg).congr (fun _ => rfl),
          C * prodPoly m θ, m, mul_nonneg hC (prodPoly_nonneg m θ), fun x₀ z₀ =>
            (by have := hbd θ x₀ z₀; linarith)⟩
      exact rnPolyGrowth_mul hxj hVj
    exact rnPolyGrowth_mul hpsi hdot
  -- Simplify RHS inner expectation via `xzE_cons` and `noise1E_huberDeriv = 0`
  have hinner_eq : ∀ θ : Fin p → ℝ,
      designE (n' + 1) p (fun X => noiseE (n' + 1) (fun z =>
          huberDeriv (z 0) * dot (X 0) (baseLearner I0 lam X (responseVec X θ z) - θ)))
        = rnE p (fun x₀ z₀ => huberDeriv z₀ * dot x₀ (part2V1 n' p k lam x₀ z₀ θ)) := by
    intro θ
    change xzE (n' + 1) p (fun X z =>
      huberDeriv (z 0) * dot (X 0) (baseLearner I0 lam X (responseVec X θ z) - θ)) = _
    rw [xzE_cons (xzPolyGrowth_of_dataPolyGrowth hpg_psi_dot θ)]
    have hstep1 : ∀ (x₀ : Fin p → ℝ) (z₀ : ℝ),
        xzE n' p (fun X' z' =>
            huberDeriv ((Fin.cons (α := fun _ => ℝ) z₀ z') 0)
              * dot ((Fin.cons (α := fun _ => Fin p → ℝ) x₀ X') 0)
                  (baseLearner I0 lam (Fin.cons x₀ X')
                    (responseVec (Fin.cons x₀ X') θ (Fin.cons z₀ z')) - θ))
          = huberDeriv z₀ * dot x₀ (part2V1 n' p k lam x₀ z₀ θ) +
            huberDeriv z₀ * dot x₀ (part2EBar n' p k lam θ) := by
      intro x₀ z₀
      have hrew : (fun (X' : Fin n' → Fin p → ℝ) (z' : Fin n' → ℝ) =>
            huberDeriv ((Fin.cons (α := fun _ => ℝ) z₀ z') 0)
              * dot ((Fin.cons (α := fun _ => Fin p → ℝ) x₀ X') 0)
                  (baseLearner I0 lam (Fin.cons x₀ X')
                    (responseVec (Fin.cons x₀ X') θ (Fin.cons z₀ z')) - θ))
          = fun X' z' => ∑ j : Fin p, (huberDeriv z₀ * x₀ j)
              * (baseLearner I0 lam (Fin.cons x₀ X')
                (responseVec (Fin.cons x₀ X') θ (Fin.cons z₀ z')) j - θ j) := by
        ext X' z'; simp only [Fin.cons_zero]; unfold dot; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by simp only [Pi.sub_apply]; ring
      rw [hrew, xzE_finset_sum Finset.univ _ fun j _ =>
        xzPolyGrowth_const_mul _ (xzPolyGrowth_baseErr_slice I0 hlam x₀ z₀ θ j)]
      have hsum : ∑ j : Fin p, xzE n' p (fun X' z' => (huberDeriv z₀ * x₀ j)
            * (baseLearner I0 lam (Fin.cons x₀ X')
              (responseVec (Fin.cons x₀ X') θ (Fin.cons z₀ z')) j - θ j))
          = ∑ j : Fin p,
            (huberDeriv z₀ * x₀ j) * (part2V1 n' p k lam x₀ z₀ θ j + part2EBar n' p k lam θ j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [xzE_const_mul _ (xzPolyGrowth_baseErr_slice I0 hlam x₀ z₀ θ j)]
        unfold part2V1; dsimp only [I0]; ring
      rw [hsum]; unfold dot; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hrew_rn : (fun x₀ z₀ => xzE n' p (fun X' z' =>
          huberDeriv ((Fin.cons (α := fun _ => ℝ) z₀ z') 0)
            * dot ((Fin.cons (α := fun _ => Fin p → ℝ) x₀ X') 0)
                (baseLearner I0 lam (Fin.cons x₀ X')
                  (responseVec (Fin.cons x₀ X') θ (Fin.cons z₀ z')) - θ)))
        = fun x₀ z₀ => huberDeriv z₀ * dot x₀ (part2V1 n' p k lam x₀ z₀ θ)
            + huberDeriv z₀ * dot x₀ (part2EBar n' p k lam θ) := by
      ext x₀ z₀; exact hstep1 x₀ z₀
    have hpg_rn2 : RNPolyGrowth p (fun x₀ z₀ => huberDeriv z₀ * dot x₀ (part2EBar n' p k lam θ)) :=
      by
      refine ⟨(continuous_huberDeriv.comp continuous_snd).mul
        (continuous_dot.comp (continuous_fst.prodMk continuous_const)),
        prodPoly 1 (part2EBar n' p k lam θ), 1, prodPoly_nonneg 1 _, fun x₀ z₀ => ?_⟩
      rw [abs_mul, pow_one]
      have h1 := huberDeriv_abs_le_one z₀
      have h2 := abs_dot_le_prodPoly x₀ (part2EBar n' p k lam θ)
      have hmul1 : |huberDeriv z₀| * |dot x₀ (part2EBar n' p k lam θ)|
          ≤ prodPoly 1 (part2EBar n' p k lam θ) * prodPoly 1 x₀ := by
        have := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one; linarith
      nlinarith [mul_nonneg (prodPoly_nonneg 1 (part2EBar n' p k lam θ)) (prodPoly_nonneg 1 x₀),
        abs_nonneg z₀]
    have hrn2_zero : rnE p (fun x₀ z₀ => huberDeriv z₀ * dot x₀ (part2EBar n' p k lam θ)) = 0 := by
      unfold rnE
      have hinner0 :
        (fun x₀ : Fin p → ℝ => noise1E (fun z₀ => huberDeriv z₀ * dot x₀ (part2EBar n' p k lam θ)))
          = fun _ => (0 : ℝ) := by
        ext x₀
        have heq : (fun z₀ => huberDeriv z₀ * dot x₀ (part2EBar n' p k lam θ))
            = fun z₀ => dot x₀ (part2EBar n' p k lam θ) * huberDeriv z₀ := by ext z₀; ring
        rw [heq, noise1E_const_mul _ polyGrowth1_huberDeriv, noise1E_huberDeriv, mul_zero]
      rw [hinner0, gaussRowE_const]
    rw [hrew_rn, rnE_add (hpg_rn_V1 θ) hpg_rn2, hrn2_zero, add_zero]
  rw [funext hinner_eq] at hErhs_ge
  -- Pointwise AM-GM with `c = 39999 / 4`
  let c : ℝ := 39999 / 4
  have hc_pos : 0 < c := by dsimp [c]; norm_num
  have hpt_amgm : ∀ θ : Fin p → ℝ,
      rnE p (fun x₀ z₀ => huberDeriv z₀ * dot x₀ (part2V1 n' p k lam x₀ z₀ θ))
        ≤ c / 2 + (1 / (2 * c)) * rnE p (fun x₀ z₀ => sqNorm (part2V1 n' p k lam x₀ z₀ θ)) := by
    intro θ
    have hpg_x2 : RNPolyGrowth p (fun x₀ _ => sqNorm x₀) :=
      ⟨continuous_sqNorm.comp continuous_fst, 1, 2, zero_le_one, fun x₀ z₀ => by
        rw [abs_of_nonneg (sqNorm_nonneg _), one_mul]
        have h1 := sqNorm_le_prodPoly_two x₀
        have h2 : 1 ≤ (1 + |z₀|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg z₀])
        nlinarith [prodPoly_nonneg 2 x₀]⟩
    have hpg_V2 : RNPolyGrowth p (fun x₀ z₀ => sqNorm (part2V1 n' p k lam x₀ z₀ θ)) :=
      rnPolyGrowth_finset_sum Finset.univ _ fun j _ => rnPolyGrowth_part2V1_sq hkn hlam θ j
    have hpt_le : ∀ x₀ z₀,
        huberDeriv z₀ * dot x₀ (part2V1 n' p k lam x₀ z₀ θ)
          ≤ (c / 2) * sqNorm x₀ + (1 / (2 * c)) * sqNorm (part2V1 n' p k lam x₀ z₀ θ) := by
      intro x₀ z₀
      have habs : huberDeriv z₀ * dot x₀ (part2V1 n' p k lam x₀ z₀ θ)
          ≤ Real.sqrt (sqNorm x₀) * Real.sqrt (sqNorm (part2V1 n' p k lam x₀ z₀ θ)) := by
        have h1 : huberDeriv z₀ * dot x₀ (part2V1 n' p k lam x₀ z₀ θ)
            ≤ |huberDeriv z₀ * dot x₀ (part2V1 n' p k lam x₀ z₀ θ)| := le_abs_self _
        rw [abs_mul] at h1
        have h2 := mul_le_mul (huberDeriv_abs_le_one z₀)
          (abs_dot_le_sqrt_mul_sqrt x₀ (part2V1 n' p k lam x₀ z₀ θ)) (abs_nonneg _) zero_le_one
        linarith
      have hsq : 0 ≤
        (c * Real.sqrt (sqNorm x₀) - Real.sqrt (sqNorm (part2V1 n' p k lam x₀ z₀ θ))) ^ 2 :=
        sq_nonneg _
      have hA := Real.sq_sqrt (sqNorm_nonneg x₀)
      have hB := Real.sq_sqrt (sqNorm_nonneg (part2V1 n' p k lam x₀ z₀ θ))
      have hmul : 2 * c * (Real.sqrt (sqNorm x₀) * Real.sqrt (sqNorm (part2V1 n' p k lam x₀ z₀ θ)))
          ≤ c ^ 2 * sqNorm x₀ + sqNorm (part2V1 n' p k lam x₀ z₀ θ) := by
        have hexp :
          (c * Real.sqrt (sqNorm x₀) - Real.sqrt (sqNorm (part2V1 n' p k lam x₀ z₀ θ))) ^ 2
            = c ^ 2 * (Real.sqrt (sqNorm x₀)) ^ 2
              - 2 * c * (Real.sqrt (sqNorm x₀) * Real.sqrt (sqNorm (part2V1 n' p k lam x₀ z₀ θ)))
              + (Real.sqrt (sqNorm (part2V1 n' p k lam x₀ z₀ θ))) ^ 2 := by ring
        rw [hexp, hA, hB] at hsq; linarith
      have hdiv := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ (1 / (2 * c)))
      have hL : (1 / (2 * c)) *
        (2 * c * (Real.sqrt (sqNorm x₀) * Real.sqrt (sqNorm (part2V1 n' p k lam x₀ z₀ θ))))
          = Real.sqrt (sqNorm x₀) * Real.sqrt (sqNorm (part2V1 n' p k lam x₀ z₀ θ)) := by
            field_simp [hc_pos.ne']
      have hR : (1 / (2 * c)) * (c ^ 2 * sqNorm x₀ + sqNorm (part2V1 n' p k lam x₀ z₀ θ))
          = (c / 2) * sqNorm x₀ + (1 / (2 * c)) * sqNorm (part2V1 n' p k lam x₀ z₀ θ) := by
        dsimp [c]; ring
      rw [hL, hR] at hdiv; linarith
    have hmono := rnE_mono (hpg_rn_V1 θ)
      (rnPolyGrowth_add (rnPolyGrowth_const_mul (c / 2) hpg_x2) (rnPolyGrowth_const_mul (1 /
        (2 * c)) hpg_V2))
      hpt_le
    rw [rnE_add (rnPolyGrowth_const_mul (c / 2) hpg_x2) (rnPolyGrowth_const_mul (1 /
      (2 * c)) hpg_V2),
      rnE_const_mul (c / 2) hpg_x2, rnE_const_mul (1 / (2 * c)) hpg_V2] at hmono
    have hEx2 : rnE p (fun x₀ _ => sqNorm x₀) = 1 := by
      unfold rnE; simp only [noise1E_const]; exact gaussRowE_sqNorm (by omega)
    rw [hEx2, mul_one] at hmono; exact hmono
  have hpg_sig_L :
    PolyGrowth p (fun θ =>
    rnE p (fun x₀ z₀ => huberDeriv z₀ * dot x₀ (part2V1 n' p k lam x₀ z₀ θ))) := by
    have heq :
      (fun θ : Fin p → ℝ =>
      rnE p (fun x₀ z₀ => huberDeriv z₀ * dot x₀ (part2V1 n' p k lam x₀ z₀ θ)))
        = fun θ =>
          ∑ j : Fin p,
          rnE p (fun x₀ z₀ => huberDeriv z₀ * (x₀ j * part2V1 n' p k lam x₀ z₀ θ j)) := by
      ext θ
      have hsum_eq :
        (fun (x₀ : Fin p → ℝ) (z₀ : ℝ) => huberDeriv z₀ * dot x₀ (part2V1 n' p k lam x₀ z₀ θ))
          = fun x₀ z₀ => ∑ j : Fin p, huberDeriv z₀ * (x₀ j * part2V1 n' p k lam x₀ z₀ θ j) := by
        ext x₀ z₀; unfold dot; rw [Finset.mul_sum]
      rw [hsum_eq]
      refine rnE_finset_sum Finset.univ _ fun j _ => ?_
      have hpsi : RNPolyGrowth p (fun _ z₀ => huberDeriv z₀) :=
        ⟨continuous_huberDeriv.comp continuous_snd, 1, 0, zero_le_one,
          fun _ z₀ => by simpa [prodPoly_zero] using huberDeriv_abs_le_one z₀⟩
      have hxj : RNPolyGrowth p (fun x₀ _ => x₀ j) :=
        ⟨(continuous_apply j).comp continuous_fst, 1, 1, zero_le_one, fun x₀ z₀ => by
          rw [one_mul, pow_one]
          have h1 := abs_apply_le_prodPoly_one x₀ j
          nlinarith [prodPoly_nonneg 1 x₀, abs_nonneg z₀]⟩
      rcases polyGrowth_part2V1_joint (n' := n') hkn hlam j with ⟨hc, C, m, hC, hbd⟩
      have harg : Continuous (fun q : (Fin p → ℝ) × ℝ => (θ, q.1, q.2)) :=
        continuous_const.prodMk (continuous_fst.prodMk continuous_snd)
      have hVj : RNPolyGrowth p (fun x₀ z₀ => part2V1 n' p k lam x₀ z₀ θ j) :=
        ⟨(hc.comp harg).congr (fun _ => rfl),
          C * prodPoly m θ, m, mul_nonneg hC (prodPoly_nonneg m θ), fun x₀ z₀ =>
            (by have := hbd θ x₀ z₀; linarith)⟩
      exact rnPolyGrowth_mul hpsi (rnPolyGrowth_mul hxj hVj)
    rw [heq]
    refine polyGrowth_finset_sum Finset.univ _ fun j _ => ?_
    rcases polyGrowth_part2V1_joint (n' := n') hkn hlam j with ⟨hc, C, m, hC, hbd⟩
    have hFc : Continuous (fun q : (Fin p → ℝ) × (Fin p → ℝ) × ℝ =>
        huberDeriv q.2.2 * (q.2.1 j * part2V1 n' p k lam q.2.1 q.2.2 q.1 j)) :=
      (continuous_huberDeriv.comp (continuous_snd.comp continuous_snd)).mul
        (((continuous_apply j).comp (continuous_fst.comp continuous_snd)).mul hc)
    have hG := continuous_rnE_param (p := p)
      (F := fun q : (Fin p → ℝ) × (Fin p → ℝ) × ℝ =>
        huberDeriv q.2.2 * (q.2.1 j * part2V1 n' p k lam q.2.1 q.2.2 q.1 j))
      (B := fun θ => C * prodPoly m θ) (m := m + 1)
      hFc (continuous_const.mul (continuous_prodPoly m)) (fun θ =>
        mul_nonneg hC (prodPoly_nonneg m θ))
      fun θ x₀ z₀ => by
        dsimp only
        rw [abs_mul, abs_mul]
        have h1 := huberDeriv_abs_le_one z₀
        have h2 := abs_apply_le_prodPoly_one x₀ j
        have h3 := hbd θ x₀ z₀
        have hmul1 : |x₀ j| * |part2V1 n' p k lam x₀ z₀ θ j|
            ≤ prodPoly 1 x₀ * (C * prodPoly m θ * prodPoly m x₀ * (1 + |z₀|) ^ m) :=
          mul_le_mul h2 h3 (abs_nonneg _) (prodPoly_nonneg 1 x₀)
        have hpx : prodPoly 1 x₀ * prodPoly m x₀ = prodPoly (m + 1) x₀ := by
          rw [mul_comm, ← prodPoly_add]
        have hpz : (1 + |z₀|) ^ m ≤ (1 + |z₀|) ^ (m + 1) :=
          pow_le_pow_right₀ (by linarith [abs_nonneg z₀]) (Nat.le_succ m)
        have ha := mul_le_mul h1 hmul1 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
        have hb : 1 * (prodPoly 1 x₀ * (C * prodPoly m θ * prodPoly m x₀ * (1 + |z₀|) ^ m))
            = (C * prodPoly m θ * prodPoly (m + 1) x₀) * (1 + |z₀|) ^ m := by
          rw [← hpx]; ring
        have hc' := mul_le_mul_of_nonneg_left hpz
          (mul_nonneg (mul_nonneg hC (prodPoly_nonneg m θ)) (prodPoly_nonneg (m + 1) x₀))
        linarith
    rcases hG.2 with ⟨K, hK, hKbd⟩
    refine ⟨hG.1, K * C, m, mul_nonneg hK hC, fun θ => ?_⟩
    have h1 := hKbd θ; dsimp only at h1 ⊢; linarith
  have hpg_V1 := polyGrowth_rnE_sqNorm_part2V1 (n' := n') (p := p) hkn hlam
  have hsig_le := signalE_mono hpg_sig_L
    (polyGrowth_add (polyGrowth_const (c / 2)) (polyGrowth_const_mul (1 / (2 * c)) hpg_V1))
    hpt_amgm
  rw [signalE_add (polyGrowth_const (c / 2)) (polyGrowth_const_mul (1 / (2 * c)) hpg_V1),
    signalE_const, signalE_const_mul (1 / (2 * c)) hpg_V1] at hsig_le
  have hcomb : c ≤
    c / 2 + (1 / (2 * c)) *
    signalE p (fun θ => rnE p (fun x₀ z₀ => sqNorm (part2V1 n' p k lam x₀ z₀ θ))) :=
    le_trans hErhs_ge hsig_le
  have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 2 * c)
  have hL : 2 * c * c = 2 * c ^ 2 := by ring
  have hR : 2 * c *
    (c / 2 +
    (1 / (2 * c)) * signalE p (fun θ => rnE p (fun x₀ z₀ => sqNorm (part2V1 n' p k lam x₀ z₀ θ))))
      = c ^ 2 + signalE p (fun θ => rnE p (fun x₀ z₀ => sqNorm (part2V1 n' p k lam x₀ z₀ θ))) := by
    dsimp [c]; ring
  rw [hL, hR] at hmul
  linarith

/-- **Part 2 Main Theorem**: For `p ≥ 100`, `p / 4 < k`, `100 * k ≤ 101 * p`, and `0 < λ ≤ λ₀`,
    the expected squared prediction risk at `n = delta * p` satisfies `586 ≤ expectedRisk (delta *
    p) p λ k`. -/
theorem expectedRisk_ge_part2 {p k : ℕ} (hp : 100 ≤ p)
    (hk_lo : p < 4 * k) (hk_hi : 100 * k ≤ 101 * p)
    {lam : ℝ} (hlam : 0 < lam) (hlam_le : lam ≤ lam0) :
    (586 : ℝ) ≤ expectedRisk (delta * p) p lam k := by
  have hn_pos : 1 ≤ delta * p := by dsimp [delta]; omega
  obtain ⟨n', hn_eq⟩ : ∃ n', delta * p = n' + 1 := ⟨delta * p - 1, by omega⟩
  have hkn : k ≤ n' + 1 := by dsimp [delta] at hn_eq; omega
  have hk1 : 1 ≤ k := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrisk_ge := expectedRisk_ge_hajek_part2V1 (n' := n') (p := p) (by omega) hk1 hkn hlam
  have hEV1_ge := signalE_rnE_sqNorm_part2V1_ge (n' := n') hp hkn hk_lo hk_hi hlam hlam_le
  have hcoeff_ge : (1 / 102400 : ℝ) ≤ (k : ℝ) ^ 2 / (((n' + 1 : ℕ) : ℝ) * (p : ℝ)) := by
    have hn_r : ((n' + 1 : ℕ) : ℝ) = 6400 * (p : ℝ) := by
      have : n' + 1 = 6400 * p := by dsimp [delta] at hn_eq; omega
      exact_mod_cast this
    have hp_le_4k : (p : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast (le_of_lt hk_lo)
    rw [hn_r, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 102400) (by positivity)]
    nlinarith
  have hnum : (586 : ℝ) ≤ (1 / 102400 : ℝ) * (39999 / 4 : ℝ) ^ 2 := by norm_num
  have hprod_le : (1 / 102400 : ℝ) * (39999 / 4 : ℝ) ^ 2
      ≤ ((k : ℝ) ^ 2 / (((n' + 1 : ℕ) : ℝ) * (p : ℝ)))
          * signalE p (fun θ => rnE p (fun x₀ z₀ => sqNorm (part2V1 n' p k lam x₀ z₀ θ))) :=
    mul_le_mul hcoeff_ge hEV1_ge (sq_nonneg _) (by positivity)
  have hfinal : (586 : ℝ) ≤ expectedRisk (n' + 1) p lam k :=
    le_trans hnum (le_trans hprod_le hrisk_ge)
  have heq_risk : expectedRisk (delta * p) p lam k = expectedRisk (n' + 1) p lam k :=
    congrArg (fun m => expectedRisk m p lam k) hn_eq
  rwa [heq_risk]

/-! ## Section 6: Part 3 — Constructive Net, Sphere Certificate, and Full-Sample Risk Upper Bound -/

/-! ### Section 6a: Full-Sample Equivalence, Convex Sphere Certificate, Constructive Nets, and
Good-Event Bound -/

/-- For `k = n`, the infinite-ensemble full subagging estimator equals the full-data base learner.
-/
lemma fullEnsemble_self {n p : ℕ} (lam : ℝ) (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) :
    fullEnsemble lam n X y = baseLearner Finset.univ lam X y := by
  unfold fullEnsemble
  have hps : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    ext I
    simp only [Finset.mem_powersetCard, Finset.mem_singleton, Finset.subset_univ, true_and]
    constructor
    · intro hcard
      exact Finset.eq_univ_of_card I (by simpa using hcard)
    · rintro rfl; simp
  rw [hps, Finset.sum_singleton, Nat.choose_self]
  simp

/-- **Convex Directional-Derivative Sphere Certificate**:
    if the gradient of `mEstObj Finset.univ` points strictly outward at every point of the sphere
    `{θ + R • u : ‖u‖₂ = 1}`, then `‖baseLearner Finset.univ - θ‖₂² ≤ R²`. -/
lemma sqNorm_baseLearner_sub_le_of_sphere {n p : ℕ} {lam R : ℝ} (hlam : 0 < lam) (hR : 0 < R)
    (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (θ : Fin p → ℝ)
    (hsphere : ∀ u : Fin p → ℝ, sqNorm u = 1 →
      0 < dot (mEstGrad Finset.univ lam X y (θ + R • u)) (R • u)) :
    sqNorm (baseLearner Finset.univ lam X y - θ) ≤ R ^ 2 := by
  by_contra hlt
  push Not at hlt
  let b : Fin p → ℝ := baseLearner Finset.univ lam X y
  let d : Fin p → ℝ := b - θ
  let r : ℝ := Real.sqrt (sqNorm d)
  have hr_gt : R < r := by
    have h1 := Real.sqrt_lt_sqrt (sq_nonneg R) hlt
    rwa [Real.sqrt_sq (le_of_lt hR)] at h1
  have hr_pos : 0 < r := lt_trans hR hr_gt
  let u : Fin p → ℝ := r⁻¹ • d
  have hu_norm : sqNorm u = 1 := by
    dsimp [u]; rw [sqNorm_smul, inv_pow]
    have hsq : r ^ 2 = sqNorm d := Real.sq_sqrt (sqNorm_nonneg d)
    rw [hsq]; exact inv_mul_cancel₀ (by linarith [sq_nonneg R])
  have hb_eq : b = θ + r • u := by
    ext j; change b j = θ j + r * (r⁻¹ * (b j - θ j))
    field_simp [hr_pos.ne']; ring
  let w : Fin p → ℝ := θ + R • u
  have hbw : b - w = (r - R) • u := by
    ext j; rw [hb_eq]; change (θ j + r * u j) - (θ j + R * u j) = (r - R) * u j; ring
  have hgrad_b : mEstGrad Finset.univ lam X y b = 0 := baseLearner_grad_eq_zero Finset.univ hlam X y
  -- Compute `dot (grad b - grad w) (b - w) < 0` from outward sphere derivative
  have hneg : dot (mEstGrad Finset.univ lam X y b - mEstGrad Finset.univ lam X y w) (b - w) < 0 :=
    by
    have hdot_eq : dot (mEstGrad Finset.univ lam X y b - mEstGrad Finset.univ lam X y w) (b - w)
        = -(r - R) * dot (mEstGrad Finset.univ lam X y w) u := by
      rw [hgrad_b, zero_sub, hbw]; unfold dot; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hdot_eq]
    have hpos_u : 0 < dot (mEstGrad Finset.univ lam X y w) u := by
      have h1 := hsphere u hu_norm
      rw [dot_smul_right] at h1
      exact pos_of_mul_pos_right h1 (le_of_lt hR)
    have : 0 < (r - R) * dot (mEstGrad Finset.univ lam X y w) u := mul_pos (by linarith) hpos_u
    linarith
  -- Compute `0 ≤ dot (grad b - grad w) (b - w)` from monotonicity of `huberDeriv` + ridge term
  have hnn : 0 ≤ dot (mEstGrad Finset.univ lam X y b - mEstGrad Finset.univ lam X y w) (b - w) := by
    have hexp : dot (mEstGrad Finset.univ lam X y b - mEstGrad Finset.univ lam X y w) (b - w)
        = (∑ i : Fin n, (huberDeriv (y i - dot (X i) w) - huberDeriv (y i - dot (X i) b))
            * ((y i - dot (X i) w) - (y i - dot (X i) b)))
          + lam * sqNorm (b - w) := by
      have h1 : ∀ j : Fin p,
          ((-(∑ i : Fin n, huberDeriv (y i - dot (X i) b) * X i j) + lam * b j)
            - (-(∑ i : Fin n, huberDeriv (y i - dot (X i) w) * X i j) + lam * w j)) * (b j - w j)
          = (∑ i : Fin n,
            (huberDeriv (y i - dot (X i) w) - huberDeriv (y i - dot (X i) b)) *
            (X i j * (b j - w j)))
            + lam * (b j - w j) ^ 2 := by
        intro j
        have hsub : ∀ i : Fin n,
            (huberDeriv (y i - dot (X i) w) - huberDeriv (y i - dot (X i) b)) *
              (X i j * (b j - w j))
            = (huberDeriv (y i - dot (X i) w) * X i j - huberDeriv (y i - dot (X i) b) * X i j) *
              (b j - w j) := by
          intro i; ring
        simp_rw [hsub, ← Finset.sum_mul, Finset.sum_sub_distrib]
        ring
      have hrew : dot (mEstGrad Finset.univ lam X y b - mEstGrad Finset.univ lam X y w) (b - w)
          = ∑ j : Fin p,
            ((∑ i : Fin n, (huberDeriv (y i - dot (X i) w) - huberDeriv (y i - dot (X i) b))
              * (X i j * (b j - w j))) + lam * (b j - w j) ^ 2) := by
        unfold dot; refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Pi.sub_apply, mEstGrad]; exact h1 j
      rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      have hdot : ∑ j : Fin p, X i j * (b j - w j) = dot (X i) b - dot (X i) w := by
        unfold dot; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hdot]; ring
    rw [hexp]
    refine add_nonneg (Finset.sum_nonneg fun i _ =>
      ?_) (mul_nonneg (le_of_lt hlam) (sqNorm_nonneg _))
    rcases le_total (y i - dot (X i) b) (y i - dot (X i) w) with hle | hle
    · exact mul_nonneg (sub_nonneg.mpr (monotone_huberDeriv hle)) (sub_nonneg.mpr hle)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (monotone_huberDeriv hle))
        (sub_nonpos.mpr hle)
  linarith

/-- Stars-and-bars encoding of a `p`-tuple `a : Fin p → ℕ` with `∑ j, a j ≤ K * p`
    as a `p`-element subset of `Fin ((K + 1) * p)`. -/
def starsBars {p K : ℕ} (a : Fin p → ℕ) (ha : ∑ j : Fin p, a j ≤ K * p) :
    Finset (Fin ((K + 1) * p)) :=
  Finset.univ.image fun i : Fin p =>
    ⟨i.val + ∑ j ∈ Finset.univ.filter (fun j : Fin p => j.val ≤ i.val), a j, by
      have hsub : ∑ j ∈ Finset.univ.filter (fun j : Fin p => j.val ≤ i.val), a j ≤ ∑ j : Fin p,
        a j :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      have hi : i.val < p := i.isLt
      have : (K + 1) * p = K * p + p := by ring
      omega⟩

lemma starsBars_card {p K : ℕ} (a : Fin p → ℕ) (ha : ∑ j : Fin p, a j ≤ K * p) :
    (starsBars a ha).card = p := by
  unfold starsBars
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j hij
    have hv : i.val + ∑ l ∈ Finset.univ.filter (fun l : Fin p => l.val ≤ i.val), a l
        = j.val + ∑ l ∈ Finset.univ.filter (fun l : Fin p => l.val ≤ j.val), a l :=
      congrArg Fin.val hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hsub : ∑ l ∈ Finset.univ.filter (fun l : Fin p => l.val ≤ i.val), a l
          ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin p => l.val ≤ j.val), a l :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢;
            omega) (fun _ _ _ => Nat.zero_le _)
      omega
    · have hsub : ∑ l ∈ Finset.univ.filter (fun l : Fin p => l.val ≤ j.val), a l
          ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin p => l.val ≤ i.val), a l :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢;
            omega) (fun _ _ _ => Nat.zero_le _)
      omega

lemma starsBars_injective {p K : ℕ} {a b : Fin p → ℕ}
    (ha : ∑ j : Fin p, a j ≤ K * p) (hb : ∑ j : Fin p, b j ≤ K * p)
    (heq : starsBars a ha = starsBars b hb) : a = b := by
  -- Define strictly increasing functions `fa, fb : Fin p → ℕ` with the same image
  let fa : Fin p → ℕ :=
    fun i => i.val + ∑ j ∈ Finset.univ.filter (fun j : Fin p => j.val ≤ i.val), a j
  let fb : Fin p → ℕ :=
    fun i => i.val + ∑ j ∈ Finset.univ.filter (fun j : Fin p => j.val ≤ i.val), b j
  have hfa_mono : StrictMono fa := by
    intro i j hij
    have hsub : ∑ l ∈ Finset.univ.filter (fun l : Fin p => l.val ≤ i.val), a l
        ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin p => l.val ≤ j.val), a l :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢;
          omega) (fun _ _ _ => Nat.zero_le _)
    have : i.val < j.val := hij
    dsimp [fa]; omega
  have hfb_mono : StrictMono fb := by
    intro i j hij
    have hsub : ∑ l ∈ Finset.univ.filter (fun l : Fin p => l.val ≤ i.val), b l
        ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin p => l.val ≤ j.val), b l :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢;
          omega) (fun _ _ _ => Nat.zero_le _)
    have : i.val < j.val := hij
    dsimp [fb]; omega
  have himg : ∀ i : Fin p, ∃ j : Fin p, fa i = fb j := by
    intro i
    have hmem : (⟨fa i, by
        have hsub : ∑ j ∈ Finset.univ.filter (fun j : Fin p => j.val ≤ i.val), a j ≤ ∑ j : Fin p,
          a j :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        have hi := i.isLt
        have hmul : (K + 1) * p = K * p + p := by ring
        dsimp [fa]; omega⟩ : Fin ((K + 1) * p)) ∈ starsBars b hb := by
      rw [← heq]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    exact ⟨j, (congrArg Fin.val hj).symm⟩
  have himg' : ∀ j : Fin p, ∃ i : Fin p, fb j = fa i := by
    intro j
    have hmem : (⟨fb j, by
        have hsub : ∑ l ∈ Finset.univ.filter (fun l : Fin p => l.val ≤ j.val), b l ≤ ∑ l : Fin p,
          b l :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        have hj := j.isLt
        have hmul : (K + 1) * p = K * p + p := by ring
        dsimp [fb]; omega⟩ : Fin ((K + 1) * p)) ∈ starsBars a ha := by
      rw [heq]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    exact ⟨i, (congrArg Fin.val hi).symm⟩
  -- Two strictly increasing functions `Fin p → ℕ` with the same range must agree at every `i`
  have hfeq : ∀ (k : ℕ) (hk : k < p), fa ⟨k, hk⟩ = fb ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      obtain ⟨j, hj⟩ := himg ⟨k, hk⟩
      obtain ⟨i, hi⟩ := himg' ⟨k, hk⟩
      have hjk : k ≤ j.val := by
        by_contra hlt; push Not at hlt
        have hprev : fa j = fb j := ih j.val hlt j.isLt
        have hlt_val : fa j < fa ⟨k, hk⟩ := hfa_mono (show j < ⟨k, hk⟩ from hlt)
        omega
      have hik : k ≤ i.val := by
        by_contra hlt; push Not at hlt
        have hprev : fa i = fb i := ih i.val hlt i.isLt
        have hlt_val : fb i < fb ⟨k, hk⟩ := hfb_mono (show i < ⟨k, hk⟩ from hlt)
        omega
      have hle1 : fb ⟨k, hk⟩ ≤ fa ⟨k, hk⟩ := by
        rw [hj]; exact hfb_mono.monotone (show (⟨k, hk⟩ : Fin p) ≤ j from hjk)
      have hle2 : fa ⟨k, hk⟩ ≤ fb ⟨k, hk⟩ := by
        rw [hi]; exact hfa_mono.monotone (show (⟨k, hk⟩ : Fin p) ≤ i from hik)
      omega
  -- Recover `a = b` from equal prefix sums
  have hpref : ∀ i : Fin p,
      ∑ l ∈ Finset.univ.filter (fun l : Fin p => l.val ≤ i.val), a l
        = ∑ l ∈ Finset.univ.filter (fun l : Fin p => l.val ≤ i.val), b l := by
    intro i; have := hfeq i.val i.isLt; dsimp [fa, fb] at this; omega
  ext i
  cases h : i.val with
  | zero =>
    have hf : Finset.univ.filter (fun l : Fin p => l.val ≤ i.val) = {i} := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hle => Fin.ext (by omega), fun hl => by rw [hl]⟩
    have hp := hpref i; rw [hf, Finset.sum_singleton, Finset.sum_singleton] at hp; exact hp
  | succ m =>
    let ip : Fin p := ⟨m, by omega⟩
    have hf : Finset.univ.filter (fun l : Fin p => l.val ≤ i.val)
        = insert i (Finset.univ.filter (fun l : Fin p => l.val ≤ ip.val)) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, ip]
      constructor
      · intro hle
        by_cases hli : l.val = m + 1
        · left; exact Fin.ext (by omega)
        · right; omega
      · rintro (rfl | hle) <;> omega
    have hnot : i ∉ Finset.univ.filter (fun l : Fin p => l.val ≤ ip.val) := by
      simp [ip]; omega
    have hpi := hpref i
    have hpip := hpref ip
    rw [hf, Finset.sum_insert hnot, Finset.sum_insert hnot] at hpi
    omega

/-- Binomial upper bound `(Nat.choose N p : ℝ) ≤ ((N : ℝ) ^ p) / (p.factorial : ℝ)`. -/
lemma choose_le_pow_div_factorial (N p : ℕ) :
    (Nat.choose N p : ℝ) ≤ (N : ℝ) ^ p / (p.factorial : ℝ) := by
  have hfact_pos : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
  rw [le_div_iff₀ hfact_pos]
  have hnat : Nat.choose N p * p.factorial ≤ N ^ p := by
    have hdesc : Nat.descFactorial N p = p.factorial * Nat.choose N p :=
      Nat.descFactorial_eq_factorial_mul_choose N p
    have hle : ∀ m : ℕ, Nat.descFactorial N m ≤ N ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Nat.descFactorial_succ, pow_succ']
        exact Nat.mul_le_mul (Nat.sub_le N k) ih
    rw [mul_comm]; exact le_trans (le_of_eq hdesc.symm) (hle p)
  exact_mod_cast hnat

/-- Constructive finite code set of lattice points `{(s, a) : ∑ a_j ≤ K * p}`. -/
def latticeCodes (p K : ℕ) : Finset ((Fin p → Bool) × (Fin p → Fin (K * p + 1))) :=
  Finset.univ.filter fun c => ∑ j : Fin p, (c.2 j).val ≤ K * p

lemma card_latticeCodes_le (p K : ℕ) :
    ((latticeCodes p K).card : ℝ) ≤ (6 * ((K + 1 : ℕ) : ℝ)) ^ p := by
  let tgt :=
    (Finset.univ :
    Finset (Fin p → Bool)) ×ˢ ((Finset.univ : Finset (Fin ((K + 1) * p))).powersetCard p)
  have hcard_nat : (latticeCodes p K).card ≤ tgt.card := by
    refine Finset.card_le_card_of_injOn
      (fun c =>
        (c.1, if h : ∑ j : Fin p,
        (c.2 j).val ≤ K * p then starsBars (fun j => (c.2 j).val) h else ∅)) ?_ ?_
    · intro c hc
      have hle : ∑ j : Fin p, (c.2 j).val ≤ K * p := (Finset.mem_filter.mp hc).2
      dsimp only
      rw [dite_eq_left hle]
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, starsBars_card _ hle⟩⟩
    · intro c₁ hc₁ c₂ hc₂ heq
      have h1 : ∑ j : Fin p, (c₁.2 j).val ≤ K * p := (Finset.mem_filter.mp hc₁).2
      have h2 : ∑ j : Fin p, (c₂.2 j).val ≤ K * p := (Finset.mem_filter.mp hc₂).2
      simp only [dite_eq_left h1, dite_eq_left h2, Prod.mk.injEq] at heq
      have ha_eq := starsBars_injective h1 h2 heq.2
      exact Prod.ext heq.1 (funext fun j => Fin.ext (congrFun ha_eq j))
  have htgt : tgt.card = 2 ^ p * Nat.choose ((K + 1) * p) p := by
    dsimp [tgt]; rw [Finset.card_product]; simp
  have hreal : ((latticeCodes p K).card : ℝ) ≤ (2 : ℝ) ^ p * (Nat.choose ((K + 1) * p) p : ℝ) := by
    have : (latticeCodes p K).card ≤ 2 ^ p * Nat.choose ((K + 1) * p) p := by rwa [← htgt]
    exact_mod_cast this
  have hch := choose_le_pow_div_factorial ((K + 1) * p) p
  have hexp_p : ((p : ℝ) ^ p) / (p.factorial : ℝ) ≤ (expR 1) ^ p := by
    have h1 := pow_div_factorial_le_expR (Nat.cast_nonneg p) p
    have h2 : expR (p : ℝ) = (expR 1) ^ p := by
      have := expR_nat_mul p 1; simpa using this
    linarith
  have hch2 : (Nat.choose ((K + 1) * p) p : ℝ) ≤ (((K + 1 : ℕ) : ℝ) * expR 1) ^ p := by
    have hrew : ((((K + 1) * p : ℕ) : ℝ) ^ p) / (p.factorial : ℝ)
        = (((K + 1 : ℕ) : ℝ) ^ p) * (((p : ℝ) ^ p) / (p.factorial : ℝ)) := by
      push_cast; rw [mul_pow]; ring
    have hmul := mul_le_mul_of_nonneg_left hexp_p (pow_nonneg (Nat.cast_nonneg (K + 1)) p)
    rw [← mul_pow] at hmul
    exact le_trans hch (by rwa [hrew])
  have hbound1 : ((latticeCodes p K).card : ℝ) ≤ (2 * ((K + 1 : ℕ) : ℝ) * expR 1) ^ p := by
    have h1 := mul_le_mul_of_nonneg_left hch2 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p)
    rw [← mul_pow] at h1
    have hrew : 2 * (((K + 1 : ℕ) : ℝ) * expR 1) = 2 * ((K + 1 : ℕ) : ℝ) * expR 1 := by ring
    rw [hrew] at h1
    exact le_trans hreal h1
  have hbound2 : (2 * ((K + 1 : ℕ) : ℝ) * expR 1) ^ p ≤ (6 * ((K + 1 : ℕ) : ℝ)) ^ p := by
    refine pow_le_pow_left₀ (mul_nonneg (by positivity) (le_of_lt (expR_pos 1))) ?_ p
    have h3 := expR_one_le
    nlinarith [Nat.cast_nonneg (α := ℝ) (K + 1)]
  exact le_trans hbound1 hbound2

/-- Map a lattice code `(s, a)` to its vector in `ℝ^p` of coordinates `± a_j / (K * √p)`. -/
def codeToVec (p K : ℕ) (c : (Fin p → Bool) × (Fin p → Fin (K * p + 1))) : Fin p → ℝ :=
  fun j => (if c.1 j then ((c.2 j).val : ℝ) else -((c.2 j).val : ℝ)) / ((K : ℝ) * Real.sqrt (p : ℝ))

/-- Normalize a lattice code vector onto the unit sphere `S^{p-1}` (for nonzero `codeToVec`). -/
def codeToUnitVec (p K : ℕ) (c : (Fin p → Bool) × (Fin p → Fin (K * p + 1))) : Fin p → ℝ :=
  (Real.sqrt (sqNorm (codeToVec p K c)))⁻¹ • codeToVec p K c

/-- Covering property of `latticeCodes p K`: for any unit `x`, there is a code `c ∈ latticeCodes p
K`
    with `sqNorm (codeToVec p K c) ≤ 1` and `sqNorm (x - codeToVec p K c) ≤ (1 / K)^2`. -/
lemma exists_latticeCode_approx {p K : ℕ} (hp : 1 ≤ p) (hK : 1 ≤ K) {x : Fin p →
  ℝ} (hx : sqNorm x = 1) :
    ∃ c ∈ latticeCodes p K,
      sqNorm (codeToVec p K c) ≤ 1 ∧ sqNorm (x - codeToVec p K c) ≤ (1 / (K : ℝ)) ^ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  let S : ℝ := (K : ℝ) * Real.sqrt (p : ℝ)
  have hS_pos : 0 < S := mul_pos hK_pos hrt_pos
  have hl1 : ∑ j : Fin p, |S * x j| ≤ (K : ℝ) * (p : ℝ) := by
    have hcs := sq_sum_fin_le (fun j : Fin p => |S * x j|)
    have hsq : ∑ j : Fin p, |S * x j| ^ 2 = S ^ 2 := by
      simp_rw [sq_abs, mul_pow, ← Finset.mul_sum]; change S ^ 2 * sqNorm x = S ^ 2; rw [hx, mul_one]
    rw [hsq] at hcs
    have hKp : (p : ℝ) * S ^ 2 = ((K : ℝ) * (p : ℝ)) ^ 2 := by
      dsimp [S]; rw [mul_pow, Real.sq_sqrt (le_of_lt hp_pos)]; ring
    rw [hKp] at hcs
    have hrt := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _), Real.sqrt_sq (by
      positivity)] at hrt
    exact hrt
  let aNat : Fin p → ℕ := fun j => Nat.floor |S * x j|
  have ha_le : ∀ j : Fin p, (aNat j : ℝ) ≤ |S * x j| := fun j => Nat.floor_le (abs_nonneg _)
  have ha_sum : ∑ j : Fin p, aNat j ≤ K * p := by
    have hreal : ((∑ j : Fin p, aNat j : ℕ) : ℝ) ≤ ((K * p : ℕ) : ℝ) := by
      push_cast
      exact le_trans (Finset.sum_le_sum fun j _ => ha_le j) hl1
    exact_mod_cast hreal
  have ha_lt : ∀ j : Fin p, aNat j < K * p + 1 := fun j => by
    have h1 : aNat j ≤ ∑ l : Fin p, aNat l :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  let c : (Fin p → Bool) × (Fin p → Fin (K * p + 1)) :=
    (fun j => decide (0 ≤ x j), fun j => ⟨aNat j, ha_lt j⟩)
  have hc_mem : c ∈ latticeCodes p K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_sum⟩
  refine ⟨c, hc_mem, ?_, ?_⟩
  · -- `sqNorm (codeToVec p K c) ≤ sqNorm x = 1`
    rw [← hx]; unfold sqNorm
    refine Finset.sum_le_sum fun j _ => ?_
    have habs_v : |codeToVec p K c j| ≤ |x j| := by
      unfold codeToVec; dsimp [c]
      rw [abs_div, abs_of_pos hS_pos]
      have hnum : |if decide (0 ≤ x j) = true then (aNat j : ℝ) else -(aNat j : ℝ)| =
        (aNat j : ℝ) := by
        split_ifs
        · exact abs_of_nonneg (Nat.cast_nonneg (aNat j))
        · rw [abs_neg]; exact abs_of_nonneg (Nat.cast_nonneg (aNat j))
      rw [hnum, div_le_iff₀ hS_pos]
      have h1 := ha_le j
      rw [abs_mul, abs_of_pos hS_pos] at h1; linarith
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs_v 2
    simpa [sq_abs] using hsq
  · -- `sqNorm (x - codeToVec p K c) ≤ (1 / K)^2`
    have hcoord : ∀ j : Fin p, |x j - codeToVec p K c j| ≤ 1 / S := by
      intro j
      unfold codeToVec; dsimp [c]
      have h1 : |S * x j| - (aNat j : ℝ) ≤ 1 := by
        have hlt := Nat.lt_floor_add_one |S * x j|
        dsimp [aNat]; linarith
      have hdiff : |S * x j - (if decide (0 ≤ x j) = true then (aNat j : ℝ) else -(aNat j : ℝ))| ≤
        1 := by
        by_cases hxj : 0 ≤ x j
        · simp only [decide_eq_true_eq, ite_eq_left hxj]
          have hSx : 0 ≤ S * x j := mul_nonneg (le_of_lt hS_pos) hxj
          have hle := ha_le j; rw [abs_of_nonneg hSx] at hle h1
          rw [abs_of_nonneg (by linarith)]; linarith
        · push Not at hxj
          simp only [decide_eq_true_eq, ite_eq_right (not_le.mpr hxj)]
          have hSx : S * x j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hS_pos) (le_of_lt hxj)
          have hle := ha_le j; rw [abs_of_nonpos hSx] at hle h1
          rw [sub_neg_eq_add, abs_of_nonpos (by linarith)]; linarith
      have hdiv : x j - (if decide (0 ≤ x j) = true then (aNat j : ℝ) else -(aNat j : ℝ)) / S
          = (S * x j - (if decide (0 ≤ x j) = true then (aNat j : ℝ) else -(aNat j : ℝ))) / S := by
        field_simp [hS_pos.ne']
      change |x j - (if decide (0 ≤ x j) = true then (aNat j : ℝ) else -(aNat j : ℝ)) / S| ≤ 1 / S
      rw [hdiv, abs_div, abs_of_pos hS_pos]
      exact div_le_div_of_nonneg_right hdiff (le_of_lt hS_pos)
    unfold sqNorm; simp only [Pi.sub_apply]
    have hsum : ∑ j : Fin p, (x j - codeToVec p K c j) ^ 2 ≤ ∑ _j : Fin p, (1 / S) ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
      simpa [sq_abs] using hsq
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have heq : (p : ℝ) * (1 / S) ^ 2 = (1 / (K : ℝ)) ^ 2 := by
      dsimp [S]; rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (le_of_lt hp_pos)]
      field_simp [hp_pos.ne', hK_pos.ne']
    linarith

/-- Covering net `part3Net1 p` (`K = 2`, filtered to `sqNorm ≤ 1`) for operator-norm control. -/
def part3Net1 (p : ℕ) : Finset (Fin p → ℝ) :=
  ((latticeCodes p 2).filter fun c => sqNorm (codeToVec p 2 c) ≤ 1).image (codeToVec p 2)

/-- Unit-sphere covering net `part3Net2 p` (`K = 256`, covering radius `≤ 1/128`) for Huber drift
control. -/
def part3Net2 (p : ℕ) : Finset (Fin p → ℝ) :=
  ((latticeCodes p 256).filter fun c => sqNorm (codeToVec p 256 c) ≠ 0).image (codeToUnitVec p 256)

lemma card_part3Net1_le (p : ℕ) : ((part3Net1 p).card : ℝ) ≤ (18 : ℝ) ^ p := by
  have h1 : (part3Net1 p).card ≤
    ((latticeCodes p 2).filter fun c => sqNorm (codeToVec p 2 c) ≤ 1).card :=
    Finset.card_image_le
  have h2 : ((latticeCodes p 2).filter fun c => sqNorm (codeToVec p 2 c) ≤ 1).card ≤
    (latticeCodes p 2).card :=
    Finset.card_filter_le _ _
  have h3 : ((part3Net1 p).card : ℝ) ≤ ((latticeCodes p 2).card : ℝ) := by
    exact_mod_cast le_trans h1 h2
  have h4 := card_latticeCodes_le p 2
  norm_num at h4
  exact le_trans h3 h4

lemma mem_part3Net1_sqNorm_le {p : ℕ} {v : Fin p → ℝ} (hv : v ∈ part3Net1 p) : sqNorm v ≤ 1 := by
  rcases Finset.mem_image.mp hv with ⟨c, hc, rfl⟩
  exact (Finset.mem_filter.mp hc).2

lemma card_part3Net2_le (p : ℕ) : ((part3Net2 p).card : ℝ) ≤ (1542 : ℝ) ^ p := by
  have h1 : (part3Net2 p).card ≤
    ((latticeCodes p 256).filter fun c => sqNorm (codeToVec p 256 c) ≠ 0).card :=
    Finset.card_image_le
  have h2 : ((latticeCodes p 256).filter fun c => sqNorm (codeToVec p 256 c) ≠ 0).card ≤
    (latticeCodes p 256).card :=
    Finset.card_filter_le _ _
  have h3 : ((part3Net2 p).card : ℝ) ≤ ((latticeCodes p 256).card : ℝ) := by
    exact_mod_cast le_trans h1 h2
  have h4 := card_latticeCodes_le p 256
  norm_num at h4
  exact le_trans h3 h4

lemma mem_part3Net2_sqNorm {p : ℕ} {u₀ : Fin p → ℝ} (hu : u₀ ∈ part3Net2 p) : sqNorm u₀ = 1 := by
  rcases Finset.mem_image.mp hu with ⟨c, hc, rfl⟩
  have hne : sqNorm (codeToVec p 256 c) ≠ 0 := (Finset.mem_filter.mp hc).2
  unfold codeToUnitVec
  rw [sqNorm_smul, inv_pow, Real.sq_sqrt (sqNorm_nonneg _)]
  exact inv_mul_cancel₀ hne

lemma exists_part3Net2_approx {p : ℕ} (hp : 1 ≤ p) {u : Fin p → ℝ} (hu : sqNorm u = 1) :
    ∃ u₀ ∈ part3Net2 p, sqNorm (u - u₀) ≤ (1 / 128 : ℝ) ^ 2 := by
  obtain ⟨c, hc_mem, hv_le1, hdiff⟩ := exists_latticeCode_approx hp (K := 256) (by omega) hu
  let v := codeToVec p 256 c
  have hdiff_rt : Real.sqrt (sqNorm (u - v)) ≤ 1 / 256 := by
    push_cast at hdiff
    have h1 := Real.sqrt_le_sqrt hdiff
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 256)] at h1
  have hv_rt_ge : 255 / 256 ≤ Real.sqrt (sqNorm v) := by
    -- Triangle inequality: `1 = ‖u‖ ≤ ‖v‖ + ‖u - v‖`
    have htri : Real.sqrt (sqNorm u) ≤ Real.sqrt (sqNorm v) + Real.sqrt (sqNorm (u - v)) := by
      have hsq : sqNorm u ≤ (Real.sqrt (sqNorm v) + Real.sqrt (sqNorm (u - v))) ^ 2 := by
        have hdecomp : u = v + (u - v) := by ext j; simp
        have hdot := le_trans (le_abs_self _) (abs_dot_le_sqrt_mul_sqrt v (u - v))
        calc
          sqNorm u = sqNorm (v + (u - v)) := by rw [← hdecomp]
          _ = sqNorm v + 2 * dot v (u - v) + sqNorm (u - v) := sqNorm_add v (u - v)
          _ ≤ sqNorm v + 2 * (Real.sqrt (sqNorm v) * Real.sqrt (sqNorm (u - v))) +
            sqNorm (u - v) := by linarith
          _ = (Real.sqrt (sqNorm v) + Real.sqrt (sqNorm (u - v))) ^ 2 := by
                rw [add_sq, Real.sq_sqrt (sqNorm_nonneg v), Real.sq_sqrt (sqNorm_nonneg (u - v))];
                  ring
      have h1 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at h1
    rw [hu, Real.sqrt_one] at htri; linarith
  have hv_ne : sqNorm v ≠ 0 := by
    intro h0; rw [h0, Real.sqrt_zero] at hv_rt_ge; linarith
  have hv_rt_pos : 0 < Real.sqrt (sqNorm v) := by linarith
  have hv_rt_le1 : Real.sqrt (sqNorm v) ≤ 1 := by
    have h1 := Real.sqrt_le_sqrt hv_le1; rwa [Real.sqrt_one] at h1
  let u₀ := codeToUnitVec p 256 c
  have hu₀_mem : u₀ ∈ part3Net2 p :=
    Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hc_mem, hv_ne⟩, rfl⟩
  -- `‖v - u₀‖ = 1 - ‖v‖ ≤ 1/256`, so `‖u - u₀‖ ≤ ‖u - v‖ + ‖v - u₀‖ ≤ 1/128`
  have hvu₀ : Real.sqrt (sqNorm (v - u₀)) ≤ 1 / 256 := by
    have hvec : v - u₀ = (1 - (Real.sqrt (sqNorm v))⁻¹) • v := by
      ext j; change v j - (Real.sqrt (sqNorm v))⁻¹ * v j = (1 - (Real.sqrt (sqNorm v))⁻¹) * v j;
        ring
    rw [hvec, sqNorm_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    have habs : |1 - (Real.sqrt (sqNorm v))⁻¹| * Real.sqrt (sqNorm v) = 1 - Real.sqrt (sqNorm v) :=
      by
      have hle : 1 ≤ (Real.sqrt (sqNorm v))⁻¹ := by
        rw [one_le_inv₀ hv_rt_pos]; exact hv_rt_le1
      rw [abs_of_nonpos (by linarith)]
      have : - (1 - (Real.sqrt (sqNorm v))⁻¹) * Real.sqrt (sqNorm v)
          = (Real.sqrt (sqNorm v))⁻¹ * Real.sqrt (sqNorm v) - Real.sqrt (sqNorm v) := by ring
      rw [this, inv_mul_cancel₀ hv_rt_pos.ne']
    rw [habs]; linarith
  have htri2 : Real.sqrt (sqNorm (u - u₀)) ≤
    Real.sqrt (sqNorm (u - v)) + Real.sqrt (sqNorm (v - u₀)) := by
    have hsq : sqNorm (u - u₀) ≤ (Real.sqrt (sqNorm (u - v)) + Real.sqrt (sqNorm (v - u₀))) ^ 2 :=
      by
      have hdecomp : u - u₀ = (u - v) + (v - u₀) := by ext j; simp
      have hdot := le_trans (le_abs_self _) (abs_dot_le_sqrt_mul_sqrt (u - v) (v - u₀))
      calc
        sqNorm (u - u₀) = sqNorm ((u - v) + (v - u₀)) := by rw [← hdecomp]
        _ = sqNorm (u - v) + 2 * dot (u - v) (v - u₀) + sqNorm (v - u₀) := sqNorm_add _ _
        _ ≤ sqNorm (u - v) + 2 * (Real.sqrt (sqNorm (u - v)) * Real.sqrt (sqNorm (v - u₀))) +
          sqNorm (v - u₀) := by linarith
        _ = (Real.sqrt (sqNorm (u - v)) + Real.sqrt (sqNorm (v - u₀))) ^ 2 := by
              rw [add_sq, Real.sq_sqrt (sqNorm_nonneg _), Real.sq_sqrt (sqNorm_nonneg _)]; ring
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at h1
  refine ⟨u₀, hu₀_mem, ?_⟩
  have hle_rt : Real.sqrt (sqNorm (u - u₀)) ≤ 1 / 128 := by linarith
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle_rt 2
  rwa [Real.sq_sqrt (sqNorm_nonneg _)] at hsq

/-- Four continuous Chernoff bad-event test functions `T₁, T₂, T₃, T₄ ∈ [0, 1]` for Part 3 (`n =
delta * p`). -/
def part3T1 (p : ℕ) (X : Fin (delta * p) → Fin p → ℝ) : ℝ :=
  min 1 (∑ v ∈ part3Net1 p,
    expR ((1 / 4) * (p : ℝ) * (∑ i : Fin (delta * p), (dot (X i) v) ^ 2) - ((delta * p : ℕ) : ℝ)))

/-- Auxiliary definition `part3T2`. -/
def part3T2 (p : ℕ) (X : Fin (delta * p) → Fin p → ℝ) (z : Fin (delta * p) → ℝ) : ℝ :=
  min 1 (∑ u₀ ∈ part3Net2 p,
    expR ((1 / 8) * ((63 / 200 - 1 / 16) * ((delta * p : ℕ) : ℝ)
      - ∑ i : Fin (delta * p), inlierBump (z i) * phi1 (5 * Real.sqrt (p : ℝ) * dot (X i) u₀))))

/-- Auxiliary definition `part3T3`. -/
def part3T3 (p : ℕ) (X : Fin (delta * p) → Fin p → ℝ) (z : Fin (delta * p) → ℝ) : ℝ :=
  min 1 (expR ((1 / (4 * (delta : ℝ)))
    * sqNorm (fun j : Fin p => ∑ i : Fin (delta * p), huberDeriv (z i) * X i j) - (p : ℝ)))

/-- Auxiliary definition `part3T4`. -/
def part3T4 (p : ℕ) (θ : Fin p → ℝ) : ℝ :=
  min 1 (expR ((1 / (4 * rhoVal ^ 2)) * sqNorm θ - (p : ℝ)))

/-- Operator-norm bound from `part3T1 p X < 1`: for every `v : Fin p → ℝ`,
    `∑ i, (dot (X i) v)^2 ≤ 16 * delta * sqNorm v`. -/
lemma opNorm_le_of_part3T1_lt_one {p : ℕ} (hp : 1 ≤ p) {X : Fin (delta * p) → Fin p → ℝ}
    (hT1 : part3T1 p X < 1) (v : Fin p → ℝ) :
    ∑ i : Fin (delta * p), (dot (X i) v) ^ 2 ≤ 16 * (delta : ℝ) * sqNorm v := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  -- First extract `∑ i, (dot (X i) w)^2 ≤ 4 * delta` for every `w ∈ part3Net1 p`
  have hnet_bd : ∀ w ∈ part3Net1 p, ∑ i : Fin (delta * p), (dot (X i) w) ^ 2 ≤ 4 * (delta : ℝ) := by
    intro w hw
    have hsum_lt : ∑ u ∈ part3Net1 p,
        expR ((1 / 4) * (p : ℝ) * (∑ i : Fin (delta * p), (dot (X i) u) ^ 2) -
          ((delta * p : ℕ) : ℝ)) < 1 := by
      unfold part3T1 at hT1
      by_contra hge; push Not at hge
      rw [min_eq_left hge] at hT1; exact lt_irrefl _ hT1
    have hterm_lt :
      expR ((1 / 4) * (p : ℝ) * (∑ i : Fin (delta * p), (dot (X i) w) ^ 2) -
      ((delta * p : ℕ) : ℝ)) < 1 := by
      have hle := Finset.single_le_sum
        (f := fun u =>
          expR ((1 / 4) * (p : ℝ) * (∑ i : Fin (delta * p), (dot (X i) u) ^ 2) -
          ((delta * p : ℕ) : ℝ)))
        (fun _ _ => le_of_lt (expR_pos _)) hw
      linarith
    have hexp_le : (1 / 4) * (p : ℝ) * (∑ i : Fin (delta * p), (dot (X i) w) ^ 2) -
      ((delta * p : ℕ) : ℝ) ≤ 0 := by
      by_contra hgt; push Not at hgt
      have h1 : (1 : ℝ) ≤
        expR ((1 / 4) * (p : ℝ) * (∑ i : Fin (delta * p), (dot (X i) w) ^ 2) -
        ((delta * p : ℕ) : ℝ)) :=
        calc (1 : ℝ) = expR 0 := expR_zero.symm
          _ ≤ expR _ := monotone_expR (le_of_lt hgt)
      linarith
    have hnp : ((delta * p : ℕ) : ℝ) = (delta : ℝ) * (p : ℝ) := by push_cast; rfl
    rw [hnp] at hexp_le
    nlinarith
  -- Compactness of unit sphere `S` ⇒ `u ↦ ∑ i, (dot (X i) u)^2` attains maximum on `S`
  let S : Set (Fin p → ℝ) := {u | sqNorm u = 1}
  have hS_compact : IsCompact S := by
    have hbox : IsCompact (Set.pi Set.univ fun _ : Fin p => Set.Icc (-1 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    refine IsCompact.of_isClosed_subset hbox (isClosed_singleton.preimage continuous_sqNorm) fun u
      hu => ?_
    intro j _
    have hj : (u j) ^ 2 ≤ 1 := by
      have := Finset.single_le_sum (fun l _ => sq_nonneg (u l)) (Finset.mem_univ j)
      change (u j) ^ 2 ≤ sqNorm u at this; rw [hu] at this; exact this
    have habs : |u j| ≤ 1 := by rw [← sq_abs] at hj; nlinarith [abs_nonneg (u j)]
    exact abs_le.mp habs
  have hS_ne : S.Nonempty := by
    refine ⟨Pi.single ⟨0, by omega⟩ 1, ?_⟩
    change sqNorm (Pi.single ⟨0, by omega⟩ (1 : ℝ)) = 1
    unfold sqNorm
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin p) (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  have hf_cont : Continuous (fun u : Fin p → ℝ => ∑ i : Fin (delta * p), (dot (X i) u) ^ 2) :=
    continuous_finsetSum _ fun i _ =>
      (continuous_dot.comp (continuous_const.prodMk continuous_id)).pow 2
  obtain ⟨uStar, huStar_mem, huStar_max⟩ := hS_compact.exists_isMaxOn hS_ne hf_cont.continuousOn
  -- Net-doubling bound: `√(f uStar) ≤ 2 * √(4 * delta) = 4 * √delta`
  have hdz : ∀ x : Fin p → ℝ, dot x 0 = 0 := fun x => by unfold dot; simp
  let M : ℝ := Real.sqrt (∑ i : Fin (delta * p), (dot (X i) uStar) ^ 2)
  have hM_le : M ≤ 4 * Real.sqrt (delta : ℝ) := by
    obtain ⟨c, hc_mem, hv_le1, hdiff⟩ := exists_latticeCode_approx hp (K := 2) (by omega) huStar_mem
    let w := codeToVec p 2 c
    have hw_mem : w ∈ part3Net1 p :=
      Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hc_mem, hv_le1⟩, rfl⟩
    have hXw : Real.sqrt (∑ i : Fin (delta * p), (dot (X i) w) ^ 2) ≤ 2 * Real.sqrt (delta : ℝ) :=
      by
      have h1 := Real.sqrt_le_sqrt (hnet_bd w hw_mem)
      have h4 : Real.sqrt (4 * (delta : ℝ)) = 2 * Real.sqrt (delta : ℝ) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by
          norm_num)]
      linarith
    -- Scale invariance on `uStar - w`: `∑ i, (dot (X i) (uStar - w))^2 ≤ M^2 * sqNorm (uStar - w)`
    have hXdiff : Real.sqrt (∑ i : Fin (delta * p), (dot (X i) (uStar - w)) ^ 2) ≤ (1 / 2) * M := by
      by_cases h0 : sqNorm (uStar - w) = 0
      · have heq0 := (sqNorm_eq_zero_iff (uStar - w)).mp h0
        rw [heq0]
        simp only [hdz, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, Real.sqrt_zero]
        exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
      · have hpos : 0 < sqNorm (uStar - w) := lt_of_le_of_ne (sqNorm_nonneg _) (Ne.symm h0)
        let z : Fin p → ℝ := (Real.sqrt (sqNorm (uStar - w)))⁻¹ • (uStar - w)
        have hz_mem : z ∈ S := by
          change sqNorm z = 1; dsimp [z]
          rw [sqNorm_smul, inv_pow, Real.sq_sqrt (le_of_lt hpos)]; exact inv_mul_cancel₀ hpos.ne'
        have hz_le : ∑ i : Fin (delta * p), (dot (X i) z) ^ 2 ≤ M ^ 2 := by
          rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          exact huStar_max hz_mem
        have hscale : ∑ i : Fin (delta * p), (dot (X i) (uStar - w)) ^ 2
            = sqNorm (uStar - w) * ∑ i : Fin (delta * p), (dot (X i) z) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [z]; rw [dot_smul_right, mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hpos)]
          field_simp [hpos.ne']
        have hsq : ∑ i : Fin (delta * p), (dot (X i) (uStar - w)) ^ 2 ≤ ((1 / 2) * M) ^ 2 := by
          rw [hscale, mul_pow]
          push_cast at hdiff
          exact mul_le_mul hdiff hz_le
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
        have h1 := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))] at h1
    -- Triangle inequality in `ℝ^n`: `M = ‖X uStar‖ ≤ ‖X w‖ + ‖X (uStar - w)‖`
    have htri : M ≤ Real.sqrt (∑ i : Fin (delta * p), (dot (X i) w) ^ 2)
        + Real.sqrt (∑ i : Fin (delta * p), (dot (X i) (uStar - w)) ^ 2) := by
      let a : Fin (delta * p) → ℝ := fun i => dot (X i) w
      let b : Fin (delta * p) → ℝ := fun i => dot (X i) (uStar - w)
      have hab : (fun i => dot (X i) uStar) = a + b := by
        ext i; dsimp [a, b]; rw [dot_sub_right]; ring
      have hsq : sqNorm (a + b) ≤ (Real.sqrt (sqNorm a) + Real.sqrt (sqNorm b)) ^ 2 := by
        have hdot := le_trans (le_abs_self _) (abs_dot_le_sqrt_mul_sqrt a b)
        calc
          sqNorm (a + b) = sqNorm a + 2 * dot a b + sqNorm b := sqNorm_add a b
          _ ≤ sqNorm a + 2 * (Real.sqrt (sqNorm a) * Real.sqrt (sqNorm b)) + sqNorm b := by linarith
          _ = (Real.sqrt (sqNorm a) + Real.sqrt (sqNorm b)) ^ 2 := by
                rw [add_sq, Real.sq_sqrt (sqNorm_nonneg a), Real.sq_sqrt (sqNorm_nonneg b)]; ring
      have h1 := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), ← hab] at h1
      simpa [M, sqNorm, a, b] using h1
    linarith
  have hM2_le : ∑ i : Fin (delta * p), (dot (X i) uStar) ^ 2 ≤ 16 * (delta : ℝ) := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hM_le 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg delta)] at hsq
    linarith
  -- Scale from unit sphere `S` to arbitrary `v : Fin p → ℝ`
  by_cases hv0 : sqNorm v = 0
  · rw [(sqNorm_eq_zero_iff v).mp hv0]; simp [hdz, sqNorm]
  · have hv_pos : 0 < sqNorm v := lt_of_le_of_ne (sqNorm_nonneg v) (Ne.symm hv0)
    let u : Fin p → ℝ := (Real.sqrt (sqNorm v))⁻¹ • v
    have hu_mem : u ∈ S := by
      change sqNorm u = 1; dsimp [u]
      rw [sqNorm_smul, inv_pow, Real.sq_sqrt (le_of_lt hv_pos)]; exact inv_mul_cancel₀ hv_pos.ne'
    have hscale : ∑ i : Fin (delta * p), (dot (X i) v) ^ 2
        = sqNorm v * ∑ i : Fin (delta * p), (dot (X i) u) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [u]; rw [dot_smul_right, mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hv_pos)]
      field_simp [hv_pos.ne']
    rw [hscale]
    have hu_le : ∑ i : Fin (delta * p), (dot (X i) u) ^ 2 ≤ 16 * (delta : ℝ) :=
      le_trans (huStar_max hu_mem) hM2_le
    have := mul_le_mul_of_nonneg_left hu_le (le_of_lt hv_pos)
    linarith


end SolveAll.SubaggingOptimalSubsampleSize
end

end

end Papers.subagging_optimal_k
