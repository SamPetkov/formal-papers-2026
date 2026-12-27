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

public import Papers.subagging_optimal_k.Part12

/-!
# Underparameterized Optimal Subsample Sizes in Infinite-Ensemble M-Estimator Subagging (Part 13)

Part 13 of 14 of the Lean 4 formalization of Hexagon `2612.01042v1`.
-/

namespace Papers.subagging_optimal_k

@[expose] public section

noncomputable section
open Filter Topology BigOperators Matrix
namespace SolveAll.SubaggingOptimalSubsampleSize

/-- **Deterministic Good-Event Sphere Bound**: if `T₁ < 1 ∧ T₂ < 1 ∧ T₃ < 1 ∧ T₄ < 1`, then
    `(1/p) * ‖baseLearner Finset.univ (regSeq p) - θ‖₂² ≤ 25`! -/
lemma part3_risk_le_25_of_good_event {p : ℕ} (hp : 1 ≤ p)
    {X : Fin (delta * p) → Fin p → ℝ} {θ : Fin p → ℝ} {z : Fin (delta * p) → ℝ}
    (hT1 : part3T1 p X < 1) (hT2 : part3T2 p X z < 1)
    (hT3 : part3T3 p X z < 1) (hT4 : part3T4 p θ < 1) :
    (p : ℝ)⁻¹ * sqNorm (baseLearner Finset.univ (regSeq p) X (responseVec X θ z) - θ) ≤ 25 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hR_pos : 0 < 5 * Real.sqrt (p : ℝ) := by positivity
  -- Extract the 3 deterministic inequalities from `hT2, hT3, hT4`
  have hdrift_net : ∀ u₀ ∈ part3Net2 p,
      1616 * (p : ℝ) ≤ ∑ i : Fin (delta * p),
        inlierBump (z i) * phi1 (5 * Real.sqrt (p : ℝ) * dot (X i) u₀) := by
    intro u₀ hu₀
    have hsum_lt : ∑ u ∈ part3Net2 p, expR ((1 / 8) * ((63 / 200 - 1 / 16) * ((delta * p : ℕ) : ℝ)
        - ∑ i : Fin (delta * p),
          inlierBump (z i) * phi1 (5 * Real.sqrt (p : ℝ) * dot (X i) u))) < 1 := by
      unfold part3T2 at hT2
      by_contra hge; push Not at hge; rw [min_eq_left hge] at hT2; exact lt_irrefl _ hT2
    have hterm_lt : expR ((1 / 8) * ((63 / 200 - 1 / 16) * ((delta * p : ℕ) : ℝ)
        - ∑ i : Fin (delta * p),
          inlierBump (z i) * phi1 (5 * Real.sqrt (p : ℝ) * dot (X i) u₀))) < 1 :=
      lt_of_le_of_lt (Finset.single_le_sum
        (f := fun u => expR ((1 / 8) * ((63 / 200 - 1 / 16) * ((delta * p : ℕ) : ℝ)
          - ∑ i : Fin (delta * p), inlierBump (z i) * phi1 (5 * Real.sqrt (p : ℝ) * dot (X i) u))))
        (fun _ _ => le_of_lt (expR_pos _)) hu₀) hsum_lt
    have hexp_le : (1 / 8) * ((63 / 200 - 1 / 16) * ((delta * p : ℕ) : ℝ)
        - ∑ i : Fin (delta * p),
          inlierBump (z i) * phi1 (5 * Real.sqrt (p : ℝ) * dot (X i) u₀)) ≤ 0 := by
      by_contra hgt; push Not at hgt
      have h1 : (1 : ℝ) ≤ expR ((1 / 8) * ((63 / 200 - 1 / 16) * ((delta * p : ℕ) : ℝ)
          - ∑ i : Fin (delta * p),
            inlierBump (z i) * phi1 (5 * Real.sqrt (p : ℝ) * dot (X i) u₀))) :=
        calc (1 : ℝ) = expR 0 := expR_zero.symm
          _ ≤ expR _ := monotone_expR (le_of_lt hgt)
      linarith
    have hnp : ((delta * p : ℕ) : ℝ) = 6400 * (p : ℝ) := by dsimp [delta]; push_cast; ring
    rw [hnp] at hexp_le; linarith
  have hnoise_bd : sqNorm (fun j : Fin p => ∑ i : Fin (delta * p), huberDeriv (z i) * X i j) ≤
    25600 * (p : ℝ) := by
    unfold part3T3 at hT3
    have hlt : expR ((1 / (4 * (delta : ℝ)))
        * sqNorm (fun j : Fin p => ∑ i : Fin (delta * p), huberDeriv (z i) * X i j) - (p : ℝ)) <
          1 := by
      by_contra hge; push Not at hge; rw [min_eq_left hge] at hT3; exact lt_irrefl _ hT3
    have hexp_le : (1 / (4 * (delta : ℝ)))
        * sqNorm (fun j : Fin p => ∑ i : Fin (delta * p), huberDeriv (z i) * X i j) - (p : ℝ) ≤
          0 := by
      by_contra hgt; push Not at hgt
      have h1 : (1 : ℝ) ≤ expR ((1 / (4 * (delta : ℝ)))
          * sqNorm (fun j : Fin p => ∑ i : Fin (delta * p), huberDeriv (z i) * X i j) - (p : ℝ)) :=
        calc (1 : ℝ) = expR 0 := expR_zero.symm
          _ ≤ expR _ := monotone_expR (le_of_lt hgt)
      linarith
    have hd : (delta : ℝ) = 6400 := by norm_num [delta]
    rw [hd] at hexp_le; linarith
  have htheta_bd : sqNorm θ ≤ 40000 * (p : ℝ) := by
    unfold part3T4 at hT4
    have hlt : expR ((1 / (4 * rhoVal ^ 2)) * sqNorm θ - (p : ℝ)) < 1 := by
      by_contra hge; push Not at hge; rw [min_eq_left hge] at hT4; exact lt_irrefl _ hT4
    have hexp_le : (1 / (4 * rhoVal ^ 2)) * sqNorm θ - (p : ℝ) ≤ 0 := by
      by_contra hgt; push Not at hgt
      have h1 : (1 : ℝ) ≤ expR ((1 / (4 * rhoVal ^ 2)) * sqNorm θ - (p : ℝ)) :=
        calc (1 : ℝ) = expR 0 := expR_zero.symm
          _ ≤ expR _ := monotone_expR (le_of_lt hgt)
      linarith
    have hrho : rhoVal = 100 := rfl
    rw [hrho] at hexp_le; linarith
  -- Apply `sqNorm_baseLearner_sub_le_of_sphere` with `R = 5 * √p`!
  have hsq_le : sqNorm (baseLearner Finset.univ (regSeq p) X (responseVec X θ z) - θ) ≤
    (5 * Real.sqrt (p : ℝ)) ^ 2 := by
    refine sqNorm_baseLearner_sub_le_of_sphere (regSeq_pos (by
      omega)) hR_pos X (responseVec X θ z) θ ?_
    intro u hu
    let R : ℝ := 5 * Real.sqrt (p : ℝ)
    -- Expand `dot (mEstGrad ... (θ + R • u)) (R • u)` into drift + noise + penalty
    have hexp : dot (mEstGrad Finset.univ (regSeq p) X (responseVec X θ z) (θ + R • u)) (R • u)
        = (∑ i : Fin (delta * p),
          (huberDeriv (R * dot (X i) u - z i) - huberDeriv (-z i)) * (R * dot (X i) u))
          - R * dot (fun j : Fin p => ∑ i : Fin (delta * p), huberDeriv (z i) * X i j) u
          + regSeq p * R * dot θ u + regSeq p * R ^ 2 := by
      have h1 : dot (mEstGrad Finset.univ (regSeq p) X (responseVec X θ z) (θ + R • u)) (R • u)
          = -(∑ i : Fin (delta * p),
            huberDeriv (responseVec X θ z i - dot (X i) (θ + R • u)) * (R * dot (X i) u))
            + regSeq p * dot (θ + R • u) (R • u) := by
        unfold dot mEstGrad
        have hterm : ∀ j : Fin p,
            (-(∑ i : Fin (delta * p),
              huberDeriv (responseVec X θ z i - dot (X i) (θ + R • u)) * X i j)
              + regSeq p * (θ + R • u) j) * (R • u) j
            = -(∑ i : Fin (delta * p),
              huberDeriv (responseVec X θ z i - dot (X i) (θ + R • u)) * (X i j * (R * u j)))
              + regSeq p * ((θ + R • u) j * (R • u) j) := by
          intro j
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [add_mul, neg_mul, Finset.sum_mul]
          congr 1
          · congr 1; refine Finset.sum_congr rfl fun i _ => by ring
          · ring
        rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib, Finset.sum_neg_distrib,
          ← Finset.mul_sum, Finset.sum_comm]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum]; congr 1
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      have hneg_loss :
        -(∑ i : Fin (delta * p),
        huberDeriv (responseVec X θ z i - dot (X i) (θ + R • u)) * (R * dot (X i) u))
          = ∑ i : Fin (delta * p), huberDeriv (R * dot (X i) u - z i) * (R * dot (X i) u) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hres : responseVec X θ z i - dot (X i) (θ + R • u) = -(R * dot (X i) u - z i) := by
          unfold responseVec; rw [dot_add_right, dot_smul_right]; ring
        rw [hres, huberDeriv_neg]; ring
      have hsplit : ∑ i : Fin (delta * p), huberDeriv (R * dot (X i) u - z i) * (R * dot (X i) u)
          = (∑ i : Fin (delta * p),
            (huberDeriv (R * dot (X i) u - z i) - huberDeriv (-z i)) * (R * dot (X i) u))
            - R * dot (fun j : Fin p => ∑ i : Fin (delta * p), huberDeriv (z i) * X i j) u := by
        have hnoise : R * dot (fun j : Fin p => ∑ i : Fin (delta * p), huberDeriv (z i) * X i j) u
            = -(∑ i : Fin (delta * p), huberDeriv (-z i) * (R * dot (X i) u)) := by
          unfold dot; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          have h1' : ∑ j : Fin p, R * ((∑ i : Fin (delta * p), huberDeriv (z i) * X i j) * u j)
              = ∑ j : Fin p, ∑ i : Fin (delta * p), huberDeriv (z i) * (R * (X i j * u j)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          rw [h1', Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [huberDeriv_neg, ← Finset.mul_sum, ← Finset.mul_sum]; ring
        rw [hnoise, sub_neg_eq_add, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hpen : regSeq p * dot (θ + R • u) (R • u) = regSeq p * R * dot θ u + regSeq p * R ^ 2 :=
        by
        rw [dot_add_left, dot_smul_right, dot_smul_left, dot_smul_right, ← sqNorm_eq_dot, hu]; ring
      rw [h1, hneg_loss, hsplit, hpen]; ring
    rw [hexp]
    -- 1. Drift ≥ `1116 * p`
    have hdrift_ge : 1116 * (p : ℝ)
        ≤ ∑ i : Fin (delta * p),
          (huberDeriv (R * dot (X i) u - z i) - huberDeriv (-z i)) * (R * dot (X i) u) := by
      have hge_bump : ∑ i : Fin (delta * p), inlierBump (z i) * phi1 (R * dot (X i) u)
          ≤ ∑ i : Fin (delta * p),
            (huberDeriv (R * dot (X i) u - z i) - huberDeriv (-z i)) * (R * dot (X i) u) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hmono_nn : 0 ≤
          (huberDeriv (R * dot (X i) u - z i) - huberDeriv (-z i)) * (R * dot (X i) u) := by
          rcases le_total 0 (R * dot (X i) u) with h0 | h0
          · exact mul_nonneg (sub_nonneg.mpr (monotone_huberDeriv (by linarith))) h0
          · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (monotone_huberDeriv (by
              linarith))) h0
        by_cases hz : |z i| ≤ 1 / 2
        · have hphi := huberDeriv_diff_mul_ge_phi1 (a := R * dot (X i) u) hz
          have hb1 := inlierBump_le_one (z i)
          have h1 := mul_le_mul_of_nonneg_right hb1 (phi1_nonneg (R * dot (X i) u))
          linarith
        · push Not at hz
          rw [inlierBump_eq_zero_of_gt hz, zero_mul]; exact hmono_nn
      obtain ⟨u₀, hu₀_mem, hdiff_u⟩ := exists_part3Net2_approx hp hu
      have hpert : ∑ i : Fin (delta * p), inlierBump (z i) * phi1 (R * dot (X i) u₀)
          - ∑ i : Fin (delta * p), inlierBump (z i) * phi1 (R * dot (X i) u) ≤ 500 * (p : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        have hstep1 : ∑ i : Fin (delta * p), (inlierBump (z i) * phi1 (R * dot (X i) u₀)
              - inlierBump (z i) * phi1 (R * dot (X i) u))
            ≤ (R / 2) * ∑ i : Fin (delta * p), |dot (X i) (u - u₀)| := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 : inlierBump (z i) * phi1 (R * dot (X i) u₀) -
            inlierBump (z i) * phi1 (R * dot (X i) u)
              ≤ inlierBump (z i) * |phi1 (R * dot (X i) u₀) - phi1 (R * dot (X i) u)| := by
            have := le_abs_self (phi1 (R * dot (X i) u₀) - phi1 (R * dot (X i) u))
            have hmul := mul_le_mul_of_nonneg_left this (inlierBump_nonneg (z i))
            linarith
          have h2 := mul_le_mul_of_nonneg_right (inlierBump_le_one (z i))
            (abs_nonneg (phi1 (R * dot (X i) u₀) - phi1 (R * dot (X i) u)))
          have h3 := abs_phi1_sub_le (R * dot (X i) u₀) (R * dot (X i) u)
          have h4 : |R * dot (X i) u₀ - R * dot (X i) u| = R * |dot (X i) (u - u₀)| := by
            have heq : R * dot (X i) u₀ - R * dot (X i) u = -(R * dot (X i) (u - u₀)) := by
              rw [dot_sub_right]; ring
            rw [heq, abs_neg, abs_mul, abs_of_pos hR_pos]
          rw [h4] at h3; linarith
        have hcs : (∑ i : Fin (delta * p), |dot (X i) (u - u₀)|) ^ 2
            ≤ ((delta * p : ℕ) : ℝ) * ∑ i : Fin (delta * p), (dot (X i) (u - u₀)) ^ 2 := by
          have := sq_sum_fin_le (fun i : Fin (delta * p) => |dot (X i) (u - u₀)|)
          simpa [sq_abs] using this
        have hop := opNorm_le_of_part3T1_lt_one hp hT1 (u - u₀)
        have hsq_bound : (∑ i : Fin (delta * p), |dot (X i) (u - u₀)|) ^ 2 ≤
          (200 * Real.sqrt (p : ℝ)) ^ 2 := by
          have hd : (delta : ℝ) = 6400 := by norm_num [delta]
          have hnp : ((delta * p : ℕ) : ℝ) = 6400 * (p : ℝ) := by dsimp [delta]; push_cast; ring
          have h1 : 16 * (delta : ℝ) * sqNorm (u - u₀) ≤ 25 / 4 := by
            rw [hd]; have := mul_le_mul_of_nonneg_left hdiff_u (by norm_num : (0 : ℝ) ≤ 16 * 6400)
            norm_num at this ⊢; linarith
          have h2 : ((delta * p : ℕ) : ℝ) * ∑ i : Fin (delta * p),
            (dot (X i) (u - u₀)) ^ 2 ≤ 40000 * (p : ℝ) := by
            rw [hnp]
            have := mul_le_mul_of_nonneg_left (le_trans hop h1) (by positivity : 0 ≤ 6400 * (p : ℝ))
            linarith
          have h3 : (200 * Real.sqrt (p : ℝ)) ^ 2 = 40000 * (p : ℝ) := by
            rw [mul_pow, Real.sq_sqrt (le_of_lt hp_pos)]; ring
          linarith
        have hsum_le : ∑ i : Fin (delta * p), |dot (X i) (u - u₀)| ≤ 200 * Real.sqrt (p : ℝ) := by
          have hrt := Real.sqrt_le_sqrt hsq_bound
          rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _), Real.sqrt_sq (by
            positivity)] at hrt
        have hprod : (R / 2) * ∑ i : Fin (delta * p), |dot (X i) (u - u₀)| ≤ 500 * (p : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ R / 2)
          have h2 : (R / 2) * (200 * Real.sqrt (p : ℝ)) = 500 * (p : ℝ) := by
            dsimp [R]; have hsq := Real.mul_self_sqrt (le_of_lt hp_pos)
            calc
              5 * Real.sqrt (p : ℝ) / 2 * (200 * Real.sqrt (p : ℝ))
                  = 500 * (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) := by ring
              _ = 500 * (p : ℝ) := by rw [hsq]
          linarith
        linarith
      have hd0 := hdrift_net u₀ hu₀_mem
      linarith
    -- 2. Noise term `≤ 800 * p`
    have hnoise_le : R * dot (fun j : Fin p => ∑ i : Fin (delta * p), huberDeriv (z i) * X i j) u ≤
      800 * (p : ℝ) := by
      have hcs := le_trans (le_abs_self _)
        (abs_dot_le_sqrt_mul_sqrt (fun j : Fin p =>
          ∑ i : Fin (delta * p), huberDeriv (z i) * X i j) u)
      rw [hu, Real.sqrt_one, mul_one] at hcs
      have hrt :
        Real.sqrt (sqNorm (fun j : Fin p => ∑ i : Fin (delta * p), huberDeriv (z i) * X i j))
          ≤ 160 * Real.sqrt (p : ℝ) := by
        have h1 := Real.sqrt_le_sqrt hnoise_bd
        have h2 : Real.sqrt (25600 * (p : ℝ)) = 160 * Real.sqrt (p : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), show (25600 : ℝ) = 160 ^ 2 by norm_num, Real.sqrt_sq (by
            norm_num)]
        linarith
      have hmul := mul_le_mul_of_nonneg_left (le_trans hcs hrt) (le_of_lt hR_pos)
      have hR160 : R * (160 * Real.sqrt (p : ℝ)) = 800 * (p : ℝ) := by
        dsimp [R]; have hsq := Real.mul_self_sqrt (le_of_lt hp_pos)
        calc
          5 * Real.sqrt (p : ℝ) * (160 * Real.sqrt (p : ℝ)) =
            800 * (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) := by ring
          _ = 800 * (p : ℝ) := by rw [hsq]
      linarith
    -- 3. Penalty cross term `≥ -p` and ridge term `≥ 0`
    have hpen_ge : -(p : ℝ) ≤ regSeq p * R * dot θ u := by
      have hcs := abs_dot_le_sqrt_mul_sqrt θ u
      rw [hu, Real.sqrt_one, mul_one] at hcs
      have hrt : Real.sqrt (sqNorm θ) ≤ 200 * Real.sqrt (p : ℝ) := by
        have h1 := Real.sqrt_le_sqrt htheta_bd
        have h2 : Real.sqrt (40000 * (p : ℝ)) = 200 * Real.sqrt (p : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), show (40000 : ℝ) = 200 ^ 2 by norm_num, Real.sqrt_sq (by
            norm_num)]
        linarith
      have hdot_ge : -(200 * Real.sqrt (p : ℝ)) ≤ dot θ u := by
        have := (abs_le.mp (le_trans hcs hrt)).1; linarith
      have hlam_pos : 0 < regSeq p := regSeq_pos (by omega)
      have hmul :=
        mul_le_mul_of_nonneg_left hdot_ge (mul_nonneg (le_of_lt hlam_pos) (le_of_lt hR_pos))
      have hval : regSeq p * R * (-(200 * Real.sqrt (p : ℝ))) = -(1000 * lam0) := by
        unfold regSeq; dsimp [R]
        have hsq := Real.mul_self_sqrt (le_of_lt hp_pos)
        have : lam0 / (p : ℝ) * (5 * Real.sqrt (p : ℝ)) * -(200 * Real.sqrt (p : ℝ))
            = -(1000 * lam0 * ((Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) / (p : ℝ))) := by ring
        rw [this, hsq, div_self hp_pos.ne', mul_one]
      have hsmall : -(p : ℝ) ≤ -(1000 * lam0) := by
        have h1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        have hlam0 : lam0 = 1 / 10 ^ 14 := rfl
        rw [hlam0]; linarith
      linarith
    have hridge_nn : 0 ≤ regSeq p * R ^ 2 :=
      mul_nonneg (le_of_lt (regSeq_pos (by omega))) (sq_nonneg R)
    linarith
  have hR2 : (5 * Real.sqrt (p : ℝ)) ^ 2 = 25 * (p : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hp_pos)]; ring
  rw [hR2] at hsq_le
  have hmul := mul_le_mul_of_nonneg_left hsq_le (inv_nonneg.mpr (le_of_lt hp_pos))
  have hcancel : (p : ℝ)⁻¹ * (25 * (p : ℝ)) = 25 := by field_simp [hp_pos.ne']
  linarith

/-- Pointwise risk decomposition into good event (`≤ 25`) plus 4 continuous Chernoff bad events. -/
lemma part3_risk_decomp {p : ℕ} (hp : 1 ≤ p)
    (X : Fin (delta * p) → Fin p → ℝ) (θ : Fin p → ℝ) (z : Fin (delta * p) → ℝ) :
    let R := (p : ℝ)⁻¹ * sqNorm (baseLearner Finset.univ (regSeq p) X (responseVec X θ z) - θ)
    R ≤ 25 + R * (part3T1 p X + part3T2 p X z + part3T3 p X z + part3T4 p θ) := by
  intro R
  have hR_nn : 0 ≤ R := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) (sqNorm_nonneg _)
  have hT1_nn : 0 ≤ part3T1 p X :=
    le_min zero_le_one (Finset.sum_nonneg fun _ _ => le_of_lt (expR_pos _))
  have hT2_nn : 0 ≤ part3T2 p X z :=
    le_min zero_le_one (Finset.sum_nonneg fun _ _ => le_of_lt (expR_pos _))
  have hT3_nn : 0 ≤ part3T3 p X z := le_min zero_le_one (le_of_lt (expR_pos _))
  have hT4_nn : 0 ≤ part3T4 p θ := le_min zero_le_one (le_of_lt (expR_pos _))
  by_cases hgood : part3T1 p X < 1 ∧ part3T2 p X z < 1 ∧ part3T3 p X z < 1 ∧ part3T4 p θ < 1
  · have h25 := part3_risk_le_25_of_good_event hp hgood.1 hgood.2.1 hgood.2.2.1 hgood.2.2.2
    have hprod : 0 ≤ R * (part3T1 p X + part3T2 p X z + part3T3 p X z + part3T4 p θ) := by
      exact mul_nonneg hR_nn (by linarith)
    linarith
  · have hsum_ge : 1 ≤ part3T1 p X + part3T2 p X z + part3T3 p X z + part3T4 p θ := by
      by_cases h1 : part3T1 p X < 1
      · by_cases h2 : part3T2 p X z < 1
        · by_cases h3 : part3T3 p X z < 1
          · have h4 : 1 ≤ part3T4 p θ := by
              by_contra hlt; push Not at hlt; exact hgood ⟨h1, h2, h3, hlt⟩
            linarith
          · push Not at h3; linarith
        · push Not at h2; linarith
      · push Not at h1; linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_ge hR_nn
    linarith

/-! ### Section 6b: Truncation-Factorization Chernoff Bounds, 4th-Moment Bound, and
`expectedRisk_le_part3` -/

lemma expR_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    expR (∑ i ∈ s, f i) = ∏ i ∈ s, expR (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expR_zero]
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.prod_insert has, expR_add, ih]

lemma min_one_sum_le_sum_min_one {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    min 1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, min 1 (f i) := by
  by_cases h : ∃ i ∈ s, 1 ≤ f i
  · rcases h with ⟨i₀, hi₀, h1⟩
    have hmin_eq : min 1 (f i₀) = 1 := min_eq_left h1
    have hle : 1 ≤ ∑ i ∈ s, min 1 (f i) :=
      calc
        (1 : ℝ) = min 1 (f i₀) := hmin_eq.symm
        _ ≤ ∑ i ∈ s, min 1 (f i) :=
              Finset.single_le_sum (f :=
                fun i => min 1 (f i)) (fun i hi => le_min zero_le_one (hf i hi)) hi₀
    exact le_trans (min_le_left _ _) hle
  · push Not at h
    have heq : ∑ i ∈ s, min 1 (f i) = ∑ i ∈ s, f i :=
      Finset.sum_congr rfl fun i hi => min_eq_right (le_of_lt (h i hi))
    rw [heq]
    exact min_le_right _ _

/-- Key truncation-factorization inequality: allows bounding `min 1 (C⁻¹ * ∏ A_i)` by a product of
    bounded continuous factors `min C (A_i)` without ever integrating unbounded exponentials. -/
lemma min_one_mul_prod_le {m : ℕ} {C : ℝ} {A : Fin m → ℝ}
    (hC : 1 ≤ C) (hA : ∀ i, 1 ≤ A i) :
    min 1 (C⁻¹ * ∏ i : Fin m, A i) ≤ C⁻¹ * ∏ i : Fin m, min C (A i) := by
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  by_cases hall : ∀ i : Fin m, A i ≤ C
  · have hprod : ∏ i : Fin m, min C (A i) = ∏ i : Fin m, A i :=
      Finset.prod_congr rfl fun i _ => min_eq_right (hall i)
    rw [hprod]
    exact min_le_right _ _
  · push Not at hall
    rcases hall with ⟨i₀, hi₀⟩
    have hfac_ge1 : ∀ i : Fin m, 1 ≤ min C (A i) := fun i => le_min hC (hA i)
    have hprod_ge : C ≤ ∏ i : Fin m, min C (A i) := by
      have h1 :=
        single_le_finset_prod Finset.univ (fun i => min C (A i)) (fun i _ =>
        hfac_ge1 i) (Finset.mem_univ i₀)
      rwa [min_eq_left (le_of_lt hi₀)] at h1
    have hrhs_ge1 : 1 ≤ C⁻¹ * ∏ i : Fin m, min C (A i) := by
      have h1 := mul_le_mul_of_nonneg_left hprod_ge (inv_nonneg.mpr (le_of_lt hCpos))
      rwa [inv_mul_cancel₀ hCpos.ne'] at h1
    exact le_trans (min_le_left _ _) hrhs_ge1

/-- Truncated Gaussian quadratic MGF bound: `E[min C (exp(c * G^2))] ≤ √2` for `c ≤ 1/4`. -/
lemma g1E_min_exp_mul_sq_le {C c : ℝ} (hC : 0 ≤ C) (hc : c ≤ 1 / 4) :
    g1E (fun g => min C (expR (c * g ^ 2))) ≤ Real.sqrt 2 := by
  have hpg : PolyGrowth1 (fun g : ℝ => min C (expR (c * g ^ 2))) := by
    refine ⟨continuous_const.min
      (continuous_expR.comp (continuous_const.mul (continuous_id.pow 2))),
      C, 0, hC, fun g => ?_⟩
    simp only [pow_zero, mul_one]
    rw [abs_of_nonneg (le_min hC (le_of_lt (expR_pos _)))]
    exact min_le_left _ _
  have h1 := hasImpInt_impInt (impIntegrable_mul_gaussWeight hpg)
  have h2 : HasImpInt (fun x : ℝ => expR (x ^ 2 / 4) * gaussWeight x) (Real.sqrt 2 * gaussNorm) :=
    by
    let s : ℝ := (Real.sqrt 2)⁻¹
    have hrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hs_pos : 0 < s := inv_pos.mpr hrt2
    have hs_sq : s ^ 2 = 1 / 2 := by
      dsimp [s]; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hscale := hasImpInt_mul_const hs_pos (hasImpInt_impInt impIntegrable_gaussWeight)
    have heq : (fun x => s * gaussWeight (s * x)) =
      (fun x => s * (expR (x ^ 2 / 4) * gaussWeight x)) := by
      ext x; unfold gaussWeight; rw [← expR_add]; congr 1; congr 1
      have h1' : (s * x) ^ 2 = (1 / 2) * x ^ 2 := by rw [mul_pow, hs_sq]
      rw [h1']; ring
    rw [heq] at hscale
    have hdiv := hasImpInt_const_mul (Real.sqrt 2) hscale
    have heq2 : (fun x => Real.sqrt 2 * (s * (expR (x ^ 2 / 4) * gaussWeight x)))
        = (fun x => expR (x ^ 2 / 4) * gaussWeight x) := by
      ext x; dsimp [s]; field_simp [hrt2.ne']
    rwa [heq2] at hdiv
  have hle : impInt (fun x => min C (expR (c * x ^ 2)) * gaussWeight x) ≤
    Real.sqrt 2 * gaussNorm := by
    refine hasImpInt_mono h1 h2 fun x => ?_
    refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (gaussWeight_pos x))
    have hle_exp : expR (c * x ^ 2) ≤ expR (x ^ 2 / 4) := by
      refine monotone_expR ?_
      have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
      have hmul := mul_le_mul_of_nonneg_right hc hx2
      linarith
    exact le_trans (min_le_right _ _) hle_exp
  unfold g1E
  have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (le_of_lt gaussNorm_pos))
  have hcancel : gaussNorm⁻¹ * (Real.sqrt 2 * gaussNorm) = Real.sqrt 2 := by
    field_simp [gaussNorm_pos.ne']
  linarith

lemma sqrt_two_div_expR_one_le : Real.sqrt 2 / expR 1 ≤ 5 / 9 := by
  have hrt : Real.sqrt 2 ≤ 3 / 2 := by
    have h1 : (2 : ℝ) ≤ (3 / 2) ^ 2 := by norm_num
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)] at h2
  have he : 27 / 10 ≤ expR 1 := expR_one_ge
  rw [div_le_iff₀ (expR_pos 1)]; linarith

lemma dataE_design_only {n p : ℕ} (f : (Fin n → Fin p → ℝ) → ℝ) :
    dataE n p (fun X _ _ => f X) = designE n p f := by
  unfold dataE signalE gaussStdE noiseE
  simp only [piE_const isLaw1_noise1E, piE_const isLaw1_g1E]

lemma dataE_signal_only {n p : ℕ} (f : (Fin p → ℝ) → ℝ) :
    dataE n p (fun _ θ _ => f θ) = signalE p f := by
  unfold dataE noiseE
  simp only [piE_const isLaw1_noise1E, designE_const]

lemma dataE_noise_only {n p : ℕ} (f : (Fin n → ℝ) → ℝ) :
    dataE n p (fun _ _ z => f z) = noiseE n f := by
  unfold dataE signalE gaussStdE
  simp only [piE_const isLaw1_g1E, designE_const]

lemma dataE_xz_only {n p : ℕ} (f : (Fin n → Fin p → ℝ) → (Fin n → ℝ) → ℝ) :
    dataE n p (fun X _ z => f X z) = xzE n p f := by
  unfold dataE xzE signalE gaussStdE
  simp only [piE_const isLaw1_g1E]

/-- Single-row marginal of `designE`: `E[f(X_i)] = gaussRowE p f`. -/
lemma designE_row {p : ℕ} :
    ∀ {n : ℕ} (i : Fin n) {f : (Fin p → ℝ) → ℝ}, PolyGrowth p f →
      designE n p (fun X => f (X i)) = gaussRowE p f
  | 0, i, _, _ => Fin.elim0 i
  | n + 1, i, f, hf => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [designE, Fin.cons_zero, designE_const]
    · simp only [designE, Fin.cons_succ]
      have hrew : (fun _x : Fin p → ℝ => designE n p (fun X => f (X j))) = fun _ => gaussRowE p f :=
        funext fun _ => designE_row j hf
      rw [hrew, gaussRowE_const]

/-- Row-product factorization of `designE`. -/
lemma designE_prod_rows {p : ℕ} :
    ∀ {n : ℕ} (f : Fin n → (Fin p → ℝ) → ℝ), (∀ i, PolyGrowth p (f i)) →
      designE n p (fun X => ∏ i : Fin n, f i (X i)) = ∏ i : Fin n, gaussRowE p (f i)
  | 0, _, _ => by simp [designE]
  | n + 1, f, hf => by
    simp only [designE]
    have hprod_mg : MatPolyGrowth n p (fun X => ∏ i : Fin n, f i.succ (X i)) := by
      have hC : ∀ i : Fin n, ∃ C m, 0 ≤ C ∧ ∀ x, |f i.succ x| ≤ C * prodPoly m x :=
        fun i => (hf i.succ).2
      choose C m hC0 hbd using hC
      let M : ℕ := Finset.univ.sup m
      refine ⟨continuous_finsetProd _ fun i _ => (hf i.succ).1.comp (continuous_apply i),
        ∏ i : Fin n, C i, M, Finset.prod_nonneg (fun i _ => hC0 i), fun X => ?_⟩
      unfold matProdPoly
      rw [Finset.abs_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_
      have h1 := hbd i (X i)
      have h2 := prodPoly_mono (Finset.le_sup (f := m) (Finset.mem_univ i)) (X i)
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (hC0 i))
    have hinner :
      (fun x : Fin p → ℝ =>
      designE n p (fun X => ∏ i : Fin (n + 1), f i (Fin.cons (α := fun _ => Fin p → ℝ) x X i)))
        = (fun x => (∏ i : Fin n, gaussRowE p (f i.succ)) * f 0 x) := by
      ext x
      have hsplit :
        (fun X : Fin n → Fin p → ℝ =>
        ∏ i : Fin (n + 1), f i (Fin.cons (α := fun _ => Fin p → ℝ) x X i))
          = (fun X => f 0 x * ∏ i : Fin n, f i.succ (X i)) := by
        ext X; rw [Fin.prod_univ_succ]; simp
      rw [hsplit, designE_const_mul (f 0 x) hprod_mg,
        designE_prod_rows (fun i => f i.succ) (fun i => hf i.succ), mul_comm]
    rw [hinner, gaussRowE_const_mul _ (hf 0), Fin.prod_univ_succ]; ring

/-- Column-product factorization of `designE` (proved directly by row induction + `piE_prod`). -/
lemma designE_prod_cols {p : ℕ} :
    ∀ {n : ℕ} (f : Fin p → (Fin n → ℝ) → ℝ), (∀ j, PolyGrowth n (f j)) →
      designE n p (fun X => ∏ j : Fin p, f j (fun i => X i j))
        = ∏ j : Fin p, gaussStdE n (fun u => f j ((Real.sqrt (p : ℝ))⁻¹ • u))
  | 0, f, _ => by
    simp only [designE, gaussStdE, piE]
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1; ext i; exact Fin.elim0 i
  | n + 1, f, hf => by
    simp only [designE]
    set s : ℝ := (Real.sqrt (p : ℝ))⁻¹
    have hinner : ∀ x : Fin p → ℝ,
        designE n p (fun X =>
          ∏ j : Fin p, f j (fun i => Fin.cons (α := fun _ => Fin p → ℝ) x X i j))
          = ∏ j : Fin p, gaussStdE n (fun u => f j (Fin.cons (α := fun _ => ℝ) (x j) (s • u))) := by
      intro x
      have hrew :
        (fun X : Fin n → Fin p → ℝ =>
        ∏ j : Fin p, f j (fun i => Fin.cons (α := fun _ => Fin p → ℝ) x X i j))
          = (fun X =>
            ∏ j : Fin p,
            (fun v : Fin n → ℝ => f j (Fin.cons (α := fun _ => ℝ) (x j) v)) (fun i => X i j)) := by
        ext X; refine Finset.prod_congr rfl fun j _ => ?_
        congr 1; ext i; refine Fin.cases (by simp) (fun k => by simp) i
      rw [hrew]
      exact designE_prod_cols (fun j v => f j (Fin.cons (α := fun _ => ℝ) (x j) v)) (fun j =>
        polyGrowth_cons_slice (hf j) (x j))
    have houter :
      (fun x : Fin p → ℝ =>
      designE n p (fun X => ∏ j : Fin p, f j (fun i => Fin.cons (α := fun _ => Fin p → ℝ) x X i j)))
        = (fun x =>
          ∏ j : Fin p, gaussStdE n (fun u => f j (Fin.cons (α := fun _ => ℝ) (x j) (s • u)))) :=
          funext hinner
    rw [houter]
    unfold gaussRowE gaussStdE
    have hsmul_cons : ∀ (w : ℝ) (u : Fin n → ℝ),
      Fin.cons (α := fun _ => ℝ) (s * w) (s • u) = s • Fin.cons (α := fun _ => ℝ) w u := by
      intro w u; ext i; refine Fin.cases (by simp) (fun k => by simp) i
    have hrew2 :
      (fun w : Fin p → ℝ =>
      ∏ j : Fin p, piE g1E n (fun u => f j (Fin.cons (α := fun _ => ℝ) ((s • w) j) (s • u))))
        = (fun w =>
          ∏ j : Fin p,
          (fun wj : ℝ => piE g1E n (fun u => f j (s • Fin.cons (α := fun _ => ℝ) wj u))) (w j)) :=
          by
      ext w; refine Finset.prod_congr rfl fun j _ => ?_
      congr 1; ext u; simp only [Pi.smul_apply, smul_eq_mul, hsmul_cons]
    rw [hrew2,
      piE_prod isLaw1_g1E _ (fun j =>
      polyGrowth1_piE_cons isLaw1_g1E (polyGrowth_comp_smul s (hf j)))]
    rfl

/-- Row-product factorization of `xzE`. -/
lemma xzE_prod_rows {p : ℕ} {h : (Fin p → ℝ) → ℝ → ℝ} (hh : RNPolyGrowth p h) :
    ∀ n : ℕ, xzE n p (fun X z => ∏ i : Fin n, h (X i) (z i)) = (rnE p h) ^ n
  | 0 => by simp [xzE, noiseE, designE, piE]
  | n + 1 => by
    have hpg : ∀ k : ℕ, XZPolyGrowth k p (fun X z => ∏ i : Fin k, h (X i) (z i)) := by
      intro k
      rcases hh with ⟨hhc, C, m, hC, hbd⟩
      have hc_prod :
        Continuous (fun q : (Fin k → Fin p → ℝ) × (Fin k → ℝ) => ∏ i : Fin k, h (q.1 i) (q.2 i)) :=
        by
        refine continuous_finsetProd _ fun i _ => ?_
        have harg : Continuous (fun q : (Fin k → Fin p → ℝ) × (Fin k → ℝ) => (q.1 i, q.2 i)) :=
          ((continuous_apply i).comp continuous_fst).prodMk
            ((continuous_apply i).comp continuous_snd)
        exact (hhc.comp harg).congr fun _ => rfl
      refine ⟨hc_prod, C ^ k, m, pow_nonneg hC k, fun X z => ?_⟩
      unfold matProdPoly prodPoly
      rw [Finset.abs_prod]
      have hcard : (∏ _i : Fin k, C) = C ^ k := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      calc
        ∏ i : Fin k, |h (X i) (z i)|
            ≤ ∏ i : Fin k, (C * prodPoly m (X i) * (1 + |z i|) ^ m) :=
              Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hbd (X i) (z i))
        _ = (∏ _i : Fin k, C) * (∏ i : Fin k, prodPoly m (X i)) * (∏ i : Fin k, (1 + |z i|) ^ m) :=
          by
              simp_rw [Finset.prod_mul_distrib]
        _ = C ^ k * (∏ i : Fin k, prodPoly m (X i)) * (∏ i : Fin k, (1 + |z i|) ^ m) := by
          rw [hcard]
    rw [xzE_cons (hpg (n + 1))]
    have hinner : (fun (x₀ : Fin p → ℝ) (z₀ : ℝ) =>
          xzE n p (fun X' z' => ∏ i : Fin (n + 1), h (Fin.cons (α := fun _ => Fin p → ℝ) x₀ X' i)
              (Fin.cons (α := fun _ => ℝ) z₀ z' i)))
        = (fun x₀ z₀ => (rnE p h) ^ n * h x₀ z₀) := by
      ext x₀ z₀
      have hsplit : (fun (X' : Fin n → Fin p → ℝ) (z' : Fin n → ℝ) =>
            ∏ i : Fin (n + 1),
              h (Fin.cons (α := fun _ => Fin p → ℝ) x₀ X' i) (Fin.cons (α := fun _ => ℝ) z₀ z' i))
          = (fun X' z' => h x₀ z₀ * ∏ i : Fin n, h (X' i) (z' i)) := by
        ext X' z'; rw [Fin.prod_univ_succ]; simp
      rw [hsplit, xzE_const_mul (h x₀ z₀) (hpg n), xzE_prod_rows hh n, mul_comm]
    rw [hinner, rnE_const_mul _ hh, pow_succ]

/-! #### Four Chernoff Expectation Bounds (`≤ (5 / 9)^p`) -/

lemma dataPolyGrowth_part3T1 (p : ℕ) :
    DataPolyGrowth (delta * p) p (fun X _ _ => part3T1 p X) := by
  have hc :
    Continuous (fun q : (Fin (delta * p) → Fin p → ℝ) × (Fin p → ℝ) × (Fin (delta * p) → ℝ) =>
      part3T1 p q.1) := by
    unfold part3T1
    refine continuous_const.min (continuous_finsetSum _ fun v _ => continuous_expR.comp ?_)
    have hsum :
      Continuous (fun q : (Fin (delta * p) → Fin p → ℝ) × (Fin p → ℝ) × (Fin (delta * p) → ℝ) =>
        ∑ i : Fin (delta * p), (dot (q.1 i) v) ^ 2) := by
      refine continuous_finsetSum _ fun i _ => ?_
      have harg :
        Continuous (fun q : (Fin (delta * p) → Fin p → ℝ) × (Fin p → ℝ) × (Fin (delta * p) → ℝ) =>
        (q.1 i, v)) :=
        ((continuous_apply i).comp continuous_fst).prodMk continuous_const
      have hdot :
        Continuous (fun q : (Fin (delta * p) → Fin p → ℝ) × (Fin p → ℝ) × (Fin (delta * p) → ℝ) =>
        dot (q.1 i) v) := by
        exact (continuous_dot.comp harg).congr fun _ => rfl
      exact hdot.pow 2
    exact (continuous_const.mul hsum).sub continuous_const
  refine ⟨hc, 1, 0, zero_le_one, fun X _ _ => ?_⟩
  simp only [matProdPoly, prodPoly, pow_zero, Finset.prod_const_one, mul_one]
  unfold part3T1
  rw [abs_of_nonneg (le_min zero_le_one (Finset.sum_nonneg fun _ _ => le_of_lt (expR_pos _)))]
  exact min_le_left _ _

lemma dataE_part3T1_le {p : ℕ} (hp : 1 ≤ p) :
    dataE (delta * p) p (fun X _ _ => part3T1 p X) ≤ (5 / 9 : ℝ) ^ p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  set n : ℕ := delta * p
  set C : ℝ := expR (n : ℝ)
  have hC1 : 1 ≤ C := by
    dsimp [C]; rw [← expR_zero]; exact monotone_expR (Nat.cast_nonneg n)
  have hC0 : 0 ≤ C := le_trans zero_le_one hC1
  let U : (Fin n → Fin p → ℝ) → ℝ := fun X =>
    ∑ v ∈ part3Net1 p, C⁻¹ * ∏ i : Fin n, min C (expR ((1 / 4) * (p : ℝ) * (dot (X i) v) ^ 2))
  have hpt : ∀ X : Fin n → Fin p → ℝ, part3T1 p X ≤ U X := by
    intro X
    unfold part3T1
    have h1 := min_one_sum_le_sum_min_one (part3Net1 p)
      (fun v => expR ((1 / 4) * (p : ℝ) * (∑ i : Fin n, (dot (X i) v) ^ 2) - (n : ℝ)))
      (fun _ _ => le_of_lt (expR_pos _))
    refine le_trans h1 (Finset.sum_le_sum fun v _ => ?_)
    have hexp_eq : expR ((1 / 4) * (p : ℝ) * (∑ i : Fin n, (dot (X i) v) ^ 2) - (n : ℝ))
        = C⁻¹ * ∏ i : Fin n, expR ((1 / 4) * (p : ℝ) * (dot (X i) v) ^ 2) := by
      have hsub : (1 / 4) * (p : ℝ) * (∑ i : Fin n, (dot (X i) v) ^ 2) - (n : ℝ)
          = -(n : ℝ) + ∑ i : Fin n, (1 / 4) * (p : ℝ) * (dot (X i) v) ^ 2 := by
        rw [Finset.mul_sum]; ring
      rw [hsub, expR_add, expR_neg, expR_finset_sum]
    rw [hexp_eq]
    refine min_one_mul_prod_le hC1 fun i => ?_
    calc (1 : ℝ) = expR 0 := expR_zero.symm
      _ ≤ expR ((1 / 4) * (p : ℝ) * (dot (X i) v) ^ 2) := monotone_expR (by positivity)
  have hpg_fac : ∀ v : Fin p →
    ℝ, PolyGrowth p (fun x => min C (expR ((1 / 4) * (p : ℝ) * (dot x v) ^ 2))) := by
    intro v
    have harg : Continuous (fun x : Fin p → ℝ => (x, v)) := continuous_id.prodMk continuous_const
    have hdot : Continuous (fun x : Fin p → ℝ => dot x v) := by
      exact (continuous_dot.comp harg).congr fun _ => rfl
    refine ⟨continuous_const.min (continuous_expR.comp (continuous_const.mul (hdot.pow 2))),
      C, 0, hC0, fun x => ?_⟩
    rw [prodPoly_zero, mul_one, abs_of_nonneg (le_min hC0 (le_of_lt (expR_pos _)))]
    exact min_le_left _ _
  have hprod_le_Cn : ∀ (v : Fin p → ℝ) (X : Fin n → Fin p → ℝ),
      (∏ i : Fin n, min C (expR ((1 / 4) * (p : ℝ) * (dot (X i) v) ^ 2))) ≤ C ^ n := fun v X => by
    have h := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin n)))
      (fun _ _ => le_min hC0 (le_of_lt (expR_pos _)))
      (fun i _ => min_le_left C (expR ((1 / 4) * (p : ℝ) * (dot (X i) v) ^ 2)))
    rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  have hmg_term : ∀ v : Fin p → ℝ,
      MatPolyGrowth n p (fun X =>
        C⁻¹ * ∏ i : Fin n, min C (expR ((1 / 4) * (p : ℝ) * (dot (X i) v) ^ 2))) := by
    intro v
    have hcont : Continuous (fun X : Fin n → Fin p → ℝ =>
        C⁻¹ * ∏ i : Fin n, min C (expR ((1 / 4) * (p : ℝ) * (dot (X i) v) ^ 2))) := by
      refine continuous_const.mul (continuous_finsetProd _ fun i _ => ?_)
      have harg : Continuous (fun X : Fin n → Fin p → ℝ => X i) := continuous_apply i
      exact ((hpg_fac v).1.comp harg).congr fun _ => rfl
    refine ⟨hcont, C⁻¹ * C ^ n, 0, by positivity, fun X => ?_⟩
    simp only [matProdPoly, prodPoly_zero, Finset.prod_const_one, mul_one]
    have hnn : 0 ≤ C⁻¹ * ∏ i : Fin n, min C (expR ((1 / 4) * (p : ℝ) * (dot (X i) v) ^ 2)) :=
      mul_nonneg (inv_nonneg.mpr hC0) (Finset.prod_nonneg fun _ _ =>
        le_min hC0 (le_of_lt (expR_pos _)))
    rw [abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (hprod_le_Cn v X) (inv_nonneg.mpr hC0)
  have hmg_U : MatPolyGrowth n p U := by
    have hU_cont : Continuous U := continuous_finsetSum _ fun v _ => (hmg_term v).1
    refine ⟨hU_cont, ((part3Net1 p).card : ℝ) * (C⁻¹ * C ^ n), 0, by positivity, fun X => ?_⟩
    simp only [matProdPoly, prodPoly_zero, Finset.prod_const_one, mul_one]
    have h1 := Finset.abs_sum_le_sum_abs
      (fun v =>
        C⁻¹ * ∏ i : Fin n, min C (expR ((1 / 4) * (p : ℝ) * (dot (X i) v) ^ 2))) (part3Net1 p)
    have h2 : ∑ v ∈ part3Net1 p, |C⁻¹ * ∏ i : Fin n,
      min C (expR ((1 / 4) * (p : ℝ) * (dot (X i) v) ^ 2))|
        ≤ ∑ _v ∈ part3Net1 p, (C⁻¹ * C ^ n) := by
      refine Finset.sum_le_sum fun v _ => ?_
      have hnn : 0 ≤ C⁻¹ * ∏ i : Fin n, min C (expR ((1 / 4) * (p : ℝ) * (dot (X i) v) ^ 2)) :=
        mul_nonneg (inv_nonneg.mpr hC0)
          (Finset.prod_nonneg fun _ _ => le_min hC0 (le_of_lt (expR_pos _)))
      rw [abs_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_left (hprod_le_Cn v X) (inv_nonneg.mpr hC0)
    simp only [Finset.sum_const, nsmul_eq_mul] at h2
    exact le_trans h1 h2
  have hmg_T1 : MatPolyGrowth n p (part3T1 p) := by
    rcases dataPolyGrowth_part3T1 p with ⟨hc, K, m, hK, hbd⟩
    have harg : Continuous (fun X : Fin n → Fin p → ℝ => (X, (0 : Fin p → ℝ), (0 : Fin n → ℝ))) :=
      continuous_id.prodMk (continuous_const.prodMk continuous_const)
    have hc' : Continuous (part3T1 p) := (hc.comp harg).congr (fun _ => rfl)
    refine ⟨hc', K, m, hK, fun X => ?_⟩
    have h0 := hbd X 0 0
    have hp0 : prodPoly m (0 : Fin p → ℝ) = 1 := by simp [prodPoly]
    have hn0 : prodPoly m (0 : Fin n → ℝ) = 1 := by simp [prodPoly]
    rw [hp0, hn0, mul_one, mul_one] at h0; exact h0
  rw [dataE_design_only]
  have hmono := designE_mono hmg_T1 hmg_U hpt
  have hU_eval : designE n p U
      = ∑ v ∈ part3Net1 p,
        C⁻¹ * (gaussRowE p (fun x => min C (expR ((1 / 4) * (p : ℝ) * (dot x v) ^ 2)))) ^ n := by
    have hsum : ∀ (s : Finset (Fin p → ℝ)),
        designE n p (fun X =>
          ∑ v ∈ s, C⁻¹ * ∏ i : Fin n, min C (expR ((1 / 4) * (p : ℝ) * (dot (X i) v) ^ 2)))
          = ∑ v ∈ s,
            designE n p (fun X =>
            C⁻¹ * ∏ i : Fin n, min C (expR ((1 / 4) * (p : ℝ) * (dot (X i) v) ^ 2))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [designE_const]
      | insert a s has ih =>
        have heq :
          (fun X : Fin n → Fin p → ℝ =>
          ∑ v ∈ insert a s, C⁻¹ * ∏ i : Fin n, min C (expR ((1 / 4) * (p : ℝ) * (dot (X i) v) ^ 2)))
            = fun X => (C⁻¹ * ∏ i : Fin n, min C (expR ((1 / 4) * (p : ℝ) * (dot (X i) a) ^ 2)))
              + ∑ v ∈ s, C⁻¹ * ∏ i : Fin n, min C (expR ((1 / 4) * (p : ℝ) * (dot (X i) v) ^ 2)) :=
                by
          ext X; exact Finset.sum_insert has
        have hmg_s :
          MatPolyGrowth n p (fun X =>
          ∑ v ∈ s, C⁻¹ * ∏ i : Fin n, min C (expR ((1 / 4) * (p : ℝ) * (dot (X i) v) ^ 2))) := by
          refine ⟨continuous_finsetSum _ fun v _ =>
            (hmg_term v).1, (s.card : ℝ) * (C⁻¹ * C ^ n), 0, by positivity, fun X => ?_⟩
          simp only [matProdPoly, prodPoly_zero, Finset.prod_const_one, mul_one]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
          have h2 : ∑ v ∈ s, |C⁻¹ * ∏ i : Fin n,
            min C (expR ((1 / 4) * (p : ℝ) * (dot (X i) v) ^ 2))|
              ≤ ∑ _v ∈ s, (C⁻¹ * C ^ n) := by
            refine Finset.sum_le_sum fun v _ => ?_
            have hnn : 0 ≤ C⁻¹ * ∏ i : Fin n,
              min C (expR ((1 / 4) * (p : ℝ) * (dot (X i) v) ^ 2)) :=
              mul_nonneg (inv_nonneg.mpr hC0)
                (Finset.prod_nonneg fun _ _ => le_min hC0 (le_of_lt (expR_pos _)))
            rw [abs_of_nonneg hnn]
            exact mul_le_mul_of_nonneg_left (hprod_le_Cn v X) (inv_nonneg.mpr hC0)
          rwa [Finset.sum_const, nsmul_eq_mul] at h2
        rw [heq, designE_add (hmg_term a) hmg_s, ih, Finset.sum_insert has]
    rw [hsum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hmg_p :
      MatPolyGrowth n p (fun X =>
      ∏ i : Fin n, min C (expR ((1 / 4) * (p : ℝ) * (dot (X i) v) ^ 2))) := by
      have hc_p :
        Continuous (fun X : Fin n → Fin p → ℝ =>
        ∏ i : Fin n, min C (expR ((1 / 4) * (p : ℝ) * (dot (X i) v) ^ 2))) := by
        refine continuous_finsetProd _ fun i _ => ?_
        have harg : Continuous (fun X : Fin n → Fin p → ℝ => X i) := continuous_apply i
        exact ((hpg_fac v).1.comp harg).congr fun _ => rfl
      refine ⟨hc_p, C ^ n, 0, pow_nonneg hC0 n, fun X => ?_⟩
      simp only [matProdPoly, prodPoly_zero, Finset.prod_const_one, mul_one]
      rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => le_min hC0 (le_of_lt (expR_pos _)))]
      exact hprod_le_Cn v X
    rw [designE_const_mul C⁻¹ hmg_p, designE_prod_rows (fun _ => _) (fun _ => hpg_fac v),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hfac_le : ∀ v ∈ part3Net1 p,
      gaussRowE p (fun x => min C (expR ((1 / 4) * (p : ℝ) * (dot x v) ^ 2))) ≤ Real.sqrt 2 := by
    intro v hv
    have hv_norm : sqNorm v ≤ 1 := mem_part3Net1_sqNorm_le hv
    have hcomm : (fun x : Fin p → ℝ => min C (expR ((1 / 4) * (p : ℝ) * (dot x v) ^ 2)))
        = (fun x => (fun t : ℝ => min C (expR ((1 / 4) * (p : ℝ) * t ^ 2))) (dot v x)) := by
      ext x; rw [dot_comm]
    have hpg1 : PolyGrowth1 (fun t : ℝ => min C (expR ((1 / 4) * (p : ℝ) * t ^ 2))) := by
      refine ⟨continuous_const.min
        (continuous_expR.comp (continuous_const.mul (continuous_id.pow 2))),
        C, 0, hC0, fun t => ?_⟩
      simp only [pow_zero, mul_one]
      rw [abs_of_nonneg (le_min hC0 (le_of_lt (expR_pos _)))]
      exact min_le_left _ _
    rw [hcomm, gaussRowE_dot v hpg1]
    have hrew :
      (fun g : ℝ =>
      min C (expR ((1 / 4) * (p : ℝ) * ((Real.sqrt (p : ℝ))⁻¹ * Real.sqrt (sqNorm v) * g) ^ 2)))
        = (fun g => min C (expR ((sqNorm v / 4) * g ^ 2))) := by
      ext g; congr 2
      rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hp_pos), Real.sq_sqrt (sqNorm_nonneg v)]
      field_simp [hp_pos.ne']
    rw [hrew]
    exact g1E_min_exp_mul_sq_le hC0 (by linarith)
  have hterm_le : ∀ v ∈ part3Net1 p,
      C⁻¹ * (gaussRowE p (fun x => min C (expR ((1 / 4) * (p : ℝ) * (dot x v) ^ 2)))) ^ n ≤
        ((5 / 9 : ℝ) ^ delta) ^ p := by
    intro v hv
    have hnn : 0 ≤ gaussRowE p (fun x => min C (expR ((1 / 4) * (p : ℝ) * (dot x v) ^ 2))) :=
      piE_nonneg isLaw1_g1E (polyGrowth_comp_smul _ (hpg_fac v)) (fun _ =>
        le_min hC0 (le_of_lt (expR_pos _)))
    have hpow := pow_le_pow_left₀ hnn (hfac_le v hv) n
    have hC_eq : C = (expR 1) ^ n := by dsimp [C]; simpa using expR_nat_mul n 1
    have hratio : C⁻¹ * (Real.sqrt 2) ^ n = (Real.sqrt 2 / expR 1) ^ n := by
      rw [hC_eq, div_pow, div_eq_inv_mul]
    calc
      C⁻¹ * (gaussRowE p (fun x => min C (expR ((1 / 4) * (p : ℝ) * (dot x v) ^ 2)))) ^ n
          ≤ C⁻¹ * (Real.sqrt 2) ^ n := mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hC0)
      _ = (Real.sqrt 2 / expR 1) ^ n := hratio
      _ ≤ (5 / 9 : ℝ) ^ n :=
        pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) (le_of_lt (expR_pos 1)))
            sqrt_two_div_expR_one_le n
      _ = ((5 / 9 : ℝ) ^ delta) ^ p := by rw [show n = delta * p by rfl, pow_mul]
  have hsum_le : designE n p U ≤ ((part3Net1 p).card : ℝ) * ((5 / 9 : ℝ) ^ delta) ^ p := by
    rw [hU_eval]
    have h := Finset.sum_le_sum fun v hv => hterm_le v hv
    rwa [Finset.sum_const, nsmul_eq_mul] at h
  have hbase : 18 * (5 / 9 : ℝ) ^ delta ≤ 5 / 9 := by
    have hpow6 : (5 / 9 : ℝ) ^ delta ≤ (5 / 9 : ℝ) ^ 6 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num [delta])
    have hnum : 18 * (5 / 9 : ℝ) ^ 6 ≤ 5 / 9 := by norm_num
    linarith
  calc
    designE n p (part3T1 p) ≤ designE n p U := hmono
    _ ≤ ((part3Net1 p).card : ℝ) * ((5 / 9 : ℝ) ^ delta) ^ p := hsum_le
    _ ≤ (18 : ℝ) ^ p * ((5 / 9 : ℝ) ^ delta) ^ p :=
          mul_le_mul_of_nonneg_right (card_part3Net1_le p) (by positivity)
    _ = (18 * (5 / 9 : ℝ) ^ delta) ^ p := (mul_pow _ _ p).symm
    _ ≤ (5 / 9 : ℝ) ^ p := pow_le_pow_left₀ (by positivity) hbase p

lemma dataPolyGrowth_part3T2 (p : ℕ) :
    DataPolyGrowth (delta * p) p (fun X _ z => part3T2 p X z) := by
  have hc :
    Continuous (fun q : (Fin (delta * p) → Fin p → ℝ) × (Fin p → ℝ) × (Fin (delta * p) → ℝ) =>
      part3T2 p q.1 q.2.2) := by
    unfold part3T2
    refine continuous_const.min (continuous_finsetSum _ fun u₀ _ => continuous_expR.comp ?_)
    have hsum :
      Continuous (fun q : (Fin (delta * p) → Fin p → ℝ) × (Fin p → ℝ) × (Fin (delta * p) → ℝ) =>
        ∑ i : Fin (delta * p),
          inlierBump (q.2.2 i) * phi1 (5 * Real.sqrt (p : ℝ) * dot (q.1 i) u₀)) := by
      refine continuous_finsetSum _ fun i _ => ?_
      have harg_z :
        Continuous (fun q : (Fin (delta * p) → Fin p → ℝ) × (Fin p → ℝ) × (Fin (delta * p) → ℝ) =>
        q.2.2 i) :=
        (continuous_apply i).comp (continuous_snd.comp continuous_snd)
      have hb :
        Continuous (fun q : (Fin (delta * p) → Fin p → ℝ) × (Fin p → ℝ) × (Fin (delta * p) → ℝ) =>
        inlierBump (q.2.2 i)) := by
        exact (continuous_inlierBump.comp harg_z).congr fun _ => rfl
      have harg_x :
        Continuous (fun q : (Fin (delta * p) → Fin p → ℝ) × (Fin p → ℝ) × (Fin (delta * p) → ℝ) =>
        (q.1 i, u₀)) :=
        ((continuous_apply i).comp continuous_fst).prodMk continuous_const
      have hdot :
        Continuous (fun q : (Fin (delta * p) → Fin p → ℝ) × (Fin p → ℝ) × (Fin (delta * p) → ℝ) =>
        dot (q.1 i) u₀) := by
        exact (continuous_dot.comp harg_x).congr fun _ => rfl
      have hphi :
        Continuous (fun q : (Fin (delta * p) → Fin p → ℝ) × (Fin p → ℝ) × (Fin (delta * p) → ℝ) =>
          phi1 (5 * Real.sqrt (p : ℝ) * dot (q.1 i) u₀)) := by
        exact (continuous_phi1.comp (continuous_const.mul hdot)).congr fun _ => rfl
      exact hb.mul hphi
    exact continuous_const.mul (continuous_const.sub hsum)
  refine ⟨hc, 1, 0, zero_le_one, fun X _ z => ?_⟩
  simp only [matProdPoly, prodPoly, pow_zero, Finset.prod_const_one, mul_one]
  unfold part3T2
  rw [abs_of_nonneg (le_min zero_le_one (Finset.sum_nonneg fun _ _ => le_of_lt (expR_pos _)))]
  exact min_le_left _ _

lemma xzE_mono {n p : ℕ} {F G : (Fin n → Fin p → ℝ) → (Fin n → ℝ) → ℝ}
    (hF : XZPolyGrowth n p F) (hG : XZPolyGrowth n p G) (hle : ∀ X z, F X z ≤ G X z) :
    xzE n p F ≤ xzE n p G := by
  have hnn := xzE_nonneg (xzPolyGrowth_sub hG hF) (fun X z => sub_nonneg.mpr (hle X z))
  rw [xzE_sub hG hF] at hnn; linarith

lemma dataE_part3T2_le {p : ℕ} (hp : 1 ≤ p) :
    dataE (delta * p) p (fun X _ z => part3T2 p X z) ≤ (5 / 9 : ℝ) ^ p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  set n : ℕ := delta * p
  set c0 : ℝ := (1 / 8) * (63 / 200 - 1 / 16)
  let hFac : (Fin p → ℝ) → (Fin p → ℝ) → ℝ → ℝ := fun u₀ x z =>
    expR (-(1 / 8) * (inlierBump z * phi1 (5 * Real.sqrt (p : ℝ) * dot x u₀)))
  have hh_rn : ∀ u₀ : Fin p → ℝ, RNPolyGrowth p (hFac u₀) := by
    intro u₀
    have hc : Continuous (fun q : (Fin p → ℝ) × ℝ => hFac u₀ q.1 q.2) := by
      dsimp [hFac]
      have harg_x : Continuous (fun q : (Fin p → ℝ) × ℝ => (q.1, u₀)) :=
        continuous_fst.prodMk continuous_const
      have hdot : Continuous (fun q : (Fin p → ℝ) × ℝ => dot q.1 u₀) := by
        exact (continuous_dot.comp harg_x).congr fun _ => rfl
      have hb : Continuous (fun q : (Fin p → ℝ) × ℝ => inlierBump q.2) := by
        exact (continuous_inlierBump.comp continuous_snd).congr fun _ => rfl
      have hphi :
        Continuous (fun q : (Fin p → ℝ) × ℝ => phi1 (5 * Real.sqrt (p : ℝ) * dot q.1 u₀)) := by
        exact (continuous_phi1.comp (continuous_const.mul hdot)).congr fun _ => rfl
      exact continuous_expR.comp (continuous_const.mul (hb.mul hphi))
    refine ⟨hc, 1, 0, zero_le_one, fun x z => ?_⟩
    simp only [prodPoly_zero, pow_zero, mul_one]
    rw [abs_of_pos (expR_pos _)]
    have hnonpos : -(1 / 8) * (inlierBump z * phi1 (5 * Real.sqrt (p : ℝ) * dot x u₀)) ≤ 0 := by
      have hnn := mul_nonneg (inlierBump_nonneg z) (phi1_nonneg (5 * Real.sqrt (p : ℝ) * dot x u₀))
      linarith
    calc hFac u₀ x z ≤ expR 0 := monotone_expR hnonpos
      _ = 1 := expR_zero
  have hterm_xz : ∀ u₀ : Fin p → ℝ,
      XZPolyGrowth n p (fun X z => expR (c0 * (n : ℝ)) * ∏ i : Fin n, hFac u₀ (X i) (z i)) := by
    intro u₀
    have hhc := (hh_rn u₀).1
    have hcont : Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin n → ℝ) =>
        expR (c0 * (n : ℝ)) * ∏ i : Fin n, hFac u₀ (q.1 i) (q.2 i)) := by
      refine continuous_const.mul (continuous_finsetProd _ fun i _ => ?_)
      have harg : Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin n → ℝ) => (q.1 i, q.2 i)) :=
        ((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd)
      exact (hhc.comp harg).congr fun _ => rfl
    refine ⟨hcont, expR (c0 * (n : ℝ)), 0, le_of_lt (expR_pos _), fun X z => ?_⟩
    simp only [matProdPoly, prodPoly, pow_zero, Finset.prod_const_one, mul_one]
    rw [abs_of_pos (mul_pos (expR_pos _) (Finset.prod_pos fun _ _ => expR_pos _))]
    have hle1 : ∏ i : Fin n, hFac u₀ (X i) (z i) ≤ 1 := by
      have h := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin n)))
        (fun _ _ => le_of_lt (expR_pos _)) (fun i _ => by
          have hnn :=
            mul_nonneg (inlierBump_nonneg (z i)) (phi1_nonneg (5 * Real.sqrt (p : ℝ) *
            dot (X i) u₀))
          calc hFac u₀ (X i) (z i) ≤ expR 0 := monotone_expR (by linarith)
            _ = 1 := expR_zero)
      rwa [Finset.prod_const_one] at h
    have hmul := mul_le_mul_of_nonneg_left hle1 (le_of_lt (expR_pos (c0 * (n : ℝ))))
    dsimp only [hFac] at hmul; linarith
  -- Pointwise upper bound dropping `min 1`
  let U : (Fin n → Fin p → ℝ) → (Fin n → ℝ) → ℝ := fun X z =>
    ∑ u₀ ∈ part3Net2 p, expR (c0 * (n : ℝ)) * ∏ i : Fin n, hFac u₀ (X i) (z i)
  have hpt : ∀ X z, part3T2 p X z ≤ U X z := by
    intro X z
    unfold part3T2
    refine le_trans (min_le_right _ _) (le_of_eq (Finset.sum_congr rfl fun u₀ _ => ?_))
    have hexp : (1 / 8) * ((63 / 200 - 1 / 16) * (n : ℝ)
          - ∑ i : Fin n, inlierBump (z i) * phi1 (5 * Real.sqrt (p : ℝ) * dot (X i) u₀))
        = c0 * (n : ℝ) + ∑ i : Fin n,
          -(1 / 8) * (inlierBump (z i) * phi1 (5 * Real.sqrt (p : ℝ) * dot (X i) u₀)) := by
      dsimp [c0]; rw [← Finset.mul_sum]; ring
    rw [hexp, expR_add, expR_finset_sum]
  have hxz_T2 : XZPolyGrowth n p (part3T2 p) := by
    rcases dataPolyGrowth_part3T2 p with ⟨hc, K, m, hK, hbd⟩
    have harg :
      Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin n → ℝ) => (q.1, (0 : Fin p → ℝ), q.2)) :=
      continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
    refine ⟨(hc.comp harg).congr (fun _ => rfl), K, m, hK, fun X z => ?_⟩
    have h0 := hbd X 0 z
    have hp0 : prodPoly m (0 : Fin p → ℝ) = 1 := by simp [prodPoly]
    rwa [hp0, mul_one] at h0
  have hxz_U : XZPolyGrowth n p U :=
    xzPolyGrowth_finset_sum (part3Net2 p) _ (fun u₀ _ => hterm_xz u₀)
  -- Per-unit-vector Hoeffding bound: `expR c0 * rnE p (hFac u₀) ≤ expR (-(1 / 256))`
  have hmgf_le : ∀ u₀ ∈ part3Net2 p, expR c0 * rnE p (hFac u₀) ≤ expR (-(1 / 256)) := by
    intro u₀ hu₀
    let g : (Fin p → ℝ) → ℝ → ℝ := fun x z => inlierBump z * phi1 (5 * Real.sqrt (p : ℝ) * dot x u₀)
    have hg_rn : RNPolyGrowth p g := by
      have harg_x : Continuous (fun q : (Fin p → ℝ) × ℝ => (q.1, u₀)) :=
        continuous_fst.prodMk continuous_const
      have hdot : Continuous (fun q : (Fin p → ℝ) × ℝ => dot q.1 u₀) := by
        exact (continuous_dot.comp harg_x).congr fun _ => rfl
      have hb : Continuous (fun q : (Fin p → ℝ) × ℝ => inlierBump q.2) := by
        exact (continuous_inlierBump.comp continuous_snd).congr fun _ => rfl
      have hphi :
        Continuous (fun q : (Fin p → ℝ) × ℝ => phi1 (5 * Real.sqrt (p : ℝ) * dot q.1 u₀)) := by
        exact (continuous_phi1.comp (continuous_const.mul hdot)).congr fun _ => rfl
      refine ⟨hb.mul hphi, 1, 0, zero_le_one, fun x z => ?_⟩
      simp only [prodPoly_zero, pow_zero, mul_one]
      have hnn := mul_nonneg (inlierBump_nonneg z) (phi1_nonneg (5 * Real.sqrt (p : ℝ) * dot x u₀))
      rw [abs_of_nonneg hnn]
      have h1 := mul_le_mul (inlierBump_le_one z) (phi1_le_one (5 * Real.sqrt (p : ℝ) * dot x u₀))
        (phi1_nonneg (5 * Real.sqrt (p : ℝ) * dot x u₀)) zero_le_one
      linarith
    have hlin : ∀ x z, hFac u₀ x z ≤ 1 + (expR (-(1 / 8)) - 1) * g x z := by
      intro x z
      have hg0 : 0 ≤ g x z :=
        mul_nonneg (inlierBump_nonneg z) (phi1_nonneg (5 * Real.sqrt (p : ℝ) * dot x u₀))
      have hg1 : g x z ≤ 1 := by
        have := mul_le_mul (inlierBump_le_one z) (phi1_le_one (5 * Real.sqrt (p : ℝ) * dot x u₀))
          (phi1_nonneg (5 * Real.sqrt (p : ℝ) * dot x u₀)) zero_le_one
        linarith
      have h1 := expR_neg_mul_le_linear (s := 1 / 8) hg0 hg1
      dsimp [hFac, g]; linarith
    have hrn_le : rnE p (hFac u₀) ≤ (1 - rnE p g) + rnE p g * expR (-(1 / 8)) := by
      have hmono := rnE_mono (hh_rn u₀)
        (rnPolyGrowth_add (rnPolyGrowth_const 1) (rnPolyGrowth_const_mul (expR (-(1 / 8)) -
          1) hg_rn)) hlin
      rw [rnE_add (rnPolyGrowth_const 1) (rnPolyGrowth_const_mul _ hg_rn),
        rnE_const, rnE_const_mul _ hg_rn] at hmono
      linarith
    -- Compute `μ = rnE p g = noise1E inlierBump * g1E (phi1 (5 * ·)) ∈ [63/200, 1]`
    have hμ_eq : rnE p g = noise1E inlierBump * g1E (fun t => phi1 (5 * t)) := by
      unfold rnE
      have hinner : ∀ x : Fin p → ℝ, noise1E (fun z => g x z)
          = noise1E inlierBump * phi1 (5 * Real.sqrt (p : ℝ) * dot x u₀) := by
        intro x
        have hrew : (fun z => g x z) = fun z =>
          phi1 (5 * Real.sqrt (p : ℝ) * dot x u₀) * inlierBump z := by
          ext z; dsimp [g]; ring
        rw [hrew, noise1E_const_mul _ polyGrowth1_inlierBump]; ring
      simp_rw [hinner]
      have hpg_phi : PolyGrowth p (fun x => phi1 (5 * Real.sqrt (p : ℝ) * dot x u₀)) := by
        have harg : Continuous (fun x : Fin p → ℝ => (x, u₀)) :=
          continuous_id.prodMk continuous_const
        have hdot : Continuous (fun x : Fin p → ℝ => dot x u₀) := by
          exact (continuous_dot.comp harg).congr fun _ => rfl
        have hphi : Continuous (fun x : Fin p → ℝ => phi1 (5 * Real.sqrt (p : ℝ) * dot x u₀)) := by
          exact (continuous_phi1.comp (continuous_const.mul hdot)).congr fun _ => rfl
        refine ⟨hphi, 1, 0, zero_le_one, fun x => ?_⟩
        rw [prodPoly_zero, mul_one, abs_of_nonneg (phi1_nonneg _)]; exact phi1_le_one _
      rw [gaussRowE_const_mul _ hpg_phi]
      congr 1
      have hcomm : (fun x : Fin p → ℝ => phi1 (5 * Real.sqrt (p : ℝ) * dot x u₀))
          = (fun x => (fun t => phi1 (5 * Real.sqrt (p : ℝ) * t)) (dot u₀ x)) := by
        ext x; rw [dot_comm]
      have hpg1 : PolyGrowth1 (fun t => phi1 (5 * Real.sqrt (p : ℝ) * t)) := by
        refine ⟨continuous_phi1.comp (continuous_const.mul continuous_id), 1, 0, zero_le_one,
          fun t => ?_⟩
        simp only [pow_zero, mul_one]; rw [abs_of_nonneg (phi1_nonneg _)]; exact phi1_le_one _
      rw [hcomm, gaussRowE_dot u₀ hpg1, mem_part3Net2_sqNorm hu₀, Real.sqrt_one, mul_one]
      congr 1; ext t; congr 1
      field_simp [hrt_pos.ne']
    have hμ_ge : 63 / 200 ≤ rnE p g := by
      rw [hμ_eq]
      have h1 := noise1E_inlierBump_ge
      have h2 := g1E_phi1_five_ge
      have hmul := mul_le_mul h1 h2 (by norm_num) (by linarith)
      linarith
    have hμ_le1 : rnE p g ≤ 1 := by
      rw [hμ_eq]
      have h1 : noise1E inlierBump ≤ 1 := by
        simpa [noise1E_const] using noise1E_mono polyGrowth1_inlierBump (polyGrowth1_const 1)
          inlierBump_le_one
      have h2 : g1E (fun t => phi1 (5 * t)) ≤ 1 := by
        have hpg5 : PolyGrowth1 (fun t => phi1 (5 * t)) :=
          ⟨continuous_phi1.comp (continuous_const.mul continuous_id), 1, 0, zero_le_one,
            fun t => by simp [abs_of_nonneg (phi1_nonneg _), phi1_le_one]⟩
        simpa [g1E_const] using g1E_mono hpg5 (polyGrowth1_const 1) (fun t => phi1_le_one _)
      have hnn1 : 0 ≤ noise1E inlierBump := noise1E_nonneg polyGrowth1_inlierBump inlierBump_nonneg
      have hnn2 : 0 ≤ g1E (fun t => phi1 (5 * t)) := by linarith [g1E_phi1_five_ge]
      have hmul := mul_le_mul h1 h2 hnn2 zero_le_one
      linarith
    have hhoeff := hoeffding_bernoulli_bound (by linarith : 0 ≤ rnE p g) hμ_le1 (by
      norm_num : (0 : ℝ) ≤ 1 / 8)
      (by norm_num : (1 / 8 : ℝ) ≤ 1 / 2)
    have hstep := le_trans hrn_le hhoeff
    have hmul := mul_le_mul_of_nonneg_left hstep (le_of_lt (expR_pos c0))
    rw [← expR_add] at hmul
    refine le_trans hmul (monotone_expR ?_)
    dsimp [c0]; linarith
  -- Assemble over `part3Net2 p`
  rw [dataE_xz_only]
  have hmono := xzE_mono hxz_T2 hxz_U hpt
  have hU_eval : xzE n p U = ∑ u₀ ∈ part3Net2 p, (expR c0 * rnE p (hFac u₀)) ^ n := by
    rw [xzE_finset_sum (part3Net2 p) _ (fun u₀ _ => hterm_xz u₀)]
    refine Finset.sum_congr rfl fun u₀ _ => ?_
    have hpg_prod : XZPolyGrowth n p (fun X z => ∏ i : Fin n, hFac u₀ (X i) (z i)) := by
      have h := hterm_xz u₀
      have hrew : (fun (X : Fin n → Fin p → ℝ) (z : Fin n → ℝ) => ∏ i : Fin n, hFac u₀ (X i) (z i))
          = (fun X z =>
            (expR (c0 * (n : ℝ)))⁻¹ * (expR (c0 * (n : ℝ)) * ∏ i : Fin n, hFac u₀ (X i) (z i))) :=
            by
        ext X z; field_simp [(expR_pos _).ne']
      rw [hrew]; exact xzPolyGrowth_const_mul _ h
    rw [xzE_const_mul _ hpg_prod, xzE_prod_rows (hh_rn u₀) n, mul_pow]
    have hexp_n : expR (c0 * (n : ℝ)) = (expR c0) ^ n := by
      have := expR_nat_mul n c0; rw [mul_comm] at this; exact this
    rw [hexp_n]
  have hterm_bound : ∀ u₀ ∈ part3Net2 p,
    (expR c0 * rnE p (hFac u₀)) ^ n ≤ (((expR 1) ^ 25)⁻¹) ^ p := by
    intro u₀ hu₀
    have hrn_nn : 0 ≤ rnE p (hFac u₀) := by
      have h0 : rnE p (fun _ _ => (0 : ℝ)) ≤ rnE p (hFac u₀) :=
        rnE_mono (rnPolyGrowth_const 0) (hh_rn u₀) (fun _ _ => le_of_lt (expR_pos _))
      rwa [rnE_const] at h0
    have hpow := pow_le_pow_left₀ (mul_nonneg (le_of_lt (expR_pos c0)) hrn_nn) (hmgf_le u₀ hu₀) n
    have hpow_eq : (expR (-(1 / 256))) ^ n = (((expR 1) ^ 25)⁻¹) ^ p := by
      have h1 : (expR (-(1 / 256))) ^ n = expR ((n : ℝ) * (-(1 / 256))) := (expR_nat_mul n _).symm
      have h2 : (n : ℝ) * (-(1 / 256)) = (p : ℝ) * (-25) := by
        dsimp [n, delta]; push_cast; ring
      have h3 : expR (-25 : ℝ) = ((expR 1) ^ 25)⁻¹ := by
        rw [show (-25 : ℝ) = -((25 : ℕ) : ℝ) by norm_num, expR_neg]
        congr 1; simpa using expR_nat_mul 25 1
      rw [h1, h2, expR_nat_mul, h3]
    rwa [hpow_eq] at hpow
  have hinv_nn : 0 ≤ ((expR 1) ^ 25)⁻¹ := inv_nonneg.mpr (pow_nonneg (le_of_lt (expR_pos 1)) 25)
  have hbase : 1542 * ((expR 1) ^ 25)⁻¹ ≤ 5 / 9 := by
    have he2 : (2 : ℝ) ≤ expR 1 := le_trans (by norm_num : (2 : ℝ) ≤ 27 / 10) expR_one_ge
    have he25 : (2 : ℝ) ^ 25 ≤ (expR 1) ^ 25 := pow_le_pow_left₀ (by norm_num) he2 25
    have hinv : ((expR 1) ^ 25)⁻¹ ≤ ((2 : ℝ) ^ 25)⁻¹ := inv_anti₀ (by positivity) he25
    have hmul := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 1542)
    have hnum : 1542 * ((2 : ℝ) ^ 25)⁻¹ ≤ 5 / 9 := by norm_num
    linarith
  have hsum_le : xzE n p U ≤ ((part3Net2 p).card : ℝ) * (((expR 1) ^ 25)⁻¹) ^ p := by
    rw [hU_eval]
    have h := Finset.sum_le_sum fun u₀ hu₀ => hterm_bound u₀ hu₀
    rwa [Finset.sum_const, nsmul_eq_mul] at h
  calc
    xzE n p (part3T2 p) ≤ xzE n p U := hmono
    _ ≤ ((part3Net2 p).card : ℝ) * (((expR 1) ^ 25)⁻¹) ^ p := hsum_le
    _ ≤ (1542 : ℝ) ^ p * (((expR 1) ^ 25)⁻¹) ^ p :=
          mul_le_mul_of_nonneg_right (card_part3Net2_le p) (pow_nonneg hinv_nn p)
    _ = (1542 * ((expR 1) ^ 25)⁻¹) ^ p := (mul_pow _ _ p).symm
    _ ≤ (5 / 9 : ℝ) ^ p := pow_le_pow_left₀ (mul_nonneg (by norm_num) hinv_nn) hbase p

lemma dataPolyGrowth_part3T3 (p : ℕ) :
    DataPolyGrowth (delta * p) p (fun X _ z => part3T3 p X z) := by
  have hc :
    Continuous (fun q : (Fin (delta * p) → Fin p → ℝ) × (Fin p → ℝ) × (Fin (delta * p) → ℝ) =>
      part3T3 p q.1 q.2.2) := by
    unfold part3T3
    have hvec :
      Continuous (fun q : (Fin (delta * p) → Fin p → ℝ) × (Fin p → ℝ) × (Fin (delta * p) → ℝ) =>
        fun j : Fin p => ∑ i : Fin (delta * p), huberDeriv (q.2.2 i) * q.1 i j) := by
      refine continuous_pi fun j => continuous_finsetSum _ fun i _ => ?_
      have harg_z :
        Continuous (fun q : (Fin (delta * p) → Fin p → ℝ) × (Fin p → ℝ) × (Fin (delta * p) → ℝ) =>
        q.2.2 i) :=
        (continuous_apply i).comp (continuous_snd.comp continuous_snd)
      have hhd :
        Continuous (fun q : (Fin (delta * p) → Fin p → ℝ) × (Fin p → ℝ) × (Fin (delta * p) → ℝ) =>
        huberDeriv (q.2.2 i)) := by
        exact (continuous_huberDeriv.comp harg_z).congr fun _ => rfl
      exact hhd.mul ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst))
    exact continuous_const.min
      (continuous_expR.comp
      ((continuous_const.mul (continuous_sqNorm.comp hvec)).sub continuous_const))
  refine ⟨hc, 1, 0, zero_le_one, fun X _ z => ?_⟩
  simp only [matProdPoly, prodPoly, pow_zero, Finset.prod_const_one, mul_one]
  unfold part3T3
  rw [abs_of_nonneg (le_min zero_le_one (le_of_lt (expR_pos _)))]
  exact min_le_left _ _


end SolveAll.SubaggingOptimalSubsampleSize
end

end

end Papers.subagging_optimal_k
