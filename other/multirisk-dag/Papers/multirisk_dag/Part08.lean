module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Graph-Structured Multiple Risk Control via Iterative Score Thresholding",
Hexagon 2612.01051v1 (30 November 2026), https://hexagonmath.org/2612.01051v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/multirisk-dag-lean/tree/057c9e5bc11d43a2172bc567cdeacb096b2f16a1
-/

public import Papers.multirisk_dag.Part07

/-!
# Graph-Structured Multiple Risk Control via Iterative Score Thresholding (Part 8)

Part 8 of 10 of the Lean 4 formalization of Hexagon `2612.01051v1`.
-/

namespace Papers.multirisk_dag

@[expose] public section

open scoped BigOperators
open Filter Topology
namespace SolveAll.GraphStructuredMultipleRiskControl
section PopulationAndNearOptimality

/-- **Lemma L6.6 (`regime2_perturbation_bound`)**: For ALL `r_n ≥ 0`, ALL `j : Fin m`, and ALL `k'
≤ height j`:
    `etaReg2 j k' ≤ reg2Const M_* ν (depth j) * max r_n (rpowReal r_n (1 / ν ^ (depth j + 1)))`! -/
lemma regime2_perturbation_bound {m : ℕ} (G : DAG m)
    {Vmax c K ε : Fin m → ℝ} {N ν r_n Mstar : ℝ}
    (hN : 0 < N) (hν : 1 ≤ ν) (hr0 : 0 ≤ r_n)
    (hVmax0 : ∀ j, 0 ≤ Vmax j) (hc : ∀ j, 0 < c j) (hK0 : ∀ j, 0 ≤ K j)
    (hε0 : ∀ j, 0 ≤ ε j)
    (hr_dom : ∀ j k', k' ≤ G.height j → ((k' : ℝ) + 1) / N + ε j / max 1 (Vmax j) ≤ r_n)
    (hε_dom : ∀ j k', k' ≤ G.height j → ((k' : ℝ) + 1) * (Vmax j / N) + ε j ≤ Vmax j * r_n)
    (hM1 : 1 ≤ Mstar)
    (hM_dom : ∀ j, Vmax j / c j + (Vmax j / c j) * ∑ u ∈ G.anc j, K u ≤ Mstar)
    (j : Fin m) :
    ∀ k' : ℕ, k' ≤ G.height j →
      etaReg2 G Vmax c K ε N ν j k' ≤
        reg2Const Mstar ν (G.depth j) * max r_n (rpowReal r_n (1 / ν ^ (G.depth j + 1))) := by
  have _ := hN; have _ := hr_dom
  have hν_pos : 0 < ν := by linarith
  have hinv_pos : 0 < 1 / ν := one_div_pos.mpr hν_pos
  have hC1 : ∀ d, 1 ≤ reg2Const Mstar ν d := reg2Const_ge_one hM1 hν
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro k' hk
    rw [etaReg2_eq]
    have hη_nonneg : ∀ u, 0 ≤ etaReg2 G Vmax c K ε N ν u (k' + 1) := fun u => by
      rw [etaReg2_eq]; exact rpowReal_nonneg _
    by_cases hr1 : r_n ≤ 1
    · -- Case r_n ≤ 1: exponent is 1 / ν^{d(j) + 1}
      have hmax_eq : ∀ d : ℕ,
        max r_n (rpowReal r_n (1 / ν ^ (d + 1))) = rpowReal r_n (1 / ν ^ (d + 1)) := by
        intro d
        have hexp_le : 1 / ν ^ (d + 1) ≤ 1 := by
          rw [div_le_one (pow_pos hν_pos _)]
          exact one_le_pow₀ hν
        have hge : r_n ≤ rpowReal r_n (1 / ν ^ (d + 1)) := by
          have := rpowReal_le_rpowReal_of_exponent_ge hr0 hr1 (one_div_pos.mpr (pow_pos hν_pos _))
            hexp_le
          rwa [rpowReal_one_self hr0] at this
        exact max_eq_right hge
      rw [hmax_eq (G.depth j)]
      by_cases hd0 : G.depth j = 0
      · have hemp : G.anc j = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro u hu; have := G.depth_lt_of_anc hu; omega
        rw [hemp, Finset.sum_empty, mul_zero, add_zero, hd0]
        unfold reg2Const
        have hM_j : Vmax j / c j ≤ Mstar := by
          have := hM_dom j; rw [hemp, Finset.sum_empty, mul_zero, add_zero] at this; exact this
        have hnum_le : (((k' : ℝ) + 1) * (Vmax j / N) + ε j) / c j ≤ Mstar * r_n := by
          calc (((k' : ℝ) + 1) * (Vmax j / N) + ε j) / c j
              ≤ (Vmax j * r_n) / c j :=
                div_le_div_of_nonneg_right (hε_dom j k' hk) (le_of_lt (hc j))
            _ = (Vmax j / c j) * r_n := by ring
            _ ≤ Mstar * r_n := mul_le_mul_of_nonneg_right hM_j hr0
        have hnum0 : 0 ≤ (((k' : ℝ) + 1) * (Vmax j / N) + ε j) / c j :=
          div_nonneg (add_nonneg (mul_nonneg (by
            positivity) (div_nonneg (hVmax0 j) (le_of_lt hN))) (hε0 j)) (le_of_lt (hc j))
        calc rpowReal ((((k' : ℝ) + 1) * (Vmax j / N) + ε j) / c j) (1 / ν)
            ≤ rpowReal (Mstar * r_n) (1 / ν) := rpowReal_le_rpowReal hnum0 hnum_le hinv_pos
          _ = rpowReal Mstar (1 / ν) * rpowReal r_n (1 / ν) := rpowReal_mul (by
            linarith) hr0 hinv_pos
          _ = rpowReal Mstar (1 / ν) * rpowReal r_n (1 / ν ^ (0 + 1)) := by simp
      · obtain ⟨d', hd'⟩ : ∃ d', G.depth j = d' + 1 := Nat.exists_eq_succ_of_ne_zero hd0
        have hbase_r : r_n ≤ rpowReal r_n (1 / ν ^ (d' + 1)) := by
          have hexp_le : 1 / ν ^ (d' + 1) ≤ 1 := by
            rw [div_le_one (pow_pos hν_pos _)]; exact one_le_pow₀ hν
          have := rpowReal_le_rpowReal_of_exponent_ge hr0 hr1 (one_div_pos.mpr (pow_pos hν_pos _))
            hexp_le
          rwa [rpowReal_one_self hr0] at this
        have hanc_each : ∀ u ∈ G.anc j,
            etaReg2 G Vmax c K ε N ν u (k' + 1) ≤
              reg2Const Mstar ν d' * rpowReal r_n (1 / ν ^ (d' + 1)) := by
          intro u hu
          have hku : k' + 1 ≤ G.height u := by have := G.height_gt_of_anc hu; omega
          have hiu := ih u (G.anc_lt hu) (k' + 1) hku
          rw [hmax_eq (G.depth u)] at hiu
          have hdu_le : G.depth u ≤ d' := by have := G.depth_lt_of_anc hu; omega
          have hC_le : reg2Const Mstar ν (G.depth u) ≤ reg2Const Mstar ν d' :=
            reg2Const_mono hM1 hν hdu_le
          have hexp_le : 1 / ν ^ (d' + 1) ≤ 1 / ν ^ (G.depth u + 1) :=
            one_div_le_one_div_of_le (pow_pos hν_pos _)
              (pow_le_pow_right₀ hν (Nat.add_le_add_right hdu_le 1))
          have hr_le : rpowReal r_n (1 / ν ^ (G.depth u + 1)) ≤ rpowReal r_n (1 / ν ^ (d' + 1)) :=
            rpowReal_le_rpowReal_of_exponent_ge hr0 hr1 (one_div_pos.mpr (pow_pos hν_pos _)) hexp_le
          exact le_trans hiu (mul_le_mul hC_le hr_le (rpowReal_nonneg _) (by linarith [hC1 d']))
        have hsum_le : (∑ u ∈ G.anc j, K u * etaReg2 G Vmax c K ε N ν u (k' + 1)) ≤
            (∑ u ∈ G.anc j, K u) * (reg2Const Mstar ν d' * rpowReal r_n (1 / ν ^ (d' + 1))) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hanc_each u hu) (hK0 u)
        have hnum_le : ((((k' : ℝ) + 1) * (Vmax j / N) + ε j +
              Vmax j * ∑ u ∈ G.anc j, K u * etaReg2 G Vmax c K ε N ν u (k' + 1)) / c j) ≤
            (Mstar * reg2Const Mstar ν d') * rpowReal r_n (1 / ν ^ (d' + 1)) := by
          have h1 : (((k' : ℝ) + 1) * (Vmax j / N) + ε j) / c j ≤
              (Vmax j / c j) * (reg2Const Mstar ν d' * rpowReal r_n (1 / ν ^ (d' + 1))) := by
            have ha := div_le_div_of_nonneg_right (hε_dom j k' hk) (le_of_lt (hc j))
            have hb : r_n ≤ reg2Const Mstar ν d' * rpowReal r_n (1 / ν ^ (d' + 1)) := by
              have h1' : r_n ≤ 1 * rpowReal r_n (1 / ν ^ (d' + 1)) := by linarith
              exact le_trans h1' (mul_le_mul_of_nonneg_right (hC1 d') (rpowReal_nonneg _))
            have hstep : Vmax j * r_n / c j = (Vmax j / c j) * r_n := by ring
            rw [hstep] at ha
            exact le_trans ha
              (mul_le_mul_of_nonneg_left hb (div_nonneg (hVmax0 j) (le_of_lt (hc j))))
          have h2 : (Vmax j * ∑ u ∈ G.anc j, K u * etaReg2 G Vmax c K ε N ν u (k' + 1)) / c j ≤
              ((Vmax j / c j) * ∑ u ∈ G.anc j, K u) *
                (reg2Const Mstar ν d' * rpowReal r_n (1 / ν ^ (d' + 1))) := by
            have hm := mul_le_mul_of_nonneg_left hsum_le (hVmax0 j)
            have hd := div_le_div_of_nonneg_right hm (le_of_lt (hc j))
            have hring : Vmax j *
              ((∑ u ∈ G.anc j, K u) * (reg2Const Mstar ν d' * rpowReal r_n (1 / ν ^ (d' + 1)))) /
              c j =
                ((Vmax j / c j) * ∑ u ∈ G.anc j, K u) *
                  (reg2Const Mstar ν d' * rpowReal r_n (1 / ν ^ (d' + 1))) := by ring
            rwa [hring] at hd
          rw [add_div]
          have h3 := add_le_add h1 h2
          have h4 := mul_le_mul_of_nonneg_right (hM_dom j)
            (mul_nonneg (le_trans zero_le_one (hC1 d')) (rpowReal_nonneg (x :=
              r_n) (1 / ν ^ (d' + 1))))
          have hfac : (Vmax j / c j) * (reg2Const Mstar ν d' * rpowReal r_n (1 / ν ^ (d' + 1))) +
              ((Vmax j / c j) * ∑ u ∈ G.anc j, K u) *
                (reg2Const Mstar ν d' * rpowReal r_n (1 / ν ^ (d' + 1))) =
              (Vmax j / c j + (Vmax j / c j) * ∑ u ∈ G.anc j, K u) *
                (reg2Const Mstar ν d' * rpowReal r_n (1 / ν ^ (d' + 1))) := by ring
          have hfac2 : Mstar * (reg2Const Mstar ν d' * rpowReal r_n (1 / ν ^ (d' + 1))) =
              (Mstar * reg2Const Mstar ν d') * rpowReal r_n (1 / ν ^ (d' + 1)) := by ring
          linarith
        have hnum0 : 0 ≤ ((((k' : ℝ) + 1) * (Vmax j / N) + ε j +
            Vmax j * ∑ u ∈ G.anc j, K u * etaReg2 G Vmax c K ε N ν u (k' + 1)) / c j) := by
          refine div_nonneg (add_nonneg (add_nonneg (mul_nonneg (by
            positivity) (div_nonneg (hVmax0 j) (le_of_lt hN))) (hε0 j))
            (mul_nonneg (hVmax0 j) (Finset.sum_nonneg fun u _ =>
              mul_nonneg (hK0 u) (hη_nonneg u)))) (le_of_lt (hc j))
        rw [hd']
        calc rpowReal _ (1 / ν)
            ≤ rpowReal ((Mstar * reg2Const Mstar ν d') * rpowReal r_n (1 / ν ^ (d' + 1))) (1 / ν) :=
              rpowReal_le_rpowReal hnum0 hnum_le hinv_pos
          _ = rpowReal (Mstar * reg2Const Mstar ν d') (1 / ν) *
                rpowReal (rpowReal r_n (1 / ν ^ (d' + 1))) (1 / ν) :=
              rpowReal_mul (mul_nonneg (by linarith) (by
                linarith [hC1 d'])) (rpowReal_nonneg _) hinv_pos
          _ = reg2Const Mstar ν (d' + 1) * rpowReal r_n (1 / ν ^ (d' + 1 + 1)) := by
              rw [rpowReal_rpowReal hr0 (one_div_pos.mpr (pow_pos hν_pos _)) hinv_pos]
              congr 2; rw [pow_succ]; ring
    · -- Case r_n > 1: max = r_n, and r_n^{1/ν} ≤ r_n
      push Not at hr1
      have hmax_eq : ∀ d : ℕ, max r_n (rpowReal r_n (1 / ν ^ (d + 1))) = r_n := by
        intro d
        have hexp_le : 1 / ν ^ (d + 1) ≤ 1 := by
          rw [div_le_one (pow_pos hν_pos _)]; exact one_le_pow₀ hν
        have hle := rpowReal_le_rpowReal_of_exponent_le (le_of_lt hr1) hexp_le
        rw [rpowReal_one_self hr0] at hle
        exact max_eq_left hle
      rw [hmax_eq (G.depth j)]
      have hr_root : rpowReal r_n (1 / ν) ≤ r_n := by
        have hexp_le : 1 / ν ≤ 1 := (div_le_one hν_pos).mpr hν
        have hle := rpowReal_le_rpowReal_of_exponent_le (le_of_lt hr1) hexp_le
        rwa [rpowReal_one_self hr0] at hle
      by_cases hd0 : G.depth j = 0
      · have hemp : G.anc j = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro u hu; have := G.depth_lt_of_anc hu; omega
        rw [hemp, Finset.sum_empty, mul_zero, add_zero, hd0]
        unfold reg2Const
        have hM_j : Vmax j / c j ≤ Mstar := by
          have := hM_dom j; rw [hemp, Finset.sum_empty, mul_zero, add_zero] at this; exact this
        have hnum_le : (((k' : ℝ) + 1) * (Vmax j / N) + ε j) / c j ≤ Mstar * r_n := by
          calc (((k' : ℝ) + 1) * (Vmax j / N) + ε j) / c j
              ≤ (Vmax j * r_n) / c j :=
                div_le_div_of_nonneg_right (hε_dom j k' hk) (le_of_lt (hc j))
            _ = (Vmax j / c j) * r_n := by ring
            _ ≤ Mstar * r_n := mul_le_mul_of_nonneg_right hM_j hr0
        have hnum0 : 0 ≤ (((k' : ℝ) + 1) * (Vmax j / N) + ε j) / c j :=
          div_nonneg (add_nonneg (mul_nonneg (by
            positivity) (div_nonneg (hVmax0 j) (le_of_lt hN))) (hε0 j)) (le_of_lt (hc j))
        calc rpowReal ((((k' : ℝ) + 1) * (Vmax j / N) + ε j) / c j) (1 / ν)
            ≤ rpowReal (Mstar * r_n) (1 / ν) := rpowReal_le_rpowReal hnum0 hnum_le hinv_pos
          _ = rpowReal Mstar (1 / ν) * rpowReal r_n (1 / ν) := rpowReal_mul (by
            linarith) hr0 hinv_pos
          _ ≤ rpowReal Mstar (1 / ν) * r_n := mul_le_mul_of_nonneg_left hr_root (rpowReal_nonneg _)
      · obtain ⟨d', hd'⟩ : ∃ d', G.depth j = d' + 1 := Nat.exists_eq_succ_of_ne_zero hd0
        have hanc_each : ∀ u ∈ G.anc j,
          etaReg2 G Vmax c K ε N ν u (k' + 1) ≤ reg2Const Mstar ν d' * r_n := by
          intro u hu
          have hku : k' + 1 ≤ G.height u := by have := G.height_gt_of_anc hu; omega
          have hiu := ih u (G.anc_lt hu) (k' + 1) hku
          rw [hmax_eq (G.depth u)] at hiu
          have hdu_le : G.depth u ≤ d' := by have := G.depth_lt_of_anc hu; omega
          exact le_trans hiu (mul_le_mul_of_nonneg_right (reg2Const_mono hM1 hν hdu_le) hr0)
        have hsum_le : (∑ u ∈ G.anc j, K u * etaReg2 G Vmax c K ε N ν u (k' + 1)) ≤
            (∑ u ∈ G.anc j, K u) * (reg2Const Mstar ν d' * r_n) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hanc_each u hu) (hK0 u)
        have hnum_le : ((((k' : ℝ) + 1) * (Vmax j / N) + ε j +
              Vmax j * ∑ u ∈ G.anc j, K u * etaReg2 G Vmax c K ε N ν u (k' + 1)) / c j) ≤
            (Mstar * reg2Const Mstar ν d') * r_n := by
          have h1 : (((k' : ℝ) + 1) * (Vmax j / N) + ε j) / c j ≤
              (Vmax j / c j) * (reg2Const Mstar ν d' * r_n) := by
            have ha := div_le_div_of_nonneg_right (hε_dom j k' hk) (le_of_lt (hc j))
            have hstep : Vmax j * r_n / c j = (Vmax j / c j) * r_n := by ring
            rw [hstep] at ha
            have hb : r_n ≤ reg2Const Mstar ν d' * r_n := by nlinarith [hC1 d']
            exact le_trans ha
              (mul_le_mul_of_nonneg_left hb (div_nonneg (hVmax0 j) (le_of_lt (hc j))))
          have h2 : (Vmax j * ∑ u ∈ G.anc j, K u * etaReg2 G Vmax c K ε N ν u (k' + 1)) / c j ≤
              ((Vmax j / c j) * ∑ u ∈ G.anc j, K u) * (reg2Const Mstar ν d' * r_n) := by
            have hm := mul_le_mul_of_nonneg_left hsum_le (hVmax0 j)
            have hd := div_le_div_of_nonneg_right hm (le_of_lt (hc j))
            have hring : Vmax j * ((∑ u ∈ G.anc j, K u) * (reg2Const Mstar ν d' * r_n)) / c j =
                ((Vmax j / c j) * ∑ u ∈ G.anc j, K u) * (reg2Const Mstar ν d' * r_n) := by ring
            rwa [hring] at hd
          rw [add_div]
          have h3 := add_le_add h1 h2
          have h4 :=
            mul_le_mul_of_nonneg_right (hM_dom j) (mul_nonneg (le_trans zero_le_one (hC1 d')) hr0)
          have hfac : (Vmax j / c j) * (reg2Const Mstar ν d' * r_n) +
              ((Vmax j / c j) * ∑ u ∈ G.anc j, K u) * (reg2Const Mstar ν d' * r_n) =
              (Vmax j / c j + (Vmax j / c j) * ∑ u ∈ G.anc j, K u) *
                (reg2Const Mstar ν d' * r_n) := by ring
          have hfac2 : Mstar * (reg2Const Mstar ν d' * r_n) =
            (Mstar * reg2Const Mstar ν d') * r_n := by ring
          linarith
        have hnum0 : 0 ≤ ((((k' : ℝ) + 1) * (Vmax j / N) + ε j +
            Vmax j * ∑ u ∈ G.anc j, K u * etaReg2 G Vmax c K ε N ν u (k' + 1)) / c j) :=
          div_nonneg (add_nonneg (add_nonneg (mul_nonneg (by
            positivity) (div_nonneg (hVmax0 j) (le_of_lt hN))) (hε0 j))
            (mul_nonneg (hVmax0 j) (Finset.sum_nonneg fun u _ =>
              mul_nonneg (hK0 u) (hη_nonneg u)))) (le_of_lt (hc j))
        rw [hd']
        calc rpowReal _ (1 / ν)
            ≤ rpowReal ((Mstar * reg2Const Mstar ν d') * r_n) (1 / ν) :=
              rpowReal_le_rpowReal hnum0 hnum_le hinv_pos
          _ = reg2Const Mstar ν (d' + 1) * rpowReal r_n (1 / ν) :=
              rpowReal_mul (mul_nonneg (by linarith) (by linarith [hC1 d'])) hr0 hinv_pos
          _ ≤ reg2Const Mstar ν (d' + 1) * r_n := mul_le_mul_of_nonneg_left hr_root (by
            linarith [hC1 (d' + 1)])

/-- **Theorem C3 (`near_optimality_regime2`)**: Depth-dependent near-optimality for
    `MultiLevel-DAG-MultiRisk` on ALL Class I-III monotone parent-gated DAGs (incl. Direct-Parent!)
    with `Vmin = 0` allowed, under `K`-Lipschitz sensitivity and reverse `ν`-Hölder regularity at
    `λ^*`.
    Exponentially improves `arXiv:2512.24587`'s sequential rate exponent `1/(2ν^m)` to
    `1/(2ν^{D+1})`! -/
theorem near_optimality_regime2 {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {m n : ℕ} (G : DAG m) (A : SampleMonotoneActivation G α)
    (P : ProbSpace Ω) (P₀ : ProbSpace α) (Z : Ω → Fin n → α)
    (hm : 0 < m) (hn : 0 < n) (hIID : IsIID P P₀ Z)
    (S V : α → Fin m → ℝ) (Robj : (Fin m → ℝ) → ℝ)
    (lamMin lamMax Vmax β c K : Fin m → ℝ) {VmaxObj ν Mstar : ℝ}
    (hS : ∀ j, Measurable (fun z => S z j)) (hV : ∀ j, Measurable (fun z => V z j))
    (hAmeas : ∀ j lam, MeasurableSet {z | A.act j z lam})
    (hAmeas_rand : ∀ (k : Fin m) (r : Fin n) (lam : Ω → Fin m → ℝ),
      (∀ u ∈ G.anc k, Measurable (fun ω => lam ω u)) →
      MeasurableSet {ω | A.act k (Z ω r) (lam ω)})
    (hdom : ∀ j, lamMin j ≤ lamMax j)
    (hSmax : ∀ z j, S z j ≤ lamMax j)
    (hV0 : ∀ z j, 0 ≤ V z j) (hVmax : ∀ z j, V z j ≤ Vmax j) (hβ : ∀ j, 0 ≤ β j)
    (hc : ∀ j, 0 < c j) (hK0 : ∀ j, 0 ≤ K j) (hν : 1 ≤ ν)
    (hVmaxObj0 : 0 ≤ VmaxObj)
    (hRobj_bound : ∀ lam, 0 ≤ Robj lam ∧ Robj lam ≤ VmaxObj)
    (hRobj_mono : ∀ lam₁ lam₂, (∀ j, lam₁ j ≤ lam₂ j) → Robj lam₁ ≤ Robj lam₂)
    (hLip_anc : ∀ (j : Fin m) (lam lam' : Fin m → ℝ), (∀ u ∈ G.anc j, lam u ≤ lam' u) →
      P₀.prob {z | A.act j z lam' ∧ ¬A.act j z lam} ≤ ∑ u ∈ G.anc j, K u * (lam' u - lam u))
    (hLip_obj : ∀ lam lam' : Fin m → ℝ, (∀ u, lam u ≤ lam' u) →
      Robj lam' - Robj lam ≤ VmaxObj * ∑ u : Fin m, K u * (lam' u - lam u))
    (hHolder : ∀ (j : Fin m) (t : ℝ),
      let lamStar := popOptLam G P₀ S V A lamMin lamMax β
      lamStar j ≤ t → t ≤ lamMax j →
      c j * rpowReal (t - lamStar j) ν ≤
        popRisk P₀ S V A lamStar j - popRisk P₀ S V A (Function.update lamStar j t) j)
    (hM1 : 1 ≤ Mstar)
    (hM_dom : ∀ j, Vmax j / c j + (Vmax j / c j) * ∑ u ∈ G.anc j, K u ≤ Mstar) :
    let lamStar := popOptLam G P₀ S V A lamMin lamMax β
    let lamHat : Ω → Fin m → ℝ := fun ω u =>
      multiLevelAlg G Finset.univ ((n : ℝ) + 1) (fun r => S (Z ω r)) (fun r => V (Z ω r))
        (A.onTuple (Z ω)) lamMin lamMax Vmax β u 1
    let M : ℝ := ((Finset.univ : Finset (MultiLevelIdx G)).card : ℝ)
    let r_n : ℝ := Real.sqrt (2 * logReal (M * (n : ℝ)) / (n : ℝ)) +
      ((G.graphDepth : ℝ) + 1) / ((n : ℝ) + 1)
    P.E (fun ω => Robj (lamHat ω)) - Robj lamStar ≤
      VmaxObj * ((∑ j : Fin m, K j) * reg2Const Mstar ν G.graphDepth *
        max r_n (rpowReal r_n (1 / ν ^ (G.graphDepth + 1))) + 1 / (n : ℝ)) := by
  intro lamStar lamHat M r_n
  have hVmax0 : ∀ j, 0 ≤ Vmax j := fun j => by
    have hΩ : Nonempty Ω := by
      by_contra hemp
      have h10 : (fun _ : Ω => (1 : ℝ)) = (fun _ : Ω => (0 : ℝ)) := funext fun ω => absurd ⟨ω⟩ hemp
      have h1 := P.E_const 1; have h0 := P.E_const 0; rw [h10] at h1; linarith
    obtain ⟨ω₀⟩ := hΩ
    exact le_trans (hV0 (Z ω₀ ⟨0, hn⟩) j) (hVmax (Z ω₀ ⟨0, hn⟩) j)
  have hNpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hν_pos : 0 < ν := by linarith
  have hM_ge_m : (m : ℝ) ≤ M := by
    dsimp only [M]
    have hcard : m ≤ (Finset.univ : Finset (MultiLevelIdx G)).card := by
      rw [Finset.card_univ, Fintype.card_sigma]
      calc m = ∑ _j : Fin m, 1 := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∑ j : Fin m, Fintype.card (Fin (G.height j + 1)) := Finset.sum_le_sum fun j _ => by simp
    exact_mod_cast hcard
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hopt :=
    pop_greedy_optimal G P₀ S V A lamMin lamMax Vmax β hdom hS hV hAmeas hSmax hV0 hVmax hβ
  -- Measurability of ω ↦ Robj (lamHat ω) via Lipschitz continuity!
  have hlamHat_meas : ∀ u : Fin m, Measurable (fun ω => lamHat ω u) := fun u =>
    signedEvenAlg_measurable G Finset.univ ((n : ℝ) + 1) S V A.toSampleBimonotone Z hdom
      (fun r j => (hS j).comp (hIID.meas r)) (fun r j => (hV j).comp (hIID.meas r))
      (fun k r lamP _ hlam => hAmeas_rand k r lamP fun w hw => (hlam w hw).1) u 1
  have hRobj_cont : ∀ x : Fin m → ℝ, ∀ ε > 0, ∃ δ > 0,
      ∀ y : Fin m → ℝ, (∀ j, |y j - x j| < δ) → |Robj y - Robj x| < ε := by
    intro x ε hε
    set L : ℝ := VmaxObj * ∑ j : Fin m, K j
    have hL0 : 0 ≤ L := mul_nonneg hVmaxObj0 (Finset.sum_nonneg fun j _ => hK0 j)
    refine ⟨ε / (2 * (L + 1)), by positivity, fun y hy => ?_⟩
    set lo : Fin m → ℝ := fun j => min (x j) (y j)
    set hi : Fin m → ℝ := fun j => max (x j) (y j)
    have hlo_x : ∀ j, lo j ≤ x j := fun j => min_le_left _ _
    have hlo_y : ∀ j, lo j ≤ y j := fun j => min_le_right _ _
    have hx_hi : ∀ j, x j ≤ hi j := fun j => le_max_left _ _
    have hy_hi : ∀ j, y j ≤ hi j := fun j => le_max_right _ _
    have hdiff_hi_lo : Robj hi - Robj lo ≤ VmaxObj * ∑ j : Fin m, K j * (hi j - lo j) :=
      hLip_obj lo hi fun j => le_trans (hlo_x j) (hx_hi j)
    have hsum_lt : VmaxObj * ∑ j : Fin m, K j * (hi j - lo j) ≤ L * (ε / (2 * (L + 1))) := by
      have heach : ∀ j : Fin m, K j * (hi j - lo j) ≤ K j * (ε / (2 * (L + 1))) := by
        intro j
        have hgap : hi j - lo j = |y j - x j| := by
          dsimp only [hi, lo]
          rcases le_total (x j) (y j) with hle | hle
          · rw [max_eq_right hle, min_eq_left hle, abs_of_nonneg (by linarith)]
          · rw [max_eq_left hle, min_eq_right hle, abs_of_nonpos (by linarith)]; ring
        rw [hgap]
        exact mul_le_mul_of_nonneg_left (le_of_lt (hy j)) (hK0 j)
      calc VmaxObj * ∑ j : Fin m, K j * (hi j - lo j)
          ≤ VmaxObj * ∑ j : Fin m, K j * (ε / (2 * (L + 1))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => heach j) hVmaxObj0
        _ = L * (ε / (2 * (L + 1))) := by rw [← Finset.sum_mul]; dsimp only [L]; ring
    have hlt_eps : L * (ε / (2 * (L + 1))) < ε := by
      have h1 : L / (L + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have h2 : L * (ε / (2 * (L + 1))) = (L / (L + 1)) * (ε / 2) := by
        field_simp [show L + 1 ≠ 0 by linarith]
      rw [h2]; nlinarith
    have h1 := hRobj_mono lo x hlo_x
    have h2 := hRobj_mono lo y hlo_y
    have h3 := hRobj_mono x hi hx_hi
    have h4 := hRobj_mono y hi hy_hi
    rw [abs_lt]; exact ⟨by linarith, by linarith⟩
  have hbm_hat : IsBoundedMeasurable (fun ω => Robj (lamHat ω)) :=
    ⟨measurable_continuous_pi_comp hlamHat_meas hRobj_cont, max 0 VmaxObj, fun ω => by
      rw [abs_of_nonneg (hRobj_bound (lamHat ω)).1]
      exact le_trans (hRobj_bound (lamHat ω)).2 (le_max_right _ _)⟩
  -- Define deterministic witness lamTilde j k' = min (lamMax j) (lamStar j + etaReg2 j k')
  set δ : ℝ := 1 / (n : ℝ)
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hδM : δ ≤ M := by
    have h1 : δ ≤ 1 := by dsimp only [δ]; exact div_le_one_of_le₀ (by exact_mod_cast hn) (by
      positivity)
    linarith
  have hMn : M / δ = M * (n : ℝ) := by dsimp only [δ]; field_simp [ne_of_gt hnR]
  set τ := Real.sqrt (2 * logReal (M * (n : ℝ)) / (n : ℝ))
  have hτ0 : 0 ≤ τ := Real.sqrt_nonneg _
  set ε : Fin m → ℝ := fun j => Vmax j * τ
  set η := etaReg2 G Vmax c K ε ((n : ℝ) + 1) ν
  set lamTilde : Fin m → ℕ → ℝ := fun j k' => min (lamMax j) (lamStar j + η j k')
  have hη0 : ∀ j k', 0 ≤ η j k' :=
    fun j k' => by dsimp only [η]; rw [etaReg2_eq]; exact rpowReal_nonneg _
  have hTildeIcc : ∀ j k', lamMin j ≤ lamTilde j k' ∧ lamTilde j k' ≤ lamMax j := fun j k' =>
    ⟨le_min (hdom j) (by linarith [(hopt.1 j).1, hη0 j k']), min_le_left _ _⟩
  -- Key deterministic check: if lamTilde j k' < lamMax j, then popRisk at lamTilde ≤ β j -
  -- (k'+1)δ_j - ε_j!
  have hTildePop : ∀ j k', lamTilde j k' < lamMax j →
      popRisk P₀ S V A (Function.update (fun u => lamTilde u (k' + 1)) j (lamTilde j k')) j ≤
        β j - ((k' : ℝ) + 1) * (Vmax j / ((n : ℝ) + 1)) - ε j := by
    intro j k' hlt
    have hEq_t : lamTilde j k' = lamStar j + η j k' := by
      dsimp only [lamTilde] at hlt ⊢
      rcases le_total (lamMax j) (lamStar j + η j k') with hle | hle
      · rw [min_eq_left hle] at hlt; exact absurd hlt (lt_irrefl _)
      · exact min_eq_right hle
    have hanc_le : ∀ u ∈ G.anc j, lamStar u ≤ lamTilde u (k' + 1) := fun u _ =>
      le_min (hopt.1 u).2 (by linarith [hη0 u (k' + 1)])
    have hanc_gap : ∀ u ∈ G.anc j, lamTilde u (k' + 1) - lamStar u ≤ η u (k' + 1) := fun u _ => by
      have : lamTilde u (k' + 1) ≤ lamStar u + η u (k' + 1) := min_le_right _ _
      linarith
    -- Decompose popRisk(lamTilde_anc, lamTilde j k') ≤ popRisk(lamStar_anc, lamTilde j k') + Vmax
    -- j * P(J_j)
    set Jset := {z : α | A.act j z (fun u => lamTilde u (k' + 1)) ∧ ¬A.act j z lamStar}
    have hJmeas : MeasurableSet Jset := (hAmeas j _).inter (hAmeas j lamStar).compl
    have hpt : ∀ z,
      lossOf (A.act j z (fun u => lamTilde u (k' + 1))) (S z j) (lamTilde j k') (V z j) ≤
        lossOf (A.act j z lamStar) (S z j) (lamTilde j k') (V z j) + Vmax j * indSet Jset z := by
      intro z; unfold lossOf indSet
      by_cases h1 : A.act j z lamStar
      · have h2 : A.act j z (fun u => lamTilde u (k' + 1)) := A.mono j z _ _ hanc_le h1
        simp [Jset, h1, h2]
      · by_cases h2 : A.act j z (fun u => lamTilde u (k' + 1))
        · simp only [Jset, h1, h2, false_and, ↓reduceIte, zero_add, not_false_eq_true, and_self,
            mul_one, Set.mem_ofPred_eq]
          split_ifs <;> linarith [hVmax z j, hVmax0 j]
        · simp [Jset, h1, h2]
    have hbm_L1 :
      IsBoundedMeasurable (fun z =>
      lossOf (A.act j z (fun u => lamTilde u (k' + 1))) (S z j) (lamTilde j k') (V z j)) := by
      refine ⟨?_, max 0 (Vmax j), fun z => by
        rw [abs_of_nonneg (lossOf_nonneg (hV0 z j))];
          exact le_trans (lossOf_le (hV0 z j) (hVmax z j)) (le_max_right _ _)⟩
      unfold lossOf
      let : DecidablePred (fun z =>
        A.act j z (fun u => lamTilde u (k' + 1)) ∧ lamTilde j k' < S z j) :=
        fun _ => Classical.propDecidable _
      exact measurable_ite_real
        ((hAmeas j _).inter (measurableSet_lt_real measurable_const (hS j))) (hV j) measurable_const
    have hbm_L2 :
      IsBoundedMeasurable (fun z => lossOf (A.act j z lamStar) (S z j) (lamTilde j k') (V z j)) :=
      by
      refine ⟨?_, max 0 (Vmax j), fun z => by
        rw [abs_of_nonneg (lossOf_nonneg (hV0 z j))];
          exact le_trans (lossOf_le (hV0 z j) (hVmax z j)) (le_max_right _ _)⟩
      unfold lossOf
      let : DecidablePred (fun z => A.act j z lamStar ∧ lamTilde j k' < S z j) :=
        fun _ => Classical.propDecidable _
      exact measurable_ite_real
        ((hAmeas j _).inter (measurableSet_lt_real measurable_const (hS j))) (hV j) measurable_const
    have hE_le :=
      P₀.E_mono hbm_L1 (hbm_L2.add ((IsBoundedMeasurable.indSet hJmeas).smul (Vmax j))) hpt
    rw [P₀.E_add hbm_L2 ((IsBoundedMeasurable.indSet hJmeas).smul (Vmax j)),
      P₀.E_smul (Vmax j) (IsBoundedMeasurable.indSet hJmeas)] at hE_le
    have hJlip : P₀.prob Jset ≤ ∑ u ∈ G.anc j, K u * η u (k' + 1) :=
      le_trans (hLip_anc j lamStar (fun u => lamTilde u (k' + 1)) hanc_le)
        (Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hanc_gap u hu) (hK0 u))
    have hHol := hHolder j (lamTilde j k') (by linarith [hη0 j k']) (hTildeIcc j k').2
    rw [hEq_t] at hHol
    have hsub_eq : lamStar j + η j k' - lamStar j = η j k' := by ring
    rw [hsub_eq] at hHol
    -- Compute c j * (η j k')^ν = (k'+1)δ_j + ε_j + Vmax j * ∑ K_u η_u(k'+1)!
    have hη_pow : c j * rpowReal (η j k') ν =
        ((k' : ℝ) + 1) * (Vmax j / ((n : ℝ) + 1)) + ε j + Vmax j * ∑ u ∈ G.anc j,
          K u * η u (k' + 1) := by
      have harg0 : 0 ≤ (((k' : ℝ) + 1) * (Vmax j / ((n : ℝ) + 1)) + ε j +
          Vmax j * ∑ u ∈ G.anc j, K u * η u (k' + 1)) / c j :=
        div_nonneg (add_nonneg (add_nonneg (mul_nonneg (by
          positivity) (div_nonneg (hVmax0 j) (le_of_lt hNpos)))
          (mul_nonneg (hVmax0 j) hτ0))
          (mul_nonneg (hVmax0 j) (Finset.sum_nonneg fun u _ =>
            mul_nonneg (hK0 u) (hη0 u (k' + 1)))))
          (le_of_lt (hc j))
      dsimp only [η]
      rw [etaReg2_eq, rpowReal_inv_cancel harg0 hν_pos, mul_div_cancel₀ _ (ne_of_gt (hc j))]
    rw [popRisk_update_eq]
    rw [popRisk_update_eq] at hHol
    unfold popRisk at hHol
    unfold ProbSpace.prob at hJlip
    have hmul := mul_le_mul_of_nonneg_left hJlip (hVmax0 j)
    have hfeas : P₀.E (fun z => lossOf (A.act j z lamStar) (S z j) (lamStar j) (V z j)) ≤ β j :=
      hopt.2.1 j
    rw [hEq_t]
    rw [hEq_t] at hE_le
    dsimp only [lamStar] at hE_le hHol hfeas ⊢
    linarith
  -- Apply Lemma L6.6 to bound η j 0 uniformly
  have hη_bound : ∀ j : Fin m, η j 0 ≤
      reg2Const Mstar ν G.graphDepth * max r_n (rpowReal r_n (1 / ν ^ (G.graphDepth + 1))) := by
    intro j
    have hr0 : 0 ≤ r_n := by dsimp only [r_n]; positivity
    have hstep := regime2_perturbation_bound G hNpos hν hr0 hVmax0 hc hK0
      (fun u => mul_nonneg (hVmax0 u) hτ0)
      (fun u k' hk => by
        have hku : (k' : ℝ) + 1 ≤ (G.graphDepth : ℝ) + 1 := by
          have : k' ≤ G.graphDepth := le_trans hk (G.height_le_graphDepth u)
          exact_mod_cast Nat.add_le_add_right this 1
        have h1 : ((k' : ℝ) + 1) / ((n : ℝ) + 1) ≤ ((G.graphDepth : ℝ) + 1) / ((n : ℝ) + 1) :=
          div_le_div_of_nonneg_right hku (le_of_lt hNpos)
        have h2 : ε u / max 1 (Vmax u) ≤ τ := by
          dsimp only [ε]
          have hle1 : Vmax u / max 1 (Vmax u) ≤ 1 := by
            rw [div_le_one (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]; exact le_max_right _ _
          have : Vmax u * τ / max 1 (Vmax u) = (Vmax u / max 1 (Vmax u)) * τ := by ring
          rw [this]; nlinarith
        dsimp only [r_n]; linarith)
      (fun u k' hk => by
        have hku : (k' : ℝ) + 1 ≤ (G.graphDepth : ℝ) + 1 := by
          have : k' ≤ G.graphDepth := le_trans hk (G.height_le_graphDepth u)
          exact_mod_cast Nat.add_le_add_right this 1
        have h1 : ((k' : ℝ) + 1) / ((n : ℝ) + 1) ≤ ((G.graphDepth : ℝ) + 1) / ((n : ℝ) + 1) :=
          div_le_div_of_nonneg_right hku (le_of_lt hNpos)
        dsimp only [ε, r_n]
        have : ((k' : ℝ) + 1) * (Vmax u / ((n : ℝ) + 1)) + Vmax u * τ =
            Vmax u * (τ + ((k' : ℝ) + 1) / ((n : ℝ) + 1)) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left (by linarith) (hVmax0 u))
      hM1 hM_dom j 0 (Nat.zero_le _)
    have hdj : G.depth j ≤ G.graphDepth := G.depth_le_graphDepth j
    have hC_le : reg2Const Mstar ν (G.depth j) ≤ reg2Const Mstar ν G.graphDepth :=
      reg2Const_mono hM1 hν hdj
    have hmax_le : max r_n (rpowReal r_n (1 / ν ^ (G.depth j + 1))) ≤
        max r_n (rpowReal r_n (1 / ν ^ (G.graphDepth + 1))) := by
      rcases le_total r_n 1 with hr1 | hr1
      · have hexp_le : 1 / ν ^ (G.graphDepth + 1) ≤ 1 / ν ^ (G.depth j + 1) :=
          one_div_le_one_div_of_le (pow_pos hν_pos _)
            (pow_le_pow_right₀ hν (Nat.add_le_add_right hdj 1))
        exact max_le_max_left r_n
          (rpowReal_le_rpowReal_of_exponent_ge hr0 hr1 (one_div_pos.mpr (pow_pos hν_pos _)) hexp_le)
      · have h1 : rpowReal r_n (1 / ν ^ (G.depth j + 1)) ≤ r_n := by
          have hexp1 : 1 / ν ^ (G.depth j + 1) ≤ 1 :=
            (div_le_one (pow_pos hν_pos (G.depth j + 1))).mpr (one_le_pow₀ hν)
          have := rpowReal_le_rpowReal_of_exponent_le hr1 hexp1
          rwa [rpowReal_one_self hr0] at this
        have h2 : rpowReal r_n (1 / ν ^ (G.graphDepth + 1)) ≤ r_n := by
          have hexp2 : 1 / ν ^ (G.graphDepth + 1) ≤ 1 :=
            (div_le_one (pow_pos hν_pos (G.graphDepth + 1))).mpr (one_le_pow₀ hν)
          have := rpowReal_le_rpowReal_of_exponent_le hr1 hexp2
          rwa [rpowReal_one_self hr0] at this
        rw [max_eq_left h1, max_eq_left h2]
    exact le_trans hstep (mul_le_mul hC_le hmax_le (le_trans hr0 (le_max_left _ _))
      (by linarith [reg2Const_ge_one hM1 hν G.graphDepth]))
  -- Scalar Hoeffding union over the M active (j, k') witnesses!
  set B0 := VmaxObj * ((∑ j : Fin m, K j) * reg2Const Mstar ν G.graphDepth *
      max r_n (rpowReal r_n (1 / ν ^ (G.graphDepth + 1))))
  set BadUp : Set Ω := ⋃ p : MultiLevelIdx G,
    {ω | Vmax p.1 * τ < (∑ r : Fin n,
      (lossOf (A.act p.1 (Z ω r) (fun u =>
        lamTilde u (p.2.val + 1))) (S (Z ω r) p.1) (lamTilde p.1 p.2.val) (V (Z ω r) p.1) -
        P₀.E (fun z =>
          lossOf (A.act p.1 z (fun u =>
          lamTilde u (p.2.val + 1))) (S z p.1) (lamTilde p.1 p.2.val) (V z p.1)))) / (n : ℝ)}
  have hBadUp_meas : MeasurableSet BadUp :=
    MeasurableSet.iUnion fun p => by
      have hsum : Measurable (fun ω => (∑ r : Fin n,
          (lossOf (A.act p.1 (Z ω r) (fun u =>
            lamTilde u (p.2.val + 1))) (S (Z ω r) p.1) (lamTilde p.1 p.2.val) (V (Z ω r) p.1) -
            P₀.E (fun z =>
              lossOf (A.act p.1 z (fun u =>
              lamTilde u (p.2.val + 1))) (S z p.1) (lamTilde p.1 p.2.val) (V z p.1)))) /
                (n : ℝ)) := by
        have h1 : Measurable (fun ω => ∑ r : Fin n,
            (lossOf (A.act p.1 (Z ω r) (fun u =>
              lamTilde u (p.2.val + 1))) (S (Z ω r) p.1) (lamTilde p.1 p.2.val) (V (Z ω r) p.1) -
              P₀.E (fun z =>
                lossOf (A.act p.1 z (fun u =>
                lamTilde u (p.2.val + 1))) (S z p.1) (lamTilde p.1 p.2.val) (V z p.1)))) :=
          measurable_finset_sum_real Finset.univ fun r _ => by
            refine measurable_sub_real ?_ measurable_const
            unfold lossOf
            have hm :
              MeasurableSet {z : α | A.act p.1 z (fun u => lamTilde u (p.2.val + 1)) ∧
              lamTilde p.1 p.2.val < S z p.1} :=
              (hAmeas p.1 _).inter (measurableSet_lt_real measurable_const (hS p.1))
            let : DecidablePred (fun z =>
              A.act p.1 z (fun u => lamTilde u (p.2.val + 1)) ∧ lamTilde p.1 p.2.val < S z p.1) :=
              fun _ => Classical.propDecidable _
            exact (measurable_ite_real hm (hV p.1) measurable_const).comp (hIID.meas r)
        simpa [div_eq_mul_inv, mul_comm] using measurable_const_mul_real ((n : ℝ)⁻¹) h1
      exact measurableSet_lt_real measurable_const hsum
  have hBadUp_le : P.prob BadUp ≤ 1 / (n : ℝ) := by
    have h := scalar_hoeffding_union_upper (s := (Finset.univ : Finset (MultiLevelIdx G)))
      (X := fun p z =>
        lossOf (A.act p.1 z (fun u =>
        lamTilde u (p.2.val + 1))) (S z p.1) (lamTilde p.1 p.2.val) (V z p.1))
      (V := fun p => Vmax p.1) (δ := δ) (M' := M) hn hIID hδ0 hδM le_rfl
      (fun p _ => ⟨by
        unfold lossOf
        let : DecidablePred (fun z =>
          A.act p.1 z (fun u => lamTilde u (p.2.val + 1)) ∧ lamTilde p.1 p.2.val < S z p.1) :=
          fun _ => Classical.propDecidable _
        exact measurable_ite_real
          ((hAmeas p.1 _).inter (measurableSet_lt_real measurable_const (hS p.1))) (hV p.1)
          measurable_const,
        max 0 (Vmax p.1), fun z => by
          rw [abs_of_nonneg (lossOf_nonneg (hV0 z p.1))]
          exact le_trans (lossOf_le (hV0 z p.1) (hVmax z p.1)) (le_max_right _ _)⟩)
      (fun p _ z => lossOf_nonneg (hV0 z p.1))
      (fun p _ z => lossOf_le (hV0 z p.1) (hVmax z p.1))
      (fun p _ => hVmax0 p.1)
    rw [hMn] at h
    simpa [BadUp, τ, δ] using h
  have hpt_exp : ∀ ω, Robj (lamHat ω) - Robj lamStar ≤ B0 + VmaxObj * indSet BadUp ω := by
    intro ω
    by_cases hbad : ω ∈ BadUp
    · unfold indSet; simp only [hbad, ↓reduceIte, mul_one]
      have hB0_nonneg : 0 ≤ B0 := by
        dsimp only [B0]
        refine mul_nonneg hVmaxObj0 (mul_nonneg (mul_nonneg (Finset.sum_nonneg fun j _ => hK0 j)
          (by linarith [reg2Const_ge_one hM1 hν G.graphDepth])) (le_trans (by
                dsimp only [r_n]; positivity) (le_max_left _ _)))
      linarith [(hRobj_bound (lamHat ω)).2, (hRobj_bound lamStar).1]
    · unfold indSet; simp only [hbad, ↓reduceIte, mul_zero, add_zero]
      have hUp : ∀ j : Fin m, lamHat ω j ≤ lamTilde j 0 := fun j => by
        have hdom_u := witness_domination_upper G P₀ S V A hn hdom hV0 lamTilde
          (fun u k' _ => hTildeIcc u k') (fun u k' _ hlt => hTildePop u k' hlt)
          (Z ω) (fun p => by
            dsimp only
            have hnp : ¬(Vmax p.1 * τ < _) := fun hlt => hbad (Set.mem_iUnion.mpr ⟨p, hlt⟩)
            rw [popRisk_update_eq]; exact not_lt.mp hnp)
          ⟨j, ⟨0, Nat.succ_pos _⟩⟩
        simpa [lamHat] using hdom_u
      have h1 : Robj (fun j => lamTilde j 0) - Robj lamStar ≤
          VmaxObj * ∑ j : Fin m, K j * (lamTilde j 0 - lamStar j) :=
        hLip_obj lamStar (fun j => lamTilde j 0) fun j => le_min (hopt.1 j).2 (by
          linarith [hη0 j 0])
      have h2 : ∑ j : Fin m, K j * (lamTilde j 0 - lamStar j) ≤
          (∑ j : Fin m, K j) * (reg2Const Mstar ν G.graphDepth *
            max r_n (rpowReal r_n (1 / ν ^ (G.graphDepth + 1)))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hK0 j)
        exact le_trans (by
          have : lamTilde j 0 ≤ lamStar j + η j 0 := min_le_right _ _; linarith) (hη_bound j)
      have h3 : Robj (fun j => lamTilde j 0) - Robj lamStar ≤ B0 :=
        le_trans h1 (by
          dsimp only [B0]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hVmaxObj0)
      linarith [hRobj_mono _ _ hUp]
  have hE_le := P.E_mono (hbm_hat.sub (IsBoundedMeasurable.const (Robj lamStar)))
    ((IsBoundedMeasurable.const B0).add ((IsBoundedMeasurable.indSet hBadUp_meas).smul VmaxObj))
      hpt_exp
  rw [P.E_sub hbm_hat (IsBoundedMeasurable.const _), P.E_const,
    P.E_add (IsBoundedMeasurable.const B0) ((IsBoundedMeasurable.indSet hBadUp_meas).smul VmaxObj),
    P.E_const, P.E_smul VmaxObj (IsBoundedMeasurable.indSet hBadUp_meas)] at hE_le
  have hmul := mul_le_mul_of_nonneg_left hBadUp_le hVmaxObj0
  unfold ProbSpace.prob at hmul
  dsimp only [B0] at hE_le
  linarith

end PopulationAndNearOptimality

/-!
## Section 8: Formal Source-Paper Refutations & Sharp Boundary Counterexamples (Props E1–E6)

All finite rational witnesses below are verified strictly via elementary tactics (`norm_num`,
`linarith`, `fin_cases`, `omega`) with zero `native_decide`.
-/

section RefutationsAndSeparations

/-- Clean subset lower bound for `evalRisk` on finite witnesses (avoids case-splitting). -/
lemma evalRisk_ge_of_subset {ι : Type*} (I J : Finset ι) (s w : ι → ℝ) (c lam : ℝ)
    (hJI : J ⊆ I) (hw0 : ∀ r ∈ I, 0 ≤ w r) (hgt : ∀ r ∈ J, lam < s r) :
    c + ∑ r ∈ J, w r ≤ evalRisk I s w c lam := by
  unfold evalRisk
  have h1 : ∑ r ∈ J, w r = ∑ r ∈ J, (if lam < s r then w r else 0) :=
    Finset.sum_congr rfl fun r hr => by rw [ite_eq_left (hgt r hr)]
  rw [h1]
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun r => if lam < s r then w r else 0) hJI
    (fun r hr _ => by
      split_ifs
      · exact hw0 r hr
      · exact le_rfl)
  linarith

/-- Canonical 3-node chain DAG `0 → 1 → 2` (`D = 2`). -/
def chain3DAG : DAG 3 where
  pa := fun j => match j with
    | ⟨0, _⟩ => ∅
    | ⟨1, _⟩ => {⟨0, by omega⟩}
    | ⟨2, _⟩ => {⟨1, by omega⟩}
  topo := by
    intro j u hu
    fin_cases j
    · simp at hu
    · simp only [Finset.mem_singleton] at hu; subst hu; decide
    · simp only [Finset.mem_singleton] at hu; subst hu; decide

/-- Direct-parent (Class III, non-recursive) monotone activation on `chain3DAG`:
    `A_0 = True`, `A_1(lam) = (S_0 ≤ lam_0)`, `A_2(lam) = (S_1 ≤ lam_1)`. -/
def dpChain3Act {ι : Type*} (S : ι → Fin 3 → ℝ) : MonotoneActivation chain3DAG ι where
  actSet := fun j i => {lam | match j with
    | ⟨0, _⟩ => True
    | ⟨1, _⟩ => S i ⟨0, by omega⟩ ≤ lam ⟨0, by omega⟩
    | ⟨2, _⟩ => S i ⟨1, by omega⟩ ≤ lam ⟨1, by omega⟩}
  local_anc := by
    intro j i lam₁ lam₂ h
    fin_cases j
    · exact Iff.rfl
    · have h0 : (⟨0, by omega⟩ : Fin 3) ∈ chain3DAG.anc ⟨1, by omega⟩ :=
        chain3DAG.pa_subset_anc ⟨1, by omega⟩ (by simp [chain3DAG])
      simp only [Set.mem_ofPred_eq]; rw [h ⟨0, by omega⟩ h0]
    · have h1 : (⟨1, by omega⟩ : Fin 3) ∈ chain3DAG.anc ⟨2, by omega⟩ :=
        chain3DAG.pa_subset_anc ⟨2, by omega⟩ (by simp [chain3DAG])
      simp only [Set.mem_ofPred_eq]; rw [h ⟨1, by omega⟩ h1]
  mono := by
    intro j i lam₁ lam₂ h
    fin_cases j
    · intro _; trivial
    · have h0 : (⟨0, by omega⟩ : Fin 3) ∈ chain3DAG.anc ⟨1, by omega⟩ :=
        chain3DAG.pa_subset_anc ⟨1, by omega⟩ (by simp [chain3DAG])
      intro hs; exact le_trans hs (h ⟨0, by omega⟩ h0)
    · have h1 : (⟨1, by omega⟩ : Fin 3) ∈ chain3DAG.anc ⟨2, by omega⟩ :=
        chain3DAG.pa_subset_anc ⟨2, by omega⟩ (by simp [chain3DAG])
      intro hs; exact le_trans hs (h ⟨1, by omega⟩ h1)

/-- **Prop E1a (`joshi_lemma59_refutation`)**: Exact 2-point refutation of Lemma 5.9 / Appendix D.5
    of Joshi et al. (`arXiv:2512.24587v1`). With `n = 1` (`N = 2`), `S = ![1, 0]`, `V = ![1, 1]`
    (`Vmin = Vmax = 1`), `Λ = [0, 2]`, `β = 1/2`:
    - Joshi et al.'s buggy shift `δ_buggy = (Vmax - Vmin)/2 = 0` gives
      `U_1^+(z_{-1}; 1/2) = 1 > 0 = U_1^{sym}(z; 1/2 - 0)`, refuting `U^+ ≤ U^{sym}`.
    - Our repaired shift `δ_rep = Vmax / 2 = 1/2` restores `U_1^+(z_{-1}; 1/2) = 1 ≤ 1 =
      U_1^{sym}(z; 0)`. -/
theorem joshi_lemma59_refutation :
    let S : Fin 2 → ℝ := ![1, 0]
    let V : Fin 2 → ℝ := ![1, 1]
    let Vmin : ℝ := 1
    let Vmax : ℝ := 1
    let β : ℝ := 1 / 2
    let δ_buggy : ℝ := (Vmax - Vmin) / 2
    let δ_rep : ℝ := Vmax / 2
    let U_plus : ℝ := genInv (Finset.univ.erase (1 : Fin 2)) S (fun r => V r / 2) (Vmax / 2) 0 2 β
    let U_sym_buggy : ℝ := genInv Finset.univ S (fun r => V r / 2) 0 0 2 (β - δ_buggy)
    let U_sym_rep : ℝ := genInv Finset.univ S (fun r => V r / 2) 0 0 2 (β - δ_rep)
    U_sym_buggy < U_plus ∧ U_plus ≤ U_sym_rep := by
  intro S V Vmin Vmax β δ_buggy δ_rep U_plus U_sym_buggy U_sym_rep
  have hU_plus_eq : U_plus = 1 := by
    apply le_antisymm
    · refine genInv_le_of_eval_le (by norm_num) (by norm_num) ?_
      simp [evalRisk, Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_two, S, V, Vmax, β]
    · by_contra hlt; push Not at hlt
      have hev := eval_genInv_le_of_lt_lamMax (lt_trans hlt (by norm_num : (1 : ℝ) < 2))
      have h0 : U_plus < S 0 := by simpa [S] using hlt
      have hsum : (∑ r ∈ Finset.univ.erase (1 : Fin 2), if U_plus < S r then V r / 2 else 0) =
        1 / 2 := by
        have hsing : (Finset.univ.erase (1 : Fin 2)) = {0} := by ext r; fin_cases r <;> simp
        rw [hsing, Finset.sum_singleton, ite_eq_left h0]; simp [V]
      unfold evalRisk at hev
      dsimp only [U_plus] at hsum
      rw [hsum] at hev
      dsimp only [Vmax, β] at hev; linarith
  have hU_buggy_eq : U_sym_buggy = 0 := by
    apply le_antisymm
    · refine genInv_le_of_eval_le (by norm_num) (by norm_num) ?_
      simp [evalRisk, Fin.sum_univ_two, S, V, β, δ_buggy, Vmax, Vmin]
    · exact (genInv_mem_Icc _ _ _ _ (by norm_num : (0 : ℝ) ≤ 2) _).1
  have hU_rep_ge : 1 ≤ U_sym_rep := by
    by_contra hlt; push Not at hlt
    have hev := eval_genInv_le_of_lt_lamMax (lt_trans hlt (by norm_num : (1 : ℝ) < 2))
    have h0 : U_sym_rep < S 0 := by simpa [S] using hlt
    unfold evalRisk at hev
    rw [Fin.sum_univ_two, ite_eq_left h0] at hev
    split_ifs at hev <;> simp [V, β, δ_rep, Vmax] at hev <;> linarith
  rw [hU_plus_eq, hU_buggy_eq]
  exact ⟨by norm_num, hU_rep_ge⟩

/-- **Prop E1b (`joshi_buggy_delta_strict_Vmin_fail`)**: Strict `0 < Vmin < Vmax` (`δ_buggy > 0`)
    end-to-end LOO risk failure of Joshi et al.'s `(Vmax - Vmin)/(n+1)` shift on a 5-point
    Direct-Parent chain `0 → 1 → 2` (`Vmin = 9/10 < 1 = Vmax`, `δ_buggy = 1/50 > 0`):
    - Buggy `δ_buggy` yields exact LOO risk `≥ 2/5 > 1/5 = β_2` (FAIL!);
    - Repaired `multiLevelAlg` (`δ = Vmax / 5`) achieves LOO risk `≤ 1/5 = β_2` (PASS). -/
theorem joshi_buggy_delta_strict_Vmin_fail :
    let S : Fin 5 → Fin 3 → ℝ := ![![3, 1, 5], ![3, 4, 4], ![1, 1, 4], ![2, 2, 6], ![3, 4, 2]]
    let V : Fin 5 → Fin 3 → ℝ :=
      ![![1, 1, 1], ![1, 1, 1], ![1, 1, 1], ![1, 1, 1], ![9 / 10, 9 / 10, 9 / 10]]
    let Vmin : Fin 3 → ℝ := fun _ => 9 / 10
    let Vmax : Fin 3 → ℝ := fun _ => 1
    let lamMin : Fin 3 → ℝ := fun _ => 0
    let lamMax : Fin 3 → ℝ := fun _ => 10
    let β : Fin 3 → ℝ := ![7 / 10, 9 / 20, 1 / 5]
    let δb : Fin 3 → ℝ := fun j => (Vmax j - Vmin j) / 5
    let A := dpChain3Act S
    -- Buggy MultiLevel using δb = (Vmax - Vmin)/5:
    let l0_b : Fin 5 → ℕ → ℝ := fun i s =>
      genInv (Finset.univ.erase i) (fun r => S r 0) (fun r =>
        V r 0 / 5) (Vmax 0 / 5) 0 10 (β 0 - (s : ℝ) * δb 0)
    let l1_b : Fin 5 → ℕ → ℝ := fun i s =>
      genInv (Finset.univ.erase i) (fun r => S r 1)
        (fun r =>
          iteZero (S r 0 ≤ l0_b i (s + 1)) (V r 1 / 5)) (Vmax 1 / 5) 0 10 (β 1 - (s : ℝ) * δb 1)
    let l2_b : Fin 5 → ℝ := fun i =>
      genInv (Finset.univ.erase i) (fun r => S r 2)
        (fun r => iteZero (S r 1 ≤ l1_b i 1) (V r 2 / 5)) (Vmax 2 / 5) 0 10 (β 2)
    -- Strict hypotheses hold, buggy δb violates β_2, repaired multiLevelAlg controls β_2:
    (∀ j, 0 < Vmin j ∧ Vmin j < Vmax j) ∧
    (∀ i j, Vmin j ≤ V i j ∧ V i j ≤ Vmax j) ∧
    (β 2 < (∑ i : Fin 5, lossOf (S i 1 ≤ l1_b i 0) (S i 2) (l2_b i) (V i 2)) / 5) ∧
    ((∑ i : Fin 5,
        let lamHat :=
          fun u => multiLevelAlg chain3DAG (Finset.univ.erase i) 5 S V A lamMin lamMax Vmax β u 1
        lossOf (A.act 2 i lamHat) (S i 2) (lamHat 2) (V i 2)) / 5 ≤ β 2) := by
  intro S V Vmin Vmax lamMin lamMax β δb A l0_b l1_b l2_b
  have hV0 : ∀ i j, 0 ≤ V i j :=
    fun i j => by fin_cases i <;> fin_cases j <;> (dsimp only [V]; norm_num)
  have hVmax : ∀ i j, V i j ≤ Vmax j :=
    fun i j => by fin_cases i <;> fin_cases j <;> (dsimp only [V, Vmax]; norm_num)
  have hSmax : ∀ i j, S i j ≤ lamMax j :=
    fun i j => by fin_cases i <;> fin_cases j <;> (dsimp only [S, lamMax]; norm_num)
  refine ⟨fun j => by norm_num [Vmin, Vmax],
    fun i j => by fin_cases i <;> fin_cases j <;> (dsimp only [V, Vmin, Vmax]; norm_num), ?_, ?_⟩
  · -- Prove L_2(0) = 1 and L_2(3) = 1 (and all L_2(i) ≥ 0), so sum/5 ≥ 2/5 > 1/5 = β 2!
    have hset0 : (Finset.univ.erase (0 : Fin 5)) = {1, 2, 3, 4} := by ext r; fin_cases r <;> simp
    have hset3 : (Finset.univ.erase (3 : Fin 5)) = {0, 1, 2, 4} := by ext r; fin_cases r <;> simp
    -- Point i = 0:
    have hl0_0 : ∀ s : ℕ, s ≤ 2 → l0_b 0 s = 2 := by
      intro s hs
      have hsR : (s : ℝ) ≤ 2 := by exact_mod_cast hs
      have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      apply le_antisymm
      · refine genInv_le_of_eval_le (by norm_num) (by norm_num) ?_
        unfold evalRisk; rw [hset0]
        simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
          S, V, Vmax, Vmin, β, δb]; norm_num; linarith
      · by_contra hlt; push Not at hlt
        have hev := eval_genInv_le_of_lt_lamMax (lt_trans hlt (by norm_num : (2 : ℝ) < 10))
        have hlo :=
          evalRisk_ge_of_subset (Finset.univ.erase (0 : Fin 5)) ({1, 3, 4} : Finset (Fin 5))
          (fun r => S r 0) (fun r => V r 0 / 5) (Vmax 0 / 5) (l0_b 0 s)
          (by rw [hset0]; intro r hr; simp at hr ⊢; tauto)
          (fun r _ => div_nonneg (hV0 r 0) (by norm_num))
          (fun r hr => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl | rfl
            · exact lt_of_lt_of_le hlt (by simp [S]; norm_num)
            · exact lt_of_lt_of_le hlt (by simp [-Matrix.cons_val, Matrix.cons_val_three, S])
            · exact lt_of_lt_of_le hlt (by
                simp [-Matrix.cons_val, Matrix.cons_val_four, S]; norm_num))
        have hsum : Vmax 0 / 5 + ∑ r ∈ ({1, 3, 4} : Finset (Fin 5)), V r 0 / 5 = 39 / 50 := by
          simp [-Matrix.cons_val, Matrix.cons_val_three, Matrix.cons_val_four, V, Vmax]; norm_num
        have hβ_le : β 0 - (s : ℝ) * δb 0 ≤ 7 / 10 := by
          have hβ0 : β 0 = 7 / 10 := by simp [β]
          rw [hβ0]; dsimp only [δb, Vmax, Vmin]; linarith
        dsimp only [l0_b] at hlo
        linarith
    have hl1_0 : ∀ s : ℕ, s ≤ 1 → l1_b 0 s = 1 := by
      intro s hs
      have hsR : (s : ℝ) ≤ 1 := by exact_mod_cast hs
      have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      have hl0_eq : l0_b 0 (s + 1) = 2 := hl0_0 (s + 1) (by omega)
      apply le_antisymm
      · refine genInv_le_of_eval_le (by norm_num) (by norm_num) ?_
        unfold evalRisk; rw [hset0]
        simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
          hl0_eq, iteZero, S, V, Vmax, Vmin, β, δb]; norm_num; linarith
      · by_contra hlt; push Not at hlt
        have hev := eval_genInv_le_of_lt_lamMax (lt_trans hlt (by norm_num : (1 : ℝ) < 10))
        have hlo := evalRisk_ge_of_subset (Finset.univ.erase (0 : Fin 5)) ({2, 3} : Finset (Fin 5))
          (fun r => S r 1) (fun r =>
            iteZero (S r 0 ≤ l0_b 0 (s + 1)) (V r 1 / 5)) (Vmax 1 / 5) (l1_b 0 s)
          (by rw [hset0]; intro r hr; simp at hr ⊢; tauto)
          (fun r _ => by
            unfold iteZero
            split_ifs
            · exact div_nonneg (hV0 r 1) (by norm_num)
            · exact le_rfl)
          (fun r hr => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl <;> exact lt_of_lt_of_le hlt (by
              simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, S]))
        have hsum : Vmax 1 / 5 + ∑ r ∈ ({2, 3} : Finset (Fin 5)),
          iteZero (S r 0 ≤ l0_b 0 (s + 1)) (V r 1 / 5) = 3 / 5 := by
          rw [hl0_eq];
            simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, iteZero, S, V,
            Vmax]; norm_num
        have hβ_le : β 1 - (s : ℝ) * δb 1 ≤ 9 / 20 := by
          have hβ1 : β 1 = 9 / 20 := by simp [β]
          rw [hβ1]; dsimp only [δb, Vmax, Vmin]; linarith
        dsimp only [l1_b] at hlo
        linarith
    have hl2_0 : l2_b 0 ≤ 4 := by
      refine genInv_le_of_eval_le (by norm_num) (by norm_num) ?_
      unfold evalRisk; rw [hset0]
      simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
        hl1_0 1 le_rfl, iteZero, S, V, Vmax, β]
    have hL0 : lossOf (S 0 1 ≤ l1_b 0 0) (S 0 2) (l2_b 0) (V 0 2) = 1 := by
      unfold lossOf
      have ha : S 0 1 ≤ l1_b 0 0 := by rw [hl1_0 0 (Nat.zero_le _)]; simp [S]
      have hb : l2_b 0 < S 0 2 := lt_of_le_of_lt hl2_0 (by simp [S]; norm_num)
      rw [ite_eq_left ⟨ha, hb⟩]; simp [V]
    -- Point i = 3:
    have hl0_3 : ∀ s : ℕ, s ≤ 2 → l0_b 3 s = 3 := by
      intro s hs
      have hsR : (s : ℝ) ≤ 2 := by exact_mod_cast hs
      have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      apply le_antisymm
      · refine genInv_le_of_eval_le (by norm_num) (by norm_num) ?_
        unfold evalRisk; rw [hset3]
        simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_four, S, V, Vmax, Vmin, β,
          δb]; norm_num; linarith
      · by_contra hlt; push Not at hlt
        have hev := eval_genInv_le_of_lt_lamMax (lt_trans hlt (by norm_num : (3 : ℝ) < 10))
        have hlo :=
          evalRisk_ge_of_subset (Finset.univ.erase (3 : Fin 5)) ({0, 1, 4} : Finset (Fin 5))
          (fun r => S r 0) (fun r => V r 0 / 5) (Vmax 0 / 5) (l0_b 3 s)
          (by rw [hset3]; intro r hr; simp at hr ⊢; tauto)
          (fun r _ => div_nonneg (hV0 r 0) (by norm_num))
          (fun r hr => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl | rfl <;> exact lt_of_lt_of_le hlt (by
              simp [-Matrix.cons_val, Matrix.cons_val_four, S]))
        have hsum : Vmax 0 / 5 + ∑ r ∈ ({0, 1, 4} : Finset (Fin 5)), V r 0 / 5 = 39 / 50 := by
          simp [-Matrix.cons_val, Matrix.cons_val_four, V, Vmax]; norm_num
        have hβ_le : β 0 - (s : ℝ) * δb 0 ≤ 7 / 10 := by
          have hβ0 : β 0 = 7 / 10 := by simp [β]
          rw [hβ0]; dsimp only [δb, Vmax, Vmin]; linarith
        dsimp only [l0_b] at hlo
        linarith
    have hl1_3 : ∀ s : ℕ, s ≤ 1 → l1_b 3 s = 4 := by
      intro s hs
      have hsR : (s : ℝ) ≤ 1 := by exact_mod_cast hs
      have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      have hl0_eq : l0_b 3 (s + 1) = 3 := hl0_3 (s + 1) (by omega)
      apply le_antisymm
      · refine genInv_le_of_eval_le (by norm_num) (by norm_num) ?_
        unfold evalRisk; rw [hset3]
        simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_four, hl0_eq, iteZero, S, V,
          Vmax, Vmin, β, δb]; norm_num; linarith
      · by_contra hlt; push Not at hlt
        have hev := eval_genInv_le_of_lt_lamMax (lt_trans hlt (by norm_num : (4 : ℝ) < 10))
        have hlo := evalRisk_ge_of_subset (Finset.univ.erase (3 : Fin 5)) ({1, 4} : Finset (Fin 5))
          (fun r => S r 1) (fun r =>
            iteZero (S r 0 ≤ l0_b 3 (s + 1)) (V r 1 / 5)) (Vmax 1 / 5) (l1_b 3 s)
          (by rw [hset3]; intro r hr; simp at hr ⊢; tauto)
          (fun r _ => by
            unfold iteZero
            split_ifs
            · exact div_nonneg (hV0 r 1) (by norm_num)
            · exact le_rfl)
          (fun r hr => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl <;> exact lt_of_lt_of_le hlt (by
              simp [-Matrix.cons_val, Matrix.cons_val_four, S]))
        have hsum : Vmax 1 / 5 + ∑ r ∈ ({1, 4} : Finset (Fin 5)),
          iteZero (S r 0 ≤ l0_b 3 (s + 1)) (V r 1 / 5) = 29 / 50 := by
          rw [hl0_eq]; simp [-Matrix.cons_val, Matrix.cons_val_four, iteZero, S, V, Vmax]; norm_num
        have hβ_le : β 1 - (s : ℝ) * δb 1 ≤ 9 / 20 := by
          have hβ1 : β 1 = 9 / 20 := by simp [β]
          rw [hβ1]; dsimp only [δb, Vmax, Vmin]; linarith
        dsimp only [l1_b] at hlo
        linarith
    have hl2_3 : l2_b 3 ≤ 5 := by
      refine genInv_le_of_eval_le (by norm_num) (by norm_num) ?_
      unfold evalRisk; rw [hset3]
      simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_four, hl1_3 1 le_rfl, iteZero,
        S, V, Vmax, β]; norm_num
    have hL3 : lossOf (S 3 1 ≤ l1_b 3 0) (S 3 2) (l2_b 3) (V 3 2) = 1 := by
      unfold lossOf
      have ha : S 3 1 ≤ l1_b 3 0 := by
        rw [hl1_3 0 (Nat.zero_le _)]; simp [-Matrix.cons_val, Matrix.cons_val_three, S]; norm_num
      have hb : l2_b 3 < S 3 2 := lt_of_le_of_lt hl2_3 (by
        simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, S]; norm_num)
      rw [ite_eq_left ⟨ha, hb⟩];
        simp [-Matrix.cons_val, Matrix.cons_val_two, Matrix.cons_val_three, V]
    rw [Fin.sum_univ_five, hL0, hL3]
    have h1 := lossOf_nonneg (act := S 1 1 ≤ l1_b 1 0) (s := S 1 2) (lam := l2_b 1) (hV0 1 2)
    have h2 := lossOf_nonneg (act := S 2 1 ≤ l1_b 2 0) (s := S 2 2) (lam := l2_b 2) (hV0 2 2)
    have h4 := lossOf_nonneg (act := S 4 1 ≤ l1_b 4 0) (s := S 4 2) (lam := l2_b 4) (hV0 4 2)
    have hβ2 : β 2 = 1 / 5 := by simp [β]
    rw [hβ2]; linarith
  · have h := multiLevel_loo_risk_le chain3DAG (n := 4) A
      (lamMin := lamMin) (lamMax := lamMax) (Vmax := Vmax) (β := β)
      (fun _ => by norm_num [lamMin, lamMax]) hSmax hV0 hVmax (fun j =>
        by fin_cases j <;> (dsimp only [β]; norm_num)) 2
    have h5 : ((4 : ℕ) : ℝ) + 1 = 5 := by norm_num
    rw [h5] at h; exact h

/-- **Prop E2 (`joshi_cond513_unsatisfiable`)**: Condition 5.13 of Joshi et al.
(`arXiv:2512.24587v1`)
    is logically unsatisfiable on EVERY DAG containing at least one edge (hence on every path graph
    of length `m ≥ 2`): `∀ j, β j < lossOf (∀ u ∈ G.anc j, S u ≤ lamMin u) (S j) (lamMin j) (V j)`
    with `∀ j, 0 ≤ β j` forces both `S u ≤ lamMin u` (from child `j₁`) and `lamMin u < S u` (from
    `u`). -/
theorem joshi_cond513_unsatisfiable {m : ℕ} (G : DAG m)
    (hedge : ∃ j₁ : Fin m, (G.anc j₁).Nonempty)
    (S V lamMin β : Fin m → ℝ) (hβ : ∀ j, 0 ≤ β j) :
    ¬(∀ j : Fin m, β j < lossOf (∀ u ∈ G.anc j, S u ≤ lamMin u) (S j) (lamMin j) (V j)) := by
  intro hall
  obtain ⟨j₁, u, hu⟩ := hedge
  have h1 : 0 < lossOf (∀ w ∈ G.anc j₁, S w ≤ lamMin w) (S j₁) (lamMin j₁) (V j₁) :=
    lt_of_le_of_lt (hβ j₁) (hall j₁)
  have h2 : 0 < lossOf (∀ w ∈ G.anc u, S w ≤ lamMin w) (S u) (lamMin u) (V u) :=
    lt_of_le_of_lt (hβ u) (hall u)
  have hle : S u ≤ lamMin u := by
    unfold lossOf at h1
    by_cases hcond : (∀ w ∈ G.anc j₁, S w ≤ lamMin w) ∧ lamMin j₁ < S j₁
    · exact hcond.1 u hu
    · rw [ite_eq_right hcond] at h1; exact absurd h1 (lt_irrefl _)
  have hgt : lamMin u < S u := by
    unfold lossOf at h2
    by_cases hcond : (∀ w ∈ G.anc u, S w ≤ lamMin w) ∧ lamMin u < S u
    · exact hcond.2
    · rw [ite_eq_right hcond] at h2; exact absurd h2 (lt_irrefl _)
  exact not_lt_of_ge hle hgt

/-- Canonical 3-node OR V-graph `0 → 2 ← 1` (`D = 1`). -/
def vGraph3DAG : DAG 3 where
  pa := fun j => match j with
    | ⟨0, _⟩ => ∅
    | ⟨1, _⟩ => ∅
    | ⟨2, _⟩ => {⟨0, by omega⟩, ⟨1, by omega⟩}
  topo := by
    intro j u hu
    fin_cases j
    · simp at hu
    · simp at hu
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> decide

/-- Recursive OR gate family on `vGraph3DAG` (`phi 2 x = x 0 || x 1`). -/
def orGate3 : RecMonotoneGate vGraph3DAG where
  phi := fun j x => match j with
    | ⟨0, _⟩ => true
    | ⟨1, _⟩ => true
    | ⟨2, _⟩ => x ⟨0, by omega⟩ || x ⟨1, by omega⟩
  local_pa := by
    intro j x y h
    fin_cases j
    · rfl
    · rfl
    · dsimp only
      rw [h ⟨0, by omega⟩ (by simp [vGraph3DAG]), h ⟨1, by omega⟩ (by simp [vGraph3DAG])]
  mono := by
    intro j x y h hx
    fin_cases j
    · exact hx
    · exact hx
    · dsimp only at hx ⊢
      simp only [Bool.or_eq_true] at hx ⊢
      rcases hx with h0 | h1
      · exact Or.inl (h ⟨0, by omega⟩ (by simp [vGraph3DAG]) h0)
      · exact Or.inr (h ⟨1, by omega⟩ (by simp [vGraph3DAG]) h1)
  all_true := by intro j; fin_cases j <;> rfl

/-- **Prop E3a (`onePass_fails_or_vgraph`)**: Exact 3-point separation on the OR V-graph `0 → 2 ←
1`:
    `OnePass` (`onePassRecAlg`) violates `β_2 = 2/3` with exact LOO risk `1 > 2/3`, whereas
    `MultiLevel` (`multiLevelAlg`) on the identical instance controls `≤ 2/3`. -/
theorem onePass_fails_or_vgraph :
    let S : Fin 3 → Fin 3 → ℝ := ![![1, 2, 2], ![2, 1, 1], ![3, 1, 2]]
    let V : Fin 3 → Fin 3 → ℝ := ![![0, 1, 1], ![1, 1, 1], ![1, 1, 1]]
    let lamMin : Fin 3 → ℝ := fun _ => 0
    let lamMax : Fin 3 → ℝ := fun _ => 3
    let Vmax : Fin 3 → ℝ := fun _ => 1
    let β : Fin 3 → ℝ := fun _ => 2 / 3
    let A : MonotoneActivation vGraph3DAG (Fin 3) :=
      { actSet := fun j i => {lam | recReach vGraph3DAG orGate3 S i lam j}
        local_anc := fun _ _ _ _ h => recReach_local_anc vGraph3DAG orGate3 h
        mono := fun _ _ _ _ h => recReach_mono vGraph3DAG orGate3 h }
    (β 2 < (∑ i : Fin 3,
      let lamHat :=
        onePassRecAlg vGraph3DAG orGate3 (Finset.univ.erase i) 3 S V lamMin lamMax Vmax β
      lossOf (recReach vGraph3DAG orGate3 S i lamHat 2) (S i 2) (lamHat 2) (V i 2)) / 3) ∧
    ((∑ i : Fin 3,
      let lamHat :=
        fun u => multiLevelAlg vGraph3DAG (Finset.univ.erase i) 3 S V A lamMin lamMax Vmax β u 1
      lossOf (A.act 2 i lamHat) (S i 2) (lamHat 2) (V i 2)) / 3 ≤ β 2) := by
  intro S V lamMin lamMax Vmax β A
  have hR0 : ∀ i lam, recReach vGraph3DAG orGate3 S i lam 0 ↔ True := fun i lam => by
    unfold recReach; rw [evalRecBool_eq]; simp [vGraph3DAG]
  have hR1 : ∀ i lam, recReach vGraph3DAG orGate3 S i lam 1 ↔ True := fun i lam => by
    unfold recReach; rw [evalRecBool_eq]; simp [vGraph3DAG]
  have hR2 : ∀ i lam, recReach vGraph3DAG orGate3 S i lam 2 ↔ (S i 0 ≤ lam 0 ∨ S i 1 ≤ lam 1) :=
    fun i lam => by
    unfold recReach
    rw [evalRecBool_eq]
    have hne : vGraph3DAG.pa 2 ≠ ∅ := by simp [vGraph3DAG]
    rw [ite_eq_right hne]
    change ((evalRecBool vGraph3DAG orGate3 0 (fun u =>
      @decide (S i u ≤ lam u) (Classical.propDecidable _)) &&
        @decide (S i 0 ≤ lam 0) (Classical.propDecidable _)) ||
      (evalRecBool vGraph3DAG orGate3 1 (fun u =>
        @decide (S i u ≤ lam u) (Classical.propDecidable _)) &&
        @decide (S i 1 ≤ lam 1) (Classical.propDecidable _))) = true ↔ _
    have h0 :
      evalRecBool vGraph3DAG orGate3 0 (fun u =>
      @decide (S i u ≤ lam u) (Classical.propDecidable _)) = true := by
      rw [evalRecBool_eq]; simp [vGraph3DAG]
    have h1 :
      evalRecBool vGraph3DAG orGate3 1 (fun u =>
      @decide (S i u ≤ lam u) (Classical.propDecidable _)) = true := by
      rw [evalRecBool_eq]; simp [vGraph3DAG]
    rw [h0, h1]
    simp [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · have h3 := or_vgraph_3pt_violation
    have h0_eq : ∀ i : Fin 3,
        onePassRecAlg vGraph3DAG orGate3 (Finset.univ.erase i) 3 S V lamMin lamMax Vmax β 0 =
        genInv (Finset.univ.erase i) (![1, 2, 3] : Fin 3 → ℝ) (fun r =>
          (![0, 1, 1] : Fin 3 → ℝ) r / 3) (1 / 3) 0 3 (2 / 3) := by
      intro i; rw [onePassRecAlg_eq]
      have hs : (fun r : Fin 3 => S r 0) = ![1, 2, 3] := by ext r; fin_cases r <;> rfl
      have hw : (fun r : Fin 3 => iteZero (recReach vGraph3DAG orGate3 S r
            (onePassRecAlg vGraph3DAG orGate3 (Finset.univ.erase i) 3 S V lamMin lamMax Vmax β) 0)
              (V r 0 / 3)) =
          fun r => (![0, 1, 1] : Fin 3 → ℝ) r / 3 := by
        ext r; rw [iteZero_congr (hR0 r _)]; unfold iteZero; rw [ite_eq_left trivial];
          fin_cases r <;> rfl
      simp only [hs, hw, Vmax, lamMin, lamMax, β]
    have h1_eq : ∀ i : Fin 3,
        onePassRecAlg vGraph3DAG orGate3 (Finset.univ.erase i) 3 S V lamMin lamMax Vmax β 1 =
        genInv (Finset.univ.erase i) (![2, 1, 1] : Fin 3 → ℝ) (fun r =>
          (![1, 1, 1] : Fin 3 → ℝ) r / 3) (1 / 3) 0 3 (2 / 3) := by
      intro i; rw [onePassRecAlg_eq]
      have hs : (fun r : Fin 3 => S r 1) = ![2, 1, 1] := by ext r; fin_cases r <;> rfl
      have hw : (fun r : Fin 3 => iteZero (recReach vGraph3DAG orGate3 S r
            (onePassRecAlg vGraph3DAG orGate3 (Finset.univ.erase i) 3 S V lamMin lamMax Vmax β) 1)
              (V r 1 / 3)) =
          fun r => (![1, 1, 1] : Fin 3 → ℝ) r / 3 := by
        ext r; rw [iteZero_congr (hR1 r _)]; unfold iteZero; rw [ite_eq_left trivial];
          fin_cases r <;> rfl
      simp only [hs, hw, Vmax, lamMin, lamMax, β]
    have h2_eq : ∀ i : Fin 3,
        onePassRecAlg vGraph3DAG orGate3 (Finset.univ.erase i) 3 S V lamMin lamMax Vmax β 2 =
        genInv (Finset.univ.erase i) (![2, 1, 2] : Fin 3 → ℝ)
          (fun r => iteZero ((![1, 2, 3] : Fin 3 → ℝ) r ≤
              genInv (Finset.univ.erase i) (![1, 2, 3] : Fin 3 → ℝ) (fun r =>
                (![0, 1, 1] : Fin 3 → ℝ) r / 3) (1 / 3) 0 3 (2 / 3) ∨
            (![2, 1, 1] : Fin 3 → ℝ) r ≤
              genInv (Finset.univ.erase i) (![2, 1, 1] : Fin 3 → ℝ) (fun r =>
                (![1, 1, 1] : Fin 3 → ℝ) r / 3) (1 / 3) 0 3 (2 / 3))
            ((![1, 1, 1] : Fin 3 → ℝ) r / 3)) (1 / 3) 0 3 (2 / 3) := by
      intro i; rw [onePassRecAlg_eq]
      have hs : (fun r : Fin 3 => S r 2) = ![2, 1, 2] := by ext r; fin_cases r <;> rfl
      have hw : (fun r : Fin 3 => iteZero (recReach vGraph3DAG orGate3 S r
            (onePassRecAlg vGraph3DAG orGate3 (Finset.univ.erase i) 3 S V lamMin lamMax Vmax β) 2)
              (V r 2 / 3)) =
          fun r => iteZero ((![1, 2, 3] : Fin 3 → ℝ) r ≤
              genInv (Finset.univ.erase i) (![1, 2, 3] : Fin 3 → ℝ) (fun r =>
                (![0, 1, 1] : Fin 3 → ℝ) r / 3) (1 / 3) 0 3 (2 / 3) ∨
            (![2, 1, 1] : Fin 3 → ℝ) r ≤
              genInv (Finset.univ.erase i) (![2, 1, 1] : Fin 3 → ℝ) (fun r =>
                (![1, 1, 1] : Fin 3 → ℝ) r / 3) (1 / 3) 0 3 (2 / 3))
            ((![1, 1, 1] : Fin 3 → ℝ) r / 3) := by
        ext r
        rw [iteZero_congr (hR2 r _), h0_eq i, h1_eq i]
        fin_cases r <;> rfl
      simp only [hs, hw, Vmax, lamMin, lamMax, β]
    have hsum_eq : (∑ i : Fin 3,
        let lamHat :=
          onePassRecAlg vGraph3DAG orGate3 (Finset.univ.erase i) 3 S V lamMin lamMax Vmax β
        lossOf (recReach vGraph3DAG orGate3 S i lamHat 2) (S i 2) (lamHat 2) (V i 2)) / 3 =
        (∑ i : Fin 3,
          let l0 :=
            genInv (Finset.univ.erase i) (![1, 2, 3] : Fin 3 → ℝ) (fun r =>
            (![0, 1, 1] : Fin 3 → ℝ) r / 3) (1 / 3) 0 3 (2 / 3)
          let l1 :=
            genInv (Finset.univ.erase i) (![2, 1, 1] : Fin 3 → ℝ) (fun r =>
            (![1, 1, 1] : Fin 3 → ℝ) r / 3) (1 / 3) 0 3 (2 / 3)
          let l2 := genInv (Finset.univ.erase i) (![2, 1, 2] : Fin 3 → ℝ)
            (fun r =>
              iteZero ((![1, 2, 3] : Fin 3 → ℝ) r ≤ l0 ∨
              (![2, 1, 1] : Fin 3 → ℝ) r ≤ l1) ((![1, 1, 1] : Fin 3 → ℝ) r / 3)) (1 / 3) 0 3 (2 / 3)
          lossOf ((![1, 2, 3] : Fin 3 → ℝ) i ≤ l0 ∨
            (![2, 1, 1] : Fin 3 → ℝ) i ≤
            l1) ((![2, 1, 2] : Fin 3 → ℝ) i) l2 ((![1, 1, 1] : Fin 3 → ℝ) i)) / 3 := by
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only
      rw [lossOf_congr (hR2 i _), h0_eq i, h1_eq i, h2_eq i]
      fin_cases i <;> rfl
    rw [hsum_eq]; dsimp only [β]; exact h3
  · have h := multiLevel_loo_risk_le vGraph3DAG (n := 2) (S := S) (V := V) A
      (lamMin := lamMin) (lamMax := lamMax) (Vmax := Vmax) (β := β)
      (fun _ => by norm_num [lamMin, lamMax])
      (fun i j => by fin_cases i <;> fin_cases j <;> (dsimp only [S, lamMax]; norm_num))
      (fun i j => by fin_cases i <;> fin_cases j <;> (dsimp only [V]; norm_num))
      (fun i j => by fin_cases i <;> fin_cases j <;> (dsimp only [V, Vmax]; norm_num))
      (fun _ => by norm_num [β]) 2
    have h3' : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
    rw [h3'] at h; exact h


end RefutationsAndSeparations
end SolveAll.GraphStructuredMultipleRiskControl

end

end Papers.multirisk_dag
