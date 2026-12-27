module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Unconditional Impossibility of Consistent and Everywhere-Nontrivial
Goodness-of-Fit Testing for the Hüsler–Reiss Domain of Attraction",
Hexagon 2612.00918v1 (1 December 2026), https://hexagonmath.org/2612.00918v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/hr-gof-lean/tree/db7115ccf2bdbad16c307770f93df95fb476e4e5
-/

public import Papers.hr_gof.Part08

/-!
# Unconditional Impossibility of Consistent and Everywhere-Nontrivial Goodness-of-Fit Testing for
the Hüsler–Reiss Domain of Attraction (Part 9)

Part 9 of 13 of the Lean 4 formalization of Hexagon `2612.00918v1`.
-/

namespace Papers.hr_gof

@[expose] public section

open Filter Topology Matrix Set
open scoped ENNReal NNReal BigOperators Function
namespace SolveAll.HuslerReissDomainGoodnessOfFit
section SpectralLawsAndTilting

/-- **1D Gaussian Tilting Lemma:** for any continuous `g : ℝ → [0, 1]` and `c > 0`,
`t * E_{Z ~ N(0,1)}[g(Z) * min 1 (exp(Z - 1/2) / (t * c))] → (1 / c) * E_{Y ~ N(0,1)}[g(Y + 1)]`. -/
lemma stdNormal_tilted_expect_tendsto {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => t * stdNormal.expect (fun x => g x * min 1 (rexp (x - 1 / 2) / (t * c))))
      atTop (𝓝 ((1 / c) * stdNormal.expect (fun y => g (y + 1)))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htail_lim : Tendsto (fun R : ℝ => (1 / c) * (normalCDF (-(R - 1)) + (1 - normalCDF (R - 1))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => normalCDF (-(R - 1))) atTop (𝓝 0) :=
      normalCDF_tendsto_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_add tendsto_const_nhds))
    have h2 : Tendsto (fun R : ℝ => 1 - normalCDF (R - 1)) atTop (𝓝 0) := by
      have h2' := (tendsto_const_nhds (x := (1 : ℝ))).sub
        (normalCDF_tendsto_atTop.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))))
      rw [sub_self] at h2'
      exact h2'.congr fun R => by simp [sub_eq_add_neg]
    simpa using (h1.add h2).const_mul (1 / c)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp ((tendsto_order.mp htail_lim).2 (ε / 3) (by linarith))
  let R : ℝ := max R₀ 2
  have hR2 : 2 ≤ R := le_max_right _ _
  have hR_tail : (1 / c) * (normalCDF (-(R - 1)) + (1 - normalCDF (R - 1))) < ε / 3 :=
    hR₀ R (le_max_left _ _)
  let T₀ : ℝ := max 1 (rexp (R + 1) / c)
  filter_upwards [eventually_ge_atTop T₀] with t ht
  have ht_pos : 0 < t := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) ht)
  have ht_exp : rexp (R + 1) / c ≤ t := le_trans (le_max_right _ _) ht
  -- Split LHS into cutoff1D R + (1 - cutoff1D R)!
  let main_t : ℝ → ℝ := fun x => cutoff1D R x * (g x * min 1 (rexp (x - 1 / 2) / (t * c)))
  let rem_t : ℝ → ℝ := fun x => (1 - cutoff1D R x) * (g x * min 1 (rexp (x - 1 / 2) / (t * c)))
  have hmin_cont : Continuous (fun x => min 1 (rexp (x - 1 / 2) / (t * c))) :=
    continuous_const.min
      ((rexp_continuous.comp (continuous_id.sub continuous_const)).div_const (t * c))
  have hmin0 : ∀ x, 0 ≤ min 1 (rexp (x - 1 / 2) / (t * c)) := fun x =>
    le_min zero_le_one (div_nonneg (rexp_pos _).le (mul_pos ht_pos hc).le)
  have hmain_cont : Continuous main_t := (cutoff1D_continuous R).mul (hg_cont.mul hmin_cont)
  have hrem_cont : Continuous rem_t :=
    (continuous_const.sub (cutoff1D_continuous R)).mul (hg_cont.mul hmin_cont)
  have hsplit_lhs : stdNormal.expect (fun x => g x * min 1 (rexp (x - 1 / 2) / (t * c))) =
      stdNormal.expect main_t + stdNormal.expect rem_t := by
    have hsum : (fun x => g x * min 1 (rexp (x - 1 / 2) / (t * c))) = fun x =>
      main_t x + rem_t x := by
      ext x; simp only [main_t, rem_t]; ring
    rw [hsum]
    exact stdNormal.expect_add_fun (measurable_of_continuous_real hmain_cont)
      (measurable_of_continuous_real hrem_cont)
      (fun x => mul_nonneg (cutoff1D_nonneg R x) (mul_nonneg (hg0 x) (hmin0 x)))
      (fun x => mul_nonneg (sub_nonneg.mpr (cutoff1D_le_one R x)) (mul_nonneg (hg0 x) (hmin0 x)))
      (fun x => by
        rw [← congrFun hsum x]
        nlinarith [hg0 x, hg1 x, hmin0 x, min_le_left (1 : ℝ) (rexp (x - 1 / 2) / (t * c))])
  -- Exact evaluation of t * stdNormal.expect main_t = (1 / c) * stdNormal.expect (fun y =>
  -- cutoff1D R (y + 1) * g (y + 1))!
  have hmain_eq : t * stdNormal.expect main_t =
      (1 / c) * stdNormal.expect (fun y => cutoff1D R (y + 1) * g (y + 1)) := by
    have hM1 : 0 < R + 1 := by linarith
    have hsupp1 : ∀ x, R + 1 ≤ |x| → main_t x = 0 := fun x hx => by
      simp [main_t, cutoff1D_eq_zero hx]
    rw [stdNormal_expect_continuous hM1 hmain_cont
      (fun x => mul_nonneg (cutoff1D_nonneg R x) (mul_nonneg (hg0 x) (hmin0 x)))
      (fun x => by
        have hgm : g x * min 1 (rexp (x - 1 / 2) / (t * c)) ≤ 1 := by
          nlinarith [hg0 x, hg1 x, hmin0 x, min_le_left (1 : ℝ) (rexp (x - 1 / 2) / (t * c))]
        nlinarith [cutoff1D_nonneg R x, cutoff1D_le_one R x, mul_nonneg (hg0 x) (hmin0 x), hgm])
      hsupp1]
    rw [← riemannInt_const_mul (f := fun x => main_t x * gaussWeight x / gaussZ)
      t (by linarith : -(R + 1) ≤ R + 1)
      ((hmain_cont.mul gaussWeight_continuous).div_const gaussZ).continuousOn]
    have hcongr1 : ∀ x ∈ Set.Icc (-(R + 1)) (R + 1),
        t * (main_t x * gaussWeight x / gaussZ) =
        (1 / c) * (cutoff1D R x * g x * gaussWeight (x - 1) / gaussZ) := fun x hx => by
      have hle1 : rexp (x - 1 / 2) / (t * c) ≤ 1 := by
        rw [div_le_one (mul_pos ht_pos hc)]
        have h1 : rexp (x - 1 / 2) ≤ rexp (R + 1) :=
          rexp_strictMono.monotone (by linarith [hx.2])
        have h2 : rexp (R + 1) ≤ t * c := (div_le_iff₀ hc).mp ht_exp
        linarith
      simp only [main_t, min_eq_right hle1]
      rw [← rexp_mul_gaussWeight x]
      field_simp [ht_pos.ne', hc.ne', gaussZ_pos.ne']
    have hcg_cont : ContinuousOn (fun x => cutoff1D R x * g x * gaussWeight (x - 1) / gaussZ)
        (Set.Icc (-(R + 1)) (R + 1)) :=
      ((((cutoff1D_continuous R).mul hg_cont).mul
        (gaussWeight_continuous.comp (continuous_id.sub continuous_const))).div_const
          gaussZ).continuousOn
    rw [riemannInt_congr (by linarith : -(R + 1) ≤ R + 1) hcongr1,
      riemannInt_const_mul (f := fun x => cutoff1D R x * g x * gaussWeight (x - 1) / gaussZ)
        (1 / c) (by linarith : -(R + 1) ≤ R + 1) hcg_cont]
    congr 1
    let G : ℝ → ℝ := fun y => cutoff1D R (y + 1) * g (y + 1) * gaussWeight y / gaussZ
    have hG_cont : Continuous G :=
      ((((cutoff1D_continuous R).comp (continuous_id.add continuous_const)).mul
        (hg_cont.comp (continuous_id.add continuous_const))).mul gaussWeight_continuous).div_const
          gaussZ
    have htr :
      riemannInt (fun x => cutoff1D R x * g x * gaussWeight (x - 1) / gaussZ) (-(R + 1)) (R + 1) =
        riemannInt G (-(R + 2)) R := by
      have h := riemannInt_translate G (-(R + 2)) R 1
      have h1 : -(R + 2) + 1 = -(R + 1) := by ring
      have h2 : R + 1 = R + 1 := rfl
      have h3 : (fun x => G (x - 1)) = fun x =>
        cutoff1D R x * g x * gaussWeight (x - 1) / gaussZ := by
        ext x; simp [G]
      rwa [h1, h3] at h
    rw [htr]
    have hM2 : 0 < R + 2 := by linarith
    have hsupp2 : ∀ y, R + 2 ≤ |y| → cutoff1D R (y + 1) * g (y + 1) = 0 := fun y hy => by
      have habs : R + 1 ≤ |y + 1| := by
        have htri : |y| ≤ |y + 1| + |(-1 : ℝ)| := by
          have : y = (y + 1) + (-1 : ℝ) := by ring
          calc |y| = |(y + 1) + (-1 : ℝ)| := congrArg abs this
            _ ≤ |y + 1| + |(-1 : ℝ)| := abs_add_le _ _
        norm_num at htri; linarith
      simp [cutoff1D_eq_zero habs]
    have hG_zero : ∀ y, y < -(R + 2) ∨ R < y → G y = 0 := fun y hy => by
      rcases hy with h1 | h2
      · have habs : R + 1 ≤ |y + 1| := by rw [abs_of_neg (by linarith)]; linarith
        simp [G, cutoff1D_eq_zero habs]
      · have habs : R + 1 ≤ |y + 1| := by rw [abs_of_pos (by linarith)]; linarith
        simp [G, cutoff1D_eq_zero habs]
    rw [← riemannInt_extend_zero (a := -(R + 2)) (b := R) (A := -(R + 2)) (B := R + 2)
      le_rfl (by linarith) (by linarith) hG_cont hG_zero]
    symm
    exact stdNormal_expect_continuous hM2
      (((cutoff1D_continuous R).comp (continuous_id.add continuous_const)).mul
        (hg_cont.comp (continuous_id.add continuous_const)))
      (fun y => mul_nonneg (cutoff1D_nonneg R _) (hg0 _))
      (fun y => (mul_le_of_le_one_left (hg0 _) (cutoff1D_le_one R _)).trans (hg1 _)) hsupp2
  -- Bound the two remainders!
  have hrem_lhs_nn : 0 ≤ t * stdNormal.expect rem_t :=
    mul_nonneg ht_pos.le (stdNormal.expect_nonneg (measurable_of_continuous_real hrem_cont))
  have hrem_lhs_le : t * stdNormal.expect rem_t < ε / 3 := by
    have hmono : stdNormal.expect rem_t ≤
        stdNormal.expect (fun x => (1 - cutoff1D R x) * min 1 (rexp (x - 1 / 2) / (t * c))) := by
      refine stdNormal.expect_mono (measurable_of_continuous_real hrem_cont)
        (measurable_of_continuous_real
          ((continuous_const.sub (cutoff1D_continuous R)).mul hmin_cont)) fun x => ?_
      simp only [rem_t]
      have hle : g x * min 1 (rexp (x - 1 / 2) / (t * c)) ≤
        1 * min 1 (rexp (x - 1 / 2) / (t * c)) :=
        mul_le_mul_of_nonneg_right (hg1 x) (hmin0 x)
      rw [one_mul] at hle
      exact mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr (cutoff1D_le_one R x))
    exact lt_of_le_of_lt (le_trans (mul_le_mul_of_nonneg_left hmono ht_pos.le)
      (stdNormal_tilted_tail_le hR2 hc ht_pos)) hR_tail
  -- Split RHS into cutoff1D R (y + 1) * g (y + 1) + (1 - cutoff1D R (y + 1)) * g (y + 1)!
  let main_r : ℝ → ℝ := fun y => cutoff1D R (y + 1) * g (y + 1)
  let rem_r : ℝ → ℝ := fun y => (1 - cutoff1D R (y + 1)) * g (y + 1)
  have hmain_r_cont : Continuous main_r :=
    ((cutoff1D_continuous R).comp (continuous_id.add continuous_const)).mul
      (hg_cont.comp (continuous_id.add continuous_const))
  have hrem_r_cont : Continuous rem_r :=
    (continuous_const.sub ((cutoff1D_continuous R).comp (continuous_id.add continuous_const))).mul
      (hg_cont.comp (continuous_id.add continuous_const))
  have hsplit_rhs : stdNormal.expect (fun y => g (y + 1)) =
      stdNormal.expect main_r + stdNormal.expect rem_r := by
    have hsum : (fun y => g (y + 1)) = fun y => main_r y + rem_r y := by
      ext y; simp only [main_r, rem_r]; ring
    rw [hsum]
    exact stdNormal.expect_add_fun (measurable_of_continuous_real hmain_r_cont)
      (measurable_of_continuous_real hrem_r_cont)
      (fun y => mul_nonneg (cutoff1D_nonneg R _) (hg0 _))
      (fun y => mul_nonneg (sub_nonneg.mpr (cutoff1D_le_one R _)) (hg0 _))
      (fun y => by rw [← congrFun hsum y]; exact hg1 (y + 1))
  have hrem_rhs_nn : 0 ≤ (1 / c) * stdNormal.expect rem_r :=
    mul_nonneg (by positivity) (stdNormal.expect_nonneg (measurable_of_continuous_real hrem_r_cont))
  have hrem_rhs_le : (1 / c) * stdNormal.expect rem_r < ε / 3 := by
    let Tset : Set ℝ := Set.Iio (-(R - 1)) ∪ Set.Ioi (R - 1)
    have hT_m : MeasurableSet Tset := (measurableSet_Iio_real _).union (measurableSet_Ioi_real _)
    have hle_ind : stdNormal.expect rem_r ≤ stdNormal.prob Tset := by
      classical
      rw [← stdNormal.expect_indicator]
      refine stdNormal.expect_mono (measurable_of_continuous_real hrem_r_cont)
        (measurable_ite_real hT_m measurable_const measurable_const) fun y => ?_
      by_cases hy : y ∈ Tset
      · rw [ite_eq_left hy]
        have h1 : 0 ≤ 1 - cutoff1D R (y + 1) := sub_nonneg.mpr (cutoff1D_le_one R (y + 1))
        have h2 : 1 - cutoff1D R (y + 1) ≤ 1 := by linarith [cutoff1D_nonneg R (y + 1)]
        dsimp only [rem_r]; nlinarith [hg0 (y + 1), hg1 (y + 1)]
      · rw [ite_eq_right hy]
        have h1 : -(R - 1) ≤ y ∧ y ≤ R - 1 := by
          simp only [Tset, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, not_or, not_lt] at hy
          exact hy
        have habs : |y + 1| ≤ R := by rw [abs_le]; exact ⟨by linarith, by linarith⟩
        simp [rem_r, cutoff1D_eq_one habs]
    have hprob_T : stdNormal.prob Tset ≤ normalCDF (-(R - 1)) + (1 - normalCDF (R - 1)) := by
      have h :=
        stdNormal.prob_union_le (measurableSet_Iio_real (-(R - 1))) (measurableSet_Ioi_real (R - 1))
      rw [stdNormal, probMeasureOfCDF_Iio, probMeasureOfCDF_Ioi] at h
      exact h
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_trans hle_ind hprob_T) (by
      positivity)) hR_tail
  rw [Real.dist_eq, hsplit_lhs, hsplit_rhs, mul_add, mul_add, hmain_eq]
  have hdiff : (1 / c * stdNormal.expect main_r + t * stdNormal.expect rem_t) -
      (1 / c * stdNormal.expect main_r + 1 / c * stdNormal.expect rem_r) =
      t * stdNormal.expect rem_t - 1 / c * stdNormal.expect rem_r := by ring
  rw [hdiff, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- 1D product tail limit: `t * (pareto1 × logNormal1) {r * w > t * c} → 1 / c` as `t → ∞`. -/
lemma pareto_prod_logNormal1_tail_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => t * (pareto1.prod logNormal1).prob {p : ℝ × ℝ | t * c < p.1 * p.2})
      atTop (𝓝 (1 / c)) := by
  have hprob : ∀ t : ℝ, 0 < t →
      (pareto1.prod logNormal1).prob {p : ℝ × ℝ | t * c < p.1 * p.2} =
      stdNormal.expect (fun x => min 1 (rexp (x - 1 / 2) / (t * c))) := fun t ht => by
    have hE_m : MeasurableSet {p : ℝ × ℝ | t * c < p.1 * p.2} :=
      measurable_real_iff.mp (measurable_mul_real measurable_fst measurable_snd) (t * c)
    have hcomm := SubProbMeasure.prod_comm pareto1 logNormal1 {p : ℝ × ℝ | t * c < p.2 * p.1}
      (measurable_real_iff.mp (measurable_mul_real measurable_snd measurable_fst) (t * c))
    change (pareto1.prod logNormal1).prob {p : ℝ × ℝ | t * c < p.1 * p.2} =
      (logNormal1.prod pareto1).prob {p : ℝ × ℝ | t * c < p.2 * p.1} at hcomm
    rw [hcomm]
    change logNormal1.expect (fun w => pareto1.prob {r : ℝ | t * c < r * w}) = _
    rw [logNormal1, SubProbMeasure.expect_map]
    refine stdNormal.expect_congr fun x => ?_
    dsimp only [Function.comp_apply]
    have hw_pos : 0 < rexp (x - 1 / 2) := rexp_pos _
    have hset : {r : ℝ | t * c < r * rexp (x - 1 / 2)} = Set.Ioi (t * c / rexp (x - 1 / 2)) := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, div_lt_iff₀ hw_pos]
    rw [hset, pareto1_Ioi]
    have hratio_pos : 0 < rexp (x - 1 / 2) / (t * c) := div_pos hw_pos (mul_pos ht hc)
    rcases le_total 1 (t * c / rexp (x - 1 / 2)) with hle | hge
    · rw [max_eq_right hle]
      have hinv : rexp (x - 1 / 2) / (t * c) ≤ 1 := by
        rw [div_le_one (mul_pos ht hc)]
        exact (one_le_div hw_pos).mp hle
      rw [min_eq_right hinv]
      field_simp [ht.ne', hc.ne', hw_pos.ne']
    · rw [max_eq_left hge, div_one]
      have hinv : 1 ≤ rexp (x - 1 / 2) / (t * c) := by
        rw [one_le_div (mul_pos ht hc)]
        exact (div_le_one hw_pos).mp hge
      rw [min_eq_left hinv]
  have h1 := stdNormal_tilted_expect_tendsto (g := fun _ => (1 : ℝ)) continuous_const
    (fun _ => zero_le_one) (fun _ => le_rfl) hc
  simp only [one_mul, stdNormal.expect_const zero_le_one le_rfl, stdNormal_univ, mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [hprob t ht]

/-! #### General Tail Exponent `tailProb`, `tailExp`, Monotonicity, Homogeneity & `V_{ν₀} =
V_{Γ₀}` -/

/-- Exceedance probability `P_{(R, W)}(∃ j, R * W_j > t * z_j)` for `R ~ Pareto(1)`, `W ~ ν`. -/
noncomputable def tailProb {d : ℕ} (ν : SubProbMeasure (Fin d → ℝ)) (t : ℝ) (z : Fin d → ℝ) : ℝ :=
  (pareto1.prod ν).prob {p : ℝ × (Fin d → ℝ) | ∃ j : Fin d, t * z j < p.1 * p.2 j}

/-- Canonical tail exponent `V_ν(z) = sup_{n ≥ 1} n * tailProb ν n z`. -/
noncomputable def tailExp {d : ℕ} (ν : SubProbMeasure (Fin d → ℝ)) (z : Fin d → ℝ) : ℝ :=
  ⨆ n : ℕ, ((n + 1 : ℕ) : ℝ) * tailProb ν ((n + 1 : ℕ) : ℝ) z

lemma measurableSet_tailEvent {d : ℕ} (t : ℝ) (z : Fin d → ℝ) :
    MeasurableSet {p : ℝ × (Fin d → ℝ) | ∃ j : Fin d, t * z j < p.1 * p.2 j} := by
  have heq : {p : ℝ × (Fin d → ℝ) | ∃ j : Fin d, t * z j < p.1 * p.2 j} =
      ⋃ j : Fin d, {p : ℝ × (Fin d → ℝ) | t * z j < p.1 * p.2 j} := by ext p; simp
  rw [heq]
  exact MeasurableSet.iUnion fun j =>
    measurable_real_iff.mp
      (measurable_mul_real measurable_fst ((measurable_pi_apply j).comp measurable_snd)) (t * z j)

/-- Exact Tonelli representation of `tailProb ν t z` as `E_ν[min 1 (sup_j (max 0 (W_j) / z_j) /
t)]`. -/
lemma tailProb_eq_expect {d : ℕ} (hd : 1 ≤ d) (ν : SubProbMeasure (Fin d → ℝ))
    {t : ℝ} (ht : 0 < t) {z : Fin d → ℝ} (hz : ∀ j, 0 < z j) :
    tailProb ν t z =
      ν.expect (fun w => min 1 ((Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun j => max 0 (w j) / z j)) / t)) := by
  have hE_swap : MeasurableSet {p : (Fin d → ℝ) × ℝ | ∃ j : Fin d, t * z j < p.2 * p.1 j} := by
    have heq : {p : (Fin d → ℝ) × ℝ | ∃ j : Fin d, t * z j < p.2 * p.1 j} =
        ⋃ j : Fin d, {p : (Fin d → ℝ) × ℝ | t * z j < p.2 * p.1 j} := by ext p; simp
    rw [heq]
    exact MeasurableSet.iUnion fun j =>
      measurable_real_iff.mp
        (measurable_mul_real measurable_snd ((measurable_pi_apply j).comp measurable_fst)) (t * z j)
  have hcomm := SubProbMeasure.prod_comm pareto1 ν _ hE_swap
  change tailProb ν t z =
    (ν.prod pareto1).prob {p : (Fin d → ℝ) × ℝ | ∃ j : Fin d, t * z j < p.2 * p.1 j} at hcomm
  rw [hcomm]
  change ν.expect (fun w => pareto1.prob {r : ℝ | ∃ j : Fin d, t * z j < r * w j}) = _
  refine ν.expect_congr fun w => ?_
  let S : ℝ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j => max 0 (w j) / z j)
  have hS_nn : 0 ≤ S :=
    le_trans (div_nonneg (le_max_left _ _) (hz ⟨0, by omega⟩).le)
      (Finset.le_sup' (fun j => max 0 (w j) / z j) (Finset.mem_univ ⟨0, by omega⟩))
  have hA_m : MeasurableSet {r : ℝ | ∃ j : Fin d, t * z j < r * w j} := by
    have heq : {r : ℝ | ∃ j : Fin d, t * z j < r * w j} = ⋃ j : Fin d,
      {r : ℝ | t * z j < r * w j} := by
      ext r; simp
    rw [heq]
    exact MeasurableSet.iUnion fun j =>
      measurable_real_iff.mp (measurable_mul_real measurable_id measurable_const) (t * z j)
  have hIic0 : pareto1.prob (Set.Iic 0) = 0 := by
    rw [pareto1_Iic]; simp [paretoCDF]
  have hdrop0 : pareto1.prob {r : ℝ | ∃ j : Fin d, t * z j < r * w j} =
      pareto1.prob ({r : ℝ | ∃ j : Fin d, t * z j < r * w j} ∩ Set.Ioi 0) := by
    have hsplit : {r : ℝ | ∃ j : Fin d, t * z j < r * w j} =
        ({r : ℝ | ∃ j : Fin d, t * z j < r * w j} ∩ Set.Ioi 0) ∪
        ({r : ℝ | ∃ j : Fin d, t * z j < r * w j} ∩ Set.Iic 0) := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_Ioi,
        Set.mem_Iic]
      rcases lt_or_ge 0 r with h | h <;> simp [h, not_lt.mpr]
    have hdisj : Disjoint ({r : ℝ | ∃ j : Fin d, t * z j < r * w j} ∩ Set.Ioi 0)
        ({r : ℝ | ∃ j : Fin d, t * z j < r * w j} ∩ Set.Iic 0) := by
      rw [Set.disjoint_left]; rintro r ⟨_, h1⟩ ⟨_, h2⟩
      exact not_le.mpr (Set.mem_Ioi.mp h1) (Set.mem_Iic.mp h2)
    have hzero : pareto1.prob ({r : ℝ | ∃ j : Fin d, t * z j < r * w j} ∩ Set.Iic 0) = 0 :=
      le_antisymm (le_trans (pareto1.prob_mono (hA_m.inter (measurableSet_Iic_real 0))
        (measurableSet_Iic_real 0) Set.inter_subset_right) hIic0.le) (pareto1.prob_nonneg _)
    calc pareto1.prob {r : ℝ | ∃ j : Fin d, t * z j < r * w j}
        = pareto1.prob (({r : ℝ | ∃ j : Fin d, t * z j < r * w j} ∩ Set.Ioi 0) ∪
            ({r : ℝ | ∃ j : Fin d, t * z j < r * w j} ∩ Set.Iic 0)) := congrArg pareto1.prob hsplit
      _ = pareto1.prob ({r : ℝ | ∃ j : Fin d, t * z j < r * w j} ∩ Set.Ioi 0) +
            pareto1.prob ({r : ℝ | ∃ j : Fin d, t * z j < r * w j} ∩ Set.Iic 0) :=
          pareto1.prob_union (hA_m.inter (measurableSet_Ioi_real 0))
            (hA_m.inter (measurableSet_Iic_real 0)) hdisj
      _ = pareto1.prob ({r : ℝ | ∃ j : Fin d, t * z j < r * w j} ∩ Set.Ioi 0) := by linarith
  rw [hdrop0]
  by_cases hS0 : S = 0
  · have hemp : {r : ℝ | ∃ j : Fin d, t * z j < r * w j} ∩ Set.Ioi 0 = ∅ := by
      ext r; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioi, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨⟨j, hj⟩, hr⟩
      have hle0 : max 0 (w j) / z j ≤ S :=
        Finset.le_sup' (fun k => max 0 (w k) / z k) (Finset.mem_univ j)
      rw [hS0] at hle0
      have h1 : max 0 (w j) ≤ 0 := by
        have hmul := mul_nonpos_of_nonpos_of_nonneg hle0 (hz j).le
        rwa [div_mul_cancel₀ _ (hz j).ne'] at hmul
      have hw0 : w j ≤ 0 := le_trans (le_max_right 0 (w j)) h1
      have hmul : r * w j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr.le hw0
      linarith [mul_pos ht (hz j)]
    change pareto1.prob ({r : ℝ | ∃ j : Fin d, t * z j < r * w j} ∩ Set.Ioi 0) = min 1 (S / t)
    rw [hemp, pareto1.prob_empty, hS0, zero_div, min_eq_right zero_le_one]
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    have hset : {r : ℝ | ∃ j : Fin d, t * z j < r * w j} ∩ Set.Ioi 0 = Set.Ioi (t / S) := by
      ext r; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioi]
      constructor
      · rintro ⟨⟨j, hj⟩, hr⟩
        have hw_pos : 0 < w j := by
          by_contra hle; push Not at hle
          linarith [mul_nonpos_of_nonneg_of_nonpos hr.le hle, mul_pos ht (hz j)]
        have hle_S : w j / z j ≤ S := by
          have : max 0 (w j) / z j ≤ S :=
            Finset.le_sup' (fun k => max 0 (w k) / z k) (Finset.mem_univ j)
          rwa [max_eq_right hw_pos.le] at this
        rw [div_lt_iff₀ hS_pos]
        have h1 : t < r * (w j / z j) := by
          rw [mul_div_assoc']; exact (lt_div_iff₀ (hz j)).mpr (by linarith : t * z j < r * w j)
        have h2 : r * (w j / z j) ≤ r * S := mul_le_mul_of_nonneg_left hle_S hr.le
        linarith
      · intro hr
        have hr_pos : 0 < r := lt_trans (div_pos ht hS_pos) hr
        refine ⟨?_, hr_pos⟩
        have hlt_S : t / r < S := by
          rw [div_lt_iff₀ hr_pos, mul_comm]; exact (div_lt_iff₀ hS_pos).mp hr
        obtain ⟨j, _, hj⟩ := (Finset.lt_sup'_iff _).mp hlt_S
        have hpos_j : 0 < max 0 (w j) / z j := lt_trans (div_pos ht hr_pos) hj
        have hmax_pos : 0 < max 0 (w j) := (div_pos_iff_of_pos_right (hz j)).mp hpos_j
        have hw_pos : 0 < w j := by
          by_contra hle; push Not at hle; rw [max_eq_left hle] at hmax_pos;
            exact lt_irrefl 0 hmax_pos
        rw [max_eq_right hw_pos.le] at hj
        refine ⟨j, ?_⟩
        have h1 := (div_lt_div_iff₀ hr_pos (hz j)).mp hj
        linarith
    rw [hset, pareto1_Ioi]
    rcases le_total 1 (t / S) with hle | hge
    · rw [max_eq_right hle]
      have hinv : S / t ≤ 1 := by rw [div_le_one ht]; exact (one_le_div hS_pos).mp hle
      rw [min_eq_right hinv]; field_simp [ht.ne', hS_pos.ne']
    · rw [max_eq_left hge, div_one]
      have hinv : 1 ≤ S / t := by rw [one_le_div ht]; exact (div_le_one hS_pos).mp hge
      rw [min_eq_left hinv]

/-- Monotonicity of `t ↦ t * tailProb ν t z` on `(0, ∞)`. -/
lemma tailProb_mono_mul {d : ℕ} (hd : 1 ≤ d) (ν : SubProbMeasure (Fin d → ℝ))
    {z : Fin d → ℝ} (hz : ∀ j, 0 < z j) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (h12 : t₁ ≤ t₂) :
    t₁ * tailProb ν t₁ z ≤ t₂ * tailProb ν t₂ z := by
  have ht₂ : 0 < t₂ := lt_of_lt_of_le ht₁ h12
  rw [tailProb_eq_expect hd ν ht₁ hz, tailProb_eq_expect hd ν ht₂ hz]
  let S : (Fin d → ℝ) → ℝ := fun w =>
    Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j => max 0 (w j) / z j)
  have hS_m : Measurable S :=
    measurable_finset_sup'_real Finset.univ _ fun j _ =>
      measurable_div_const_real (measurable_max_real measurable_const (measurable_pi_apply j)) (z j)
  have hS_nn : ∀ w, 0 ≤ S w := fun w =>
    le_trans (div_nonneg (le_max_left _ _) (hz ⟨0, by omega⟩).le)
      (Finset.le_sup' (fun j => max 0 (w j) / z j) (Finset.mem_univ ⟨0, by omega⟩))
  have hf1_m : Measurable (fun w => min 1 (S w / t₁)) :=
    measurable_min_real measurable_const (measurable_div_const_real hS_m t₁)
  have hf2_m : Measurable (fun w => min 1 (S w / t₂)) :=
    measurable_min_real measurable_const (measurable_div_const_real hS_m t₂)
  have hlam0 : 0 ≤ t₁ / t₂ := div_nonneg ht₁.le ht₂.le
  have hlam1 : t₁ / t₂ ≤ 1 := (div_le_one ht₂).mpr h12
  have hcm := ν.expect_const_mul_fun hlam0 hlam1 hf1_m
    (fun w => le_min zero_le_one (div_nonneg (hS_nn w) ht₁.le)) (fun w => min_le_left _ _)
  have hle : ν.expect (fun w => (t₁ / t₂) * min 1 (S w / t₁)) ≤
    ν.expect (fun w => min 1 (S w / t₂)) := by
    refine ν.expect_mono (measurable_const_mul_real _ hf1_m) hf2_m fun w => ?_
    refine le_min ?_ ?_
    · exact le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hlam0) (by linarith)
    · have h1 := mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) (S w / t₁)) hlam0
      have h2 : (t₁ / t₂) * (S w / t₁) = S w / t₂ := by field_simp [ht₁.ne', ht₂.ne']
      linarith
  rw [hcm] at hle
  have hmul := mul_le_mul_of_nonneg_left hle ht₂.le
  have hl : t₂ * (t₁ / t₂ * ν.expect (fun w => min 1 (S w / t₁))) =
      t₁ * ν.expect (fun w => min 1 (S w / t₁)) := by field_simp [ht₂.ne']
  linarith

/-- Union upper bound: if every coordinate marginal of `ν` is `logNormal1`, then
`t * tailProb ν t z ≤ ∑ j, 1 / z j` for all `t > 0`. -/
lemma tailProb_le_sum {d : ℕ} {ν : SubProbMeasure (Fin d → ℝ)}
    (hmarg : ∀ j : Fin d, SubProbEq (ν.map (fun w => w j) (measurable_pi_apply j)) logNormal1)
    {t : ℝ} (ht : 0 < t) {z : Fin d → ℝ} (hz : ∀ j, 0 < z j) :
    t * tailProb ν t z ≤ ∑ j : Fin d, 1 / z j := by
  have hunion : {p : ℝ × (Fin d → ℝ) | ∃ j : Fin d, t * z j < p.1 * p.2 j} =
      ⋃ j ∈ (Finset.univ : Finset (Fin d)), {p : ℝ × (Fin d → ℝ) | t * z j < p.1 * p.2 j} := by
    ext p; simp
  have hle_u : tailProb ν t z ≤ ∑ j : Fin d, (pareto1.prod ν).prob {p | t * z j < p.1 * p.2 j} := by
    unfold tailProb; rw [hunion]
    exact (pareto1.prod ν).prob_finset_biUnion_le Finset.univ
      (f := fun j => {p : ℝ × (Fin d → ℝ) | t * z j < p.1 * p.2 j})
      (fun j _ => measurable_real_iff.mp
        (measurable_mul_real measurable_fst ((measurable_pi_apply j).comp measurable_snd)) (t *
          z j))
  calc t * tailProb ν t z
      ≤ t * ∑ j : Fin d, (pareto1.prod ν).prob {p | t * z j < p.1 * p.2 j} :=
        mul_le_mul_of_nonneg_left hle_u ht.le
    _ = ∑ j : Fin d, t * (pareto1.prod ν).prob {p | t * z j < p.1 * p.2 j} := Finset.mul_sum _ _ _
    _ ≤ ∑ j : Fin d, 1 / z j := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hproj : (pareto1.prod ν).prob {p | t * z j < p.1 * p.2 j} =
            (pareto1.prod logNormal1).prob {q : ℝ × ℝ | t * z j < q.1 * q.2} := by
          have hpm := (SubProbMeasure.prod_map pareto1 ν measurable_id (measurable_pi_apply j)).symm
          have heq1 :=
            SubProbMeasure.prod_congr (μ₁ := pareto1.map id measurable_id) (μ₂ := pareto1)
            (fun s _ => rfl) (hmarg j)
          exact (hpm.trans heq1) {q : ℝ × ℝ | t * z j < q.1 * q.2}
            (measurable_real_iff.mp (measurable_mul_real measurable_fst measurable_snd) (t * z j))
        rw [hproj]
        have hcomm := SubProbMeasure.prod_comm pareto1 logNormal1 {q : ℝ × ℝ | t * z j < q.2 * q.1}
          (measurable_real_iff.mp (measurable_mul_real measurable_snd measurable_fst) (t * z j))
        change (pareto1.prod logNormal1).prob {q : ℝ × ℝ | t * z j < q.1 * q.2} =
          (logNormal1.prod pareto1).prob {q : ℝ × ℝ | t * z j < q.2 * q.1} at hcomm
        rw [hcomm]
        change t * logNormal1.expect (fun w => pareto1.prob {r : ℝ | t * z j < r * w}) ≤ 1 / z j
        rw [logNormal1, SubProbMeasure.expect_map]
        have hcongr : ∀ x : ℝ,
          ((fun w => pareto1.prob {r : ℝ | t * z j < r * w}) ∘ fun x => rexp (x - 1 / 2)) x =
            min 1 (rexp (x - 1 / 2) / (t * z j)) := fun x => by
          dsimp only [Function.comp_apply]
          have hw_pos : 0 < rexp (x - 1 / 2) := rexp_pos _
          have hset : {r : ℝ | t * z j < r * rexp (x - 1 / 2)} =
            Set.Ioi (t * z j / rexp (x - 1 / 2)) := by
            ext r; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, div_lt_iff₀ hw_pos]
          rw [hset, pareto1_Ioi]
          rcases le_total 1 (t * z j / rexp (x - 1 / 2)) with hle | hge
          · rw [max_eq_right hle]
            have hinv : rexp (x - 1 / 2) / (t * z j) ≤ 1 := by
              rw [div_le_one (mul_pos ht (hz j))]; exact (one_le_div hw_pos).mp hle
            rw [min_eq_right hinv]; field_simp [ht.ne', (hz j).ne', hw_pos.ne']
          · rw [max_eq_left hge, div_one]
            have hinv : 1 ≤ rexp (x - 1 / 2) / (t * z j) := by
              rw [one_le_div (mul_pos ht (hz j))]; exact (div_le_one hw_pos).mp hge
            rw [min_eq_left hinv]
        rw [stdNormal.expect_congr hcongr]
        exact logNormal1_tail_expect_le (hz j) ht

/-- Automatic convergence `t * tailProb ν t z → tailExp ν z` as `t → ∞` (for continuous `t : ℝ`),
for EVERY spectral law `ν` with `logNormal1` univariate marginals! -/
lemma tailProb_tendsto_tailExp {d : ℕ} (hd : 1 ≤ d) {ν : SubProbMeasure (Fin d → ℝ)}
    (hmarg : ∀ j : Fin d, SubProbEq (ν.map (fun w => w j) (measurable_pi_apply j)) logNormal1)
    {z : Fin d → ℝ} (hz : ∀ j, 0 < z j) :
    Tendsto (fun t : ℝ => t * tailProb ν t z) atTop (𝓝 (tailExp ν z)) := by
  have hmono_nat : Monotone (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * tailProb ν ((n + 1 : ℕ) : ℝ) z) :=
    fun i j hij => tailProb_mono_mul hd ν hz (by positivity) (by
      exact_mod_cast Nat.add_le_add_right hij 1)
  have hbdd :
    BddAbove (Set.range (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * tailProb ν ((n + 1 : ℕ) : ℝ) z)) :=
    ⟨∑ j : Fin d, 1 / z j, by
      rintro _ ⟨n, rfl⟩
      exact tailProb_le_sum hmarg (by positivity) hz⟩
  have hnat :
    Tendsto (fun n : ℕ =>
    ((n + 1 : ℕ) : ℝ) * tailProb ν ((n + 1 : ℕ) : ℝ) z) atTop (𝓝 (tailExp ν z)) :=
    tendsto_atTop_ciSup hmono_nat hbdd
  have hfloor : Tendsto (fun t : ℝ => Nat.floor t - 1) atTop atTop := by
    rw [tendsto_atTop]
    intro N
    filter_upwards [eventually_ge_atTop ((N + 1 : ℕ) : ℝ)] with t ht
    have h1 : N + 1 ≤ Nat.floor t := Nat.le_floor ht
    omega
  have hceil : Tendsto (fun t : ℝ => Nat.floor t) atTop atTop := by
    rw [tendsto_atTop]
    intro N
    filter_upwards [eventually_ge_atTop (N : ℝ)] with t ht
    exact Nat.le_floor ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hnat.comp hfloor) (hnat.comp hceil) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hfl1 : 1 ≤ Nat.floor t := Nat.le_floor (by norm_num; exact ht : ((1 : ℕ) : ℝ) ≤ t)
    have hcast : (((Nat.floor t - 1) + 1 : ℕ) : ℝ) = (Nat.floor t : ℝ) := by
      rw [Nat.sub_add_cancel hfl1]
    simp only [Function.comp_apply, hcast]
    exact tailProb_mono_mul hd ν hz (by exact_mod_cast hfl1) (Nat.floor_le (by linarith))
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    simp only [Function.comp_apply]
    exact tailProb_mono_mul hd ν hz (by linarith) (by
      push_cast; exact (Nat.lt_floor_add_one t).le)

lemma tailExp_nonneg {d : ℕ} (hd : 1 ≤ d) {ν : SubProbMeasure (Fin d → ℝ)}
    (hmarg : ∀ j : Fin d, SubProbEq (ν.map (fun w => w j) (measurable_pi_apply j)) logNormal1)
    {z : Fin d → ℝ} (hz : ∀ j, 0 < z j) : 0 ≤ tailExp ν z :=
  ge_of_tendsto (tailProb_tendsto_tailExp hd hmarg hz)
    (eventually_gt_atTop (0 : ℝ) |>.mono fun _t ht =>
      mul_nonneg ht.le ((pareto1.prod ν).prob_nonneg _))

lemma tailExp_hom {d : ℕ} (hd : 1 ≤ d) {ν : SubProbMeasure (Fin d → ℝ)}
    (hmarg : ∀ j : Fin d, SubProbEq (ν.map (fun w => w j) (measurable_pi_apply j)) logNormal1)
    {c : ℝ} (hc : 0 < c) {z : Fin d → ℝ} (hz : ∀ j, 0 < z j) :
    tailExp ν (fun j => c * z j) = tailExp ν z / c := by
  have h1 := tailProb_tendsto_tailExp hd hmarg (fun j => mul_pos hc (hz j))
  have h2 :=
    ((tailProb_tendsto_tailExp hd hmarg hz).comp (tendsto_id.atTop_mul_const hc)).div_const c
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp only [Function.comp_apply, id_eq]
  have heq : tailProb ν (t * c) z = tailProb ν t (fun j => c * z j) := by
    unfold tailProb
    congr 1; ext p; simp only [Set.mem_ofPred_eq, mul_assoc]
  rw [heq]; field_simp [hc.ne']

lemma tailExp_le_sum {d : ℕ} (hd : 1 ≤ d) {ν : SubProbMeasure (Fin d → ℝ)}
    (hmarg : ∀ j : Fin d, SubProbEq (ν.map (fun w => w j) (measurable_pi_apply j)) logNormal1)
    {z : Fin d → ℝ} (hz : ∀ j, 0 < z j) :
    tailExp ν z ≤ ∑ j : Fin d, 1 / z j :=
  le_of_tendsto (tailProb_tendsto_tailExp hd hmarg hz)
    (eventually_gt_atTop (0 : ℝ) |>.mono fun _t ht => tailProb_le_sum hmarg ht hz)

lemma tailExp_antitone {d : ℕ} (hd : 1 ≤ d) {ν : SubProbMeasure (Fin d → ℝ)}
    (hmarg : ∀ j : Fin d, SubProbEq (ν.map (fun w => w j) (measurable_pi_apply j)) logNormal1)
    {z w : Fin d → ℝ} (hz : ∀ j, 0 < z j) (hzw : ∀ j, z j ≤ w j) :
    tailExp ν w ≤ tailExp ν z := by
  have hw : ∀ j, 0 < w j := fun j => lt_of_lt_of_le (hz j) (hzw j)
  refine le_of_tendsto_of_tendsto (tailProb_tendsto_tailExp hd hmarg hw)
    (tailProb_tendsto_tailExp hd hmarg hz) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  refine mul_le_mul_of_nonneg_left ?_ ht.le
  exact (pareto1.prod ν).prob_mono (measurableSet_tailEvent t w) (measurableSet_tailEvent t z)
    fun p ⟨j, hj⟩ => ⟨j, lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hzw j) ht.le) hj⟩

lemma tailExp_ge_inv_coord {d : ℕ} (hd : 1 ≤ d) {ν : SubProbMeasure (Fin d → ℝ)}
    (hmarg : ∀ j : Fin d, SubProbEq (ν.map (fun w => w j) (measurable_pi_apply j)) logNormal1)
    {z : Fin d → ℝ} (hz : ∀ j, 0 < z j) (j : Fin d) :
    1 / z j ≤ tailExp ν z := by
  have hlo_t : ∀ t : ℝ, 0 < t →
      t * (pareto1.prod logNormal1).prob {q : ℝ × ℝ | t * z j < q.1 * q.2} ≤
      t * tailProb ν t z := fun t ht => by
    refine mul_le_mul_of_nonneg_left ?_ ht.le
    have hpm := (SubProbMeasure.prod_map pareto1 ν measurable_id (measurable_pi_apply j)).symm
    have hc := SubProbMeasure.prod_congr (μ₁ := pareto1.map id measurable_id) (μ₂ := pareto1)
      (fun _ _ => rfl) (hmarg j)
    have hproj := (hpm.trans hc) {q : ℝ × ℝ | t * z j < q.1 * q.2}
      (measurable_real_iff.mp (measurable_mul_real measurable_fst measurable_snd) _)
    change (pareto1.prod logNormal1).prob {q : ℝ × ℝ | t * z j < q.1 * q.2} ≤ tailProb ν t z
    rw [← hproj]
    exact (pareto1.prod ν).prob_mono
      (measurable_real_iff.mp
        (measurable_mul_real measurable_fst ((measurable_pi_apply j).comp measurable_snd)) _)
      (measurableSet_tailEvent t z)
      (fun p hp => ⟨j, hp⟩)
  exact le_of_tendsto_of_tendsto (pareto_prod_logNormal1_tail_tendsto (hz j))
    (tailProb_tendsto_tailExp hd hmarg hz)
    (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht => hlo_t t ht)

/-! #### Exact Evaluation `tailExp (nu0 d) z = huslerReissExponent (isoVariogram d) z` -/

/-- Left-inverse of `deleteIdx m`, inserting `x` at coordinate `m` and `u` at the remaining `d -
1` coordinates. -/
def insertIdx {d : ℕ} (m : Fin d) (x : ℝ) (u : Fin (d - 1) → ℝ) : Fin d → ℝ :=
  fun k =>
    if hkm : k = m then x
    else if h : k.val < m.val then u ⟨k.val, by omega⟩
    else u ⟨k.val - 1, by have : k.val ≠ m.val := fun e => hkm (Fin.ext e); omega⟩

lemma insertIdx_self {d : ℕ} (m : Fin d) (x : ℝ) (u : Fin (d - 1) → ℝ) :
    insertIdx m x u m = x := by
  simp [insertIdx]

lemma insertIdx_deleteIdx {d : ℕ} (m : Fin d) (x : ℝ) (u : Fin (d - 1) → ℝ) (i : Fin (d - 1)) :
    insertIdx m x u (deleteIdx m i) = u i := by
  have hne : deleteIdx m i ≠ m := deleteIdx_ne m i
  unfold insertIdx
  rw [dite_eq_right hne]
  by_cases h : i.val < m.val
  · have hdel : deleteIdx m i = ⟨i.val, by omega⟩ := by unfold deleteIdx; simp [h]
    simp only [hdel, h, ↓reduceDIte]
  · have hdel : deleteIdx m i = ⟨i.val + 1, by omega⟩ := by unfold deleteIdx; simp [h]
    have hnot : ¬ (i.val + 1 < m.val) := by omega
    simp only [hdel, hnot, ↓reduceDIte]
    exact congrArg u (Fin.ext (by dsimp only; omega))

lemma measurable_insertIdx {d : ℕ} (m : Fin d) :
    Measurable (fun p : ℝ × (Fin (d - 1) → ℝ) => insertIdx m p.1 p.2) := by
  rw [measurable_pi_iff]
  intro k
  unfold insertIdx
  by_cases hkm : k = m
  · simp only [hkm, ↓reduceDIte]; exact measurable_fst
  · simp only [hkm, ↓reduceDIte]
    by_cases hlt : k.val < m.val
    · simp only [hlt, ↓reduceDIte]
      exact (measurable_pi_apply (⟨k.val, by omega⟩ : Fin (d - 1))).comp measurable_snd
    · simp only [hlt, ↓reduceDIte]
      have hval_ne : k.val ≠ m.val := fun e => hkm (Fin.ext e)
      exact (measurable_pi_apply (⟨k.val - 1, by omega⟩ : Fin (d - 1))).comp measurable_snd

/-- Inserting an independent `N(0, 1)` coordinate at index `m` into `stdNormalPi (d - 1)` yields
`stdNormalPi d`. -/
lemma stdNormalPi_insertIdx {d : ℕ} (m : Fin d) :
    SubProbEq ((stdNormal.prod (stdNormalPi (d - 1))).map (fun p =>
      insertIdx m p.1 p.2) (measurable_insertIdx m))
      (stdNormalPi d) := by
  refine SubProbMeasure.ext_of_pi_fin fun s hs => ?_
  change (stdNormal.prod (stdNormalPi (d - 1))).prob
    ((fun p : ℝ × (Fin (d - 1) → ℝ) => insertIdx m p.1 p.2) ⁻¹' {z | ∀ k, z k ∈ s k}) =
    (stdNormalPi d).prob {z | ∀ k, z k ∈ s k}
  have hpre : (fun p : ℝ × (Fin (d - 1) → ℝ) => insertIdx m p.1 p.2) ⁻¹' {z | ∀ k, z k ∈ s k} =
      s m ×ˢ {u : Fin (d - 1) → ℝ | ∀ i : Fin (d - 1), u i ∈ s (deleteIdx m i)} := by
    ext ⟨x, u⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod]
    constructor
    · intro h
      refine ⟨by simpa [insertIdx_self] using h m, fun i => ?_⟩
      simpa [insertIdx_deleteIdx] using h (deleteIdx m i)
    · rintro ⟨hm, hu⟩ k
      by_cases hkm : k = m
      · subst hkm; simpa [insertIdx_self] using hm
      · obtain ⟨i, rfl⟩ := deleteIdx_surjective m hkm
        simpa [insertIdx_deleteIdx] using hu i
  have hB_m : MeasurableSet {u : Fin (d - 1) → ℝ | ∀ i : Fin (d - 1), u i ∈ s (deleteIdx m i)} := by
    have : {u : Fin (d - 1) → ℝ | ∀ i : Fin (d - 1), u i ∈ s (deleteIdx m i)} =
        ⋂ i, (fun u : Fin (d - 1) → ℝ => u i) ⁻¹' s (deleteIdx m i) := by ext u; simp
    rw [this]; exact MeasurableSet.iInter fun i => (measurable_pi_apply i) (hs (deleteIdx m i))
  rw [hpre, SubProbMeasure.prod_rect stdNormal (stdNormalPi (d - 1)) (hs m) hB_m,
    stdNormalPi, stdNormalPi,
    SubProbMeasure.iidSubProb_box stdNormal (fun i => hs (deleteIdx m i)),
    SubProbMeasure.iidSubProb_box stdNormal hs]
  -- Split ∏ k : Fin d into m and Finset.univ.erase m via deleteIdx bijection!
  rw [← Finset.mul_prod_erase Finset.univ (fun k => stdNormal.prob (s k)) (Finset.mem_univ m)]
  congr 1
  refine Finset.prod_bij (fun (i : Fin (d - 1)) _ => deleteIdx m i) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_erase.mpr ⟨deleteIdx_ne m i, Finset.mem_univ _⟩
  · intro i₁ _ i₂ _ h; exact deleteIdx_injective m h
  · intro k hk
    obtain ⟨i, hi⟩ := deleteIdx_surjective m (Finset.mem_erase.mp hk).1
    exact ⟨i, Finset.mem_univ i, hi⟩
  · intro _ _; rfl

/-- Exact evaluation of the baseline spectral tail exponent:
`tailExp (nu0 d) z = huslerReissExponent (isoVariogram d) z` for every `d ≥ 1` and `z ∈ (0, ∞)^d`!
-/
theorem tailExp_nu0_eq_huslerReissExponent {d : ℕ} (hd : 1 ≤ d) {z : Fin d → ℝ}
    (hz : ∀ j : Fin d, 0 < z j) :
    tailExp (nu0 d) z =
      huslerReissExponent (isoVariogram d) (isoVariogram_strict d).toVariogram z := by
  -- For each m, define the strict-argmax region A_m = {Z | ∀ j ≠ m, Z j - log z j < Z m - log z m}
  let A : Fin d → Set (Fin d → ℝ) := fun m =>
    {Z : Fin d → ℝ | ∀ j : Fin d, j ≠ m → Z j - rlog (z j) < Z m - rlog (z m)}
  have hA_m : ∀ m : Fin d, MeasurableSet (A m) := fun m => by
    have heq : A m = ⋂ j ∈ Finset.univ.erase m,
      {Z : Fin d → ℝ | Z j - rlog (z j) < Z m - rlog (z m)} := by
      ext Z; simp [A]
    rw [heq]
    refine MeasurableSet.biInter (Finset.univ.erase m).countable_toSet fun j _ => ?_
    have hsub : {Z : Fin d → ℝ | Z j - rlog (z j) < Z m - rlog (z m)} =
        {Z : Fin d → ℝ | rlog (z m) - rlog (z j) < Z m - Z j} := by
      ext Z; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
    rw [hsub]
    exact measurable_real_iff.mp
      (measurable_sub_real (measurable_pi_apply m) (measurable_pi_apply j)) _
  have hA_disj : Pairwise (Disjoint on A) := by
    intro m₁ m₂ hne
    change Disjoint (A m₁) (A m₂)
    rw [Set.disjoint_left]; intro Z h1 h2
    linarith [h1 m₂ hne.symm, h2 m₁ hne]
  -- Complement of ⋃ m, A m has probability 0 under stdNormalPi d!
  have hcompl0 : (stdNormalPi d).prob (⋃ m : Fin d, A m)ᶜ = 0 := by
    let P : Finset (Fin d × Fin d) := Finset.univ.filter (fun p => p.1 ≠ p.2)
    let E : (Fin d × Fin d) → Set (Fin d → ℝ) :=
      fun p => {Z : Fin d → ℝ | Z p.1 - Z p.2 = rlog (z p.1) - rlog (z p.2)}
    have hE_m : ∀ p : Fin d × Fin d, MeasurableSet (E p) := fun p =>
      (measurable_sub_real (measurable_pi_apply p.1) (measurable_pi_apply p.2))
        (measurableSet_singleton_real _)
    have hsub : (⋃ m : Fin d, A m)ᶜ ⊆ ⋃ p ∈ P, E p := by
      intro Z hZ
      simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hZ
      obtain ⟨m₀, _, hm₀⟩ := Finset.exists_max_image Finset.univ (fun j => Z j - rlog (z j))
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have hnot := hZ m₀
      simp only [A, Set.mem_ofPred_eq, not_forall, not_lt] at hnot
      obtain ⟨j, hjm, hge⟩ := hnot
      have heq : Z j - rlog (z j) = Z m₀ - rlog (z m₀) :=
        le_antisymm (hm₀ j (Finset.mem_univ j)) hge
      refine Set.mem_iUnion₂.mpr ⟨(j, m₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjm⟩, ?_⟩
      change Z j - Z m₀ = rlog (z j) - rlog (z m₀)
      linarith
    have hU_m : MeasurableSet (⋃ p ∈ P, E p) :=
      MeasurableSet.biUnion P.countable_toSet fun p _ => hE_m p
    have hle1 := (stdNormalPi d).prob_mono (MeasurableSet.iUnion hA_m).compl hU_m hsub
    have hle2 := (stdNormalPi d).prob_finset_biUnion_le P (fun p _ => hE_m p)
    have hsum0 : ∑ p ∈ P, (stdNormalPi d).prob (E p) = 0 :=
      Finset.sum_eq_zero fun p hp => stdNormalPi_diff_eq_zero (Finset.mem_filter.mp hp).2 _
    exact le_antisymm (by linarith) ((stdNormalPi d).prob_nonneg _)
  -- Rewrite t * tailProb (nu0 d) t z as sum over m : Fin d of 1D tilted expectations!
  let g : Fin d → ℝ → ℝ := fun m x =>
    ∏ i : Fin (d - 1), normalCDF (x + rlog (z (deleteIdx m i) / z m))
  have hg_cont : ∀ m, Continuous (g m) := fun m =>
    continuous_finsetProd Finset.univ fun i _ =>
      normalCDF_continuous.comp (continuous_id.add continuous_const)
  have hg0 : ∀ m x, 0 ≤ g m x := fun m x =>
    Finset.prod_nonneg fun i _ => (normalCDF_pos _).le
  have hg1 : ∀ m x, g m x ≤ 1 := fun m x =>
    Finset.prod_le_one₀ (fun i _ => (normalCDF_pos _).le) (fun i _ => (normalCDF_lt_one _).le)
  have hdecomp : ∀ t : ℝ, 0 < t →
      tailProb (nu0 d) t z =
        ∑ m : Fin d, stdNormal.expect (fun x => g m x * min 1 (rexp (x - 1 / 2) / (t * z m))) :=
          fun t ht => by
    rw [tailProb_eq_expect hd (nu0 d) ht hz, nu0, SubProbMeasure.expect_map]
    let H : (Fin d → ℝ) → ℝ := fun Z =>
      min 1 ((Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun j => max 0 (rexp (Z j - 1 / 2)) / z j)) / t)
    have hH_m : Measurable H := by
      refine measurable_min_real measurable_const (measurable_div_const_real ?_ t)
      refine measurable_finset_sup'_real Finset.univ _ fun j _ =>
        measurable_div_const_real (measurable_max_real measurable_const
          ((measurable_of_continuous_real
            (rexp_continuous.comp (continuous_id.sub continuous_const))).comp
            (measurable_pi_apply j))) (z j)
    have hH0 : ∀ Z, 0 ≤ H Z := fun Z => by
      refine le_min zero_le_one (div_nonneg ?_ ht.le)
      exact le_trans (div_nonneg (le_max_left _ _) (hz ⟨0, by omega⟩).le)
        (Finset.le_sup' (fun j => max 0 (rexp (Z j - 1 / 2)) / z j) (Finset.mem_univ ⟨0, by omega⟩))
    have hH1 : ∀ Z, H Z ≤ 1 := fun Z => min_le_left _ _
    let fm : Fin d → (Fin d → ℝ) → ℝ := fun m Z =>
      by classical exact if Z ∈ A m then min 1 (rexp (Z m - 1 / 2) / (t * z m)) else 0
    have hfm_m : ∀ m, Measurable (fm m) := fun m => by
      classical
      exact measurable_ite_real (hA_m m)
        (measurable_min_real measurable_const
          (measurable_div_const_real
            ((measurable_of_continuous_real
              (rexp_continuous.comp (continuous_id.sub continuous_const))).comp
              (measurable_pi_apply m)) (t * z m)))
        measurable_const
    -- On ⋃ m, A m, H Z = ∑ m, fm m Z! And outside ⋃ m, A m has measure 0!
    have hsum_eq_ae : ∀ Z ∈ ⋃ m : Fin d, A m, H Z = ∑ m : Fin d, fm m Z := by
      intro Z hZ
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hZ
      have hsum_m : ∑ k : Fin d, fm k Z = min 1 (rexp (Z m - 1 / 2) / (t * z m)) := by
        classical
        rw [Finset.sum_eq_single m]
        · simp [fm, hm]
        · intro k _ hkm
          have hnot : Z ∉ A k := Set.disjoint_left.mp (hA_disj hkm.symm) hm
          simp [fm, hnot]
        · intro hm'; exact (hm' (Finset.mem_univ m)).elim
      rw [hsum_m]
      have hsup : Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun j => max 0 (rexp (Z j - 1 / 2)) / z j) = rexp (Z m - 1 / 2) / z m := by
        apply le_antisymm
        · refine Finset.sup'_le _ _ fun j _ => ?_
          rw [max_eq_right (rexp_pos _).le]
          by_cases hjm : j = m
          · subst hjm; exact le_rfl
          · have hlt : Z j - rlog (z j) < Z m - rlog (z m) := hm j hjm
            have h1 : rexp (Z j - 1 / 2 - rlog (z j)) = rexp (Z j - 1 / 2) / z j := by
              rw [rexp_sub, rexp_rlog (hz j)]
            have h2 : rexp (Z m - 1 / 2 - rlog (z m)) = rexp (Z m - 1 / 2) / z m := by
              rw [rexp_sub, rexp_rlog (hz m)]
            rw [← h1, ← h2]
            exact (rexp_strictMono (by linarith)).le
        · have hle := Finset.le_sup' (fun j => max 0 (rexp (Z j - 1 / 2)) / z j) (Finset.mem_univ m)
          rwa [max_eq_right (rexp_pos _).le] at hle
      simp only [H, hsup, div_div, mul_comm (z m) t]
    -- Compare expect H and expect (∑ m, fm m) using prob ((⋃ m, A m)ᶜ) = 0!
    have hsum_le1 : ∀ Z, ∑ m : Fin d, fm m Z ≤ 1 := fun Z => by
      classical
      by_cases hZ : ∃ m : Fin d, Z ∈ A m
      · obtain ⟨m, hm⟩ := hZ
        rw [Finset.sum_eq_single m]
        · simp only [fm, ite_eq_left hm]; exact min_le_left _ _
        · intro k _ hkm
          have hnot : Z ∉ A k := Set.disjoint_left.mp (hA_disj hkm.symm) hm
          simp [fm, hnot]
        · intro hm'; exact (hm' (Finset.mem_univ m)).elim
      · push Not at hZ
        rw [Finset.sum_eq_zero fun m _ => by simp [fm, hZ m]]
        exact zero_le_one
    have hH_eq_sum : (stdNormalPi d).expect H =
      (stdNormalPi d).expect (fun Z => ∑ m : Fin d, fm m Z) := by
      classical
      let B := (⋃ m : Fin d, A m)ᶜ
      have hB_m : MeasurableSet B := (MeasurableSet.iUnion hA_m).compl
      have hle1 : (stdNormalPi d).expect H ≤
        (stdNormalPi d).expect (fun Z => ∑ m : Fin d, fm m Z) := by
        have h1 : ∀ Z, H Z ≤ (∑ m : Fin d, fm m Z) + if Z ∈ B then (1 : ℝ) else 0 := fun Z => by
          by_cases hZ : Z ∈ B
          · rw [ite_eq_left hZ]
            have hnn : 0 ≤ ∑ m : Fin d, fm m Z := Finset.sum_nonneg fun m _ => by
              simp only [fm]; split_ifs
              · exact le_min zero_le_one (div_nonneg (rexp_pos _).le (mul_pos ht (hz m)).le)
              · exact le_rfl
            linarith [hH1 Z]
          · rw [ite_eq_right hZ, add_zero, hsum_eq_ae Z (by simpa [B] using hZ)]
        -- Bound expect H via expect_mono + expect_add_fun on (∑ fm) and (if Z ∈ B then H Z else 0)!
        have hdom : (stdNormalPi d).expect H ≤
            (stdNormalPi d).expect (fun Z => (∑ m : Fin d, fm m Z) + if Z ∈ B then H Z else 0) := by
          refine (stdNormalPi d).expect_mono hH_m
            (measurable_add_real (measurable_finset_sum_real Finset.univ fun m _ => hfm_m m)
              (measurable_ite_real hB_m hH_m measurable_const)) fun Z => ?_
          by_cases hZ : Z ∈ B
          · rw [ite_eq_left hZ]
            have hnn : 0 ≤ ∑ m : Fin d, fm m Z := Finset.sum_nonneg fun m _ => by
              simp only [fm]; split_ifs
              · exact le_min zero_le_one (div_nonneg (rexp_pos _).le (mul_pos ht (hz m)).le)
              · exact le_rfl
            linarith
          · rw [ite_eq_right hZ, add_zero, hsum_eq_ae Z (by simpa [B] using hZ)]
        have hsum1 : ∀ Z, (∑ m : Fin d, fm m Z) + (if Z ∈ B then H Z else 0) ≤ 1 := fun Z => by
          by_cases hZ : Z ∈ B
          · rw [ite_eq_left hZ]
            have h0 : ∑ m : Fin d, fm m Z = 0 := Finset.sum_eq_zero fun m _ => by
              have hnot : Z ∉ A m := fun hm => hZ (Set.mem_iUnion.mpr ⟨m, hm⟩)
              simp [fm, hnot]
            rw [h0, zero_add]; exact hH1 Z
          · rw [ite_eq_right hZ, add_zero]; exact hsum_le1 Z
        rw [(stdNormalPi d).expect_add_fun
          (measurable_finset_sum_real Finset.univ fun m _ => hfm_m m)
          (measurable_ite_real hB_m hH_m measurable_const)
          (fun Z => Finset.sum_nonneg fun m _ => by
            simp only [fm]; split_ifs
            · exact le_min zero_le_one (div_nonneg (rexp_pos _).le (mul_pos ht (hz m)).le)
            · exact le_rfl)
          (fun Z => by split_ifs <;> [exact hH0 Z; exact le_rfl]) hsum1] at hdom
        have hB0 : (stdNormalPi d).expect (fun Z => if Z ∈ B then H Z else 0) = 0 := by
          apply le_antisymm _
            ((stdNormalPi d).expect_nonneg (measurable_ite_real hB_m hH_m measurable_const))
          have hleB : (stdNormalPi d).expect (fun Z => if Z ∈ B then H Z else 0) ≤
            (stdNormalPi d).prob B := by
            rw [← (stdNormalPi d).expect_indicator]
            exact (stdNormalPi d).expect_mono (measurable_ite_real hB_m hH_m measurable_const)
              (measurable_ite_real hB_m measurable_const measurable_const)
              (fun Z => by split_ifs <;> [exact hH1 Z; exact le_rfl])
          linarith [hcompl0]
        linarith
      have hle2 : (stdNormalPi d).expect (fun Z => ∑ m : Fin d, fm m Z) ≤
        (stdNormalPi d).expect H := by
        refine (stdNormalPi d).expect_mono
          (measurable_finset_sum_real Finset.univ fun m _ => hfm_m m) hH_m fun Z => ?_
        by_cases hZ : Z ∈ ⋃ m : Fin d, A m
        · rw [hsum_eq_ae Z hZ]
        · have h0 : ∑ m : Fin d, fm m Z = 0 := Finset.sum_eq_zero fun m _ => by
            have hnot : Z ∉ A m := fun hm => hZ (Set.mem_iUnion.mpr ⟨m, hm⟩)
            simp [fm, hnot]
          rw [h0]; exact hH0 Z
      exact le_antisymm hle1 hle2
    change (stdNormalPi d).expect H = _
    rw [hH_eq_sum, (stdNormalPi d).expect_finset_sum_fun Finset.univ (fun m _ => hfm_m m)
      (fun m _ Z => by
        classical simp only [fm]; split_ifs
        · exact le_min zero_le_one (div_nonneg (rexp_pos _).le (mul_pos ht (hz m)).le)
        · exact le_rfl) hsum_le1]
    refine Finset.sum_congr rfl fun m _ => ?_
    -- Compute (stdNormalPi d).expect (fm m) via stdNormalPi_insertIdx m + expect_prod!
    rw [← (stdNormalPi_insertIdx m).expect_eq (hfm_m m), SubProbMeasure.expect_map]
    have hcomp_m : Measurable (fun p : ℝ × (Fin (d - 1) → ℝ) => fm m (insertIdx m p.1 p.2)) :=
      (hfm_m m).comp (measurable_insertIdx m)
    change (stdNormal.prod (stdNormalPi (d - 1))).expect (fun p => fm m (insertIdx m p.1 p.2)) = _
    rw [SubProbMeasure.expect_prod stdNormal (stdNormalPi (d - 1)) hcomp_m]
    refine stdNormal.expect_congr fun x => ?_
    let c_x : ℝ := min 1 (rexp (x - 1 / 2) / (t * z m))
    let box_x : Set (Fin (d - 1) → ℝ) :=
      {u : Fin (d - 1) → ℝ | ∀ i : Fin (d - 1), u i ∈ Set.Iio (x + rlog (z (deleteIdx m i) / z m))}
    have hbox_m : MeasurableSet box_x := by
      have : box_x = ⋂ i,
        (fun u : Fin (d - 1) → ℝ => u i) ⁻¹' Set.Iio (x + rlog (z (deleteIdx m i) / z m)) := by
        ext u; simp [box_x]
      rw [this]; exact MeasurableSet.iInter fun i =>
        (measurable_pi_apply i) (measurableSet_Iio_real _)
    have hslice_eq : ∀ u : Fin (d - 1) → ℝ,
        fm m (insertIdx m x u) = c_x * (by
          classical exact if u ∈ box_x then (1 : ℝ) else 0) := fun u => by
      classical
      have hiff : insertIdx m x u ∈ A m ↔ u ∈ box_x := by
        simp only [A, box_x, Set.mem_ofPred_eq, Set.mem_Iio, insertIdx_self]
        constructor
        · intro h i
          have hi := h (deleteIdx m i) (deleteIdx_ne m i)
          rw [insertIdx_deleteIdx] at hi
          rw [rlog_div (hz (deleteIdx m i)) (hz m)]
          linarith
        · intro h j hjm
          obtain ⟨i, rfl⟩ := deleteIdx_surjective m hjm
          have hi := h i
          rw [insertIdx_deleteIdx]
          rw [rlog_div (hz (deleteIdx m i)) (hz m)] at hi
          linarith
      simp only [fm, insertIdx_self, c_x, hiff]
      split_ifs <;> ring
    classical
    rw [(stdNormalPi (d - 1)).expect_congr hslice_eq,
      (stdNormalPi (d - 1)).expect_const_mul_fun
        (le_min zero_le_one (div_nonneg (rexp_pos _).le (mul_pos ht (hz m)).le)) (min_le_left _ _)
        (measurable_ite_real hbox_m measurable_const measurable_const)
        (fun _ => by split_ifs <;> norm_num) (fun _ => by split_ifs <;> norm_num),
      (stdNormalPi (d - 1)).expect_indicator,
      stdNormalPi, SubProbMeasure.iidSubProb_box stdNormal (fun i => measurableSet_Iio_real _)]
    have hprob_iio : ∀ i : Fin (d - 1),
        stdNormal.prob (Set.Iio (x + rlog (z (deleteIdx m i) / z m))) =
        normalCDF (x + rlog (z (deleteIdx m i) / z m)) := fun i =>
      probMeasureOfCDF_Iio _ _ _ _ _
    simp_rw [hprob_iio]
    change c_x * g m x = g m x * c_x
    ring
  -- Now take t → ∞!
  have ht_left := tailProb_tendsto_tailExp hd (nu0_marginal d) hz
  have ht_right : Tendsto (fun t : ℝ => ∑ m : Fin d,
      t * stdNormal.expect (fun x => g m x * min 1 (rexp (x - 1 / 2) / (t * z m))))
      atTop (𝓝 (huslerReissExponent (isoVariogram d) (isoVariogram_strict d).toVariogram z)) := by
    unfold huslerReissExponent
    refine tendsto_finsetSum Finset.univ fun m _ => ?_
    have hlim_m := stdNormal_tilted_expect_tendsto (hg_cont m) (hg0 m) (hg1 m) (hz m)
    -- Identify stdNormal.expect (fun y => g m (y + 1)) with gaussianCDF (hrCovMatrix
    -- (isoVariogram d) m) ...!
    have hgauss_eq : stdNormal.expect (fun y => g m (y + 1)) =
        gaussianCDF (hrCovMatrix (isoVariogram d) m)
          (hrCovMatrix_posSemidef (isoVariogram_strict d).toVariogram m)
          (fun i => rlog (z (deleteIdx m i) / z m) + isoVariogram d (deleteIdx m i) m / 2) := by
      have harg_eq : ∀ (y : ℝ) (i : Fin (d - 1)),
          y + 1 + rlog (z (deleteIdx m i) / z m) =
          y + (rlog (z (deleteIdx m i) / z m) + isoVariogram d (deleteIdx m i) m / 2) :=
            fun y i => by
        simp [isoVariogram, deleteIdx_ne m i]; ring
      let u_thr : Fin (d - 1) → ℝ := fun i =>
        rlog (z (deleteIdx m i) / z m) + isoVariogram d (deleteIdx m i) m / 2
      have hbox_eq : ∀ y : ℝ, g m (y + 1) =
          (stdNormalPi (d - 1)).prob {u : Fin (d - 1) → ℝ | ∀ i, u i ≤ y + u_thr i} := fun y => by
        have hbox : {u : Fin (d - 1) → ℝ | ∀ i, u i ≤ y + u_thr i} =
            {u : Fin (d - 1) → ℝ | ∀ i, u i ∈ Set.Iic (y + u_thr i)} := rfl
        rw [hbox, stdNormalPi,
          SubProbMeasure.iidSubProb_box stdNormal (fun i => measurableSet_Iic_real _)]
        simp only [g, u_thr, stdNormal_Iic]
        refine Finset.prod_congr rfl fun i _ => congrArg normalCDF (harg_eq y i)
      rw [stdNormal.expect_congr hbox_eq]
      change (stdNormal.prod (stdNormalPi (d - 1))).prob
        {p : ℝ × (Fin (d - 1) → ℝ) | ∀ i : Fin (d - 1), p.2 i ≤ p.1 + u_thr i} = _
      have hset_m :
        MeasurableSet {Z : Fin d → ℝ | ∀ i : Fin (d - 1), Z (deleteIdx m i) - Z m ≤ u_thr i} := by
        have : {Z : Fin d → ℝ | ∀ i : Fin (d - 1), Z (deleteIdx m i) - Z m ≤ u_thr i} =
            ⋂ i, (fun Z : Fin d → ℝ => Z (deleteIdx m i) - Z m) ⁻¹' Set.Iic (u_thr i) := by
              ext Z; simp
        rw [this]
        exact MeasurableSet.iInter fun i =>
          (measurable_sub_real (measurable_pi_apply (deleteIdx m i)) (measurable_pi_apply m))
            (measurableSet_Iic_real _)
      have hpre : (fun p : ℝ × (Fin (d - 1) → ℝ) => insertIdx m p.1 p.2) ⁻¹'
          {Z : Fin d → ℝ | ∀ i : Fin (d - 1), Z (deleteIdx m i) - Z m ≤ u_thr i} =
          {p : ℝ × (Fin (d - 1) → ℝ) | ∀ i : Fin (d - 1), p.2 i ≤ p.1 + u_thr i} := by
        ext ⟨y, u⟩
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, insertIdx_self, insertIdx_deleteIdx]
        refine forall_congr' fun i => by constructor <;> intro h <;> linarith
      rw [← hpre]
      have h1 := stdNormalPi_insertIdx m _ hset_m
      change (stdNormal.prod (stdNormalPi (d - 1))).prob _ =
        (stdNormalPi d).prob {Z : Fin d →
          ℝ | ∀ i : Fin (d - 1), Z (deleteIdx m i) - Z m ≤ u_thr i} at h1
      rw [h1]
      have h2 := isoVariogram_hrCov_realization m {v : Fin (d - 1) → ℝ | ∀ i, v i ≤ u_thr i} (by
        have : {v : Fin (d - 1) → ℝ | ∀ i, v i ≤ u_thr i} = ⋂ i,
          (fun v : Fin (d - 1) → ℝ => v i) ⁻¹' Set.Iic (u_thr i) := by
          ext v; simp
        rw [this]; exact MeasurableSet.iInter fun i =>
          (measurable_pi_apply i) (measurableSet_Iic_real _))
      exact h2
    rwa [hgauss_eq] at hlim_m
  refine tendsto_nhds_unique ht_left (ht_right.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [hdecomp t ht, Finset.mul_sum]

end SpectralLawsAndTilting

/-! ### Section 5B: Standard Exponential Law `exp1` & Strict Bivariate Asymmetry of `nu1` -/

section AsymmetricTailExponent

lemma measurable_rlog : Measurable rlog := by
  rw [measurable_real_iff]
  intro c
  by_cases hc : 0 ≤ c
  · have hset : {x : ℝ | c < rlog x} = Set.Ioi (rexp c) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
      constructor
      · intro h
        have hx : 0 < x := by
          by_contra hle; push Not at hle
          have h0 : rlog x = 0 := by unfold rlog; rw [dite_eq_right (not_lt.mpr hle)]
          linarith
        have := rexp_strictMono h
        rwa [rexp_rlog hx] at this
      · intro h
        have hx : 0 < x := lt_trans (rexp_pos c) h
        rw [← rlog_rexp c]
        exact rlog_strictMonoOn (rexp_pos c) hx h
    rw [hset]; exact measurableSet_Ioi_real _
  · push Not at hc
    have hset : {x : ℝ | c < rlog x} = Set.Iic 0 ∪ Set.Ioi (rexp c) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
      constructor
      · intro h
        by_cases hx : x ≤ 0
        · exact Or.inl hx
        · right
          have hxpos : 0 < x := lt_of_not_ge hx
          have := rexp_strictMono h
          rwa [rexp_rlog hxpos] at this
      · rintro (hx | hx)
        · have h0 : rlog x = 0 := by unfold rlog; rw [dite_eq_right (not_lt.mpr hx)]
          linarith
        · have hxpos : 0 < x := lt_trans (rexp_pos c) hx
          rw [← rlog_rexp c]
          exact rlog_strictMonoOn (rexp_pos c) hxpos hx
    rw [hset]; exact (measurableSet_Iic_real 0).union (measurableSet_Ioi_real _)

/-- Standard `Exp(1)` CDF: `0` for `x ≤ 0`, `1 - exp(-x)` for `x > 0`. -/
noncomputable def exp1CDF (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else 1 - rexp (-x)

lemma exp1CDF_eq_max (x : ℝ) : exp1CDF x = 1 - rexp (-(max 0 x)) := by
  unfold exp1CDF
  by_cases hx : x ≤ 0
  · rw [ite_eq_left hx, max_eq_left hx, neg_zero, rexp_zero, sub_self]
  · rw [ite_eq_right hx, max_eq_right (le_of_not_ge hx)]

lemma exp1CDF_mono : Monotone exp1CDF := by
  intro x y hxy
  rw [exp1CDF_eq_max, exp1CDF_eq_max]
  have h1 : -(max 0 y) ≤ -(max 0 x) := neg_le_neg (max_le_max_left 0 hxy)
  linarith [rexp_strictMono.monotone h1]

lemma exp1CDF_continuous : Continuous exp1CDF := by
  have heq : exp1CDF = fun x => 1 - rexp (-(max 0 x)) := funext exp1CDF_eq_max
  rw [heq]
  exact continuous_const.sub
    (rexp_continuous.comp (continuous_neg.comp (continuous_const.max continuous_id)))

lemma exp1CDF_tendsto_atBot : Tendsto exp1CDF atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
  simp [exp1CDF, hx]

lemma exp1CDF_tendsto_atTop : Tendsto exp1CDF atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => 1 - rexp (-x)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x :=
      (1 : ℝ))).sub (rexp_tendsto_atBot.comp tendsto_neg_atTop_atBot)
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp [exp1CDF, not_le.mpr hx]

/-- Exact standard `Exp(1)` probability measure on `ℝ`. -/
noncomputable def exp1 : SubProbMeasure ℝ :=
  probMeasureOfCDF exp1CDF exp1CDF_mono exp1CDF_continuous exp1CDF_tendsto_atBot
    exp1CDF_tendsto_atTop

lemma exp1_univ : exp1.prob Set.univ = 1 := probMeasureOfCDF_univ _ _ _ _
lemma exp1_Iic (x : ℝ) : exp1.prob (Set.Iic x) = exp1CDF x := probMeasureOfCDF_Iic _ _ _ _ x
lemma exp1_Ioi (x : ℝ) : exp1.prob (Set.Ioi x) = 1 - exp1CDF x := probMeasureOfCDF_Ioi _ _ _ _ x
lemma exp1_Ioc {a b : ℝ} (hab : a ≤ b) : exp1.prob (Set.Ioc a b) = exp1CDF b - exp1CDF a :=
  probMeasureOfCDF_Ioc _ _ _ _ hab

lemma exp1_Ioi_of_nonneg {x : ℝ} (hx : 0 ≤ x) : exp1.prob (Set.Ioi x) = rexp (-x) := by
  rw [exp1_Ioi, exp1CDF_eq_max, max_eq_right hx]; ring

/-- Pushforward of `pareto1` by `rlog` is exact `exp1`. -/
lemma pareto1_map_rlog_eq_exp1 :
    SubProbEq (pareto1.map rlog measurable_rlog) exp1 := by
  refine SubProbMeasure.ext_of_Iic (pareto1_univ.trans exp1_univ.symm) fun c => ?_
  rw [exp1_Iic]
  change pareto1.prob {r : ℝ | rlog r ≤ c} = exp1CDF c
  by_cases hc : c ≤ 0
  · rw [exp1CDF, ite_eq_left hc]
    have hsub : {r : ℝ | rlog r ≤ c} ⊆ Set.Iic 1 := by
      intro r hr
      simp only [Set.mem_ofPred_eq] at hr
      simp only [Set.mem_Iic]
      by_contra hgt; push Not at hgt
      have hpos : 0 < r := lt_trans one_pos hgt
      have hlt : 0 < rlog r := by
        rw [← rlog_one];
          exact rlog_strictMonoOn (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr hpos) hgt
      linarith
    have h1 : pareto1.prob (Set.Iic 1) = 0 := by rw [pareto1_Iic]; simp [paretoCDF]
    exact le_antisymm (le_trans (pareto1.prob_mono (measurable_rlog (measurableSet_Iic_real c))
      (measurableSet_Iic_real 1) hsub) h1.le) (pareto1.prob_nonneg _)
  · push Not at hc
    have hset : {r : ℝ | rlog r ≤ c} = Set.Iic (rexp c) := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_Iic]
      constructor
      · intro hr
        by_cases hr0 : r ≤ 0
        · linarith [rexp_pos c]
        · push Not at hr0
          have := rexp_strictMono.monotone hr
          rwa [rexp_rlog hr0] at this
      · intro hr
        by_cases hr0 : r ≤ 0
        · have h0 : rlog r = 0 := by unfold rlog; rw [dite_eq_right (not_lt.mpr hr0)]
          linarith
        · push Not at hr0
          rw [← rlog_rexp c]
          exact rlog_strictMonoOn.monotoneOn hr0 (rexp_pos c) hr
    have hgt1 : 1 < rexp c := by rw [← rexp_zero]; exact rexp_strictMono hc
    rw [hset, pareto1_Iic, paretoCDF, ite_eq_right (not_le.mpr hgt1), exp1CDF,
      ite_eq_right (not_le.mpr hc),
      rexp_neg, one_div]


end AsymmetricTailExponent
end SolveAll.HuslerReissDomainGoodnessOfFit

end

end Papers.hr_gof
