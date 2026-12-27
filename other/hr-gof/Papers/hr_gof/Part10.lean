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

public import Papers.hr_gof.Part09

/-!
# Unconditional Impossibility of Consistent and Everywhere-Nontrivial Goodness-of-Fit Testing for
the Hüsler–Reiss Domain of Attraction (Part 10)

Part 10 of 13 of the Lean 4 formalization of Hexagon `2612.00918v1`.
-/

namespace Papers.hr_gof

@[expose] public section

open Filter Topology Matrix Set
open scoped ENNReal NNReal BigOperators Function
namespace SolveAll.HuslerReissDomainGoodnessOfFit
section AsymmetricTailExponent

/-- Exact Riemann integral formula for `exp1.expect g` on continuous `g : ℝ → [0, 1]` vanishing on
`[B, ∞)`. -/
lemma exp1_expect_continuous {g : ℝ → ℝ} {B : ℝ} (hB : 0 < B)
    (hg_cont : Continuous g) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (hsupp : ∀ x, B ≤ x → g x = 0) :
    exp1.expect g = riemannInt (fun x => g x * rexp (-x)) 0 B := by
  have hg_meas : Measurable g := measurable_of_continuous_real hg_cont
  have hB_le : (0 : ℝ) ≤ B := hB.le
  have hfg_cont : Continuous (fun x => g x * rexp (-x)) :=
    hg_cont.mul (rexp_continuous.comp continuous_neg)
  have hg_uc : UniformContinuousOn g (Set.Icc 0 B) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn
  have hw_uc : UniformContinuousOn (fun x => rexp (-x)) (Set.Icc 0 B) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (rexp_continuous.comp continuous_neg).continuousOn
  -- Replace g by g_pos = if 0 < x then g x else 0 (equal exp1.expect since exp1(Iic 0) = 0)!
  classical
  let g_pos : ℝ → ℝ := fun x => if x ∈ Set.Ioi (0 : ℝ) then g x else 0
  have hgpos_m : Measurable g_pos :=
    measurable_ite_real (measurableSet_Ioi_real 0) hg_meas measurable_const
  have hIic0 : exp1.prob (Set.Iic 0) = 0 := by rw [exp1_Iic]; simp [exp1CDF]
  have hexp_eq_pos : exp1.expect g = exp1.expect g_pos := by
    apply le_antisymm
    · let g_neg : ℝ → ℝ := fun x => if x ∈ Set.Iic (0 : ℝ) then g x else 0
      have hgneg_m : Measurable g_neg :=
        measurable_ite_real (measurableSet_Iic_real 0) hg_meas measurable_const
      have hsum : g = fun x => g_pos x + g_neg x := by
        ext x; simp only [g_pos, g_neg, Set.mem_Ioi, Set.mem_Iic]
        rcases lt_or_ge 0 x with h | h <;> simp [h, not_lt.mpr, not_le.mpr]
      have hadd := exp1.expect_add_fun hgpos_m hgneg_m
        (fun x => by simp only [g_pos]; split_ifs <;> [exact hg0 x; exact le_rfl])
        (fun x => by simp only [g_neg]; split_ifs <;> [exact hg0 x; exact le_rfl])
        (fun x => by rw [← congrFun hsum x]; exact hg1 x)
      have hneg0 : exp1.expect g_neg = 0 := by
        apply le_antisymm _ (exp1.expect_nonneg hgneg_m)
        have h1 : exp1.expect g_neg ≤ exp1.prob (Set.Iic 0) := by
          rw [← exp1.expect_indicator]
          exact exp1.expect_mono hgneg_m
            (measurable_ite_real (measurableSet_Iic_real 0) measurable_const measurable_const)
            (fun x => by simp only [g_neg]; split_ifs <;> [exact hg1 x; exact le_rfl])
        linarith
      rw [hsum, hadd, hneg0, add_zero]
    · exact exp1.expect_mono hgpos_m hg_meas fun x => by
        simp only [g_pos]; split_ifs <;> [exact le_rfl; exact hg0 x]
  rw [hexp_eq_pos]
  refine eq_of_forall_dist_le fun ε hε => ?_
  rw [Real.dist_eq]
  obtain ⟨δ₁, hδ₁, huc₁⟩ := Metric.uniformContinuousOn_iff.mp hg_uc (min (ε / 3) (ε / (6 * B))) (by
    positivity)
  obtain ⟨δ₂, hδ₂, huc₂⟩ := Metric.uniformContinuousOn_iff.mp hw_uc (ε / (6 * B)) (by positivity)
  have hriem := unifSum_tendsto hB_le hfg_cont.continuousOn
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hriem (ε / 3) (by linarith)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (B / min δ₁ δ₂)
  let N := max (max N₁ N₂) 1
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN_ge1 : N₁ ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN_ge2 : N₂ ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hmesh_lt : B / (N : ℝ) < min δ₁ δ₂ := by
    have hmin_pos : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
    have hN_gt : B / min δ₁ δ₂ < (N : ℝ) := lt_of_lt_of_le hN₂ (by exact_mod_cast hN_ge2)
    rw [div_lt_iff₀ hNr]
    have := (div_lt_iff₀ hmin_pos).mp hN_gt
    linarith
  have hmesh_δ₁ : B / (N : ℝ) < δ₁ := lt_of_lt_of_le hmesh_lt (min_le_left _ _)
  have hmesh_δ₂ : B / (N : ℝ) < δ₂ := lt_of_lt_of_le hmesh_lt (min_le_right _ _)
  let xpt : ℕ → ℝ := fun k => (k : ℝ) * B / (N : ℝ)
  have hxpt_step : ∀ k : ℕ, xpt (k + 1) - xpt k = B / (N : ℝ) := fun k => by
    simp only [xpt]; push_cast; ring
  have hxpt_mono : ∀ k : ℕ, xpt k ≤ xpt (k + 1) := fun k => by
    linarith [hxpt_step k, div_pos hB hNr]
  have hxpt_mem : ∀ k ≤ N, xpt k ∈ Set.Icc 0 B := fun k hk => by
    have hk' : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
    simp only [xpt, Set.mem_Icc]
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hNr]
    have := mul_le_mul_of_nonneg_right hk' hB.le
    linarith
  let s : ℝ → ℝ := fun x =>
    ∑ k ∈ Finset.range N, if x ∈ Set.Ioc (xpt k) (xpt (k + 1)) then g (xpt (k + 1)) else 0
  have hs_meas : Measurable s :=
    measurable_finset_sum_real _ fun k _ =>
      measurable_ite_real (measurableSet_Ioc_real _ _) measurable_const measurable_const
  have hIoc_disj : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ →
      Disjoint (Set.Ioc (xpt k₁) (xpt (k₁ + 1))) (Set.Ioc (xpt k₂) (xpt (k₂ + 1))) := by
    intro k₁ k₂ hne
    wlog hlt : k₁ < k₂ generalizing k₁ k₂
    · exact (this k₂ k₁ hne.symm (by omega)).symm
    rw [Set.disjoint_left]; intro x h1 h2
    have hle : xpt (k₁ + 1) ≤ xpt k₂ := by
      simp only [xpt]
      have hcast : ((k₁ + 1 : ℕ) : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast (by omega : k₁ + 1 ≤ k₂)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcast hB.le) hNr.le
    linarith [h1.2, h2.1]
  have hs_range : ∀ x : ℝ, 0 ≤ s x ∧ s x ≤ 1 := fun x => by
    constructor
    · exact Finset.sum_nonneg fun k _ => by split_ifs <;> [exact hg0 _; exact le_rfl]
    · by_cases hex : ∃ k ∈ Finset.range N, x ∈ Set.Ioc (xpt k) (xpt (k + 1))
      · obtain ⟨k, hk, hxk⟩ := hex
        have hsingle : s x = g (xpt (k + 1)) := by
          simp only [s]; rw [Finset.sum_eq_single k]
          · simp [hxk]
          · intro j _ hjk
            have hnot : x ∉ Set.Ioc (xpt j) (xpt (j + 1)) :=
              Set.disjoint_left.mp (hIoc_disj k j hjk.symm) hxk
            simp [hnot]
          · intro hk'; exact (hk' hk).elim
        rw [hsingle]; exact hg1 _
      · push Not at hex
        have h0 : s x = 0 := Finset.sum_eq_zero fun k hk => by simp [hex k hk]
        rw [h0]; exact zero_le_one
  have hgs_diff : ∀ x : ℝ, |g_pos x - s x| ≤ ε / 3 := by
    intro x
    by_cases hx : x ∈ Set.Ioc 0 B
    · have hxpos : x ∈ Set.Ioi (0 : ℝ) := hx.1
      have hgp : g_pos x = g x := ite_eq_left hxpos
      rw [hgp]
      have hex : ∃ k ∈ Finset.range N, x ∈ Set.Ioc (xpt k) (xpt (k + 1)) := by
        let K := Nat.ceil (x * (N : ℝ) / B) - 1
        have harg_pos : 0 < x * (N : ℝ) / B := div_pos (mul_pos hx.1 hNr) hB
        have hceil_pos : 1 ≤ Nat.ceil (x * (N : ℝ) / B) :=
          Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr harg_pos).ne'
        have harg_le : x * (N : ℝ) / B ≤ (N : ℝ) := by
          rw [div_le_iff₀ hB]
          have := mul_le_mul_of_nonneg_right hx.2 hNr.le
          linarith
        have hceil_le : Nat.ceil (x * (N : ℝ) / B) ≤ N := Nat.ceil_le.mpr harg_le
        refine ⟨K, Finset.mem_range.mpr (by omega), ?_, ?_⟩
        · have hlt : K < Nat.ceil (x * (N : ℝ) / B) := by omega
          have hlt' : (K : ℝ) < x * (N : ℝ) / B := Nat.lt_ceil.mp hlt
          simp only [xpt]
          have h1 : (K : ℝ) * B < x * (N : ℝ) := (lt_div_iff₀ hB).mp hlt'
          exact (div_lt_iff₀ hNr).mpr h1
        · have hK1 : ((K + 1 : ℕ) : ℝ) = (Nat.ceil (x * (N : ℝ) / B) : ℝ) := by
            have : K + 1 = Nat.ceil (x * (N : ℝ) / B) := by omega
            exact_mod_cast this
          have hge : x * (N : ℝ) / B ≤ ((K + 1 : ℕ) : ℝ) := by rw [hK1]; exact Nat.le_ceil _
          simp only [xpt]
          have h1 : x * (N : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * B := (div_le_iff₀ hB).mp hge
          exact (le_div_iff₀ hNr).mpr h1
      obtain ⟨k, hk, hxk⟩ := hex
      have hsingle : s x = g (xpt (k + 1)) := by
        simp only [s]; rw [Finset.sum_eq_single k]
        · simp [hxk]
        · intro j _ hjk
          have hnot : x ∉ Set.Ioc (xpt j) (xpt (j + 1)) :=
            Set.disjoint_left.mp (hIoc_disj k j hjk.symm) hxk
          simp [hnot]
        · intro hk'; exact (hk' hk).elim
      rw [hsingle]
      have hk_lt : k < N := Finset.mem_range.mp hk
      have hdist : dist x (xpt (k + 1)) < δ₁ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxk.2)]
        have : xpt (k + 1) - x < xpt (k + 1) - xpt k := by linarith [hxk.1]
        linarith [hxpt_step k]
      have hlt_uc := huc₁ x ⟨hx.1.le, hx.2⟩ (xpt (k + 1)) (hxpt_mem (k + 1) hk_lt) hdist
      rw [Real.dist_eq] at hlt_uc
      exact le_of_lt (lt_of_lt_of_le hlt_uc (min_le_left _ _))
    · have hg0x : g_pos x = 0 := by
        simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
        rcases hx with hle | hgt
        · simp [g_pos, not_lt.mpr hle]
        · simp only [g_pos, hsupp x hgt.le, ite_self]
      have hs0x : s x = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk_lt : k < N := Finset.mem_range.mp hk
        have hnot : x ∉ Set.Ioc (xpt k) (xpt (k + 1)) := fun hxk => hx ⟨by
          have := (hxpt_mem k hk_lt.le).1; linarith [hxk.1],
          le_trans hxk.2 (hxpt_mem (k + 1) hk_lt).2⟩
        simp [hnot]
      rw [hg0x, hs0x, sub_zero, abs_zero]; linarith
  have hpart1 : |exp1.expect g_pos - exp1.expect s| ≤ ε / 3 := by
    rw [abs_le]; constructor
    · have hle := exp1.expect_add_const_le hs_meas hgpos_m (by linarith : 0 ≤ ε / 3)
        (fun x => by linarith [(abs_le.mp (hgs_diff x)).1]) (fun x => (hs_range x).1)
        (fun x => by simp only [g_pos]; split_ifs <;> [exact hg0 x; exact le_rfl])
        (fun x => by simp only [g_pos]; split_ifs <;> [exact hg1 x; exact zero_le_one])
      rw [exp1_univ, mul_one] at hle; linarith
    · have hle := exp1.expect_add_const_le hgpos_m hs_meas (by linarith : 0 ≤ ε / 3)
        (fun x => by linarith [(abs_le.mp (hgs_diff x)).2])
        (fun x => by simp only [g_pos]; split_ifs <;> [exact hg0 x; exact le_rfl])
        (fun x => (hs_range x).1) (fun x => (hs_range x).2)
      rw [exp1_univ, mul_one] at hle; linarith
  have hs_exp : exp1.expect s = ∑ k ∈ Finset.range N,
      g (xpt (k + 1)) * riemannInt (fun x => rexp (-x)) (xpt k) (xpt (k + 1)) := by
    have hsum := exp1.expect_finset_sum_fun (Finset.range N)
      (f := fun k x => if x ∈ Set.Ioc (xpt k) (xpt (k + 1)) then g (xpt (k + 1)) else 0)
      (fun k _ =>
        measurable_ite_real (measurableSet_Ioc_real _ _) measurable_const measurable_const)
      (fun k _ x => by split_ifs <;> [exact hg0 _; exact le_rfl])
      (fun x => (hs_range x).2)
    rw [hsum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < N := Finset.mem_range.mp hk
    have hconst : (fun x => if x ∈ Set.Ioc (xpt k) (xpt (k + 1)) then g (xpt (k + 1)) else 0) =
        fun x => g (xpt (k + 1)) * (if x ∈ Set.Ioc (xpt k) (xpt (k + 1)) then (1 : ℝ) else 0) := by
      ext x; split_ifs <;> ring
    rw [hconst, exp1.expect_const_mul_fun (hg0 _) (hg1 _)
      (measurable_ite_real (measurableSet_Ioc_real _ _) measurable_const measurable_const)
      (fun _ => by split_ifs <;> norm_num) (fun _ => by split_ifs <;> norm_num),
      exp1.expect_indicator, exp1_Ioc (hxpt_mono k), riemannInt_rexp_neg (hxpt_mono k)]
    have h1 : 0 ≤ xpt k := (hxpt_mem k hk_lt.le).1
    have h2 : 0 ≤ xpt (k + 1) := (hxpt_mem (k + 1) hk_lt).1
    rw [exp1CDF_eq_max, exp1CDF_eq_max, max_eq_right h1, max_eq_right h2]
    ring
  have hpart2 : |exp1.expect s - unifSum (fun x => g x * rexp (-x)) 0 B N| ≤ ε / 3 := by
    rw [hs_exp]
    have hriem_eq : unifSum (fun x => g x * rexp (-x)) 0 B N =
        ∑ k ∈ Finset.range N, (B / (N : ℝ)) * (g (xpt k) * rexp (-(xpt k))) := by
      unfold unifSum
      rw [sub_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by simp only [xpt, zero_add]
    rw [hriem_eq, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hterm : ∀ k ∈ Finset.range N,
        |g (xpt (k + 1)) * riemannInt (fun x => rexp (-x)) (xpt k) (xpt (k + 1)) -
          (B / (N : ℝ)) * (g (xpt k) * rexp (-(xpt k)))| ≤
        (B / (N : ℝ)) * (ε / (3 * B)) := by
      intro k hk
      have hk_lt : k < N := Finset.mem_range.mp hk
      have hint_diff : |riemannInt (fun x => rexp (-x)) (xpt k) (xpt (k + 1)) -
          (B / (N : ℝ)) * rexp (-(xpt k))| ≤ (B / (N : ℝ)) * (ε / (6 * B)) := by
        have hconst : (B / (N : ℝ)) * rexp (-(xpt k)) =
            riemannInt (fun _ => rexp (-(xpt k))) (xpt k) (xpt (k + 1)) := by
          rw [riemannInt_const, hxpt_step k]; ring
        have hrexp_cont : ContinuousOn (fun x : ℝ => rexp (-x)) (Set.Icc (xpt k) (xpt (k + 1))) :=
          (rexp_continuous.comp continuous_neg).continuousOn
        rw [hconst, ← riemannInt_sub (f := fun x => rexp (-x)) (g := fun _ => rexp (-(xpt k)))
          (hxpt_mono k) hrexp_cont continuousOn_const]
        refine le_trans (riemannInt_abs_le (hxpt_mono k) (hrexp_cont.sub continuousOn_const)) ?_
        have hmono := riemannInt_mono (f := fun x => |rexp (-x) - rexp (-(xpt k))|)
          (g := fun _ => ε / (6 * B)) (hxpt_mono k)
          (continuous_abs.comp_continuousOn (hrexp_cont.sub (continuousOn_const (c :=
            rexp (-(xpt k))))))
          continuousOn_const fun x hx => ?_
        · rw [riemannInt_const, hxpt_step k] at hmono
          linarith
        · have hx_mem : x ∈ Set.Icc 0 B :=
            ⟨le_trans (hxpt_mem k hk_lt.le).1 hx.1, le_trans hx.2 (hxpt_mem (k + 1) hk_lt).2⟩
          have hdist : dist x (xpt k) < δ₂ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
            have : x - xpt k ≤ xpt (k + 1) - xpt k := by linarith [hx.2]
            linarith [hxpt_step k]
          exact le_of_lt (by
            simpa [Real.dist_eq] using huc₂ x hx_mem (xpt k) (hxpt_mem k hk_lt.le) hdist)
      have hg_diff : |g (xpt (k + 1)) - g (xpt k)| ≤ ε / (6 * B) := by
        have hdist : dist (xpt (k + 1)) (xpt k) < δ₁ := by
          rw [Real.dist_eq, hxpt_step k, abs_of_pos (div_pos hB hNr)]; exact hmesh_δ₁
        have hlt := huc₁ (xpt (k + 1)) (hxpt_mem (k + 1) hk_lt) (xpt k) (hxpt_mem k hk_lt.le) hdist
        rw [Real.dist_eq] at hlt
        exact le_of_lt (lt_of_lt_of_le hlt (min_le_right _ _))
      have hexp_le1 : rexp (-(xpt k)) ≤ 1 := by
        rw [← rexp_zero]; exact rexp_strictMono.monotone (by linarith [(hxpt_mem k hk_lt.le).1])
      have hdecomp : g (xpt (k + 1)) * riemannInt (fun x => rexp (-x)) (xpt k) (xpt (k + 1)) -
          (B / (N : ℝ)) * (g (xpt k) * rexp (-(xpt k))) =
          g (xpt (k + 1)) * (riemannInt (fun x => rexp (-x)) (xpt k) (xpt (k + 1)) -
            (B / (N : ℝ)) * rexp (-(xpt k))) +
          ((B / (N : ℝ)) * rexp (-(xpt k))) * (g (xpt (k + 1)) - g (xpt k)) := by ring
      rw [hdecomp]
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hg0 _),
        abs_of_nonneg (mul_nonneg (div_nonneg hB.le hNr.le) (rexp_pos _).le)]
      have h1 : g (xpt (k + 1)) * |riemannInt (fun x => rexp (-x)) (xpt k) (xpt (k + 1)) -
          (B / (N : ℝ)) * rexp (-(xpt k))| ≤ 1 * ((B / (N : ℝ)) * (ε / (6 * B))) :=
        mul_le_mul (hg1 _) hint_diff (abs_nonneg _) zero_le_one
      have h2 : (B / (N : ℝ)) * rexp (-(xpt k)) * |g (xpt (k + 1)) - g (xpt k)| ≤
          ((B / (N : ℝ)) * 1) * (ε / (6 * B)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp_le1 (div_nonneg hB.le hNr.le)) hg_diff
          (abs_nonneg _)
          (by positivity)
      have hsum_eq : 1 * ((B / (N : ℝ)) * (ε / (6 * B))) + ((B / (N : ℝ)) * 1) * (ε / (6 * B)) =
          (B / (N : ℝ)) * (ε / (3 * B)) := by ring
      linarith
    calc ∑ k ∈ Finset.range N,
            |g (xpt (k + 1)) * riemannInt (fun x => rexp (-x)) (xpt k) (xpt (k + 1)) -
              (B / (N : ℝ)) * (g (xpt k) * rexp (-(xpt k)))|
        ≤ ∑ _k ∈ Finset.range N, ((B / (N : ℝ)) * (ε / (3 * B))) := Finset.sum_le_sum hterm
      _ = (N : ℝ) * ((B / (N : ℝ)) * (ε / (3 * B))) := by simp
      _ = ε / 3 := by field_simp [hNr.ne', hB.ne']
  have hpart3 : |unifSum (fun x => g x * rexp (-x)) 0 B N -
    riemannInt (fun x => g x * rexp (-x)) 0 B| ≤ ε / 3 :=
    le_of_lt (by simpa [Real.dist_eq] using hN₁ N hN_ge1)
  have htri : exp1.expect g_pos - riemannInt (fun x => g x * rexp (-x)) 0 B =
      (exp1.expect g_pos - exp1.expect s) +
      (exp1.expect s - unifSum (fun x => g x * rexp (-x)) 0 B N) +
      (unifSum (fun x => g x * rexp (-x)) 0 B N - riemannInt (fun x => g x * rexp (-x)) 0 B) := by
        ring
  rw [htri]
  refine le_trans (abs_add_le _ _) ?_
  refine le_trans (add_le_add (abs_add_le _ _) le_rfl) ?_
  linarith

/-! #### Exact Joint Tail Probability `asymSurv`, Antisymmetry `asymDiff` & Strict Bivariate
Asymmetry of `nu1` -/

/-- Exact joint survival probability `p(a, b) = P(Z₀ > a ∧ Y₁ > b)` for the asymmetric spectral
pair `(Z₀, Y₁)`. -/
noncomputable def asymSurv (a b : ℝ) : ℝ :=
  let Sa := 1 - normalCDF a
  let Sb := 1 - normalCDF b
  if 0 ≤ a then Sa * (2 * Sb - Sb ^ 2) else Sb - Sb ^ 2 + Sa * Sb ^ 2

/-- Asymmetry discrepancy `h(a, b) = p(a, b) - p(b, a)`. -/
noncomputable def asymDiff (a b : ℝ) : ℝ :=
  asymSurv a b - asymSurv b a

lemma asymSurv_nonneg (a b : ℝ) : 0 ≤ asymSurv a b := by
  unfold asymSurv
  have hSa0 : 0 ≤ 1 - normalCDF a := sub_nonneg.mpr (normalCDF_lt_one a).le
  have hSb0 : 0 ≤ 1 - normalCDF b := sub_nonneg.mpr (normalCDF_lt_one b).le
  have hSb1 : 1 - normalCDF b ≤ 1 := by linarith [normalCDF_pos b]
  split_ifs
  · refine mul_nonneg hSa0 ?_
    have : (1 - normalCDF b) ^ 2 ≤ 1 - normalCDF b := by nlinarith
    linarith
  · have : (1 - normalCDF b) ^ 2 ≤ 1 - normalCDF b := by nlinarith
    have h2 : 0 ≤ (1 - normalCDF a) * (1 - normalCDF b) ^ 2 := mul_nonneg hSa0 (sq_nonneg _)
    linarith

lemma asymSurv_le_one (a b : ℝ) : asymSurv a b ≤ 1 := by
  unfold asymSurv
  dsimp only
  have hSa0 : 0 ≤ 1 - normalCDF a := sub_nonneg.mpr (normalCDF_lt_one a).le
  have hSa1 : 1 - normalCDF a ≤ 1 := by linarith [normalCDF_pos a]
  have hSb0 : 0 ≤ 1 - normalCDF b := sub_nonneg.mpr (normalCDF_lt_one b).le
  have hSb1 : 1 - normalCDF b ≤ 1 := by linarith [normalCDF_pos b]
  split_ifs
  · have h1 : 2 * (1 - normalCDF b) - (1 - normalCDF b) ^ 2 = 1 - (normalCDF b) ^ 2 := by ring
    rw [h1]
    have h2 : 1 - (normalCDF b) ^ 2 ≤ 1 := by linarith [sq_nonneg (normalCDF b)]
    have h3 : 0 ≤ 1 - (normalCDF b) ^ 2 := by nlinarith [normalCDF_pos b, normalCDF_lt_one b]
    exact (mul_le_of_le_one_left h3 hSa1).trans h2
  · have h1 : (1 - normalCDF a) * (1 - normalCDF b) ^ 2 ≤ 1 * (1 - normalCDF b) ^ 2 :=
      mul_le_mul_of_nonneg_right hSa1 (sq_nonneg _)
    linarith

lemma asymSurv_continuous : Continuous (fun p : ℝ × ℝ => asymSurv p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ => asymSurv p.1 p.2) = fun p =>
      let Sa := 1 - normalCDF p.1
      let Sb := 1 - normalCDF p.2
      min (1 / 2) Sa * (2 * Sb - Sb ^ 2) + max 0 (Sa - 1 / 2) * Sb ^ 2 := by
    ext ⟨a, b⟩
    simp only [asymSurv]
    have hSa_half : 0 ≤ a ↔ 1 - normalCDF a ≤ 1 / 2 := by
      constructor
      · intro ha; linarith [normalCDF_strictMono.monotone ha, normalCDF_zero]
      · intro h; by_contra hlt; push Not at hlt
        linarith [normalCDF_strictMono hlt, normalCDF_zero]
    by_cases ha : 0 ≤ a
    · have hle : 1 - normalCDF a ≤ 1 / 2 := hSa_half.mp ha
      rw [ite_eq_left ha, min_eq_right hle, max_eq_left (by linarith)]; ring
    · have hgt : 1 / 2 < 1 - normalCDF a := by
        by_contra hle; push Not at hle; exact ha (hSa_half.mpr hle)
      rw [ite_eq_right ha, min_eq_left hgt.le, max_eq_right (by linarith)]; ring
  rw [heq]
  have hSa : Continuous (fun p : ℝ × ℝ => 1 - normalCDF p.1) :=
    continuous_const.sub (normalCDF_continuous.comp continuous_fst)
  have hSb : Continuous (fun p : ℝ × ℝ => 1 - normalCDF p.2) :=
    continuous_const.sub (normalCDF_continuous.comp continuous_snd)
  exact ((continuous_const.min hSa).mul ((continuous_const.mul hSb).sub (hSb.pow 2))).add
    ((continuous_const.max (hSa.sub continuous_const)).mul (hSb.pow 2))

lemma asymDiff_continuous : Continuous (fun p : ℝ × ℝ => asymDiff p.1 p.2) :=
  asymSurv_continuous.sub (asymSurv_continuous.comp continuous_swap)

/-- Exact reflection antisymmetry: `h(-b, -a) = -h(a, b)` for ALL `a < b`! -/
lemma asymDiff_reflect {a b : ℝ} (hab : a < b) : asymDiff (-b) (-a) = -asymDiff a b := by
  unfold asymDiff asymSurv
  have hSna : 1 - normalCDF (-a) = normalCDF a := by rw [normalCDF_neg]; ring
  have hSnb : 1 - normalCDF (-b) = normalCDF b := by rw [normalCDF_neg]; ring
  by_cases ha : 0 ≤ a
  · have hb : 0 ≤ b := by linarith
    have hnb : ¬ (0 ≤ -b) := by linarith
    by_cases ha0 : a = 0
    · subst ha0
      have hnb' : ¬ (0 ≤ -b) := by linarith
      simp only [le_refl, ↓reduceIte, hb, hnb', neg_zero, hSnb, normalCDF_zero]
      ring
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hna' : ¬ (0 ≤ -a) := by linarith
      simp only [ha, hb, hnb, hna', ↓reduceIte, hSna, hSnb]
      ring
  · push Not at ha
    by_cases hb : 0 ≤ b
    · by_cases hb0 : b = 0
      · subst hb0
        have hna : 0 ≤ -a := by linarith
        simp only [not_le.mpr ha, le_refl, ↓reduceIte, neg_zero, hna, hSna, normalCDF_zero]
        ring
      · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        have hnb : ¬ (0 ≤ -b) := by linarith
        have hna : 0 ≤ -a := by linarith
        simp only [not_le.mpr ha, hb, hnb, hna, ↓reduceIte, hSna, hSnb]
        ring
    · push Not at hb
      have hnb : 0 ≤ -b := by linarith
      have hna : 0 ≤ -a := by linarith
      simp only [not_le.mpr ha, not_le.mpr hb, hnb, hna, ↓reduceIte, hSna, hSnb]
      ring

/-- Strict positivity on the upper half-plane: `a < b ∧ 0 < a + b → 0 < h(a, b)`! -/
lemma asymDiff_pos {a b : ℝ} (hab : a < b) (hsum : 0 < a + b) : 0 < asymDiff a b := by
  unfold asymDiff asymSurv
  have hb_pos : 0 < b := by linarith
  have hb0 : 0 ≤ b := hb_pos.le
  have hSa_pos : 0 < 1 - normalCDF a := sub_pos.mpr (normalCDF_lt_one a)
  have hSb_pos : 0 < 1 - normalCDF b := sub_pos.mpr (normalCDF_lt_one b)
  by_cases ha : 0 ≤ a
  · simp only [ha, hb0, ↓reduceIte]
    have hfact : (1 - normalCDF a) * (2 * (1 - normalCDF b) - (1 - normalCDF b) ^ 2) -
        (1 - normalCDF b) * (2 * (1 - normalCDF a) - (1 - normalCDF a) ^ 2) =
        (1 - normalCDF a) * (1 - normalCDF b) * (normalCDF b - normalCDF a) := by ring
    rw [hfact]
    exact mul_pos (mul_pos hSa_pos hSb_pos) (sub_pos.mpr (normalCDF_strictMono hab))
  · simp only [ha, hb0, ↓reduceIte]
    have hfact :
      ((1 - normalCDF b) - (1 - normalCDF b) ^ 2 + (1 - normalCDF a) * (1 - normalCDF b) ^ 2) -
        (1 - normalCDF b) * (2 * (1 - normalCDF a) - (1 - normalCDF a) ^ 2) =
        (1 - normalCDF b) * normalCDF a * (normalCDF a + normalCDF b - 1) := by ring
    rw [hfact]
    have hgt : 0 < normalCDF a + normalCDF b - 1 := by
      have h1 : normalCDF (-a) < normalCDF b := normalCDF_strictMono (by linarith)
      rw [normalCDF_neg] at h1; linarith
    exact mul_pos (mul_pos hSb_pos (normalCDF_pos a)) hgt

/-- Exact evaluation of the bivariate joint survival probability under `nu1 hd`. -/
lemma nu1_joint_surv_eq {d : ℕ} (hd : 2 ≤ d) (a b : ℝ) :
    (nu1 hd).prob {w : Fin d →
      ℝ | rexp (a - 1 / 2) < w ⟨0, by omega⟩ ∧ rexp (b - 1 / 2) < w ⟨1, by omega⟩} =
      asymSurv a b := by
  let k₀ : Fin (d + 1) := ⟨0, by omega⟩
  let k₁ : Fin (d + 1) := ⟨1, by omega⟩
  let kd : Fin (d + 1) := ⟨d, by omega⟩
  have h01 : k₀ ≠ k₁ := Fin.ne_of_val_ne (by simp [k₀, k₁])
  have h0d : k₀ ≠ kd := Fin.ne_of_val_ne (by simp [k₀, kd]; omega)
  have h1d : k₁ ≠ kd := Fin.ne_of_val_ne (by simp [k₁, kd]; omega)
  have h01_d : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by simp)
  change (stdNormalPi (d + 1)).prob
    ((asymMap hd) ⁻¹' {w | rexp (a - 1 / 2) < w ⟨0, by omega⟩ ∧
      rexp (b - 1 / 2) < w ⟨1, by omega⟩}) = asymSurv a b
  have hpre :
    (asymMap hd) ⁻¹' {w | rexp (a - 1 / 2) < w ⟨0, by omega⟩ ∧ rexp (b - 1 / 2) < w ⟨1, by omega⟩} =
      {z : Fin (d + 1) → ℝ | a < z k₀ ∧
        b < (if 0 ≤ z k₀ then max (z k₁) (z kd) else min (z k₁) (z kd))} := by
    ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, asymMap, h01_d, ↓reduceIte]
    have hiff : ∀ u v : ℝ, rexp (u - 1 / 2) < rexp (v - 1 / 2) ↔ u < v := fun u v => by
      constructor
      · intro h; by_contra hle; push Not at hle
        exact not_lt.mpr (rexp_strictMono.monotone (by linarith)) h
      · intro h; exact rexp_strictMono (by linarith)
    rw [hiff, hiff]
  rw [hpre]
  -- Helper: box probability for 3-coordinate events on (k₀, k₁, kd)!
  have hbox3 : ∀ (S0 S1 Sd : Set ℝ), MeasurableSet S0 → MeasurableSet S1 → MeasurableSet Sd →
      (stdNormalPi (d + 1)).prob {z : Fin (d + 1) → ℝ | z k₀ ∈ S0 ∧ z k₁ ∈ S1 ∧ z kd ∈ Sd} =
      stdNormal.prob S0 * stdNormal.prob S1 * stdNormal.prob Sd := by
    intro S0 S1 Sd hS0 hS1 hSd
    let s : Fin (d + 1) → Set ℝ := fun k =>
      if k = k₀ then S0 else if k = k₁ then S1 else if k = kd then Sd else Set.univ
    have hs : ∀ k, MeasurableSet (s k) := fun k => by
      dsimp only [s]; split_ifs
      · exact hS0
      · exact hS1
      · exact hSd
      · exact MeasurableSet.univ
    have heq : {z : Fin (d + 1) → ℝ | z k₀ ∈ S0 ∧ z k₁ ∈ S1 ∧ z kd ∈ Sd} = {z | ∀ k, z k ∈ s k} :=
      by
      ext z; simp only [Set.mem_ofPred_eq, s]
      constructor
      · rintro ⟨h0, h1, hd'⟩ k; split_ifs with e0 e1 ed
        · subst e0; exact h0
        · subst e1; exact h1
        · subst ed; exact hd'
        · trivial
      · intro h
        have h0 := h k₀; simp only [↓reduceIte] at h0
        have h1 := h k₁; simp only [h01.symm, ↓reduceIte] at h1
        have hd' := h kd; simp only [h0d.symm, h1d.symm, ↓reduceIte] at hd'
        exact ⟨h0, h1, hd'⟩
    rw [heq, stdNormalPi, SubProbMeasure.iidSubProb_box stdNormal hs]
    have hterm : ∀ k : Fin (d + 1), stdNormal.prob (s k) =
        (if k = k₀ then stdNormal.prob S0 else 1) * (if k = k₁ then stdNormal.prob S1 else 1) *
        (if k = kd then stdNormal.prob Sd else 1) := fun k => by
      dsimp only [s]
      by_cases e0 : k = k₀
      · subst e0; simp [h01, h0d]
      · by_cases e1 : k = k₁
        · subst e1; simp [h01.symm, h1d]
        · by_cases ed : k = kd
          · subst ed; simp [h0d.symm, h1d.symm]
          · simp [e0, e1, ed, stdNormal_univ]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp
  have hmeas3 : ∀ (S0 S1 Sd : Set ℝ), MeasurableSet S0 → MeasurableSet S1 → MeasurableSet Sd →
      MeasurableSet {z : Fin (d + 1) → ℝ | z k₀ ∈ S0 ∧ z k₁ ∈ S1 ∧ z kd ∈ Sd} :=
        fun S0 S1 Sd h0 h1 hd' =>
    ((measurable_pi_apply k₀) h0).inter
      (((measurable_pi_apply k₁) h1).inter ((measurable_pi_apply kd) hd'))
  by_cases ha : 0 ≤ a
  -- Case 0 ≤ a: a < z k₀ implies 0 ≤ z k₀, so max (z k₁) (z kd) > b ↔ (z k₁ > b) ∨ (z k₁ ≤ b ∧ z
  -- kd > b)!
  · let E1 :=
      {z : Fin (d + 1) → ℝ | z k₀ ∈ Set.Ioi a ∧ z k₁ ∈ Set.Ioi b ∧ z kd ∈ (Set.univ : Set ℝ)}
    let E2 := {z : Fin (d + 1) → ℝ | z k₀ ∈ Set.Ioi a ∧ z k₁ ∈ Set.Iic b ∧ z kd ∈ Set.Ioi b}
    have hunion : {z : Fin (d + 1) → ℝ | a < z k₀ ∧
        b < (if 0 ≤ z k₀ then max (z k₁) (z kd) else min (z k₁) (z kd))} = E1 ∪ E2 := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_union, E1, E2, Set.mem_Ioi, Set.mem_Iic,
        Set.mem_univ, and_true]
      constructor
      · rintro ⟨h0, h1⟩
        have h0' : 0 ≤ z k₀ := by linarith
        rw [ite_eq_left h0', lt_max_iff] at h1
        by_cases hz1 : b < z k₁
        · exact Or.inl ⟨h0, hz1⟩
        · exact Or.inr ⟨h0, not_lt.mp hz1, h1.resolve_left hz1⟩
      · rintro (⟨h0, h1⟩ | ⟨h0, _, hd'⟩)
        · have h0' : 0 ≤ z k₀ := by linarith
          exact ⟨h0, by rw [ite_eq_left h0']; exact lt_max_of_lt_left h1⟩
        · have h0' : 0 ≤ z k₀ := by linarith
          exact ⟨h0, by rw [ite_eq_left h0']; exact lt_max_of_lt_right hd'⟩
    have hdisj : Disjoint E1 E2 := by
      rw [Set.disjoint_left]; rintro z ⟨_, h1, _⟩ ⟨_, h2, _⟩
      exact not_le.mpr (Set.mem_Ioi.mp h1) (Set.mem_Iic.mp h2)
    rw [hunion, (stdNormalPi (d + 1)).prob_union
      (hmeas3 _ _ _ (measurableSet_Ioi_real a) (measurableSet_Ioi_real b) MeasurableSet.univ)
      (hmeas3 _ _ _ (measurableSet_Ioi_real a) (measurableSet_Iic_real b)
        (measurableSet_Ioi_real b)) hdisj,
      hbox3 _ _ _ (measurableSet_Ioi_real a) (measurableSet_Ioi_real b) MeasurableSet.univ,
      hbox3 _ _ _ (measurableSet_Ioi_real a) (measurableSet_Iic_real b) (measurableSet_Ioi_real b),
      stdNormal_Ioi, stdNormal_Ioi, stdNormal_Iic, stdNormal_univ, asymSurv, ite_eq_left ha]
    ring
  · -- Case a < 0: split into (0 ≤ z k₀ ∧ max > b) ∪ (a < z k₀ < 0 ∧ min > b)!
    push Not at ha
    let E1 :=
      {z : Fin (d + 1) → ℝ | z k₀ ∈ Set.Ici 0 ∧ z k₁ ∈ Set.Ioi b ∧ z kd ∈ (Set.univ : Set ℝ)}
    let E2 := {z : Fin (d + 1) → ℝ | z k₀ ∈ Set.Ici 0 ∧ z k₁ ∈ Set.Iic b ∧ z kd ∈ Set.Ioi b}
    let E3 := {z : Fin (d + 1) → ℝ | z k₀ ∈ Set.Ioo a 0 ∧ z k₁ ∈ Set.Ioi b ∧ z kd ∈ Set.Ioi b}
    have hunion : {z : Fin (d + 1) → ℝ | a < z k₀ ∧
        b < (if 0 ≤ z k₀ then max (z k₁) (z kd) else min (z k₁) (z kd))} = (E1 ∪ E2) ∪ E3 := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_union, E1, E2, E3, Set.mem_Ici, Set.mem_Ioi,
        Set.mem_Iic, Set.mem_Ioo, Set.mem_univ, and_true]
      constructor
      · rintro ⟨h0, h1⟩
        by_cases hz0 : 0 ≤ z k₀
        · rw [ite_eq_left hz0, lt_max_iff] at h1
          left
          by_cases hz1 : b < z k₁
          · exact Or.inl ⟨hz0, hz1⟩
          · exact Or.inr ⟨hz0, not_lt.mp hz1, h1.resolve_left hz1⟩
        · rw [ite_eq_right hz0, lt_min_iff] at h1
          exact Or.inr ⟨⟨h0, lt_of_not_ge hz0⟩, h1.1, h1.2⟩
      · rintro ((⟨hz0, h1⟩ | ⟨hz0, _, hd'⟩) | ⟨⟨h0, hz0⟩, h1, hd'⟩)
        · exact ⟨by linarith, by rw [ite_eq_left hz0]; exact lt_max_of_lt_left h1⟩
        · exact ⟨by linarith, by rw [ite_eq_left hz0]; exact lt_max_of_lt_right hd'⟩
        · exact ⟨h0, by rw [ite_eq_right (not_le.mpr hz0)]; exact lt_min h1 hd'⟩
    have hdisj12 : Disjoint E1 E2 := by
      rw [Set.disjoint_left]; rintro z ⟨_, h1, _⟩ ⟨_, h2, _⟩
      exact not_le.mpr (Set.mem_Ioi.mp h1) (Set.mem_Iic.mp h2)
    have hdisj123 : Disjoint (E1 ∪ E2) E3 := by
      rw [Set.disjoint_left]; rintro z (⟨h0, _, _⟩ | ⟨h0, _, _⟩) ⟨h3, _, _⟩
      · exact not_lt.mpr (Set.mem_Ici.mp h0) (Set.mem_Ioo.mp h3).2
      · exact not_lt.mpr (Set.mem_Ici.mp h0) (Set.mem_Ioo.mp h3).2
    have hm1 :=
      hmeas3 _ _ _ (measurableSet_Ici_real 0) (measurableSet_Ioi_real b) MeasurableSet.univ
    have hm2 :=
      hmeas3 _ _ _ (measurableSet_Ici_real 0) (measurableSet_Iic_real b) (measurableSet_Ioi_real b)
    have hm3 :=
      hmeas3 _ _ _ (measurableSet_Ioo_real a 0) (measurableSet_Ioi_real b)
      (measurableSet_Ioi_real b)
    rw [hunion, (stdNormalPi (d + 1)).prob_union (hm1.union hm2) hm3 hdisj123,
      (stdNormalPi (d + 1)).prob_union hm1 hm2 hdisj12,
      hbox3 _ _ _ (measurableSet_Ici_real 0) (measurableSet_Ioi_real b) MeasurableSet.univ,
      hbox3 _ _ _ (measurableSet_Ici_real 0) (measurableSet_Iic_real b) (measurableSet_Ioi_real b),
      hbox3 _ _ _ (measurableSet_Ioo_real a 0) (measurableSet_Ioi_real b)
        (measurableSet_Ioi_real b),
      stdNormal_Ioi, stdNormal_Iic, stdNormal_univ, stdNormal_Ioo ha.le,
      show stdNormal.prob (Set.Ici 0) = 1 - normalCDF 0 from probMeasureOfCDF_Ici _ _ _ _ 0,
      normalCDF_zero, asymSurv, ite_eq_right (not_le.mpr ha)]
    ring

/-- **Strict Bivariate Asymmetry of `tailExp (nu1 hd)`:** there exists `c₁ > 0` such that for all
`M > 0`, `tailExp (nu1 hd) (bivVec hd 2 1 M) - tailExp (nu1 hd) (bivVec hd 1 2 M) ≥ c₁ - d / M`. -/
theorem tailExp_nu1_biv_asym {d : ℕ} (hd : 2 ≤ d) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ M : ℝ, 0 < M →
      c₁ - (d : ℝ) / M ≤
        tailExp (nu1 hd) (bivVec hd 2 1 M) - tailExp (nu1 hd) (bivVec hd 1 2 M) := by
  let δ : ℝ := rlog 2
  have hδ_pos : 0 < δ := by
    rw [← rlog_one]
    exact rlog_strictMonoOn (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr two_pos) (by norm_num)
  let q : ℝ → ℝ := fun u => asymDiff (u - δ / 2) (u + δ / 2)
  have hq_cont : Continuous q :=
    asymDiff_continuous.comp
      ((continuous_id.sub continuous_const).prodMk (continuous_id.add continuous_const))
  have hq_odd : ∀ u : ℝ, q (-u) = -q u := fun u => by
    have h := asymDiff_reflect (a := u - δ / 2) (b := u + δ / 2) (by linarith)
    simp only [q]
    have h1 : -(u + δ / 2) = -u - δ / 2 := by ring
    have h2 : -(u - δ / 2) = -u + δ / 2 := by ring
    rwa [h1, h2] at h
  have hq_pos : ∀ u : ℝ, 0 < u → 0 < q u := fun u hu =>
    asymDiff_pos (by linarith) (by linarith)
  have hq_nn : ∀ u : ℝ, 0 ≤ u → 0 ≤ q u := fun u hu => by
    rcases lt_or_eq_of_le hu with hpos | rfl
    · exact (hq_pos u hpos).le
    · have := hq_odd 0; simp only [neg_zero] at this; linarith
  -- Positive constant c₁ = rexp (-1/2 - δ/2) * ∫_1^2 q(u) * (rexp u - rexp (-u)) du > 0!
  let Φ : ℝ → ℝ := fun u => q u * (rexp u - rexp (-u))
  have hΦ_cont : Continuous Φ :=
    hq_cont.mul (rexp_continuous.sub (rexp_continuous.comp continuous_neg))
  have hΦ_nn : ∀ u : ℝ, 0 ≤ u → 0 ≤ Φ u := fun u hu => by
    refine mul_nonneg (hq_nn u hu) (sub_nonneg.mpr (rexp_strictMono.monotone (by linarith)))
  have hΦ_pos_on : ∀ u ∈ Set.Icc (1 : ℝ) 2, 0 < Φ u := fun u hu =>
    mul_pos (hq_pos u (by linarith [hu.1])) (sub_pos.mpr (rexp_strictMono (by linarith [hu.1])))
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
    (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_isMinOn ⟨(1 : ℝ),
      by norm_num⟩ hΦ_cont.continuousOn
  have hc₀_pos : 0 < Φ u₀ := hΦ_pos_on u₀ hu₀_mem
  have hint12_pos : 0 < riemannInt Φ 1 2 := by
    have hle := riemannInt_mono (f := fun _ => Φ u₀) (by norm_num : (1 : ℝ) ≤ 2)
      continuousOn_const hΦ_cont.continuousOn (fun u hu => hu₀_min hu)
    rw [riemannInt_const] at hle
    linarith
  let c₁ : ℝ := rexp (-1 / 2 - δ / 2) * riemannInt Φ 1 2
  have hc₁_pos : 0 < c₁ := mul_pos (rexp_pos _) hint12_pos
  refine ⟨c₁, hc₁_pos, fun M hM => ?_⟩
  -- For fixed M > 0, compare t * tailProb (nu1 hd) t (bivVec hd 2 1 M) and (bivVec hd 1 2 M) as t
  -- → ∞!
  let k₀ : Fin d := ⟨0, by omega⟩
  let k₁ : Fin d := ⟨1, by omega⟩
  have h01 : k₀ ≠ k₁ := Fin.ne_of_val_ne (by simp [k₀, k₁])
  let P2 : ℝ → ℝ → ℝ → ℝ := fun t u v =>
    (pareto1.prod (nu1 hd)).prob {p : ℝ × (Fin d → ℝ) | t * u < p.1 * p.2 k₀ ∨ t * v < p.1 * p.2 k₁}
  let J : ℝ → ℝ → ℝ → ℝ := fun t u v =>
    t * (pareto1.prod (nu1 hd)).prob {p : ℝ × (Fin d → ℝ) | t * u < p.1 * p.2 k₀ ∧
      t * v < p.1 * p.2 k₁}
  -- Step 1: Inclusion-exclusion + identical marginals give t * P2 t 2 1 - t * P2 t 1 2 = J t 1 2
  -- - J t 2 1!
  have hP2_diff : ∀ t : ℝ, 0 < t → t * P2 t 2 1 - t * P2 t 1 2 = J t 1 2 - J t 2 1 := fun t _ => by
    have hIE : ∀ u v : ℝ,
        P2 t u v + (pareto1.prod (nu1 hd)).prob {p | t * u < p.1 * p.2 k₀ ∧ t * v < p.1 * p.2 k₁} =
        (pareto1.prod (nu1 hd)).prob {p | t * u < p.1 * p.2 k₀} +
        (pareto1.prod (nu1 hd)).prob {p | t * v < p.1 * p.2 k₁} := fun u v => by
      let A := {p : ℝ × (Fin d → ℝ) | t * u < p.1 * p.2 k₀}
      let B := {p : ℝ × (Fin d → ℝ) | t * v < p.1 * p.2 k₁}
      have hA : MeasurableSet A :=
        measurable_real_iff.mp
          (measurable_mul_real measurable_fst ((measurable_pi_apply k₀).comp measurable_snd)) _
      have hB : MeasurableSet B :=
        measurable_real_iff.mp
          (measurable_mul_real measurable_fst ((measurable_pi_apply k₁).comp measurable_snd)) _
      have h1 : A ∪ B = A ∪ (B \ A) := by ext p; by_cases hp : p ∈ A <;> simp [hp]
      have h2 : B = (A ∩ B) ∪ (B \ A) := by ext p; by_cases hp : p ∈ A <;> simp [hp]
      have hd1 : Disjoint A (B \ A) := disjoint_sdiff_self_right
      have hd2 : Disjoint (A ∩ B) (B \ A) := by
        rw [Set.disjoint_left]; rintro p ⟨ha, _⟩ ⟨_, hna⟩; exact hna ha
      have hp1 : (pareto1.prod (nu1 hd)).prob (A ∪ B) =
          (pareto1.prod (nu1 hd)).prob A + (pareto1.prod (nu1 hd)).prob (B \ A) :=
        (congrArg (pareto1.prod (nu1 hd)).prob h1).trans
          ((pareto1.prod (nu1 hd)).prob_union hA (hB.diff hA) hd1)
      have hp2 : (pareto1.prod (nu1 hd)).prob B =
          (pareto1.prod (nu1 hd)).prob (A ∩ B) + (pareto1.prod (nu1 hd)).prob (B \ A) :=
        (congrArg (pareto1.prod (nu1 hd)).prob h2).trans
          ((pareto1.prod (nu1 hd)).prob_union (hA.inter hB) (hB.diff hA) hd2)
      change (pareto1.prod (nu1 hd)).prob (A ∪ B) + (pareto1.prod (nu1 hd)).prob (A ∩ B) =
        (pareto1.prod (nu1 hd)).prob A + (pareto1.prod (nu1 hd)).prob B
      linarith
    have hmarg_eq : ∀ (j : Fin d) (c : ℝ),
        (pareto1.prod (nu1 hd)).prob {p | t * c < p.1 * p.2 j} =
        (pareto1.prod logNormal1).prob {q : ℝ × ℝ | t * c < q.1 * q.2} := fun j c => by
      have hpm :=
        (SubProbMeasure.prod_map pareto1 (nu1 hd) measurable_id (measurable_pi_apply j)).symm
      have heq1 := SubProbMeasure.prod_congr (μ₁ := pareto1.map id measurable_id) (μ₂ := pareto1)
        (fun s _ => rfl) (nu1_marginal hd j)
      exact (hpm.trans heq1) {q : ℝ × ℝ | t * c < q.1 * q.2}
        (measurable_real_iff.mp (measurable_mul_real measurable_fst measurable_snd) _)
    have h21 := hIE 2 1
    have h12 := hIE 1 2
    rw [hmarg_eq k₀ 2, hmarg_eq k₁ 1] at h21
    rw [hmarg_eq k₀ 1, hmarg_eq k₁ 2] at h12
    simp only [J]
    linarith [congrArg (t * ·) (by linarith : P2 t 2 1 - P2 t 1 2 =
      (pareto1.prod (nu1 hd)).prob {p | t * 1 < p.1 * p.2 k₀ ∧ t * 2 < p.1 * p.2 k₁} -
      (pareto1.prod (nu1 hd)).prob {p | t * 2 < p.1 * p.2 k₀ ∧ t * 1 < p.1 * p.2 k₁})]
  -- Step 2: Bound tailProb (nu1 hd) t (bivVec ...) relative to P2!
  have hlow21 : ∀ t : ℝ, 0 < t → t * P2 t 2 1 ≤ t * tailProb (nu1 hd) t (bivVec hd 2 1 M) :=
    fun t ht => by
    refine mul_le_mul_of_nonneg_left ?_ ht.le
    have hA_m : MeasurableSet {p : ℝ × (Fin d → ℝ) | t * 2 < p.1 * p.2 k₀ ∨ t * 1 < p.1 * p.2 k₁} :=
      (measurable_real_iff.mp
        (measurable_mul_real measurable_fst ((measurable_pi_apply k₀).comp measurable_snd)) _).union
      (measurable_real_iff.mp
        (measurable_mul_real measurable_fst ((measurable_pi_apply k₁).comp measurable_snd)) _)
    refine (pareto1.prod (nu1 hd)).prob_mono hA_m (measurableSet_tailEvent t _) ?_
    rintro p (h0 | h1)
    · exact ⟨k₀, by simpa [bivVec, k₀] using h0⟩
    · exact ⟨k₁, by simpa [bivVec, k₀, k₁, h01.symm] using h1⟩
  have hhi12 : ∀ t : ℝ, 0 < t →
      t * tailProb (nu1 hd) t (bivVec hd 1 2 M) ≤ t * P2 t 1 2 + (d : ℝ) / M := fun t ht => by
    let S_rest : Finset (Fin d) := (Finset.univ.erase k₀).erase k₁
    have hsub : {p : ℝ × (Fin d → ℝ) | ∃ j : Fin d, t * bivVec hd 1 2 M j < p.1 * p.2 j} ⊆
        {p | t * 1 < p.1 * p.2 k₀ ∨ t * 2 < p.1 * p.2 k₁} ∪
        ⋃ j ∈ S_rest, {p | t * (M + (j.val : ℝ)) < p.1 * p.2 j} := by
      rintro p ⟨j, hj⟩
      by_cases hj0 : j = k₀
      · subst hj0; left; left; simpa [bivVec, k₀] using hj
      · by_cases hj1 : j = k₁
        · subst hj1; left; right; simpa [bivVec, k₀, k₁, h01.symm] using hj
        · right
          refine Set.mem_iUnion₂.mpr ⟨j,
            Finset.mem_erase.mpr ⟨hj1, Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩⟩, ?_⟩
          simpa [bivVec, k₀, k₁, hj0, hj1] using hj
    have hP2_m :
      MeasurableSet {p : ℝ × (Fin d → ℝ) | t * 1 < p.1 * p.2 k₀ ∨ t * 2 < p.1 * p.2 k₁} :=
      (measurable_real_iff.mp
        (measurable_mul_real measurable_fst ((measurable_pi_apply k₀).comp measurable_snd)) _).union
      (measurable_real_iff.mp
        (measurable_mul_real measurable_fst ((measurable_pi_apply k₁).comp measurable_snd)) _)
    have hU_m :
      MeasurableSet (⋃ j ∈ S_rest, {p : ℝ × (Fin d → ℝ) | t * (M + (j.val : ℝ)) < p.1 * p.2 j}) :=
      MeasurableSet.biUnion S_rest.countable_toSet fun j _ =>
        measurable_real_iff.mp
          (measurable_mul_real measurable_fst ((measurable_pi_apply j).comp measurable_snd)) _
    have h1 :=
      le_trans
      ((pareto1.prod (nu1 hd)).prob_mono (measurableSet_tailEvent t _) (hP2_m.union hU_m) hsub)
      ((pareto1.prod (nu1 hd)).prob_union_le hP2_m hU_m)
    have h2 := (pareto1.prod (nu1 hd)).prob_finset_biUnion_le S_rest
      (f := fun j => {p : ℝ × (Fin d → ℝ) | t * (M + (j.val : ℝ)) < p.1 * p.2 j})
      (fun j _ =>
        measurable_real_iff.mp
        (measurable_mul_real measurable_fst ((measurable_pi_apply j).comp measurable_snd)) _)
    have hterm_j : ∀ j ∈ S_rest,
      t * (pareto1.prod (nu1 hd)).prob {p | t * (M + (j.val : ℝ)) < p.1 * p.2 j} ≤ 1 / M := by
      intro j _
      have hMj_pos : 0 < M + (j.val : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j.val]
      have hpm :=
        (SubProbMeasure.prod_map pareto1 (nu1 hd) measurable_id (measurable_pi_apply j)).symm
      have heq1 := SubProbMeasure.prod_congr (μ₁ := pareto1.map id measurable_id) (μ₂ := pareto1)
        (fun s _ => rfl) (nu1_marginal hd j)
      have hproj := (hpm.trans heq1) {q : ℝ × ℝ | t * (M + (j.val : ℝ)) < q.1 * q.2}
        (measurable_real_iff.mp (measurable_mul_real measurable_fst measurable_snd) _)
      rw [show (pareto1.prod (nu1 hd)).prob {p : ℝ × (Fin d → ℝ) | t * (M + (j.val : ℝ)) <
        p.1 * p.2 j} =
          (pareto1.prod logNormal1).prob {q : ℝ × ℝ | t * (M + (j.val : ℝ)) < q.1 * q.2} from hproj]
      have hcomm :=
        SubProbMeasure.prod_comm pareto1 logNormal1 {q : ℝ × ℝ | t * (M + (j.val : ℝ)) < q.2 * q.1}
        (measurable_real_iff.mp (measurable_mul_real measurable_snd measurable_fst) _)
      change t * (pareto1.prod logNormal1).prob {q : ℝ × ℝ | t * (M + (j.val : ℝ)) < q.1 * q.2} ≤
        1 / M
      rw [show (pareto1.prod logNormal1).prob {q : ℝ × ℝ | t * (M + (j.val : ℝ)) < q.1 * q.2} =
          (logNormal1.prod pareto1).prob {q : ℝ × ℝ | t * (M + (j.val : ℝ)) < q.2 * q.1} from hcomm]
      change t *
        logNormal1.expect (fun w => pareto1.prob {r : ℝ | t * (M + (j.val : ℝ)) < r * w}) ≤ 1 / M
      rw [logNormal1, SubProbMeasure.expect_map]
      have hcongr : ∀ x : ℝ, ((fun w => pareto1.prob {r : ℝ | t * (M + (j.val : ℝ)) < r * w}) ∘
          fun x => rexp (x - 1 / 2)) x = min 1 (rexp (x - 1 / 2) / (t * (M + (j.val : ℝ)))) :=
            fun x => by
        dsimp only [Function.comp_apply]
        have hw_pos : 0 < rexp (x - 1 / 2) := rexp_pos _
        have hset : {r : ℝ | t * (M + (j.val : ℝ)) < r * rexp (x - 1 / 2)} =
            Set.Ioi (t * (M + (j.val : ℝ)) / rexp (x - 1 / 2)) := by
          ext r; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, div_lt_iff₀ hw_pos]
        rw [hset, pareto1_Ioi]
        rcases le_total 1 (t * (M + (j.val : ℝ)) / rexp (x - 1 / 2)) with hle | hge
        · rw [max_eq_right hle]
          have hinv : rexp (x - 1 / 2) / (t * (M + (j.val : ℝ))) ≤ 1 := by
            rw [div_le_one (mul_pos ht hMj_pos)]; exact (one_le_div hw_pos).mp hle
          rw [min_eq_right hinv]; field_simp [ht.ne', hMj_pos.ne', hw_pos.ne']
        · rw [max_eq_left hge, div_one]
          have hinv : 1 ≤ rexp (x - 1 / 2) / (t * (M + (j.val : ℝ))) := by
            rw [one_le_div (mul_pos ht hMj_pos)]; exact (div_le_one hw_pos).mp hge
          rw [min_eq_left hinv]
      rw [stdNormal.expect_congr hcongr]
      exact le_trans (logNormal1_tail_expect_le hMj_pos ht)
        (one_div_le_one_div_of_le hM (by linarith [Nat.cast_nonneg (α := ℝ) j.val]))
    have hsum_le : t * ∑ j ∈ S_rest,
      (pareto1.prod (nu1 hd)).prob {p | t * (M + (j.val : ℝ)) < p.1 * p.2 j} ≤
        (d : ℝ) / M := by
      rw [Finset.mul_sum]
      calc ∑ j ∈ S_rest, t * (pareto1.prod (nu1 hd)).prob {p | t * (M + (j.val : ℝ)) < p.1 * p.2 j}
          ≤ ∑ _j ∈ S_rest, (1 / M) := Finset.sum_le_sum hterm_j
        _ = (S_rest.card : ℝ) * (1 / M) := by simp
        _ ≤ (d : ℝ) * (1 / M) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast le_trans Finset.card_erase_le (le_trans Finset.card_erase_le (by simp))
        _ = (d : ℝ) / M := by ring
    have hmul := mul_le_mul_of_nonneg_left (le_trans h1 (add_le_add le_rfl h2)) ht.le
    rw [mul_add] at hmul
    change t * tailProb (nu1 hd) t (bivVec hd 1 2 M) ≤ t * P2 t 1 2 +
      t * ∑ i ∈ S_rest,
        (pareto1.prod (nu1 hd)).prob {p | t * (M + (i.val : ℝ)) < p.1 * p.2 i} at hmul
    linarith
  -- Step 3: Exact lower bound J t 1 2 - J t 2 1 ≥ c₁ - 3 * rexp (-1 - δ) / t for t ≥ rexp 2!
  have hJ_eval : ∀ (t u v : ℝ), 0 < t → 0 < u → 0 < v →
      J t u v =
        t * exp1.expect (fun e =>
        asymSurv (rlog t - e + rlog u + 1 / 2) (rlog t - e + rlog v + 1 / 2)) := by
    intro t u v ht hu hv
    unfold J
    congr 1
    change pareto1.expect (fun r => (nu1 hd).prob {w | t * u < r * w k₀ ∧ t * v < r * w k₁}) = _
    let f_e : ℝ → ℝ := fun e => asymSurv (rlog t - e + rlog u + 1 / 2) (rlog t - e + rlog v + 1 / 2)
    have hfe_cont : Continuous f_e :=
      asymSurv_continuous.comp
        (((continuous_const.sub continuous_id).add continuous_const |>.add continuous_const).prodMk
         ((continuous_const.sub continuous_id).add continuous_const |>.add continuous_const))
    have hfe_m : Measurable f_e := measurable_of_continuous_real hfe_cont
    rw [← pareto1_map_rlog_eq_exp1.expect_eq hfe_m, SubProbMeasure.expect_map]
    -- Compare on r > 0 (since pareto1.prob (Iic 0) = 0)!
    have hagree : ∀ r : ℝ, 0 < r →
        (nu1 hd).prob {w | t * u < r * w k₀ ∧ t * v < r * w k₁} = f_e (rlog r) := fun r hr => by
      have ha : rexp ((rlog t - rlog r + rlog u + 1 / 2) - 1 / 2) = t * u / r := by
        have h1 : (rlog t - rlog r + rlog u + 1 / 2) - 1 / 2 = rlog (t * u / r) := by
          rw [rlog_div (mul_pos ht hu) hr, rlog_mul ht hu]; ring
        rw [h1, rexp_rlog (div_pos (mul_pos ht hu) hr)]
      have hb : rexp ((rlog t - rlog r + rlog v + 1 / 2) - 1 / 2) = t * v / r := by
        have h1 : (rlog t - rlog r + rlog v + 1 / 2) - 1 / 2 = rlog (t * v / r) := by
          rw [rlog_div (mul_pos ht hv) hr, rlog_mul ht hv]; ring
        rw [h1, rexp_rlog (div_pos (mul_pos ht hv) hr)]
      have hset : {w : Fin d → ℝ | t * u < r * w k₀ ∧ t * v < r * w k₁} =
          {w : Fin d → ℝ | rexp ((rlog t - rlog r + rlog u + 1 / 2) - 1 / 2) < w k₀ ∧
            rexp ((rlog t - rlog r + rlog v + 1 / 2) - 1 / 2) < w k₁} := by
        ext w; rw [ha, hb]; simp only [Set.mem_ofPred_eq, div_lt_iff₀ hr, mul_comm (w _) r]
      rw [hset]
      exact nu1_joint_surv_eq hd _ _
    have hIic0 : pareto1.prob (Set.Iic 0) = 0 := by rw [pareto1_Iic]; simp [paretoCDF]
    have hA_m : MeasurableSet {p : ℝ × (Fin d → ℝ) | t * u < p.1 * p.2 k₀ ∧ t * v < p.1 * p.2 k₁} :=
      (measurable_real_iff.mp
        (measurable_mul_real measurable_fst ((measurable_pi_apply k₀).comp measurable_snd)) (t *
        u)).inter
       (measurable_real_iff.mp
         (measurable_mul_real measurable_fst ((measurable_pi_apply k₁).comp measurable_snd)) (t *
         v))
    have hmeasL :
      Measurable (fun r : ℝ => (nu1 hd).prob {w | t * u < r * w k₀ ∧ t * v < r * w k₁}) := by
      have h := SubProbMeasure.measurable_prod_slice (nu1 hd) hA_m
      have heq : (fun x : ℝ => (nu1 hd).prob {y : Fin d → ℝ | (x, y) ∈
            {p : ℝ × (Fin d → ℝ) | t * u < p.1 * p.2 k₀ ∧ t * v < p.1 * p.2 k₁}}) =
          fun r : ℝ => (nu1 hd).prob {w | t * u < r * w k₀ ∧ t * v < r * w k₁} := by
        ext r; congr 1
      rwa [heq] at h
    -- Two [0,1]-valued measurable functions agreeing on Ioi 0 have identical pareto1.expect!
    classical
    have hdrop : ∀ (g : ℝ → ℝ), Measurable g → (∀ r, 0 ≤ g r) → (∀ r, g r ≤ 1) →
        pareto1.expect g = pareto1.expect (fun r => if r ∈ Set.Ioi (0 : ℝ) then g r else 0) := by
      intro g hg hg0 hg1
      let g1 : ℝ → ℝ := fun r => if r ∈ Set.Ioi (0 : ℝ) then g r else 0
      let g2 : ℝ → ℝ := fun r => if r ∈ Set.Iic (0 : ℝ) then g r else 0
      have hg1_m : Measurable g1 :=
        measurable_ite_real (measurableSet_Ioi_real 0) hg measurable_const
      have hg2_m : Measurable g2 :=
        measurable_ite_real (measurableSet_Iic_real 0) hg measurable_const
      have hsum : g = fun r => g1 r + g2 r := by
        ext r; simp only [g1, g2, Set.mem_Ioi, Set.mem_Iic]
        rcases lt_or_ge 0 r with h | h <;> simp [h, not_lt.mpr, not_le.mpr]
      have hadd := pareto1.expect_add_fun hg1_m hg2_m
        (fun r => by simp only [g1]; split_ifs <;> [exact hg0 r; exact le_rfl])
        (fun r => by simp only [g2]; split_ifs <;> [exact hg0 r; exact le_rfl])
        (fun r => by rw [← congrFun hsum r]; exact hg1 r)
      have hg2_0 : pareto1.expect g2 = 0 := by
        apply le_antisymm _ (pareto1.expect_nonneg hg2_m)
        have h1 : pareto1.expect g2 ≤ pareto1.prob (Set.Iic 0) := by
          rw [← pareto1.expect_indicator]
          exact pareto1.expect_mono hg2_m
            (measurable_ite_real (measurableSet_Iic_real 0) measurable_const measurable_const)
            (fun r => by simp only [g2]; split_ifs <;> [exact hg1 r; exact le_rfl])
        linarith
      calc pareto1.expect g
          = pareto1.expect (fun r => g1 r + g2 r) := congrArg pareto1.expect hsum
        _ = pareto1.expect g1 + pareto1.expect g2 := hadd
        _ = pareto1.expect g1 := by linarith
    rw [hdrop _ hmeasL (fun r => (nu1 hd).prob_nonneg _)
        (fun r =>
          (nu1 hd).prob_le_one
          (((measurable_mul_real measurable_const (measurable_pi_apply k₀))
          (measurableSet_Ioi_real (t * u))).inter
          ((measurable_mul_real measurable_const (measurable_pi_apply k₁))
            (measurableSet_Ioi_real (t * v))))),
      hdrop (f_e ∘ rlog) (hfe_m.comp measurable_rlog) (fun _ => asymSurv_nonneg _ _) (fun _ =>
        asymSurv_le_one _ _)]
    refine pareto1.expect_congr fun r => ?_
    by_cases hr : r ∈ Set.Ioi (0 : ℝ)
    · rw [ite_eq_left hr, ite_eq_left hr]; exact hagree r hr
    · rw [ite_eq_right hr, ite_eq_right hr]
  have hJ_lower : ∀ t : ℝ, rexp 2 ≤ t → c₁ - 3 * rexp (-1 - δ) / t ≤ J t 1 2 - J t 2 1 := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (rexp_pos 2) ht
    rw [hJ_eval t 1 2 ht_pos one_pos two_pos, hJ_eval t 2 1 ht_pos two_pos one_pos, ← mul_sub]
    let L : ℝ := rlog t + 1 / 2 + δ / 2
    have hL2 : 2 ≤ L := by
      have hrt : 2 ≤ rlog t := by
        rw [← rlog_rexp 2]; exact rlog_strictMonoOn.monotoneOn (rexp_pos 2) ht_pos ht
      simp only [L]; linarith [hδ_pos]
    have hL_pos : 0 < L := by linarith
    let f1 : ℝ → ℝ := fun e => asymSurv (rlog t - e + rlog 1 + 1 / 2) (rlog t - e + rlog 2 + 1 / 2)
    let f2 : ℝ → ℝ := fun e => asymSurv (rlog t - e + rlog 2 + 1 / 2) (rlog t - e + rlog 1 + 1 / 2)
    have hf1_cont : Continuous f1 :=
      asymSurv_continuous.comp
        ((((continuous_const.sub continuous_id).add continuous_const).add continuous_const).prodMk
         (((continuous_const.sub continuous_id).add continuous_const).add continuous_const))
    have hf2_cont : Continuous f2 :=
      asymSurv_continuous.comp
        ((((continuous_const.sub continuous_id).add continuous_const).add continuous_const).prodMk
         (((continuous_const.sub continuous_id).add continuous_const).add continuous_const))
    have hf1_f2 : ∀ e : ℝ, f1 e - f2 e = q (L - e) := fun e => by
      simp only [f1, f2, rlog_one, q, asymDiff, L, δ]
      congr 1 <;> congr 1 <;> ring
    let χ : ℝ → ℝ := fun e => min 1 (max 0 (2 * L + 1 - e))
    have hχ_cont : Continuous χ :=
      continuous_const.min (continuous_const.max (continuous_const.sub continuous_id))
    have hχ0 : ∀ e, 0 ≤ χ e := fun e => le_min zero_le_one (le_max_left _ _)
    have hχ1 : ∀ e, χ e ≤ 1 := fun e => min_le_left _ _
    have hχ_eq1 : ∀ e, e ≤ 2 * L → χ e = 1 := fun e he => by
      simp only [χ]; rw [max_eq_right (by linarith), min_eq_left (by linarith)]
    have hχ_eq0 : ∀ e, 2 * L + 1 ≤ e → χ e = 0 := fun e he => by
      simp only [χ]; rw [max_eq_left (by linarith), min_eq_right zero_le_one]
    -- Split exp1.expect f1 and exp1.expect f2 using χ + (1 - χ)!
    have hsplit : ∀ (f : ℝ → ℝ), Continuous f → (∀ e, 0 ≤ f e) → (∀ e, f e ≤ 1) →
        exp1.expect f = riemannInt (fun e => χ e * f e * rexp (-e)) 0 (2 * L + 1) +
          exp1.expect (fun e => (1 - χ e) * f e) := by
      intro f hf hf0 hf1
      have hsum : f = fun e => χ e * f e + (1 - χ e) * f e := by ext e; ring
      have hadd := exp1.expect_add_fun (f := fun e => χ e * f e)
        (g := fun e => (1 - χ e) * f e)
        (measurable_of_continuous_real (hχ_cont.mul hf))
        (measurable_of_continuous_real ((continuous_const.sub hχ_cont).mul hf))
        (fun e => mul_nonneg (hχ0 e) (hf0 e))
        (fun e => mul_nonneg (sub_nonneg.mpr (hχ1 e)) (hf0 e))
        (fun e => by rw [← congrFun hsum e]; exact hf1 e)
      have heval : exp1.expect (fun e => χ e * f e) =
          riemannInt (fun e => χ e * f e * rexp (-e)) 0 (2 * L + 1) :=
        exp1_expect_continuous (by linarith) (hχ_cont.mul hf)
          (fun e => mul_nonneg (hχ0 e) (hf0 e))
          (fun e => (mul_le_of_le_one_left (hf0 e) (hχ1 e)).trans (hf1 e))
          (fun e he => by simp [hχ_eq0 e he])
      calc exp1.expect f
          = exp1.expect (fun e => χ e * f e + (1 - χ e) * f e) := congrArg exp1.expect hsum
        _ = exp1.expect (fun e => χ e * f e) + exp1.expect (fun e => (1 - χ e) * f e) := hadd
        _ = riemannInt (fun e => χ e * f e * rexp (-e)) 0 (2 * L + 1) +
            exp1.expect (fun e => (1 - χ e) * f e) := by rw [heval]
    have hrem_bd : ∀ (f : ℝ → ℝ), Continuous f → (∀ e, 0 ≤ f e) → (∀ e, f e ≤ 1) →
        0 ≤ exp1.expect (fun e => (1 - χ e) * f e) ∧
        exp1.expect (fun e => (1 - χ e) * f e) ≤ rexp (-(2 * L)) := by
      intro f hf hf0 hf1
      constructor
      · exact exp1.expect_nonneg
          (measurable_of_continuous_real ((continuous_const.sub hχ_cont).mul hf))
      · classical
        rw [← exp1_Ioi_of_nonneg (by linarith : 0 ≤ 2 * L), ← exp1.expect_indicator]
        refine exp1.expect_mono
          (measurable_of_continuous_real ((continuous_const.sub hχ_cont).mul hf))
          (measurable_ite_real (measurableSet_Ioi_real (2 *
            L)) measurable_const measurable_const) fun e => ?_
        by_cases he : e ∈ Set.Ioi (2 * L)
        · rw [ite_eq_left he]
          exact (mul_le_of_le_one_left (hf0 e) (by linarith [hχ0 e])).trans (hf1 e)
        · rw [ite_eq_right he]; simp only [Set.mem_Ioi, not_lt] at he; simp [hχ_eq1 e he]
    rw [hsplit f1 hf1_cont (fun _ => asymSurv_nonneg _ _) (fun _ => asymSurv_le_one _ _),
        hsplit f2 hf2_cont (fun _ => asymSurv_nonneg _ _) (fun _ => asymSurv_le_one _ _)]
    have hrem1 := hrem_bd f1 hf1_cont (fun _ => asymSurv_nonneg _ _) (fun _ => asymSurv_le_one _ _)
    have hrem2 := hrem_bd f2 hf2_cont (fun _ => asymSurv_nonneg _ _) (fun _ => asymSurv_le_one _ _)
    -- Subtract the two Riemann integrals on [0, 2L + 1] and split at 2L!
    have hint_sub : riemannInt (fun e => χ e * f1 e * rexp (-e)) 0 (2 * L + 1) -
        riemannInt (fun e => χ e * f2 e * rexp (-e)) 0 (2 * L + 1) =
        riemannInt (fun e => q (L - e) * rexp (-e)) 0 (2 * L) +
        riemannInt (fun e => χ e * (f1 e - f2 e) * rexp (-e)) (2 * L) (2 * L + 1) := by
      have hc1 : ContinuousOn (fun e => χ e * f1 e * rexp (-e)) (Set.Icc 0 (2 * L + 1)) :=
        ((hχ_cont.mul hf1_cont).mul (rexp_continuous.comp continuous_neg)).continuousOn
      have hc2 : ContinuousOn (fun e => χ e * f2 e * rexp (-e)) (Set.Icc 0 (2 * L + 1)) :=
        ((hχ_cont.mul hf2_cont).mul (rexp_continuous.comp continuous_neg)).continuousOn
      rw [← riemannInt_sub (f := fun e => χ e * f1 e * rexp (-e)) (g :=
        fun e => χ e * f2 e * rexp (-e))
        (by linarith : (0 : ℝ) ≤ 2 * L + 1) hc1 hc2]
      have hcongr : (fun e => χ e * f1 e * rexp (-e) - χ e * f2 e * rexp (-e)) =
          fun e => χ e * (f1 e - f2 e) * rexp (-e) := by ext e; ring
      rw [hcongr]
      have hcont_all : Continuous (fun e => χ e * (f1 e - f2 e) * rexp (-e)) :=
        (hχ_cont.mul (hf1_cont.sub hf2_cont)).mul (rexp_continuous.comp continuous_neg)
      rw [← riemannInt_split (by linarith : (0 : ℝ) ≤ 2 * L) (by linarith : 2 * L ≤ 2 * L + 1)
        hcont_all.continuousOn]
      congr 1
      refine riemannInt_congr (by linarith) fun e he => ?_
      rw [hχ_eq1 e he.2, one_mul, hf1_f2 e]
    -- Bound tail Riemann integral on [2L, 2L + 1] by rexp (-2L)!
    have htail_int : -rexp (-(2 * L)) ≤
        riemannInt (fun e => χ e * (f1 e - f2 e) * rexp (-e)) (2 * L) (2 * L + 1) := by
      have hcont_all : Continuous (fun e => χ e * (f1 e - f2 e) * rexp (-e)) :=
        (hχ_cont.mul (hf1_cont.sub hf2_cont)).mul (rexp_continuous.comp continuous_neg)
      have hle := riemannInt_mono (f := fun e => -(rexp (-e))) (by linarith : 2 * L ≤ 2 * L + 1)
        (rexp_continuous.comp continuous_neg).neg.continuousOn hcont_all.continuousOn fun e _ => by
          have h1 : -1 ≤ χ e * (f1 e - f2 e) := by
            have habs : |f1 e - f2 e| ≤ 1 := by
              rw [abs_le];
                constructor <;> linarith [asymSurv_nonneg (rlog t - e + rlog 1 +
                1 / 2) (rlog t - e + rlog 2 + 1 / 2),
                asymSurv_le_one (rlog t - e + rlog 1 + 1 / 2) (rlog t - e + rlog 2 + 1 / 2),
                asymSurv_nonneg (rlog t - e + rlog 2 + 1 / 2) (rlog t - e + rlog 1 + 1 / 2),
                asymSurv_le_one (rlog t - e + rlog 2 + 1 / 2) (rlog t - e + rlog 1 + 1 / 2)]
            have hmul : -1 ≤ (1 : ℝ) * (-1) := by norm_num
            have hlow : -1 ≤ f1 e - f2 e := (abs_le.mp habs).1
            have : -(χ e) ≤ χ e * (f1 e - f2 e) := by
              have := mul_le_mul_of_nonneg_left hlow (hχ0 e); linarith
            linarith [hχ1 e]
          have := mul_le_mul_of_nonneg_right h1 (rexp_pos (-e)).le
          linarith
      have hneg_val : riemannInt (fun e => -(rexp (-e))) (2 * L) (2 * L + 1) =
          -(rexp (-(2 * L)) - rexp (-(2 * L + 1))) := by
        have h1 : (fun e => -(rexp (-e))) = fun e => (-1 : ℝ) * rexp (-e) := by ext e; ring
        have hcr : ContinuousOn (fun e : ℝ => rexp (-e)) (Set.Icc (2 * L) (2 * L + 1)) :=
          (rexp_continuous.comp continuous_neg).continuousOn
        rw [h1, riemannInt_const_mul (f := fun e => rexp (-e)) (-1) (by
          linarith : 2 * L ≤ 2 * L + 1) hcr,
          riemannInt_rexp_neg (by linarith)]
        ring
      rw [hneg_val] at hle
      linarith [rexp_pos (-(2 * L + 1))]
    -- Evaluate main integral t * ∫_0^{2L} q(L - e) * rexp (-e) de = rexp (-1/2 - δ/2) * ∫_0^L
    -- Φ(u) du ≥ c₁!
    have hmain_eq : t * riemannInt (fun e => q (L - e) * rexp (-e)) 0 (2 * L) =
        rexp (-1 / 2 - δ / 2) * riemannInt Φ 0 L := by
      -- Translate e = L + v (v ∈ [-L, L]), then negate v = -u!
      have htr : riemannInt (fun e => q (L - e) * rexp (-e)) 0 (2 * L) =
          riemannInt (fun u => q u * rexp (u - L)) (-L) L := by
        let G : ℝ → ℝ := fun v => q (-v) * rexp (-(v + L))
        have h1 := riemannInt_translate G (-L) L L
        have h1a : -L + L = 0 := by ring
        have h1b : L + L = 2 * L := by ring
        have h1f : (fun e => G (e - L)) = fun e => q (L - e) * rexp (-e) := by
          ext e; simp only [G]; congr 1 <;> congr 1 <;> ring
        rw [h1a, h1b, h1f] at h1
        rw [h1]
        have h2 := riemannInt_neg (f := fun u => q u * rexp (u - L)) (a := -L) (b := L) (by
          linarith)
          (hq_cont.mul (rexp_continuous.comp (continuous_id.sub continuous_const))).continuousOn
        have h2a : -(-L) = L := by ring
        have h2f : (fun v => q (-v) * rexp (-v - L)) = G := by
          ext v; simp only [G]; congr 1; congr 1; ring
        rw [h2a, h2f] at h2
        exact h2
      rw [htr]
      have hscale : ∀ u : ℝ, t * (q u * rexp (u - L)) = rexp (-1 / 2 - δ / 2) * (q u * rexp u) :=
        fun u => by
        have ht_exp : t = rexp (rlog t) := (rexp_rlog ht_pos).symm
        conv_lhs => rw [ht_exp]
        rw [mul_left_comm, ← rexp_add, mul_left_comm, ← rexp_add]
        congr 2; simp only [L]; ring
      have hquL : ContinuousOn (fun u => q u * rexp (u - L)) (Set.Icc (-L) L) :=
        (hq_cont.mul (rexp_continuous.comp (continuous_id.sub continuous_const))).continuousOn
      rw [← riemannInt_const_mul (f := fun u => q u * rexp (u - L)) t (by linarith : -L ≤ L) hquL]
      have hcongr2 : (fun u => t * (q u * rexp (u - L))) = fun u =>
        rexp (-1 / 2 - δ / 2) * (q u * rexp u) :=
        funext hscale
      rw [hcongr2, riemannInt_const_mul (f := fun u => q u * rexp u) (rexp (-1 / 2 - δ / 2))
        (by linarith : -L ≤ L) (hq_cont.mul rexp_continuous).continuousOn]
      congr 1
      -- Split ∫_{-L}^L q(u) rexp u du at 0 and fold [-L, 0] onto [0, L] using q(-u) = -q(u)!
      rw [← riemannInt_split (f := fun u => q u * rexp u) (by
        linarith : -L ≤ 0) hL_pos.le (hq_cont.mul rexp_continuous).continuousOn]
      have hqn_cont : ContinuousOn (fun u => -(q u * rexp (-u))) (Set.Icc 0 L) :=
        (hq_cont.mul (rexp_continuous.comp continuous_neg)).neg.continuousOn
      have hleft : riemannInt (fun u => q u * rexp u) (-L) 0 =
          riemannInt (fun u => -(q u * rexp (-u))) 0 L := by
        have h :=
          riemannInt_neg (f := fun u => -(q u * rexp (-u))) (a := 0) (b := L) hL_pos.le hqn_cont
        simp only [neg_zero, neg_neg] at h
        have hf : (fun u => -(q (-u) * rexp u)) = fun u => q u * rexp u := by
          ext u; rw [hq_odd u]; ring
        rwa [hf] at h
      rw [hleft, ← riemannInt_add (f := fun u => -(q u * rexp (-u))) (g := fun u => q u * rexp u)
        hL_pos.le hqn_cont (hq_cont.mul rexp_continuous).continuousOn]
      refine riemannInt_congr hL_pos.le fun u _ => by simp only [Φ]; ring
    have hmain_ge : c₁ ≤ t * riemannInt (fun e => q (L - e) * rexp (-e)) 0 (2 * L) := by
      rw [hmain_eq]
      refine mul_le_mul_of_nonneg_left ?_ (rexp_pos _).le
      rw [← riemannInt_split (by norm_num : (0 : ℝ) ≤ 1) (by
        linarith : (1 : ℝ) ≤ L) hΦ_cont.continuousOn,
          ← riemannInt_split (by norm_num : (1 : ℝ) ≤ 2) hL2 hΦ_cont.continuousOn]
      have h1 : 0 ≤ riemannInt Φ 0 1 := riemannInt_nonneg (by
        norm_num) hΦ_cont.continuousOn (fun u hu => hΦ_nn u hu.1)
      have h2 : 0 ≤ riemannInt Φ 2 L :=
        riemannInt_nonneg hL2 hΦ_cont.continuousOn (fun u hu => hΦ_nn u (by linarith [hu.1]))
      linarith
    have htrexp : t * rexp (-(2 * L)) = rexp (-1 - δ) / t := by
      have ht_exp : t = rexp (rlog t) := (rexp_rlog ht_pos).symm
      have hL2' : -(2 * L) = -2 * rlog t - 1 - δ := by simp only [L]; ring
      rw [hL2']
      have h1 : t * rexp (-2 * rlog t - 1 - δ) = rexp (rlog t) * rexp (-2 * rlog t - 1 - δ) := by
        rw [← ht_exp]
      rw [h1, ← rexp_add]
      have h2 : rlog t + (-2 * rlog t - 1 - δ) = (-1 - δ) - rlog t := by ring
      rw [h2, rexp_sub, rexp_rlog ht_pos]
    rw [show (riemannInt (fun e => χ e * f1 e * rexp (-e)) 0 (2 * L + 1) +
      exp1.expect (fun e => (1 - χ e) * f1 e)) -
          (riemannInt (fun e => χ e * f2 e * rexp (-e)) 0 (2 * L + 1) +
            exp1.expect (fun e => (1 - χ e) * f2 e)) =
          (riemannInt (fun e => χ e * f1 e * rexp (-e)) 0 (2 * L + 1) -
            riemannInt (fun e => χ e * f2 e * rexp (-e)) 0 (2 * L + 1)) +
          (exp1.expect (fun e => (1 - χ e) * f1 e) -
            exp1.expect (fun e => (1 - χ e) * f2 e)) by ring,
        hint_sub, mul_add, mul_add]
    have hmul_tail : -(t * rexp (-(2 * L))) ≤
        t * riemannInt (fun e => χ e * (f1 e - f2 e) * rexp (-e)) (2 * L) (2 * L + 1) := by
      have := mul_le_mul_of_nonneg_left htail_int ht_pos.le; linarith
    have hmul_rem : -(t * rexp (-(2 * L))) ≤
        t * (exp1.expect (fun e => (1 - χ e) * f1 e) - exp1.expect (fun e => (1 - χ e) * f2 e)) :=
          by
      have := mul_le_mul_of_nonneg_left (by linarith [hrem1.1, hrem2.2] : -rexp (-(2 * L)) ≤
        exp1.expect (fun e => (1 - χ e) * f1 e) - exp1.expect (fun e => (1 - χ e) * f2 e)) ht_pos.le
      linarith
    have hpos_err : 0 ≤ rexp (-1 - δ) / t := div_nonneg (rexp_pos _).le ht_pos.le
    have h3 : 3 * rexp (-1 - δ) / t = 3 * (rexp (-1 - δ) / t) := by ring
    linarith
  -- Step 4: Take t → ∞ to get c₁ - d / M ≤ tailExp (nu1 hd) (bivVec hd 2 1 M) - tailExp (nu1 hd)
  -- (bivVec hd 1 2 M)!
  have ht21 := tailProb_tendsto_tailExp (by
    omega) (nu1_marginal hd) (z := bivVec hd 2 1 M) (fun k => by
    unfold bivVec; split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) k.val])
  have ht12 := tailProb_tendsto_tailExp (by
    omega) (nu1_marginal hd) (z := bivVec hd 1 2 M) (fun k => by
    unfold bivVec; split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) k.val])
  have hdiff_lim := ht21.sub ht12
  have hlow_lim :
    Tendsto (fun t : ℝ => c₁ - 3 * rexp (-1 - δ) / t - (d : ℝ) / M) atTop (𝓝 (c₁ - (d : ℝ) / M)) :=
    by
    have h0 : Tendsto (fun t : ℝ => 3 * rexp (-1 - δ) / t) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (3 * rexp (-1 - δ))
    have h1 := ((tendsto_const_nhds (x := c₁)).sub h0).sub (tendsto_const_nhds (x := (d : ℝ) / M))
    simpa using h1
  refine le_of_tendsto_of_tendsto hlow_lim hdiff_lim ?_
  filter_upwards [eventually_ge_atTop (rexp 2)] with t ht
  have ht_pos : 0 < t := lt_of_lt_of_le (rexp_pos 2) ht
  have h1 := hlow21 t ht_pos
  have h2 := hhi12 t ht_pos
  have h3 := hP2_diff t ht_pos
  have h4 := hJ_lower t ht
  linarith

end AsymmetricTailExponent

/-! ### Section 5C: Fixed Marginal `rho0`, Standardization `psi`, Exact-Pareto Family `Q_eta` &
Tail Theorems -/

section QEtaEngine

/-! #### 5C.1 Algebraic Lemmas for `add`, `withDensity`, `prod`, `map`, `iidSubProb` -/

lemma SubProbEq.add {Ω : Type*} [MeasurableSpace Ω]
    {μ₁ ν₁ μ₂ ν₂ : SubProbMeasure Ω}
    {h1 : μ₁.prob Set.univ + μ₂.prob Set.univ ≤ 1}
    {h2 : ν₁.prob Set.univ + ν₂.prob Set.univ ≤ 1}
    (heq1 : SubProbEq μ₁ ν₁) (heq2 : SubProbEq μ₂ ν₂) :
    SubProbEq (μ₁.add μ₂ h1) (ν₁.add ν₂ h2) := by
  intro s hs
  change μ₁.prob s + μ₂.prob s = ν₁.prob s + ν₂.prob s
  rw [heq1 s hs, heq2 s hs]

lemma SubProbMeasure.map_add {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ₁ μ₂ : SubProbMeasure Ω) (hsum : μ₁.prob Set.univ + μ₂.prob Set.univ ≤ 1)
    {g : Ω → Ω'} (hg : Measurable g) :
    SubProbEq ((μ₁.add μ₂ hsum).map g hg)
      ((μ₁.map g hg).add (μ₂.map g hg) hsum) := by
  intro s _; rfl

lemma SubProbMeasure.add_prod {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ₁ μ₂ : SubProbMeasure Ω) (ν : SubProbMeasure Ω')
    (hsum : μ₁.prob Set.univ + μ₂.prob Set.univ ≤ 1)
    (hsum' : (μ₁.prod ν).prob Set.univ + (μ₂.prod ν).prob Set.univ ≤ 1) :
    SubProbEq ((μ₁.add μ₂ hsum).prod ν) ((μ₁.prod ν).add (μ₂.prod ν) hsum') := by
  refine SubProbMeasure.ext_of_prod fun s hs t ht => ?_
  rw [SubProbMeasure.prod_rect _ _ hs ht]
  change (μ₁.prob s + μ₂.prob s) * ν.prob t = (μ₁.prod ν).prob (s ×ˢ t) + (μ₂.prod ν).prob (s ×ˢ t)
  rw [SubProbMeasure.prod_rect _ _ hs ht, SubProbMeasure.prod_rect _ _ hs ht, add_mul]

lemma SubProbMeasure.withDensity_add {Ω : Type*} [MeasurableSpace Ω] (μ : SubProbMeasure Ω)
    {w₁ w₂ : Ω → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    (hw₁0 : ∀ x, 0 ≤ w₁ x) (hw₁1 : ∀ x, w₁ x ≤ 1)
    (hw₂0 : ∀ x, 0 ≤ w₂ x) (hw₂1 : ∀ x, w₂ x ≤ 1)
    (hsum1 : ∀ x, w₁ x + w₂ x ≤ 1)
    (hprob : (μ.withDensity w₁ hw₁ hw₁0 hw₁1).prob Set.univ +
      (μ.withDensity w₂ hw₂ hw₂0 hw₂1).prob Set.univ ≤ 1) :
    SubProbEq ((μ.withDensity w₁ hw₁ hw₁0 hw₁1).add (μ.withDensity w₂ hw₂ hw₂0 hw₂1) hprob)
      (μ.withDensity (fun x => w₁ x + w₂ x) (measurable_add_real hw₁ hw₂)
        (fun x => add_nonneg (hw₁0 x) (hw₂0 x)) hsum1) := by
  intro s hs
  classical
  change μ.expect (fun x => if x ∈ s then w₁ x else 0) +
    μ.expect (fun x => if x ∈ s then w₂ x else 0) =
    μ.expect (fun x => if x ∈ s then w₁ x + w₂ x else 0)
  have heq : (fun x => if x ∈ s then w₁ x + w₂ x else 0) =
      fun x => (if x ∈ s then w₁ x else 0) + (if x ∈ s then w₂ x else 0) := by
    ext x; split_ifs <;> ring
  rw [heq, μ.expect_add_fun
    (measurable_ite_real hs hw₁ measurable_const) (measurable_ite_real hs hw₂ measurable_const)
    (fun x => by split_ifs <;> [exact hw₁0 x; exact le_rfl])
    (fun x => by split_ifs <;> [exact hw₂0 x; exact le_rfl])
    (fun x => by split_ifs <;> [exact hsum1 x; norm_num])]

lemma SubProbMeasure.withDensity_one {Ω : Type*} [MeasurableSpace Ω] (μ : SubProbMeasure Ω) :
    SubProbEq (μ.withDensity (fun _ => (1 : ℝ)) measurable_const (fun _ => zero_le_one) (fun _ =>
      le_rfl)) μ := by
  intro s _
  classical
  change μ.expect (fun x => if x ∈ s then (1 : ℝ) else 0) = μ.prob s
  exact μ.expect_indicator


end QEtaEngine
end SolveAll.HuslerReissDomainGoodnessOfFit

end

end Papers.hr_gof
