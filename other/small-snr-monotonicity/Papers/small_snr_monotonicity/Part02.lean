module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Noise-Induced Spectral Outliers and Non-Monotonicity in SNR for High-Dimensional
Mixture Models",
Hexagon 2612.01055v1 (30 November 2026), https://hexagonmath.org/2612.01055v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/small-snr-monotonicity-lean/tree/e3628960cc343105228fad220a247d0ea617bd0f
-/

public import Papers.small_snr_monotonicity.Part01

/-!
# Noise-Induced Spectral Outliers and Non-Monotonicity in SNR for High-Dimensional Mixture Models
(Part 2)

Part 2 of 17 of the Lean 4 formalization of Hexagon `2612.01055v1`.
-/

namespace Papers.small_snr_monotonicity

@[expose] public section

open Filter Topology
open scoped BigOperators Matrix
namespace SolveAll.SmallSNRMonotonicity
section OneDimIntegration

lemma hasRInt_neg_arg {f : ℝ → ℝ} {a b I : ℝ} (hf : HasRInt f (-b) (-a) I) :
    HasRInt (fun x => f (-x)) a b I := by
  rwa [HasRInt, show riemannSum (fun x => f (-x)) a b = riemannSum f (-b) (-a) from
    funext (riemannSum_neg_arg f a b)]

/-- Subdividing each of `m` subintervals into `n` equal pieces yields the `m * n` midpoint sum. -/
lemma riemannSum_mul_subdiv (f : ℝ → ℝ) (a b : ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    riemannSum f a b (m - 1) - riemannSum f a b (m * n - 1) =
      ((b - a) / ((m : ℝ) * (n : ℝ))) *
        ∑ i : Fin m, ∑ j : Fin n,
          (f (a + (((i : ℕ) : ℝ) + 1 / 2) * (b - a) / (m : ℝ)) -
           f (a + (((i : ℕ) * n + (j : ℕ) : ℕ) + 1 / 2) * (b - a) / ((m : ℝ) * (n : ℝ)))) := by
  unfold riemannSum
  have hm_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
    rw [Nat.cast_sub hm, Nat.cast_one]; ring
  have hmn_pos : 0 < m * n := Nat.mul_pos hm hn
  have hmn_cast : ((m * n - 1 : ℕ) : ℝ) + 1 = (m : ℝ) * (n : ℝ) := by
    rw [Nat.cast_sub hmn_pos, Nat.cast_one, Nat.cast_mul]; ring
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [hm_cast, hmn_cast]
  have h1 : (∑ k : Fin (m - 1 + 1), f (a + (((k : ℕ) : ℝ) + 1 / 2) * (b - a) / (m : ℝ))) =
      ∑ i : Fin m, f (a + (((i : ℕ) : ℝ) + 1 / 2) * (b - a) / (m : ℝ)) := by
    refine Finset.sum_equiv (finCongr (by omega)) (by simp) fun k _ => ?_
    simp
  have h2 : (∑ k : Fin (m * n - 1 + 1),
        f (a + (((k : ℕ) : ℝ) + 1 / 2) * (b - a) / ((m : ℝ) * (n : ℝ)))) =
      ∑ i : Fin m, ∑ j : Fin n,
        f (a + ((((i : ℕ) * n + (j : ℕ) : ℕ) : ℝ) + 1 / 2) * (b - a) / ((m : ℝ) * (n : ℝ))) := by
    symm
    let e : Fin m × Fin n ≃ Fin (m * n - 1 + 1) :=
      finProdFinEquiv.trans (finCongr (by omega : m * n = m * n - 1 + 1))
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_equiv e (by simp) fun p _ => ?_
    have hval : ((e p : Fin (m * n - 1 + 1)) : ℕ) = (p.1 : ℕ) * n + (p.2 : ℕ) := by
      simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finProdFinEquiv,
        Equiv.coe_fn_mk]
      ring
    rw [hval]
  rw [h1, h2]
  have h1' : (b - a) / (m : ℝ) * ∑ i : Fin m, f (a + (((i : ℕ) : ℝ) + 1 / 2) * (b - a) / (m : ℝ)) =
      (b - a) / ((m : ℝ) * (n : ℝ)) *
        ∑ i : Fin m, ∑ _j : Fin n, f (a + (((i : ℕ) : ℝ) + 1 / 2) * (b - a) / (m : ℝ)) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    rw [← mul_assoc]
    congr 1; field_simp [hm_ne, hn_ne]
  rw [h1', ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (Finset.sum_sub_distrib _ _).symm

/-- Every continuous function on `[a, b]` (`a ≤ b`) is Riemann integrable. -/
theorem rIntegrable_of_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) : RIntegrable f a b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact ⟨0, hasRInt_self f a⟩
  have hba : 0 < b - a := sub_pos.mpr hlt
  have huc : UniformContinuousOn f (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at huc
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
  obtain ⟨δ, hδ, hδ_prop⟩ := huc (ε / (3 * (b - a))) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  refine ⟨N, fun m' hm' n' hn' => ?_⟩
  set m := m' + 1
  set n := n' + 1
  have hm : 0 < m := Nat.succ_pos m'
  have hn : 0 < n := Nat.succ_pos n'
  have hstep : ∀ p q : ℕ, 0 < p → 0 < q → (b - a) / (p : ℝ) < δ →
      |riemannSum f a b (p - 1) - riemannSum f a b (p * q - 1)| ≤ ε / 3 := by
    intro p q hp hq hpδ
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    rw [riemannSum_mul_subdiv f a b hp hq, abs_mul, abs_of_nonneg (by positivity)]
    have hpt_bd : ∀ (i : Fin p) (j : Fin q),
        |f (a + (((i : ℕ) : ℝ) + 1 / 2) * (b - a) / (p : ℝ)) -
         f (a + ((((i : ℕ) * q + (j : ℕ) : ℕ) : ℝ) + 1 / 2) * (b - a) / ((p : ℝ) * (q : ℝ)))| ≤
          ε / (3 * (b - a)) := by
      intro i j
      set x₁ := a + (((i : ℕ) : ℝ) + 1 / 2) * (b - a) / (p : ℝ)
      set x₂ := a + ((((i : ℕ) * q + (j : ℕ) : ℕ) : ℝ) + 1 / 2) * (b - a) / ((p : ℝ) * (q : ℝ))
      have hx₁ : x₁ ∈ Set.Icc a b := by
        have h1 := midpoint_mem_Icc hab (p - 1) ⟨i.val, by omega⟩
        have hpc : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by rw [Nat.cast_sub hp, Nat.cast_one]; ring
        simpa [x₁, hpc] using h1
      have hx₂ : x₂ ∈ Set.Icc a b := by
        have hlt_pq : i.val * q + j.val < p * q := by
          have hi : i.val + 1 ≤ p := i.isLt
          have hj : j.val < q := j.isLt
          nlinarith
        have h1 := midpoint_mem_Icc hab (p * q - 1) ⟨i.val * q + j.val, by omega⟩
        have hpqc : ((p * q - 1 : ℕ) : ℝ) + 1 = (p : ℝ) * (q : ℝ) := by
          rw [Nat.cast_sub (Nat.mul_pos hp hq), Nat.cast_one, Nat.cast_mul]; ring
        simpa [x₂, hpqc] using h1
      have hdist : dist x₁ x₂ < δ := by
        rw [Real.dist_eq]
        have hdiff : x₁ - x₂ =
          (((q : ℝ) / 2 - ((j : ℕ) : ℝ) - 1 / 2) / (q : ℝ)) * ((b - a) / (p : ℝ)) := by
          dsimp only [x₁, x₂]
          rw [Nat.cast_add, Nat.cast_mul]
          field_simp [hp_pos.ne', hq_pos.ne']; ring
        rw [hdiff, abs_mul, abs_of_pos (div_pos hba hp_pos)]
        have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
        have hj1 : ((j : ℕ) : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast j.isLt
        have hcoef : |((q : ℝ) / 2 - ((j : ℕ) : ℝ) - 1 / 2) / (q : ℝ)| ≤ 1 := by
          rw [abs_div, abs_of_pos hq_pos, div_le_one hq_pos, abs_le]
          constructor <;> linarith
        calc |((q : ℝ) / 2 - ((j : ℕ) : ℝ) - 1 / 2) / (q : ℝ)| * ((b - a) / (p : ℝ))
            ≤ 1 * ((b - a) / (p : ℝ)) := mul_le_mul_of_nonneg_right hcoef (by positivity)
          _ = (b - a) / (p : ℝ) := one_mul _
          _ < δ := hpδ
      exact (hδ_prop x₁ hx₁ x₂ hx₂ hdist).le
    calc (b - a) / ((p : ℝ) * (q : ℝ)) * |∑ i : Fin p, ∑ j : Fin q, _|
        ≤ (b - a) / ((p : ℝ) * (q : ℝ)) * ∑ i : Fin p, |∑ j : Fin q, _| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (b - a) / ((p : ℝ) * (q : ℝ)) * ∑ i : Fin p, ∑ j : Fin q, |_| := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            Finset.abs_sum_le_sum_abs _ _)
            (by positivity)
      _ ≤ (b - a) / ((p : ℝ) * (q : ℝ)) * ∑ _i : Fin p, ∑ _j : Fin q, (ε / (3 * (b - a))) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            Finset.sum_le_sum fun j _ => hpt_bd i j) (by positivity)
      _ = ε / 3 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hp_pos.ne', hq_pos.ne', hba.ne']
  have hmδ : (b - a) / (m : ℝ) < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hm)]
    have h1 : (N : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : N < m)
    have h2 : b - a < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
    nlinarith
  have hnδ : (b - a) / (n : ℝ) < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hn)]
    have h1 : (N : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : N < n)
    have h2 : b - a < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
    nlinarith
  have hA := hstep m n hm hn hmδ
  have hB := hstep n m hn hm hnδ
  rw [Nat.mul_comm n m] at hB
  rw [Real.dist_eq]
  have hm'eq : m - 1 = m' := by omega
  have hn'eq : n - 1 = n' := by omega
  rw [hm'eq] at hA; rw [hn'eq] at hB
  have htri : |riemannSum f a b m' - riemannSum f a b n'| ≤
      |riemannSum f a b m' - riemannSum f a b (m * n - 1)| +
        |riemannSum f a b n' - riemannSum f a b (m * n - 1)| := by
    have : riemannSum f a b m' - riemannSum f a b n' =
        (riemannSum f a b m' - riemannSum f a b (m * n - 1)) -
          (riemannSum f a b n' - riemannSum f a b (m * n - 1)) := by ring
    rw [this]; exact abs_sub _ _
  linarith

/-- Product of a monotone function and a continuous function on `[a, b]` is Riemann integrable. -/
theorem rIntegrable_mono_mul_continuousOn {F g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : MonotoneOn F (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    RIntegrable (fun x => F x * g x) a b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact ⟨0, hasRInt_self _ a⟩
  have hba : 0 < b - a := sub_pos.mpr hlt
  have huc : UniformContinuousOn g (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg
  rw [Metric.uniformContinuousOn_iff] at huc
  -- Uniform bounds on |F| and |g| on [a, b]
  have hFbd : ∃ MF > 0, ∀ x ∈ Set.Icc a b, |F x| ≤ MF := by
    refine ⟨max |F a| |F b| + 1, by positivity, fun x hx => ?_⟩
    have h1 : F a ≤ F x := hF ⟨le_rfl, hab⟩ hx hx.1
    have h2 : F x ≤ F b := hF hx ⟨hab, le_rfl⟩ hx.2
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (F a), le_max_left |F a| |F b|]
    · linarith [le_abs_self (F b), le_max_right |F a| |F b|]
  obtain ⟨MF, hMF_pos, hMF⟩ := hFbd
  obtain ⟨Mg_raw, hMg_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  set Mg : ℝ := max Mg_raw 0 + 1
  have hMg_pos : 0 < Mg := by positivity
  have hMg : ∀ x ∈ Set.Icc a b, |g x| ≤ Mg := fun x hx => by
    have h := hMg_raw x hx
    rw [Real.norm_eq_abs] at h
    linarith [le_max_left Mg_raw 0]
  have hvar_nn : 0 ≤ F b - F a := sub_nonneg.mpr (hF ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
  obtain ⟨δ, hδ, hδ_prop⟩ := huc (ε / (6 * MF * (b - a))) (by positivity)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((b - a) / δ)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (6 * Mg * (F b - F a + 1) * (b - a) / ε)
  refine ⟨max N₁ N₂, fun m' hm' n' hn' => ?_⟩
  set m := m' + 1
  set n := n' + 1
  have hm : 0 < m := Nat.succ_pos m'
  have hn : 0 < n := Nat.succ_pos n'
  have hstep : ∀ p q : ℕ, 0 < p → 0 < q → (b - a) / (p : ℝ) < δ →
      6 * Mg * (F b - F a + 1) * (b - a) / ε < (p : ℝ) →
      |riemannSum (fun x => F x * g x) a b (p - 1) -
        riemannSum (fun x => F x * g x) a b (p * q - 1)| ≤ ε / 3 := by
    intro p q hp hq hpδ hpM
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    rw [riemannSum_mul_subdiv (fun x => F x * g x) a b hp hq, abs_mul, abs_of_nonneg (by
      positivity)]
    let t : ℕ → ℝ := fun i => a + (i : ℝ) * (b - a) / (p : ℝ)
    have ht_mem : ∀ i ≤ p, t i ∈ Set.Icc a b := fun i hi => by
      constructor
      · dsimp only [t]; linarith [show 0 ≤ (i : ℝ) * (b - a) / (p : ℝ) by positivity]
      · dsimp only [t]
        have hi' : (i : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hi
        have : (i : ℝ) * (b - a) / (p : ℝ) ≤ b - a := by rw [div_le_iff₀ hp_pos]; nlinarith
        linarith
    have hpt_bd : ∀ (i : Fin p) (j : Fin q),
        |F (a + (((i : ℕ) : ℝ) + 1 / 2) * (b - a) / (p : ℝ)) *
          g (a + (((i : ℕ) : ℝ) + 1 / 2) * (b - a) / (p : ℝ)) -
         F (a + ((((i : ℕ) * q + (j : ℕ) : ℕ) : ℝ) + 1 / 2) * (b - a) / ((p : ℝ) * (q : ℝ))) *
          g (a + ((((i : ℕ) * q + (j : ℕ) : ℕ) : ℝ) + 1 / 2) * (b - a) / ((p : ℝ) * (q : ℝ)))| ≤
          MF * (ε / (6 * MF * (b - a))) + Mg * (F (t (i.val + 1)) - F (t i.val)) := by
      intro i j
      set x₁ := a + (((i : ℕ) : ℝ) + 1 / 2) * (b - a) / (p : ℝ)
      set x₂ := a + ((((i : ℕ) * q + (j : ℕ) : ℕ) : ℝ) + 1 / 2) * (b - a) / ((p : ℝ) * (q : ℝ))
      have hx₁_sub : t i.val ≤ x₁ ∧ x₁ ≤ t (i.val + 1) := by
        dsimp only [t, x₁]; rw [Nat.cast_add, Nat.cast_one]
        constructor <;> rw [add_le_add_iff_left, div_le_div_iff_of_pos_right hp_pos] <;> nlinarith
      have hx₂_sub : t i.val ≤ x₂ ∧ x₂ ≤ t (i.val + 1) := by
        have hcast : (((i : ℕ) * q + (j : ℕ) : ℕ) : ℝ) = ((i : ℕ) : ℝ) * (q : ℝ) + ((j : ℕ) : ℝ) :=
          by
          push_cast; rfl
        dsimp only [t, x₂]; rw [hcast, Nat.cast_add, Nat.cast_one]
        have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
        have hj1 : ((j : ℕ) : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast j.isLt
        have hbp : 0 < (b - a) * (p : ℝ) := mul_pos hba hp_pos
        constructor
        · rw [add_le_add_iff_left, div_le_div_iff₀ hp_pos (by positivity)]
          have h1 : ((i : ℕ) : ℝ) * (q : ℝ) ≤ ((i : ℕ) : ℝ) * (q : ℝ) + ((j : ℕ) : ℝ) + 1 / 2 := by
            linarith
          have h2 := mul_le_mul_of_nonneg_right h1 hbp.le
          linarith
        · rw [add_le_add_iff_left, div_le_div_iff₀ (by positivity) hp_pos]
          have h1 : ((i : ℕ) : ℝ) * (q : ℝ) + ((j : ℕ) : ℝ) + 1 / 2 ≤
            (((i : ℕ) : ℝ) + 1) * (q : ℝ) := by linarith
          have h2 := mul_le_mul_of_nonneg_right h1 hbp.le
          linarith
      have hx₁ : x₁ ∈ Set.Icc a b :=
        ⟨(ht_mem i.val i.isLt.le).1.trans hx₁_sub.1, hx₁_sub.2.trans (ht_mem (i.val + 1) i.isLt).2⟩
      have hx₂ : x₂ ∈ Set.Icc a b :=
        ⟨(ht_mem i.val i.isLt.le).1.trans hx₂_sub.1, hx₂_sub.2.trans (ht_mem (i.val + 1) i.isLt).2⟩
      have hdist : dist x₁ x₂ < δ := by
        rw [Real.dist_eq]
        have hwidth : t (i.val + 1) - t i.val = (b - a) / (p : ℝ) := by
          dsimp only [t]; rw [Nat.cast_add, Nat.cast_one]; field_simp [hp_pos.ne']; ring
        have habs : |x₁ - x₂| ≤ (b - a) / (p : ℝ) := by
          rw [abs_le]; constructor <;> linarith
        exact habs.trans_lt hpδ
      have hg_diff : |g x₁ - g x₂| ≤ ε / (6 * MF * (b - a)) := (hδ_prop x₁ hx₁ x₂ hx₂ hdist).le
      have hF_diff_nn : 0 ≤ F (t (i.val + 1)) - F (t i.val) := by
        have ht_le : t i.val ≤ t (i.val + 1) := hx₁_sub.1.trans hx₁_sub.2
        exact sub_nonneg.mpr (hF (ht_mem i.val i.isLt.le) (ht_mem (i.val + 1) i.isLt) ht_le)
      have hF_diff : |F x₁ - F x₂| ≤ F (t (i.val + 1)) - F (t i.val) := by
        have h1 : F (t i.val) ≤ F x₁ := hF (ht_mem i.val i.isLt.le) hx₁ hx₁_sub.1
        have h2 : F x₁ ≤ F (t (i.val + 1)) := hF hx₁ (ht_mem (i.val + 1) i.isLt) hx₁_sub.2
        have h3 : F (t i.val) ≤ F x₂ := hF (ht_mem i.val i.isLt.le) hx₂ hx₂_sub.1
        have h4 : F x₂ ≤ F (t (i.val + 1)) := hF hx₂ (ht_mem (i.val + 1) i.isLt) hx₂_sub.2
        rw [abs_le]; constructor <;> linarith
      have hsplit : F x₁ * g x₁ - F x₂ * g x₂ = F x₁ * (g x₁ - g x₂) + (F x₁ - F x₂) * g x₂ := by
        ring
      rw [hsplit]
      calc |F x₁ * (g x₁ - g x₂) + (F x₁ - F x₂) * g x₂|
          ≤ |F x₁ * (g x₁ - g x₂)| + |(F x₁ - F x₂) * g x₂| := abs_add_le _ _
        _ = |F x₁| * |g x₁ - g x₂| + |F x₁ - F x₂| * |g x₂| := by rw [abs_mul, abs_mul]
        _ ≤ MF * (ε / (6 * MF * (b - a))) + (F (t (i.val + 1)) - F (t i.val)) * Mg :=
            add_le_add (mul_le_mul (hMF x₁ hx₁) hg_diff (abs_nonneg _) hMF_pos.le)
              (mul_le_mul hF_diff (hMg x₂ hx₂) (abs_nonneg _) hF_diff_nn)
        _ = MF * (ε / (6 * MF * (b - a))) + Mg * (F (t (i.val + 1)) - F (t i.val)) := by ring
    have htele : ∑ i : Fin p, (F (t (i.val + 1)) - F (t i.val)) = F b - F a := by
      have h1 : ∑ i : Fin p, (F (t (i.val + 1)) - F (t i.val)) =
          ∑ i ∈ Finset.range p, (F (t (i + 1)) - F (t i)) := by
        rw [Fin.sum_univ_eq_sum_range (fun i => F (t (i + 1)) - F (t i)) p]
      rw [h1, Finset.sum_range_sub (fun i => F (t i)) p]
      have ht0 : t 0 = a := by simp [t]
      have htp : t p = b := by dsimp only [t]; field_simp [hp_pos.ne']; ring
      rw [ht0, htp]
    calc (b - a) / ((p : ℝ) * (q : ℝ)) * |∑ i : Fin p, ∑ j : Fin q, _|
        ≤ (b - a) / ((p : ℝ) * (q : ℝ)) * ∑ i : Fin p, ∑ j : Fin q, |_| := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)) (by positivity)
      _ ≤ (b - a) / ((p : ℝ) * (q : ℝ)) *
            ∑ i : Fin p, ∑ _j : Fin q,
              (MF * (ε / (6 * MF * (b - a))) + Mg * (F (t (i.val + 1)) - F (t i.val))) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            Finset.sum_le_sum fun j _ => hpt_bd i j) (by positivity)
      _ = ε / 6 + Mg * (F b - F a) * ((b - a) / (p : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Finset.sum_add_distrib, ← Finset.mul_sum, htele]
          field_simp [hp_pos.ne', hq_pos.ne', hMF_pos.ne', hba.ne']
      _ ≤ ε / 6 + ε / 6 := by
          have hsec : Mg * (F b - F a) * ((b - a) / (p : ℝ)) ≤ ε / 6 := by
            have h1 : 6 * Mg * (F b - F a + 1) * (b - a) < (p : ℝ) * ε := (div_lt_iff₀ hε).mp hpM
            have h2 : Mg * (F b - F a) * (b - a) ≤ (p : ℝ) * (ε / 6) := by nlinarith
            rw [mul_div_assoc', div_le_iff₀ hp_pos]; linarith
          linarith
      _ = ε / 3 := by ring
  have hmδ : (b - a) / (m : ℝ) < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hm)]
    have h1 : (N₁ : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : N₁ < m)
    have h2 : b - a < (N₁ : ℝ) * δ := (div_lt_iff₀ hδ).mp hN₁
    nlinarith
  have hnδ : (b - a) / (n : ℝ) < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hn)]
    have h1 : (N₁ : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : N₁ < n)
    have h2 : b - a < (N₁ : ℝ) * δ := (div_lt_iff₀ hδ).mp hN₁
    nlinarith
  have hmM : 6 * Mg * (F b - F a + 1) * (b - a) / ε < (m : ℝ) :=
    hN₂.trans (by exact_mod_cast (by omega : N₂ < m))
  have hnM : 6 * Mg * (F b - F a + 1) * (b - a) / ε < (n : ℝ) :=
    hN₂.trans (by exact_mod_cast (by omega : N₂ < n))
  have hA := hstep m n hm hn hmδ hmM
  have hB := hstep n m hn hm hnδ hnM
  rw [Nat.mul_comm n m] at hB
  rw [Real.dist_eq]
  have hm'eq : m - 1 = m' := by omega
  have hn'eq : n - 1 = n' := by omega
  rw [hm'eq] at hA; rw [hn'eq] at hB
  have htri : |riemannSum (fun x => F x * g x) a b m' - riemannSum (fun x => F x * g x) a b n'| ≤
      |riemannSum (fun x => F x * g x) a b m' - riemannSum (fun x => F x * g x) a b (m * n - 1)| +
        |riemannSum (fun x => F x * g x) a b n' -
          riemannSum (fun x => F x * g x) a b (m * n - 1)| := by
    have : riemannSum (fun x => F x * g x) a b m' - riemannSum (fun x => F x * g x) a b n' =
        (riemannSum (fun x => F x * g x) a b m' - riemannSum (fun x => F x * g x) a b (m * n - 1)) -
          (riemannSum (fun x => F x * g x) a b n' -
            riemannSum (fun x => F x * g x) a b (m * n - 1)) := by ring
    rw [this]; exact abs_sub _ _
  linarith

/-- Exact grid-point splitting identity for midpoint Riemann sums. -/
lemma riemannSum_grid_split (f : ℝ →
  ℝ) {a b : ℝ} {M k N : ℕ} (hk : 0 < k) (hkM : k < M) (hN : 0 < N) :
    let c := a + (k : ℝ) / (M : ℝ) * (b - a)
    riemannSum f a b (M * N - 1) =
      riemannSum f a c (k * N - 1) + riemannSum f c b ((M - k) * N - 1) := by
  intro c
  have hM : 0 < M := lt_trans hk hkM
  have hMk : 0 < M - k := Nat.sub_pos_of_lt hkM
  have hMN : 0 < M * N := Nat.mul_pos hM hN
  have hkN : 0 < k * N := Nat.mul_pos hk hN
  have hMkN : 0 < (M - k) * N := Nat.mul_pos hMk hN
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hMk_ne : ((M - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMk.ne'
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  unfold riemannSum
  have hcMN : ((M * N - 1 : ℕ) : ℝ) + 1 = (M : ℝ) * (N : ℝ) := by
    rw [Nat.cast_sub hMN, Nat.cast_one, Nat.cast_mul]; ring
  have hckN : ((k * N - 1 : ℕ) : ℝ) + 1 = (k : ℝ) * (N : ℝ) := by
    rw [Nat.cast_sub hkN, Nat.cast_one, Nat.cast_mul]; ring
  have hcMkN : (((M - k) * N - 1 : ℕ) : ℝ) + 1 = ((M - k : ℕ) : ℝ) * (N : ℝ) := by
    rw [Nat.cast_sub hMkN, Nat.cast_one, Nat.cast_mul]; ring
  rw [hcMN, hckN, hcMkN]
  have hstep1 : (c - a) / ((k : ℝ) * (N : ℝ)) = (b - a) / ((M : ℝ) * (N : ℝ)) := by
    dsimp only [c]; field_simp [hM_ne, hk_ne, hN_ne]; ring
  have hstep2 : (b - c) / (((M - k : ℕ) : ℝ) * (N : ℝ)) = (b - a) / ((M : ℝ) * (N : ℝ)) := by
    dsimp only [c]
    have hsub : ((M - k : ℕ) : ℝ) = (M : ℝ) - (k : ℝ) := Nat.cast_sub hkM.le
    rw [hsub];
      field_simp [hM_ne, hN_ne,
      show (M : ℝ) - (k : ℝ) ≠ 0 by linarith [show (k : ℝ) < (M : ℝ) by exact_mod_cast hkM]]
    ring
  rw [hstep1, hstep2, ← mul_add]
  congr 1
  -- Split Fin (M*N) into Fin (k*N) and Fin ((M-k)*N)
  have htot : M * N - 1 + 1 = k * N + (M - k) * N := by
    have : k * N + (M - k) * N = M * N := by rw [← Nat.add_mul, Nat.add_sub_of_le hkM.le]
    omega
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
    f (a + ((j : ℝ) + 1 / 2) * (b - a) / ((M : ℝ) * (N : ℝ))))
        (M * N - 1 + 1), htot, Finset.sum_range_add]
  congr 1
  · rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
      f (a + ((j : ℝ) + 1 / 2) * (c - a) / ((k : ℝ) * (N : ℝ))))
          (k * N - 1 + 1), show k * N - 1 + 1 = k * N by omega]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; dsimp only [c]; field_simp [hM_ne, hk_ne, hN_ne]; ring
  · rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
      f (c + ((j : ℝ) + 1 / 2) * (b - c) / (((M - k : ℕ) : ℝ) * (N : ℝ))))
          ((M - k) * N - 1 + 1), show (M - k) * N - 1 + 1 = (M - k) * N by omega]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; dsimp only [c]
    have hsub : ((M - k : ℕ) : ℝ) = (M : ℝ) - (k : ℝ) := Nat.cast_sub hkM.le
    rw [Nat.cast_add, Nat.cast_mul, hsub]
    field_simp [hM_ne, hN_ne,
      show (M : ℝ) - (k : ℝ) ≠ 0 by linarith [show (k : ℝ) < (M : ℝ) by exact_mod_cast hkM]]
    ring

/-- Interval additivity at rational grid points for any Riemann-integrable function. -/
lemma rInt_grid_split {f : ℝ → ℝ} {a b : ℝ} {M k : ℕ} (hk : 0 < k) (hkM : k < M)
    (h1 : RIntegrable f a (a + (k : ℝ) / (M : ℝ) * (b - a)))
    (h2 : RIntegrable f (a + (k : ℝ) / (M : ℝ) * (b - a)) b)
    (hab : RIntegrable f a b) :
    rInt a (a + (k : ℝ) / (M : ℝ) * (b - a)) f +
      rInt (a + (k : ℝ) / (M : ℝ) * (b - a)) b f = rInt a b f := by
  set c := a + (k : ℝ) / (M : ℝ) * (b - a)
  have hM : 0 < M := lt_trans hk hkM
  have hMk : 0 < M - k := Nat.sub_pos_of_lt hkM
  have t0 : Tendsto (fun N : ℕ => riemannSum f a b (M * (N + 1) - 1)) atTop (𝓝 (rInt a b f)) :=
    (hasRInt_rInt hab).comp (tendsto_atTop_atTop.mpr fun B => ⟨B, fun N hN => by
      have : M * (N + 1) ≥ N + 1 := Nat.le_mul_of_pos_left _ hM; omega⟩)
  have t1 : Tendsto (fun N : ℕ => riemannSum f a c (k * (N + 1) - 1)) atTop (𝓝 (rInt a c f)) :=
    (hasRInt_rInt h1).comp (tendsto_atTop_atTop.mpr fun B => ⟨B, fun N hN => by
      have : k * (N + 1) ≥ N + 1 := Nat.le_mul_of_pos_left _ hk; omega⟩)
  have t2 :
    Tendsto (fun N : ℕ => riemannSum f c b ((M - k) * (N + 1) - 1)) atTop (𝓝 (rInt c b f)) :=
    (hasRInt_rInt h2).comp (tendsto_atTop_atTop.mpr fun B => ⟨B, fun N hN => by
      have : (M - k) * (N + 1) ≥ N + 1 := Nat.le_mul_of_pos_left _ hMk; omega⟩)
  have heq : (fun N : ℕ => riemannSum f a b (M * (N + 1) - 1)) =
      fun N : ℕ => riemannSum f a c (k * (N + 1) - 1) + riemannSum f c b ((M - k) * (N + 1) - 1) :=
        by
    ext N; exact riemannSum_grid_split f hk hkM (Nat.succ_pos N)
  rw [heq] at t0
  exact tendsto_nhds_unique (t1.add t2) t0

lemma mono_shift_sum_le {F : ℝ → ℝ} {a b L U MF : ℝ} (n : ℕ)
    (hF : MonotoneOn F (Set.Icc a b)) (hMF_pos : 0 < MF) (hMF : ∀ x ∈ Set.Icc a b, |F x| ≤ MF)
    (haL : a < L) (hLU : L ≤ U) (hUb : U ≤ b) :
    ∑ j : Fin (n + 1),
        (F (a + (((j : ℕ) : ℝ) + 1 / 2) * (U - a) / ((n : ℝ) + 1)) -
         F (a + (((j : ℕ) : ℝ) + 1 / 2) * (L - a) / ((n : ℝ) + 1))) ≤
      (2 * MF) * (2 * (((n : ℝ) + 1) * (U - L) / (L - a) + 1)) := by
  set N : ℝ := (n : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  have hLa_pos : 0 < L - a := sub_pos.mpr haL
  have hUL_nn : 0 ≤ U - L := sub_nonneg.mpr hLU
  let pt : ℝ → Fin (n + 1) → ℝ := fun u j => a + (((j : ℕ) : ℝ) + 1 / 2) * (u - a) / N
  have hpt_mem : ∀ u, a ≤ u → u ≤ b → ∀ j : Fin (n + 1), pt u j ∈ Set.Icc a b := by
    intro u hau hub j
    dsimp only [pt]
    have hj_nn : (0 : ℝ) ≤ ((j : ℕ) : ℝ) + 1 / 2 := by positivity
    have hj_le : ((j : ℕ) : ℝ) + 1 / 2 ≤ N := by
      have : ((j : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)
      dsimp only [N]; linarith
    constructor
    · linarith [show (0 : ℝ) ≤ (((j : ℕ) : ℝ) + 1 / 2) * (u - a) / N by
        exact div_nonneg (mul_nonneg hj_nn (sub_nonneg.mpr hau)) hN_pos.le]
    · have h1 : (((j : ℕ) : ℝ) + 1 / 2) * (u - a) / N ≤ u - a := by
        rw [div_le_iff₀ hN_pos]; nlinarith
      linarith
  set r : ℕ := Nat.ceil (N * (U - L) / (L - a))
  have hr_ge : N * (U - L) / (L - a) ≤ (r : ℝ) := Nat.le_ceil _
  have hr_le : (r : ℝ) ≤ N * (U - L) / (L - a) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hmono_pt : ∀ j : Fin (n + 1), ∀ (hj : j.val + r < n + 1),
      pt U j ≤ pt L ⟨j.val + r, hj⟩ := by
    intro j hj
    dsimp only [pt]
    rw [add_le_add_iff_left, div_le_div_iff_of_pos_right hN_pos, Nat.cast_add]
    have h1 : (r : ℝ) * (L - a) ≥ N * (U - L) := (div_le_iff₀ hLa_pos).mp hr_ge
    have hj_le : ((j : ℕ) : ℝ) + 1 / 2 ≤ N := by
      have : ((j : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)
      dsimp only [N]; linarith
    nlinarith
  have hLU_mem : ∀ j : Fin (n + 1), pt L j ∈ Set.Icc a b ∧ pt U j ∈ Set.Icc a b := fun j =>
    ⟨hpt_mem L haL.le (hLU.trans hUb) j, hpt_mem U (haL.le.trans hLU) hUb j⟩
  have hsum_split : ∑ j : Fin (n + 1), (F (pt U j) - F (pt L j)) ≤
      ∑ j : Fin (n + 1),
        (if hj : j.val + r < n + 1 then F (pt L ⟨j.val + r, hj⟩) - F (pt L j) else 2 * MF) := by
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hj
    · have hle := hF (hLU_mem j).2 (hLU_mem ⟨j.val + r, hj⟩).1 (hmono_pt j hj)
      linarith
    · have h1 := hMF _ (hLU_mem j).2
      have h2 := hMF _ (hLU_mem j).1
      linarith [le_abs_self (F (pt U j)), neg_abs_le (F (pt L j))]
  have htele_bd : ∑ j : Fin (n + 1),
    (if hj : j.val + r < n + 1 then F (pt L ⟨j.val + r, hj⟩) - F (pt L j) else 2 * MF) ≤
      4 * MF * (r : ℝ) := by
    by_cases hrn : n + 1 ≤ r
    · have hle : ∑ j : Fin (n + 1),
        (if hj : j.val + r < n + 1 then F (pt L ⟨j.val + r, hj⟩) - F (pt L j) else 2 * MF) ≤
          ∑ _j : Fin (n + 1), (2 * MF) := Finset.sum_le_sum fun j _ => by
        split_ifs with hj
        · omega
        · exact le_rfl
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
      have hrn' : ((n + 1 : ℕ) : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hrn
      nlinarith
    · push Not at hrn
      let G : ℕ → ℝ := fun k => if hk : k < n + 1 then F (pt L ⟨k, hk⟩) else 0
      have hG_bd : ∀ k < n + 1, |G k| ≤ MF := fun k hk => by
        simp only [G, dite_eq_left hk]; exact hMF _ (hLU_mem ⟨k, hk⟩).1
      have htele_r : ∑ k ∈ Finset.range (n + 1 - r), (G (k + r) - G k) =
          (∑ k ∈ Finset.range r, G (n + 1 - r + k)) - ∑ k ∈ Finset.range r, G k := by
        set m := n + 1 - r
        have h1 : (∑ k ∈ Finset.range m, G (k + r)) + ∑ k ∈ Finset.range r, G k =
            ∑ k ∈ Finset.range (r + m), G k := by
          rw [add_comm, Finset.sum_range_add]
          congr 1; exact Finset.sum_congr rfl fun k _ => by rw [add_comm]
        have h2 : (∑ k ∈ Finset.range m, G k) + ∑ k ∈ Finset.range r, G (m + k) =
            ∑ k ∈ Finset.range (m + r), G k := by
          rw [Finset.sum_range_add]
        rw [Nat.add_comm r m] at h1
        rw [Finset.sum_sub_distrib]; linarith
      let T : ℕ → ℝ := fun k =>
        if hk : k < n + 1 then
          if hj : k + r < n + 1 then F (pt L ⟨k + r, hj⟩) - F (pt L ⟨k, hk⟩) else 2 * MF
        else 0
      have hrew2 : ∑ j : Fin (n + 1),
        (if hj : j.val + r < n + 1 then F (pt L ⟨j.val + r, hj⟩) - F (pt L j) else 2 * MF) =
          (∑ k ∈ Finset.range (n + 1 - r), (G (k + r) - G k)) + (r : ℝ) * (2 * MF) := by
        have hstep : ∑ j : Fin (n + 1),
          (if hj : j.val + r < n + 1 then F (pt L ⟨j.val + r, hj⟩) - F (pt L j) else 2 * MF) =
            ∑ k ∈ Finset.range (n + 1), T k := by
          rw [← Fin.sum_univ_eq_sum_range T (n + 1)]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [T, dite_eq_left j.isLt]
        have hadd_n : ∑ k ∈ Finset.range (n + 1), T k =
            (∑ k ∈ Finset.range (n + 1 - r), T k) + ∑ k ∈ Finset.range r, T (n + 1 - r + k) := by
          conv_lhs => rw [show n + 1 = (n + 1 - r) + r by omega]
          exact Finset.sum_range_add T (n + 1 - r) r
        rw [hstep, hadd_n]
        congr 1
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hk1 : k < n + 1 - r := Finset.mem_range.mp hk
          have hk2 : k < n + 1 := by omega
          have hk3 : k + r < n + 1 := by omega
          simp only [T, G, dite_eq_left hk2, dite_eq_left hk3]
        · have htail_eq : ∑ x ∈ Finset.range r, T (n + 1 - r + x) = ∑ _x ∈ Finset.range r,
            (2 * MF) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hx' : x < r := Finset.mem_range.mp hx
            have hk2 : n + 1 - r + x < n + 1 := by omega
            have hk3 : ¬ (n + 1 - r + x + r < n + 1) := by omega
            simp only [T, dite_eq_left hk2, dite_eq_right hk3]
          rw [htail_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hrew2, htele_r]
      have hs1 : ∑ k ∈ Finset.range r, G (n + 1 - r + k) ≤ (r : ℝ) * MF := by
        calc ∑ k ∈ Finset.range r, G (n + 1 - r + k) ≤ ∑ _k ∈ Finset.range r, MF :=
              Finset.sum_le_sum fun k hk => (le_abs_self _).trans
                (hG_bd (n + 1 - r + k) (by have := Finset.mem_range.mp hk; omega))
          _ = (r : ℝ) * MF := by simp
      have hs2 : -(r : ℝ) * MF ≤ ∑ k ∈ Finset.range r, G k := by
        calc -(r : ℝ) * MF = ∑ _k ∈ Finset.range r, (-MF) := by simp
          _ ≤ ∑ k ∈ Finset.range r, G k := Finset.sum_le_sum fun k hk => by
              have h := hG_bd k (lt_trans (Finset.mem_range.mp hk) hrn)
              linarith [neg_abs_le (G k)]
      linarith
  calc ∑ j : Fin (n + 1), (F (pt U j) - F (pt L j)) ≤ 4 * MF * (r : ℝ) := hsum_split.trans htele_bd
    _ ≤ 4 * MF * (N * (U - L) / (L - a) + 1) := by gcongr
    _ = (2 * MF) * (2 * (N * (U - L) / (L - a) + 1)) := by ring

/-- Continuity of endpoint integration for `F * g` (`F` monotone, `g` continuous) by telescoping
shift. -/
lemma rInt_mono_mul_cont_right {F g : ℝ → ℝ} {a b c : ℝ} (hac : a < c) (hcb : c ≤ b)
    (hF : MonotoneOn F (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    Tendsto (fun x => rInt a x (fun t => F t * g t)) (𝓝[Set.Icc a b] c)
      (𝓝 (rInt a c (fun t => F t * g t))) := by
  have hab : a ≤ b := hac.le.trans hcb
  have huc : UniformContinuousOn g (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg
  rw [Metric.uniformContinuousOn_iff] at huc
  have hFbd : ∃ MF > 0, ∀ x ∈ Set.Icc a b, |F x| ≤ MF := by
    refine ⟨max |F a| |F b| + 1, by positivity, fun x hx => ?_⟩
    have h1 : F a ≤ F x := hF ⟨le_rfl, hab⟩ hx hx.1
    have h2 : F x ≤ F b := hF hx ⟨hab, le_rfl⟩ hx.2
    rw [abs_le]; constructor <;> linarith [neg_abs_le (F a), le_abs_self (F b),
      le_max_left |F a| |F b|, le_max_right |F a| |F b|]
  obtain ⟨MF, hMF_pos, hMF⟩ := hFbd
  obtain ⟨Mg_raw, hMg_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  set Mg : ℝ := max Mg_raw 0 + 1
  have hMg_pos : 0 < Mg := by positivity
  have hMg : ∀ x ∈ Set.Icc a b, |g x| ≤ Mg := fun x hx => by
    have h := hMg_raw x hx; rw [Real.norm_eq_abs] at h; linarith [le_max_left Mg_raw 0]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hba1 : 0 < b - a + 1 := by linarith
  obtain ⟨δg, hδg, hδg_prop⟩ := huc (ε / (4 * MF * (b - a + 1))) (by positivity)
  set η : ℝ := min ((c - a) / 2) (min δg (min (ε / (4 * MF * Mg + 1)) (ε / (12 * Mg * MF + 1))))
  have hη_pos : 0 < η := lt_min (by linarith) (lt_min hδg (lt_min (by positivity) (by positivity)))
  refine ⟨η, hη_pos, fun x hx_mem hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hxa : (c - a) / 2 ≤ x - a := by
    have : |x - c| < (c - a) / 2 := hdist.trans_le (min_le_left _ _)
    linarith [(abs_lt.mp this).1]
  have hxa_pos : 0 < x - a := by linarith
  have hax_le : a ≤ x := by linarith
  have hxc_δ : |x - c| < δg := hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hxc_1 : |x - c| < ε / (4 * MF * Mg + 1) :=
    hdist.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hxc_2 : |x - c| < ε / (12 * Mg * MF + 1) :=
    hdist.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hIx : HasRInt (fun t => F t * g t) a x (rInt a x (fun t => F t * g t)) :=
    hasRInt_rInt (rIntegrable_mono_mul_continuousOn hax_le
      (hF.mono (Set.Icc_subset_Icc_right hx_mem.2)) (hg.mono (Set.Icc_subset_Icc_right hx_mem.2)))
  have hIc : HasRInt (fun t => F t * g t) a c (rInt a c (fun t => F t * g t)) :=
    hasRInt_rInt (rIntegrable_mono_mul_continuousOn hac.le
      (hF.mono (Set.Icc_subset_Icc_right hcb)) (hg.mono (Set.Icc_subset_Icc_right hcb)))
  -- Bound |riemannSum a x n - riemannSum a c n| for large n via telescoping shift
  set L : ℝ := min x c
  set U : ℝ := max x c
  have hLa : (c - a) / 2 ≤ L - a := by
    change (c - a) / 2 ≤ min x c - a
    rcases le_total x c with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hLa_pos : 0 < L - a := by linarith
  have haL_le : a ≤ L := by linarith
  have hUL : U - L = |x - c| := by
    dsimp only [U, L]
    rcases le_total x c with h | h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
  have hbound : ∀ n : ℕ,
      |riemannSum (fun t => F t * g t) a x n - riemannSum (fun t => F t * g t) a c n| ≤
        MF * Mg * |x - c| + (L - a) * (MF * (ε / (4 * MF * (b - a + 1)))) +
          Mg * (2 * MF) * (2 * |x - c| + 2 * (L - a) / ((n : ℝ) + 1)) := by
    intro n
    set N : ℝ := (n : ℝ) + 1
    have hN_pos : 0 < N := by positivity
    let pt : ℝ → Fin (n + 1) → ℝ := fun u j => a + (((j : ℕ) : ℝ) + 1 / 2) * (u - a) / N
    have hpt_mem : ∀ u, a ≤ u → u ≤ b → ∀ j : Fin (n + 1), pt u j ∈ Set.Icc a b :=
      fun u hau hub j =>
      Set.Icc_subset_Icc_right hub (midpoint_mem_Icc hau n j)
    -- Split riemannSum a x n - riemannSum a c n
    have hdiff_eq : riemannSum (fun t => F t * g t) a x n - riemannSum (fun t => F t * g t) a c n =
        ((x - c) / N) *
          (∑ j : Fin (n + 1),
          F (pt (if x ≥ c then x else c) j) * g (pt (if x ≥ c then x else c) j)) +
        ((L - a) / N) * (∑ j : Fin (n + 1), (F (pt x j) * g (pt x j) - F (pt c j) * g (pt c j))) :=
          by
      unfold riemannSum
      change ((x - a) / N) * ∑ j, F (pt x j) * g (pt x j) - ((c - a) / N) * ∑ j,
        F (pt c j) * g (pt c j) = _
      by_cases hxc : x ≥ c
      · rw [ite_eq_left hxc, show L = c from min_eq_right hxc, Finset.sum_sub_distrib]; ring
      · push Not at hxc
        rw [ite_eq_right (not_le.mpr hxc), show L = x from min_eq_left hxc.le,
          Finset.sum_sub_distrib];
          ring
    rw [hdiff_eq]
    have hterm1 : |((x - c) / N) * ∑ j : Fin (n + 1),
        F (pt (if x ≥ c then x else c) j) * g (pt (if x ≥ c then x else c) j)| ≤
          MF * Mg * |x - c| := by
      rw [abs_mul, abs_div, abs_of_pos hN_pos]
      have hsum_le : |∑ j : Fin (n + 1),
        F (pt (if x ≥ c then x else c) j) * g (pt (if x ≥ c then x else c) j)| ≤
          N * (MF * Mg) := by
        calc |∑ j : Fin (n + 1), _| ≤ ∑ j : Fin (n + 1), |_| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin (n + 1), (MF * Mg) := Finset.sum_le_sum fun j _ => by
              rw [abs_mul]
              split_ifs
              · exact mul_le_mul (hMF _ (hpt_mem x hax_le hx_mem.2 j))
                  (hMg _ (hpt_mem x hax_le hx_mem.2 j)) (abs_nonneg _) hMF_pos.le
              · exact mul_le_mul (hMF _ (hpt_mem c hac.le hcb j))
                  (hMg _ (hpt_mem c hac.le hcb j)) (abs_nonneg _) hMF_pos.le
          _ = N * (MF * Mg) := by simp [N]
      calc |x - c| / N * |∑ j : Fin (n + 1), _| ≤ |x - c| / N * (N * (MF * Mg)) := by gcongr
        _ = MF * Mg * |x - c| := by field_simp [hN_pos.ne']
    have hF_shift : ∑ j : Fin (n + 1), (F (pt U j) - F (pt L j)) ≤
        (2 * MF) * (2 * (N * |x - c| / (L - a) + 1)) := by
      have hLU : L ≤ U := min_le_max
      have hUb : U ≤ b := max_le hx_mem.2 hcb
      have h := mono_shift_sum_le n hF hMF_pos hMF (sub_pos.mp hLa_pos) hLU hUb
      simpa only [pt, N, hUL] using h
    have hterm2 : |((L - a) / N) * ∑ j : Fin (n + 1),
      (F (pt x j) * g (pt x j) - F (pt c j) * g (pt c j))| ≤
        (L - a) * (MF * (ε / (4 * MF * (b - a + 1)))) +
          Mg * (2 * MF) * (2 * |x - c| + 2 * (L - a) / N) := by
      rw [abs_mul, abs_of_pos (by positivity)]
      have hterm_pt : ∀ j : Fin (n + 1),
          |F (pt x j) * g (pt x j) - F (pt c j) * g (pt c j)| ≤
            MF * (ε / (4 * MF * (b - a + 1))) + Mg * (F (pt U j) - F (pt L j)) := by
        intro j
        have hxj := hpt_mem x hax_le hx_mem.2 j
        have hcj := hpt_mem c hac.le hcb j
        have hdist_pt : dist (pt x j) (pt c j) < δg := by
          rw [Real.dist_eq]
          have hsub : pt x j - pt c j = ((((j : ℕ) : ℝ) + 1 / 2) / N) * (x - c) := by
            dsimp only [pt]; field_simp [hN_pos.ne']; ring
          rw [hsub, abs_mul]
          have hcoef : |(((j : ℕ) : ℝ) + 1 / 2) / N| ≤ 1 := by
            have hj1 : ((j : ℕ) : ℝ) + 1 / 2 ≤ N := by
              have : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
              have : ((j : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr this
              dsimp only [N]; linarith
            rw [abs_of_nonneg (by positivity), div_le_one hN_pos]; exact hj1
          calc |(((j : ℕ) : ℝ) + 1 / 2) / N| * |x - c| ≤ 1 * |x - c| :=
                mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
            _ = |x - c| := one_mul _
            _ < δg := hxc_δ
        have hgd : |g (pt x j) - g (pt c j)| ≤ ε / (4 * MF * (b - a + 1)) :=
          (hδg_prop _ hxj _ hcj hdist_pt).le
        have hFd : |F (pt x j) - F (pt c j)| = F (pt U j) - F (pt L j) := by
          rcases le_total x c with h | h
          · have hL : L = x := min_eq_left h
            have hU : U = c := max_eq_right h
            have hle_pt : pt x j ≤ pt c j := by
              dsimp only [pt]; gcongr
            have hFle : F (pt x j) ≤ F (pt c j) := hF hxj hcj hle_pt
            rw [hL, hU, abs_of_nonpos (sub_nonpos.mpr hFle)]; ring
          · have hL : L = c := min_eq_right h
            have hU : U = x := max_eq_left h
            have hle_pt : pt c j ≤ pt x j := by
              dsimp only [pt]; gcongr
            have hFle : F (pt c j) ≤ F (pt x j) := hF hcj hxj hle_pt
            rw [hL, hU, abs_of_nonneg (sub_nonneg.mpr hFle)]
        have hsp : F (pt x j) * g (pt x j) - F (pt c j) * g (pt c j) =
            F (pt x j) * (g (pt x j) - g (pt c j)) + (F (pt x j) - F (pt c j)) * g (pt c j) := by
              ring
        rw [hsp]
        calc |F (pt x j) * (g (pt x j) - g (pt c j)) + (F (pt x j) - F (pt c j)) * g (pt c j)|
            ≤ |F (pt x j) * (g (pt x j) - g (pt c j))| + |(F (pt x j) - F (pt c j)) * g (pt c j)| :=
              abs_add_le _ _
          _ = |F (pt x j)| * |g (pt x j) - g (pt c j)| +
            |F (pt x j) - F (pt c j)| * |g (pt c j)| := by
              rw [abs_mul, abs_mul]
          _ ≤ MF * (ε / (4 * MF * (b - a + 1))) + (F (pt U j) - F (pt L j)) * Mg := by
              have hF_nn : 0 ≤ F (pt U j) - F (pt L j) := by rw [← hFd]; exact abs_nonneg _
              rw [hFd]
              exact add_le_add (mul_le_mul (hMF _ hxj) hgd (abs_nonneg _) hMF_pos.le)
                (mul_le_mul le_rfl (hMg _ hcj) (abs_nonneg _) hF_nn)
          _ = MF * (ε / (4 * MF * (b - a + 1))) + Mg * (F (pt U j) - F (pt L j)) := by ring
      calc (L - a) / N * |∑ j : Fin (n + 1), _|
          ≤ (L - a) / N * ∑ j : Fin (n + 1), |_| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (L - a) / N * ∑ j : Fin (n + 1),
              (MF * (ε / (4 * MF * (b - a + 1))) + Mg * (F (pt U j) - F (pt L j))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hterm_pt j) (by positivity)
        _ = (L - a) * (MF * (ε / (4 * MF * (b - a + 1)))) +
              (L - a) / N * (Mg * ∑ j : Fin (n + 1), (F (pt U j) - F (pt L j))) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum (f := fun j => F (pt U j) - F (pt L j))]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_add, Nat.cast_one]
            rw [mul_add]
            congr 1
            dsimp only [N]; field_simp [hN_pos.ne']
        _ ≤ (L - a) * (MF * (ε / (4 * MF * (b - a + 1)))) +
              (L - a) / N * (Mg * ((2 * MF) * (2 * (N * |x - c| / (L - a) + 1)))) := by
            gcongr
        _ = (L - a) * (MF * (ε / (4 * MF * (b - a + 1)))) +
              Mg * (2 * MF) * (2 * |x - c| + 2 * (L - a) / N) := by
            field_simp [hN_pos.ne', hLa_pos.ne']
    have htri := abs_add_le
      (((x - c) / N) *
        (∑ j : Fin (n + 1), F (pt (if x ≥ c then x else c) j) * g (pt (if x ≥ c then x else c) j)))
      (((L - a) / N) * (∑ j : Fin (n + 1), (F (pt x j) * g (pt x j) - F (pt c j) * g (pt c j))))
    linarith [htri, hterm1, hterm2]
  have hlim_rhs : Tendsto (fun n : ℕ =>
      MF * Mg * |x - c| + (L - a) * (MF * (ε / (4 * MF * (b - a + 1)))) +
        Mg * (2 * MF) * (2 * |x - c| + 2 * (L - a) / ((n : ℝ) + 1))) atTop
      (𝓝 (MF * Mg * |x - c| + (L - a) * (MF * (ε / (4 * MF * (b - a + 1)))) +
        Mg * (2 * MF) * (2 * |x - c| + 0))) := by
    have h0 : Tendsto (fun n : ℕ => 2 * (L - a) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul (2 * (L - a))
    exact ((tendsto_const_nhds.add h0).const_mul _).const_add _
  have hle_lim : |rInt a x (fun t => F t * g t) - rInt a c (fun t => F t * g t)| ≤
      MF * Mg * |x - c| + (L - a) * (MF * (ε / (4 * MF * (b - a + 1)))) +
        Mg * (2 * MF) * (2 * |x - c| + 0) :=
    le_of_tendsto_of_tendsto (continuous_abs.continuousAt.tendsto.comp (hIx.sub hIc)) hlim_rhs
      (Eventually.of_forall hbound)
  have hb1 : MF * Mg * |x - c| < ε / 4 := by
    have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * MF * Mg + 1)).mp hxc_1
    have hrew : 4 * (MF * Mg * |x - c|) + |x - c| = |x - c| * (4 * MF * Mg + 1) := by ring
    linarith [abs_nonneg (x - c), hmul, hrew]
  have hb2 : (L - a) * (MF * (ε / (4 * MF * (b - a + 1)))) < ε / 4 := by
    have hLb : L - a ≤ b - a := by linarith [min_le_right x c]
    have hsimp : (L - a) * (MF * (ε / (4 * MF * (b - a + 1)))) =
        (ε / 4) * ((L - a) / (b - a + 1)) := by
      field_simp [hMF_pos.ne', show (b - a + 1 : ℝ) ≠ 0 by linarith]
    rw [hsimp]
    have hfrac : (L - a) / (b - a + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have := mul_lt_mul_of_pos_left hfrac (show (0 : ℝ) < ε / 4 by linarith)
    linarith
  have hb3 : Mg * (2 * MF) * (2 * |x - c| + 0) < ε / 3 := by
    have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < 12 * Mg * MF + 1)).mp hxc_2
    have hrew : 3 * (Mg * (2 * MF) * (2 * |x - c| + 0)) + |x - c| = |x - c| * (12 * Mg * MF + 1) :=
      by ring
    linarith [abs_nonneg (x - c), hmul, hrew]
  linarith

/-- Interval additivity `rInt a c (F * g) + rInt c b (F * g) = rInt a b (F * g)` for `a ≤ c ≤ b`,
`F` monotone, `g` continuous. -/
theorem rInt_add_adjacent_of_mono_mul_continuousOn {F g : ℝ → ℝ} {a c b : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (hF : MonotoneOn F (Set.Icc a b))
    (hg : ContinuousOn g (Set.Icc a b)) :
    rInt a c (fun t => F t * g t) + rInt c b (fun t => F t * g t) =
      rInt a b (fun t => F t * g t) := by
  rcases eq_or_lt_of_le hac with rfl | hac_lt
  · simp [rInt_self]
  rcases eq_or_lt_of_le hcb with rfl | hcb_lt
  · simp [rInt_self]
  have hab_lt : a < b := lt_trans hac_lt hcb_lt
  have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
  have hca_pos : 0 < c - a := sub_pos.mpr hac_lt
  -- Approximate c by rational grid points c_M = a + (k_M / M) * (b - a)
  let seq : ℕ → ℝ := fun M =>
    let k := Nat.floor (((M + 2 : ℕ) : ℝ) * ((c - a) / (b - a)))
    a + (k : ℝ) / ((M + 2 : ℕ) : ℝ) * (b - a)
  have hseq_tendsto : Tendsto seq atTop (𝓝 c) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((b - a) / ε)
    refine ⟨M₀, fun M hM => ?_⟩
    rw [Real.dist_eq]
    set t := ((M + 2 : ℕ) : ℝ) * ((c - a) / (b - a))
    have ht0 : 0 ≤ t := by positivity
    have hfl1 : (Nat.floor t : ℝ) ≤ t := Nat.floor_le ht0
    have hfl2 : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
    have hM2_pos : (0 : ℝ) < ((M + 2 : ℕ) : ℝ) := by positivity
    have hdiff : seq M - c = ((Nat.floor t : ℝ) - t) * ((b - a) / ((M + 2 : ℕ) : ℝ)) := by
      dsimp only [seq, t]; field_simp [hM2_pos.ne', hba_pos.ne']; ring
    rw [hdiff, abs_mul, abs_of_pos (div_pos hba_pos hM2_pos)]
    have habs1 : |(Nat.floor t : ℝ) - t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have hM2_gt : (b - a) / ((M + 2 : ℕ) : ℝ) < ε := by
      rw [div_lt_iff₀ hM2_pos]
      have h1 : (M₀ : ℝ) < ((M + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : M₀ < M + 2)
      have h2 : b - a < (M₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hM₀
      nlinarith
    calc |(Nat.floor t : ℝ) - t| * ((b - a) / ((M + 2 : ℕ) : ℝ))
        ≤ 1 * ((b - a) / ((M + 2 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right habs1 (by positivity)
      _ < ε := by linarith
  have hgrid_eq : ∀ᶠ M in atTop,
      rInt a (seq M) (fun t => F t * g t) + rInt (seq M) b (fun t => F t * g t) =
        rInt a b (fun t => F t * g t) := by
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((b - a) / (c - a))
    refine eventually_atTop.mpr ⟨M₀, fun M hM => ?_⟩
    set t := ((M + 2 : ℕ) : ℝ) * ((c - a) / (b - a))
    have ht0 : 0 ≤ t := by positivity
    have hM2_pos : (0 : ℝ) < ((M + 2 : ℕ) : ℝ) := by positivity
    have ht_gt1 : 1 < t := by
      have h1 : (M₀ : ℝ) < ((M + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : M₀ < M + 2)
      have h2 : b - a < (M₀ : ℝ) * (c - a) := (div_lt_iff₀ hca_pos).mp hM₀
      dsimp only [t]; rw [mul_div_assoc', one_lt_div hba_pos]; nlinarith
    have ht_lt : t < ((M + 2 : ℕ) : ℝ) := by
      dsimp only [t]
      have : (c - a) / (b - a) < 1 := by rw [div_lt_one hba_pos]; linarith
      nlinarith
    have hk_pos : 0 < Nat.floor t := Nat.floor_pos.mpr ht_gt1.le
    have hk_lt : Nat.floor t < M + 2 := (Nat.floor_lt ht0).mpr ht_lt
    have hseq_mem : seq M ∈ Set.Icc a b := by
      have hfl1 : (Nat.floor t : ℝ) ≤ t := Nat.floor_le ht0
      have hfl0 : (0 : ℝ) ≤ (Nat.floor t : ℝ) := Nat.cast_nonneg _
      constructor
      · dsimp only [seq];
          linarith [show 0 ≤ (Nat.floor t : ℝ) / ((M + 2 : ℕ) : ℝ) * (b - a) by positivity]
      · dsimp only [seq]
        have : (Nat.floor t : ℝ) / ((M + 2 : ℕ) : ℝ) * (b - a) ≤ c - a := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hM2_pos]
          have : t * (b - a) = ((M + 2 : ℕ) : ℝ) * (c - a) := by
            dsimp only [t]; field_simp [hba_pos.ne']
          nlinarith
        linarith
    exact rInt_grid_split hk_pos hk_lt
      (rIntegrable_mono_mul_continuousOn hseq_mem.1
        (hF.mono (Set.Icc_subset_Icc_right hseq_mem.2))
          (hg.mono (Set.Icc_subset_Icc_right hseq_mem.2)))
      (rIntegrable_mono_mul_continuousOn hseq_mem.2
        (hF.mono (Set.Icc_subset_Icc_left hseq_mem.1))
          (hg.mono (Set.Icc_subset_Icc_left hseq_mem.1)))
      (rIntegrable_mono_mul_continuousOn hab_lt.le hF hg)
  have hseq_in : ∀ᶠ M in atTop, seq M ∈ Set.Icc a b := by
    refine eventually_atTop.mpr ⟨0, fun M _ => ?_⟩
    set t := ((M + 2 : ℕ) : ℝ) * ((c - a) / (b - a))
    have ht0 : 0 ≤ t := by positivity
    have hfl1 : (Nat.floor t : ℝ) ≤ t := Nat.floor_le ht0
    have hM2_pos : (0 : ℝ) < ((M + 2 : ℕ) : ℝ) := by positivity
    constructor
    · dsimp only [seq];
        linarith [show 0 ≤ (Nat.floor t : ℝ) / ((M + 2 : ℕ) : ℝ) * (b - a) by positivity]
    · dsimp only [seq]
      have : (Nat.floor t : ℝ) / ((M + 2 : ℕ) : ℝ) * (b - a) ≤ c - a := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hM2_pos]
        have : t * (b - a) = ((M + 2 : ℕ) : ℝ) * (c - a) := by
          dsimp only [t]; field_simp [hba_pos.ne']
        nlinarith
      linarith
  have hlim1 : Tendsto (fun M => rInt a (seq M) (fun t => F t * g t)) atTop
      (𝓝 (rInt a c (fun t => F t * g t))) :=
    (rInt_mono_mul_cont_right hac_lt hcb hF hg).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tendsto hseq_in)
  -- For the right piece rInt (seq M) b, reflect t ↦ -t to apply rInt_mono_mul_cont_right!
  have hlim2 : Tendsto (fun M => rInt (seq M) b (fun t => F t * g t)) atTop
      (𝓝 (rInt c b (fun t => F t * g t))) := by
    let F' : ℝ → ℝ := fun u => -F (-u)
    let g' : ℝ → ℝ := fun u => -g (-u)
    have hF' : MonotoneOn F' (Set.Icc (-b) (-a)) := by
      intro u hu v hv huv
      have h1 : -v ∈ Set.Icc a b := ⟨by linarith [hv.2], by linarith [hv.1]⟩
      have h2 : -u ∈ Set.Icc a b := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have h3 := hF h1 h2 (by linarith)
      dsimp only [F']; linarith
    have hg' : ContinuousOn g' (Set.Icc (-b) (-a)) := by
      have hneg : ContinuousOn (fun u : ℝ => -u) (Set.Icc (-b) (-a)) := continuous_neg.continuousOn
      have hmaps : Set.MapsTo (fun u : ℝ => -u) (Set.Icc (-b) (-a)) (Set.Icc a b) := fun u hu =>
        ⟨by linarith [hu.2], by linarith [hu.1]⟩
      exact (hg.comp hneg hmaps).neg
    have href : ∀ x ∈ Set.Icc a b,
      rInt x b (fun t => F t * g t) = rInt (-b) (-x) (fun u => F' u * g' u) := by
      intro x hx
      have hfg' : (fun u => F' u * g' u) = fun u => F (-u) * g (-u) := by
        ext u; dsimp only [F', g']; ring
      rw [hfg']
      have hI := hasRInt_rInt (rIntegrable_mono_mul_continuousOn hx.2
        (hF.mono (Set.Icc_subset_Icc_left hx.1)) (hg.mono (Set.Icc_subset_Icc_left hx.1)))
      have hI' := hasRInt_neg_arg (a := -b) (b := -x) (by simpa using hI)
      exact (rInt_eq_of_hasRInt hI').symm
    have ht_neg : Tendsto (fun M => -seq M) atTop (𝓝[Set.Icc (-b) (-a)] (-c)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tendsto.neg ?_
      filter_upwards [hseq_in] with M hM
      exact ⟨by linarith [hM.2], by linarith [hM.1]⟩
    have hlim' :=
      (rInt_mono_mul_cont_right (show -b < -c by linarith) (show -c ≤
      -a by linarith) hF' hg').comp ht_neg
    rw [href c ⟨hac, hcb⟩]
    refine hlim'.congr' ?_
    filter_upwards [hseq_in] with M hM
    exact (href (seq M) hM).symm
  exact tendsto_nhds_unique (hlim1.add hlim2) (tendsto_const_nhds.congr' (by
    filter_upwards [hgrid_eq] with M hM; exact hM.symm))

/-- Interval additivity for continuous functions on `[a, b]`. -/
lemma rInt_add_adjacent_of_continuousOn {g : ℝ → ℝ} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hg : ContinuousOn g (Set.Icc a b)) :
    rInt a c g + rInt c b g = rInt a b g := by
  have h := rInt_add_adjacent_of_mono_mul_continuousOn (F := fun _ => (1 : ℝ)) (g := g) hac hcb
    (fun _ _ _ _ _ => le_rfl) hg
  simpa using h

/-- Fermat's theorem: derivative vanishes at an interior local maximum. -/
lemma hasDerivAt_eq_zero_of_localMax {F : ℝ → ℝ} {x f' : ℝ}
    (hFd : HasDerivAt F f' x) (hmax : ∀ᶠ y in 𝓝 x, F y ≤ F x) : f' = 0 := by
  by_contra hne
  have hlim := Metric.tendsto_nhds_nhds.mp (hasDerivAt_iff_tendsto.mp hFd) (|f'| / 2) (by
    positivity)
  obtain ⟨δ₁, hδ₁, hprop⟩ := hlim
  obtain ⟨δ₂, hδ₂, hmax'⟩ := Metric.eventually_nhds_iff.mp hmax
  set δ := min δ₁ δ₂ / 2
  have hδ_pos : 0 < δ := by positivity
  -- Step in the direction of sign(f') so (y - x) * f' = δ * |f'| > 0, contradicting F y ≤ F x
  set y := x + (if 0 < f' then δ else -δ)
  have hy_sub : y - x = if 0 < f' then δ else -δ := by dsimp only [y]; ring
  have hy_abs : |y - x| = δ := by rw [hy_sub]; split_ifs <;> simp [abs_of_pos hδ_pos]
  have hy_dist1 : dist y x < δ₁ := by
    rw [Real.dist_eq, hy_abs]; dsimp only [δ]; linarith [min_le_left δ₁ δ₂]
  have hy_dist2 : dist y x < δ₂ := by
    rw [Real.dist_eq, hy_abs]; dsimp only [δ]; linarith [min_le_right δ₁ δ₂]
  have h1 := hprop hy_dist1
  have h2 := hmax' hy_dist2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
  simp only [smul_eq_mul, Real.norm_eq_abs, hy_abs] at h1
  have hmul : (y - x) * f' = δ * |f'| := by
    rw [hy_sub]; split_ifs with hp
    · rw [abs_of_pos hp]
    · push Not at hp
      have hneg : f' < 0 := lt_of_le_of_ne hp hne
      rw [abs_of_neg hneg]; ring
  have h3 : δ * |f'| ≤ abs (F y - F x - (y - x) * f') := by
    rw [hmul]
    have hnonpos : F y - F x - δ * |f'| ≤ -(δ * |f'|) := by linarith
    have hneg_le : -(F y - F x - δ * |f'|) ≤ abs (F y - F x - δ * |f'|) := neg_le_abs _
    linarith
  have h4 : abs (F y - F x - (y - x) * f') < δ * (|f'| / 2) := by
    have := mul_lt_mul_of_pos_left h1 hδ_pos
    field_simp [hδ_pos.ne'] at this ⊢; linarith
  have hpos_f : 0 < |f'| := abs_pos.mpr hne
  nlinarith

lemma hasDerivAt_neg_real {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => -f t) (-f') x := by
  rw [hasDerivAt_iff_tendsto] at hf ⊢
  refine hf.congr fun y => ?_
  simp only [smul_eq_mul, Real.norm_eq_abs]
  congr 1
  rw [show -f y - -f x - (y - x) * -f' = -(f y - f x - (y - x) * f') by ring, abs_neg]

lemma hasDerivAt_const_mul_real (c : ℝ) {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => c * f t) (c * f') x := by
  rw [hasDerivAt_iff_tendsto] at hf ⊢
  have h1 : Tendsto (fun y => |c| * (‖y - x‖⁻¹ * ‖f y - f x - (y - x) • f'‖)) (𝓝 x) (𝓝 (|c| * 0)) :=
    tendsto_const_nhds.mul hf
  rw [mul_zero] at h1
  refine h1.congr fun y => ?_
  simp only [smul_eq_mul, Real.norm_eq_abs]
  rw [show c * f y - c * f x - (y - x) * (c * f') = c * (f y - f x - (y - x) * f') by ring, abs_mul]
  ring

lemma hasDerivAt_add_real {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t + g t) (f' + g') x := by
  rw [hasDerivAt_iff_tendsto] at hf hg ⊢
  refine squeeze_zero (fun y => by positivity) (fun y => ?_) (by simpa using hf.add hg)
  simp only [smul_eq_mul, Real.norm_eq_abs]
  rw [show f y + g y - (f x + g x) - (y - x) * (f' + g') =
      (f y - f x - (y - x) * f') + (g y - g x - (y - x) * g') by ring]
  have htri := abs_add_le (f y - f x - (y - x) * f') (g y - g x - (y - x) * g')
  calc |y - x|⁻¹ * |(f y - f x - (y - x) * f') + (g y - g x - (y - x) * g')|
      ≤ |y - x|⁻¹ * (|f y - f x - (y - x) * f'| + |g y - g x - (y - x) * g'|) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = |y - x|⁻¹ * |f y - f x - (y - x) * f'| + |y - x|⁻¹ * |g y - g x - (y - x) * g'| :=
        mul_add _ _ _

lemma hasDerivAt_sub_real {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t - g t) (f' - g') x := by
  simpa [sub_eq_add_neg] using hasDerivAt_add_real hf (hasDerivAt_neg_real hg)

lemma hasDerivAt_mul_real {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t * g t) (f' * g x + f x * g') x := by
  have hgc : ContinuousAt g x := hg.continuousAt
  rw [hasDerivAt_iff_tendsto] at hf hg ⊢
  have hterm1 :
    Tendsto (fun y => |g y| * (‖y - x‖⁻¹ * ‖f y - f x - (y - x) • f'‖)) (𝓝 x) (𝓝 (|g x| * 0)) :=
    (continuous_abs.continuousAt.comp hgc).tendsto.mul hf
  have hterm2 :
    Tendsto (fun y => |f x| * (‖y - x‖⁻¹ * ‖g y - g x - (y - x) • g'‖)) (𝓝 x) (𝓝 (|f x| * 0)) :=
    tendsto_const_nhds.mul hg
  have hterm3 : Tendsto (fun y => |f'| * |g y - g x|) (𝓝 x) (𝓝 (|f'| * 0)) := by
    refine tendsto_const_nhds.mul ?_
    have hsub : Tendsto (fun y => g y - g x) (𝓝 x) (𝓝 (g x - g x)) :=
      hgc.tendsto.sub tendsto_const_nhds
    rw [sub_self] at hsub
    simpa [Function.comp_def] using (continuous_abs.tendsto 0).comp hsub
  have hsum : Tendsto (fun y =>
      |g y| * (‖y - x‖⁻¹ * ‖f y - f x - (y - x) • f'‖) +
      |f x| * (‖y - x‖⁻¹ * ‖g y - g x - (y - x) • g'‖) +
      |f'| * |g y - g x|) (𝓝 x) (𝓝 0) := by
    simpa using (hterm1.add hterm2).add hterm3
  refine squeeze_zero (fun y => by positivity) (fun y => ?_) hsum
  simp only [smul_eq_mul, Real.norm_eq_abs]
  have hid : f y * g y - f x * g x - (y - x) * (f' * g x + f x * g') =
      g y * (f y - f x - (y - x) * f') + f x * (g y - g x - (y - x) * g') +
      (y - x) * f' * (g y - g x) := by ring
  rw [hid]
  have htri : |g y * (f y - f x - (y - x) * f') + f x * (g y - g x - (y - x) * g') +
      (y - x) * f' * (g y - g x)| ≤
      |g y| * |f y - f x - (y - x) * f'| + |f x| * |g y - g x - (y - x) * g'| +
      |y - x| * (|f'| * |g y - g x|) := by
    have h1 := abs_add_le (g y * (f y - f x - (y - x) * f') + f x * (g y - g x - (y - x) * g'))
      ((y - x) * f' * (g y - g x))
    have h2 := abs_add_le (g y * (f y - f x - (y - x) * f')) (f x * (g y - g x - (y - x) * g'))
    simp only [abs_mul] at h1 h2 ⊢; linarith
  have hinv_le : |y - x|⁻¹ * |y - x| ≤ 1 := by
    by_cases hyx : y = x
    · subst hyx; simp
    · rw [inv_mul_cancel₀ (abs_ne_zero.mpr (sub_ne_zero.mpr hyx))]
  calc |y - x|⁻¹ * |g y * (f y - f x - (y - x) * f') + f x * (g y - g x - (y - x) * g') +
          (y - x) * f' * (g y - g x)|
      ≤ |y - x|⁻¹ * (|g y| * |f y - f x - (y - x) * f'| + |f x| * |g y - g x - (y - x) * g'| +
          |y - x| * (|f'| * |g y - g x|)) := mul_le_mul_of_nonneg_left htri (by positivity)
    _ = |g y| * (|y - x|⁻¹ * |f y - f x - (y - x) * f'|) +
        |f x| * (|y - x|⁻¹ * |g y - g x - (y - x) * g'|) +
        (|y - x|⁻¹ * |y - x|) * (|f'| * |g y - g x|) := by ring
    _ ≤ |g y| * (|y - x|⁻¹ * |f y - f x - (y - x) * f'|) +
        |f x| * (|y - x|⁻¹ * |g y - g x - (y - x) * g'|) +
        1 * (|f'| * |g y - g x|) := by gcongr
    _ = _ := by ring

/-- Rolle's theorem on `[a, b]` using compactness of `[a, b]`. -/
lemma exists_deriv_zero_of_eq_Icc {F f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hFc : ContinuousOn F (Set.Icc a b)) (hFd : ∀ x ∈ Set.Ioo a b, HasDerivAt F (f x) x)
    (heq : F a = F b) : ∃ ξ ∈ Set.Ioo a b, f ξ = 0 := by
  have hne : (Set.Icc a b).Nonempty := ⟨a, le_rfl, hab.le⟩
  obtain ⟨xmax, hxmax_mem, hxmax⟩ := isCompact_Icc.exists_isMaxOn hne hFc
  obtain ⟨xmin, hxmin_mem, hxmin⟩ := isCompact_Icc.exists_isMinOn hne hFc
  by_cases h1 : xmax ∈ Set.Ioo a b
  · refine ⟨xmax, h1, hasDerivAt_eq_zero_of_localMax (hFd xmax h1) ?_⟩
    exact Filter.Eventually.mono (Ioo_mem_nhds h1.1 h1.2) fun y hy =>
      hxmax (Set.Ioo_subset_Icc_self hy)
  · by_cases h2 : xmin ∈ Set.Ioo a b
    · refine ⟨xmin, h2, ?_⟩
      have hneg_d : HasDerivAt (fun t => -F t) (-f xmin) xmin := hasDerivAt_neg_real (hFd xmin h2)
      have h0 := hasDerivAt_eq_zero_of_localMax hneg_d
        (Filter.Eventually.mono (Ioo_mem_nhds h2.1 h2.2) fun y hy =>
          neg_le_neg (hxmin (Set.Ioo_subset_Icc_self hy)))
      linarith
    · have hFmax : F xmax = F a := by
        rcases eq_or_lt_of_le hxmax_mem.1 with rfl | hlt1
        · rfl
        · rcases eq_or_lt_of_le hxmax_mem.2 with rfl | hlt2
          · exact heq.symm
          · exact absurd ⟨hlt1, hlt2⟩ h1
      have hFmin : F xmin = F a := by
        rcases eq_or_lt_of_le hxmin_mem.1 with rfl | hlt1
        · rfl
        · rcases eq_or_lt_of_le hxmin_mem.2 with rfl | hlt2
          · exact heq.symm
          · exact absurd ⟨hlt1, hlt2⟩ h2
      set mid := (a + b) / 2
      have hmid : mid ∈ Set.Ioo a b :=
        ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith⟩
      refine ⟨mid, hmid, hasDerivAt_eq_zero_of_localMax (hFd mid hmid) ?_⟩
      have hconst : ∀ y ∈ Set.Ioo a b, F y = F a := fun y hy =>
        le_antisymm ((hxmax (Set.Ioo_subset_Icc_self hy)).trans_eq hFmax)
          (hFmin.symm.trans_le (hxmin (Set.Ioo_subset_Icc_self hy)))
      exact Filter.Eventually.mono (Ioo_mem_nhds hmid.1 hmid.2) fun y hy => by
        rw [hconst y hy, hconst mid hmid]

/-- Mean Value Theorem on `[a, b]`. -/
lemma exists_hasDerivAt_eq_slope_Icc {F f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hFc : ContinuousOn F (Set.Icc a b)) (hFd : ∀ x ∈ Set.Ioo a b, HasDerivAt F (f x) x) :
    ∃ ξ ∈ Set.Ioo a b, F b - F a = f ξ * (b - a) := by
  let G : ℝ → ℝ := fun x => (b - a) * F x - (F b - F a) * x
  let g : ℝ → ℝ := fun x => (b - a) * f x - (F b - F a)
  have hGc : ContinuousOn G (Set.Icc a b) :=
    (continuousOn_const.mul hFc).sub (continuousOn_const.mul continuousOn_id)
  have hGd : ∀ x ∈ Set.Ioo a b, HasDerivAt G (g x) x := fun x hx => by
    have h1 : HasDerivAt (fun t : ℝ => (b - a) * F t) ((b - a) * f x) x :=
      hasDerivAt_const_mul_real (b - a) (hFd x hx)
    have h2 : HasDerivAt (fun t : ℝ => (F b - F a) * t) (F b - F a) x := by
      simpa [mul_one] using hasDerivAt_const_mul_real (F b - F a) (hasDerivAt_id x)
    exact hasDerivAt_sub_real h1 h2
  have hGeq : G a = G b := by dsimp only [G]; ring
  obtain ⟨ξ, hξ, hξ0⟩ := exists_deriv_zero_of_eq_Icc hab hGc hGd hGeq
  refine ⟨ξ, hξ, ?_⟩
  dsimp only [g] at hξ0; linarith


end OneDimIntegration
end SolveAll.SmallSNRMonotonicity

end

end Papers.small_snr_monotonicity
