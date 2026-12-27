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

public import Papers.small_snr_monotonicity.Part02

/-!
# Noise-Induced Spectral Outliers and Non-Monotonicity in SNR for High-Dimensional Mixture Models
(Part 3)

Part 3 of 17 of the Lean 4 formalization of Hexagon `2612.01055v1`.
-/

namespace Papers.small_snr_monotonicity

@[expose] public section

open Filter Topology
open scoped BigOperators Matrix
namespace SolveAll.SmallSNRMonotonicity
section OneDimIntegration

/-- Fundamental Theorem of Calculus for uniform midpoint Riemann sums. -/
theorem hasRInt_of_hasDerivAt {F f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hFc : ContinuousOn F (Set.Icc a b))
    (hFd : ∀ x ∈ Set.Ioo a b, HasDerivAt F (f x) x) :
    HasRInt f a b (F b - F a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simpa using hasRInt_self f a
  have hba : 0 < b - a := sub_pos.mpr hlt
  have huc : UniformContinuousOn f (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [HasRInt, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_prop⟩ := huc (ε / (2 * (b - a))) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / δ)
  refine ⟨N₀, fun n hn => ?_⟩
  set N : ℝ := (n : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  have hh_lt : (b - a) / N < δ := by
    rw [div_lt_iff₀ hN_pos]
    have h1 : (N₀ : ℝ) < N := by dsimp only [N]; have : (N₀ : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
    have h2 : b - a < (N₀ : ℝ) * δ := (div_lt_iff₀ hδ).mp hN₀
    nlinarith
  let t : ℕ → ℝ := fun k => a + (k : ℝ) * (b - a) / N
  have ht_mem : ∀ k ≤ n + 1, t k ∈ Set.Icc a b := fun k hk => by
    constructor
    · dsimp only [t]; linarith [show 0 ≤ (k : ℝ) * (b - a) / N by positivity]
    · dsimp only [t]
      have hk' : (k : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hk
      have : (k : ℝ) * (b - a) / N ≤ b - a := by rw [div_le_iff₀ hN_pos]; nlinarith
      linarith
  have hmvt : ∀ k : Fin (n + 1), ∃ ξ ∈ Set.Ioo (t k.val) (t (k.val + 1)),
      F (t (k.val + 1)) - F (t k.val) = f ξ * ((b - a) / N) := by
    intro k
    have htk_lt : t k.val < t (k.val + 1) := by
      dsimp only [t]; rw [Nat.cast_add, Nat.cast_one]
      have : (b - a) / N > 0 := by positivity
      have hdiff : a + ((k : ℕ) + 1 : ℝ) * (b - a) / N - (a + (k : ℕ) * (b - a) / N) =
        (b - a) / N := by
        field_simp [hN_pos.ne']; ring
      linarith
    have hsub : Set.Icc (t k.val) (t (k.val + 1)) ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc (ht_mem k.val k.isLt.le).1 (ht_mem (k.val + 1) k.isLt).2
    have hsub_o : Set.Ioo (t k.val) (t (k.val + 1)) ⊆ Set.Ioo a b := fun x hx =>
      ⟨(ht_mem k.val k.isLt.le).1.trans_lt hx.1, hx.2.trans_le (ht_mem (k.val + 1) k.isLt).2⟩
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope_Icc htk_lt (hFc.mono hsub)
      (fun x hx => hFd x (hsub_o hx))
    refine ⟨ξ, hξ, ?_⟩
    have hlen : t (k.val + 1) - t k.val = (b - a) / N := by
      dsimp only [t]; rw [Nat.cast_add, Nat.cast_one]; field_simp [hN_pos.ne']; ring
    rwa [hlen] at hslope
  choose ξ hξ_mem hξ_eq using hmvt
  have htele : F b - F a = ∑ k : Fin (n + 1), (F (t (k.val + 1)) - F (t k.val)) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => F (t (k + 1)) - F (t k)) (n + 1),
      Finset.sum_range_sub (fun k => F (t k)) (n + 1)]
    have ht0 : t 0 = a := by simp [t]
    have htn : t (n + 1) = b := by
      dsimp only [t, N]; rw [Nat.cast_add, Nat.cast_one]; field_simp [hN_pos.ne']; ring
    rw [ht0, htn]
  rw [Real.dist_eq]
  have hdiff_sum : riemannSum f a b n - (F b - F a) =
      ((b - a) / N) * ∑ k : Fin (n + 1),
        (f (a + (((k : ℕ) : ℝ) + 1 / 2) * (b - a) / N) - f (ξ k)) := by
    rw [htele]
    unfold riemannSum
    simp_rw [hξ_eq, ← Finset.sum_mul, Finset.sum_sub_distrib]
    dsimp only [N]; ring
  rw [hdiff_sum, abs_mul, abs_of_pos (by positivity)]
  have hterm_le : ∀ k : Fin (n + 1),
      |f (a + (((k : ℕ) : ℝ) + 1 / 2) * (b - a) / N) - f (ξ k)| ≤ ε / (2 * (b - a)) := by
    intro k
    set m := a + (((k : ℕ) : ℝ) + 1 / 2) * (b - a) / N
    have hm_sub : t k.val ≤ m ∧ m ≤ t (k.val + 1) := by
      dsimp only [t, m]; rw [Nat.cast_add, Nat.cast_one]
      constructor <;> rw [add_le_add_iff_left, div_le_div_iff_of_pos_right hN_pos] <;> nlinarith
    have hm_mem : m ∈ Set.Icc a b := midpoint_mem_Icc hab n k
    have hξ_ab : ξ k ∈ Set.Icc a b :=
      ⟨(ht_mem k.val k.isLt.le).1.trans (hξ_mem k).1.le,
        (hξ_mem k).2.le.trans (ht_mem (k.val + 1) k.isLt).2⟩
    have hdist : dist m (ξ k) < δ := by
      rw [Real.dist_eq]
      have hlen : t (k.val + 1) - t k.val = (b - a) / N := by
        dsimp only [t]; rw [Nat.cast_add, Nat.cast_one]; field_simp [hN_pos.ne']; ring
      have habs : |m - ξ k| ≤ (b - a) / N := by
        rw [abs_le]; constructor <;> linarith [(hξ_mem k).1, (hξ_mem k).2]
      exact habs.trans_lt hh_lt
    exact (hδ_prop m hm_mem (ξ k) hξ_ab hdist).le
  calc (b - a) / N * |∑ k : Fin (n + 1), _|
      ≤ (b - a) / N * ∑ k : Fin (n + 1), |_| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (b - a) / N * ∑ _k : Fin (n + 1), (ε / (2 * (b - a))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hterm_le k) (by positivity)
    _ = ε / 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        dsimp only [N]; field_simp [hN_pos.ne', hba.ne']
    _ < ε := by linarith

/-- Continuity of parameter-dependent integral `x ↦ rInt c d (fun y => H (x, y))` for continuous
`H`. -/
lemma continuousOn_rInt_param {H : ℝ × ℝ → ℝ} {a b c d : ℝ} (_hab : a ≤ b) (hcd : c ≤ d)
    (hH : ContinuousOn H (Set.Icc a b ×ˢ Set.Icc c d)) :
    ContinuousOn (fun x => rInt c d (fun y => H (x, y))) (Set.Icc a b) := by
  have hdc1 : 0 < d - c + 1 := by linarith
  have huc : UniformContinuousOn H (Set.Icc a b ×ˢ Set.Icc c d) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hH
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  obtain ⟨δ, hδ, hδ_prop⟩ := huc (ε / (2 * (d - c + 1))) (by positivity)
  refine ⟨δ, hδ, fun x' hx' hdist => ?_⟩
  rw [Real.dist_eq]
  have h1 : HasRInt (fun y => H (x', y)) c d (rInt c d (fun y => H (x', y))) :=
    hasRInt_rInt (rIntegrable_of_continuousOn hcd
      (hH.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hx', hy⟩))
  have h2 : HasRInt (fun y => H (x, y)) c d (rInt c d (fun y => H (x, y))) :=
    hasRInt_rInt (rIntegrable_of_continuousOn hcd
      (hH.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hx, hy⟩))
  have hbd : ∀ y ∈ Set.Icc c d, |H (x', y) - H (x, y)| ≤ ε / (2 * (d - c + 1)) := fun y hy => by
    have hpd : dist (x', y) (x, y) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist
    exact (hδ_prop (x', y) ⟨hx', hy⟩ (x, y) ⟨hx, hy⟩ hpd).le
  have hle := abs_hasRInt_le_const hcd (hasRInt_sub h1 h2) hbd
  have hlt : (ε / (2 * (d - c + 1))) * (d - c) < ε := by
    have hdc : 0 ≤ d - c := sub_nonneg.mpr hcd
    have hdc1 : (0 : ℝ) < d - c + 1 := by linarith
    have : (ε / (2 * (d - c + 1))) * (d - c) = (ε / 2) * ((d - c) / (d - c + 1)) := by
      field_simp [hdc1.ne']
    rw [this]
    have hfrac : (d - c) / (d - c + 1) < 1 := by rw [div_lt_one hdc1]; linarith
    nlinarith
  exact hle.trans_lt hlt

/-- 2D Fubini theorem on a compact rectangle `[a, b] × [c, d]` for continuous functions. -/
theorem rInt_swap_of_continuousOn {H : ℝ × ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hH : ContinuousOn H (Set.Icc a b ×ˢ Set.Icc c d)) :
    rInt a b (fun x => rInt c d (fun y => H (x, y))) =
      rInt c d (fun y => rInt a b (fun x => H (x, y))) := by
  have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab
  have hdc_nn : 0 ≤ d - c := sub_nonneg.mpr hcd
  have hba1 : 0 < b - a + 1 := by linarith
  have hdc1 : 0 < d - c + 1 := by linarith
  -- Helper: double midpoint Riemann sum converges to outer(inner) for any continuous G on
  -- [u,v]×[s,t]
  have hdouble : ∀ {u v s t : ℝ} (huv : u ≤ v) (hst : s ≤ t) {G : ℝ × ℝ → ℝ}
      (hG : ContinuousOn G (Set.Icc u v ×ˢ Set.Icc s t)),
      Tendsto (fun n : ℕ =>
        ((v - u) / ((n : ℝ) + 1)) * ∑ i : Fin (n + 1),
          ((t - s) / ((n : ℝ) + 1)) * ∑ j : Fin (n + 1),
            G (u + (((i : ℕ) : ℝ) + 1 / 2) * (v - u) / ((n : ℝ) + 1),
               s + (((j : ℕ) : ℝ) + 1 / 2) * (t - s) / ((n : ℝ) + 1)))
        atTop (𝓝 (rInt u v (fun x => rInt s t (fun y => G (x, y))))) := by
    intro u v s t huv hst G hG
    have hvu_nn : 0 ≤ v - u := sub_nonneg.mpr huv
    have hts_nn : 0 ≤ t - s := sub_nonneg.mpr hst
    have hvu1 : 0 < v - u + 1 := by linarith
    have hts1 : 0 < t - s + 1 := by linarith
    have huc : UniformContinuousOn G (Set.Icc u v ×ˢ Set.Icc s t) :=
      (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hG
    rw [Metric.uniformContinuousOn_iff] at huc
    have houter : HasRInt (fun x => rInt s t (fun y => G (x, y))) u v
        (rInt u v (fun x => rInt s t (fun y => G (x, y)))) :=
      hasRInt_rInt (rIntegrable_of_continuousOn huv (continuousOn_rInt_param huv hst hG))
    have hdiff_zero : Tendsto (fun n : ℕ =>
        (((v - u) / ((n : ℝ) + 1)) * ∑ i : Fin (n + 1),
          ((t - s) / ((n : ℝ) + 1)) * ∑ j : Fin (n + 1),
            G (u + (((i : ℕ) : ℝ) + 1 / 2) * (v - u) / ((n : ℝ) + 1),
               s + (((j : ℕ) : ℝ) + 1 / 2) * (t - s) / ((n : ℝ) + 1))) -
          riemannSum (fun x => rInt s t (fun y => G (x, y))) u v n) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδ, hδ_prop⟩ := huc (ε / (2 * (v - u + 1) * (t - s + 1))) (by positivity)
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((t - s) / δ)
      refine ⟨N₀, fun n hn => ?_⟩
      rw [Real.dist_eq, sub_zero]
      have hinner_bd : ∀ x ∈ Set.Icc u v,
          |riemannSum (fun y => G (x, y)) s t n - rInt s t (fun y => G (x, y))| ≤
            (t - s) * (ε / (2 * (v - u + 1) * (t - s + 1))) := by
        intro x hx
        have hIx : HasRInt (fun y => G (x, y)) s t (rInt s t (fun y => G (x, y))) :=
          hasRInt_rInt (rIntegrable_of_continuousOn hst
            (hG.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hx, hy⟩))
        have hstep : ∀ q : ℕ, 0 < q →
            |riemannSum (fun y => G (x, y)) s t n -
              riemannSum (fun y => G (x, y)) s t ((n + 1) * q - 1)| ≤
              (t - s) * (ε / (2 * (v - u + 1) * (t - s + 1))) := by
          intro q hq
          have hn1 : 0 < n + 1 := Nat.succ_pos n
          have hp_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr hn1
          have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
          have hsub := riemannSum_mul_subdiv (fun y => G (x, y)) s t hn1 hq
          rw [show n + 1 - 1 = n by omega] at hsub
          rw [hsub, abs_mul, abs_of_nonneg (by positivity)]
          have hlen_lt : (t - s) / ((n + 1 : ℕ) : ℝ) < δ := by
            rw [div_lt_iff₀ hp_pos]
            have h1 : (N₀ : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ < n + 1)
            have h2 : t - s < (N₀ : ℝ) * δ := (div_lt_iff₀ hδ).mp hN₀
            nlinarith
          have hpt : ∀ (i : Fin (n + 1)) (j : Fin q),
              |G (x, s + (((i : ℕ) : ℝ) + 1 / 2) * (t - s) / ((n + 1 : ℕ) : ℝ)) -
               G (x, s +
                 ((((i : ℕ) * q + (j : ℕ) : ℕ) : ℝ) + 1 / 2) *
                 (t - s) / (((n + 1 : ℕ) : ℝ) * (q : ℝ)))| ≤
                ε / (2 * (v - u + 1) * (t - s + 1)) := by
            intro i j
            set y₁ := s + (((i : ℕ) : ℝ) + 1 / 2) * (t - s) / ((n + 1 : ℕ) : ℝ)
            set y₂ :=
              s + ((((i : ℕ) * q + (j : ℕ) : ℕ) : ℝ) + 1 / 2) *
              (t - s) / (((n + 1 : ℕ) : ℝ) * (q : ℝ))
            have hy₁ : y₁ ∈ Set.Icc s t := by
              simpa [y₁, Nat.cast_add, Nat.cast_one] using midpoint_mem_Icc hst n i
            have hy₂ : y₂ ∈ Set.Icc s t := by
              have hlt_pq : i.val * q + j.val < (n + 1) * q := by
                have hi : i.val + 1 ≤ n + 1 := i.isLt; have hj : j.val < q := j.isLt; nlinarith
              have h1 := midpoint_mem_Icc hst ((n + 1) * q - 1) ⟨i.val * q + j.val, by omega⟩
              have hc' : (((n + 1) * q - 1 : ℕ) : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) * (q : ℝ) := by
                rw [Nat.cast_sub (Nat.mul_pos hn1 hq), Nat.cast_one, Nat.cast_mul]; ring
              simpa [y₂, hc'] using h1
            have hdist_y : dist y₁ y₂ < δ := by
              rw [Real.dist_eq]
              have hdiff : y₁ - y₂ =
                (((q : ℝ) / 2 - ((j : ℕ) : ℝ) - 1 / 2) / (q : ℝ)) *
                ((t - s) / ((n + 1 : ℕ) : ℝ)) := by
                dsimp only [y₁, y₂]
                have hcast : (((i : ℕ) * q + (j : ℕ) : ℕ) : ℝ) =
                  ((i : ℕ) : ℝ) * (q : ℝ) + ((j : ℕ) : ℝ) := by
                  push_cast; rfl
                rw [hcast]
                field_simp [hp_pos.ne', hq_pos.ne']; ring
              rw [hdiff, abs_mul, abs_of_nonneg (div_nonneg hts_nn hp_pos.le)]
              have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
              have hj1 : ((j : ℕ) : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast j.isLt
              have hcoef : |((q : ℝ) / 2 - ((j : ℕ) : ℝ) - 1 / 2) / (q : ℝ)| ≤ 1 := by
                rw [abs_div, abs_of_pos hq_pos, div_le_one hq_pos, abs_le]; constructor <;> linarith
              calc |((q : ℝ) / 2 - ((j : ℕ) : ℝ) - 1 / 2) / (q : ℝ)| * ((t - s) / ((n + 1 : ℕ) : ℝ))
                  ≤ 1 * ((t - s) / ((n + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right hcoef (by
                    positivity)
                _ < δ := by linarith
            have hpd : dist (x, y₁) (x, y₂) < δ := by
              rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hdist_y
            exact (hδ_prop (x, y₁) ⟨hx, hy₁⟩ (x, y₂) ⟨hx, hy₂⟩ hpd).le
          calc (t - s) / (((n + 1 : ℕ) : ℝ) * (q : ℝ)) * |∑ i : Fin (n + 1), ∑ j : Fin q, _|
              ≤ (t - s) / (((n + 1 : ℕ) : ℝ) * (q : ℝ)) * ∑ _i : Fin (n + 1), ∑ _j : Fin q,
                  (ε / (2 * (v - u + 1) * (t - s + 1))) := by
                refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
                    (Finset.sum_le_sum fun j _ => hpt i j))) (by positivity)
            _ = (t - s) * (ε / (2 * (v - u + 1) * (t - s + 1))) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                field_simp [hp_pos.ne', hq_pos.ne']
        have hlim_q : Tendsto (fun q : ℕ =>
            |riemannSum (fun y => G (x, y)) s t n -
              riemannSum (fun y => G (x, y)) s t ((n + 1) * (q + 1) - 1)|)
            atTop (𝓝 |riemannSum (fun y => G (x, y)) s t n - rInt s t (fun y => G (x, y))|) := by
          have htq :
            Tendsto (fun q : ℕ => riemannSum (fun y => G (x, y)) s t ((n + 1) * (q + 1) - 1))
              atTop (𝓝 (rInt s t (fun y => G (x, y)))) :=
            hIx.comp (tendsto_atTop_atTop.mpr fun B => ⟨B, fun q hq => by
              have : (n + 1) * (q + 1) ≥ q + 1 := Nat.le_mul_of_pos_left _ (Nat.succ_pos n); omega⟩)
          exact continuous_abs.continuousAt.tendsto.comp (tendsto_const_nhds.sub htq)
        exact le_of_tendsto hlim_q (Eventually.of_forall fun q => hstep (q + 1) (Nat.succ_pos q))
      have hsub_eq :
          (((v - u) / ((n : ℝ) + 1)) * ∑ i : Fin (n + 1),
            ((t - s) / ((n : ℝ) + 1)) * ∑ j : Fin (n + 1),
              G (u + (((i : ℕ) : ℝ) + 1 / 2) * (v - u) / ((n : ℝ) + 1),
                 s + (((j : ℕ) : ℝ) + 1 / 2) * (t - s) / ((n : ℝ) + 1))) -
            riemannSum (fun x => rInt s t (fun y => G (x, y))) u v n =
          ((v - u) / ((n : ℝ) + 1)) * ∑ i : Fin (n + 1),
            (riemannSum (fun y =>
              G (u + (((i : ℕ) : ℝ) + 1 / 2) * (v - u) / ((n : ℝ) + 1), y)) s t n -
              rInt s t (fun y => G (u + (((i : ℕ) : ℝ) + 1 / 2) * (v - u) / ((n : ℝ) + 1), y))) :=
                by
        unfold riemannSum; rw [← mul_sub, ← Finset.sum_sub_distrib]
      rw [hsub_eq, abs_mul, abs_of_nonneg (by positivity)]
      calc (v - u) / ((n : ℝ) + 1) * |∑ i : Fin (n + 1), _|
          ≤ (v - u) / ((n : ℝ) + 1) * ∑ _i : Fin (n + 1),
              ((t - s) * (ε / (2 * (v - u + 1) * (t - s + 1)))) := by
            refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ => hinner_bd _ (midpoint_mem_Icc huv n i))) (by positivity)
        _ = (ε / 2) * ((v - u) / (v - u + 1)) * ((t - s) / (t - s + 1)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_add, Nat.cast_one]
            have hn_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hn_ne, hvu1.ne', hts1.ne']
        _ < ε := by
            have h1 : (v - u) / (v - u + 1) ≤ 1 := (div_le_one hvu1).mpr (by linarith)
            have h2 : (t - s) / (t - s + 1) ≤ 1 := (div_le_one hts1).mpr (by linarith)
            have h1nn : 0 ≤ (v - u) / (v - u + 1) := by positivity
            have h2nn : 0 ≤ (t - s) / (t - s + 1) := by positivity
            have hprod : ((v - u) / (v - u + 1)) * ((t - s) / (t - s + 1)) ≤ 1 := by nlinarith
            nlinarith
    have hsum := hdiff_zero.add houter
    simpa using hsum
  have hS_lhs := hdouble hab hcd hH
  let H' : ℝ × ℝ → ℝ := fun p => H (p.2, p.1)
  have hH' : ContinuousOn H' (Set.Icc c d ×ˢ Set.Icc a b) :=
    hH.comp continuous_swap.continuousOn fun p hp => ⟨hp.2, hp.1⟩
  have hS_rhs := hdouble hcd hab hH'
  have hS_eq : (fun n : ℕ =>
        ((b - a) / ((n : ℝ) + 1)) * ∑ i : Fin (n + 1),
          ((d - c) / ((n : ℝ) + 1)) * ∑ j : Fin (n + 1),
            H (a + (((i : ℕ) : ℝ) + 1 / 2) * (b - a) / ((n : ℝ) + 1),
               c + (((j : ℕ) : ℝ) + 1 / 2) * (d - c) / ((n : ℝ) + 1))) =
      fun n : ℕ =>
        ((d - c) / ((n : ℝ) + 1)) * ∑ j : Fin (n + 1),
          ((b - a) / ((n : ℝ) + 1)) * ∑ i : Fin (n + 1),
            H' (c + (((j : ℕ) : ℝ) + 1 / 2) * (d - c) / ((n : ℝ) + 1),
                a + (((i : ℕ) : ℝ) + 1 / 2) * (b - a) / ((n : ℝ) + 1)) := by
    ext n; dsimp only [H']
    simp_rw [← Finset.mul_sum]
    rw [← mul_assoc, ← mul_assoc, mul_comm ((b - a) / ((n : ℝ) + 1)), Finset.sum_comm]
  rw [hS_eq] at hS_lhs
  exact tendsto_nhds_unique hS_lhs hS_rhs

/-! ### Complex 1D Riemann Integral and C¹ Cauchy Rectangle Theorem -/

/-- Auxiliary definition `cRInt`. -/
noncomputable def cRInt (a b : ℝ) (f : ℝ → Cx) : Cx :=
  ⟨rInt a b (fun x => (f x).re), rInt a b (fun x => (f x).im)⟩

lemma cRInt_add {a b : ℝ} {f g : ℝ → Cx}
    (hf1 : RIntegrable (fun x => (f x).re) a b) (hf2 : RIntegrable (fun x => (f x).im) a b)
    (hg1 : RIntegrable (fun x => (g x).re) a b) (hg2 : RIntegrable (fun x => (g x).im) a b) :
    cRInt a b (fun x => f x + g x) = cRInt a b f + cRInt a b g := by
  ext
  · exact rInt_eq_of_hasRInt (hasRInt_add (hasRInt_rInt hf1) (hasRInt_rInt hg1))
  · exact rInt_eq_of_hasRInt (hasRInt_add (hasRInt_rInt hf2) (hasRInt_rInt hg2))

lemma cRInt_sub {a b : ℝ} {f g : ℝ → Cx}
    (hf1 : RIntegrable (fun x => (f x).re) a b) (hf2 : RIntegrable (fun x => (f x).im) a b)
    (hg1 : RIntegrable (fun x => (g x).re) a b) (hg2 : RIntegrable (fun x => (g x).im) a b) :
    cRInt a b (fun x => f x - g x) = cRInt a b f - cRInt a b g := by
  ext
  · exact rInt_eq_of_hasRInt (hasRInt_sub (hasRInt_rInt hf1) (hasRInt_rInt hg1))
  · exact rInt_eq_of_hasRInt (hasRInt_sub (hasRInt_rInt hf2) (hasRInt_rInt hg2))

lemma cRInt_const_mul {a b : ℝ} (c : Cx) {f : ℝ → Cx}
    (hf1 : RIntegrable (fun x => (f x).re) a b) (hf2 : RIntegrable (fun x => (f x).im) a b) :
    cRInt a b (fun x => c * f x) = c * cRInt a b f := by
  ext
  · simp only [cRInt, Cx.mul_re]
    exact rInt_eq_of_hasRInt (hasRInt_sub (hasRInt_const_mul c.re (hasRInt_rInt hf1))
      (hasRInt_const_mul c.im (hasRInt_rInt hf2)))
  · simp only [cRInt, Cx.mul_im]
    exact rInt_eq_of_hasRInt (hasRInt_add (hasRInt_const_mul c.re (hasRInt_rInt hf2))
      (hasRInt_const_mul c.im (hasRInt_rInt hf1)))

lemma abs_cRInt_le_const {a b M : ℝ} {f : ℝ → Cx} (hab : a ≤ b)
    (hf1 : RIntegrable (fun x => (f x).re) a b) (hf2 : RIntegrable (fun x => (f x).im) a b)
    (hM : ∀ x ∈ Set.Icc a b, (f x).abs ≤ M) : (cRInt a b f).abs ≤ M * (b - a) := by
  -- Use complex midpoint sum bound directly!
  have hMnn : 0 ≤ M := by
    have h0 := hM a ⟨le_rfl, hab⟩
    exact (Cx.abs_nonneg _).trans h0
  have h1 : Tendsto (fun n => (⟨riemannSum (fun x => (f x).re) a b n,
      riemannSum (fun x => (f x).im) a b n⟩ : Cx).abs) atTop (𝓝 (cRInt a b f).abs) := by
    unfold Cx.abs Cx.normSq cRInt
    have t1 := hasRInt_rInt hf1
    have t2 := hasRInt_rInt hf2
    exact Real.continuous_sqrt.continuousAt.tendsto.comp ((t1.pow 2).add (t2.pow 2))
  refine le_of_tendsto h1 (Eventually.of_forall fun n => ?_)
  set zsum : Cx := ∑ k : Fin (n + 1), f (a + (((k : ℕ) : ℝ) + 1 / 2) * (b - a) / ((n : ℝ) + 1))
  have hzeq : (⟨riemannSum (fun x => (f x).re) a b n, riemannSum (fun x => (f x).im) a b n⟩ : Cx) =
      Cx.ofReal ((b - a) / ((n : ℝ) + 1)) * zsum := by
    ext
    · simp only [riemannSum, zsum, Cx.mul_re, Cx.ofReal_re, Cx.ofReal_im, zero_mul, sub_zero,
        Cx.sum_re]
    · simp only [riemannSum, zsum, Cx.mul_im, Cx.ofReal_re, Cx.ofReal_im, zero_mul, add_zero,
        Cx.sum_im]
  rw [hzeq, Cx.abs_mul, Cx.abs_ofReal, abs_of_nonneg (by positivity [sub_nonneg.mpr hab])]
  calc (b - a) / ((n : ℝ) + 1) * zsum.abs
      ≤ (b - a) / ((n : ℝ) + 1) * ∑ k : Fin (n + 1),
          (f (a + (((k : ℕ) : ℝ) + 1 / 2) * (b - a) / ((n : ℝ) + 1))).abs :=
        mul_le_mul_of_nonneg_left (Cx.abs_sum_le _ _) (by positivity [sub_nonneg.mpr hab])
    _ ≤ (b - a) / ((n : ℝ) + 1) * ∑ _k : Fin (n + 1), M :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hM _ (midpoint_mem_Icc hab n k))
          (by positivity [sub_nonneg.mpr hab])
    _ = M * (b - a) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        have hn_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hn_ne]

/-- Complex differentiability predicate for `H : Cx → Cx` at `z` with derivative `d`. -/
def HasCxDerivAt (H : Cx → Cx) (d z : Cx) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ w : Cx, (w - z).abs < δ →
    (H w - H z - d * (w - z)).abs ≤ ε * (w - z).abs

lemma hasCxDerivAt_to_partial_x {H : Cx → Cx} {d : Cx} {x y : ℝ}
    (h : HasCxDerivAt H d ⟨x, y⟩) :
    HasDerivAt (fun t => (H ⟨t, y⟩).re) d.re x ∧ HasDerivAt (fun t => (H ⟨t, y⟩).im) d.im x := by
  have hre : HasDerivAt (fun t => (H ⟨t, y⟩).re) d.re x := by
    rw [hasDerivAt_iff_tendsto, Metric.tendsto_nhds_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hprop⟩ := h (ε / 2) (by positivity)
    refine ⟨δ, hδ, fun t ht => ?_⟩
    rw [Real.dist_eq] at ht ⊢; rw [sub_zero]
    by_cases htx : t = x
    · subst htx; simpa using hε
    have hdx : (⟨t, y⟩ - ⟨x, y⟩ : Cx).abs = |t - x| := by
      have : (⟨t, y⟩ - ⟨x, y⟩ : Cx) = Cx.ofReal (t - x) := by ext <;> simp
      rw [this, Cx.abs_ofReal]
    have hbd := hprop ⟨t, y⟩ (by rwa [hdx])
    have hsub : (H ⟨t, y⟩ - H ⟨x, y⟩ - d * (⟨t, y⟩ - ⟨x, y⟩)).re =
        (H ⟨t, y⟩).re - (H ⟨x, y⟩).re - (t - x) * d.re := by
      simp only [Cx.sub_re, Cx.mul_re, Cx.sub_im, sub_self, mul_zero, sub_zero]; ring
    have hle : |(H ⟨t, y⟩).re - (H ⟨x, y⟩).re - (t - x) * d.re| ≤ (ε / 2) * |t - x| := by
      rw [← hsub]; exact (Cx.abs_re_le _).trans (by rwa [hdx] at hbd)
    rw [abs_of_nonneg (by positivity)]
    simp only [smul_eq_mul, Real.norm_eq_abs]
    have hne : |t - x| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr htx)
    calc |t - x|⁻¹ * |(H ⟨t, y⟩).re - (H ⟨x, y⟩).re - (t - x) * d.re|
        ≤ |t - x|⁻¹ * ((ε / 2) * |t - x|) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ε / 2 := by field_simp [hne]
      _ < ε := by linarith
  have him : HasDerivAt (fun t => (H ⟨t, y⟩).im) d.im x := by
    rw [hasDerivAt_iff_tendsto, Metric.tendsto_nhds_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hprop⟩ := h (ε / 2) (by positivity)
    refine ⟨δ, hδ, fun t ht => ?_⟩
    rw [Real.dist_eq] at ht ⊢; rw [sub_zero]
    by_cases htx : t = x
    · subst htx; simpa using hε
    have hdx : (⟨t, y⟩ - ⟨x, y⟩ : Cx).abs = |t - x| := by
      have : (⟨t, y⟩ - ⟨x, y⟩ : Cx) = Cx.ofReal (t - x) := by ext <;> simp
      rw [this, Cx.abs_ofReal]
    have hbd := hprop ⟨t, y⟩ (by rwa [hdx])
    have hsub : (H ⟨t, y⟩ - H ⟨x, y⟩ - d * (⟨t, y⟩ - ⟨x, y⟩)).im =
        (H ⟨t, y⟩).im - (H ⟨x, y⟩).im - (t - x) * d.im := by
      simp only [Cx.sub_im, Cx.mul_im, Cx.sub_re, sub_self, mul_zero, zero_add]; ring
    have hle : |(H ⟨t, y⟩).im - (H ⟨x, y⟩).im - (t - x) * d.im| ≤ (ε / 2) * |t - x| := by
      rw [← hsub]; exact (Cx.abs_im_le _).trans (by rwa [hdx] at hbd)
    rw [abs_of_nonneg (by positivity)]
    simp only [smul_eq_mul, Real.norm_eq_abs]
    have hne : |t - x| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr htx)
    calc |t - x|⁻¹ * |(H ⟨t, y⟩).im - (H ⟨x, y⟩).im - (t - x) * d.im|
        ≤ |t - x|⁻¹ * ((ε / 2) * |t - x|) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ε / 2 := by field_simp [hne]
      _ < ε := by linarith
  exact ⟨hre, him⟩

lemma hasCxDerivAt_to_partial_y {H : Cx → Cx} {d : Cx} {x y : ℝ}
    (h : HasCxDerivAt H d ⟨x, y⟩) :
    HasDerivAt (fun s => (H ⟨x, s⟩).re) (-d.im) y ∧ HasDerivAt (fun s => (H ⟨x, s⟩).im) d.re y := by
  have hre : HasDerivAt (fun s => (H ⟨x, s⟩).re) (-d.im) y := by
    rw [hasDerivAt_iff_tendsto, Metric.tendsto_nhds_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hprop⟩ := h (ε / 2) (by positivity)
    refine ⟨δ, hδ, fun s hs => ?_⟩
    rw [Real.dist_eq] at hs ⊢; rw [sub_zero]
    by_cases hsy : s = y
    · subst hsy; simpa using hε
    have hdy : (⟨x, s⟩ - ⟨x, y⟩ : Cx).abs = |s - y| := by
      have : (⟨x, s⟩ - ⟨x, y⟩ : Cx) = Cx.I * Cx.ofReal (s - y) := by ext <;> simp
      rw [this, Cx.abs_mul, Cx.abs_ofReal]
      have hI : Cx.I.abs = 1 := by simp [Cx.abs, Cx.normSq]
      rw [hI, one_mul]
    have hbd := hprop ⟨x, s⟩ (by rwa [hdy])
    have hsub : (H ⟨x, s⟩ - H ⟨x, y⟩ - d * (⟨x, s⟩ - ⟨x, y⟩)).re =
        (H ⟨x, s⟩).re - (H ⟨x, y⟩).re - (s - y) * (-d.im) := by
      simp only [Cx.sub_re, Cx.mul_re, Cx.sub_im, sub_self, mul_zero, zero_sub]; ring
    have hle : |(H ⟨x, s⟩).re - (H ⟨x, y⟩).re - (s - y) * (-d.im)| ≤ (ε / 2) * |s - y| := by
      rw [← hsub]; exact (Cx.abs_re_le _).trans (by rwa [hdy] at hbd)
    rw [abs_of_nonneg (by positivity)]
    simp only [smul_eq_mul, Real.norm_eq_abs]
    have hne : |s - y| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hsy)
    calc |s - y|⁻¹ * |(H ⟨x, s⟩).re - (H ⟨x, y⟩).re - (s - y) * (-d.im)|
        ≤ |s - y|⁻¹ * ((ε / 2) * |s - y|) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ε / 2 := by field_simp [hne]
      _ < ε := by linarith
  have him : HasDerivAt (fun s => (H ⟨x, s⟩).im) d.re y := by
    rw [hasDerivAt_iff_tendsto, Metric.tendsto_nhds_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hprop⟩ := h (ε / 2) (by positivity)
    refine ⟨δ, hδ, fun s hs => ?_⟩
    rw [Real.dist_eq] at hs ⊢; rw [sub_zero]
    by_cases hsy : s = y
    · subst hsy; simpa using hε
    have hdy : (⟨x, s⟩ - ⟨x, y⟩ : Cx).abs = |s - y| := by
      have : (⟨x, s⟩ - ⟨x, y⟩ : Cx) = Cx.I * Cx.ofReal (s - y) := by ext <;> simp
      rw [this, Cx.abs_mul, Cx.abs_ofReal]
      have hI : Cx.I.abs = 1 := by simp [Cx.abs, Cx.normSq]
      rw [hI, one_mul]
    have hbd := hprop ⟨x, s⟩ (by rwa [hdy])
    have hsub : (H ⟨x, s⟩ - H ⟨x, y⟩ - d * (⟨x, s⟩ - ⟨x, y⟩)).im =
        (H ⟨x, s⟩).im - (H ⟨x, y⟩).im - (s - y) * d.re := by
      simp only [Cx.sub_im, Cx.mul_im, Cx.sub_re, sub_self, mul_zero, add_zero]; ring
    have hle : |(H ⟨x, s⟩).im - (H ⟨x, y⟩).im - (s - y) * d.re| ≤ (ε / 2) * |s - y| := by
      rw [← hsub]; exact (Cx.abs_im_le _).trans (by rwa [hdy] at hbd)
    rw [abs_of_nonneg (by positivity)]
    simp only [smul_eq_mul, Real.norm_eq_abs]
    have hne : |s - y| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hsy)
    calc |s - y|⁻¹ * |(H ⟨x, s⟩).im - (H ⟨x, y⟩).im - (s - y) * d.re|
        ≤ |s - y|⁻¹ * ((ε / 2) * |s - y|) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ε / 2 := by field_simp [hne]
      _ < ε := by linarith
  exact ⟨hre, him⟩

/-- C¹ Cauchy Rectangle Theorem proved in 15 lines from 2D Fubini + 1D FTC. -/
theorem cauchy_rect_eq_zero {H H' : Cx → Cx} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hHre : ContinuousOn (fun p : ℝ × ℝ => (H ⟨p.1, p.2⟩).re) (Set.Icc a b ×ˢ Set.Icc c d))
    (hHim : ContinuousOn (fun p : ℝ × ℝ => (H ⟨p.1, p.2⟩).im) (Set.Icc a b ×ˢ Set.Icc c d))
    (hH're : ContinuousOn (fun p : ℝ × ℝ => (H' ⟨p.1, p.2⟩).re) (Set.Icc a b ×ˢ Set.Icc c d))
    (hH'im : ContinuousOn (fun p : ℝ × ℝ => (H' ⟨p.1, p.2⟩).im) (Set.Icc a b ×ˢ Set.Icc c d))
    (hderiv : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, HasCxDerivAt H (H' ⟨x, y⟩) ⟨x, y⟩) :
    cRInt a b (fun x => H ⟨x, c⟩) - cRInt a b (fun x => H ⟨x, d⟩) +
      Cx.I * cRInt c d (fun y => H ⟨b, y⟩) - Cx.I * cRInt c d (fun y => H ⟨a, y⟩) = 0 := by
  -- Real part of LHS = ∫_a^b (Re H(x,c) - Re H(x,d)) dx - ∫_c^d (Im H(b,y) - Im H(a,y)) dy
  -- By FTC: Re H(x,d) - Re H(x,c) = ∫_c^d (-Im H'(x,y)) dy, and Im H(b,y) - Im H(a,y) = ∫_a^b Im
  -- H'(x,y) dx
  have h1 : ∀ x ∈ Set.Icc a b,
      rInt c d (fun y => (H' ⟨x, y⟩).im) = -((H ⟨x, d⟩).re - (H ⟨x, c⟩).re) := by
    intro x hx
    have hftc := hasRInt_of_hasDerivAt hcd
      (hH'im.neg.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hx, hy⟩)
      (hHre.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hx, hy⟩)
      (fun y hy => (hasCxDerivAt_to_partial_y (hderiv x hx y (Set.Ioo_subset_Icc_self hy))).1)
    have hneg := hasRInt_neg hftc
    simpa using rInt_eq_of_hasRInt hneg
  have h2 : ∀ y ∈ Set.Icc c d,
      rInt a b (fun x => (H' ⟨x, y⟩).im) = (H ⟨b, y⟩).im - (H ⟨a, y⟩).im := by
    intro y hy
    have hftc := hasRInt_of_hasDerivAt hab
      (hH'im.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, hy⟩)
      (hHim.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, hy⟩)
      (fun x hx => (hasCxDerivAt_to_partial_x (hderiv x (Set.Ioo_subset_Icc_self hx) y hy)).2)
    exact rInt_eq_of_hasRInt hftc
  have h3 : ∀ x ∈ Set.Icc a b,
      rInt c d (fun y => (H' ⟨x, y⟩).re) = (H ⟨x, d⟩).im - (H ⟨x, c⟩).im := by
    intro x hx
    have hftc := hasRInt_of_hasDerivAt hcd
      (hH're.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hx, hy⟩)
      (hHim.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hx, hy⟩)
      (fun y hy => (hasCxDerivAt_to_partial_y (hderiv x hx y (Set.Ioo_subset_Icc_self hy))).2)
    exact rInt_eq_of_hasRInt hftc
  have h4 : ∀ y ∈ Set.Icc c d,
      rInt a b (fun x => (H' ⟨x, y⟩).re) = (H ⟨b, y⟩).re - (H ⟨a, y⟩).re := by
    intro y hy
    have hftc := hasRInt_of_hasDerivAt hab
      (hH're.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, hy⟩)
      (hHre.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, hy⟩)
      (fun x hx => (hasCxDerivAt_to_partial_x (hderiv x (Set.Ioo_subset_Icc_self hx) y hy)).1)
    exact rInt_eq_of_hasRInt hftc
  have hfub_im := rInt_swap_of_continuousOn hab hcd hH'im
  have hfub_re := rInt_swap_of_continuousOn hab hcd hH're
  have hint_hc_re : RIntegrable (fun x => (H ⟨x, c⟩).re) a b :=
    rIntegrable_of_continuousOn hab
      (hHre.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, le_rfl, hcd⟩)
  have hint_hd_re : RIntegrable (fun x => (H ⟨x, d⟩).re) a b :=
    rIntegrable_of_continuousOn hab
      (hHre.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, hcd, le_rfl⟩)
  have hint_hc_im : RIntegrable (fun x => (H ⟨x, c⟩).im) a b :=
    rIntegrable_of_continuousOn hab
      (hHim.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, le_rfl, hcd⟩)
  have hint_hd_im : RIntegrable (fun x => (H ⟨x, d⟩).im) a b :=
    rIntegrable_of_continuousOn hab
      (hHim.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, hcd, le_rfl⟩)
  have hint_hb_re : RIntegrable (fun y => (H ⟨b, y⟩).re) c d :=
    rIntegrable_of_continuousOn hcd
      (hHre.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨⟨hab, le_rfl⟩, hy⟩)
  have hint_ha_re : RIntegrable (fun y => (H ⟨a, y⟩).re) c d :=
    rIntegrable_of_continuousOn hcd
      (hHre.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨⟨le_rfl, hab⟩, hy⟩)
  have hint_hb_im : RIntegrable (fun y => (H ⟨b, y⟩).im) c d :=
    rIntegrable_of_continuousOn hcd
      (hHim.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨⟨hab, le_rfl⟩, hy⟩)
  have hint_ha_im : RIntegrable (fun y => (H ⟨a, y⟩).im) c d :=
    rIntegrable_of_continuousOn hcd
      (hHim.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨⟨le_rfl, hab⟩, hy⟩)
  have hL_im : rInt a b (fun x => rInt c d (fun y => (H' ⟨x, y⟩).im)) =
      rInt a b (fun x => (H ⟨x, c⟩).re) - rInt a b (fun x => (H ⟨x, d⟩).re) := by
    have heq := hasRInt_congr hab (g := fun x => rInt c d (fun y => (H' ⟨x, y⟩).im)) (fun x hx => by
      have h1x := h1 x (Set.Ioo_subset_Icc_self hx)
      linarith) (hasRInt_sub (hasRInt_rInt hint_hc_re) (hasRInt_rInt hint_hd_re))
    exact rInt_eq_of_hasRInt heq
  have hR_im : rInt c d (fun y => rInt a b (fun x => (H' ⟨x, y⟩).im)) =
      rInt c d (fun y => (H ⟨b, y⟩).im) - rInt c d (fun y => (H ⟨a, y⟩).im) := by
    have heq := hasRInt_congr hcd (fun y hy => (h2 y (Set.Ioo_subset_Icc_self hy)).symm)
      (hasRInt_sub (hasRInt_rInt hint_hb_im) (hasRInt_rInt hint_ha_im))
    exact rInt_eq_of_hasRInt heq
  have hL_re : rInt a b (fun x => rInt c d (fun y => (H' ⟨x, y⟩).re)) =
      rInt a b (fun x => (H ⟨x, d⟩).im) - rInt a b (fun x => (H ⟨x, c⟩).im) := by
    have heq := hasRInt_congr hab (fun x hx => (h3 x (Set.Ioo_subset_Icc_self hx)).symm)
      (hasRInt_sub (hasRInt_rInt hint_hd_im) (hasRInt_rInt hint_hc_im))
    exact rInt_eq_of_hasRInt heq
  have hR_re : rInt c d (fun y => rInt a b (fun x => (H' ⟨x, y⟩).re)) =
      rInt c d (fun y => (H ⟨b, y⟩).re) - rInt c d (fun y => (H ⟨a, y⟩).re) := by
    have heq := hasRInt_congr hcd (fun y hy => (h4 y (Set.Ioo_subset_Icc_self hy)).symm)
      (hasRInt_sub (hasRInt_rInt hint_hb_re) (hasRInt_rInt hint_ha_re))
    exact rInt_eq_of_hasRInt heq
  ext
  · simp only [cRInt, Cx.sub_re, Cx.add_re, Cx.mul_re, Cx.I_re, Cx.I_im, zero_mul, one_mul,
      zero_sub, Cx.zero_re]
    linarith [hL_im, hR_im, hfub_im]
  · simp only [cRInt, Cx.sub_im, Cx.add_im, Cx.mul_im, Cx.I_re, Cx.I_im, zero_mul, one_mul,
      Cx.zero_im]
    linarith [hL_re, hR_re, hfub_re]

/-- Cauchy Rectangle Theorem with one removable interior singularity `z₀ = ⟨x₀, y₀⟩`. -/
theorem cauchy_rect_eq_zero_off_point {H H' : Cx → Cx} {a b c d x₀ y₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo a b) (hy₀ : y₀ ∈ Set.Ioo c d)
    (hHre : ContinuousOn (fun p : ℝ × ℝ => (H ⟨p.1, p.2⟩).re) (Set.Icc a b ×ˢ Set.Icc c d))
    (hHim : ContinuousOn (fun p : ℝ × ℝ => (H ⟨p.1, p.2⟩).im) (Set.Icc a b ×ˢ Set.Icc c d))
    (hH're :
      ContinuousOn (fun p : ℝ × ℝ =>
      (H' ⟨p.1, p.2⟩).re) ((Set.Icc a b ×ˢ Set.Icc c d) \ {(x₀, y₀)}))
    (hH'im :
      ContinuousOn (fun p : ℝ × ℝ =>
      (H' ⟨p.1, p.2⟩).im) ((Set.Icc a b ×ˢ Set.Icc c d) \ {(x₀, y₀)}))
    (hderiv : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, (x, y) ≠ (x₀, y₀) →
      HasCxDerivAt H (H' ⟨x, y⟩) ⟨x, y⟩) :
    cRInt a b (fun x => H ⟨x, c⟩) - cRInt a b (fun x => H ⟨x, d⟩) +
      Cx.I * cRInt c d (fun y => H ⟨b, y⟩) - Cx.I * cRInt c d (fun y => H ⟨a, y⟩) = 0 := by
  have hab : a ≤ b := (hx₀.1.trans hx₀.2).le
  have hcd : c ≤ d := (hy₀.1.trans hy₀.2).le
  -- Bound |H| ≤ M on the compact rectangle
  obtain ⟨M1, hM1⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hHre
  obtain ⟨M2, hM2⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hHim
  set M : ℝ := max M1 0 + max M2 0 + 1
  have hM_pos : 0 < M := by positivity
  have hH_bd : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, (H ⟨x, y⟩).abs ≤ M := fun x hx y hy => by
    have hr := hM1 (x, y) ⟨hx, hy⟩; rw [Real.norm_eq_abs] at hr
    have hi := hM2 (x, y) ⟨hx, hy⟩; rw [Real.norm_eq_abs] at hi
    have hsq : (H ⟨x, y⟩).normSq ≤ M ^ 2 := by
      unfold Cx.normSq
      have h1 : |(H ⟨x, y⟩).re| ≤ max M1 0 := hr.trans (le_max_left _ _)
      have h2 : |(H ⟨x, y⟩).im| ≤ max M2 0 := hi.trans (le_max_left _ _)
      have h1' : (H ⟨x, y⟩).re ^ 2 ≤ (max M1 0) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h2' : (H ⟨x, y⟩).im ^ 2 ≤ (max M2 0) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      nlinarith [le_max_right M1 0, le_max_right M2 0]
    exact Real.sqrt_le_iff.mpr ⟨hM_pos.le, hsq⟩
  set B := cRInt a b (fun x => H ⟨x, c⟩) - cRInt a b (fun x => H ⟨x, d⟩) +
      Cx.I * cRInt c d (fun y => H ⟨b, y⟩) - Cx.I * cRInt c d (fun y => H ⟨a, y⟩)
  -- For every small ε > 0, split into 4 sub-rectangles avoiding (x₀, y₀) to prove B.abs ≤ 8 * M *
  -- ε!
  have hsmall : ∀ ε > 0, ε < min (min (x₀ - a) (b - x₀)) (min (y₀ - c) (d - y₀)) →
      B.abs ≤ 8 * M * ε := by
    intro ε hε hε_lt
    have hx1 : a < x₀ - ε := by
      linarith [hε_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))]
    have hx2 : x₀ + ε < b := by
      linarith [hε_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))]
    have hy1 : c < y₀ - ε := by
      linarith [hε_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))]
    have hy2 : y₀ + ε < d := by
      linarith [hε_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))]
    -- Helper to apply cauchy_rect_eq_zero on any sub-rectangle avoiding (x₀, y₀)
    have hrect : ∀ a' b' c' d', a ≤ a' → a' ≤ b' → b' ≤ b → c ≤ c' → c' ≤ d' → d' ≤ d →
        (∀ x ∈ Set.Icc a' b', ∀ y ∈ Set.Icc c' d', (x, y) ≠ (x₀, y₀)) →
        cRInt a' b' (fun x => H ⟨x, c'⟩) - cRInt a' b' (fun x => H ⟨x, d'⟩) +
          Cx.I * cRInt c' d' (fun y => H ⟨b', y⟩) - Cx.I * cRInt c' d' (fun y => H ⟨a', y⟩) = 0 :=
            by
      intro a' b' c' d' ha' hab' hb' hc' hcd' hd' havoid
      have hsub : Set.Icc a' b' ×ˢ Set.Icc c' d' ⊆ Set.Icc a b ×ˢ Set.Icc c d :=
        Set.prod_mono (Set.Icc_subset_Icc ha' hb') (Set.Icc_subset_Icc hc' hd')
      have hsub_diff : Set.Icc a' b' ×ˢ Set.Icc c' d' ⊆ (Set.Icc a b ×ˢ Set.Icc c d) \ {(x₀, y₀)} :=
        fun p hp =>
          ⟨hsub hp, by intro heq; exact havoid p.1 hp.1 p.2 hp.2 (Set.mem_singleton_iff.mp heq)⟩
      exact cauchy_rect_eq_zero hab' hcd' (hHre.mono hsub) (hHim.mono hsub)
        (hH're.mono hsub_diff) (hH'im.mono hsub_diff)
        (fun x hx y hy =>
          hderiv x (Set.Icc_subset_Icc ha' hb' hx) y (Set.Icc_subset_Icc hc' hd' hy)
          (havoid x hx y hy))
    have hLeft := hrect a (x₀ - ε) c d le_rfl hx1.le (by linarith) le_rfl hcd le_rfl
      (fun x hx _ _ heq => by have := congrArg Prod.fst heq; linarith [hx.2])
    have hRight := hrect (x₀ + ε) b c d (by linarith) hx2.le le_rfl le_rfl hcd le_rfl
      (fun x hx _ _ heq => by have := congrArg Prod.fst heq; linarith [hx.1])
    have hBot := hrect (x₀ - ε) (x₀ + ε) c (y₀ - ε) hx1.le (by linarith) hx2.le le_rfl hy1.le (by
      linarith)
      (fun _ _ y hy heq => by have := congrArg Prod.snd heq; linarith [hy.2])
    have hTop := hrect (x₀ - ε) (x₀ + ε) (y₀ + ε) d hx1.le (by linarith) hx2.le (by
      linarith) hy2.le le_rfl
      (fun _ _ y hy heq => by have := congrArg Prod.snd heq; linarith [hy.1])
    -- Split the outer horizontal and vertical integrals at x₀-ε, x₀+ε and y₀-ε, y₀+ε
    have hsplit_x : ∀ y ∈ Set.Icc c d,
        cRInt a b (fun x => H ⟨x, y⟩) =
          cRInt a (x₀ - ε) (fun x => H ⟨x, y⟩) +
          cRInt (x₀ - ε) (x₀ + ε) (fun x => H ⟨x, y⟩) +
          cRInt (x₀ + ε) b (fun x => H ⟨x, y⟩) := by
      intro y hy
      have hc1 : ContinuousOn (fun x => (H ⟨x, y⟩).re) (Set.Icc a b) :=
        hHre.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, hy⟩
      have hc2 : ContinuousOn (fun x => (H ⟨x, y⟩).im) (Set.Icc a b) :=
        hHim.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, hy⟩
      ext
      · simp only [cRInt, Cx.add_re]
        rw [rInt_add_adjacent_of_continuousOn hx1.le (by
          linarith) (hc1.mono (Set.Icc_subset_Icc_right hx2.le)),
          rInt_add_adjacent_of_continuousOn (by linarith) hx2.le hc1]
      · simp only [cRInt, Cx.add_im]
        rw [rInt_add_adjacent_of_continuousOn hx1.le (by
          linarith) (hc2.mono (Set.Icc_subset_Icc_right hx2.le)),
          rInt_add_adjacent_of_continuousOn (by linarith) hx2.le hc2]
    have hsplit_y : ∀ x ∈ Set.Icc a b,
        cRInt c d (fun y => H ⟨x, y⟩) =
          cRInt c (y₀ - ε) (fun y => H ⟨x, y⟩) +
          cRInt (y₀ - ε) (y₀ + ε) (fun y => H ⟨x, y⟩) +
          cRInt (y₀ + ε) d (fun y => H ⟨x, y⟩) := by
      intro x hx
      have hc1 : ContinuousOn (fun y => (H ⟨x, y⟩).re) (Set.Icc c d) :=
        hHre.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hx, hy⟩
      have hc2 : ContinuousOn (fun y => (H ⟨x, y⟩).im) (Set.Icc c d) :=
        hHim.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hx, hy⟩
      ext
      · simp only [cRInt, Cx.add_re]
        rw [rInt_add_adjacent_of_continuousOn hy1.le (by
          linarith) (hc1.mono (Set.Icc_subset_Icc_right hy2.le)),
          rInt_add_adjacent_of_continuousOn (by linarith) hy2.le hc1]
      · simp only [cRInt, Cx.add_im]
        rw [rInt_add_adjacent_of_continuousOn hy1.le (by
          linarith) (hc2.mono (Set.Icc_subset_Icc_right hy2.le)),
          rInt_add_adjacent_of_continuousOn (by linarith) hy2.le hc2]
    have hB_eq : B =
        cRInt (x₀ - ε) (x₀ + ε) (fun x => H ⟨x, y₀ - ε⟩) -
        cRInt (x₀ - ε) (x₀ + ε) (fun x => H ⟨x, y₀ + ε⟩) +
        Cx.I * cRInt (y₀ - ε) (y₀ + ε) (fun y => H ⟨x₀ + ε, y⟩) -
        Cx.I * cRInt (y₀ - ε) (y₀ + ε) (fun y => H ⟨x₀ - ε, y⟩) := by
      dsimp only [B]
      rw [hsplit_x c ⟨le_rfl, hcd⟩, hsplit_x d ⟨hcd, le_rfl⟩]
      have hsy1 := hsplit_y (x₀ - ε) ⟨hx1.le, by linarith⟩
      have hsy2 := hsplit_y (x₀ + ε) ⟨by linarith, hx2.le⟩
      linear_combination hLeft + hRight + hBot + hTop - Cx.I * hsy1 + Cx.I * hsy2
    rw [hB_eq]
    have hI_abs : Cx.I.abs = 1 := by simp [Cx.abs, Cx.normSq]
    have hlen_x : (x₀ + ε) - (x₀ - ε) = 2 * ε := by ring
    have hlen_y : (y₀ + ε) - (y₀ - ε) = 2 * ε := by ring
    have hb1 : (cRInt (x₀ - ε) (x₀ + ε) (fun x => H ⟨x, y₀ - ε⟩)).abs ≤ M * (2 * ε) := by
      have hsub := Set.Icc_subset_Icc hx1.le (show x₀ + ε ≤ b by linarith)
      have h := abs_cRInt_le_const (by linarith : x₀ - ε ≤ x₀ + ε)
        (rIntegrable_of_continuousOn (by
          linarith) (hHre.comp (continuousOn_id.prodMk continuousOn_const) fun x hx =>
          ⟨hsub hx, hy1.le, by linarith⟩))
        (rIntegrable_of_continuousOn (by
          linarith) (hHim.comp (continuousOn_id.prodMk continuousOn_const) fun x hx =>
          ⟨hsub hx, hy1.le, by linarith⟩))
        (fun x hx => hH_bd x (hsub hx) (y₀ - ε) ⟨hy1.le, by linarith⟩)
      rwa [hlen_x] at h
    have hb2 : (cRInt (x₀ - ε) (x₀ + ε) (fun x => H ⟨x, y₀ + ε⟩)).abs ≤ M * (2 * ε) := by
      have hsub := Set.Icc_subset_Icc hx1.le (show x₀ + ε ≤ b by linarith)
      have h := abs_cRInt_le_const (by linarith : x₀ - ε ≤ x₀ + ε)
        (rIntegrable_of_continuousOn (by
          linarith) (hHre.comp (continuousOn_id.prodMk continuousOn_const) fun x hx =>
          ⟨hsub hx, by linarith, hy2.le⟩))
        (rIntegrable_of_continuousOn (by
          linarith) (hHim.comp (continuousOn_id.prodMk continuousOn_const) fun x hx =>
          ⟨hsub hx, by linarith, hy2.le⟩))
        (fun x hx => hH_bd x (hsub hx) (y₀ + ε) ⟨by linarith, hy2.le⟩)
      rwa [hlen_x] at h
    have hb3 : (cRInt (y₀ - ε) (y₀ + ε) (fun y => H ⟨x₀ + ε, y⟩)).abs ≤ M * (2 * ε) := by
      have hsub := Set.Icc_subset_Icc hy1.le (show y₀ + ε ≤ d by linarith)
      have h := abs_cRInt_le_const (by linarith : y₀ - ε ≤ y₀ + ε)
        (rIntegrable_of_continuousOn (by
          linarith) (hHre.comp (continuousOn_const.prodMk continuousOn_id) fun y hy =>
          ⟨⟨by linarith, hx2.le⟩, hsub hy⟩))
        (rIntegrable_of_continuousOn (by
          linarith) (hHim.comp (continuousOn_const.prodMk continuousOn_id) fun y hy =>
          ⟨⟨by linarith, hx2.le⟩, hsub hy⟩))
        (fun y hy => hH_bd (x₀ + ε) ⟨by linarith, hx2.le⟩ y (hsub hy))
      rwa [hlen_y] at h
    have hb4 : (cRInt (y₀ - ε) (y₀ + ε) (fun y => H ⟨x₀ - ε, y⟩)).abs ≤ M * (2 * ε) := by
      have hsub := Set.Icc_subset_Icc hy1.le (show y₀ + ε ≤ d by linarith)
      have h := abs_cRInt_le_const (by linarith : y₀ - ε ≤ y₀ + ε)
        (rIntegrable_of_continuousOn (by
          linarith) (hHre.comp (continuousOn_const.prodMk continuousOn_id) fun y hy =>
          ⟨⟨hx1.le, by linarith⟩, hsub hy⟩))
        (rIntegrable_of_continuousOn (by
          linarith) (hHim.comp (continuousOn_const.prodMk continuousOn_id) fun y hy =>
          ⟨⟨hx1.le, by linarith⟩, hsub hy⟩))
        (fun y hy => hH_bd (x₀ - ε) ⟨hx1.le, by linarith⟩ y (hsub hy))
      rwa [hlen_y] at h
    set z1 := cRInt (x₀ - ε) (x₀ + ε) (fun x => H ⟨x, y₀ - ε⟩)
    set z2 := cRInt (x₀ - ε) (x₀ + ε) (fun x => H ⟨x, y₀ + ε⟩)
    set z3 := cRInt (y₀ - ε) (y₀ + ε) (fun y => H ⟨x₀ + ε, y⟩)
    set z4 := cRInt (y₀ - ε) (y₀ + ε) (fun y => H ⟨x₀ - ε, y⟩)
    have htri1 := Cx.abs_add_le (z1 - z2 + Cx.I * z3) (-(Cx.I * z4))
    have htri2 := Cx.abs_add_le (z1 - z2) (Cx.I * z3)
    have htri3 := Cx.abs_add_le z1 (-z2)
    have hsub1 : z1 - z2 + Cx.I * z3 - Cx.I * z4 = (z1 - z2 + Cx.I * z3) + -(Cx.I * z4) :=
      sub_eq_add_neg _ _
    have hsub2 : z1 - z2 = z1 + -z2 := sub_eq_add_neg _ _
    rw [hsub1]
    rw [Cx.abs_neg, Cx.abs_mul, hI_abs, one_mul] at htri1
    rw [Cx.abs_mul, hI_abs, one_mul] at htri2
    rw [← hsub2, Cx.abs_neg] at htri3
    linarith
  have hB0 : B.abs = 0 := by
    by_contra hne
    have hpos : 0 < B.abs := lt_of_le_of_ne (Cx.abs_nonneg B) (Ne.symm hne)
    set m := min (min (x₀ - a) (b - x₀)) (min (y₀ - c) (d - y₀))
    have hm : 0 < m := lt_min (lt_min (sub_pos.mpr hx₀.1) (sub_pos.mpr hx₀.2))
      (lt_min (sub_pos.mpr hy₀.1) (sub_pos.mpr hy₀.2))
    set ε := min (m / 2) (B.abs / (16 * M))
    have hε_pos : 0 < ε := lt_min (by linarith) (by positivity)
    have hε_lt : ε < m := (min_le_left _ _).trans_lt (by linarith)
    have hle := hsmall ε hε_pos hε_lt
    have hle2 : 8 * M * ε ≤ B.abs / 2 := by
      have : ε ≤ B.abs / (16 * M) := min_le_right _ _
      calc 8 * M * ε ≤ 8 * M * (B.abs / (16 * M)) := by gcongr
        _ = B.abs / 2 := by field_simp [hM_pos.ne']; ring
    linarith
  exact Cx.abs_eq_zero.mp hB0

/-! ### Improper 1D Integrals on `ℝ` and `[a, ∞)` -/

/-- Predicate for an improper symmetric integral `∫_{-∞}^∞ f(x) dx = I`. -/
def HasImpInt (f : ℝ → ℝ) (I : ℝ) : Prop :=
  (∀ R : ℝ, 0 < R → RIntegrable f (-R) R) ∧ Tendsto (fun R : ℝ => rInt (-R) R f) atTop (𝓝 I)

/-- Auxiliary definition `ImpIntegrable`. -/
def ImpIntegrable (f : ℝ → ℝ) : Prop := ∃ I : ℝ, HasImpInt f I

/-- Auxiliary definition `impInt`. -/
noncomputable def impInt (f : ℝ → ℝ) : ℝ :=
  open Classical in
  if h : ImpIntegrable f then Classical.choose h else 0

lemma hasImpInt_unique {f : ℝ → ℝ} {I J : ℝ} (hI : HasImpInt f I) (hJ : HasImpInt f J) : I = J :=
  tendsto_nhds_unique hI.2 hJ.2

lemma hasImpInt_impInt {f : ℝ → ℝ} (h : ImpIntegrable f) : HasImpInt f (impInt f) := by
  classical
  simp only [impInt, dite_eq_left h]
  exact Classical.choose_spec h

lemma impInt_eq_of_hasImpInt {f : ℝ → ℝ} {I : ℝ} (h : HasImpInt f I) : impInt f = I :=
  hasImpInt_unique (hasImpInt_impInt ⟨I, h⟩) h

lemma hasImpInt_add {f g : ℝ → ℝ} {I J : ℝ} (hf : HasImpInt f I) (hg : HasImpInt g J) :
    HasImpInt (fun x => f x + g x) (I + J) := by
  refine ⟨fun R hR => ⟨_, hasRInt_add (hasRInt_rInt (hf.1 R hR)) (hasRInt_rInt (hg.1 R hR))⟩, ?_⟩
  refine (hf.2.add hg.2).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (rInt_eq_of_hasRInt
    (hasRInt_add (hasRInt_rInt (hf.1 R hR)) (hasRInt_rInt (hg.1 R hR)))).symm

lemma hasImpInt_sub {f g : ℝ → ℝ} {I J : ℝ} (hf : HasImpInt f I) (hg : HasImpInt g J) :
    HasImpInt (fun x => f x - g x) (I - J) := by
  refine ⟨fun R hR => ⟨_, hasRInt_sub (hasRInt_rInt (hf.1 R hR)) (hasRInt_rInt (hg.1 R hR))⟩, ?_⟩
  refine (hf.2.sub hg.2).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (rInt_eq_of_hasRInt
    (hasRInt_sub (hasRInt_rInt (hf.1 R hR)) (hasRInt_rInt (hg.1 R hR)))).symm

lemma hasImpInt_const_mul {f : ℝ → ℝ} {I : ℝ} (c : ℝ) (hf : HasImpInt f I) :
    HasImpInt (fun x => c * f x) (c * I) := by
  refine ⟨fun R hR => ⟨_, hasRInt_const_mul c (hasRInt_rInt (hf.1 R hR))⟩, ?_⟩
  refine (hf.2.const_mul c).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (rInt_eq_of_hasRInt (hasRInt_const_mul c (hasRInt_rInt (hf.1 R hR)))).symm

lemma hasImpInt_neg {f : ℝ → ℝ} {I : ℝ} (hf : HasImpInt f I) :
    HasImpInt (fun x => -f x) (-I) := by
  simpa using hasImpInt_const_mul (-1) hf

lemma hasImpInt_mono {f g : ℝ → ℝ} {I J : ℝ} (hf : HasImpInt f I) (hg : HasImpInt g J)
    (hle : ∀ x, f x ≤ g x) : I ≤ J := by
  refine le_of_tendsto_of_tendsto hf.2 hg.2 ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact hasRInt_mono (by
    linarith) (hasRInt_rInt (hf.1 R hR)) (hasRInt_rInt (hg.1 R hR)) (fun x _ => hle x)

lemma abs_hasImpInt_le {f : ℝ → ℝ} {I J : ℝ} (hf : HasImpInt f I)
    (habs : HasImpInt (fun x => |f x|) J) : |I| ≤ J := by
  exact abs_le.mpr ⟨by linarith [hasImpInt_mono (hasImpInt_neg hf) habs (fun x =>
    neg_le_abs (f x))],
    hasImpInt_mono hf habs (fun x => le_abs_self (f x))⟩

lemma hasImpInt_neg_arg {f : ℝ → ℝ} {I : ℝ} (hf : HasImpInt f I) :
    HasImpInt (fun x => f (-x)) I := by
  have h1 : ∀ R : ℝ, 0 < R → HasRInt (fun x => f (-x)) (-R) R (rInt (-R) R f) := fun R hR => by
    have := hasRInt_neg_arg (a := -R) (b := R) (by simpa using hasRInt_rInt (hf.1 R hR))
    exact this
  refine ⟨fun R hR => ⟨_, h1 R hR⟩, ?_⟩
  refine hf.2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (rInt_eq_of_hasRInt (h1 R hR)).symm

/-- Derivative of `t ↦ -t⁻¹` is `(x^2)⁻¹` for `x ≠ 0`. -/
lemma hasDerivAt_neg_inv {x : ℝ} (hx : x ≠ 0) : HasDerivAt (fun t : ℝ => -t⁻¹) (x ^ 2)⁻¹ x := by
  rw [hasDerivAt_iff_tendsto, Metric.tendsto_nhds_nhds]
  intro ε hε
  have hx_abs : 0 < |x| := abs_pos.mpr hx
  refine ⟨min (|x| / 2) (ε * |x| ^ 3 / 2), lt_min (by positivity) (by positivity), fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢; rw [sub_zero]
  by_cases hyx : y = x
  · subst hyx; simpa using hε
  have hy_half : |x| / 2 ≤ |y| := by
    have h1 : |y - x| < |x| / 2 := hy.trans_le (min_le_left _ _)
    have h2 : |x| - |y| ≤ |x - y| := abs_sub_abs_le_abs_sub x y
    rw [abs_sub_comm] at h2; linarith
  have hy0 : y ≠ 0 := abs_pos.mp (by linarith)
  have hdiff : (-y⁻¹) - (-x⁻¹) - (y - x) * (x ^ 2)⁻¹ = -((y - x) ^ 2 / (y * x ^ 2)) := by
    field_simp [hx, hy0]; ring
  rw [abs_of_nonneg (by positivity)]
  simp only [smul_eq_mul, Real.norm_eq_abs, hdiff, abs_neg, abs_div, abs_pow, abs_mul]
  have hne : |y - x| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hyx)
  have hsimp : |y - x|⁻¹ * (|y - x| ^ 2 / (|y| * |x| ^ 2)) = |y - x| / (|y| * |x| ^ 2) := by
    field_simp [hne, abs_ne_zero.mpr hx, abs_ne_zero.mpr hy0]
  rw [hsimp]
  have hlt2 : |y - x| < ε * |x| ^ 3 / 2 := hy.trans_le (min_le_right _ _)
  have hden : |x| ^ 3 / 2 ≤ |y| * |x| ^ 2 := by
    have : (|x| / 2) * |x| ^ 2 ≤ |y| * |x| ^ 2 := mul_le_mul_of_nonneg_right hy_half (sq_nonneg _)
    linarith
  calc |y - x| / (|y| * |x| ^ 2) ≤ |y - x| / (|x| ^ 3 / 2) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden
    _ < (ε * |x| ^ 3 / 2) / (|x| ^ 3 / 2) :=
        div_lt_div_of_pos_right hlt2 (by positivity)
    _ = ε := by
        have hx3 : |x| ^ 3 / 2 ≠ 0 := by positivity
        field_simp [hx3]

/-- Exact integral `rInt a b (1 / x^2) = 1 / a - 1 / b` for `0 < a ≤ b` via FTC on `-x⁻¹`. -/
lemma hasRInt_inv_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    HasRInt (fun x : ℝ => (x ^ 2)⁻¹) a b (a⁻¹ - b⁻¹) := by
  have hF : ∀ x ∈ Set.Icc a b, HasDerivAt (fun t : ℝ => -t⁻¹) (x ^ 2)⁻¹ x := fun x hx =>
    hasDerivAt_neg_inv (ha.trans_le hx.1).ne'
  have hFc : ContinuousOn (fun t : ℝ => -t⁻¹) (Set.Icc a b) := fun x hx =>
    (hF x hx).continuousAt.continuousWithinAt
  have hfc : ContinuousOn (fun x : ℝ => (x ^ 2)⁻¹) (Set.Icc a b) :=
    (continuousOn_pow 2).inv₀ fun x hx => pow_ne_zero 2 (ha.trans_le hx.1).ne'
  have h := hasRInt_of_hasDerivAt hab hfc hFc (fun x hx => hF x (Set.Ioo_subset_Icc_self hx))
  convert h using 1; ring

/-- Improper integrability and quantitative tail bound from a `1 / x^2` tail majorant,
assuming interval additivity on bounded intervals. -/
theorem impIntegrable_of_tail_inv_sq {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hint : ∀ a b : ℝ, a ≤ b → RIntegrable f a b)
    (hadd : ∀ a c b : ℝ, a ≤ c → c ≤ b → rInt a c f + rInt c b f = rInt a b f)
    (htail : ∀ x : ℝ, 1 ≤ |x| → |f x| ≤ M / x ^ 2) :
    ImpIntegrable f ∧ ∀ R : ℝ, 1 ≤ R → |impInt f - rInt (-R) R f| ≤ 2 * M / R := by
  have hdiff_bd : ∀ R₁ R₂ : ℝ, 1 ≤ R₁ → R₁ ≤ R₂ →
      |rInt (-R₂) R₂ f - rInt (-R₁) R₁ f| ≤ 2 * M / R₁ := by
    intro R₁ R₂ hR1 hR12
    have hsplit : rInt (-R₂) R₂ f - rInt (-R₁) R₁ f = rInt (-R₂) (-R₁) f + rInt R₁ R₂ f := by
      have h1 := hadd (-R₂) (-R₁) R₂ (by linarith) (by linarith)
      have h2 := hadd (-R₁) R₁ R₂ (by linarith) hR12
      linarith
    rw [hsplit]
    have hR1_pos : 0 < R₁ := by linarith
    have hR2_pos : 0 < R₂ := by linarith
    have hright_abs : |rInt R₁ R₂ f| ≤ M / R₁ := by
      have hM_inv := hasRInt_const_mul M (hasRInt_inv_sq hR1_pos hR12)
      have hle_pos : rInt R₁ R₂ f ≤ M * (R₁⁻¹ - R₂⁻¹) :=
        hasRInt_mono hR12 (hasRInt_rInt (hint R₁ R₂ hR12)) hM_inv fun x hx => by
          have h1 : 1 ≤ |x| := by rw [abs_of_pos (hR1_pos.trans_le hx.1)]; linarith [hx.1]
          simpa [div_eq_mul_inv] using (le_abs_self (f x)).trans (htail x h1)
      have hle_neg : -rInt R₁ R₂ f ≤ M * (R₁⁻¹ - R₂⁻¹) :=
        hasRInt_mono hR12 (hasRInt_neg (hasRInt_rInt (hint R₁ R₂ hR12))) hM_inv fun x hx => by
          have h1 : 1 ≤ |x| := by rw [abs_of_pos (hR1_pos.trans_le hx.1)]; linarith [hx.1]
          simpa [div_eq_mul_inv] using (neg_le_abs (f x)).trans (htail x h1)
      have hbound : M * (R₁⁻¹ - R₂⁻¹) ≤ M / R₁ := by
        rw [div_eq_mul_inv]; nlinarith [inv_pos.mpr hR2_pos]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hleft_abs : |rInt (-R₂) (-R₁) f| ≤ M / R₁ := by
      have hneg := hasRInt_neg_arg (a := R₁) (b := R₂) (by
        simpa using hasRInt_rInt (hint (-R₂) (-R₁) (by linarith)))
      have hM_inv := hasRInt_const_mul M (hasRInt_inv_sq hR1_pos hR12)
      have hle_pos : rInt (-R₂) (-R₁) f ≤ M * (R₁⁻¹ - R₂⁻¹) :=
        hasRInt_mono hR12 hneg hM_inv fun x hx => by
          have h1 : 1 ≤ |-x| := by rw [abs_neg, abs_of_pos (hR1_pos.trans_le hx.1)]; linarith [hx.1]
          have hsq : (-x) ^ 2 = x ^ 2 := neg_sq x
          simpa [div_eq_mul_inv, hsq] using (le_abs_self (f (-x))).trans (htail (-x) h1)
      have hle_neg : -rInt (-R₂) (-R₁) f ≤ M * (R₁⁻¹ - R₂⁻¹) :=
        hasRInt_mono hR12 (hasRInt_neg hneg) hM_inv fun x hx => by
          have h1 : 1 ≤ |-x| := by rw [abs_neg, abs_of_pos (hR1_pos.trans_le hx.1)]; linarith [hx.1]
          have hsq : (-x) ^ 2 = x ^ 2 := neg_sq x
          simpa [div_eq_mul_inv, hsq] using (neg_le_abs (f (-x))).trans (htail (-x) h1)
      have hbound : M * (R₁⁻¹ - R₂⁻¹) ≤ M / R₁ := by
        rw [div_eq_mul_inv]; nlinarith [inv_pos.mpr hR2_pos]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    calc |rInt (-R₂) (-R₁) f + rInt R₁ R₂ f| ≤ |rInt (-R₂) (-R₁) f| + |rInt R₁ R₂ f| :=
      abs_add_le _ _
      _ ≤ M / R₁ + M / R₁ := add_le_add hleft_abs hright_abs
      _ = 2 * M / R₁ := by ring
  -- Cauchy filter on atTop → converges in ℝ
  have hcauchy : CauchySeq (fun n : ℕ => rInt (-(n + 1 : ℝ)) (n + 1 : ℝ) f) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * M / ε)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have hle_case : ∀ p q : ℕ, N ≤ p → p ≤ q →
        |rInt (-(q + 1 : ℝ)) (q + 1 : ℝ) f - rInt (-(p + 1 : ℝ)) (p + 1 : ℝ) f| < ε := by
      intro p q hp hpq
      have h1 : (1 : ℝ) ≤ (p : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ p from Nat.cast_nonneg p]
      have h12 : (p : ℝ) + 1 ≤ (q : ℝ) + 1 := by
        linarith [show (p : ℝ) ≤ q from Nat.cast_le.mpr hpq]
      have hbd := hdiff_bd ((p : ℝ) + 1) ((q : ℝ) + 1) h1 h12
      have hlt : 2 * M / ((p : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have hp' : (N : ℝ) < (p : ℝ) + 1 := by
          have : (N : ℝ) ≤ p := Nat.cast_le.mpr hp; linarith
        have hN' : 2 * M < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
        nlinarith
      exact hbd.trans_lt hlt
    rcases le_total m n with hmn | hnm
    · rw [abs_sub_comm]; exact hle_case m n hm hmn
    · exact hle_case n m hn hnm
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  -- Upgrade from integer R to real R → ∞
  have hreal_lim : Tendsto (fun R : ℝ => rInt (-R) R f) atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hL (ε / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 * M / ε)
    refine ⟨max ((max N₁ N₂ : ℕ) + 1 : ℝ) 1, fun R hR => ?_⟩
    set n := Nat.floor R
    have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
    have hn_ge : max N₁ N₂ + 1 ≤ n := by
      have h1 : ((max N₁ N₂ + 1 : ℕ) : ℝ) ≤ R := by
        have := (le_max_left ((max N₁ N₂ : ℕ) + 1 : ℝ) 1).trans hR
        simpa [Nat.cast_add, Nat.cast_one] using this
      exact Nat.le_floor h1
    have hn_ge1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) + 1 := by
      linarith [show (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) from Nat.cast_nonneg _]
    have hn_leR : ((n - 1 : ℕ) : ℝ) + 1 ≤ R := by
      have hsub : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
      rw [hsub]; exact Nat.floor_le (by linarith)
    have hbd1 := hdiff_bd (((n - 1 : ℕ) : ℝ) + 1) R hn_ge1 hn_leR
    have hbd2 : |rInt (-(((n - 1 : ℕ) : ℝ) + 1)) (((n - 1 : ℕ) : ℝ) + 1) f - L| < ε / 2 := by
      simpa [Real.dist_eq] using hN₁ (n - 1) (by omega)
    have hbd1_lt : 2 * M / (((n - 1 : ℕ) : ℝ) + 1) < ε / 2 := by
      have hsub : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
      rw [hsub, div_lt_iff₀ (Nat.cast_pos.mpr (by omega))]
      have hN2' : 4 * M < (N₂ : ℝ) * ε := (div_lt_iff₀ hε).mp hN₂
      have hn2 : (N₂ : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : N₂ < n)
      nlinarith
    rw [Real.dist_eq]
    have htri : |rInt (-R) R f - L| ≤
        |rInt (-R) R f - rInt (-(((n - 1 : ℕ) : ℝ) + 1)) (((n - 1 : ℕ) : ℝ) + 1) f| +
        |rInt (-(((n - 1 : ℕ) : ℝ) + 1)) (((n - 1 : ℕ) : ℝ) + 1) f - L| := by
      have : rInt (-R) R f - L =
          (rInt (-R) R f - rInt (-(((n - 1 : ℕ) : ℝ) + 1)) (((n - 1 : ℕ) : ℝ) + 1) f) +
          (rInt (-(((n - 1 : ℕ) : ℝ) + 1)) (((n - 1 : ℕ) : ℝ) + 1) f - L) := by ring
      rw [this]; exact abs_add_le _ _
    linarith
  have himp : HasImpInt f L := ⟨fun R hR => hint (-R) R (by linarith), hreal_lim⟩
  refine ⟨⟨L, himp⟩, fun R hR => ?_⟩
  rw [impInt_eq_of_hasImpInt himp]
  have ht :
    Tendsto (fun R₂ : ℝ => |rInt (-R₂) R₂ f - rInt (-R) R f|) atTop (𝓝 |L - rInt (-R) R f|) :=
    continuous_abs.continuousAt.tendsto.comp (hreal_lim.sub tendsto_const_nhds)
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop R] with R₂ hR₂
  exact hdiff_bd R R₂ hR hR₂

/-- Translation invariance of improper integrals with a `1 / x^2` tail bound. -/
lemma impInt_add_const_of_tail {f : ℝ → ℝ} {M : ℝ} (d : ℝ) (hM : 0 ≤ M)
    (hint : ∀ a b : ℝ, a ≤ b → RIntegrable f a b)
    (hadd : ∀ a c b : ℝ, a ≤ c → c ≤ b → rInt a c f + rInt c b f = rInt a b f)
    (htail : ∀ x : ℝ, 1 ≤ |x| → |f x| ≤ M / x ^ 2) :
    HasImpInt (fun x => f (x + d)) (impInt f) := by
  have hmain := (impIntegrable_of_tail_inv_sq hM hint hadd htail).1
  have hlim := (hasImpInt_impInt hmain).2
  have hshift_eq : ∀ R : ℝ, 0 < R →
      HasRInt (fun x => f (x + d)) (-R) R (rInt (-R + d) (R + d) f) := fun R hR => by
    have h := hasRInt_affine (a := -R) (b := R) (c := 1) (d := d) one_ne_zero
      (by simpa using hasRInt_rInt (hint (-R + d) (R + d) (by linarith)))
    simpa using h
  refine ⟨fun R hR => ⟨_, hshift_eq R hR⟩, ?_⟩
  have hdiff_zero : Tendsto (fun R : ℝ => rInt (-R + d) (R + d) f - rInt (-R) R f) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R₀, hR₀⟩ := exists_nat_gt (|d| + 2 + 2 * M * |d| / ε)
    refine ⟨(R₀ : ℝ), fun R hR => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hR_big : |d| + 2 < R := by
      have : (0 : ℝ) ≤ 2 * M * |d| / ε := by positivity
      linarith
    have hR_sub : 1 ≤ R - |d| := by linarith
    have hbd_seg : ∀ u v : ℝ, u ≤ v → v - u = |d| → (∀ x ∈ Set.Icc u v, R - |d| ≤ |x|) →
        |rInt u v f| ≤ (M / (R - |d|) ^ 2) * |d| := by
      intro u v huv hlen habs
      have h := abs_hasRInt_le_const huv (hasRInt_rInt (hint u v huv)) fun x hx => by
        have hx1 : 1 ≤ |x| := hR_sub.trans (habs x hx)
        have h1 := htail x hx1
        have hsq : (R - |d|) ^ 2 ≤ x ^ 2 := by
          rw [← sq_abs x]; exact pow_le_pow_left₀ (by linarith) (habs x hx) 2
        exact h1.trans (div_le_div_of_nonneg_left hM (by positivity) hsq)
      rwa [hlen] at h
    have hbound_R : |rInt (-R + d) (R + d) f - rInt (-R) R f| ≤ 2 * (M / (R - |d|) ^ 2) * |d| := by
      by_cases hd : 0 ≤ d
      · have habsd : |d| = d := abs_of_nonneg hd
        have h1 := hadd (-R) (-R + d) R (by linarith) (by linarith)
        have h2 := hadd (-R + d) R (R + d) (by linarith) (by linarith)
        have heq : rInt (-R + d) (R + d) f - rInt (-R) R f =
          rInt R (R + d) f - rInt (-R) (-R + d) f := by linarith
        rw [heq]
        have hb1 := hbd_seg R (R + d) (by linarith) (by rw [habsd]; ring) fun x hx => by
          rw [abs_of_pos (show 0 < x by linarith [hx.1, habsd])]; linarith [hx.1, habsd]
        have hb2 := hbd_seg (-R) (-R + d) (by linarith) (by rw [habsd]; ring) fun x hx => by
          rw [abs_of_neg (show x < 0 by linarith [hx.2, habsd])]; linarith [hx.2, habsd]
        have htri := abs_sub (rInt R (R + d) f) (rInt (-R) (-R + d) f)
        linarith
      · push Not at hd
        have habsd : |d| = -d := abs_of_neg hd
        have h1 := hadd (-R + d) (-R) (R + d) (by linarith) (by linarith)
        have h2 := hadd (-R) (R + d) R (by linarith) (by linarith)
        have heq : rInt (-R + d) (R + d) f - rInt (-R) R f =
          rInt (-R + d) (-R) f - rInt (R + d) R f := by linarith
        rw [heq]
        have hb1 := hbd_seg (-R + d) (-R) (by linarith) (by rw [habsd]; ring) fun x hx => by
          rw [abs_of_neg (show x < 0 by linarith [hx.2, habsd])]; linarith [hx.2, habsd]
        have hb2 := hbd_seg (R + d) R (by linarith) (by rw [habsd]; ring) fun x hx => by
          rw [abs_of_pos (show 0 < x by linarith [hx.1, habsd])]; linarith [hx.1, habsd]
        have htri := abs_sub (rInt (-R + d) (-R) f) (rInt (R + d) R f)
        linarith
    have hlt : 2 * (M / (R - |d|) ^ 2) * |d| < ε := by
      have h1 : 2 * M * |d| / ε < R - |d| := by linarith
      have h2 : 2 * M * |d| < (R - |d|) * ε := (div_lt_iff₀ hε).mp h1
      have h3 : R - |d| ≤ (R - |d|) ^ 2 := by nlinarith
      have h4 : 2 * M * |d| < ε * (R - |d|) ^ 2 := by nlinarith
      have hrew : 2 * (M / (R - |d|) ^ 2) * |d| = 2 * M * |d| / (R - |d|) ^ 2 := by ring
      rw [hrew, div_lt_iff₀ (by positivity)]
      exact h4
    exact hbound_R.trans_lt hlt
  have hsum := hdiff_zero.add hlim
  simp only [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have h1 := rInt_eq_of_hasRInt (hshift_eq R hR)
  linarith

/-- Scaling invariance of improper integrals for `c ≠ 0`. -/
lemma hasImpInt_const_mul_arg {f : ℝ → ℝ} {c I : ℝ} (hc : c ≠ 0) (hf : HasImpInt f I) :
    HasImpInt (fun x => f (c * x)) (|c|⁻¹ * I) := by
  have hpos_case : ∀ k : ℝ, 0 < k → HasImpInt (fun x => f (k * x)) (k⁻¹ * I) := by
    intro k hk_pos
    have h1 : ∀ R : ℝ, 0 < R →
      HasRInt (fun x => f (k * x)) (-R) R (k⁻¹ * rInt (-(k * R)) (k * R) f) := by
      intro R hR
      have h := hasRInt_affine (a := -R) (b := R) (c := k) (d := 0) hk_pos.ne'
        (by simpa [mul_neg] using hasRInt_rInt (hf.1 (k * R) (mul_pos hk_pos hR)))
      simpa using h
    refine ⟨fun R hR => ⟨_, h1 R hR⟩, ?_⟩
    have hcomp : Tendsto (fun R : ℝ => k⁻¹ * rInt (-(k * R)) (k * R) f) atTop (𝓝 (k⁻¹ * I)) :=
      (hf.2.comp (tendsto_id.const_mul_atTop hk_pos)).const_mul k⁻¹
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact (rInt_eq_of_hasRInt (h1 R hR)).symm
  by_cases hc_pos : 0 < c
  · rw [abs_of_pos hc_pos]; exact hpos_case c hc_pos
  · push Not at hc_pos
    have hc_neg : c < 0 := lt_of_le_of_ne hc_pos hc
    have hneg_pos : 0 < -c := neg_pos.mpr hc_neg
    have h1 := hasImpInt_neg_arg (hpos_case (-c) hneg_pos)
    have heq : (fun x => f ((-c) * (-x))) = fun x => f (c * x) := by ext x; congr 1; ring
    rw [heq, ← abs_of_neg hc_neg] at h1
    exact h1

/-- Improper integral on `[a, ∞)`. -/
def HasImpIntIci (a : ℝ) (f : ℝ → ℝ) (I : ℝ) : Prop :=
  (∀ R : ℝ, a ≤ R → RIntegrable f a R) ∧ Tendsto (fun R : ℝ => rInt a R f) atTop (𝓝 I)

lemma hasImpIntIci_of_hasDerivAt {F f : ℝ → ℝ} {a L : ℝ}
    (hf : ContinuousOn f (Set.Ici a)) (hFc : ContinuousOn F (Set.Ici a))
    (hFd : ∀ x > a, HasDerivAt F (f x) x) (hlim : Tendsto F atTop (𝓝 L)) :
    HasImpIntIci a f (L - F a) := by
  have h1 : ∀ R : ℝ, a ≤ R → HasRInt f a R (F R - F a) := fun R hR =>
    hasRInt_of_hasDerivAt hR (hf.mono Set.Icc_subset_Ici_self) (hFc.mono Set.Icc_subset_Ici_self)
      (fun x hx => hFd x hx.1)
  refine ⟨fun R hR => ⟨_, h1 R hR⟩, ?_⟩
  refine (hlim.sub tendsto_const_nhds).congr' ?_
  filter_upwards [eventually_ge_atTop a] with R hR
  exact (rInt_eq_of_hasRInt (h1 R hR)).symm


end OneDimIntegration
end SolveAll.SmallSNRMonotonicity

end

end Papers.small_snr_monotonicity
