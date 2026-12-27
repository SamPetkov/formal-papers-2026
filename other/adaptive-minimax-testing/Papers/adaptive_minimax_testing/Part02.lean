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

public import Papers.adaptive_minimax_testing.Part01

/-!
# Two-Sided Non-Asymptotic Kraft Duality and Adaptive Minimax Testing over Noncompact and
Anisotropic Sobolev Classes (Part 2)

Part 2 of 19 of the Lean 4 formalization of Hexagon `2612.01046v1`.
-/

namespace Papers.adaptive_minimax_testing

@[expose] public section

open scoped BigOperators ENNReal Topology
open Filter Set Finset
namespace SolveAll.AdaptiveMinimaxNonparametricTesting
section RiemannGaussian

/-- Mean Value Theorem on `[a, b]`. -/
lemma exists_hasDerivAt_eq_slope {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) :
    ∃ c ∈ Ioo a b, f' c = (f b - f a) / (b - a) := by
  let s := (f b - f a) / (b - a)
  let g : ℝ → ℝ := fun x => f x - s * (x - a)
  have hg_cont : ContinuousOn g (Icc a b) :=
    hcont.sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hg_deriv : ∀ x ∈ Ioo a b, HasDerivAt g (f' x - s) x := by
    intro x hx
    have hlin : HasDerivAt (fun t : ℝ => s * (t - a)) s x := by
      simpa [mul_one] using hasDerivAt_const_mul' s (hasDerivAt_sub_const' a (hasDerivAt_id x))
    exact hasDerivAt_sub' (hderiv x hx) hlin
  have hgeq : g a = g b := by
    dsimp only [g, s]
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    field_simp [hne]
    ring
  obtain ⟨c, hc, h0⟩ := exists_hasDerivAt_eq_zero_of_eq hab hg_cont hg_deriv hgeq
  exact ⟨c, hc, sub_eq_zero.mp h0⟩

/-- Dyadic left Riemann sum of `f` on `[a, b]` at resolution `2^k`. -/
noncomputable def dyadSum (f : ℝ → ℝ) (a b : ℝ) (k : ℕ) : ℝ :=
  ((b - a) / (2 : ℝ) ^ k) * ∑ j ∈ Finset.range (2 ^ k), f (a + (j : ℝ) * (b - a) / (2 : ℝ) ^ k)

lemma dyadSum_self (f : ℝ → ℝ) (a : ℝ) (k : ℕ) : dyadSum f a a k = 0 := by
  simp [dyadSum]

lemma dyadSum_const (c a b : ℝ) (k : ℕ) : dyadSum (fun _ => c) a b k = c * (b - a) := by
  unfold dyadSum
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hne : ((2 : ℝ) ^ k) ≠ 0 := by positivity
  push_cast
  field_simp [hne]

lemma dyadSum_add (f g : ℝ → ℝ) (a b : ℝ) (k : ℕ) :
    dyadSum (fun x => f x + g x) a b k = dyadSum f a b k + dyadSum g a b k := by
  unfold dyadSum
  rw [Finset.sum_add_distrib, mul_add]

lemma dyadSum_const_mul (c : ℝ) (f : ℝ → ℝ) (a b : ℝ) (k : ℕ) :
    dyadSum (fun x => c * f x) a b k = c * dyadSum f a b k := by
  unfold dyadSum
  rw [← Finset.mul_sum]
  ring

lemma dyadSum_mono {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfg : ∀ x ∈ Icc a b, f x ≤ g x) (k : ℕ) :
    dyadSum f a b k ≤ dyadSum g a b k := by
  unfold dyadSum
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (sub_nonneg.mpr hab) (by positivity))
  refine Finset.sum_le_sum fun j hj => hfg _ ?_
  have hjlt : (j : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Finset.mem_range.mp hj).le
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  constructor
  · have : 0 ≤ (j : ℝ) * (b - a) / (2 : ℝ) ^ k :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg j) (sub_nonneg.mpr hab)) h2pos.le
    linarith
  · have hle : (j : ℝ) * (b - a) / (2 : ℝ) ^ k ≤ b - a := by
      rw [div_le_iff₀ h2pos, mul_comm (b - a)]
      exact mul_le_mul_of_nonneg_right hjlt (sub_nonneg.mpr hab)
    linarith

lemma dyadSum_affine {f : ℝ → ℝ} {c d a b : ℝ} (hc : 0 < c) (k : ℕ) :
    dyadSum (fun x => f (c * x + d)) a b k = c⁻¹ * dyadSum f (c * a + d) (c * b + d) k := by
  unfold dyadSum
  have hne : c ≠ 0 := hc.ne'
  have hsub : (c * b + d) - (c * a + d) = c * (b - a) := by ring
  rw [hsub]
  have hsum : ∑ j ∈ Finset.range (2 ^ k), f (c * (a + (j : ℝ) * (b - a) / (2 : ℝ) ^ k) + d) =
      ∑ j ∈ Finset.range (2 ^ k), f (c * a + d + (j : ℝ) * (c * (b - a)) / (2 : ℝ) ^ k) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; ring
  rw [hsum]
  field_simp [hne]

lemma dyadSum_cauchy {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) : CauchySeq (dyadSum f a b) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have h0 : dyadSum f a a = fun _ => 0 := funext (dyadSum_self f a)
    rw [h0]; exact cauchySeq_const 0
  · have huc := isCompact_Icc.uniformContinuousOn_of_continuous hcont
    rw [Metric.uniformContinuousOn_iff] at huc
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hε' : 0 < ε / (2 * (b - a)) := div_pos hε (by linarith)
    obtain ⟨δ, hδ, hmod⟩ := huc (ε / (2 * (b - a))) hε'
    have htend : Tendsto (fun k : ℕ => (b - a) / (2 : ℝ) ^ k) atTop (𝓝 0) := by
      have h2 : Tendsto (fun k : ℕ => ((1 / 2 : ℝ) ^ k)) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa [div_eq_mul_inv, inv_pow, one_div] using h2.const_mul (b - a)
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend δ hδ
    have hstep : ∀ k m : ℕ, K ≤ k → k ≤ m → |dyadSum f a b m - dyadSum f a b k| ≤ ε / 2 := by
      intro k m hKk hkm
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkm
      have hstep_lt : (b - a) / (2 : ℝ) ^ k < δ := by
        have hk := hK k hKk
        rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos (sub_pos.mpr hlt) (by positivity))] at hk
        exact hk
      have h1 : dyadSum f a b (k + r) =
          ((b - a) / (2 : ℝ) ^ (k + r)) *
            ∑ j ∈ Finset.range (2 ^ k), ∑ q ∈ Finset.range (2 ^ r),
              f (a + ((j * 2 ^ r + q : ℕ) : ℝ) * (b - a) / (2 : ℝ) ^ (k + r)) := by
        unfold dyadSum
        congr 1
        rw [pow_add, ← Finset.sum_product']
        refine (Finset.sum_nbij (fun p : ℕ × ℕ => p.1 * 2 ^ r + p.2) ?_ ?_ ?_ ?_).symm
        · intro ⟨j, q⟩ hp
          simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
          have h1' : (j + 1) * 2 ^ r ≤ 2 ^ k * 2 ^ r := Nat.mul_le_mul_right _ hp.1
          nlinarith
        · intro ⟨j₁, q₁⟩ h1' ⟨j₂, q₂⟩ h2' heq
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h1' h2'
          dsimp only at heq
          have hj : j₁ = j₂ := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
          subst hj
          have hq : q₁ = q₂ := Nat.add_left_cancel heq
          subst hq; rfl
        · intro n hn
          simp only [Finset.mem_coe, Finset.mem_range] at hn
          have h2r : 0 < 2 ^ r := by positivity
          refine ⟨(n / 2 ^ r, n % 2 ^ r), ?_, ?_⟩
          · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
            exact ⟨Nat.div_lt_of_lt_mul (by rwa [mul_comm]), Nat.mod_lt _ h2r⟩
          · dsimp only; rw [mul_comm]; exact Nat.div_add_mod n (2 ^ r)
        · intro ⟨j, q⟩ _; rfl
      have h2 : dyadSum f a b k =
          ((b - a) / (2 : ℝ) ^ (k + r)) *
            ∑ j ∈ Finset.range (2 ^ k), ∑ _q ∈ Finset.range (2 ^ r),
              f (a + (j : ℝ) * (b - a) / (2 : ℝ) ^ k) := by
        unfold dyadSum
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [← Finset.mul_sum, pow_add]
        have h2k : ((2 : ℝ) ^ k) ≠ 0 := by positivity
        have h2r : ((2 : ℝ) ^ r) ≠ 0 := by positivity
        push_cast
        field_simp [h2k, h2r]
      rw [h1, h2, ← mul_sub, ← Finset.sum_sub_distrib]
      have hsub_inner : ∀ j ∈ Finset.range (2 ^ k),
          |(∑ q ∈ Finset.range (2 ^ r),
            f (a + ((j * 2 ^ r + q : ℕ) : ℝ) * (b - a) / (2 : ℝ) ^ (k + r))) -
           (∑ _q ∈ Finset.range (2 ^ r), f (a + (j : ℝ) * (b - a) / (2 : ℝ) ^ k))| ≤
          ((2 : ℝ) ^ r) * (ε / (2 * (b - a))) := by
        intro j hj
        rw [← Finset.sum_sub_distrib]
        calc |∑ q ∈ Finset.range (2 ^ r),
              (f (a + ((j * 2 ^ r + q : ℕ) : ℝ) * (b - a) / (2 : ℝ) ^ (k + r)) -
               f (a + (j : ℝ) * (b - a) / (2 : ℝ) ^ k))|
            ≤ ∑ q ∈ Finset.range (2 ^ r),
              |f (a + ((j * 2 ^ r + q : ℕ) : ℝ) * (b - a) / (2 : ℝ) ^ (k + r)) -
               f (a + (j : ℝ) * (b - a) / (2 : ℝ) ^ k)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _q ∈ Finset.range (2 ^ r), (ε / (2 * (b - a))) := by
              refine Finset.sum_le_sum fun q hq => ?_
              have hjlt : j < 2 ^ k := Finset.mem_range.mp hj
              have hqlt : q < 2 ^ r := Finset.mem_range.mp hq
              let x₁ := a + ((j * 2 ^ r + q : ℕ) : ℝ) * (b - a) / (2 : ℝ) ^ (k + r)
              let x₂ := a + (j : ℝ) * (b - a) / (2 : ℝ) ^ k
              have hx₁ : x₁ ∈ Icc a b := by
                have h2kr : (0 : ℝ) < (2 : ℝ) ^ (k + r) := by positivity
                have hle : ((j * 2 ^ r + q : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + r) := by
                  have hnat : j * 2 ^ r + q ≤ 2 ^ (k + r) := by
                    rw [pow_add]
                    have : (j + 1) * 2 ^ r ≤ 2 ^ k * 2 ^ r := Nat.mul_le_mul_right _ hjlt
                    nlinarith
                  exact_mod_cast hnat
                constructor
                · dsimp only [x₁];
                    linarith [div_nonneg (mul_nonneg (Nat.cast_nonneg (j * 2 ^ r +
                    q)) (sub_nonneg.mpr hab)) h2kr.le]
                · dsimp only [x₁]
                  have : ((j * 2 ^ r + q : ℕ) : ℝ) * (b - a) / (2 : ℝ) ^ (k + r) ≤ b - a := by
                    rw [div_le_iff₀ h2kr, mul_comm (b - a)]
                    exact mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hab)
                  linarith
              have hx₂ : x₂ ∈ Icc a b := by
                have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
                have hle : (j : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hjlt.le
                constructor
                · dsimp only [x₂];
                    linarith
                    [div_nonneg (mul_nonneg (Nat.cast_nonneg j) (sub_nonneg.mpr hab)) h2k.le]
                · dsimp only [x₂]
                  have : (j : ℝ) * (b - a) / (2 : ℝ) ^ k ≤ b - a := by
                    rw [div_le_iff₀ h2k, mul_comm (b - a)]
                    exact mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hab)
                  linarith
              have hdist : dist x₁ x₂ < δ := by
                rw [Real.dist_eq]
                have hdiff : x₁ - x₂ = (q : ℝ) * (b - a) / (2 : ℝ) ^ (k + r) := by
                  dsimp only [x₁, x₂]
                  push_cast
                  rw [pow_add]
                  have h2k : ((2 : ℝ) ^ k) ≠ 0 := by positivity
                  have h2r : ((2 : ℝ) ^ r) ≠ 0 := by positivity
                  field_simp [h2k, h2r]
                  ring
                rw [hdiff,
                  abs_of_nonneg
                  (div_nonneg (mul_nonneg (Nat.cast_nonneg q) (sub_nonneg.mpr hab)) (by
                  positivity))]
                have hq_lt : (q : ℝ) < (2 : ℝ) ^ r := by exact_mod_cast hqlt
                have hlt1 : (q : ℝ) * (b - a) / (2 : ℝ) ^ (k + r) < (b - a) / (2 : ℝ) ^ k := by
                  rw [pow_add]
                  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
                  have h2r : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
                  rw [div_lt_div_iff₀ (mul_pos h2k h2r) h2k]
                  have hlt2 : (q : ℝ) * (b - a) * (2 : ℝ) ^ k <
                    (2 : ℝ) ^ r * (b - a) * (2 : ℝ) ^ k :=
                    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hq_lt (sub_pos.mpr hlt)) h2k
                  linarith
                exact hlt1.trans hstep_lt
              have hm := hmod x₁ hx₁ x₂ hx₂ hdist
              rw [Real.dist_eq] at hm
              exact hm.le
          _ = ((2 : ℝ) ^ r) * (ε / (2 * (b - a))) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
      rw [abs_mul, abs_of_pos (div_pos (sub_pos.mpr hlt) (by positivity))]
      have htot : |∑ j ∈ Finset.range (2 ^ k),
          ((∑ q ∈ Finset.range (2 ^ r),
            f (a + ((j * 2 ^ r + q : ℕ) : ℝ) * (b - a) / (2 : ℝ) ^ (k + r))) -
           (∑ _q ∈ Finset.range (2 ^ r), f (a + (j : ℝ) * (b - a) / (2 : ℝ) ^ k)))| ≤
          ((2 : ℝ) ^ (k + r)) * (ε / (2 * (b - a))) := by
        calc _ ≤ ∑ j ∈ Finset.range (2 ^ k),
                |(∑ q ∈ Finset.range (2 ^ r),
                  f (a + ((j * 2 ^ r + q : ℕ) : ℝ) * (b - a) / (2 : ℝ) ^ (k + r))) -
                 (∑ _q ∈ Finset.range (2 ^ r), f (a + (j : ℝ) * (b - a) / (2 : ℝ) ^ k))| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ Finset.range (2 ^ k), ((2 : ℝ) ^ r) * (ε / (2 * (b - a))) :=
                Finset.sum_le_sum hsub_inner
          _ = ((2 : ℝ) ^ (k + r)) * (ε / (2 * (b - a))) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_add]
                push_cast; ring
      have hfin := mul_le_mul_of_nonneg_left htot
        (div_nonneg (sub_nonneg.mpr hab) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k + r)))
      have hsimp : (b - a) / (2 : ℝ) ^ (k + r) * ((2 : ℝ) ^ (k + r) * (ε / (2 * (b - a)))) =
        ε / 2 := by
        have hba : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
        have h2kr : ((2 : ℝ) ^ (k + r)) ≠ 0 := by positivity
        field_simp [hba, h2kr]
      linarith
    refine ⟨K, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    rcases le_total n m with hnm | hmn
    · exact (hstep n m hn hnm).trans_lt (by linarith)
    · rw [abs_sub_comm]; exact (hstep m n hm hmn).trans_lt (by linarith)

/-- 1D Riemann integral of a continuous function on `[a, b]` (limit of dyadic Riemann sums). -/
noncomputable def rInt (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  limUnder atTop (dyadSum f a b)

lemma tendsto_dyadSum_rInt {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) : Tendsto (dyadSum f a b) atTop (𝓝 (rInt f a b)) :=
  (dyadSum_cauchy hab hcont).tendsto_limUnder

lemma rInt_self (f : ℝ → ℝ) (a : ℝ) : rInt f a a = 0 := by
  have h : Tendsto (dyadSum f a a) atTop (𝓝 0) := by
    have h0 : dyadSum f a a = fun _ => 0 := funext (dyadSum_self f a)
    rw [h0]; exact tendsto_const_nhds
  exact tendsto_nhds_unique (tendsto_dyadSum_rInt le_rfl (by simp [continuousOn_singleton])) h

lemma rInt_const (c : ℝ) {a b : ℝ} (hab : a ≤ b) : rInt (fun _ => c) a b = c * (b - a) := by
  have h : Tendsto (dyadSum (fun _ => c) a b) atTop (𝓝 (c * (b - a))) := by
    have h0 : dyadSum (fun _ => c) a b = fun _ => c * (b - a) := funext (dyadSum_const c a b)
    rw [h0]; exact tendsto_const_nhds
  exact tendsto_nhds_unique (tendsto_dyadSum_rInt hab continuousOn_const) h

lemma rInt_add {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    rInt (fun x => f x + g x) a b = rInt f a b + rInt g a b := by
  have h1 := tendsto_dyadSum_rInt hab (hf.add hg)
  have h2 := (tendsto_dyadSum_rInt hab hf).add (tendsto_dyadSum_rInt hab hg)
  simp_rw [← dyadSum_add] at h2
  exact tendsto_nhds_unique h1 h2

lemma rInt_const_mul (c : ℝ) {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    rInt (fun x => c * f x) a b = c * rInt f a b := by
  have hcf : ContinuousOn (fun x => c * f x) (Icc a b) := continuousOn_const.mul hf
  have h1 := tendsto_dyadSum_rInt hab hcf
  have h2 := (tendsto_dyadSum_rInt hab hf).const_mul c
  simp_rw [← dyadSum_const_mul] at h2
  exact tendsto_nhds_unique h1 h2

lemma rInt_sub {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    rInt (fun x => f x - g x) a b = rInt f a b - rInt g a b := by
  have hng : ContinuousOn (fun x => (-1 : ℝ) * g x) (Icc a b) := continuousOn_const.mul hg
  have h := rInt_add hab hf hng
  have hneg := rInt_const_mul (-1) hab hg
  have hrew : (fun x => f x - g x) = (fun x => f x + (-1 : ℝ) * g x) := by ext x; ring
  rw [hrew, h, hneg]; ring

lemma rInt_mono {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hfg : ∀ x ∈ Icc a b, f x ≤ g x) : rInt f a b ≤ rInt g a b :=
  le_of_tendsto_of_tendsto (tendsto_dyadSum_rInt hab hf) (tendsto_dyadSum_rInt hab hg)
    (Eventually.of_forall (dyadSum_mono hab hfg))

lemma rInt_nonneg {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hnn : ∀ x ∈ Icc a b, 0 ≤ f x) :
    0 ≤ rInt f a b := by
  have h := rInt_mono hab continuousOn_const hf hnn
  rw [rInt_const 0 hab, zero_mul] at h
  exact h

lemma rInt_affine {f : ℝ → ℝ} {c d a b : ℝ} (hc : 0 < c) (hab : a ≤ b)
    (hf : ContinuousOn f (Icc (c * a + d) (c * b + d))) :
    rInt (fun x => f (c * x + d)) a b = c⁻¹ * rInt f (c * a + d) (c * b + d) := by
  have hmaps : MapsTo (fun x => c * x + d) (Icc a b) (Icc (c * a + d) (c * b + d)) := by
    intro x hx; exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hfc : ContinuousOn (fun x => f (c * x + d)) (Icc a b) :=
    hf.comp ((continuousOn_const.mul continuousOn_id).add continuousOn_const) hmaps
  have h1 := tendsto_dyadSum_rInt hab hfc
  have h2 := (tendsto_dyadSum_rInt (by nlinarith) hf).const_mul c⁻¹
  simp_rw [← dyadSum_affine hc] at h2
  exact tendsto_nhds_unique h1 h2

/-- Arbitrary-partition Riemann sum approximation to `rInt f a b`. -/
lemma abs_rInt_sub_partition_le {f : ℝ → ℝ} {a b ε δ : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (_hε : 0 < ε)
    (hmod : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |x - y| < δ → |f x - f y| ≤ ε)
    {m : ℕ} (t : Fin (m + 1) → ℝ) (ht0 : t 0 = a) (htm : t (Fin.last m) = b)
    (htmono : Monotone t) (hmesh : ∀ i : Fin m, t i.succ - t i.castSucc < δ) :
    |rInt f a b - ∑ i : Fin m, f (t i.castSucc) * (t i.succ - t i.castSucc)| ≤ ε * (b - a) := by
  have hbound_k : ∀ K : ℕ,
      |dyadSum f a b K - ∑ i : Fin m, f (t i.castSucc) * (t i.succ - t i.castSucc)| ≤
        ε * (b - a) + ((b - a) / (2 : ℝ) ^ K) * ∑ i : Fin m, |f (t i.castSucc)| := by
    intro K
    let h := (b - a) / (2 : ℝ) ^ K
    have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) (by positivity)
    let x : ℕ → ℝ := fun j => a + (j : ℝ) * h
    let cell : Fin m → Finset ℕ := fun i =>
      (Finset.range (2 ^ K)).filter (fun j => t i.castSucc ≤ x j ∧ x j < t i.succ)
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) cell := by
      intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      simp only [cell, Finset.mem_filter] at hj₁ hj₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : t i₁.succ ≤ t i₂.castSucc := htmono (by exact Fin.succ_le_castSucc_iff.mpr hlt)
        linarith [hj₁.2.2, hj₂.2.1]
      · have hle : t i₂.succ ≤ t i₁.castSucc := htmono (by exact Fin.succ_le_castSucc_iff.mpr hgt)
        linarith [hj₂.2.2, hj₁.2.1]
    have hcover : (Finset.univ : Finset (Fin m)).biUnion cell = Finset.range (2 ^ K) := by
      ext j
      simp only [cell, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨_, hj, _⟩; exact hj
      · intro hj
        have hxj_ge : a ≤ x j := by
          dsimp only [x]; linarith [mul_nonneg (Nat.cast_nonneg j) hh_pos.le]
        have hxj_lt : x j < b := by
          dsimp only [x, h]
          have hjlt : (j : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast Finset.mem_range.mp hj
          have h2k : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
          have : (j : ℝ) * ((b - a) / (2 : ℝ) ^ K) < b - a := by
            rw [mul_div_assoc', div_lt_iff₀ h2k]
            nlinarith [sub_pos.mpr hab]
          linarith
        let S := (Finset.univ : Finset (Fin (m + 1))).filter (fun r => t r ≤ x j)
        have h0mem : (0 : Fin (m + 1)) ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ht0]; exact hxj_ge
        let rmax := S.max' ⟨0, h0mem⟩
        have hrmax_mem : rmax ∈ S := Finset.max'_mem S ⟨0, h0mem⟩
        have hrmax_le : t rmax ≤ x j := (Finset.mem_filter.mp hrmax_mem).2
        have hrmax_ne : rmax ≠ Fin.last m := by
          intro heq; rw [heq, htm] at hrmax_le; linarith
        have hrmax_lt : rmax.val < m := by
          have := rmax.isLt
          have hne_val : rmax.val ≠ m := fun h => hrmax_ne (Fin.ext h)
          omega
        let i : Fin m := ⟨rmax.val, hrmax_lt⟩
        refine ⟨i, hj, ?_, ?_⟩
        · have : i.castSucc = rmax := Fin.ext rfl
          rw [this]; exact hrmax_le
        · by_contra hge
          push Not at hge
          have hsucc_mem : i.succ ∈ S := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hge
          have hle_max : i.succ.val ≤ rmax.val := Finset.le_max' S i.succ hsucc_mem
          have hsucc_val : i.succ.val = rmax.val + 1 := rfl
          omega
    have hdyad_part : dyadSum f a b K = ∑ i : Fin m, ∑ j ∈ cell i, f (x j) * h := by
      unfold dyadSum
      rw [Finset.mul_sum, ← hcover, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp only [x, h]; ring
    have hcount_prefix : ∀ u ∈ Icc a b,
        let N := ((Finset.range (2 ^ K)).filter (fun j => x j < u)).card
        u - a ≤ (N : ℝ) * h ∧ (N : ℝ) * h ≤ u - a + h := by
      intro u hu
      let P := (Finset.range (2 ^ K)).filter (fun j => x j < u)
      have hP_range : ∃ N ≤ 2 ^ K, P = Finset.range N := by
        by_cases hemp : P = ∅
        · exact ⟨0, Nat.zero_le _, by simpa using hemp⟩
        · obtain ⟨j0, hj0⟩ := Finset.ne_empty_iff_nonempty.mp hemp
          let N := P.max' ⟨j0, hj0⟩ + 1
          have hN_le : N ≤ 2 ^ K := by
            have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem P ⟨j0, hj0⟩)).1
            omega
          refine ⟨N, hN_le, ?_⟩
          ext j
          simp only [Finset.mem_range]
          constructor
          · intro hj; exact Nat.lt_succ_of_le (Finset.le_max' P j hj)
          · intro hj
            have hle : j ≤ P.max' ⟨j0, hj0⟩ := Nat.lt_succ_iff.mp hj
            have hmax_mem := Finset.mem_filter.mp (Finset.max'_mem P ⟨j0, hj0⟩)
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
            have hxj_le : x j ≤ x (P.max' ⟨j0, hj0⟩) := by
              dsimp only [x]
              have : (j : ℝ) ≤ (P.max' ⟨j0, hj0⟩ : ℝ) := by exact_mod_cast hle
              nlinarith
            exact lt_of_le_of_lt hxj_le hmax_mem.2
      obtain ⟨N, hN_le, hP_eq⟩ := hP_range
      have hcard : P.card = N := by rw [hP_eq, Finset.card_range]
      dsimp only
      change u - a ≤ (P.card : ℝ) * h ∧ (P.card : ℝ) * h ≤ u - a + h
      rw [hcard]
      constructor
      · rcases eq_or_lt_of_le hN_le with rfl | hN_lt
        · have : ((2 ^ K : ℕ) : ℝ) * h = b - a := by
            dsimp only [h]; push_cast; field_simp
          linarith [hu.2]
        · have hnot : N ∉ P := by rw [hP_eq]; simp
          have hge : u ≤ x N := by
            by_contra hlt
            push Not at hlt
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hN_lt, hlt⟩)
          dsimp only [x] at hge; linarith
      · cases N with
        | zero => simp; linarith [hu.1]
        | succ N' =>
          have hmem : N' ∈ P := by rw [hP_eq]; simp
          have hlt : x N' < u := (Finset.mem_filter.mp hmem).2
          dsimp only [x] at hlt
          push_cast; linarith
    have hcell_card : ∀ i : Fin m,
        |((cell i).card : ℝ) * h - (t i.succ - t i.castSucc)| ≤ h := by
      intro i
      let P₁ := (Finset.range (2 ^ K)).filter (fun j => x j < t i.castSucc)
      let P₂ := (Finset.range (2 ^ K)).filter (fun j => x j < t i.succ)
      have hsub : P₁ ⊆ P₂ := by
        intro j hj
        simp only [P₁, P₂, Finset.mem_filter] at hj ⊢
        exact ⟨hj.1, lt_of_lt_of_le hj.2 (htmono (Fin.castSucc_le_succ i))⟩
      have hdiff : cell i = P₂ \ P₁ := by
        ext j
        simp only [cell, P₁, P₂, Finset.mem_sdiff, Finset.mem_filter]
        constructor
        · rintro ⟨hj, h1, h2⟩; exact ⟨⟨hj, h2⟩, fun h => not_lt_of_ge h1 h.2⟩
        · rintro ⟨⟨hj, h2⟩, h1⟩
          refine ⟨hj, ?_, h2⟩
          by_contra hlt; push Not at hlt; exact h1 ⟨hj, hlt⟩
      have hcard_sub : ((cell i).card : ℝ) = (P₂.card : ℝ) - (P₁.card : ℝ) := by
        rw [hdiff, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
      have hc₁ :=
        hcount_prefix (t i.castSucc) ⟨ht0 ▸ htmono (Fin.zero_le _), htm ▸ htmono (Fin.le_last _)⟩
      have hc₂ :=
        hcount_prefix (t i.succ) ⟨ht0 ▸ htmono (Fin.zero_le _), htm ▸ htmono (Fin.le_last _)⟩
      dsimp only at hc₁ hc₂
      change t i.castSucc - a ≤ (P₁.card : ℝ) * h ∧ (P₁.card : ℝ) * h ≤ t i.castSucc - a + h at hc₁
      change t i.succ - a ≤ (P₂.card : ℝ) * h ∧ (P₂.card : ℝ) * h ≤ t i.succ - a + h at hc₂
      rw [hcard_sub, sub_mul, abs_le]
      constructor <;> linarith
    rw [hdyad_part, ← Finset.sum_sub_distrib]
    have hcell_err : ∀ i : Fin m,
        |(∑ j ∈ cell i, f (x j) * h) - f (t i.castSucc) * (t i.succ - t i.castSucc)| ≤
          ε * ((cell i).card : ℝ) * h + |f (t i.castSucc)| * h := by
      intro i
      have hrew : (∑ j ∈ cell i, f (x j) * h) - f (t i.castSucc) * (t i.succ - t i.castSucc) =
          (∑ j ∈ cell i, (f (x j) - f (t i.castSucc)) * h) +
          f (t i.castSucc) * (((cell i).card : ℝ) * h - (t i.succ - t i.castSucc)) := by
        simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hrew]
      have hpart1 : |∑ j ∈ cell i,
        (f (x j) - f (t i.castSucc)) * h| ≤ ε * ((cell i).card : ℝ) * h := by
        calc |∑ j ∈ cell i, (f (x j) - f (t i.castSucc)) * h|
            ≤ ∑ j ∈ cell i, |(f (x j) - f (t i.castSucc)) * h| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ cell i, (ε * h) := by
              refine Finset.sum_le_sum fun j hj => ?_
              rw [abs_mul, abs_of_pos hh_pos]
              apply mul_le_mul_of_nonneg_right _ hh_pos.le
              simp only [cell, Finset.mem_filter] at hj
              have hti_mem : t i.castSucc ∈ Icc a b :=
                ⟨ht0 ▸ htmono (Fin.zero_le _), htm ▸ htmono (Fin.le_last _)⟩
              have hxj_mem : x j ∈ Icc a b := by
                have hti2 : t i.succ ≤ b := htm ▸ htmono (Fin.le_last _)
                exact ⟨le_trans hti_mem.1 hj.2.1, le_trans hj.2.2.le hti2⟩
              have hdist : |x j - t i.castSucc| < δ := by
                rw [abs_of_nonneg (sub_nonneg.mpr hj.2.1)]
                linarith [hj.2.2, hmesh i]
              exact hmod _ hxj_mem _ hti_mem hdist
          _ = ε * ((cell i).card : ℝ) * h := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
      have hpart2 : |f (t i.castSucc) * (((cell i).card : ℝ) * h - (t i.succ - t i.castSucc))| ≤
          |f (t i.castSucc)| * h := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hcell_card i) (abs_nonneg _)
      exact (abs_add_le _ _).trans (add_le_add hpart1 hpart2)
    have hsum_card : ∑ i : Fin m, ((cell i).card : ℝ) * h = b - a := by
      have hnat : ∑ i : Fin m, (cell i).card = 2 ^ K := by
        rw [← Finset.card_biUnion hdisj, hcover, Finset.card_range]
      rw [← Finset.sum_mul]
      have hcast : (∑ i : Fin m, ((cell i).card : ℝ)) = ((2 : ℝ) ^ K) := by
        exact_mod_cast hnat
      rw [hcast]
      dsimp only [h]
      field_simp
    calc |∑ i : Fin m, ((∑ j ∈ cell i, f (x j) * h) - f (t i.castSucc) * (t i.succ - t i.castSucc))|
        ≤ ∑ i : Fin m,
          |(∑ j ∈ cell i, f (x j) * h) - f (t i.castSucc) * (t i.succ - t i.castSucc)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin m, (ε * ((cell i).card : ℝ) * h + |f (t i.castSucc)| * h) :=
          Finset.sum_le_sum fun i _ => hcell_err i
      _ = ε * (∑ i : Fin m, ((cell i).card : ℝ) * h) + h * ∑ i : Fin m, |f (t i.castSucc)| := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
      _ = ε * (b - a) + ((b - a) / (2 : ℝ) ^ K) * ∑ i : Fin m, |f (t i.castSucc)| := by
          rw [hsum_card]
  have hlimL : Tendsto (fun K : ℕ =>
      |dyadSum f a b K - ∑ i : Fin m, f (t i.castSucc) * (t i.succ - t i.castSucc)|) atTop
      (𝓝 |rInt f a b - ∑ i : Fin m, f (t i.castSucc) * (t i.succ - t i.castSucc)|) :=
    ((tendsto_dyadSum_rInt hab.le hcont).sub_const _).abs
  have hlimR : Tendsto (fun K : ℕ =>
      ε * (b - a) + ((b - a) / (2 : ℝ) ^ K) * ∑ i : Fin m, |f (t i.castSucc)|) atTop
      (𝓝 (ε * (b - a))) := by
    have h2 : Tendsto (fun K : ℕ => ((1 / 2 : ℝ) ^ K)) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h0 : Tendsto (fun K : ℕ => ((b - a) / (2 : ℝ) ^ K) * ∑ i : Fin m, |f (t i.castSucc)|)
        atTop (𝓝 0) := by
      have hmul := (h2.const_mul (b - a)).mul_const (∑ i : Fin m, |f (t i.castSucc)|)
      simpa [div_eq_mul_inv, inv_pow, one_div] using hmul
    have hadd := (tendsto_const_nhds (x := ε * (b - a))).add h0
    simpa [add_zero] using hadd
  exact le_of_tendsto_of_tendsto hlimL hlimR (Eventually.of_forall hbound_k)

/-- Interval additivity of `rInt`: `rInt f a b + rInt f b c = rInt f a c`. -/
lemma rInt_add_adjacent {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hcont : ContinuousOn f (Icc a c)) :
    rInt f a b + rInt f b c = rInt f a c := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · rw [rInt_self, zero_add]
  rcases eq_or_lt_of_le hbc with rfl | hbc'
  · rw [rInt_self, add_zero]
  have hac : a < c := lt_trans hab' hbc'
  have hcont_ab : ContinuousOn f (Icc a b) := hcont.mono (Icc_subset_Icc_right hbc)
  have hcont_bc : ContinuousOn f (Icc b c) := hcont.mono (Icc_subset_Icc_left hab)
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at huc
  apply eq_of_forall_dist_le
  intro ε hε
  rw [Real.dist_eq]
  have hε' : 0 < ε / (2 * (c - a)) := div_pos hε (by linarith)
  obtain ⟨δ, hδ, hmod⟩ := huc (ε / (2 * (c - a))) hε'
  have hmod' : ∀ x ∈ Icc a c, ∀ y ∈ Icc a c, |x - y| < δ → |f x - f y| ≤ ε / (2 * (c - a)) := by
    intro x hx y hy hxy
    have := hmod x hx y hy (by rwa [Real.dist_eq])
    rw [Real.dist_eq] at this; exact this.le
  have hlim_ab := tendsto_dyadSum_rInt hab hcont_ab
  have hlim_bc := tendsto_dyadSum_rInt hbc hcont_bc
  have hlim_m : Tendsto (fun k : ℕ => (c - a) / (2 : ℝ) ^ k) atTop (𝓝 0) := by
    have h2 : Tendsto (fun k : ℕ => ((1 / 2 : ℝ) ^ k)) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [div_eq_mul_inv, inv_pow, one_div] using h2.const_mul (c - a)
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hlim_ab (ε / 4) (by linarith)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hlim_bc (ε / 4) (by linarith)
  obtain ⟨K₃, hK₃⟩ := Metric.tendsto_atTop.mp hlim_m δ hδ
  let K := max K₁ (max K₂ K₃)
  have hmesh_ca : (c - a) / (2 : ℝ) ^ K < δ := by
    have := hK₃ K (le_trans (le_max_right _ _) (le_max_right _ _))
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos (sub_pos.mpr hac) (by positivity))] at this
    exact this
  let N := 2 ^ K
  let t : Fin (2 * N + 1) → ℝ := fun i =>
    if i.val ≤ N then a + (i.val : ℝ) * (b - a) / (N : ℝ)
    else b + ((i.val - N : ℕ) : ℝ) * (c - b) / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have ht0 : t 0 = a := by simp [t]
  have htm : t (Fin.last (2 * N)) = c := by
    have hN0 : 0 < N := by positivity
    have hnot : ¬ (2 * N ≤ N) := by omega
    simp only [t, Fin.val_last, ite_eq_right hnot]
    have hsub : 2 * N - N = N := by omega
    rw [hsub, mul_div_cancel_left₀ _ hN_pos.ne']
    ring
  have ht_at_N : ∀ i : Fin (2 * N + 1), i.val = N → t i = b := by
    intro i hi
    simp only [t, hi, le_refl, ite_true]
    rw [mul_div_cancel_left₀ _ hN_pos.ne']
    ring
  have htmono : Monotone t := by
    intro i j hij
    have hij' : i.val ≤ j.val := hij
    by_cases hi : i.val ≤ N <;> by_cases hj : j.val ≤ N
    · simp only [t, ite_eq_left hi, ite_eq_left hj]
      have : (i.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hij'
      have : (i.val : ℝ) * (b - a) / (N : ℝ) ≤ (j.val : ℝ) * (b - a) / (N : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this (sub_nonneg.mpr hab)) hN_pos.le
      linarith
    · simp only [t, ite_eq_left hi, ite_eq_right hj]
      have h1 : (i.val : ℝ) * (b - a) / (N : ℝ) ≤ b - a := by
        rw [div_le_iff₀ hN_pos, mul_comm (b - a)]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (sub_nonneg.mpr hab)
      have h2 : 0 ≤ ((j.val - N : ℕ) : ℝ) * (c - b) / (N : ℝ) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hbc)) hN_pos.le
      linarith
    · omega
    · simp only [t, ite_eq_right hi, ite_eq_right hj]
      have hsub : ((i.val - N : ℕ) : ℝ) ≤ ((j.val - N : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_le_sub_right hij' N
      have : ((i.val - N : ℕ) : ℝ) * (c - b) / (N : ℝ) ≤
        ((j.val - N : ℕ) : ℝ) * (c - b) / (N : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsub (sub_nonneg.mpr hbc)) hN_pos.le
      linarith
  have hstep_val : ∀ i : Fin (2 * N),
      t i.succ - t i.castSucc = if i.val < N then (b - a) / (N : ℝ) else (c - b) / (N : ℝ) := by
    intro i
    by_cases hi : i.val < N
    · rw [ite_eq_left hi]
      have h1 : i.castSucc.val ≤ N := by simp; omega
      have h2 : i.succ.val ≤ N := by simp; omega
      simp only [t, ite_eq_left h1, ite_eq_left h2, Fin.val_succ, Fin.val_castSucc]
      push_cast
      field_simp [hN_pos.ne']
      ring
    · rw [ite_eq_right hi]
      have h1 : i.val ≥ N := by omega
      have h2 : ¬ (i.succ.val ≤ N) := by simp; omega
      by_cases heq : i.val = N
      · have hcs : i.castSucc.val = N := by simp [heq]
        rw [ht_at_N i.castSucc hcs]
        simp only [t, ite_eq_right h2, Fin.val_succ, heq]
        have : N + 1 - N = 1 := by omega
        rw [this]; push_cast; ring
      · have h1' : ¬ (i.castSucc.val ≤ N) := by simp; omega
        simp only [t, ite_eq_right h1', ite_eq_right h2, Fin.val_succ, Fin.val_castSucc]
        have hsub : i.val + 1 - N = (i.val - N) + 1 := by omega
        rw [hsub]
        push_cast
        field_simp [hN_pos.ne']
        ring
  have hmesh : ∀ i : Fin (2 * N), t i.succ - t i.castSucc < δ := by
    intro i
    rw [hstep_val i]
    have hca_eq : (c - a) / (N : ℝ) < δ := by simpa [N] using hmesh_ca
    split_ifs
    · have : (b - a) / (N : ℝ) ≤ (c - a) / (N : ℝ) := div_le_div_of_nonneg_right (by
        linarith) hN_pos.le
      linarith
    · have : (c - b) / (N : ℝ) ≤ (c - a) / (N : ℝ) := div_le_div_of_nonneg_right (by
        linarith) hN_pos.le
      linarith
  have hsum_eq : ∑ i : Fin (2 * N), f (t i.castSucc) * (t i.succ - t i.castSucc) =
      dyadSum f a b K + dyadSum f b c K := by
    have hsplit : ∑ i : Fin (2 * N), f (t i.castSucc) * (t i.succ - t i.castSucc) =
        (∑ j : Fin N, f (t ⟨j.val, by omega⟩) * ((b - a) / (N : ℝ))) +
        (∑ j : Fin N, f (t ⟨N + j.val, by omega⟩) * ((c - b) / (N : ℝ))) := by
      have hadd := Fin.sum_univ_add (a := N) (b := N)
        (f := fun i : Fin (N + N) =>
          let i' : Fin (2 * N) := ⟨i.val, by omega⟩
          f (t i'.castSucc) * (t i'.succ - t i'.castSucc))
      have heq0 : ∑ i : Fin (2 * N), f (t i.castSucc) * (t i.succ - t i.castSucc) =
          ∑ i : Fin (N + N),
            let i' : Fin (2 * N) := ⟨i.val, by omega⟩
            f (t i'.castSucc) * (t i'.succ - t i'.castSucc) := by
        refine Fintype.sum_equiv (finCongr (by omega : 2 * N = N + N)) _ _ (fun i => rfl)
      rw [heq0, hadd]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hlt : (Fin.castAdd N j).val < N := j.isLt
        dsimp only
        rw [hstep_val ⟨(Fin.castAdd N j).val, by omega⟩, ite_eq_left hlt]
        rfl
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hge : ¬ ((Fin.natAdd N j).val < N) := by simp
        dsimp only
        rw [hstep_val ⟨(Fin.natAdd N j).val, by omega⟩, ite_eq_right hge]
        rfl
    rw [hsplit]
    congr 1
    · unfold dyadSum
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hle : j.val ≤ N := j.isLt.le
      simp only [t, ite_eq_left hle, N]; push_cast; ring
    · unfold dyadSum
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj0 : j.val = 0
      · have heqN : N + j.val = N := by omega
        rw [ht_at_N ⟨N + j.val, by omega⟩ heqN, hj0]
        simp [N]; ring
      · have hgt : ¬ (N + j.val ≤ N) := by omega
        simp only [t, ite_eq_right hgt, N]
        have hsub : N + j.val - N = j.val := by omega
        rw [hsub]; push_cast; ring
  have happ := abs_rInt_sub_partition_le hac hcont hε' hmod' t ht0 htm htmono hmesh
  rw [hsum_eq] at happ
  have h1 := hK₁ K (le_max_left _ _)
  have h2 := hK₂ K (le_trans (le_max_left _ _) (le_max_right _ _))
  rw [Real.dist_eq] at h1 h2
  have hca_ne : c - a ≠ 0 := sub_ne_zero.mpr hac.ne'
  have hprod_eq : ε / (2 * (c - a)) * (c - a) = ε / 2 := by field_simp [hca_ne]
  rw [hprod_eq] at happ
  have htri : |(rInt f a b + rInt f b c) - rInt f a c| ≤
      |rInt f a b - dyadSum f a b K| + |rInt f b c - dyadSum f b c K| +
      |rInt f a c - (dyadSum f a b K + dyadSum f b c K)| := by
    have : (rInt f a b + rInt f b c) - rInt f a c =
        (rInt f a b - dyadSum f a b K) + (rInt f b c - dyadSum f b c K) -
        (rInt f a c - (dyadSum f a b K + dyadSum f b c K)) := by ring
    rw [this]
    calc |(rInt f a b - dyadSum f a b K) + (rInt f b c - dyadSum f b c K) -
            (rInt f a c - (dyadSum f a b K + dyadSum f b c K))|
        ≤ |(rInt f a b - dyadSum f a b K) + (rInt f b c - dyadSum f b c K)| +
            |rInt f a c - (dyadSum f a b K + dyadSum f b c K)| := abs_sub _ _
      _ ≤ |rInt f a b - dyadSum f a b K| + |rInt f b c - dyadSum f b c K| +
            |rInt f a c - (dyadSum f a b K + dyadSum f b c K)| := by
            linarith [abs_add_le (rInt f a b - dyadSum f a b K) (rInt f b c - dyadSum f b c K)]
  rw [abs_sub_comm (rInt f a b), abs_sub_comm (rInt f b c)] at htri
  linarith

/-- Negation substitution for `rInt`: `rInt (fun x => f (-x)) (-b) (-a) = rInt f a b`. -/
lemma rInt_comp_neg {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) :
    rInt (fun x => f (-x)) (-b) (-a) = rInt f a b := by
  have hmaps : MapsTo (fun x => -x) (Icc (-b) (-a)) (Icc a b) := by
    intro x hx; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hcont_neg : ContinuousOn (fun x => f (-x)) (Icc (-b) (-a)) :=
    hcont.comp continuousOn_neg hmaps
  have hdiff : Tendsto (fun k : ℕ => dyadSum (fun x => f (-x)) (-b) (-a) k - dyadSum f a b k)
      atTop (𝓝 0) := by
    have heq : ∀ k : ℕ,
        dyadSum (fun x => f (-x)) (-b) (-a) k - dyadSum f a b k =
          ((b - a) / (2 : ℝ) ^ k) * (f b - f a) := by
      intro k
      unfold dyadSum
      have hsub : -a - -b = b - a := by ring
      rw [hsub, ← mul_sub]
      congr 1
      let N := 2 ^ k
      have hNne : (N : ℝ) ≠ 0 := by positivity
      have hcastN : ((2 : ℝ) ^ k) = (N : ℝ) := by dsimp only [N]; push_cast; rfl
      rw [hcastN]
      have hrefl : ∑ j ∈ Finset.range N, f (-(-b + (j : ℝ) * (b - a) / (N : ℝ))) =
          ∑ j ∈ Finset.range N, f (a + ((j + 1 : ℕ) : ℝ) * (b - a) / (N : ℝ)) := by
        rw [← Finset.sum_range_reflect (fun j => f (-(-b + (j : ℝ) * (b - a) / (N : ℝ)))) N]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < N := Finset.mem_range.mp hj
        congr 1
        have hcast : ((N - 1 - j : ℕ) : ℝ) = (N : ℝ) - ((j + 1 : ℕ) : ℝ) := by
          have : N - 1 - j + (j + 1) = N := by omega
          have h1 : ((N - 1 - j : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast this
          linarith
        rw [hcast]
        field_simp [hNne]
        ring
      change (∑ j ∈ Finset.range N, f (-(-b + (j : ℝ) * (b - a) / (N : ℝ)))) -
          (∑ j ∈ Finset.range N, f (a + (j : ℝ) * (b - a) / (N : ℝ))) = f b - f a
      rw [hrefl, ← Finset.sum_sub_distrib]
      have htele := Finset.sum_range_sub (fun j : ℕ => f (a + (j : ℝ) * (b - a) / (N : ℝ))) N
      rw [htele]
      have hright : a + (N : ℝ) * (b - a) / (N : ℝ) = b := by field_simp [hNne]; ring
      simp [hright]
    simp_rw [heq]
    have h2 : Tendsto (fun k : ℕ => ((1 / 2 : ℝ) ^ k)) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [div_eq_mul_inv, inv_pow, one_div] using (h2.const_mul (b - a)).mul_const (f b - f a)
  have h1 := tendsto_dyadSum_rInt (neg_le_neg hab) hcont_neg
  have h2 := tendsto_dyadSum_rInt hab hcont
  have hsub := h1.sub h2
  have h0 := tendsto_nhds_unique hsub hdiff
  linarith

/-- Fundamental Theorem of Calculus for `rInt`. -/
lemma rInt_eq_sub_of_hasDerivAt {F f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF_cont : ContinuousOn F (Icc a b))
    (hf_cont : ContinuousOn f (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x) :
    rInt f a b = F b - F a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [rInt_self, sub_self]
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hf_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  apply eq_of_forall_dist_le
  intro ε hε
  rw [Real.dist_eq]
  have hε' : 0 < ε / (2 * (b - a)) := div_pos hε (by linarith)
  obtain ⟨δ, hδ, hmod⟩ := huc (ε / (2 * (b - a))) hε'
  have hlim := tendsto_dyadSum_rInt hab hf_cont
  have hmesh : Tendsto (fun k : ℕ => (b - a) / (2 : ℝ) ^ k) atTop (𝓝 0) := by
    have h2 : Tendsto (fun k : ℕ => ((1 / 2 : ℝ) ^ k)) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [div_eq_mul_inv, inv_pow, one_div] using h2.const_mul (b - a)
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (by linarith)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hmesh δ hδ
  let K := max K₁ K₂
  let h := (b - a) / (2 : ℝ) ^ K
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hlt) (by positivity)
  have hh_lt : h < δ := by
    have := hK₂ K (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos] at this
    exact this
  let x : ℕ → ℝ := fun j => a + (j : ℝ) * h
  have htele : F b - F a = ∑ j ∈ Finset.range (2 ^ K), (F (x (j + 1)) - F (x j)) := by
    have ht := Finset.sum_range_sub (fun j : ℕ => F (x j)) (2 ^ K)
    have hx0 : x 0 = a := by simp [x]
    have hxN : x (2 ^ K) = b := by
      dsimp only [x, h]; push_cast; field_simp; ring
    rw [ht, hx0, hxN]
  have hmvt_diff : |(F b - F a) - dyadSum f a b K| ≤ ε / 2 := by
    rw [htele]
    unfold dyadSum
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hcell : ∀ j ∈ Finset.range (2 ^ K),
        |(F (x (j + 1)) - F (x j)) - h * f (x j)| ≤ (ε / (2 * (b - a))) * h := by
      intro j hj
      have hjlt : j < 2 ^ K := Finset.mem_range.mp hj
      have hxj_lt : x j < x (j + 1) := by dsimp only [x]; push_cast; linarith
      have hsub_eq : x (j + 1) - x j = h := by dsimp only [x]; push_cast; ring
      have hsubIcc : Icc (x j) (x (j + 1)) ⊆ Icc a b := by
        intro u hu
        have h2k : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
        have hxj_ge : a ≤ x j := by
          dsimp only [x]; linarith [mul_nonneg (Nat.cast_nonneg j) hh_pos.le]
        have hxj1_le : x (j + 1) ≤ b := by
          dsimp only [x, h]
          have hle : ((j + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast hjlt
          have : ((j + 1 : ℕ) : ℝ) * ((b - a) / (2 : ℝ) ^ K) ≤ b - a := by
            rw [mul_div_assoc', div_le_iff₀ h2k, mul_comm (b - a)]
            exact mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hab)
          linarith
        exact ⟨le_trans hxj_ge hu.1, le_trans hu.2 hxj1_le⟩
      have hsubIoo : Ioo (x j) (x (j + 1)) ⊆ Ioo a b := by
        intro u hu
        have h2k : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
        have hxj_ge : a ≤ x j := by
          dsimp only [x]; linarith [mul_nonneg (Nat.cast_nonneg j) hh_pos.le]
        have hxj1_le : x (j + 1) ≤ b := by
          dsimp only [x, h]
          have hle : ((j + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast hjlt
          have : ((j + 1 : ℕ) : ℝ) * ((b - a) / (2 : ℝ) ^ K) ≤ b - a := by
            rw [mul_div_assoc', div_le_iff₀ h2k, mul_comm (b - a)]
            exact mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hab)
          linarith
        exact ⟨lt_of_le_of_lt hxj_ge hu.1, lt_of_lt_of_le hu.2 hxj1_le⟩
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope hxj_lt
        (hF_cont.mono hsubIcc) (fun u hu => hderiv u (hsubIoo hu))
      have hFc : F (x (j + 1)) - F (x j) = f c * h := by
        rw [hsub_eq] at hslope
        rw [hslope, div_mul_cancel₀ _ hh_pos.ne']
      rw [hFc, show f c * h - h * f (x j) = (f c - f (x j)) * h by ring, abs_mul, abs_of_pos hh_pos]
      apply mul_le_mul_of_nonneg_right _ hh_pos.le
      have hdist : dist c (x j) < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
        linarith [hc.2, hsub_eq]
      have hm := hmod c (hsubIcc ⟨hc.1.le, hc.2.le⟩) (x j) (hsubIcc ⟨le_rfl, hxj_lt.le⟩) hdist
      rw [Real.dist_eq] at hm
      exact hm.le
    calc |∑ j ∈ Finset.range (2 ^ K),
      ((F (x (j + 1)) - F (x j)) - (b - a) / (2 : ℝ) ^ K * f (a + (j : ℝ) * (b - a) / (2 : ℝ) ^ K))|
        = |∑ j ∈ Finset.range (2 ^ K), ((F (x (j + 1)) - F (x j)) - h * f (x j))| := by
            congr 1; refine Finset.sum_congr rfl fun j _ => ?_; dsimp only [x, h]; ring_nf
      _ ≤ ∑ j ∈ Finset.range (2 ^ K), |(F (x (j + 1)) - F (x j)) - h * f (x j)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range (2 ^ K), ((ε / (2 * (b - a))) * h) := Finset.sum_le_sum hcell
      _ = ε / 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            dsimp only [h]
            have hba : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
            have h2k : ((2 : ℝ) ^ K) ≠ 0 := by positivity
            push_cast
            field_simp [hba, h2k]
  have h1 := hK₁ K (le_max_left _ _)
  rw [Real.dist_eq] at h1
  calc |rInt f a b - (F b - F a)|
      = |(rInt f a b - dyadSum f a b K) - ((F b - F a) - dyadSum f a b K)| := by ring_nf
    _ ≤ |rInt f a b - dyadSum f a b K| + |(F b - F a) - dyadSum f a b K| := abs_sub _ _
    _ = |dyadSum f a b K - rInt f a b| + |(F b - F a) - dyadSum f a b K| := by rw [abs_sub_comm]
    _ ≤ ε := by linarith

/-! ### 1D Gaussian Density, Normalization, CDF, Quantile, Moments & MGF -/

/-- Unnormalized standard Gaussian weight `exp(-x² / 2)`. -/
noncomputable def gaussWeight (x : ℝ) : ℝ := rexp (-(x ^ 2 / 2))

lemma gaussWeight_pos (x : ℝ) : 0 < gaussWeight x := rexp_pos _
lemma gaussWeight_nonneg (x : ℝ) : 0 ≤ gaussWeight x := rexp_nonneg _

lemma continuous_gaussWeight : Continuous gaussWeight :=
  continuous_rexp.comp ((continuous_pow 2).div_const 2).neg

lemma gaussWeight_neg (x : ℝ) : gaussWeight (-x) = gaussWeight x := by
  simp [gaussWeight]

lemma gaussWeight_le_exp_neg_abs (x : ℝ) : gaussWeight x ≤ rexp (1 / 2 - |x|) := by
  unfold gaussWeight
  rw [rexp_le_rexp]
  have hsq : 0 ≤ (|x| - 1) ^ 2 := sq_nonneg _
  rw [show x ^ 2 = |x| ^ 2 by rw [sq_abs]]
  nlinarith

lemma abs_pow_mul_gaussWeight_le (p : ℕ) (x : ℝ) :
    |x| ^ p * gaussWeight x ≤ (p.factorial : ℝ) * (2 : ℝ) ^ p * rexp (1 / 2 - |x| / 2) := by
  have hnn : 0 ≤ |x| / 2 := div_nonneg (abs_nonneg x) (by norm_num)
  have h1 : (|x| / 2) ^ p / (p.factorial : ℝ) ≤ rexp (|x| / 2) := by
    have h := rexp_sum_range_le hnn (p + 1)
    have ht := Finset.single_le_sum (f := expTerm (|x| / 2))
      (fun n _ => expTerm_nonneg hnn n)
      (Finset.mem_range.mpr (Nat.lt_succ_self p))
    simpa [expTerm] using ht.trans h
  have h2 : |x| ^ p ≤ (p.factorial : ℝ) * (2 : ℝ) ^ p * rexp (|x| / 2) := by
    rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h1
    linarith
  have hrhs_nn : 0 ≤ (p.factorial : ℝ) * (2 : ℝ) ^ p * rexp (|x| / 2) :=
    mul_nonneg (by positivity) (rexp_nonneg _)
  calc |x| ^ p * gaussWeight x
      ≤ ((p.factorial : ℝ) * (2 : ℝ) ^ p * rexp (|x| / 2)) * rexp (1 / 2 - |x|) :=
        mul_le_mul h2 (gaussWeight_le_exp_neg_abs x) (gaussWeight_nonneg x) hrhs_nn
    _ = (p.factorial : ℝ) * (2 : ℝ) ^ p * rexp (1 / 2 - |x| / 2) := by
        rw [mul_assoc, ← rexp_add]; congr 2; ring

lemma continuous_rexp_neg_half : Continuous (fun x : ℝ => rexp (-(x / 2))) :=
  continuous_rexp.comp (continuous_id.div_const 2).neg

lemma rInt_rexp_neg_half_le {a b : ℝ} (hab : a ≤ b) :
    rInt (fun x => rexp (-(x / 2))) a b = 2 * (rexp (-(a / 2)) - rexp (-(b / 2))) := by
  have hF : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -2 * rexp (-(t / 2))) (rexp (-(x / 2))) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -(t / 2)) (-(1 / 2 : ℝ)) x :=
      hasDerivAt_neg' (hasDerivAt_div_const' (2 : ℝ) (hasDerivAt_id x))
    have h2 : HasDerivAt (fun t : ℝ => rexp (-(t / 2))) (rexp (-(x / 2)) * -(1 / 2)) x := by
      simpa [Function.comp_def] using (hasDerivAt_rexp (-(x / 2))).comp x h1
    have h3 := hasDerivAt_const_mul' (-2 : ℝ) h2
    convert h3 using 1; ring
  have hcontF : ContinuousOn (fun t : ℝ => -2 * rexp (-(t / 2))) (Icc a b) :=
    (continuous_const.mul continuous_rexp_neg_half).continuousOn
  rw [rInt_eq_sub_of_hasDerivAt hab hcontF continuous_rexp_neg_half.continuousOn (fun x _ => hF x)]
  ring

lemma cauchySeq_symm_rInt_of_exp_decay {g : ℝ → ℝ} (hg_cont : Continuous g)
    {C : ℝ} (hC : 0 ≤ C) (hdecay : ∀ x : ℝ, |g x| ≤ C * rexp (-(|x| / 2))) :
    CauchySeq (fun M : ℕ => rInt g (-(M : ℝ)) (M : ℝ)) := by
  have htail : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → |rInt g a b| ≤ 2 * C * rexp (-(a / 2)) := by
    intro a b ha hab
    have hle1 : rInt g a b ≤ rInt (fun x => C * rexp (-(x / 2))) a b := by
      refine rInt_mono hab hg_cont.continuousOn
        (continuous_const.mul continuous_rexp_neg_half).continuousOn ?_
      intro x hx
      have hx0 : 0 ≤ x := le_trans ha hx.1
      have hd := hdecay x
      rw [abs_of_nonneg hx0] at hd
      exact (le_abs_self (g x)).trans hd
    have hle2 : rInt (fun x => (-C) * rexp (-(x / 2))) a b ≤ rInt g a b := by
      refine rInt_mono hab
        (continuous_const.mul continuous_rexp_neg_half).continuousOn
        hg_cont.continuousOn ?_
      intro x hx
      have hx0 : 0 ≤ x := le_trans ha hx.1
      have hd := hdecay x
      rw [abs_of_nonneg hx0] at hd
      have h1 := (abs_le.mp hd).1
      linarith
    have heval : rInt (fun x => C * rexp (-(x / 2))) a b =
      2 * C * (rexp (-(a / 2)) - rexp (-(b / 2))) := by
      rw [rInt_const_mul C hab continuous_rexp_neg_half.continuousOn, rInt_rexp_neg_half_le hab]
      ring
    have heval_neg : rInt (fun x => (-C) * rexp (-(x / 2))) a b =
      -(2 * C * (rexp (-(a / 2)) - rexp (-(b / 2)))) := by
      rw [rInt_const_mul (-C) hab continuous_rexp_neg_half.continuousOn, rInt_rexp_neg_half_le hab]
      ring
    rw [heval] at hle1
    rw [heval_neg] at hle2
    have hnn : 0 ≤ 2 * C * rexp (-(b / 2)) := mul_nonneg (by linarith) (rexp_nonneg _)
    rw [abs_le]
    constructor <;> linarith
  have htail_neg : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → |rInt g (-b) (-a)| ≤ 2 * C * rexp (-(a / 2)) := by
    intro a b ha hab
    have hrew : rInt g (-b) (-a) = rInt (fun x => g (-x)) a b := by
      have h := rInt_comp_neg (f := fun x => g (-x)) hab (hg_cont.comp continuous_neg).continuousOn
      simpa [neg_neg] using h
    rw [hrew]
    have hle1 : rInt (fun x => g (-x)) a b ≤ rInt (fun x => C * rexp (-(x / 2))) a b := by
      refine rInt_mono hab (hg_cont.comp continuous_neg).continuousOn
        (continuous_const.mul continuous_rexp_neg_half).continuousOn ?_
      intro x hx
      have hx0 : 0 ≤ x := le_trans ha hx.1
      have hd := hdecay (-x)
      rw [abs_neg, abs_of_nonneg hx0] at hd
      exact (le_abs_self _).trans hd
    have hle2 : rInt (fun x => (-C) * rexp (-(x / 2))) a b ≤ rInt (fun x => g (-x)) a b := by
      refine rInt_mono hab
        (continuous_const.mul continuous_rexp_neg_half).continuousOn
        (hg_cont.comp continuous_neg).continuousOn ?_
      intro x hx
      have hx0 : 0 ≤ x := le_trans ha hx.1
      have hd := hdecay (-x)
      rw [abs_neg, abs_of_nonneg hx0] at hd
      have h1 := (abs_le.mp hd).1
      linarith
    have heval : rInt (fun x => C * rexp (-(x / 2))) a b =
      2 * C * (rexp (-(a / 2)) - rexp (-(b / 2))) := by
      rw [rInt_const_mul C hab continuous_rexp_neg_half.continuousOn, rInt_rexp_neg_half_le hab];
        ring
    have heval_neg : rInt (fun x => (-C) * rexp (-(x / 2))) a b =
      -(2 * C * (rexp (-(a / 2)) - rexp (-(b / 2)))) := by
      rw [rInt_const_mul (-C) hab continuous_rexp_neg_half.continuousOn,
        rInt_rexp_neg_half_le hab]; ring
    rw [heval] at hle1; rw [heval_neg] at hle2
    have hnn : 0 ≤ 2 * C * rexp (-(b / 2)) := mul_nonneg (by linarith) (rexp_nonneg _)
    rw [abs_le]; constructor <;> linarith
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have htend : Tendsto (fun M : ℕ => 4 * C * rexp (-((M : ℝ) / 2))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun M : ℕ => -((M : ℝ) / 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (by
        norm_num))
    simpa using (tendsto_rexp_atBot.comp hneg).const_mul (4 * C)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend ε hε
  refine ⟨K, fun m hm n hn => ?_⟩
  rw [Real.dist_eq]
  have hstep : ∀ p q : ℕ, K ≤ p → p ≤ q →
      |rInt g (-(q : ℝ)) (q : ℝ) - rInt g (-(p : ℝ)) (p : ℝ)| < ε := by
    intro p q hKp hpq
    have hpq' : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpq
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have h1 := rInt_add_adjacent (f := g) (a := -(q : ℝ)) (b := -(p : ℝ)) (c := (q : ℝ))
      (by linarith) (by linarith) hg_cont.continuousOn
    have h2 := rInt_add_adjacent (f := g) (a := -(p : ℝ)) (b := (p : ℝ)) (c := (q : ℝ))
      (by linarith) hpq' hg_cont.continuousOn
    have hdiff : rInt g (-(q : ℝ)) (q : ℝ) - rInt g (-(p : ℝ)) (p : ℝ) =
        rInt g (-(q : ℝ)) (-(p : ℝ)) + rInt g (p : ℝ) (q : ℝ) := by linarith
    rw [hdiff]
    have hb1 := htail_neg hp_nn hpq'
    have hb2 := htail hp_nn hpq'
    have hlt := hK p hKp
    have hnn4 : 0 ≤ 4 * C * rexp (-((p : ℝ) / 2)) := mul_nonneg (by linarith) (rexp_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn4] at hlt
    calc |rInt g (-(q : ℝ)) (-(p : ℝ)) + rInt g (p : ℝ) (q : ℝ)|
        ≤ |rInt g (-(q : ℝ)) (-(p : ℝ))| + |rInt g (p : ℝ) (q : ℝ)| := abs_add_le _ _
      _ ≤ 4 * C * rexp (-((p : ℝ) / 2)) := by linarith
      _ < ε := hlt
  rcases le_total n m with hnm | hmn
  · exact hstep n m hn hnm
  · rw [abs_sub_comm]; exact hstep m n hm hmn

/-- Normalizing constant `gaussNorm = ∫_{-∞}^∞ exp(-x²/2) dx` (equals `√(2π)`, value never
needed). -/
noncomputable def gaussNorm : ℝ := limUnder atTop (fun M : ℕ => rInt gaussWeight (-(M : ℝ)) (M : ℝ))

lemma tendsto_gaussNorm :
    Tendsto (fun M : ℕ => rInt gaussWeight (-(M : ℝ)) (M : ℝ)) atTop (𝓝 gaussNorm) := by
  refine (cauchySeq_symm_rInt_of_exp_decay continuous_gaussWeight (C :=
    rexp (1 / 2)) (rexp_nonneg _) ?_).tendsto_limUnder
  intro x
  rw [abs_of_pos (gaussWeight_pos x)]
  calc gaussWeight x ≤ rexp (1 / 2 - |x|) := gaussWeight_le_exp_neg_abs x
    _ ≤ rexp (1 / 2 - |x| / 2) := by rw [rexp_le_rexp]; linarith [abs_nonneg x]
    _ = rexp (1 / 2) * rexp (-(|x| / 2)) := by rw [sub_eq_add_neg, rexp_add]

lemma gaussNorm_pos : 0 < gaussNorm := by
  have h1 : 2 * rexp (-(1 / 2 : ℝ)) ≤ rInt gaussWeight (-1) 1 := by
    have hmono := rInt_mono (f := fun _ => rexp (-(1 / 2 : ℝ))) (g := gaussWeight)
      (by norm_num : (-1 : ℝ) ≤ 1) continuousOn_const continuous_gaussWeight.continuousOn ?_
    · rw [rInt_const _ (by norm_num : (-1 : ℝ) ≤ 1)] at hmono; linarith
    · intro x hx
      unfold gaussWeight
      rw [rexp_le_rexp]
      have : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      linarith
  have hmono_M : ∀ M : ℕ, 1 ≤ M → rInt gaussWeight (-1) 1 ≤ rInt gaussWeight (-(M : ℝ)) (M : ℝ) :=
    by
    intro M hM
    have hM' : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have h1' := rInt_add_adjacent (f := gaussWeight) (by linarith : -(M : ℝ) ≤ -1) (by
      linarith : (-1 : ℝ) ≤ (M : ℝ))
      continuous_gaussWeight.continuousOn
    have h2' := rInt_add_adjacent (f := gaussWeight) (by norm_num : (-1 : ℝ) ≤ 1) hM'
      continuous_gaussWeight.continuousOn
    have hnn1 := rInt_nonneg (by linarith : -(M : ℝ) ≤ -1) continuous_gaussWeight.continuousOn
      (fun x _ => gaussWeight_nonneg x)
    have hnn2 := rInt_nonneg hM' continuous_gaussWeight.continuousOn
      (fun x _ => gaussWeight_nonneg x)
    linarith
  have hge : rInt gaussWeight (-1) 1 ≤ gaussNorm :=
    ge_of_tendsto tendsto_gaussNorm (eventually_atTop.mpr ⟨1, hmono_M⟩)
  have hpos : 0 < 2 * rexp (-(1 / 2 : ℝ)) := mul_pos two_pos (rexp_pos _)
  linarith

/-- Symmetric improper standard Gaussian expectation `E[h(Z)] = (1 / gaussNorm) * lim_{M→∞}
∫_{-M}^M h(z) e^{-z²/2} dz`. -/
noncomputable def gaussInt (h : ℝ → ℝ) : ℝ :=
  gaussNorm⁻¹ * limUnder atTop (fun M : ℕ => rInt (fun z => h z * gaussWeight z) (-(M : ℝ)) (M : ℝ))

lemma gaussInt_one : gaussInt (fun _ => 1) = 1 := by
  unfold gaussInt
  simp only [one_mul]
  change gaussNorm⁻¹ * gaussNorm = 1
  exact inv_mul_cancel₀ gaussNorm_pos.ne'

lemma tendsto_gaussInt_of_exp_decay {h : ℝ → ℝ} (hh : Continuous h)
    {C : ℝ} (hC : 0 ≤ C) (hd : ∀ x, |h x * gaussWeight x| ≤ C * rexp (-(|x| / 2))) :
    Tendsto (fun M : ℕ => gaussNorm⁻¹ * rInt (fun z => h z * gaussWeight z) (-(M : ℝ)) (M : ℝ))
      atTop (𝓝 (gaussInt h)) :=
  ((cauchySeq_symm_rInt_of_exp_decay (hh.mul continuous_gaussWeight) hC
    hd).tendsto_limUnder).const_mul _

/-- Standard Gaussian CDF `Φ(x) = (1 / gaussNorm) * lim_{M→∞} ∫_{-M}^x e^{-z²/2} dz`. -/
noncomputable def gaussCDF (x : ℝ) : ℝ :=
  gaussNorm⁻¹ * limUnder atTop (fun M : ℕ => rInt gaussWeight (-(M : ℝ)) x)


end RiemannGaussian
end SolveAll.AdaptiveMinimaxNonparametricTesting

end

end Papers.adaptive_minimax_testing
