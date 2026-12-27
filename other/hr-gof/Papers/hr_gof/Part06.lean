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

public import Papers.hr_gof.Part05

/-!
# Unconditional Impossibility of Consistent and Everywhere-Nontrivial Goodness-of-Fit Testing for
the Hüsler–Reiss Domain of Attraction (Part 6)

Part 6 of 13 of the Lean 4 formalization of Hexagon `2612.00918v1`.
-/

namespace Papers.hr_gof

@[expose] public section

open Filter Topology Matrix Set
open scoped ENNReal NNReal BigOperators Function
namespace SolveAll.HuslerReissDomainGoodnessOfFit
section MeasuresAndInvariance
open SubProbMeasure
section OrthogonalInvariance

/-- Exact 2D rotational invariance of `stdNormal.prod stdNormal` on compactly supported continuous
`[0, 1]` functions. -/
lemma stdNormal_prod_expect_rot {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    {h : ℝ × ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hh_cont : Continuous h) (hh0 : ∀ p, 0 ≤ h p) (hh1 : ∀ p, h p ≤ 1)
    (hsupp : ∀ p : ℝ × ℝ, R ≤ |p.1| ∨ R ≤ |p.2| → h p = 0) :
    (stdNormal.prod stdNormal).expect (h ∘ rot2D c s) = (stdNormal.prod stdNormal).expect h := by
  -- Support of h ∘ rot2D c s is contained in [-2*R, 2*R]^2
  have hsupp_rot : ∀ p : ℝ × ℝ, 2 * R ≤ |p.1| ∨ 2 * R ≤ |p.2| → (h ∘ rot2D c s) p = 0 :=
    fun p hp => by
    apply hsupp
    by_contra hlt
    push Not at hlt
    have hnorm : (c * p.1 - s * p.2) ^ 2 + (s * p.1 + c * p.2) ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      calc (c * p.1 - s * p.2) ^ 2 + (s * p.1 + c * p.2) ^ 2
          = (c ^ 2 + s ^ 2) * (p.1 ^ 2 + p.2 ^ 2) := by ring
        _ = p.1 ^ 2 + p.2 ^ 2 := by rw [hcs, one_mul]
    have h1 : (c * p.1 - s * p.2) ^ 2 < R ^ 2 := by
      rw [← sq_abs (c * p.1 - s * p.2)]; exact sq_lt_sq' (by
        linarith [abs_nonneg (c * p.1 - s * p.2)]) hlt.1
    have h2 : (s * p.1 + c * p.2) ^ 2 < R ^ 2 := by
      rw [← sq_abs (s * p.1 + c * p.2)]; exact sq_lt_sq' (by
        linarith [abs_nonneg (s * p.1 + c * p.2)]) hlt.2
    rcases hp with hp1 | hp2
    · have hge : (2 * R) ^ 2 ≤ p.1 ^ 2 := by
        rw [← sq_abs p.1]; exact sq_le_sq' (by linarith) hp1
      linarith [sq_nonneg p.2, sq_nonneg R]
    · have hge : (2 * R) ^ 2 ≤ p.2 ^ 2 := by
        rw [← sq_abs p.2]; exact sq_le_sq' (by linarith) hp2
      linarith [sq_nonneg p.1, sq_nonneg R]
  let F : ℝ × ℝ → ℝ := fun p => h p * gaussWeight p.1 * gaussWeight p.2 / (gaussZ * gaussZ)
  have hF_cont : Continuous F :=
    (((hh_cont.mul (gaussWeight_continuous.comp continuous_fst)).mul
      (gaussWeight_continuous.comp continuous_snd)).div_const (gaussZ * gaussZ))
  have hF_supp : ∀ p : ℝ × ℝ, R ≤ |p.1| ∨ R ≤ |p.2| → F p = 0 := fun p hp => by
    simp only [F, hsupp p hp, zero_mul, zero_div]
  have hgw_rot : ∀ p : ℝ × ℝ,
      gaussWeight (rot2D c s p).1 * gaussWeight (rot2D c s p).2 =
        gaussWeight p.1 * gaussWeight p.2 := fun p => by
    simp only [gaussWeight, rot2D, ← rexp_add]
    congr 1
    have hnorm : (c * p.1 - s * p.2) ^ 2 + (s * p.1 + c * p.2) ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      calc (c * p.1 - s * p.2) ^ 2 + (s * p.1 + c * p.2) ^ 2
          = (c ^ 2 + s ^ 2) * (p.1 ^ 2 + p.2 ^ 2) := by ring
        _ = p.1 ^ 2 + p.2 ^ 2 := by rw [hcs, one_mul]
    linarith
  have hF_rot_eq : ∀ p : ℝ × ℝ,
      (h ∘ rot2D c s) p * gaussWeight p.1 * gaussWeight p.2 / (gaussZ * gaussZ) =
        F (rot2D c s p) := fun p => by
    simp only [F, Function.comp_apply]
    have := hgw_rot p
    rw [mul_assoc (h (rot2D c s p)), ← this, ← mul_assoc]
  by_cases hc0 : c = 0
  · -- Case c = 0: s = ±1, rot2D 0 s (x, y) = (-s*y, s*x)
    have hs2 : s ^ 2 = 1 := by rw [hc0, zero_pow (by norm_num), zero_add] at hcs; exact hcs
    have hM := show (0 : ℝ) < 2 * R by linarith
    rw [stdNormal_prod_expect_continuous hM (hh_cont.comp (continuous_rot2D c s))
      (fun p => hh0 _) (fun p => hh1 _) hsupp_rot,
      stdNormal_prod_expect_continuous hM hh_cont hh0 hh1
        (fun p hp => hsupp p (by rcases hp with h1 | h2 <;> [left; right] <;> linarith))]
    simp_rw [hF_rot_eq]
    have hM0 : -(2 * R) ≤ 2 * R := by linarith
    rcases sq_eq_one_iff.mp hs2 with rfl | rfl
    · -- s = 1: rot2D 0 1 (x, y) = (-y, x)
      have heq : (fun x => riemannInt (fun y => F (rot2D 0 1 (x, y))) (-(2 * R)) (2 * R)) =
          fun x => riemannInt (fun y => F (y, x)) (-(2 * R)) (2 * R) := by
        ext x
        have h1 : (fun y => F (rot2D 0 1 (x, y))) = fun y => F (-y, x) := by ext y; simp [rot2D]
        rw [h1]
        have := riemannInt_neg (f :=
          fun y => F (y, x)) hM0 (hF_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
        simpa using this
      rw [hc0, heq, ← riemannInt_fubini hM0 hM0 hF_cont.continuousOn]
    · -- s = -1: rot2D 0 (-1) (x, y) = (y, -x)
      have heq : (fun x => riemannInt (fun y => F (rot2D 0 (-1) (x, y))) (-(2 * R)) (2 * R)) =
          fun x => riemannInt (fun y => F (y, -x)) (-(2 * R)) (2 * R) := by
        ext x; congr 1; ext y; simp [rot2D]
      rw [hc0, heq]
      have hF_swap : Continuous (fun p : ℝ × ℝ => F (p.2, p.1)) := hF_cont.comp continuous_swap
      have hneg :=
        riemannInt_neg (f := fun x => riemannInt (fun y => F (y, x)) (-(2 * R)) (2 * R)) hM0
        (continuousOn_riemannInt_param (F :=
          fun p : ℝ × ℝ => F (p.2, p.1)) hM0 hF_swap.continuousOn)
      have hfub := riemannInt_fubini hM0 hM0 hF_cont.continuousOn
      simpa [← hfub] using hneg
  · -- Case c ≠ 0: 3-step shear-scale factorization!
    -- Choose common large box [-M, M]^2 covering all intermediate supports!
    let K₁ := R + |s / c| * R
    let K₂ := max (K₁ / |c|) (|c| * K₁) + K₁
    let M := max (2 * R) (K₂ + |s / c| * K₂ + 1)
    have hc_abs : 0 < |c| := abs_pos.mpr hc0
    have hK₁_pos : 0 < K₁ := by positivity
    have hK₂_pos : 0 < K₂ := by positivity
    have hM_ge_2R : 2 * R ≤ M := le_max_left _ _
    have hM_pos : 0 < M := lt_of_lt_of_le (by linarith) hM_ge_2R
    have hM_ge_K₂ : K₂ + |s / c| * K₂ ≤ M := le_trans (by linarith) (le_max_right _ _)
    have hK₁_le_K₂ : K₁ ≤ K₂ := by
      have : 0 ≤ max (K₁ / |c|) (|c| * K₁) := le_trans (by positivity) (le_max_left _ _)
      linarith
    have hR_le_K₁ : R ≤ K₁ := by linarith [mul_nonneg (abs_nonneg (s / c)) hR.le]
    have hM_ge_R : R ≤ M := le_trans (by linarith) hM_ge_2R
    rw [stdNormal_prod_expect_continuous hM_pos (hh_cont.comp (continuous_rot2D c s))
      (fun p => hh0 _) (fun p => hh1 _)
      (fun p hp => hsupp_rot p (by rcases hp with h1 | h2 <;> [left; right] <;> linarith)),
      stdNormal_prod_expect_continuous hM_pos hh_cont hh0 hh1
        (fun p hp => hsupp p (by rcases hp with h1 | h2 <;> [left; right] <;> linarith))]
    simp_rw [hF_rot_eq]
    -- Define intermediate functions G₁ (p) = F (p.1, p.2 + (s/c) * p.1) and G₂ (p) = G₁ (c * p.1,
    -- p.2 / c)
    let G₁ : ℝ × ℝ → ℝ := fun p => F (p.1, p.2 + (s / c) * p.1)
    let G₂ : ℝ × ℝ → ℝ := fun p => G₁ (c * p.1, p.2 / c)
    have hG₁_cont : Continuous G₁ :=
      hF_cont.comp
        (continuous_fst.prodMk (continuous_snd.add (continuous_const.mul continuous_fst)))
    have hG₂_cont : Continuous G₂ :=
      hG₁_cont.comp ((continuous_const.mul continuous_fst).prodMk (continuous_snd.div_const c))
    have hG₁_supp : ∀ p : ℝ × ℝ, K₁ ≤ |p.1| ∨ K₁ ≤ |p.2| → G₁ p = 0 := fun p hp => by
      apply hF_supp
      by_contra hlt; push Not at hlt
      rcases hp with h1 | h2
      · linarith
      · have htri : |p.2| ≤ |p.2 + (s / c) * p.1| + |(s / c) * p.1| := by
          have : p.2 = (p.2 + (s / c) * p.1) + -((s / c) * p.1) := by ring
          calc |p.2| = |(p.2 + (s / c) * p.1) + -((s / c) * p.1)| := congrArg abs this
            _ ≤ |p.2 + (s / c) * p.1| + |-((s / c) * p.1)| := abs_add_le _ _
            _ = |p.2 + (s / c) * p.1| + |(s / c) * p.1| := by rw [abs_neg]
        have hmul : |(s / c) * p.1| ≤ |s / c| * R := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hlt.1.le (abs_nonneg _)
        linarith
    have hG₂_supp : ∀ p : ℝ × ℝ, K₂ ≤ |p.1| ∨ K₂ ≤ |p.2| → G₂ p = 0 := fun p hp => by
      apply hG₁_supp
      rcases hp with h1 | h2
      · left
        rw [abs_mul]
        have hK₁c : K₁ / |c| ≤ |p.1| := le_trans (by
          have : K₁ / |c| ≤ max (K₁ / |c|) (|c| * K₁) := le_max_left _ _
          linarith) h1
        have := (div_le_iff₀ hc_abs).mp hK₁c
        linarith
      · right
        rw [abs_div]
        have hcK₁ : |c| * K₁ ≤ |p.2| := le_trans (by
          have : |c| * K₁ ≤ max (K₁ / |c|) (|c| * K₁) := le_max_right _ _
          linarith) h2
        rw [le_div_iff₀ hc_abs]; linarith
    -- Check algebraic identity: F (rot2D c s (x, y)) = G₂ (x - (s/c) * y, y)
    have hfact : ∀ x y : ℝ, F (rot2D c s (x, y)) = G₂ (x + (-(s / c)) * y, y) := fun x y => by
      simp only [G₂, G₁, rot2D]
      congr 1
      refine Prod.ext ?_ ?_
      · field_simp [hc0]; ring
      · field_simp [hc0]
        have hdiff : c * (s * x + c * y) - (y + s * (x * c + -(s * y))) =
          (c ^ 2 + s ^ 2 - 1) * y := by ring
        rw [hcs, sub_self, zero_mul] at hdiff
        linarith
    simp_rw [hfact]
    have hstep1 := riemannInt_2d_shear_x (F := G₂) (-(s / c)) hK₂_pos
      (by simpa [abs_neg] using hM_ge_K₂) hG₂_cont hG₂_supp
    have hstep2 := riemannInt_2d_diag_scale (F := G₁) hc0 hK₁_pos
      (le_trans (by
        have := le_max_left (K₁ / |c|) (|c| * K₁);
        linarith) (le_trans (by
        linarith [mul_nonneg (abs_nonneg (s / c)) hK₂_pos.le] : K₂ ≤ K₂ + |s / c| * K₂) hM_ge_K₂))
      (le_trans (by
        have := le_max_right (K₁ / |c|) (|c| * K₁);
        linarith) (le_trans (by
        linarith [mul_nonneg (abs_nonneg (s / c)) hK₂_pos.le] : K₂ ≤ K₂ + |s / c| * K₂) hM_ge_K₂))
      (le_trans hK₁_le_K₂ (le_trans (by
        linarith [mul_nonneg (abs_nonneg (s / c)) hK₂_pos.le] : K₂ ≤ K₂ + |s / c| * K₂) hM_ge_K₂))
      hG₁_cont hG₁_supp
    have hstep3 := riemannInt_2d_shear_y (F := F) (s / c) hR
      (le_trans (show R + |s / c| * R ≤ K₂ from hK₁_le_K₂)
        (le_trans (by
          linarith [mul_nonneg (abs_nonneg (s / c)) hK₂_pos.le] : K₂ ≤ K₂ + |s / c| * K₂) hM_ge_K₂))
      hF_cont hF_supp
    exact hstep1.trans (hstep2.trans hstep3)

/-- Compactly supported continuous monotone ramp increasing to `1_{Ioo a b}`. -/
noncomputable def ramp1D (a b : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  min 1 (max 0 (((k : ℝ) + 1) * min (x - a) (b - x)))

lemma ramp1D_continuous (a b : ℝ) (k : ℕ) : Continuous (ramp1D a b k) :=
  continuous_const.min (continuous_const.max
    (continuous_const.mul
      ((continuous_id.sub continuous_const).min (continuous_const.sub continuous_id))))

lemma ramp1D_nonneg (a b : ℝ) (k : ℕ) (x : ℝ) : 0 ≤ ramp1D a b k x :=
  le_min zero_le_one (le_max_left _ _)

lemma ramp1D_le_one (a b : ℝ) (k : ℕ) (x : ℝ) : ramp1D a b k x ≤ 1 :=
  min_le_left _ _

lemma ramp1D_mono' (a b : ℝ) (x : ℝ) : Monotone (fun k => ramp1D a b k x) := by
  intro i j hij
  dsimp only
  unfold ramp1D
  by_cases hm : 0 ≤ min (x - a) (b - x)
  · refine min_le_min_left 1 (max_le_max_left 0 ?_)
    exact mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr hij) le_rfl) hm
  · push Not at hm
    have h1 : ((i : ℝ) + 1) * min (x - a) (b - x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by
      positivity) hm.le
    have h2 : ((j : ℝ) + 1) * min (x - a) (b - x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by
      positivity) hm.le
    rw [max_eq_left h1, max_eq_left h2]

lemma ramp1D_eq_zero_of_not_mem {a b : ℝ} (k : ℕ) {x : ℝ} (hx : x ∉ Set.Ioo a b) :
    ramp1D a b k x = 0 := by
  have hm : min (x - a) (b - x) ≤ 0 := by
    simp only [Set.mem_Ioo, not_and_or, not_lt] at hx
    rcases hx with h1 | h2
    · exact le_trans (min_le_left _ _) (by linarith)
    · exact le_trans (min_le_right _ _) (by linarith)
  unfold ramp1D
  have hle : ((k : ℝ) + 1) * min (x - a) (b - x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by
    positivity) hm
  rw [max_eq_left hle, min_eq_right zero_le_one]

lemma ramp1D_tendsto (a b : ℝ) (x : ℝ) :
    Tendsto (fun k => ramp1D a b k x) atTop (𝓝 (by
      classical exact if x ∈ Set.Ioo a b then (1 : ℝ) else 0)) := by
  classical
  by_cases hx : x ∈ Set.Ioo a b
  · rw [ite_eq_left hx]
    have hm : 0 < min (x - a) (b - x) := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / min (x - a) (b - x))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop K] with k hk
    symm
    unfold ramp1D
    have h1 : 1 ≤ ((k : ℝ) + 1) * min (x - a) (b - x) := by
      have hk' : 1 / min (x - a) (b - x) < (k : ℝ) + 1 := by
        have : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      exact ((div_lt_iff₀ hm).mp hk').le
    rw [max_eq_right (le_trans zero_le_one h1), min_eq_left h1]
  · rw [ite_eq_right hx]
    exact tendsto_const_nhds.congr fun k => (ramp1D_eq_zero_of_not_mem k hx).symm

/-- Full 2D rotational invariance of `stdNormal.prod stdNormal` on all Borel sets! -/
lemma stdNormal_prod_rot {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    SubProbEq ((stdNormal.prod stdNormal).map (rot2D c s) (measurable_rot2D c s))
      (stdNormal.prod stdNormal) := by
  refine SubProbMeasure.ext_of_Ioo_prod fun a b c' d' => ?_
  classical
  let R := max (max |a| |b|) (max |c'| |d'|) + 1
  have hR : 0 < R := by positivity
  let f : ℕ → ℝ × ℝ → ℝ := fun k p => ramp1D a b k p.1 * ramp1D c' d' k p.2
  have hf_cont : ∀ k, Continuous (f k) := fun k =>
    ((ramp1D_continuous a b k).comp continuous_fst).mul
      ((ramp1D_continuous c' d' k).comp continuous_snd)
  have hf_meas : ∀ k, Measurable (f k) := fun k => measurable_of_continuous_prod_real (hf_cont k)
  have hf0 : ∀ k p, 0 ≤ f k p :=
    fun k p => mul_nonneg (ramp1D_nonneg a b k p.1) (ramp1D_nonneg c' d' k p.2)
  have hf1 : ∀ k p, f k p ≤ 1 := fun k p =>
    by
      nlinarith [ramp1D_nonneg a b k p.1, ramp1D_le_one a b k p.1,
        ramp1D_nonneg c' d' k p.2, ramp1D_le_one c' d' k p.2]
  have hf_supp : ∀ k (p : ℝ × ℝ), R ≤ |p.1| ∨ R ≤ |p.2| → f k p = 0 := fun k p hp => by
    simp only [f]
    rcases hp with h1 | h2
    · have hnot : p.1 ∉ Set.Ioo a b := by
        intro hmem
        have : |p.1| ≤ max |a| |b| := abs_le.mpr
          ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hmem.1],
           by linarith [le_abs_self b, le_max_right |a| |b|, hmem.2]⟩
        have : max |a| |b| < R := by
          simp only [R]; linarith [le_max_left (max |a| |b|) (max |c'| |d'|)]
        linarith
      rw [ramp1D_eq_zero_of_not_mem k hnot, zero_mul]
    · have hnot : p.2 ∉ Set.Ioo c' d' := by
        intro hmem
        have : |p.2| ≤ max |c'| |d'| := abs_le.mpr
          ⟨by linarith [neg_abs_le c', le_max_left |c'| |d'|, hmem.1],
           by linarith [le_abs_self d', le_max_right |c'| |d'|, hmem.2]⟩
        have : max |c'| |d'| < R := by
          simp only [R]; linarith [le_max_right (max |a| |b|) (max |c'| |d'|)]
        linarith
      rw [ramp1D_eq_zero_of_not_mem k hnot, mul_zero]
  have hf_mono : ∀ p, Monotone (fun k => f k p) := fun p i j hij =>
    mul_le_mul (ramp1D_mono' a b p.1 hij) (ramp1D_mono' c' d' p.2 hij)
      (ramp1D_nonneg c' d' i p.2) (ramp1D_nonneg a b j p.1)
  let ind : ℝ × ℝ → ℝ := fun p => if p ∈ Set.Ioo a b ×ˢ Set.Ioo c' d' then (1 : ℝ) else 0
  have hind_meas : Measurable ind :=
    measurable_ite_real ((measurableSet_Ioo_real a b).prod (measurableSet_Ioo_real c' d'))
      measurable_const measurable_const
  have hf_lim : ∀ p, Tendsto (fun k => f k p) atTop (𝓝 (ind p)) := fun p => by
    have hmul := (ramp1D_tendsto a b p.1).mul (ramp1D_tendsto c' d' p.2)
    have hind_eq : (if p.1 ∈ Set.Ioo a b then (1 : ℝ) else 0) *
      (if p.2 ∈ Set.Ioo c' d' then (1 : ℝ) else 0) = ind p := by
      simp only [ind, Set.mem_prod];
        by_cases h1 : p.1 ∈ Set.Ioo a b <;> by_cases h2 : p.2 ∈ Set.Ioo c' d' <;> simp [h1, h2]
    rwa [hind_eq] at hmul
  have ht1 :=
    ((stdNormal.prod stdNormal).map (rot2D c s) (measurable_rot2D c s)).expect_mct hf_meas
    hind_meas hf_mono hf_lim
  have ht2 := (stdNormal.prod stdNormal).expect_mct hf_meas hind_meas hf_mono hf_lim
  have heq_k : ∀ k,
    ((stdNormal.prod stdNormal).map (rot2D c s) (measurable_rot2D c s)).expect (f k) =
      (stdNormal.prod stdNormal).expect (f k) := fun k => by
    rw [expect_map]
    exact stdNormal_prod_expect_rot hcs hR (hf_cont k) (hf0 k) (hf1 k) (hf_supp k)
  have hlim_eq := tendsto_nhds_unique ht1 (ht2.congr fun k => (heq_k k).symm)
  simp only [ind] at hlim_eq
  rw [expect_indicator, expect_indicator] at hlim_eq
  exact hlim_eq

/-- Measurability of matrix-vector multiplication `z ↦ A *ᵥ z`. -/
lemma measurable_mulVec {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ) :
    Measurable (fun z : Fin N → ℝ => A *ᵥ z) := by
  rw [measurable_pi_iff]
  intro i
  change Measurable (fun z : Fin N → ℝ => ∑ j : Fin N, A i j * z j)
  exact measurable_finset_sum_real Finset.univ fun j _ =>
    measurable_const_mul_real (A i j) (measurable_pi_apply j)

/-- Elementary Givens rotation matrix in distinct coordinates `(i, j)`. -/
def givensMatrix {N : ℕ} (i j : Fin N) (c s : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun r k =>
    if r = i then (if k = i then c else if k = j then -s else 0)
    else if r = j then (if k = i then s else if k = j then c else 0)
    else if r = k then 1 else 0

lemma givensMatrix_mulVec_eq_applyPair {N : ℕ} {i j : Fin N} (hij : i ≠ j) (c s : ℝ)
    (z : Fin N → ℝ) :
    givensMatrix i j c s *ᵥ z = applyPair (rot2D c s) i j z := by
  ext r
  simp only [Matrix.mulVec, dotProduct, givensMatrix, applyPair, rot2D]
  by_cases hri : r = i
  · subst hri
    simp only [↓reduceIte]
    have hsum : ∑ k : Fin N, (if k = r then c else if k = j then -s else 0) * z k =
        c * z r + (-s) * z j := by
      have h1 : ∀ k : Fin N, (if k = r then c else if k = j then -s else 0) * z k =
          (if k = r then c * z r else 0) + (if k = j then (-s) * z j else 0) := fun k => by
        by_cases hkr : k = r
        · subst hkr; simp [hij]
        · by_cases hkj : k = j
          · subst hkj; simp [hkr]
          · simp [hkr, hkj]
      simp_rw [h1]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp
    rw [hsum]; ring
  · by_cases hrj : r = j
    · subst hrj
      simp only [hri, ↓reduceIte]
      have hsum : ∑ k : Fin N, (if k = i then s else if k = r then c else 0) * z k =
          s * z i + c * z r := by
        have h1 : ∀ k : Fin N, (if k = i then s else if k = r then c else 0) * z k =
            (if k = i then s * z i else 0) + (if k = r then c * z r else 0) := fun k => by
          by_cases hki : k = i
          · subst hki; simp [hij]
          · by_cases hkr : k = r
            · subst hkr; simp [hki]
            · simp [hki, hkr]
        simp_rw [h1]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp
      rw [hsum]
    · simp only [hri, hrj, ↓reduceIte]
      have h1 : ∀ k : Fin N, (if r = k then (1 : ℝ) else 0) * z k = if k = r then z r else 0 :=
        fun k => by
        by_cases h : k = r
        · subst h; simp
        · have h' : r ≠ k := Ne.symm h; simp [h, h']
      simp_rw [h1]
      rw [Finset.sum_ite_eq']
      simp

lemma givensMatrix_transpose {N : ℕ} {i j : Fin N} (hij : i ≠ j) (c s : ℝ) :
    (givensMatrix i j c s)ᵀ = givensMatrix i j c (-s) := by
  ext r k
  simp only [Matrix.transpose_apply, givensMatrix]
  by_cases hri : r = i
  · subst hri
    by_cases hki : k = r
    · subst hki; simp
    · by_cases hkj : k = j
      · subst hkj; simp [hij.symm]
      · simp [hki, hkj]
  · by_cases hrj : r = j
    · subst hrj
      by_cases hki : k = i
      · subst hki; simp [hij.symm]
      · by_cases hkj : k = r
        · subst hkj; simp [hri]
        · simp [hri, hki, hkj]
    · by_cases hki : k = i
      · subst hki; simp [hri, hrj]
      · by_cases hkj : k = j
        · subst hkj; simp [hri, hrj]
        · by_cases hrk : r = k
          · subst hrk; simp [hri, hrj]
          · simp [hri, hrj, hki, hkj, hrk, Ne.symm hrk]

lemma givensMatrix_mul_transpose {N : ℕ} {i j : Fin N} (hij : i ≠ j) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) :
    givensMatrix i j c s * (givensMatrix i j c s)ᵀ = 1 := by
  have htr := givensMatrix_transpose hij c s
  rw [htr]
  have hmv : ∀ z : Fin N → ℝ,
      givensMatrix i j c s *ᵥ (givensMatrix i j c (-s) *ᵥ z) = z := fun z => by
    rw [givensMatrix_mulVec_eq_applyPair hij, givensMatrix_mulVec_eq_applyPair hij]
    ext t; simp only [applyPair, rot2D]
    by_cases hti : t = i
    · subst hti; simp only [↓reduceIte, hij.symm]
      calc c * (c * z t - -s * z j) - s * (-s * z t + c * z j)
          = (c ^ 2 + s ^ 2) * z t := by ring
        _ = z t := by rw [hcs, one_mul]
    · by_cases htj : t = j
      · subst htj; simp only [hti, ↓reduceIte]
        calc s * (c * z i - -s * z t) + c * (-s * z i + c * z t)
            = (c ^ 2 + s ^ 2) * z t := by ring
          _ = z t := by rw [hcs, one_mul]
      · simp [hti, htj]
  ext r k
  have h1 := congrFun (hmv (Pi.single k 1)) r
  rw [Matrix.mulVec_mulVec] at h1
  simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, mul_one, eq_comm] using h1

lemma givensMatrix_transpose_mul {N : ℕ} {i j : Fin N} (hij : i ≠ j) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) :
    (givensMatrix i j c s)ᵀ * givensMatrix i j c s = 1 := by
  have h1 := givensMatrix_mul_transpose hij (c := c) (s := -s) (by linarith)
  rw [givensMatrix_transpose hij c (-s), neg_neg] at h1
  rwa [givensMatrix_transpose hij c s]

lemma stdNormalPi_givens {N : ℕ} {i j : Fin N} (hij : i ≠ j) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) :
    SubProbEq ((stdNormalPi N).map (fun z => givensMatrix i j c s *ᵥ z)
      (measurable_mulVec _)) (stdNormalPi N) := by
  refine (map_congr (stdNormalPi N) (measurable_mulVec _)
    (measurable_applyPair (measurable_rot2D c s) i j)
    (givensMatrix_mulVec_eq_applyPair hij c s)).trans ?_
  exact iidSubProb_map_pair (measurable_rot2D c s) (stdNormal_prod_rot hcs) hij

/-- Zeroing out coordinates `1, ..., n` of a vector `v : Fin (n + 1) → ℝ` using Givens rotations. -/
lemma exists_givens_zero_tail {n : ℕ} (v : Fin (n + 1) → ℝ) :
    ∃ G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      Gᵀ * G = 1 ∧ G * Gᵀ = 1 ∧
      SubProbEq ((stdNormalPi (n + 1)).map (fun z =>
        G *ᵥ z) (measurable_mulVec G)) (stdNormalPi (n + 1)) ∧
      SubProbEq ((stdNormalPi (n + 1)).map (fun z =>
        Gᵀ *ᵥ z) (measurable_mulVec Gᵀ)) (stdNormalPi (n + 1)) ∧
      ∀ i : Fin (n + 1), i ≠ 0 → (G *ᵥ v) i = 0 := by
  -- Inner induction on k ≤ n: zero out coordinates 1 ≤ i.val ≤ k
  suffices h : ∀ k : ℕ, k ≤ n →
      ∃ G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        Gᵀ * G = 1 ∧ G * Gᵀ = 1 ∧
        SubProbEq ((stdNormalPi (n + 1)).map (fun z =>
          G *ᵥ z) (measurable_mulVec G)) (stdNormalPi (n + 1)) ∧
        SubProbEq ((stdNormalPi (n + 1)).map (fun z =>
          Gᵀ *ᵥ z) (measurable_mulVec Gᵀ)) (stdNormalPi (n + 1)) ∧
        ∀ i : Fin (n + 1), 0 < i.val → i.val ≤ k → (G *ᵥ v) i = 0 by
    obtain ⟨G, h1, h2, h3, h4, h5⟩ := h n le_rfl
    exact ⟨G, h1, h2, h3, h4, fun i hi =>
      h5 i (Nat.pos_of_ne_zero (fun hv => hi (Fin.ext hv))) (Nat.lt_succ_iff.mp i.isLt)⟩
  intro k hk
  induction k with
  | zero =>
    refine ⟨1, by simp, by simp, ?_, ?_, fun i hi hle => by omega⟩
    · exact (map_congr _ _ measurable_id (fun z => Matrix.one_mulVec z)).trans (map_id _)
    · rw [Matrix.transpose_one]
      exact (map_congr _ _ measurable_id (fun z => Matrix.one_mulVec z)).trans (map_id _)
  | succ k ih =>
    obtain ⟨G, hG1, hG2, hG3, hG4, hG5⟩ := ih (by omega)
    let w := G *ᵥ v
    let j : Fin (n + 1) := ⟨k + 1, by omega⟩
    have hj0 : (0 : Fin (n + 1)) ≠ j := fun h => by have := congrArg Fin.val h; simp [j] at this
    by_cases hbj : w j = 0
    · refine ⟨G, hG1, hG2, hG3, hG4, fun i hi1 hi2 => ?_⟩
      rcases lt_or_eq_of_le hi2 with hlt | heq
      · exact hG5 i hi1 (Nat.lt_succ_iff.mp hlt)
      · have hij : i = j := Fin.ext heq
        rw [hij]; exact hbj
    · let a := w 0
      let b := w j
      let r := Real.sqrt (a ^ 2 + b ^ 2)
      have hsq_pos : 0 < a ^ 2 + b ^ 2 := by
        have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hbj
        linarith [sq_nonneg a]
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hsq_pos
      let c := a / r
      let s := -b / r
      have hcs : c ^ 2 + s ^ 2 = 1 := by
        simp only [c, s]
        rw [div_pow, div_pow, neg_sq, ← add_div, Real.sq_sqrt hsq_pos.le, div_self hsq_pos.ne']
      let R := givensMatrix (0 : Fin (n + 1)) j c s
      have hR1 : Rᵀ * R = 1 := givensMatrix_transpose_mul hj0 hcs
      have hR2 : R * Rᵀ = 1 := givensMatrix_mul_transpose hj0 hcs
      have hR3 := stdNormalPi_givens hj0 hcs
      have hR4 :
        SubProbEq ((stdNormalPi (n + 1)).map (fun z =>
        Rᵀ *ᵥ z) (measurable_mulVec Rᵀ)) (stdNormalPi (n + 1)) := by
        have htr : Rᵀ = givensMatrix (0 : Fin (n + 1)) j c (-s) := givensMatrix_transpose hj0 c s
        exact (map_congr _ _ (measurable_mulVec _) (fun z => by rw [htr])).trans
          (stdNormalPi_givens hj0 (by linarith))
      refine ⟨R * G, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ R G, hR1, Matrix.one_mul,
          hG1]
      · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc G Gᵀ Rᵀ, hG2,
          Matrix.one_mul, hR2]
      · have hcomp : ∀ z, (R * G) *ᵥ z = R *ᵥ (G *ᵥ z) := fun z => (Matrix.mulVec_mulVec z R G).symm
        exact (map_congr _ _ ((measurable_mulVec R).comp (measurable_mulVec G)) hcomp).trans
          ((map_comp _ _ _).symm.trans ((hG3.map (measurable_mulVec R)).trans hR3))
      · have hcomp : ∀ z, (R * G)ᵀ *ᵥ z = Gᵀ *ᵥ (Rᵀ *ᵥ z) := fun z => by
          rw [Matrix.transpose_mul, Matrix.mulVec_mulVec]
        exact (map_congr _ _ ((measurable_mulVec Gᵀ).comp (measurable_mulVec Rᵀ)) hcomp).trans
          ((map_comp _ _ _).symm.trans ((hR4.map (measurable_mulVec Gᵀ)).trans hG4))
      · intro i hi1 hi2
        rw [← Matrix.mulVec_mulVec]
        change (R *ᵥ w) i = 0
        rw [givensMatrix_mulVec_eq_applyPair hj0 c s w]
        simp only [applyPair, rot2D]
        have hi0 : i ≠ 0 := fun h => by rw [h] at hi1; simp at hi1
        by_cases hij : i = j
        · subst hij
          simp only [hi0, ↓reduceIte]
          change s * a + c * b = 0
          simp only [c, s]; ring
        · simp only [hi0, hij, ↓reduceIte]
          have hlt : i.val ≤ k := by
            have hne : i.val ≠ k + 1 := fun h => hij (Fin.ext h)
            omega
          exact hG5 i hi1 hlt

/-- Full `O(N)` orthogonal invariance of `stdNormalPi N`: for every orthogonal matrix `Q`
(`Qᵀ * Q = 1`), `Q *ᵥ Z ~ Z` under `stdNormalPi N`. -/
theorem stdNormalPi_orthogonal {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (hQ : Qᵀ * Q = 1) :
    SubProbEq ((stdNormalPi N).map (fun z => Q *ᵥ z) (measurable_mulVec Q)) (stdNormalPi N) := by
  induction N with
  | zero =>
    refine SubProbMeasure.ext_of_pi_fin fun s _ => ?_
    have hpre : (fun z : Fin 0 → ℝ => Q *ᵥ z) ⁻¹' {v | ∀ i, v i ∈ s i} = {v | ∀ i, v i ∈ s i} := by
      ext z; simp
    exact congrArg (stdNormalPi 0).prob hpre
  | succ n ih =>
    -- Step 1: Zero out the tail of column 0 of Q via Givens rotations G
    obtain ⟨G, hG1, hG2, hG3, hG4, hG5⟩ := exists_givens_zero_tail (fun i => Q i 0)
    let Q₁ := G * Q
    have hQ₁_orth : Q₁ᵀ * Q₁ = 1 := by
      simp only [Q₁, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Gᵀ G Q, hG1, Matrix.one_mul, hQ]
    have hQ₁_col0 : ∀ i : Fin (n + 1), i ≠ 0 → Q₁ i 0 = 0 := fun i hi => by
      have : Q₁ i 0 = (G *ᵥ (fun k => Q k 0)) i := by
        simp [Q₁, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [this]; exact hG5 i hi
    have hQ₁_00_sq : (Q₁ 0 0) ^ 2 = 1 := by
      have h00 := congrFun (congrFun hQ₁_orth 0) 0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h00
      rw [Fin.sum_univ_succ] at h00
      have hrest : ∑ i : Fin n, Q₁ i.succ 0 * Q₁ i.succ 0 = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hQ₁_col0 i.succ (Fin.succ_ne_zero i), mul_zero]
      rw [hrest, add_zero, ← sq] at h00
      exact h00
    -- Step 2: Sign-flip coordinate 0 if Q₁ 0 0 = -1
    let sgn : ℝ := Q₁ 0 0
    have hsgn_sq : sgn ^ 2 = 1 := hQ₁_00_sq
    let S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.diagonal (Fin.cons (α := fun _ => ℝ) sgn (fun _ => 1))
    have hS_mul : S * S = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        refine Fin.cases ?_ (fun k => ?_) i
        · simpa [sq] using hsgn_sq
        · simp
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    have hS_tr : Sᵀ = S := Matrix.diagonal_transpose _
    have hS_inv : SubProbEq ((stdNormalPi (n + 1)).map (fun z => S *ᵥ z) (measurable_mulVec S))
        (stdNormalPi (n + 1)) := by
      rcases sq_eq_one_iff.mp hsgn_sq with hs1 | hs1
      · have hS1 : ∀ z, S *ᵥ z = z := fun z => by
          ext i; simp only [S, Matrix.mulVec_diagonal]
          refine Fin.cases ?_ (fun k => ?_) i <;> simp [hs1]
        exact (map_congr _ _ measurable_id hS1).trans (map_id _)
      · have hSneg : ∀ z, S *ᵥ z = Fin.cons (α := fun _ => ℝ) (-(z 0)) (Fin.tail z) := fun z => by
          ext i; simp only [S, Matrix.mulVec_diagonal]
          refine Fin.cases ?_ (fun k => ?_) i <;> simp [hs1, Fin.tail]
        exact (map_congr _ _ _ hSneg).trans
          (iidSubProb_map_zero (measurable_of_continuous_real continuous_neg) stdNormal_neg)
    -- Step 3: Q₂ = S * Q₁ has block-diagonal form diag(1, R) with Rᵀ * R = 1!
    let Q₂ := S * Q₁
    have hQ₂_orth : Q₂ᵀ * Q₂ = 1 := by
      simp only [Q₂, Matrix.transpose_mul, hS_tr, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc S S Q₁, hS_mul, Matrix.one_mul, hQ₁_orth]
    have hQ₂_00 : Q₂ 0 0 = 1 := by
      change (S * Q₁) 0 0 = 1
      rw [Matrix.diagonal_mul]; simpa [sgn, sq] using hsgn_sq
    have hQ₂_col0 : ∀ i : Fin (n + 1), i ≠ 0 → Q₂ i 0 = 0 := fun i hi => by
      change (S * Q₁) i 0 = 0
      rw [Matrix.diagonal_mul, hQ₁_col0 i hi, mul_zero]
    have hQ₂_row0 : ∀ j : Fin (n + 1), j ≠ 0 → Q₂ 0 j = 0 := fun j hj => by
      have h0j := congrFun (congrFun hQ₂_orth 0) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_ne hj.symm] at h0j
      rw [Fin.sum_univ_succ] at h0j
      have hrest : ∑ i : Fin n, Q₂ i.succ 0 * Q₂ i.succ j = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hQ₂_col0 i.succ (Fin.succ_ne_zero i), zero_mul]
      rw [hrest, add_zero, hQ₂_00, one_mul] at h0j
      exact h0j
    let R : Matrix (Fin n) (Fin n) ℝ := fun i j => Q₂ i.succ j.succ
    have hR_orth : Rᵀ * R = 1 := by
      ext i j
      have hij := congrFun (congrFun hQ₂_orth i.succ) j.succ
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.succ_inj] at hij ⊢
      rw [Fin.sum_univ_succ, hQ₂_row0 i.succ (Fin.succ_ne_zero i), zero_mul, zero_add] at hij
      exact hij
    have hR_inv := ih R hR_orth
    have hQ₂_inv : SubProbEq ((stdNormalPi (n + 1)).map (fun z => Q₂ *ᵥ z) (measurable_mulVec Q₂))
        (stdNormalPi (n + 1)) := by
      have hblock : ∀ z : Fin (n + 1) → ℝ,
          Q₂ *ᵥ z = Fin.cons (α := fun _ => ℝ) (z 0) (R *ᵥ Fin.tail z) := fun z => by
        ext i
        refine Fin.cases ?_ (fun k => ?_) i
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hQ₂_00, one_mul, Fin.cons_zero]
          have hrest : ∑ j : Fin n, Q₂ 0 j.succ * z j.succ = 0 :=
            Finset.sum_eq_zero fun j _ => by rw [hQ₂_row0 j.succ (Fin.succ_ne_zero j), zero_mul]
          linarith
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
            hQ₂_col0 k.succ (Fin.succ_ne_zero k),
            zero_mul, zero_add, Fin.cons_succ, R, Fin.tail]
      -- Pushforward via stdNormal.prod (stdNormalPi n)
      let fCons : ℝ × (Fin n → ℝ) → (Fin (n + 1) → ℝ) := fun p => Fin.cons (α := fun _ => ℝ) p.1 p.2
      have hcomm : ∀ p : ℝ × (Fin n → ℝ),
          ((fun z => Q₂ *ᵥ z) ∘ fCons) p = (fCons ∘ Prod.map id (fun w => R *ᵥ w)) p := fun p => by
        simp only [Function.comp_apply, fCons, Prod.map]
        rw [hblock]; simp
      change SubProbEq (((stdNormal.prod (stdNormalPi n)).map fCons measurable_finCons).map
        (fun z =>
          Q₂ *ᵥ z) (measurable_mulVec Q₂))
          ((stdNormal.prod (stdNormalPi n)).map fCons measurable_finCons)
      refine (map_comp _ _ _).trans ?_
      have h1 : SubProbEq ((stdNormal.prod (stdNormalPi n)).map ((fun z => Q₂ *ᵥ z) ∘ fCons)
          ((measurable_mulVec Q₂).comp measurable_finCons))
          (((stdNormal.prod (stdNormalPi n)).map (Prod.map id (fun w => R *ᵥ w))
            (measurable_id.prodMap (measurable_mulVec R))).map fCons measurable_finCons) :=
        (map_congr _ _ (measurable_finCons.comp (measurable_id.prodMap (measurable_mulVec R)))
          hcomm).trans
          (map_comp _ _ _).symm
      have h2 : SubProbEq ((stdNormal.prod (stdNormalPi n)).map (Prod.map id (fun w => R *ᵥ w))
            (measurable_id.prodMap (measurable_mulVec R))) (stdNormal.prod (stdNormalPi n)) :=
        (prod_map stdNormal (stdNormalPi n) measurable_id (measurable_mulVec R)).symm.trans
          (prod_congr (map_id stdNormal) hR_inv)
      exact h1.trans (h2.map measurable_finCons)
    -- Step 4: Q = Gᵀ * S * Q₂!
    have hQ_eq : Q = Gᵀ * (S * Q₂) := by
      simp only [Q₂, Q₁]
      rw [← Matrix.mul_assoc S S (G * Q), hS_mul, Matrix.one_mul, ← Matrix.mul_assoc Gᵀ G Q, hG1,
        Matrix.one_mul]
    have hQ_mv : ∀ z, Q *ᵥ z = Gᵀ *ᵥ (S *ᵥ (Q₂ *ᵥ z)) := fun z => by
      conv_lhs => rw [hQ_eq]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hchain :=
      (((hQ₂_inv.map (measurable_mulVec S)).trans hS_inv).map (measurable_mulVec Gᵀ)).trans hG4
    refine SubProbEq.trans ?_ hchain
    exact (map_congr _ _
      ((measurable_mulVec Gᵀ).comp ((measurable_mulVec S).comp (measurable_mulVec Q₂))) hQ_mv).trans
      ((map_comp _ _ _).symm.trans ((map_comp _ _ _).symm.map (measurable_mulVec Gᵀ)))

end OrthogonalInvariance

end MeasuresAndInvariance

/-! ### Section 4: Authoritative Hüsler–Reiss Definitions, `centeredGaussian` & General HR
Properties -/

section HuslerReissDefinitions

open SubProbMeasure

/-! #### 4.1 Variogram Matrices, Hüsler–Reiss Covariances & Elementary Cholesky / Householder -/

/-- A valid (weakly) conditionally negative definite variogram matrix: symmetric, zero diagonal,
and `vᵀ Γ v ≤ 0` for all `v` with `∑ a, v a = 0`. -/
def IsVariogramMatrix {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  Γ.IsSymm ∧ (∀ a : Fin d, Γ a a = 0) ∧
    ∀ v : Fin d → ℝ, (∑ a : Fin d, v a) = 0 → dotProduct v (Γ *ᵥ v) ≤ 0

/-- A strictly conditionally negative definite variogram matrix (`vᵀ Γ v < 0` for all `0 ≠ v ⊥ 1`),
as in Engelke, Lalancette & Volgushev (2021). -/
def IsStrictVariogramMatrix {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  Γ.IsSymm ∧ (∀ a : Fin d, Γ a a = 0) ∧
    ∀ v : Fin d → ℝ, (∑ a : Fin d, v a) = 0 → v ≠ 0 → dotProduct v (Γ *ᵥ v) < 0

lemma IsStrictVariogramMatrix.toVariogram {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℝ}
    (hΓ : IsStrictVariogramMatrix Γ) : IsVariogramMatrix Γ :=
  ⟨hΓ.1, hΓ.2.1, fun v hv => by
    by_cases hv0 : v = 0
    · subst hv0; simp
    · exact (hΓ.2.2 v hv hv0).le⟩

/-- Coordinate deletion map `Fin (d - 1) ↪ Fin d` omitting index `m : Fin d`. -/
def deleteIdx {d : ℕ} (m : Fin d) (i : Fin (d - 1)) : Fin d :=
  if i.val < m.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

lemma deleteIdx_ne {d : ℕ} (m : Fin d) (i : Fin (d - 1)) : deleteIdx m i ≠ m := by
  unfold deleteIdx
  split_ifs with h <;> intro heq <;> have := congrArg Fin.val heq <;> dsimp at this <;> omega

lemma deleteIdx_injective {d : ℕ} (m : Fin d) : Function.Injective (deleteIdx m) := by
  intro i j hij
  unfold deleteIdx at hij
  have hv := congrArg Fin.val hij
  split_ifs at hv <;> dsimp at hv <;> exact Fin.ext (by omega)

lemma deleteIdx_surjective {d : ℕ} (m : Fin d) {j : Fin d} (hjm : j ≠ m) :
    ∃ i : Fin (d - 1), deleteIdx m i = j := by
  have hne : j.val ≠ m.val := fun h => hjm (Fin.ext h)
  by_cases hlt : j.val < m.val
  · refine ⟨⟨j.val, by omega⟩, ?_⟩
    unfold deleteIdx; simp [hlt]
  · refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
    unfold deleteIdx
    have hnot : ¬ (j.val - 1 < m.val) := by omega
    simp only [hnot, ↓reduceIte]
    exact Fin.ext (by dsimp only; omega)

/-- The `(d - 1) × (d - 1)` Hüsler–Reiss covariance matrix `Σ^(m)` with entries
`(Γ_{im} + Γ_{jm} - Γ_{ij}) / 2` for `i, j ≠ m`. -/
noncomputable def hrCovMatrix {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ) (m : Fin d) :
    Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ :=
  fun i j => (Γ (deleteIdx m i) m + Γ (deleteIdx m j) m - Γ (deleteIdx m i) (deleteIdx m j)) / 2

/-- Symmetric real positive semidefinite matrix predicate. -/
def IsRealPosSemidef {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  C.IsSymm ∧ ∀ w : Fin n → ℝ, 0 ≤ dotProduct w (C *ᵥ w)

lemma IsVariogramMatrix.entry_nonneg {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℝ}
    (hΓ : IsVariogramMatrix Γ) (a b : Fin d) : 0 ≤ Γ a b := by
  by_cases hab : a = b
  · subst hab; rw [hΓ.2.1]
  · classical
    let v : Fin d → ℝ := fun k => (if k = a then 1 else 0) - (if k = b then 1 else 0)
    have hsum : ∑ k : Fin d, v k = 0 := by
      simp only [v, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        sub_self]
    have hneg := hΓ.2.2 v hsum
    have hsym : Γ b a = Γ a b := congrFun (congrFun hΓ.1 a) b
    have hcalc : dotProduct v (Γ *ᵥ v) = -2 * Γ a b := by
      simp only [dotProduct, Matrix.mulVec, v]
      have hrow : ∀ r : Fin d, ∑ c : Fin d,
        Γ r c * ((if c = a then (1 : ℝ) else 0) - (if c = b then 1 else 0)) =
          Γ r a - Γ r b := fun r => by
        simp_rw [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
        simp
      simp_rw [hrow, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq']
      simp [hΓ.2.1 a, hΓ.2.1 b, hsym]
      ring
    linarith

lemma hrCovMatrix_posSemidef {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℝ}
    (hΓ : IsVariogramMatrix Γ) (m : Fin d) : IsRealPosSemidef (hrCovMatrix Γ m) := by
  constructor
  · ext i j
    simp only [Matrix.transpose_apply, hrCovMatrix]
    have hsym : Γ (deleteIdx m j) (deleteIdx m i) = Γ (deleteIdx m i) (deleteIdx m j) :=
      congrFun (congrFun hΓ.1 (deleteIdx m i)) (deleteIdx m j)
    rw [hsym]; ring
  · intro w
    classical
    -- Extend w : Fin (d - 1) → ℝ to v : Fin d → ℝ with v m = - ∑ i, w i!
    let v : Fin d → ℝ := fun k =>
      if h : k = m then -(∑ i : Fin (d - 1), w i)
      else w (Classical.choose (deleteIdx_surjective m h))
    have hv_del : ∀ i : Fin (d - 1), v (deleteIdx m i) = w i := fun i => by
      simp only [v, dite_eq_right (deleteIdx_ne m i)]
      congr 1
      exact deleteIdx_injective m
        (Classical.choose_spec (deleteIdx_surjective m (deleteIdx_ne m i)))
    have hv_m : v m = -(∑ i : Fin (d - 1), w i) := by simp [v]
    -- Helper: ∑ k : Fin d, f k = f m + ∑ i : Fin (d - 1), f (deleteIdx m i)
    have hsum_split : ∀ f : Fin d → ℝ,
        ∑ k : Fin d, f k = f m + ∑ i : Fin (d - 1), f (deleteIdx m i) := fun f => by
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ m)]
      congr 1
      symm
      refine Finset.sum_bij (fun i _ => deleteIdx m i) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_erase.mpr ⟨deleteIdx_ne m i, Finset.mem_univ _⟩
      · intro i₁ _ i₂ _ h; exact deleteIdx_injective m h
      · intro k hk
        obtain ⟨i, hi⟩ := deleteIdx_surjective m (Finset.mem_erase.mp hk).1
        exact ⟨i, Finset.mem_univ i, hi⟩
      · intro _ _; rfl
    have hv_sum : ∑ k : Fin d, v k = 0 := by
      rw [hsum_split v, hv_m]
      simp_rw [hv_del]
      ring
    have hneg := hΓ.2.2 v hv_sum
    have hquad : dotProduct v (Γ *ᵥ v) = -2 * dotProduct w (hrCovMatrix Γ m *ᵥ w) := by
      simp only [dotProduct, Matrix.mulVec]
      rw [hsum_split]
      simp_rw [hsum_split (fun c => Γ _ c * v c)]
      simp_rw [hv_del, hv_m, hΓ.2.1 m, zero_mul, zero_add]
      have hsym_m : ∀ i : Fin (d - 1), Γ m (deleteIdx m i) = Γ (deleteIdx m i) m := fun i =>
        congrFun (congrFun hΓ.1 (deleteIdx m i)) m
      simp_rw [hsym_m, hrCovMatrix]
      -- Expand both sides as double sums over Fin (d - 1) × Fin (d - 1)!
      have hL : (-(∑ i : Fin (d - 1), w i)) * (∑ j : Fin (d - 1), Γ (deleteIdx m j) m * w j) +
          ∑ i : Fin (d - 1), w i * (Γ (deleteIdx m i) m * (-(∑ j : Fin (d - 1), w j)) +
            ∑ j : Fin (d - 1), Γ (deleteIdx m i) (deleteIdx m j) * w j) =
          ∑ i : Fin (d - 1), ∑ j : Fin (d - 1),
            w i * w j *
              (Γ (deleteIdx m i) (deleteIdx m j) - Γ (deleteIdx m i) m - Γ (deleteIdx m j) m) := by
        have h1 : ∑ i : Fin (d - 1), ∑ j : Fin (d - 1),
            w i * w j *
              (Γ (deleteIdx m i) (deleteIdx m j) - Γ (deleteIdx m i) m - Γ (deleteIdx m j) m) =
            (∑ i : Fin (d - 1), ∑ j : Fin (d - 1),
              w i * (Γ (deleteIdx m i) (deleteIdx m j) * w j)) -
            (∑ i : Fin (d - 1), ∑ j : Fin (d - 1), w i * (Γ (deleteIdx m i) m * w j)) -
            (∑ i : Fin (d - 1), ∑ j : Fin (d - 1), w i * (Γ (deleteIdx m j) m * w j)) := by
          simp_rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        have hL1 : (-(∑ i : Fin (d - 1), w i)) * (∑ j : Fin (d - 1), Γ (deleteIdx m j) m * w j) =
            -(∑ i : Fin (d - 1), ∑ j : Fin (d - 1), w i * (Γ (deleteIdx m j) m * w j)) := by
          rw [neg_mul, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
        have hL2 : ∑ i : Fin (d - 1), w i * (Γ (deleteIdx m i) m * (-(∑ j : Fin (d - 1), w j)) +
            ∑ j : Fin (d - 1), Γ (deleteIdx m i) (deleteIdx m j) * w j) =
            -(∑ i : Fin (d - 1), ∑ j : Fin (d - 1), w i * (Γ (deleteIdx m i) m * w j)) +
            ∑ i : Fin (d - 1), ∑ j : Fin (d - 1),
              w i * (Γ (deleteIdx m i) (deleteIdx m j) * w j) := by
          have hterm : ∀ i : Fin (d - 1),
              w i * (Γ (deleteIdx m i) m * (-(∑ j : Fin (d - 1), w j)) +
                ∑ j : Fin (d - 1), Γ (deleteIdx m i) (deleteIdx m j) * w j) =
              -(∑ j : Fin (d - 1), w i * (Γ (deleteIdx m i) m * w j)) +
              ∑ j : Fin (d - 1), w i * (Γ (deleteIdx m i) (deleteIdx m j) * w j) := fun i => by
            rw [mul_add, mul_neg, mul_neg, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib]
        rw [h1, hL1, hL2]; ring
      have hR : -2 * ∑ i : Fin (d - 1), w i * ∑ j : Fin (d - 1),
          ((Γ (deleteIdx m i) m + Γ (deleteIdx m j) m - Γ (deleteIdx m i) (deleteIdx m j)) / 2 *
            w j) =
          ∑ i : Fin (d - 1), ∑ j : Fin (d - 1),
            w i * w j *
              (Γ (deleteIdx m i) (deleteIdx m j) - Γ (deleteIdx m i) m - Γ (deleteIdx m j) m) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hL, hR]
    linarith

/-- Elementary Cholesky factorization: every real symmetric positive semidefinite matrix `C`
factors as `A * Aᵀ = C`. -/
lemma exists_mul_transpose_eq_of_posSemidef {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsRealPosSemidef C) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, A * Aᵀ = C := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    ext i; exact i.elim0
  | succ n ih =>
    have hα_nn : 0 ≤ C 0 0 := by
      have h := hC.2 (Pi.single 0 1)
      simpa [dotProduct, Matrix.mulVec_single, Pi.single_apply] using h
    by_cases hα0 : C 0 0 = 0
    · -- Zero pivot: entire 0-th row and column vanish!
      have hrow0 : ∀ j : Fin n, C 0 j.succ = 0 := by
        intro j
        have hsym_j : C j.succ 0 = C 0 j.succ := congrFun (congrFun hC.1 0) j.succ
        by_contra hne
        let t : ℝ := -(C j.succ j.succ + 1) / (2 * C 0 j.succ)
        let w : Fin (n + 1) → ℝ := fun k => (if k = 0 then t else 0) + (if k = j.succ then 1 else 0)
        have hpos := hC.2 w
        have hcalc : dotProduct w (C *ᵥ w) = 2 * t * C 0 j.succ + C j.succ j.succ := by
          simp only [dotProduct, Matrix.mulVec, w]
          have hmv : ∀ r : Fin (n + 1), ∑ c : Fin (n + 1),
            C r c * ((if c = 0 then t else 0) + (if c = j.succ then 1 else 0)) =
              C r 0 * t + C r j.succ := fun r => by
            simp_rw [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, mul_one,
              Finset.sum_ite_eq']
            simp
          simp_rw [hmv, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, one_mul,
            Finset.sum_ite_eq']
          simp [hα0, hsym_j]
          ring
        have hval : 2 * t * C 0 j.succ = -(C j.succ j.succ + 1) := by
          simp only [t]; field_simp [hne]
        linarith
      let C' : Matrix (Fin n) (Fin n) ℝ := fun i j => C i.succ j.succ
      have hC' : IsRealPosSemidef C' := by
        constructor
        · ext i j; exact congrFun (congrFun hC.1 i.succ) j.succ
        · intro u
          have h := hC.2 (Fin.cons (α := fun _ => ℝ) 0 u)
          simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, C'] using h
      obtain ⟨A', hA'⟩ := ih hC'
      let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
        fun i j => Fin.cases 0 (fun i' => Fin.cases 0 (fun j' => A' i' j') j) i
      refine ⟨A, ?_⟩
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [A, hα0]
      · simp [A, hrow0 j']
      · have hsym : C i'.succ 0 = C 0 i'.succ := congrFun (congrFun hC.1 0) i'.succ
        simp [A, hsym, hrow0 i']
      · rw [Fin.sum_univ_succ]
        have hAA' := congrFun (congrFun hA' i') j'
        simpa [A, Matrix.mul_apply, Matrix.transpose_apply, C'] using hAA'
    · -- Positive pivot α = C 0 0 > 0: Schur complement!
      have hα_pos : 0 < C 0 0 := lt_of_le_of_ne hα_nn (Ne.symm hα0)
      let r : ℝ := Real.sqrt (C 0 0)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hα_pos
      have hr_sq : r ^ 2 = C 0 0 := Real.sq_sqrt hα_nn
      let b : Fin n → ℝ := fun i => C i.succ 0 / r
      let C' : Matrix (Fin n) (Fin n) ℝ := fun i j => C i.succ j.succ - b i * b j
      have hC' : IsRealPosSemidef C' := by
        constructor
        · ext i j
          rw [Matrix.transpose_apply]
          dsimp only [C']
          have hsym : C j.succ i.succ = C i.succ j.succ := congrFun (congrFun hC.1 i.succ) j.succ
          rw [hsym]; ring
        · intro u
          let t : ℝ := -(∑ i : Fin n, b i * u i) / r
          have hpos := hC.2 (Fin.cons (α := fun _ => ℝ) t u)
          have hsym_0 : ∀ j : Fin n, C 0 j.succ = r * b j := fun j => by
            have hsym : C 0 j.succ = C j.succ 0 := congrFun (congrFun hC.1 j.succ) 0
            rw [hsym]; simp only [b]; field_simp [hr_pos.ne']
          have hsym_1 : ∀ i : Fin n, C i.succ 0 = r * b i := fun i => by
            simp only [b]; field_simp [hr_pos.ne']
          have hquad :
            dotProduct (Fin.cons (α := fun _ => ℝ) t u) (C *ᵥ Fin.cons (α := fun _ => ℝ) t u) =
              dotProduct u (C' *ᵥ u) := by
            simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
              C']
            simp_rw [hsym_0, hsym_1, sub_mul, Finset.sum_sub_distrib, mul_sub]
            let S := ∑ i : Fin n, b i * u i
            have hS_eq1 : ∑ j : Fin n, r * b j * u j = r * S := by
              simp only [S, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
            have hS_eq2 : ∑ i : Fin n, u i * (r * b i * t + ∑ j : Fin n, C i.succ j.succ * u j) =
                r * t * S + ∑ i : Fin n, u i * ∑ j : Fin n, C i.succ j.succ * u j := by
              simp_rw [mul_add, Finset.sum_add_distrib]
              congr 1
              simp only [S, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
            have hS_eq3 : ∑ i : Fin n, u i * ∑ j : Fin n, b i * b j * u j = S ^ 2 := by
              simp only [S, sq, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
            rw [Finset.sum_sub_distrib, hS_eq1, hS_eq2, hS_eq3, ← hr_sq]
            have ht_eq : r * t = -S := by simp only [t, S]; field_simp [hr_pos.ne']
            have hcalc : t * (r ^ 2 * t + r * S) + r * t * S = -S ^ 2 := by
              have h1 : r ^ 2 * t = r * (r * t) := by ring
              have h2 : t * (r * (r * t) + r * S) = (r * t) * (r * t + S) := by ring
              rw [h1, h2, ht_eq]; ring
            linarith
          linarith
      obtain ⟨A', hA'⟩ := ih hC'
      let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
        fun i j =>
          Fin.cases (Fin.cases r (fun _ => 0) j) (fun i' =>
          Fin.cases (b i') (fun j' => A' i' j') j) i
      refine ⟨A, ?_⟩
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · rw [Fin.sum_univ_succ]; simp [A, ← sq, hr_sq]
      · rw [Fin.sum_univ_succ]
        have hsym : C 0 j'.succ = C j'.succ 0 := congrFun (congrFun hC.1 j'.succ) 0
        simp only [A, Fin.cases_zero, Fin.cases_succ, zero_mul, Finset.sum_const_zero, add_zero,
          hsym, b]
        field_simp [hr_pos.ne']
      · rw [Fin.sum_univ_succ]
        simp only [A, Fin.cases_zero, Fin.cases_succ, mul_zero, Finset.sum_const_zero, add_zero, b]
        field_simp [hr_pos.ne']
      · rw [Fin.sum_univ_succ]
        have hAA' := congrFun (congrFun hA' i') j'
        simp only [A, Fin.cases_zero, Fin.cases_succ]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, C'] at hAA'
        linarith

/-- Householder reflection matrix `H(w) = I - (2 / (w ⬝ᵥ w)) w wᵀ` (or `I` if `w = 0`). -/
noncomputable def householderMatrix {N : ℕ} (w : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  if w ⬝ᵥ w = 0 then 1
  else fun i j => (if i = j then 1 else 0) - (2 / (w ⬝ᵥ w)) * w i * w j

lemma dotProduct_self_eq_zero_iff {N : ℕ} (w : Fin N → ℝ) : w ⬝ᵥ w = 0 ↔ w = 0 := by
  constructor
  · intro h
    ext i
    have hnn : ∀ k : Fin N, 0 ≤ w k * w k := fun k => mul_self_nonneg (w k)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hnn k)).mp h i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp h0
  · rintro rfl; simp

lemma householderMatrix_transpose {N : ℕ} (w : Fin N → ℝ) :
    (householderMatrix w)ᵀ = householderMatrix w := by
  unfold householderMatrix
  by_cases h : w ⬝ᵥ w = 0
  · simp only [h, ↓reduceIte]; exact Matrix.transpose_one
  · simp only [h, ↓reduceIte]
    ext i j
    change (if j = i then (1 : ℝ) else 0) - 2 / (w ⬝ᵥ w) * w j * w i = _
    simp only [eq_comm]; ring

lemma householderMatrix_mul_self {N : ℕ} (w : Fin N → ℝ) :
    householderMatrix w * householderMatrix w = 1 := by
  unfold householderMatrix
  by_cases h : w ⬝ᵥ w = 0
  · simp only [h, ↓reduceIte]; exact Matrix.one_mul 1
  · simp only [h, ↓reduceIte]
    ext i j
    simp only [Matrix.one_apply]
    let c := 2 / (w ⬝ᵥ w)
    change ∑ k : Fin N, ((if i = k then (1 : ℝ) else 0) - c * w i * w k) *
        ((if k = j then 1 else 0) - c * w k * w j) = if i = j then 1 else 0
    have h1 : ∀ k : Fin N,
        ((if i = k then (1 : ℝ) else 0) - c * w i * w k) *
          ((if k = j then 1 else 0) - c * w k * w j) =
        (if k = i then (if k = j then (1 : ℝ) else 0) else 0) -
        (if k = i then c * w i * w j else 0) -
        (if k = j then c * w i * w j else 0) +
        (c ^ 2 * w i * w j) * (w k * w k) := fun k => by
      by_cases hki : k = i
      · subst hki; by_cases hkj : k = j
        · subst hkj; simp; ring
        · simp [hkj]; ring
      · by_cases hkj : k = j
        · subst hkj; simp [hki, Ne.symm hki]; ring
        · simp [hki, hkj, Ne.symm hki]; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    have hdot : ∑ k : Fin N, w k * w k = w ⬝ᵥ w := rfl
    rw [hdot]
    have hc : c ^ 2 * (w ⬝ᵥ w) = 2 * c := by simp only [c]; field_simp [h]
    have hterm : c ^ 2 * w i * w j * (w ⬝ᵥ w) = 2 * (c * w i * w j) := by
      have : c ^ 2 * w i * w j * (w ⬝ᵥ w) = (c ^ 2 * (w ⬝ᵥ w)) * w i * w j := by ring
      rw [this, hc]; ring
    linarith

lemma householderMatrix_vecMul {N : ℕ} (w v : Fin N → ℝ) :
    v ᵥ* householderMatrix w = fun j =>
      v j - (if w ⬝ᵥ w = 0 then 0 else (2 * (v ⬝ᵥ w) / (w ⬝ᵥ w)) * w j) := by
  unfold householderMatrix
  ext j
  by_cases h : w ⬝ᵥ w = 0
  · simp only [h, ↓reduceIte, Matrix.vecMul_one, sub_zero]
  · simp only [h, ↓reduceIte]
    let d := w ⬝ᵥ w
    change ∑ k : Fin N, v k * ((if k = j then (1 : ℝ) else 0) - 2 / d * w k * w j) =
      v j - 2 * (v ⬝ᵥ w) / d * w j
    have h1 : ∀ k : Fin N, v k * ((if k = j then (1 : ℝ) else 0) - 2 / d * w k * w j) =
        (if k = j then v j else 0) - (2 / d * w j) * (v k * w k) := fun k => by
      by_cases hkj : k = j
      · subst hkj; simp; ring
      · simp [hkj]; ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    have hdot : ∑ k : Fin N, v k * w k = v ⬝ᵥ w := rfl
    rw [hdot]; ring

/-- Elementary orthogonal extension lemma: if `A, B : Matrix (Fin m) (Fin N) ℝ` satisfy `A * Aᵀ =
B * Bᵀ`,
then there exists an orthogonal matrix `Q : Matrix (Fin N) (Fin N) ℝ` (`Qᵀ * Q = 1 ∧ Q * Qᵀ = 1`)
such that `A = B * Q`. -/
lemma exists_orthogonal_mul_eq {m N : ℕ} (A B : Matrix (Fin m) (Fin N) ℝ)
    (hAB : A * Aᵀ = B * Bᵀ) :
    ∃ Q : Matrix (Fin N) (Fin N) ℝ, Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ A = B * Q := by
  induction m with
  | zero =>
    refine ⟨1, by simp, by simp, ?_⟩
    ext i; exact i.elim0
  | succ m ih =>
    let A' : Matrix (Fin m) (Fin N) ℝ := fun i => A i.succ
    let B' : Matrix (Fin m) (Fin N) ℝ := fun i => B i.succ
    have hAB' : A' * A'ᵀ = B' * B'ᵀ := by
      ext i j
      exact congrFun (congrFun hAB i.succ) j.succ
    obtain ⟨Q₁, hQ₁_tr, hQ₁_mul, hQ₁_eq⟩ := ih A' B' hAB'
    let B₁ : Matrix (Fin (m + 1)) (Fin N) ℝ := B * Q₁
    have hB₁_gram : A * Aᵀ = B₁ * B₁ᵀ := by
      simp only [B₁, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q₁ Q₁ᵀ Bᵀ, hQ₁_mul, Matrix.one_mul, hAB]
    have hB₁_succ : ∀ i : Fin m, B₁ i.succ = A i.succ := fun i => by
      ext j
      have h := congrFun (congrFun hQ₁_eq i) j
      rw [Matrix.mul_apply] at h
      simpa [B₁, A', B', Matrix.mul_apply] using h.symm
    let u : Fin N → ℝ := A 0
    let v : Fin N → ℝ := B₁ 0
    let w : Fin N → ℝ := fun k => v k - u k
    let H : Matrix (Fin N) (Fin N) ℝ := householderMatrix w
    have hH_tr : Hᵀ = H := householderMatrix_transpose w
    have hH_sq : H * H = 1 := householderMatrix_mul_self w
    refine ⟨Q₁ * H, ?_, ?_, ?_⟩
    · rw [Matrix.transpose_mul, hH_tr, Matrix.mul_assoc, ← Matrix.mul_assoc Q₁ᵀ Q₁ H, hQ₁_tr,
        Matrix.one_mul, hH_sq]
    · rw [Matrix.transpose_mul, hH_tr, Matrix.mul_assoc, ← Matrix.mul_assoc H H Q₁ᵀ, hH_sq,
        Matrix.one_mul, hQ₁_mul]
    · rw [← Matrix.mul_assoc]
      change A = B₁ * H
      ext i j
      have hrow_mul : ∀ r : Fin (m + 1), (B₁ * H) r j = (B₁ r ᵥ* H) j := fun r => by
        simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
      rw [hrow_mul i, householderMatrix_vecMul]
      refine Fin.cases ?_ (fun i' => ?_) i
      · -- Row 0: v ᵥ* H = u!
        change u j = v j - if w ⬝ᵥ w = 0 then 0 else 2 * (v ⬝ᵥ w) / (w ⬝ᵥ w) * w j
        by_cases hw0 : w ⬝ᵥ w = 0
        · rw [ite_eq_left hw0, sub_zero]
          have hw_eq := (dotProduct_self_eq_zero_iff w).mp hw0
          have hj := congrFun hw_eq j
          simp only [w, Pi.zero_apply] at hj
          linarith
        · rw [ite_eq_right hw0]
          have huu_vv : u ⬝ᵥ u = v ⬝ᵥ v := by
            have h00 := congrFun (congrFun hB₁_gram 0) 0
            simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, u, v] using h00
          have hdot_rel : w ⬝ᵥ w = 2 * (v ⬝ᵥ w) := by
            simp only [dotProduct, w] at huu_vv ⊢
            have h1 : ∑ k : Fin N, (v k - u k) * (v k - u k) =
                (∑ k : Fin N, v k * v k) - 2 * (∑ k : Fin N, v k * u k) +
                  (∑ k : Fin N, u k * u k) := by
              have hexp : ∀ k : Fin N, (v k - u k) * (v k - u k) =
                  v k * v k - 2 * (v k * u k) + u k * u k := fun k => by ring
              simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
            have h2 : ∑ k : Fin N, v k * (v k - u k) =
                (∑ k : Fin N, v k * v k) - (∑ k : Fin N, v k * u k) := by
              simp_rw [mul_sub, Finset.sum_sub_distrib]
            rw [h1, h2, huu_vv]; ring
          rw [← hdot_rel, div_self hw0, one_mul]
          simp only [w]; ring
      · -- Rows i'.succ: B₁ i'.succ ⬝ᵥ w = 0, so unchanged!
        rw [hB₁_succ i']
        have horth : A i'.succ ⬝ᵥ w = 0 := by
          have hi0 := congrFun (congrFun hB₁_gram i'.succ) 0
          have h1 : A i'.succ ⬝ᵥ u = B₁ i'.succ ⬝ᵥ v := by
            simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, u, v] using hi0
          rw [hB₁_succ i'] at h1
          simp only [dotProduct, w] at h1 ⊢
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          linarith
        dsimp only
        rw [horth, mul_zero, zero_div, zero_mul]
        split_ifs <;> ring

/-! #### 4.2 Exact Centered Multivariate Gaussian `centeredGaussian` & Covariance Uniqueness -/

/-- Exact centered multivariate Gaussian `N(0, C)` on `Fin n → ℝ`, constructed from an elementary
Cholesky square root `A * Aᵀ = C` and proved choice-independent via `stdNormalPi_orthogonal`. -/
noncomputable def centeredGaussian {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (hC : IsRealPosSemidef C) : SubProbMeasure (Fin n → ℝ) :=
  let A := Classical.choose (exists_mul_transpose_eq_of_posSemidef hC)
  (stdNormalPi n).map (fun z => A *ᵥ z) (measurable_mulVec A)

lemma centeredGaussian_univ {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (hC : IsRealPosSemidef C) :
    (centeredGaussian C hC).prob Set.univ = 1 := by
  exact stdNormalPi_univ n


end HuslerReissDefinitions
end SolveAll.HuslerReissDomainGoodnessOfFit

end

end Papers.hr_gof
