module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Strong Modulus Marcus Inequality and Sub-Pate Permanental Domination for
Rank-One Diagonal Block Matrices Across All m >= 1, k >= 3",
Hexagon 2612.01706v1 (2026), https://hexagonmath.org/2612.01706v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/marcus-ext-d-rank1-lean/tree/f59da80a598ec68b4962a5c892969840927b6f9f
-/

public import Papers.marcus_ext_d_rank1.RankOneFactorization

/-!
# Rank-One Diagonal Marcus Inequality: Balancing, Equality, and Main Theorems
-/

namespace Papers.marcus_ext_d_rank1

@[expose] public section

open scoped Matrix BigOperators ComplexOrder
open Real Set Filter Topology

namespace ExtensionD


/-! ### Section 5: Exact-Equality Balancing on `C_2`, Spectral-Jensen Concavity, & `m_i = 0` Eq.
(4.7) -/

lemma yOfR_zero : yOfR 0 = 0 := by simp [yOfR]

lemma uOfR_zero : uOfR 0 = 0 := by simp [uOfR, yOfR_zero]

lemma yOfR_pos {r : ℝ} (hr : 0 < r) : 0 < yOfR r := by
  unfold yOfR
  have h1 : 0 < Real.sqrt (r ^ 2 + 4 * r) := Real.sqrt_pos.mpr (by nlinarith)
  linarith

lemma yOfR_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ yOfR r := by
  unfold yOfR
  have h1 : 0 ≤ Real.sqrt (r ^ 2 + 4 * r) := Real.sqrt_nonneg _
  linarith

lemma yOfR_sq {r : ℝ} (hr : 0 ≤ r) : yOfR r ^ 2 = r * (1 + yOfR r) := by
  unfold yOfR
  have hnn : 0 ≤ r ^ 2 + 4 * r := by nlinarith
  have hsq : Real.sqrt (r ^ 2 + 4 * r) ^ 2 = r ^ 2 + 4 * r := Real.sq_sqrt hnn
  nlinarith

lemma rOfY_yOfR {r : ℝ} (hr : 0 ≤ r) : rOfY (yOfR r) = r := by
  unfold rOfY
  have hy : 0 < 1 + yOfR r := by linarith [yOfR_nonneg hr]
  rw [yOfR_sq hr]
  field_simp [hy.ne']

lemma yOfR_rOfY {y : ℝ} (hy : 0 ≤ y) : yOfR (rOfY y) = y := by
  unfold yOfR rOfY
  have h1 : 0 < 1 + y := by linarith
  have hrad : (y ^ 2 / (1 + y)) ^ 2 + 4 * (y ^ 2 / (1 + y)) =
      (y * (y + 2) / (1 + y)) ^ 2 := by
    field_simp [h1.ne']; ring
  rw [hrad, Real.sqrt_sq (by positivity)]
  field_simp [h1.ne']; ring

lemma yOfR_strictMonoOn : StrictMonoOn yOfR (Ici 0) := by
  intro r hr s hs hrs
  unfold yOfR
  have hsq : Real.sqrt (r ^ 2 + 4 * r) < Real.sqrt (s ^ 2 + 4 * s) :=
    Real.sqrt_lt_sqrt (by nlinarith [mem_Ici.mp hr]) (by nlinarith [mem_Ici.mp hr, mem_Ici.mp hs])
  linarith

lemma continuousOn_yOfR : ContinuousOn yOfR (Ici 0) := by
  unfold yOfR
  have hpoly : ContinuousOn (fun r : ℝ => r ^ 2 + 4 * r) (Ici 0) := by fun_prop
  exact (continuousOn_id.add (Real.continuous_sqrt.comp_continuousOn hpoly)).div_const 2

lemma uOfR_eq_of_y {y : ℝ} (hy : 0 ≤ y) :
    uOfR (rOfY y) = y * (1 + y) / (y ^ 2 + y + 1) := by
  unfold uOfR
  rw [yOfR_rOfY hy]
  unfold rOfY
  have h1 : 0 < 1 + y := by linarith
  have h2 : 0 < y ^ 2 + y + 1 := by nlinarith
  field_simp [h1.ne', h2.ne']; ring

lemma uOfR_eq_one_sub {r : ℝ} (hr : 0 ≤ r) :
    uOfR r = 1 - 1 / (yOfR r ^ 2 + yOfR r + 1) := by
  have hy := yOfR_nonneg hr
  have h := uOfR_eq_of_y hy
  rw [rOfY_yOfR hr] at h
  rw [h]
  have h2 : 0 < yOfR r ^ 2 + yOfR r + 1 := by nlinarith
  field_simp [h2.ne']; ring

lemma uOfR_pos {r : ℝ} (hr : 0 < r) : 0 < uOfR r :=
  div_pos (yOfR_pos hr) (by linarith)

lemma uOfR_strictMonoOn : StrictMonoOn uOfR (Ici 0) := by
  intro r hr s hs hrs
  rw [uOfR_eq_one_sub (mem_Ici.mp hr), uOfR_eq_one_sub (mem_Ici.mp hs)]
  have hyr := yOfR_nonneg (mem_Ici.mp hr)
  have hys := yOfR_nonneg (mem_Ici.mp hs)
  have hlt := yOfR_strictMonoOn hr hs hrs
  have hd1 : 0 < yOfR r ^ 2 + yOfR r + 1 := by nlinarith
  have hden : yOfR r ^ 2 + yOfR r + 1 < yOfR s ^ 2 + yOfR s + 1 := by nlinarith
  have := one_div_lt_one_div_of_lt hd1 hden
  linarith

lemma continuousOn_uOfR : ContinuousOn uOfR (Ici 0) := by
  unfold uOfR
  exact continuousOn_yOfR.div (continuousOn_const.add continuousOn_id)
    (fun r hr => by linarith [mem_Ici.mp hr])

/-- `ru(r) = r * u(r)`, a continuous strictly increasing bijection `[0, ∞) → [0, ∞)`. -/
noncomputable def ruOfR (r : ℝ) : ℝ := r * uOfR r

lemma ruOfR_zero : ruOfR 0 = 0 := by simp [ruOfR]

lemma continuousOn_ruOfR : ContinuousOn ruOfR (Ici 0) :=
  continuousOn_id.mul continuousOn_uOfR

lemma ruOfR_strictMonoOn : StrictMonoOn ruOfR (Ici 0) := by
  intro r hr s hs hrs
  unfold ruOfR
  have hr0 : 0 ≤ r := mem_Ici.mp hr
  have hs0 : 0 < s := by linarith
  have hur : 0 ≤ uOfR r := by
    rcases hr0.eq_or_lt with rfl | hp
    · simp [uOfR_zero]
    · exact le_of_lt (uOfR_pos hp)
  have hus : 0 < uOfR s := uOfR_pos hs0
  have hu_lt : uOfR r < uOfR s := uOfR_strictMonoOn hr hs hrs
  nlinarith

lemma ruOfR_surj_nonneg {t : ℝ} (ht : 0 ≤ t) : ∃ r : ℝ, 0 ≤ r ∧ ruOfR r = t := by
  have h1 : (1 / 2 : ℝ) ≤ uOfR (2 * t + 2) := by
    have hge : (1 / 2 : ℝ) ≤ 2 * t + 2 := by linarith
    have hu_half : uOfR (1 / 2) = 2 / 3 := by
      have hy : yOfR (1 / 2) = 1 := by
        have := yOfR_rOfY (y := (1 : ℝ)) zero_le_one
        unfold rOfY at this; norm_num at this; exact this
      unfold uOfR; rw [hy]; norm_num
    have hmono := uOfR_strictMonoOn.monotoneOn (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
      (mem_Ici.mpr (by linarith)) hge
    linarith
  have htop : t ≤ ruOfR (2 * t + 2) := by unfold ruOfR; nlinarith
  have hmem : t ∈ Icc (ruOfR 0) (ruOfR (2 * t + 2)) := by rw [ruOfR_zero]; exact ⟨ht, htop⟩
  rcases intermediate_value_Icc (by linarith : (0 : ℝ) ≤ 2 * t + 2)
      (continuousOn_ruOfR.mono (fun r hr => hr.1)) hmem with ⟨r, hr, hEq⟩
  exact ⟨r, hr.1, hEq⟩

/-- Auxiliary def `invRU`. -/
noncomputable def invRU (t : ℝ) : ℝ :=
  if ht : 0 ≤ t then Classical.choose (ruOfR_surj_nonneg ht) else 0

lemma invRU_nonneg (t : ℝ) : 0 ≤ invRU t := by
  unfold invRU
  split_ifs with ht
  · exact (Classical.choose_spec (ruOfR_surj_nonneg ht)).1
  · exact le_rfl

lemma ruOfR_invRU {t : ℝ} (ht : 0 ≤ t) : ruOfR (invRU t) = t := by
  unfold invRU; simp only [ht, ↓reduceDIte]
  exact (Classical.choose_spec (ruOfR_surj_nonneg ht)).2

lemma invRU_ruOfR {r : ℝ} (hr : 0 ≤ r) : invRU (ruOfR r) = r := by
  have ht : 0 ≤ ruOfR r := by
    unfold ruOfR
    rcases hr.eq_or_lt with rfl | hp
    · simp [uOfR_zero]
    · exact le_of_lt (mul_pos hp (uOfR_pos hp))
  exact ruOfR_strictMonoOn.injOn (invRU_nonneg (ruOfR r)) hr (ruOfR_invRU ht)

lemma invRU_mono {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) : invRU t₁ ≤ invRU t₂ := by
  have ht₂ : 0 ≤ t₂ := le_trans ht₁ hle
  by_contra hlt; push Not at hlt
  have := ruOfR_strictMonoOn (invRU_nonneg t₂) (invRU_nonneg t₁) hlt
  rw [ruOfR_invRU ht₁, ruOfR_invRU ht₂] at this
  linarith

/-- **Zhang Lemma 1.3 Step 1 (Monotone Fixed-Point Iteration — Zero PSD Assumption on `C`):**
    For any nonnegative matrix `C : Matrix (Fin m) (Fin m) ℝ` (`m ≥ 1`) with positive off-diagonal
    row sums, there exist `r_1, ..., r_m > 0` solving `r_a u(r_a) = ∑_{b ≠ a} C_{ab} u(r_b)`. -/
theorem exists_balance_params {m : ℕ} (hm : 1 ≤ m) {C : Matrix (Fin m) (Fin m) ℝ}
    (hC_nn : ∀ a b, 0 ≤ C a b)
    (hC_pos : ∀ a : Fin m, 0 < ∑ b ∈ Finset.univ.erase a, C a b) :
    ∃ r : Fin m → ℝ, (∀ a, 0 < r a) ∧
      (∀ a, r a * uOfR (r a) = ∑ b ∈ Finset.univ.erase a, C a b * uOfR (r b)) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let deg : Fin m → ℝ := fun a => ∑ b ∈ Finset.univ.erase a, C a b
  obtain ⟨a_min, _, ha_min⟩ := Finset.exists_min_image Finset.univ deg Finset.univ_nonempty
  obtain ⟨a_max, _, ha_max⟩ := Finset.exists_max_image Finset.univ deg Finset.univ_nonempty
  set d_min : ℝ := deg a_min
  set d_max : ℝ := deg a_max
  have hdmin_pos : 0 < d_min := hC_pos a_min
  have hdeg_ge : ∀ a, d_min ≤ deg a := fun a => ha_min a (Finset.mem_univ a)
  have hdeg_le : ∀ a, deg a ≤ d_max := fun a => ha_max a (Finset.mem_univ a)
  let step : (Fin m → ℝ) → (Fin m → ℝ) := fun r a =>
    invRU (∑ b ∈ Finset.univ.erase a, C a b * uOfR (r b))
  let seq : ℕ → (Fin m → ℝ) := fun n => step^[n] (fun _ => d_min)
  have hseq_succ : ∀ n, seq (n + 1) = step (seq n) := fun n => Function.iterate_succ_apply' step n _
  have hstep_mono : ∀ {r₁ r₂ : Fin m → ℝ}, (∀ b, 0 ≤ r₁ b) → (∀ b, r₁ b ≤ r₂ b) →
      ∀ a, step r₁ a ≤ step r₂ a := by
    intro r₁ r₂ hr₁ hle a
    apply invRU_mono
    · refine Finset.sum_nonneg fun b _ => mul_nonneg (hC_nn a b) ?_
      rcases (hr₁ b).eq_or_lt with h0 | hp
      · rw [← h0, uOfR_zero]
      · exact le_of_lt (uOfR_pos hp)
    · refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (hC_nn a b)
      exact uOfR_strictMonoOn.monotoneOn (hr₁ b) (le_trans (hr₁ b) (hle b)) (hle b)
  have hseq_ge : ∀ n a, d_min ≤ seq n a := by
    intro n
    induction n with
    | zero => intro a; exact le_rfl
    | succ n ih =>
      intro a; rw [hseq_succ]
      have h1 : d_min ≤ step (fun _ => d_min) a := by
        conv_lhs => rw [← invRU_ruOfR (le_of_lt hdmin_pos)]
        apply invRU_mono (le_of_lt (mul_pos hdmin_pos (uOfR_pos hdmin_pos)))
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hdeg_ge a) (le_of_lt (uOfR_pos hdmin_pos))
      exact le_trans h1 (hstep_mono (fun _ => le_of_lt hdmin_pos) ih a)
  have hseq_mono : ∀ n a, seq n a ≤ seq (n + 1) a := by
    intro n
    induction n with
    | zero => intro a; exact hseq_ge 1 a
    | succ n ih =>
      intro a; rw [hseq_succ, hseq_succ]
      exact hstep_mono (fun b => le_trans (le_of_lt hdmin_pos) (hseq_ge n b)) ih a
  have hseq_le : ∀ n a, seq n a ≤ d_max := by
    intro n
    induction n with
    | zero => intro a; exact le_trans (hdeg_ge a) (hdeg_le a)
    | succ n ih =>
      intro a; rw [hseq_succ]
      have hdmax_nn : 0 ≤ d_max := le_trans (le_of_lt hdmin_pos) (le_trans (hdeg_ge a) (hdeg_le a))
      rw [← invRU_ruOfR hdmax_nn]
      apply invRU_mono
      · refine Finset.sum_nonneg fun b _ => mul_nonneg (hC_nn a b)
          (le_of_lt (uOfR_pos (lt_of_lt_of_le hdmin_pos (hseq_ge n b))))
      · calc ∑ b ∈ Finset.univ.erase a, C a b * uOfR (seq n b)
            ≤ ∑ b ∈ Finset.univ.erase a, C a b * uOfR d_max :=
              Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
                (uOfR_strictMonoOn.monotoneOn (le_trans (le_of_lt hdmin_pos) (hseq_ge n b))
                  hdmax_nn (ih b)) (hC_nn a b)
          _ = deg a * uOfR d_max := (Finset.sum_mul _ _ _).symm
          _ ≤ d_max * uOfR d_max := mul_le_mul_of_nonneg_right (hdeg_le a)
              (le_of_lt (uOfR_pos (lt_of_lt_of_le hdmin_pos (le_trans (hdeg_ge a) (hdeg_le a)))))
  let r : Fin m → ℝ := fun a => ⨆ n : ℕ, seq n a
  have hbdd : ∀ a, BddAbove (Set.range (fun n => seq n a)) := fun a =>
    ⟨d_max, by rintro _ ⟨n, rfl⟩; exact hseq_le n a⟩
  have htend : ∀ a, Tendsto (fun n => seq n a) atTop (𝓝 (r a)) := fun a =>
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => hseq_mono n a) (hbdd a)
  have hr_pos : ∀ a, 0 < r a := fun a =>
    lt_of_lt_of_le hdmin_pos (le_ciSup_of_le (hbdd a) 0 le_rfl)
  refine ⟨r, hr_pos, fun a => ?_⟩
  have hrec : ∀ n, ruOfR (seq (n + 1) a) = ∑ b ∈ Finset.univ.erase a, C a b * uOfR (seq n b) := by
    intro n; rw [hseq_succ]
    exact ruOfR_invRU (Finset.sum_nonneg fun b _ => mul_nonneg (hC_nn a b)
      (le_of_lt (uOfR_pos (lt_of_lt_of_le hdmin_pos (hseq_ge n b)))))
  have hL : Tendsto (fun n => ruOfR (seq (n + 1) a)) atTop (𝓝 (ruOfR (r a))) := by
    have hcont : ContinuousAt ruOfR (r a) :=
      continuousOn_ruOfR.continuousAt (Ici_mem_nhds (hr_pos a))
    exact (hcont.tendsto.comp (htend a)).comp (tendsto_add_atTop_nat 1)
  have hR : Tendsto (fun n => ∑ b ∈ Finset.univ.erase a, C a b * uOfR (seq n b)) atTop
      (𝓝 (∑ b ∈ Finset.univ.erase a, C a b * uOfR (r b))) := by
    refine tendsto_finsetSum _ fun b _ => ?_
    have hcont : ContinuousAt uOfR (r b) :=
      continuousOn_uOfR.continuousAt (Ici_mem_nhds (hr_pos b))
    exact (hcont.tendsto.comp (htend b)).const_mul (C a b)
  exact tendsto_nhds_unique hL (hR.congr fun n => (hrec n).symm)

/-- **Exact-Equality Balancing Identity on `C_2 = H ∘ H̄`:**
    When `r_a > 0` balances `C_2`, setting `u_a = u(r_a)` gives
    `x_a = k ∑_b |H_{ab}|^2 u_b = k y(r_a)` **identically** and `(k u_a) / x_a = 1 / (1 + r_a)`. -/
theorem exact_balancing_identity {m k : ℕ} (hk : 1 ≤ k)
    {H : Matrix (Fin m) (Fin m) ℂ} (hdiag : ∀ a, H a a = 1)
    {r : Fin m → ℝ} (hr_pos : ∀ a, 0 < r a)
    (hbal : ∀ a, r a * uOfR (r a) =
      ∑ b ∈ Finset.univ.erase a, ‖H a b‖ ^ 2 * uOfR (r b)) (a : Fin m) :
    (k : ℝ) * ∑ b : Fin m, ‖H a b‖ ^ 2 * uOfR (r b) = (k : ℝ) * yOfR (r a) ∧
    (k : ℝ) * uOfR (r a) / ((k : ℝ) * ∑ b : Fin m, ‖H a b‖ ^ 2 * uOfR (r b)) =
      1 / (1 + r a) := by
  have hsum : ∑ b : Fin m, ‖H a b‖ ^ 2 * uOfR (r b) = yOfR (r a) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hdiag a, norm_one, one_pow, one_mul,
      ← hbal a]
    unfold uOfR
    have h1 : (1 + r a : ℝ) ≠ 0 := by linarith [hr_pos a]
    field_simp [h1]
  have hx_eq : (k : ℝ) * ∑ b : Fin m, ‖H a b‖ ^ 2 * uOfR (r b) = (k : ℝ) * yOfR (r a) := by
    rw [hsum]
  refine ⟨hx_eq, ?_⟩
  rw [hx_eq]
  unfold uOfR
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  have hy_ne : yOfR (r a) ≠ 0 := (yOfR_pos (hr_pos a)).ne'
  have h1 : (1 + r a : ℝ) ≠ 0 := by linarith [hr_pos a]
  field_simp [hk_ne, hy_ne, h1]

/-- Elementary calculus inequality `2 log(1 + λ) > λ (2 + 3 λ) / (1 + λ)^2` for `λ > 0`. -/
lemma two_mul_log_one_add_gt_rat {x : ℝ} (hx : 0 < x) :
    x * (2 + 3 * x) / (1 + x) ^ 2 < 2 * Real.log (1 + x) := by
  let f : ℝ → ℝ := fun t => 2 * Real.log (1 + t) - t * (2 + 3 * t) / (1 + t) ^ 2
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt f (2 * t ^ 2 / (1 + t) ^ 3) t := by
    intro t ht
    have h1 : (1 + t : ℝ) ≠ 0 := by linarith [mem_Ici.mp ht]
    have hlog : HasDerivAt (fun y => 2 * Real.log (1 + y)) (2 * (1 / (1 + t))) t := by
      have := ((hasDerivAt_id t).const_add 1).log h1
      simpa [one_div] using this.const_mul 2
    have hnum : HasDerivAt (fun y => y * (2 + 3 * y)) (1 * (2 + 3 * t) + t * (3 * 1)) t :=
      (hasDerivAt_id t).mul (((hasDerivAt_id t).const_mul 3).const_add 2)
    have hden : HasDerivAt (fun y => (1 + y) ^ 2) (2 * (1 + t) * 1) t := by
      convert ((hasDerivAt_id t).const_add 1).pow 2 using 1
      · ext y; simp [Pi.pow_apply]
      · simp
    convert hlog.sub (hnum.div hden (pow_ne_zero 2 h1)) using 1
    field_simp [h1]; ring
  have hmono : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      rw [(hderiv t (mem_Ici.mpr (le_of_lt ht0))).deriv]
      positivity
  have hpos : 0 < f x := by rw [← hf0]; exact hmono self_mem_Ici (le_of_lt hx) hx
  dsimp only [f] at hpos; linarith

/-- **Spectral-Jensen Strict Concavity (`ψ(λ) = D(λ) / λ` on `(0, ∞)`):**
    Proved unconditionally: `ψ''(λ) = -(2 (1 + λ)^2 log(1 + λ) - λ (2 + 3 λ)) / (λ^3 (1 + λ)^2) <
    0`,
    so `psiSpectral` is strictly concave on `(0, ∞)`. -/
theorem psiSpectral_strictConcaveOn : StrictConcaveOn ℝ (Ioi (0 : ℝ)) psiSpectral := by
  let g : ℝ → ℝ := fun t => ((1 + t) * Real.log (1 + t) - t) / (t ^ 2 * (1 + t))
  have hderiv1 : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt psiSpectral (g t) t := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have h1 : (1 + t : ℝ) ≠ 0 := by linarith
    have hev : psiSpectral =ᶠ[𝓝 t] fun s => DFn s / s := by
      filter_upwards [lt_mem_nhds ht0] with s hs
      simp [psiSpectral, hs.ne']
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    unfold DFn
    have hlog : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa [one_div] using ((hasDerivAt_id t).const_add 1).log h1
    have hD : HasDerivAt (fun s => s - Real.log (1 + s)) (1 - 1 / (1 + t)) t :=
      (hasDerivAt_id t).sub hlog
    have hid : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    convert hD.fun_div hid ht0.ne' using 1
    change ((1 + t) * Real.log (1 + t) - t) / (t ^ 2 * (1 + t)) =
      ((1 - 1 / (1 + t)) * t - (t - Real.log (1 + t)) * 1) / t ^ 2
    field_simp [ht0.ne', h1]; ring
  have hderiv2 : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt g (-(2 * (1 + t) ^ 2 * Real.log (1 + t) - t * (2 + 3 * t)) /
        (t ^ 3 * (1 + t) ^ 2)) t := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have h1 : (1 + t : ℝ) ≠ 0 := by linarith
    have hden : t ^ 2 * (1 + t) ≠ 0 := mul_ne_zero (pow_ne_zero 2 ht0.ne') h1
    have hlog : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa [one_div] using ((hasDerivAt_id t).const_add 1).log h1
    have hnum : HasDerivAt (fun s => (1 + s) * Real.log (1 + s) - s)
        ((1 * Real.log (1 + t) + (1 + t) * (1 / (1 + t))) - 1) t :=
      (((hasDerivAt_id t).const_add 1).mul hlog).sub (hasDerivAt_id t)
    have hden_d : HasDerivAt (fun s => s ^ 2 * (1 + s)) (2 * t * (1 + t) + t ^ 2 * 1) t := by
      have hsq : HasDerivAt (fun s => s ^ 2) (2 * t) t := by
        convert hasDerivAt_pow 2 t using 1; norm_num
      exact hsq.mul ((hasDerivAt_id t).const_add 1)
    convert hnum.div hden_d hden using 1
    field_simp [ht0.ne', h1]; ring
  apply strictConcaveOn_of_deriv2_neg (convex_Ioi 0)
  · exact fun t ht => (hderiv1 t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hev_deriv : deriv psiSpectral =ᶠ[𝓝 t] g := by
      filter_upwards [lt_mem_nhds ht0] with s hs
      exact (hderiv1 s hs).deriv
    have h2 : HasDerivAt (deriv psiSpectral)
        (-(2 * (1 + t) ^ 2 * Real.log (1 + t) - t * (2 + 3 * t)) / (t ^ 3 * (1 + t) ^ 2)) t :=
      (hderiv2 t ht).congr_of_eventuallyEq hev_deriv
    rw [Function.iterate_succ_apply', Function.iterate_one, h2.deriv]
    have hlog := two_mul_log_one_add_gt_rat ht0
    have h1 : 0 < (1 + t) ^ 2 := by positivity
    have hnum_pos : 0 < 2 * (1 + t) ^ 2 * Real.log (1 + t) - t * (2 + 3 * t) := by
      have hmul := (div_lt_iff₀ h1).mp hlog
      linarith
    have hden_pos : 0 < t ^ 3 * (1 + t) ^ 2 := by positivity
    exact div_neg_of_neg_of_pos (by linarith) hden_pos

/-- **Explicit `m_i = 0` Boundary Case in Eq. (4.7) (Unconditional):**
    For every `r > 0` and every `m ∈ [0, 1]` (explicitly covering `m = 0`, `m = 1`, and `m ∈ (0,
    1)`),
    `m * log r + (1/2) * binEnt m ≤ (1/2) * log(1 + r^2)`.
    At the boundary `m = 0` (`m_i = 0`), the inequality holds strictly as `0 < (1/2) log(1 + r^2)`.
-/
theorem eq47_scalar_bound_all_m {r m : ℝ} (hr : 0 < r) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    m * Real.log r + (1 / 2 : ℝ) * binEnt m ≤ (1 / 2 : ℝ) * Real.log (1 + r ^ 2) := by
  have h1r : 1 < 1 + r ^ 2 := by nlinarith
  rcases hm0.eq_or_lt with rfl | hm_pos
  · -- Explicit `m_i = 0` boundary case: `0 < (1/2) log(1 + r^2)`
    unfold binEnt
    simp only [zero_mul, neg_zero, sub_zero, Real.log_one, mul_zero, sub_self, add_zero]
    have hlog_pos : 0 < Real.log (1 + r ^ 2) := Real.log_pos h1r
    linarith
  · rcases hm1.eq_or_lt with rfl | hm_lt1
    · -- Explicit `m_i = 1` boundary case: `log r < (1/2) log(1 + r^2)`
      unfold binEnt
      simp only [sub_self, Real.log_one, mul_zero, zero_mul, one_mul, add_zero]
      have hlog_lt : Real.log (r ^ 2) < Real.log (1 + r ^ 2) :=
        Real.log_lt_log (by positivity) (by linarith)
      rw [Real.log_pow] at hlog_lt; push_cast at hlog_lt; linarith
    · -- Interior `m ∈ (0, 1)` via Gibbs's inequality `log x ≤ x - 1`
      have h1m : 0 < 1 - m := by linarith
      have h1r_pos : 0 < 1 + r ^ 2 := by positivity
      have hgibbs1 : Real.log (r ^ 2 / (m * (1 + r ^ 2))) ≤ r ^ 2 / (m * (1 + r ^ 2)) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have hgibbs2 : Real.log (1 / ((1 - m) * (1 + r ^ 2))) ≤ 1 / ((1 - m) * (1 + r ^ 2)) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h1 : Real.log (r ^ 2 / (m * (1 + r ^ 2))) =
          2 * Real.log r - Real.log m - Real.log (1 + r ^ 2) := by
        rw [Real.log_div (by positivity) (by positivity),
          Real.log_mul hm_pos.ne' h1r_pos.ne', Real.log_pow]
        push_cast; ring
      have h2 : Real.log (1 / ((1 - m) * (1 + r ^ 2))) =
          -Real.log (1 - m) - Real.log (1 + r ^ 2) := by
        rw [Real.log_div one_ne_zero (by positivity), Real.log_one,
          Real.log_mul h1m.ne' h1r_pos.ne']
        ring
      rw [h1] at hgibbs1
      rw [h2] at hgibbs2
      have hm_le : m * (2 * Real.log r - Real.log m - Real.log (1 + r ^ 2)) ≤
          r ^ 2 / (1 + r ^ 2) - m := by
        have := mul_le_mul_of_nonneg_left hgibbs1 (le_of_lt hm_pos)
        have hsimp : m * (r ^ 2 / (m * (1 + r ^ 2)) - 1) = r ^ 2 / (1 + r ^ 2) - m := by
          field_simp [hm_pos.ne', h1r_pos.ne']
        linarith
      have h1m_le : (1 - m) * (-Real.log (1 - m) - Real.log (1 + r ^ 2)) ≤
          1 / (1 + r ^ 2) - (1 - m) := by
        have := mul_le_mul_of_nonneg_left hgibbs2 (le_of_lt h1m)
        have hsimp : (1 - m) * (1 / ((1 - m) * (1 + r ^ 2)) - 1) = 1 / (1 + r ^ 2) - (1 - m) := by
          field_simp [h1m.ne', h1r_pos.ne']
        linarith
      have hsum_one : r ^ 2 / (1 + r ^ 2) + 1 / (1 + r ^ 2) = 1 := by
        field_simp [h1r_pos.ne']; ring
      unfold binEnt
      linarith

/-- Explicit strict boundary check at `m_i = 0` in Eq. (4.7). -/
lemma eq47_m_zero_strict {r : ℝ} (hr : 0 < r) :
    (0 : ℝ) * Real.log r + (1 / 2 : ℝ) * binEnt 0 < (1 / 2 : ℝ) * Real.log (1 + r ^ 2) := by
  unfold binEnt
  simp only [zero_mul, neg_zero, sub_zero, Real.log_one, mul_zero, sub_self, add_zero]
  have h : 0 < Real.log (1 + r ^ 2) := Real.log_pos (by nlinarith)
  linarith

/-- Subharmonic slope-jump & single-crossing derivative check for any admissible cutoff
    `0 < t₀ ≤ k (1 + x) / x`. -/
lemma subharmonic_slope_jump_nonneg {k : ℕ} {x t₀ : ℝ} (hx : 0 < x)
    (ht0_pos : 0 < t₀) (ht0_le : t₀ ≤ (k : ℝ) * (1 + x) / x) :
    0 ≤ (k : ℝ) - (x / (1 + x)) * t₀ ∧
    ∀ t : ℝ, 0 < t → t < t₀ → x / (1 + x) - (k : ℝ) / t < 0 := by
  have h1x : 0 < 1 + x := by linarith
  have hmul : x * t₀ ≤ (k : ℝ) * (1 + x) := by
    have := (le_div_iff₀ hx).mp ht0_le
    linarith
  have hjump : 0 ≤ (k : ℝ) - (x / (1 + x)) * t₀ := by
    rw [sub_nonneg]
    have hrew : x / (1 + x) * t₀ = x * t₀ / (1 + x) := by ring
    rw [hrew, div_le_iff₀ h1x]
    linarith
  refine ⟨hjump, fun t ht0 htt0 => ?_⟩
  have hlt1 : (k : ℝ) / t₀ < (k : ℝ) / t := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have : 0 < x * t₀ := mul_pos hx ht0_pos
      nlinarith
    exact div_lt_div_of_pos_left hk_pos ht0 htt0
  have hle2 : x / (1 + x) ≤ (k : ℝ) / t₀ := by
    rw [div_le_div_iff₀ h1x ht0_pos]
    linarith
  linarith

/-! ### Section 6: Cleanly Isolated Published External Analytic Hypotheses (ONLY 2 `Prop`s) -/

/-- **Degree-`k` Subharmonic Replacement + Gaussian Covariance Change + Spectral Jensen**
    (extending Teng Zhang `arXiv:2612.07595v1`, Lemma 3.1 to degree-`k` radial surrogates on
    rank-1 diagonal blocks `H ⊗ J_k`, using `psiSpectral_strictConcaveOn`; ZERO use of Zhang Eq.
    (2.9)
    and ZERO use of Lieb's inequality).
    Stated in multiplicative form so `per(H ⊗ J_k) > 0` follows automatically. -/
def GaussianSubharmonicBoundRankOne : Prop :=
  ∀ {m k : ℕ}, 2 ≤ k →
    ∀ (H : Matrix (Fin m) (Fin m) ℂ), H.PosSemidef → (∀ a, H a a = 1) →
    ∀ (u : Fin m → ℝ), (∀ a, 0 < u a) →
    ∀ (t₀ : Fin m → ℝ),
      (∀ a,
        let x := (k : ℝ) * ∑ b : Fin m, ‖H a b‖ ^ 2 * u b
        0 < t₀ a ∧ t₀ a ≤ (k : ℝ) * (1 + x) / x) →
      ((k.factorial : ℝ) ^ m) *
        Real.exp (∑ a : Fin m,
          let x := (k : ℝ) * ∑ b : Fin m, ‖H a b‖ ^ 2 * u b
          PhiK k x (t₀ a) - ((k : ℝ) * u a / x) * DFn x) ≤
        (kroneckerJ H k).permanent.re

section
attribute [local instance high] instAtLeastTwo2 instAtLeastTwo4

/-- **Anari–Rezaei Universal Entropy Upper Bound** (Anari–Rezaei 2025 / Zhang `arXiv:2612.07595v1`,
    Lemma 4.1 + Eq. (4.7) [with `m_i = 0` proved unconditionally in `eq47_scalar_bound_all_m`] +
    Lemma B.4 — requires NO PSD assumption on `C` and makes ZERO use of Zhang Eq. (2.9)). -/
def AnariRezaeiEntropyBound : Prop :=
  ∀ {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ),
    (∀ a b, C a b = C b a) → (∀ a b, 0 ≤ C a b) → (∀ a, C a a = 1) →
    (∀ a, 0 < ∑ b ∈ Finset.univ.erase a, C a b) →
    ∀ (r : Fin m → ℝ), (∀ a, 0 < r a) →
      (∀ a, r a * uOfR (r a) = ∑ b ∈ Finset.univ.erase a, C a b * uOfR (r b)) →
      Real.log C.permanent ≤ ∑ a : Fin m, (1 / 2 : ℝ) * Real.log (1 + (r a) ^ 2)

end

/-! ### Section 7: Main Extension D Theorems (All `m ≥ 1`, All `k ≥ 3` Landmark + Unified `k ≥ 2` +
Equality) -/

/-- Strict Sub-Pate Domination `(1 / (k!)^m) per(H ⊗ J_k) > per(H ∘ H̄)` when `C_2 = H ∘ H̄`
    has no isolated row/column (`∀ a, ∑_{b ≠ a} |H_{ab}|^2 > 0`), for ALL `m ≥ 1, k ≥ 2`. -/
theorem extensionD_normalized_strict_of_no_isolated
    (hGauss : GaussianSubharmonicBoundRankOne)
    (hAR : AnariRezaeiEntropyBound)
    {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k)
    {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.PosSemidef) (hdiag : ∀ a, H a a = 1)
    (hpos_deg : ∀ a : Fin m, 0 < ∑ b ∈ Finset.univ.erase a, ‖H a b‖ ^ 2) :
    (hadamardSqMod H).permanent <
      (kroneckerJ H k).permanent.re / ((k.factorial : ℝ) ^ m) := by
  let C₂ := hadamardSqMod H
  have hC₂_symm : ∀ a b, C₂ a b = C₂ b a := by
    intro a b
    dsimp only [C₂, hadamardSqMod]
    have hHerm : H b a = star (H a b) := by
      have h := congrFun (congrFun hH.isHermitian.eq b) a
      simpa [Matrix.conjTranspose_apply] using h.symm
    rw [hHerm, norm_star]
  have hC₂_nn : ∀ a b, 0 ≤ C₂ a b := fun a b => sq_nonneg _
  have hC₂_diag : ∀ a, C₂ a a = 1 := fun a => by
    simp [C₂, hadamardSqMod, hdiag a]
  obtain ⟨r, hr_pos, hbal⟩ := exists_balance_params hm hC₂_nn hpos_deg
  let y : Fin m → ℝ := fun a => yOfR (r a)
  let u : Fin m → ℝ := fun a => uOfR (r a)
  let t₀ : Fin m → ℝ := fun a => t0Opt k (y a)
  have hy_pos : ∀ a, 0 < y a := fun a => yOfR_pos (hr_pos a)
  have hu_pos : ∀ a, 0 < u a := fun a => uOfR_pos (hr_pos a)
  have hbal_id : ∀ a,
      (k : ℝ) * ∑ b : Fin m, ‖H a b‖ ^ 2 * u b = (k : ℝ) * y a ∧
      (k : ℝ) * u a / ((k : ℝ) * ∑ b : Fin m, ‖H a b‖ ^ 2 * u b) = 1 / (1 + r a) :=
    fun a => exact_balancing_identity (by omega : 1 ≤ k) hdiag hr_pos hbal a
  have ht₀_valid : ∀ a,
      let x := (k : ℝ) * ∑ b : Fin m, ‖H a b‖ ^ 2 * u b
      0 < t₀ a ∧ t₀ a ≤ (k : ℝ) * (1 + x) / x := by
    intro a
    dsimp only
    rw [(hbal_id a).1]
    exact t0Opt_valid hk (hy_pos a)
  have hG_lb := hGauss hk H hH hdiag u hu_pos t₀ ht₀_valid
  have hsum_eq :
      (∑ a : Fin m,
        let x := (k : ℝ) * ∑ b : Fin m, ‖H a b‖ ^ 2 * u b
        PhiK k x (t₀ a) - ((k : ℝ) * u a / x) * DFn x) =
      ∑ a : Fin m, gK k (y a) (t0Opt k (y a)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only
    rw [(hbal_id a).2, (hbal_id a).1]
    unfold gK
    have hr_eq : rOfY (y a) = r a := rOfY_yOfR (le_of_lt (hr_pos a))
    rw [hr_eq]; ring
  rw [hsum_eq] at hG_lb
  have hAR_ub := hAR C₂ hC₂_symm hC₂_nn hC₂_diag hpos_deg r hr_pos hbal
  have hgap_sum :
      ∑ a : Fin m, (1 / 2 : ℝ) * Real.log (1 + (r a) ^ 2) <
        ∑ a : Fin m, gK k (y a) (t0Opt k (y a)) := by
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ => ?_
    have hsc := scalar_gap_all_kge2 hk (hy_pos a)
    unfold rhsTarget at hsc
    rwa [rOfY_yOfR (le_of_lt (hr_pos a))] at hsc
  have hC₂_ge1 : 1 ≤ C₂.permanent := by
    unfold Matrix.permanent
    have h1 : (1 : ℝ) = ∏ a : Fin m, C₂ ((1 : Equiv.Perm (Fin m)) a) a := by simp [hC₂_diag]
    rw [h1]
    exact Finset.single_le_sum (f := fun σ : Equiv.Perm (Fin m) => ∏ a : Fin m, C₂ (σ a) a)
      (fun σ _ => Finset.prod_nonneg fun a _ => hC₂_nn _ _)
      (Finset.mem_univ (1 : Equiv.Perm (Fin m)))
  have hC₂_pos : 0 < C₂.permanent := by linarith
  have hlog_lt : Real.log C₂.permanent < ∑ a : Fin m, gK k (y a) (t0Opt k (y a)) := by
    linarith
  have hexp_lt : C₂.permanent < Real.exp (∑ a : Fin m, gK k (y a) (t0Opt k (y a))) := by
    rw [← Real.exp_log hC₂_pos]
    exact Real.exp_lt_exp.mpr hlog_lt
  have hfac_pos : (0 : ℝ) < ((k.factorial : ℝ) ^ m) := by
    have : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    positivity
  have hdiv_ge : Real.exp (∑ a : Fin m, gK k (y a) (t0Opt k (y a))) ≤
      (kroneckerJ H k).permanent.re / ((k.factorial : ℝ) ^ m) := by
    rw [le_div_iff₀ hfac_pos]
    linarith
  exact lt_of_lt_of_le hexp_lt hdiv_ge

/-- **Induction on `m` Using EXACT Isolated-Block Equality (`NO LiebPermanentInequality`!):**
    For ALL `k ≥ 2`, ALL `m : ℕ`, and every correlation matrix `H ∈ ℙ_m` (`H a a = 1`),
    `per(H ∘ H̄) ≤ per(H ⊗ J_k) / (k!)^m`, with strict inequality whenever `H ≠ I_m`. -/
theorem extensionD_normalized_induction
    (hGauss : GaussianSubharmonicBoundRankOne)
    (hAR : AnariRezaeiEntropyBound)
    {k : ℕ} (hk : 2 ≤ k) :
    ∀ {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ},
      H.PosSemidef → (∀ a : Fin m, H a a = 1) →
      (hadamardSqMod H).permanent ≤ (kroneckerJ H k).permanent.re / ((k.factorial : ℝ) ^ m) ∧
      (H ≠ 1 → (hadamardSqMod H).permanent <
        (kroneckerJ H k).permanent.re / ((k.factorial : ℝ) ^ m)) := by
  intro m
  induction m with
  | zero =>
    intro H _ _
    refine ⟨?_, ?_⟩
    · have h1 : (kroneckerJ H k).permanent = 1 := by
        have hH1 : H = 1 := by ext a; exact Fin.elim0 a
        rw [hH1, kroneckerJ_one_perm]; simp
      have h2 : (hadamardSqMod H).permanent = 1 := by
        unfold Matrix.permanent
        rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 0))]
        · simp
        · intro σ _ hne; exact (hne (Equiv.ext fun i => Fin.elim0 i)).elim
        · intro h; exact (h (Finset.mem_univ 1)).elim
      rw [h1, h2]; simp
    · intro hne; exfalso; apply hne; ext a; exact Fin.elim0 a
  | succ m ih =>
    intro H hH hdiag
    by_cases hall : ∀ a : Fin (m + 1), 0 < ∑ b ∈ Finset.univ.erase a, ‖H a b‖ ^ 2
    · have hlt := extensionD_normalized_strict_of_no_isolated hGauss hAR
        (by omega : 1 ≤ m + 1) hk hH hdiag hall
      exact ⟨le_of_lt hlt, fun _ => hlt⟩
    · push Not at hall
      rcases hall with ⟨a₀, ha₀⟩
      have hrow0 : ∀ b : Fin (m + 1), b ≠ a₀ → H a₀ b = 0 := by
        intro b hba
        have hsum0 : ∑ x ∈ Finset.univ.erase a₀, ‖H a₀ x‖ ^ 2 = 0 :=
          le_antisymm ha₀ (Finset.sum_nonneg fun x _ => sq_nonneg _)
        have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg (‖H a₀ x‖)).mp
          hsum0 b (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      have hcol0 : ∀ b : Fin (m + 1), b ≠ a₀ → H b a₀ = 0 := by
        intro b hba
        have hHerm : H b a₀ = star (H a₀ b) := by
          have h := congrFun (congrFun hH.isHermitian.eq b) a₀
          simpa [Matrix.conjTranspose_apply] using h.symm
        rw [hHerm, hrow0 b hba, star_zero]
      let H' : Matrix (Fin m) (Fin m) ℂ := H.submatrix a₀.succAbove a₀.succAbove
      have hH'_psd : H'.PosSemidef := hH.submatrix _
      have hH'_diag : ∀ x : Fin m, H' x x = 1 := fun x => hdiag (a₀.succAbove x)
      -- Exact block-diagonal equality on `H ⊗ J_k`
      have hK_eq : (kroneckerJ H k).permanent.re / ((k.factorial : ℝ) ^ (m + 1)) =
          (kroneckerJ H' k).permanent.re / ((k.factorial : ℝ) ^ m) := by
        have hk_iso := kroneckerJ_perm_isolated_eq (H := H) (k := k) (a := a₀) (hdiag a₀) hrow0
        have hre := congr_arg Complex.re hk_iso
        simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
          sub_zero] at hre
        have hfac_ne : (k.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne'
        rw [hre, pow_succ']
        field_simp [hfac_ne]
        rfl
      -- Exact isolated-row equality on `C_2 = hadamardSqMod H`
      have hC_eq : (hadamardSqMod H).permanent = (hadamardSqMod H').permanent := by
        have h1 := perm_eq_delete_isolated (C := hadamardSqMod H) (a := a₀)
          (by simp [hadamardSqMod, hdiag a₀])
          (fun b hb => by simp [hadamardSqMod, hrow0 b hb])
        rw [h1]; rfl
      obtain ⟨ih_le, ih_strict⟩ := ih hH'_psd hH'_diag
      refine ⟨?_, ?_⟩
      · rw [hK_eq, hC_eq]; exact ih_le
      · intro hne
        have hH'_ne : H' ≠ 1 := by
          intro hH'1
          apply hne
          ext i j
          by_cases hi : i = a₀
          · rw [hi]
            by_cases hj : j = a₀
            · rw [hj]; simp [hdiag a₀]
            · simp [Ne.symm hj, hrow0 j hj]
          · by_cases hj : j = a₀
            · rw [hj]; simp [hi, hcol0 i hi]
            · obtain ⟨x, hx⟩ := Fin.exists_succAbove_eq hi
              obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hj
              have hxy := congr_fun (congr_fun hH'1 x) y
              simp only [H', Matrix.submatrix_apply, hx, hy, Matrix.one_apply] at hxy ⊢
              by_cases h : x = y
              · have hij : i = j := hx.symm.trans (by rw [h]; exact hy)
                simpa [h, hij] using hxy
              · have hij : i ≠ j := fun h' => h (a₀.succAbove_right_injective (hx.trans
                (h'.trans hy.symm)))
                simpa [h, hij] using hxy
        rw [hK_eq, hC_eq]
        exact ih_strict hH'_ne

/-- **Main Normalized Chain Theorem (Extension D — All `m ≥ 1`, All `k ≥ 2`):**
    For every complex correlation matrix `H ∈ ℙ_m` (`H a a = 1`, arbitrary rank) and every `k ≥ 2`:
      `(1 / (k!)^m) per(H ⊗ J_k) ≥ per(H ∘ H̄) ≥ per(|H|^{∘ k}) ≥ per(H^{∘ k}) ≥ 0`,
    with equality `(1 / (k!)^m) per(H ⊗ J_k) = per(H^{∘ k})` iff `H = I_m` (and iff equality holds
    with `per(|H|^{∘ k})` or `per(H ∘ H̄)`). -/
theorem extensionD_normalized_chain
    (hGauss : GaussianSubharmonicBoundRankOne)
    (hAR : AnariRezaeiEntropyBound)
    {m k : ℕ} (hk : 2 ≤ k)
    {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.PosSemidef) (hdiag : ∀ a, H a a = 1) :
    (kroneckerJ H k).permanent.im = 0 ∧
    (hadamardPow H k).permanent.im = 0 ∧
    (hadamardConj H).permanent = ((hadamardSqMod H).permanent : ℂ) ∧
    0 ≤ (hadamardPow H k).permanent.re ∧
    (hadamardPow H k).permanent.re ≤ (hadamardModPow H k).permanent ∧
    (hadamardModPow H k).permanent ≤ (hadamardSqMod H).permanent ∧
    (hadamardSqMod H).permanent ≤ (kroneckerJ H k).permanent.re / ((k.factorial : ℝ) ^ m) ∧
    ((kroneckerJ H k).permanent.re / ((k.factorial : ℝ) ^ m) = (hadamardPow H k).permanent.re ↔ H =
    1) ∧
    ((kroneckerJ H k).permanent.re / ((k.factorial : ℝ) ^ m) = (hadamardModPow H k).permanent ↔ H =
    1) ∧
    ((kroneckerJ H k).permanent.re / ((k.factorial : ℝ) ^ m) = (hadamardSqMod H).permanent ↔ H =
      1) := by
  have hKim := (posSemidef_perm_real_nonneg (kroneckerJ_posSemidef (k := k) hH)).1
  obtain ⟨hPim, hPnn, _, hPleM, hMleC2⟩ := hadamardPow_le_hadamardModPow_le_C2 hk hH hdiag
  obtain ⟨hC2leK, hstrict⟩ := extensionD_normalized_induction hGauss hAR hk hH hdiag
  have h1_val : H = 1 →
      (kroneckerJ H k).permanent.re / ((k.factorial : ℝ) ^ m) = 1 ∧
      (hadamardSqMod H).permanent = 1 ∧
      (hadamardModPow H k).permanent = 1 ∧
      (hadamardPow H k).permanent.re = 1 := by
    intro hH1
    subst hH1
    have hfac_ne : ((k.factorial : ℝ) ^ m) ≠ 0 := by
      have : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      positivity
    have hK1 : (kroneckerJ (1 : Matrix (Fin m) (Fin m) ℂ) k).permanent.re /
      ((k.factorial : ℝ) ^ m) = 1 := by
      rw [kroneckerJ_one_perm]
      have hre : (((k.factorial : ℂ) ^ m).re) = (k.factorial : ℝ) ^ m := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hre, div_self hfac_ne]
    have hS1 : hadamardSqMod (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
      ext a b; by_cases h : a = b <;> simp [hadamardSqMod, Matrix.one_apply, h]
    have hM1 : hadamardModPow (1 : Matrix (Fin m) (Fin m) ℂ) k = 1 := by
      ext a b; by_cases h : a = b
      · subst h; simp [hadamardModPow]
      · simp [hadamardModPow, h, zero_pow (by omega : k ≠ 0)]
    have hP1 : hadamardPow (1 : Matrix (Fin m) (Fin m) ℂ) k = 1 := by
      ext a b; by_cases h : a = b
      · subst h; simp [hadamardPow]
      · simp [hadamardPow, h, zero_pow (by omega : k ≠ 0)]
    refine ⟨hK1, ?_, ?_, ?_⟩
    · rw [hS1, Matrix.permanent_one]
    · rw [hM1, Matrix.permanent_one]
    · rw [hP1, Matrix.permanent_one, Complex.one_re]
  refine ⟨hKim, hPim, hadamardConj_permanent_eq H, hPnn, hPleM, hMleC2, hC2leK, ?_, ?_, ?_⟩
  · constructor
    · intro hEq; by_contra hne; have := hstrict hne; linarith
    · intro hH1; obtain ⟨a, _, _, d⟩ := h1_val hH1; linarith
  · constructor
    · intro hEq; by_contra hne; have := hstrict hne; linarith
    · intro hH1; obtain ⟨a, _, c, _⟩ := h1_val hH1; linarith
  · constructor
    · intro hEq; by_contra hne; have := hstrict hne; linarith
    · intro hH1; obtain ⟨a, b, _, _⟩ := h1_val hH1; linarith

/-- **Diagonal-Scaled Extension D Chain (`A = D (H ⊗ J_k) D^*`, handling zero entries in `D`
    cleanly):**
    For ALL `m : ℕ`, ALL `k ≥ 2`, any complex vector `d : Fin (m * k) → ℂ`, and any correlation
    matrix `H ∈ ℙ_m` (`H a a = 1`), letting `A = diagCongruence d (kroneckerJ H k)`:
      `per(A) ≥ (∏ |d_i|^2) (k!)^m per(H ∘ H̄) ≥ per(|G|) ≥ |per(G)| = per(G) ≥ 0`. -/
theorem extensionD_diag_scaled_chain
    (hGauss : GaussianSubharmonicBoundRankOne)
    (hAR : AnariRezaeiEntropyBound)
    {m k : ℕ} (hk : 2 ≤ k)
    (d : Fin (m * k) → ℂ) {H : Matrix (Fin m) (Fin m) ℂ}
    (hH : H.PosSemidef) (hdiag : ∀ a, H a a = 1) :
    let A := diagCongruence d (kroneckerJ H k)
    let scale : ℝ := ∏ i : Fin (m * k), ‖d i‖ ^ 2
    A.permanent.im = 0 ∧
    (blockPermanentMatrix A).permanent.im = 0 ∧
    0 ≤ (blockPermanentMatrix A).permanent.re ∧
    (blockPermanentMatrix A).permanent.re ≤ (modulusBlockPermMatrix A).permanent ∧
    (modulusBlockPermMatrix A).permanent ≤ scale * ((k.factorial : ℝ) ^ m) * (hadamardSqMod
    H).permanent ∧
    scale * ((k.factorial : ℝ) ^ m) * (hadamardSqMod H).permanent ≤ A.permanent.re := by
  intro A scale
  have hA_psd : A.PosSemidef := by
    have hK := kroneckerJ_posSemidef (k := k) hH
    have hEq : A = (Matrix.diagonal (fun i => star (d i)))ᴴ * kroneckerJ H k *
        Matrix.diagonal (fun i => star (d i)) := by
      dsimp only [A, diagCongruence]
      rw [conjTranspose_diagonal_eq, conjTranspose_diagonal_eq]
      simp
    rw [hEq]
    exact hK.conjTranspose_mul_mul_same _
  have hAim := (posSemidef_perm_real_nonneg hA_psd).1
  obtain ⟨hGim, hGnn, _, hGleC⟩ := modulus_perm_ge_abs_perm hA_psd
  obtain ⟨hAp, _, hCp⟩ := diagCongruence_kroneckerJ_scaling d H
  obtain ⟨_, _, _, _, _, hMleC2, hC2leK, _, _, _⟩ :=
    extensionD_normalized_chain hGauss hAR hk hH hdiag
  have hscale_nn : 0 ≤ scale := Finset.prod_nonneg fun _ _ => sq_nonneg _
  have hfac_pos : (0 : ℝ) < ((k.factorial : ℝ) ^ m) := by
    have : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    positivity
  have hA_re : A.permanent.re = scale * (kroneckerJ H k).permanent.re := by
    rw [hAp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine ⟨hAim, hGim, hGnn, hGleC, ?_, ?_⟩
  · rw [hCp]
    exact mul_le_mul_of_nonneg_left hMleC2 (mul_nonneg hscale_nn (le_of_lt hfac_pos))
  · rw [hA_re]
    have h1 : ((k.factorial : ℝ) ^ m) * (hadamardSqMod H).permanent ≤
      (kroneckerJ H k).permanent.re := by
      have := (le_div_iff₀ hfac_pos).mp hC2leK
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hscale_nn
    linarith

/-- **UNIFIED EXTENSION D MAIN THEOREM (ALL `m ≥ 1`, ALL `k ≥ 2`, Rank-`≤ 1` Diagonal Blocks,
    Arbitrary Rank, Including Zero Diagonal Entries — Pate-Free, Lieb-Free, Eq.-(2.9)-Free):**
    For every complex Hermitian PSD matrix `A ∈ ℙ_{mk}` with rank-`≤ 1` diagonal blocks:
      `per(A) ≥ per(|G|) ≥ |per(G)| = per(G) ≥ 0`.
    (Prior art note: at `k = 2`, this inequality also follows from Pate 1984 + Teng Zhang Dec 4,
    2026;
    for all `m ≥ 1, k ≥ 3`, this is a genuinely new theorem where Pate's conjecture Eq. (19) remains
    open.) -/
theorem extensionD_rank1_all_kge2_strong_modulus
    (hGauss : GaussianSubharmonicBoundRankOne)
    (hAR : AnariRezaeiEntropyBound)
    {m k : ℕ} (hk : 2 ≤ k)
    {A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ}
    (hA : A.PosSemidef) (hr1 : HasRankLeOneDiagBlocks A) :
    A.permanent.im = 0 ∧
    (blockPermanentMatrix A).permanent.im = 0 ∧
    0 ≤ (blockPermanentMatrix A).permanent.re ∧
    ‖(blockPermanentMatrix A).permanent‖ = (blockPermanentMatrix A).permanent.re ∧
    (blockPermanentMatrix A).permanent.re ≤ (modulusBlockPermMatrix A).permanent ∧
    (modulusBlockPermMatrix A).permanent ≤ A.permanent.re := by
  have hAim := (posSemidef_perm_real_nonneg hA).1
  obtain ⟨hGim, hGnn, hGabs, hGleC⟩ := modulus_perm_ge_abs_perm hA
  refine ⟨hAim, hGim, hGnn, hGabs, hGleC, ?_⟩
  by_cases hpos : ∀ i : Fin (m * k), 0 < (A i i).re
  · obtain ⟨d, H, _, hH_psd, hH_diag, hA_eq, _⟩ :=
      rankOneDiagBlocks_factorization (by omega : 1 ≤ k) hA hr1 hpos
    rw [hA_eq]
    have hchain := extensionD_diag_scaled_chain hGauss hAR hk d hH_psd hH_diag
    exact le_trans hchain.2.2.2.2.1 hchain.2.2.2.2.2
  · push Not at hpos
    rcases hpos with ⟨i₀, hi₀⟩
    have h0 : (A i₀ i₀).re = 0 := le_antisymm hi₀ (posSemidef_diag_re_nonneg hA i₀)
    obtain ⟨hA0, hC0, _⟩ := zero_diag_reduction hA h0
    rw [hA0, hC0, Complex.zero_re]

/-- **COMPLETE EQUALITY CLAUSE (ALL `m ≥ 1`, ALL `k ≥ 2`, No Zero Diagonal Entry):**
    When `A ∈ ℙ_{mk}` has rank-`≤ 1` diagonal blocks and no zero diagonal entry (`∀ i, A i i ≠ 0`),
      `per(A) = per(G) ↔ per(A) = per(|G|) ↔ IsBlockDiagonal A`. -/
theorem extensionD_rank1_equality_iff
    (hGauss : GaussianSubharmonicBoundRankOne)
    (hAR : AnariRezaeiEntropyBound)
    {m k : ℕ} (hk : 2 ≤ k)
    {A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ}
    (hA : A.PosSemidef) (hr1 : HasRankLeOneDiagBlocks A)
    (hnonzero : ∀ i : Fin (m * k), A i i ≠ 0) :
    (A.permanent.re = (blockPermanentMatrix A).permanent.re ↔ IsBlockDiagonal A) ∧
    (A.permanent.re = (modulusBlockPermMatrix A).permanent ↔ IsBlockDiagonal A) := by
  have hpos : ∀ i, 0 < (A i i).re := fun i => (posSemidef_diag_re_pos_iff_ne_zero hA i).mpr
    (hnonzero i)
  obtain ⟨d, H, hd_ne, hH_psd, hH_diag, hA_eq, hbd_iff⟩ :=
    rankOneDiagBlocks_factorization (by omega : 1 ≤ k) hA hr1 hpos
  let scale : ℝ := ∏ i : Fin (m * k), ‖d i‖ ^ 2
  have hscale_pos : 0 < scale :=
    Finset.prod_pos fun i _ => sq_pos_of_pos (norm_pos_iff.mpr (hd_ne i))
  have hfac_pos : (0 : ℝ) < ((k.factorial : ℝ) ^ m) := by
    have : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    positivity
  obtain ⟨hAp, hGp, hCp⟩ := diagCongruence_kroneckerJ_scaling d H
  rw [← hA_eq] at hAp hGp hCp
  have hA_re : A.permanent.re = scale * (kroneckerJ H k).permanent.re := by
    rw [hAp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hG_re : (blockPermanentMatrix A).permanent.re =
      scale * ((k.factorial : ℝ) ^ m) * (hadamardPow H k).permanent.re := by
    rw [hGp]
    have hsc : ((scale : ℂ) * ((k.factorial : ℂ) ^ m)) =
        (((scale * ((k.factorial : ℝ) ^ m)) : ℝ) : ℂ) := by push_cast; rfl
    rw [hsc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  obtain ⟨_, _, _, _, _, _, _, hEqP, hEqM, _⟩ :=
    extensionD_normalized_chain hGauss hAR hk hH_psd hH_diag
  rw [hbd_iff]
  constructor
  · rw [hA_re, hG_re, ← hEqP]
    constructor
    · intro hEq
      have h1 : (kroneckerJ H k).permanent.re = ((k.factorial : ℝ) ^ m) *
        (hadamardPow H k).permanent.re := by
        apply mul_left_cancel₀ hscale_pos.ne'
        linarith
      rw [h1, mul_div_cancel_left₀ _ hfac_pos.ne']
    · intro hEq
      have h1 : (kroneckerJ H k).permanent.re = ((k.factorial : ℝ) ^ m) *
        (hadamardPow H k).permanent.re := by
        have := (div_eq_iff hfac_pos.ne').mp hEq
        linarith
      rw [h1]; ring
  · rw [hA_re, hCp, ← hEqM]
    constructor
    · intro hEq
      have h1 : (kroneckerJ H k).permanent.re = ((k.factorial : ℝ) ^ m) *
        (hadamardModPow H k).permanent := by
        apply mul_left_cancel₀ hscale_pos.ne'
        linarith
      rw [h1, mul_div_cancel_left₀ _ hfac_pos.ne']
    · intro hEq
      have h1 : (kroneckerJ H k).permanent.re = ((k.factorial : ℝ) ^ m) *
        (hadamardModPow H k).permanent := by
        have := (div_eq_iff hfac_pos.ne').mp hEq
        linarith
      rw [h1]; ring

/-- **STRICT NOVELTY LANDMARK THEOREM (ALL `m ≥ 1`, ALL `k ≥ 3`, Rank-`≤ 1` Diagonal Blocks):**
    For all `m ≥ 1`, all `k ≥ 3` (where Pate's conjecture Eq. (19) remains open for all `m ≥ 3, k ≥
    3`
    and the companion diagonal-block theorem is disjoint), and every complex Hermitian PSD matrix
    `A ∈ ℙ_{mk}` with rank-`≤ 1` diagonal blocks:
      `per(A) ≥ per(|G|) ≥ |per(G)| = per(G) ≥ 0`,
    and whenever no diagonal entry of `A` vanishes,
      `per(A) = per(G) ↔ per(A) = per(|G|) ↔ IsBlockDiagonal A`. -/
theorem extensionD_rank1_kge3_strong_modulus
    (hGauss : GaussianSubharmonicBoundRankOne)
    (hAR : AnariRezaeiEntropyBound)
    {m k : ℕ} (hk : 3 ≤ k)
    {A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ}
    (hA : A.PosSemidef) (hr1 : HasRankLeOneDiagBlocks A) :
    A.permanent.im = 0 ∧
    (blockPermanentMatrix A).permanent.im = 0 ∧
    0 ≤ (blockPermanentMatrix A).permanent.re ∧
    ‖(blockPermanentMatrix A).permanent‖ = (blockPermanentMatrix A).permanent.re ∧
    (blockPermanentMatrix A).permanent.re ≤ (modulusBlockPermMatrix A).permanent ∧
    (modulusBlockPermMatrix A).permanent ≤ A.permanent.re ∧
    ((∀ i : Fin (m * k), A i i ≠ 0) →
      (A.permanent.re = (blockPermanentMatrix A).permanent.re ↔ IsBlockDiagonal A) ∧
      (A.permanent.re = (modulusBlockPermMatrix A).permanent ↔ IsBlockDiagonal A)) := by
  have hk2 : 2 ≤ k := by omega
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := extensionD_rank1_all_kge2_strong_modulus hGauss hAR hk2 hA hr1
  exact ⟨h1, h2, h3, h4, h5, h6, fun hnz => extensionD_rank1_equality_iff hGauss hAR hk2 hA hr1 hnz⟩

end ExtensionD

end

end Papers.marcus_ext_d_rank1
