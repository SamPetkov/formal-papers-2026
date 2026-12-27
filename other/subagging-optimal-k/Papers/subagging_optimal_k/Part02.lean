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

public import Papers.subagging_optimal_k.Part01

/-!
# Underparameterized Optimal Subsample Sizes in Infinite-Ensemble M-Estimator Subagging (Part 2)

Part 2 of 14 of the Lean 4 formalization of Hexagon `2612.01042v1`.
-/

namespace Papers.subagging_optimal_k

@[expose] public section

noncomputable section
open Filter Topology BigOperators Matrix
namespace SolveAll.SubaggingOptimalSubsampleSize

lemma abs_expR_sub_one_sub_le (h : ℝ) : |expR h - 1 - h| ≤ h ^ 2 * expR |h| := by
  have hsplit := (summable_expTerm h).sum_add_tsum_nat_add 2
  have hsub : expR h - 1 - h = ∑' k : ℕ, expTerm h (k + 2) := by
    unfold expR
    rw [← hsplit]
    simp [Finset.sum_range_succ, expTerm]
    ring
  rw [hsub]
  have hsum_sh : Summable (fun k : ℕ => expTerm h (k + 2)) :=
    (summable_nat_add_iff 2).mpr (summable_expTerm h)
  have hsum_abs : Summable (fun k : ℕ => ‖expTerm h (k + 2)‖) :=
    (summable_nat_add_iff 2).mpr (summable_norm_expTerm h)
  have h1 : |∑' k : ℕ, expTerm h (k + 2)| ≤ ∑' k : ℕ, |expTerm h (k + 2)| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_abs
  have hsum_abs' : Summable (fun k : ℕ => |expTerm h (k + 2)|) := by
    simpa only [Real.norm_eq_abs] using hsum_abs
  have h2 : ∀ k : ℕ, |expTerm h (k + 2)| ≤ h ^ 2 * expTerm |h| k := by
    intro k
    unfold expTerm
    rw [abs_div, abs_pow, abs_of_pos (factorial_pos_real (k + 2)), pow_add, sq_abs]
    have hfac : (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : k ≤ k + 2)
    have hfk : (0 : ℝ) < (k.factorial : ℝ) := factorial_pos_real k
    have hinv : (((k + 2).factorial : ℝ))⁻¹ ≤ ((k.factorial : ℝ))⁻¹ := inv_anti₀ hfk hfac
    have hnn : 0 ≤ |h| ^ k * h ^ 2 := by positivity
    calc
      |h| ^ k * h ^ 2 / ((k + 2).factorial : ℝ)
          = |h| ^ k * h ^ 2 * (((k + 2).factorial : ℝ))⁻¹ := by ring
      _ ≤ |h| ^ k * h ^ 2 * ((k.factorial : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_left hinv hnn
      _ = h ^ 2 * (|h| ^ k / (k.factorial : ℝ)) := by ring
  have h3 : ∑' k : ℕ, |expTerm h (k + 2)| ≤ ∑' k : ℕ, (h ^ 2 * expTerm |h| k) :=
    hsum_abs'.tsum_le_tsum h2 ((summable_expTerm |h|).mul_left (h ^ 2))
  rw [tsum_mul_left] at h3
  exact le_trans h1 h3

lemma hasDerivAt_expR (x : ℝ) : HasDerivAt expR (expR x) x := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let B := expR x * expR 1
  have hB : 0 < B := mul_pos (expR_pos x) (expR_pos 1)
  let δ := min 1 (c / B)
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hc hB)
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  have hdist : |y - x| < δ := by simpa [Real.dist_eq] using hy
  have h1 : |y - x| ≤ 1 := le_of_lt (lt_of_lt_of_le hdist (min_le_left _ _))
  have h2 : |y - x| ≤ c / B := le_of_lt (lt_of_lt_of_le hdist (min_le_right _ _))
  have hexp_eq : expR y - expR x - (y - x) • expR x = expR x * (expR (y - x) - 1 - (y - x)) := by
    have hyx : y = x + (y - x) := by ring
    conv_lhs => rw [hyx, expR_add]
    simp only [smul_eq_mul]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hexp_eq, abs_mul, abs_of_pos (expR_pos x)]
  have hbound := abs_expR_sub_one_sub_le (y - x)
  have hmon : expR |y - x| ≤ expR 1 := monotone_expR h1
  calc
    expR x * |expR (y - x) - 1 - (y - x)|
        ≤ expR x * ((y - x) ^ 2 * expR |y - x|) :=
          mul_le_mul_of_nonneg_left hbound (le_of_lt (expR_pos x))
    _ ≤ expR x * ((y - x) ^ 2 * expR 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmon (sq_nonneg _))
            (le_of_lt (expR_pos x))
    _ = (B * |y - x|) * |y - x| := by
          dsimp [B]; rw [← sq_abs]; ring
    _ ≤ c * |y - x| := by
          have hBc : B * |y - x| ≤ c := by
            have := mul_le_mul_of_nonneg_left h2 (le_of_lt hB)
            rwa [mul_div_cancel₀ _ hB.ne'] at this
          exact mul_le_mul_of_nonneg_right hBc (abs_nonneg _)

lemma continuous_expR : Continuous expR :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_expR x).continuousAt

lemma expR_one_ge : (27 : ℝ) / 10 ≤ expR 1 := by
  have h := sum_range_expTerm_le_expR (x := 1) (by norm_num) 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, expTerm] at h
  norm_num [Nat.factorial] at h
  linarith

lemma expR_one_le : expR 1 ≤ 3 := by
  unfold expR
  have hsplit := (summable_expTerm 1).sum_add_tsum_nat_add 2
  rw [← hsplit]
  have hsum_sh : Summable (fun m : ℕ => expTerm 1 (m + 2)) :=
    (summable_nat_add_iff 2).mpr (summable_expTerm 1)
  have htail : ∑' m : ℕ, expTerm 1 (m + 2) ≤ ∑' m : ℕ, ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m) := by
    refine hsum_sh.tsum_le_tsum (fun m => ?_) (summable_geometric_two.mul_left _)
    have hb := expTerm_tail_le 1 2 (by norm_num) m
    have hnn : 0 ≤ expTerm 1 (2 + m) := expTerm_nonneg (by norm_num) _
    have he2 : |expTerm 1 2| = 1 / 2 := by
      unfold expTerm; norm_num [Nat.factorial]
    rw [abs_of_nonneg hnn, he2, add_comm] at hb
    exact hb
  rw [tsum_mul_left, tsum_geometric_two] at htail
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, expTerm] at htail ⊢
  norm_num [Nat.factorial] at htail ⊢
  linarith

/-! ### Rolle's Theorem and Mean Value Theorem -/

lemma deriv_eq_zero_of_isMaxOn_Ioo {f : ℝ → ℝ} {f' a b c : ℝ}
    (hc : c ∈ Set.Ioo a b) (hmax : IsMaxOn f (Set.Icc a b) c) (hd : HasDerivAt f f' c) :
    f' = 0 := by
  by_contra hne
  have hpos : 0 < |f'| / 2 := by positivity
  have hlo := (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hd)) hpos
  rw [Metric.eventually_nhds_iff] at hlo
  obtain ⟨δ, hδpos, hδ⟩ := hlo
  let r := min (δ / 2) (min ((c - a) / 2) ((b - c) / 2))
  have hrpos : 0 < r := lt_min (by linarith) (lt_min (by linarith [hc.1]) (by linarith [hc.2]))
  let y : ℝ := if 0 < f' then c + r else c - r
  have hyIcc : y ∈ Set.Icc a b := by
    have hra : r ≤ (c - a) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hrb : r ≤ (b - c) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    dsimp [y]; split_ifs <;> constructor <;> linarith [hc.1, hc.2]
  have hydist : dist y c < δ := by
    have hrd : r ≤ δ / 2 := min_le_left _ _
    rw [Real.dist_eq]; dsimp [y]
    split_ifs
    · rw [add_sub_cancel_left, abs_of_pos hrpos]; linarith
    · rw [sub_sub_cancel_left, abs_neg, abs_of_pos hrpos]; linarith
  have hb := hδ hydist
  simp only [Real.norm_eq_abs, smul_eq_mul] at hb
  have hfy : f y ≤ f c := hmax hyIcc
  have hmul : (y - c) * f' = r * |f'| := by
    dsimp [y]
    split_ifs with hfp
    · rw [add_sub_cancel_left, abs_of_pos hfp]
    · have hfn : f' < 0 := lt_of_le_of_ne (not_lt.mp hfp) hne
      rw [sub_sub_cancel_left, abs_of_neg hfn]; ring
  have habs : |y - c| = r := by
    dsimp [y]
    split_ifs
    · rw [add_sub_cancel_left, abs_of_pos hrpos]
    · rw [sub_sub_cancel_left, abs_neg, abs_of_pos hrpos]
  rw [hmul, habs] at hb
  have h1 := (abs_le.mp hb).1
  nlinarith [abs_pos.mpr hne]

lemma exists_deriv_eq_zero_of_eq {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Set.Icc a b)) (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (heq : f a = f b) : ∃ c ∈ Set.Ioo a b, f' c = 0 := by
  have hne : (Set.Icc a b).Nonempty := ⟨a, Set.left_mem_Icc.mpr (le_of_lt hab)⟩
  obtain ⟨cMax, hcMax_mem, hcMax⟩ := isCompact_Icc.exists_isMaxOn hne hc
  obtain ⟨cMin, hcMin_mem, hcMin⟩ := isCompact_Icc.exists_isMinOn hne hc
  by_cases hmaxIoo : cMax ∈ Set.Ioo a b
  · exact ⟨cMax, hmaxIoo, deriv_eq_zero_of_isMaxOn_Ioo hmaxIoo hcMax (hd cMax hmaxIoo)⟩
  · by_cases hminIoo : cMin ∈ Set.Ioo a b
    · have hnegMax : IsMaxOn (fun x => -f x) (Set.Icc a b) cMin := by
        intro x hx
        have hmin : f cMin ≤ f x := hcMin hx
        exact neg_le_neg hmin
      have hnegd : HasDerivAt (fun x => -f x) (-f' cMin) cMin := by
        simpa using hasDerivAt_const_mul' (-1 : ℝ) (hd cMin hminIoo)
      have h0 := deriv_eq_zero_of_isMaxOn_Ioo hminIoo hnegMax hnegd
      exact ⟨cMin, hminIoo, by linarith⟩
    · -- Both max and min occur at endpoints, so `f` is constant on `[a, b]`
      have hmax_val : f cMax = f a := by
        rcases eq_or_lt_of_le hcMax_mem.1 with rfl | hgt
        · rfl
        · rcases eq_or_lt_of_le hcMax_mem.2 with rfl | hlt
          · exact heq.symm
          · exact absurd ⟨hgt, hlt⟩ hmaxIoo
      have hmin_val : f cMin = f a := by
        rcases eq_or_lt_of_le hcMin_mem.1 with rfl | hgt
        · rfl
        · rcases eq_or_lt_of_le hcMin_mem.2 with rfl | hlt
          · exact heq.symm
          · exact absurd ⟨hgt, hlt⟩ hminIoo
      let m := (a + b) / 2
      have hmIoo : m ∈ Set.Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
      have hmMax : IsMaxOn f (Set.Icc a b) m := by
        intro x hx
        change f x ≤ f m
        have h1 : f x ≤ f cMax := hcMax hx
        have h2 : f cMin ≤ f m := hcMin ⟨le_of_lt hmIoo.1, le_of_lt hmIoo.2⟩
        linarith
      exact ⟨m, hmIoo, deriv_eq_zero_of_isMaxOn_Ioo hmIoo hmMax (hd m hmIoo)⟩

lemma exists_hasDerivAt_eq_slope {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Set.Icc a b)) (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) :
    ∃ c ∈ Set.Ioo a b, f' c * (b - a) = f b - f a := by
  let s := (f b - f a) / (b - a)
  let g : ℝ → ℝ := fun x => f x + (-s) * (x - a)
  have hgc : ContinuousOn g (Set.Icc a b) :=
    hc.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hgd : ∀ x ∈ Set.Ioo a b, HasDerivAt g (f' x + (-s)) x := by
    intro x hx
    have hlin : HasDerivAt (fun t : ℝ => (-s) * (t - a)) (-s) x := by
      have heq : (fun t : ℝ => (-s) * (t - a)) = (fun t : ℝ => s * a + (-s) * t) := by
        ext t; ring
      rw [heq]
      simpa using hasDerivAt_const_add' (s * a) (hasDerivAt_const_mul' (-s) (hasDerivAt_id x))
    exact hasDerivAt_add' (hd x hx) hlin
  have hgeq : g a = g b := by
    dsimp [g, s]
    have hba : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
    field_simp [hba]; ring
  obtain ⟨c, hcIoo, h0⟩ := exists_deriv_eq_zero_of_eq hab hgc hgd hgeq
  refine ⟨c, hcIoo, ?_⟩
  have hfc : f' c = s := by linarith
  rw [hfc]
  dsimp [s]
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hab))

lemma hasDerivAt_mul' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t * g t) (f' * g x + f x * g') x := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hfc : ContinuousAt f x := hf.continuousAt
  have hgc : ContinuousAt g x := hg.continuousAt
  have hlim_g : Tendsto (fun t => g t - g x) (𝓝 x) (𝓝 0) := by
    have h := hgc.tendsto.sub (tendsto_const_nhds (x := g x))
    simpa only [sub_self] using h
  let M : ℝ := |f x| + |g x| + |f'| + 1
  have hM : 0 < M := by positivity
  have hε : 0 < c / (3 * M) := by positivity
  have h1 := (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hf)) hε
  have h2 := (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hg)) hε
  have h3 : ∀ᶠ t in 𝓝 x, |g t - g x| ≤ min 1 (c / (3 * (|f'| + 1))) := by
    have hpos : 0 < min 1 (c / (3 * (|f'| + 1))) := lt_min zero_lt_one (by positivity)
    filter_upwards [Metric.tendsto_nhds.mp hlim_g _ hpos] with t ht
    simpa [Real.dist_eq] using le_of_lt ht
  filter_upwards [h1, h2, h3] with t ht1 ht2 ht3
  simp only [Real.norm_eq_abs, smul_eq_mul] at ht1 ht2 ⊢
  have hid : f t * g t - f x * g x - (t - x) * (f' * g x + f x * g')
      = (f t - f x - (t - x) * f') * g x
        + f x * (g t - g x - (t - x) * g')
        + (f t - f x - (t - x) * f') * (g t - g x)
        + (t - x) * f' * (g t - g x) := by ring
  rw [hid]
  have hg1 : |g t - g x| ≤ 1 := le_trans ht3 (min_le_left _ _)
  have hg2 : |g t - g x| ≤ c / (3 * (|f'| + 1)) := le_trans ht3 (min_le_right _ _)
  have hb1 : |(f t - f x - (t - x) * f') * g x| ≤ (c / (3 * M) * |g x|) * |t - x| := by
    rw [abs_mul]; nlinarith [abs_nonneg (g x)]
  have hb2 : |f x * (g t - g x - (t - x) * g')| ≤ (c / (3 * M) * |f x|) * |t - x| := by
    rw [abs_mul]; nlinarith [abs_nonneg (f x)]
  have hb3 : |(f t - f x - (t - x) * f') * (g t - g x)| ≤ (c / (3 * M) * 1) * |t - x| := by
    rw [abs_mul]
    have := mul_le_mul ht1 hg1 (abs_nonneg _) (by positivity)
    linarith
  have hb4 : |(t - x) * f' * (g t - g x)| ≤ (c / 3) * |t - x| := by
    rw [abs_mul, abs_mul]
    have h4 : |f'| * |g t - g x| ≤ c / 3 := by
      have hle : |f'| * |g t - g x| ≤ (|f'| + 1) * (c / (3 * (|f'| + 1))) := by
        calc
          |f'| * |g t - g x| ≤ |f'| * (c / (3 * (|f'| + 1))) :=
            mul_le_mul_of_nonneg_left hg2 (abs_nonneg _)
          _ ≤ (|f'| + 1) * (c / (3 * (|f'| + 1))) := by gcongr; linarith
      have hsimp : (|f'| + 1) * (c / (3 * (|f'| + 1))) = c / 3 := by
        field_simp [show (|f'| + 1 : ℝ) ≠ 0 by positivity]
      linarith
    have := mul_le_mul_of_nonneg_left h4 (abs_nonneg (t - x))
    linarith
  have hsum123 : c / (3 * M) * |g x| + c / (3 * M) * |f x| + c / (3 * M) * 1 ≤ c / 3 := by
    have hle : |g x| + |f x| + 1 ≤ M := by dsimp [M]; linarith [abs_nonneg f']
    have : c / (3 * M) * (|g x| + |f x| + 1) ≤ c / (3 * M) * M := by gcongr
    have hsimp : c / (3 * M) * M = c / 3 := by field_simp [hM.ne']
    linarith
  have htri := abs_add_le
    ((f t - f x - (t - x) * f') * g x + f x * (g t - g x - (t - x) * g')
      + (f t - f x - (t - x) * f') * (g t - g x))
    ((t - x) * f' * (g t - g x))
  have htri2 := abs_add_le
    ((f t - f x - (t - x) * f') * g x + f x * (g t - g x - (t - x) * g'))
    ((f t - f x - (t - x) * f') * (g t - g x))
  have htri3 := abs_add_le
    ((f t - f x - (t - x) * f') * g x)
    (f x * (g t - g x - (t - x) * g'))
  nlinarith [abs_nonneg (t - x)]

/-! ### Uniform Midpoint Riemann Integral on `[a, b]` -/

/-- Uniform midpoint Riemann sum on `[a, b]` with `N` subintervals. -/
def unifSum (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) : ℝ :=
  ((b - a) / (N : ℝ)) * ∑ j : Fin N, f (a + (((j : ℝ) + 1 / 2) / (N : ℝ)) * (b - a))

/-- Riemann integral on `[a, b]` (`a ≤ b`) as the limit of uniform midpoint Riemann sums. -/
def rInt (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  limUnder atTop (unifSum f a b)

lemma unifSum_refinement_diff {f : ℝ → ℝ} {a b ε δ : ℝ} (hab : a ≤ b) (_hε : 0 ≤ ε) (_hδ : 0 < δ)
    (huc : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |x - y| ≤ δ → |f x - f y| ≤ ε)
    {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (hMδ : (b - a) / (M : ℝ) ≤ δ) :
    |unifSum f a b M - unifSum f a b (M * N)| ≤ ε * (b - a) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hMNpos : (0 : ℝ) < ((M * N : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hM hN
  -- Group `Fin (M * N)` into `M` blocks of size `N` via `finProdFinEquiv`
  have hsumMN :
      ∑ k : Fin (M * N), f (a + (((k : ℝ) + 1 / 2) / ((M * N : ℕ) : ℝ)) * (b - a)) =
      ∑ j : Fin M, ∑ r : Fin N,
        f (a + ((((j.val * N + r.val : ℕ) : ℝ) + 1 / 2) / ((M * N : ℕ) : ℝ)) * (b - a)) := by
    rw [← Fintype.sum_prod_type']
    let e : Fin M × Fin N ≃ Fin (M * N) :=
      { toFun := fun p => ⟨p.1.val * N + p.2.val, by
            have h1 : (p.1.val + 1) * N ≤ M * N := Nat.mul_le_mul_right N p.1.isLt
            have h2 := p.2.isLt; nlinarith⟩
        invFun :=
          fun k => (⟨k.val / N, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (mul_comm M N))⟩,
                            ⟨k.val % N, Nat.mod_lt k.val hN⟩)
        left_inv := fun ⟨j, r⟩ => Prod.ext
          (Fin.ext (by
            dsimp
            rw [mul_comm j.val N, Nat.mul_add_div hN, Nat.div_eq_of_lt r.isLt, add_zero]))
          (Fin.ext (by
            dsimp
            rw [mul_comm j.val N, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]))
        right_inv := fun k => Fin.ext (by
          dsimp; rw [mul_comm]; exact Nat.div_add_mod k.val N) }
    exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
  have hsumM :
      unifSum f a b M =
      ((b - a) / ((M * N : ℕ) : ℝ)) *
        ∑ j : Fin M, ∑ _r : Fin N, f (a + (((j : ℝ) + 1 / 2) / (M : ℝ)) * (b - a)) := by
    unfold unifSum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, Nat.cast_mul]
    have h1 : (b - a) / (M : ℝ) = ((b - a) / ((M : ℝ) * (N : ℝ))) * (N : ℝ) := by
      field_simp [hMpos.ne', hNpos.ne']
    rw [h1, mul_assoc]
  have hdiff_eq :
      unifSum f a b M - unifSum f a b (M * N) =
      ((b - a) / ((M * N : ℕ) : ℝ)) *
        ∑ j : Fin M, ∑ r : Fin N,
          (f (a + (((j : ℝ) + 1 / 2) / (M : ℝ)) * (b - a))
            - f (a + ((((j.val * N + r.val : ℕ) : ℝ) + 1 / 2) / ((M * N : ℕ) : ℝ)) * (b - a))) := by
    rw [hsumM]
    unfold unifSum
    rw [hsumMN, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib]
  rw [hdiff_eq, abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) (le_of_lt hMNpos))]
  have hinner :
      |∑ j : Fin M, ∑ r : Fin N,
        (f (a + (((j : ℝ) + 1 / 2) / (M : ℝ)) * (b - a))
          - f (a + ((((j.val * N + r.val : ℕ) : ℝ) + 1 / 2) / ((M * N : ℕ) : ℝ)) * (b - a)))|
      ≤ ((M * N : ℕ) : ℝ) * ε := by
    calc
      |∑ j : Fin M, ∑ r : Fin N,
          (f (a + (((j : ℝ) + 1 / 2) / (M : ℝ)) * (b - a))
            - f (a + ((((j.val * N + r.val : ℕ) : ℝ) + 1 / 2) / ((M * N : ℕ) : ℝ)) * (b - a)))|
          ≤ ∑ j : Fin M, |∑ r : Fin N,
              (f (a + (((j : ℝ) + 1 / 2) / (M : ℝ)) * (b - a))
                - f (a +
                  ((((j.val * N + r.val : ℕ) : ℝ) + 1 / 2) / ((M * N : ℕ) : ℝ)) * (b - a)))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin M, ∑ r : Fin N,
            |f (a + (((j : ℝ) + 1 / 2) / (M : ℝ)) * (b - a))
              - f (a + ((((j.val * N + r.val : ℕ) : ℝ) + 1 / 2) / ((M * N : ℕ) : ℝ)) * (b - a))| :=
            Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin M, ∑ _r : Fin N, ε := by
            refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun r _ => ?_
            have hj1 : (j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast j.isLt
            have hr1 : (r : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast r.isLt
            have hfrac1_lo : 0 ≤ (((j : ℝ) + 1 / 2) / (M : ℝ)) := by positivity
            have hfrac1_hi : (((j : ℝ) + 1 / 2) / (M : ℝ)) ≤ 1 := by
              rw [div_le_one hMpos]; linarith
            have hfrac2_lo : 0 ≤ ((((j.val * N + r.val : ℕ) : ℝ) + 1 / 2) / ((M * N : ℕ) : ℝ)) := by
              positivity
            have hfrac2_hi : ((((j.val * N + r.val : ℕ) : ℝ) + 1 / 2) / ((M * N : ℕ) : ℝ)) ≤ 1 := by
              rw [div_le_one hMNpos]
              have hlt : j.val * N + r.val + 1 ≤ M * N := by
                have h1 : (j.val + 1) * N ≤ M * N := Nat.mul_le_mul_right N j.isLt
                nlinarith [r.isLt]
              have hlt' : ((j.val * N + r.val : ℕ) : ℝ) + 1 ≤ ((M * N : ℕ) : ℝ) := by
                exact_mod_cast hlt
              linarith
            have hxIcc : a + (((j : ℝ) + 1 / 2) / (M : ℝ)) * (b - a) ∈ Set.Icc a b :=
              ⟨by nlinarith, by nlinarith⟩
            have hyIcc : a + ((((j.val * N + r.val : ℕ) : ℝ) + 1 / 2) / ((M * N : ℕ) : ℝ)) * (b - a)
                ∈ Set.Icc a b :=
              ⟨by nlinarith, by nlinarith⟩
            refine huc _ hxIcc _ hyIcc ?_
            have hsub :
                (a + (((j : ℝ) + 1 / 2) / (M : ℝ)) * (b - a))
                - (a + ((((j.val * N + r.val : ℕ) : ℝ) + 1 / 2) / ((M * N : ℕ) : ℝ)) * (b - a))
                = (((N : ℝ) / 2 - ((r : ℝ) + 1 / 2)) / ((M * N : ℕ) : ℝ)) * (b - a) := by
              push_cast; field_simp [hMpos.ne', hNpos.ne']; ring
            rw [hsub, abs_mul, abs_of_nonneg (sub_nonneg.mpr hab), abs_div,
              abs_of_pos hMNpos]
            have hnum : |(N : ℝ) / 2 - ((r : ℝ) + 1 / 2)| ≤ (N : ℝ) := by
              rw [abs_le]; constructor <;> linarith [show (0 : ℝ) ≤ (r : ℝ) by positivity]
            have hba0 : 0 ≤ b - a := sub_nonneg.mpr hab
            calc
              |(N : ℝ) / 2 - ((r : ℝ) + 1 / 2)| / ((M * N : ℕ) : ℝ) * (b - a)
                  ≤ (N : ℝ) / ((M * N : ℕ) : ℝ) * (b - a) :=
                    mul_le_mul_of_nonneg_right
                      (div_le_div_of_nonneg_right hnum (le_of_lt hMNpos)) hba0
              _ = (b - a) / (M : ℝ) := by
                    push_cast; field_simp [hMpos.ne', hNpos.ne']
              _ ≤ δ := hMδ
      _ = ((M * N : ℕ) : ℝ) * ε := by simp [Nat.cast_mul, mul_assoc]
  have hba0 : 0 ≤ b - a := sub_nonneg.mpr hab
  calc
    (b - a) / ((M * N : ℕ) : ℝ) * |∑ j : Fin M, ∑ r : Fin N, _|
        ≤ (b - a) / ((M * N : ℕ) : ℝ) * (((M * N : ℕ) : ℝ) * ε) :=
          mul_le_mul_of_nonneg_left hinner (div_nonneg hba0 (le_of_lt hMNpos))
    _ = ε * (b - a) := by field_simp [hMNpos.ne']

lemma tendsto_unifSum_rInt {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Set.Icc a b)) :
    Tendsto (unifSum f a b) atTop (𝓝 (rInt a b f)) := by
  have hcauchy : CauchySeq (unifSum f a b) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    by_cases heq : a = b
    · refine ⟨1, fun m _ n _ => ?_⟩
      simp [unifSum, heq, hε]
    · have hab' : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab heq)
      have huc := Metric.uniformContinuousOn_iff.mp
        (isCompact_Icc.uniformContinuousOn_of_continuous hc)
      obtain ⟨δ, hδpos, hδ⟩ := huc (ε / (3 * (b - a))) (by positivity)
      let N₀ := Nat.ceil ((b - a) / (δ / 2)) + 1
      refine ⟨N₀, fun m hm n hn => ?_⟩
      have hmpos : 0 < m := by omega
      have hnpos : 0 < n := by omega
      have huc' : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
          |x - y| ≤ δ / 2 → |f x - f y| ≤ ε / (3 * (b - a)) := by
        intro x hx y hy hxy
        exact le_of_lt (by simpa [Real.dist_eq] using hδ x hx y hy (by rw [Real.dist_eq]; linarith))
      have hmδ : (b - a) / (m : ℝ) ≤ δ / 2 := by
        have h1 : (b - a) / (δ / 2) ≤ (m : ℝ) := by
          have := Nat.le_ceil ((b - a) / (δ / 2))
          have hm' : (N₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          dsimp [N₀] at hm'; push_cast at hm'; linarith
        rw [div_le_iff₀ (Nat.cast_pos.mpr hmpos)]
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < δ / 2)).mp h1
        linarith
      have hnδ : (b - a) / (n : ℝ) ≤ δ / 2 := by
        have h1 : (b - a) / (δ / 2) ≤ (n : ℝ) := by
          have := Nat.le_ceil ((b - a) / (δ / 2))
          have hn' : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          dsimp [N₀] at hn'; push_cast at hn'; linarith
        rw [div_le_iff₀ (Nat.cast_pos.mpr hnpos)]
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < δ / 2)).mp h1
        linarith
      have hd1 := unifSum_refinement_diff hab (by positivity) (by positivity) huc' hmpos hnpos hmδ
      have hd2 := unifSum_refinement_diff hab (by positivity) (by positivity) huc' hnpos hmpos hnδ
      rw [mul_comm n m] at hd2
      rw [Real.dist_eq]
      have htri : |unifSum f a b m - unifSum f a b n|
          ≤ |unifSum f a b m - unifSum f a b (m * n)|
            + |unifSum f a b n - unifSum f a b (m * n)| := by
        have : unifSum f a b m - unifSum f a b n
            = (unifSum f a b m - unifSum f a b (m * n))
              - (unifSum f a b n - unifSum f a b (m * n)) := by ring
        rw [this]; exact abs_sub _ _
      have hsimp : ε / (3 * (b - a)) * (b - a) = ε / 3 := by
        field_simp [hab'.ne']
      linarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hlim : rInt a b f = L := hL.limUnder_eq
  rwa [hlim]

lemma rInt_eq_of_tendsto {f : ℝ → ℝ} {a b L : ℝ} (h : Tendsto (unifSum f a b) atTop (𝓝 L)) :
    rInt a b f = L :=
  h.limUnder_eq

lemma rInt_const (a b c : ℝ) : rInt a b (fun _ => c) = c * (b - a) := by
  refine rInt_eq_of_tendsto ?_
  have hev : ∀ᶠ N : ℕ in atTop, unifSum (fun _ => c) a b N = c * (b - a) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    unfold unifSum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hNpos]
  exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)

lemma rInt_self (a : ℝ) (f : ℝ → ℝ) : rInt a a f = 0 := by
  refine rInt_eq_of_tendsto ?_
  have : unifSum f a a = fun _ => 0 := by ext N; unfold unifSum; simp
  rw [this]; exact tendsto_const_nhds

lemma rInt_add {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    rInt a b (fun x => f x + g x) = rInt a b f + rInt a b g := by
  refine rInt_eq_of_tendsto ?_
  have h := (tendsto_unifSum_rInt hab hf).add (tendsto_unifSum_rInt hab hg)
  refine h.congr fun N => ?_
  unfold unifSum; rw [Finset.sum_add_distrib, mul_add]

lemma rInt_sub {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    rInt a b (fun x => f x - g x) = rInt a b f - rInt a b g := by
  refine rInt_eq_of_tendsto ?_
  have h := (tendsto_unifSum_rInt hab hf).sub (tendsto_unifSum_rInt hab hg)
  refine h.congr fun N => ?_
  unfold unifSum; rw [Finset.sum_sub_distrib, mul_sub]

lemma rInt_const_mul {f : ℝ → ℝ} {a b : ℝ} (c : ℝ) (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    rInt a b (fun x => c * f x) = c * rInt a b f := by
  refine rInt_eq_of_tendsto ?_
  have h := (tendsto_unifSum_rInt hab hf).const_mul c
  refine h.congr fun N => ?_
  unfold unifSum; rw [← Finset.mul_sum]; ring

lemma rInt_mono {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hle : ∀ x ∈ Set.Icc a b, f x ≤ g x) :
    rInt a b f ≤ rInt a b g := by
  refine le_of_tendsto_of_tendsto (tendsto_unifSum_rInt hab hf) (tendsto_unifSum_rInt hab hg) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  unfold unifSum
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hle _ ?_)
    (div_nonneg (sub_nonneg.mpr hab) (le_of_lt hNpos))
  have hj1 : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast j.isLt
  have hlo : 0 ≤ (((j : ℝ) + 1 / 2) / (N : ℝ)) := by positivity
  have hhi : (((j : ℝ) + 1 / 2) / (N : ℝ)) ≤ 1 := by rw [div_le_one hNpos]; linarith
  exact ⟨by nlinarith, by nlinarith⟩

lemma abs_rInt_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    |rInt a b f| ≤ rInt a b (fun x => |f x|) := by
  have habs : ContinuousOn (fun x => |f x|) (Set.Icc a b) := continuous_abs.comp_continuousOn hf
  rw [abs_le]
  constructor
  · have h := rInt_mono (f := fun x => (-1 : ℝ) * f x) hab
      (continuousOn_const (c := (-1 : ℝ)).mul hf) habs (fun x _ => by
      have : (-1 : ℝ) * f x = -f x := neg_one_mul (f x)
      rw [this]; exact neg_le_abs (f x))
    rw [rInt_const_mul (-1) hab hf] at h
    linarith
  · exact rInt_mono hab hf habs (fun x _ => le_abs_self (f x))

lemma rInt_neg_arg {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    rInt (-b) (-a) (fun x => f (-x)) = rInt a b f := by
  refine rInt_eq_of_tendsto ?_
  refine (tendsto_unifSum_rInt hab hf).congr fun N => ?_
  unfold unifSum
  have hlen : -a - -b = b - a := by ring
  rw [hlen]
  congr 1
  let revEquiv : Fin N ≃ Fin N :=
    { toFun := fun j => ⟨N - 1 - j.val, by omega⟩
      invFun := fun j => ⟨N - 1 - j.val, by omega⟩
      left_inv := fun j => Fin.ext (by dsimp; omega)
      right_inv := fun j => Fin.ext (by dsimp; omega) }
  refine Fintype.sum_equiv revEquiv _ _ fun j => ?_
  congr 1
  have hN : ((N - 1 - j.val : ℕ) : ℝ) = (N : ℝ) - 1 - (j : ℝ) := by
    have hj : j.val + 1 ≤ N := j.isLt
    have h1 : (N - 1 - j.val) + j.val + 1 = N := by omega
    have h2 : ((N - 1 - j.val : ℕ) : ℝ) + (j : ℝ) + 1 = (N : ℝ) := by exact_mod_cast h1
    linarith
  by_cases hN0 : N = 0
  · subst hN0; exact Fin.elim0 j
  · have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    change a + (((j : ℝ) + 1 / 2) / (N : ℝ)) * (b - a) =
      -(-b + ((((N - 1 - j.val : ℕ) : ℝ) + 1 / 2) / (N : ℝ)) * (b - a))
    rw [hN]
    field_simp [hNpos]; ring

lemma rInt_add_const {f : ℝ → ℝ} {a b : ℝ} (c : ℝ) (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc (a + c) (b + c))) :
    rInt a b (fun x => f (x + c)) = rInt (a + c) (b + c) f := by
  refine rInt_eq_of_tendsto ?_
  refine (tendsto_unifSum_rInt (by linarith) hf).congr fun N => ?_
  unfold unifSum
  have hlen : (b + c) - (a + c) = b - a := by ring
  rw [hlen]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1; ring

lemma rInt_mul_const {f : ℝ → ℝ} {a b s : ℝ} (hab : a ≤ b) (hs : 0 < s)
    (hf : ContinuousOn f (Set.Icc (s * a) (s * b))) :
    s * rInt a b (fun x => f (s * x)) = rInt (s * a) (s * b) f := by
  have h := tendsto_unifSum_rInt (by nlinarith : s * a ≤ s * b) hf
  have h2 : Tendsto (fun N => s * unifSum (fun x => f (s * x)) a b N) atTop
      (𝓝 (s * rInt a b (fun x => f (s * x)))) := by
    have hfc : ContinuousOn (fun x => f (s * x)) (Set.Icc a b) := by
      refine hf.comp (continuousOn_const.mul continuousOn_id) fun x hx => ?_
      exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
    exact (tendsto_unifSum_rInt hab hfc).const_mul s
  have heq : ∀ N : ℕ, s * unifSum (fun x => f (s * x)) a b N = unifSum f (s * a) (s * b) N := by
    intro N
    unfold unifSum
    have hlen : s * b - s * a = s * (b - a) := by ring
    rw [hlen, mul_div_assoc, ← mul_assoc]
    have hsum : ∑ j : Fin N, f (s * (a + (((j : ℝ) + 1 / 2) / (N : ℝ)) * (b - a))) =
        ∑ j : Fin N, f (s * a + (((j : ℝ) + 1 / 2) / (N : ℝ)) * (s * (b - a))) :=
      Finset.sum_congr rfl fun j _ => by congr 1; ring
    rw [hsum]
  exact tendsto_nhds_unique h2 (h.congr fun N => (heq N).symm)

/-- Fundamental Theorem of Calculus for `rInt`: `rInt a b f' = f b - f a`. -/
lemma rInt_eq_sub_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfc : ContinuousOn f (Set.Icc a b))
    (hf'c : ContinuousOn f' (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) :
    rInt a b f' = f b - f a := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · rw [rInt_self, sub_self]
  · refine rInt_eq_of_tendsto ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hba : 0 < b - a := sub_pos.mpr hab'
    have huc := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hf'c)
    obtain ⟨δ, hδpos, hδ⟩ := huc (ε / (2 * (b - a))) (by positivity)
    let N₀ := Nat.ceil ((b - a) / (δ / 2)) + 1
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep_le : (b - a) / (N : ℝ) ≤ δ / 2 := by
      have h1 : (b - a) / (δ / 2) ≤ (N : ℝ) := by
        have := Nat.le_ceil ((b - a) / (δ / 2))
        have hN' : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        dsimp [N₀] at hN'; push_cast at hN'; linarith
      rw [div_le_iff₀ hNpos]
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < δ / 2)).mp h1
      linarith
    let xPt : ℕ → ℝ := fun k => a + ((k : ℝ) / (N : ℝ)) * (b - a)
    have htel : f b - f a = ∑ j ∈ Finset.range N, (f (xPt (j + 1)) - f (xPt j)) := by
      have h := Finset.sum_range_sub (fun k => f (xPt k)) N
      have hx0 : xPt 0 = a := by simp [xPt]
      have hxN : xPt N = b := by
        simp [xPt, div_self hNpos.ne']
      rw [h, hx0, hxN]
    have hsum_fin : ∑ j ∈ Finset.range N, (f (xPt (j + 1)) - f (xPt j))
        = ∑ j : Fin N, (f (xPt (j.val + 1)) - f (xPt j.val)) :=
      (Fin.sum_univ_eq_sum_range (fun j => f (xPt (j + 1)) - f (xPt j)) N).symm
    have hmvt : ∀ j : Fin N,
        |(f (xPt (j.val + 1)) - f (xPt j.val))
          - ((b - a) / (N : ℝ)) * f' (a + (((j : ℝ) + 1 / 2) / (N : ℝ)) * (b - a))|
        ≤ ((b - a) / (N : ℝ)) * (ε / (2 * (b - a))) := by
      intro j
      have hxlt : xPt j.val < xPt (j.val + 1) := by
        dsimp [xPt]
        have : ((j.val : ℝ) / (N : ℝ)) < (((j.val + 1 : ℕ) : ℝ) / (N : ℝ)) := by
          apply div_lt_div_of_pos_right _ hNpos; push_cast; linarith
        nlinarith
      have hsubIcc : Set.Icc (xPt j.val) (xPt (j.val + 1)) ⊆ Set.Icc a b := by
        intro t ht
        have hlo : a ≤ xPt j.val := by
          dsimp [xPt]
          exact le_add_of_nonneg_right (mul_nonneg (by positivity) (le_of_lt hba))
        have hhi : xPt (j.val + 1) ≤ b := by
          dsimp [xPt]
          have hj1 : ((j.val + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast j.isLt
          have hq : (((j.val + 1 : ℕ) : ℝ) / (N : ℝ)) ≤ 1 := (div_le_one hNpos).mpr hj1
          have hm : (((j.val + 1 : ℕ) : ℝ) / (N : ℝ)) * (b - a) ≤ 1 * (b - a) :=
            mul_le_mul_of_nonneg_right hq (le_of_lt hba)
          linarith
        exact ⟨le_trans hlo ht.1, le_trans ht.2 hhi⟩
      have hsubIoo : Set.Ioo (xPt j.val) (xPt (j.val + 1)) ⊆ Set.Ioo a b := by
        intro t ht
        have hlo : a ≤ xPt j.val := by
          dsimp [xPt]
          exact le_add_of_nonneg_right (mul_nonneg (by positivity) (le_of_lt hba))
        have hhi : xPt (j.val + 1) ≤ b := by
          dsimp [xPt]
          have hj1 : ((j.val + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast j.isLt
          have hq : (((j.val + 1 : ℕ) : ℝ) / (N : ℝ)) ≤ 1 := (div_le_one hNpos).mpr hj1
          have hm : (((j.val + 1 : ℕ) : ℝ) / (N : ℝ)) * (b - a) ≤ 1 * (b - a) :=
            mul_le_mul_of_nonneg_right hq (le_of_lt hba)
          linarith
        exact ⟨lt_of_le_of_lt hlo ht.1, lt_of_lt_of_le ht.2 hhi⟩
      obtain ⟨c, hcIoo, hceq⟩ := exists_hasDerivAt_eq_slope hxlt (hfc.mono hsubIcc)
        (fun t ht => hd t (hsubIoo ht))
      have hlen : xPt (j.val + 1) - xPt j.val = (b - a) / (N : ℝ) := by
        dsimp [xPt]; push_cast; field_simp [hNpos.ne']; ring
      rw [hlen] at hceq
      have hmid_mem : a +
        (((j : ℝ) + 1 / 2) / (N : ℝ)) * (b - a) ∈ Set.Icc (xPt j.val) (xPt (j.val + 1)) := by
        dsimp [xPt]; push_cast
        have h1 : (j : ℝ) / (N : ℝ) ≤ ((j : ℝ) + 1 / 2) / (N : ℝ) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hNpos); linarith
        have h2 : ((j : ℝ) + 1 / 2) / (N : ℝ) ≤ ((j : ℝ) + 1) / (N : ℝ) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hNpos); linarith
        exact ⟨by nlinarith, by nlinarith⟩
      have hcdist : dist c (a + (((j : ℝ) + 1 / 2) / (N : ℝ)) * (b - a)) < δ := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hcIoo.1, hcIoo.2, hmid_mem.1, hmid_mem.2, hlen, hstep_le]
      have hfc_mem : c ∈ Set.Icc a b := hsubIcc ⟨le_of_lt hcIoo.1, le_of_lt hcIoo.2⟩
      have hf'diff := hδ c hfc_mem _ (hsubIcc hmid_mem) hcdist
      rw [Real.dist_eq] at hf'diff
      rw [← hceq]
      have hfac : f' c * ((b - a) / (N : ℝ))
          - (b - a) / (N : ℝ) * f' (a + (((j : ℝ) + 1 / 2) / (N : ℝ)) * (b - a))
          = ((b - a) / (N : ℝ)) * (f' c - f' (a + (((j : ℝ) + 1 / 2) / (N : ℝ)) * (b - a))) := by
        ring
      rw [hfac, abs_mul, abs_of_pos (div_pos hba hNpos)]
      exact mul_le_mul_of_nonneg_left (le_of_lt hf'diff) (le_of_lt (div_pos hba hNpos))
    rw [Real.dist_eq, abs_sub_comm, htel, hsum_fin]
    unfold unifSum
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc
      |∑ j : Fin N, (f (xPt (j.val + 1)) - f (xPt j.val)
          - (b - a) / (N : ℝ) * f' (a + (((j : ℝ) + 1 / 2) / (N : ℝ)) * (b - a)))|
          ≤ ∑ j : Fin N, |f (xPt (j.val + 1)) - f (xPt j.val)
              - (b - a) / (N : ℝ) * f' (a + (((j : ℝ) + 1 / 2) / (N : ℝ)) * (b - a))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin N, ((b - a) / (N : ℝ)) * (ε / (2 * (b - a))) :=
            Finset.sum_le_sum fun j _ => hmvt j
      _ = ε / 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hNpos.ne', hba.ne']
      _ < ε := by linarith

/-- Perturbation bound for `unifSum` when endpoints shift slightly inside `[a, b]`. -/
lemma unifSum_endpt_pert {f : ℝ → ℝ} {a b a₁ b₁ a₂ b₂ Mf η δ : ℝ}
    (ha₁ : a ≤ a₁) (hb₁ : b₁ ≤ b) (hab₁ : a₁ ≤ b₁)
    (ha₂ : a ≤ a₂) (hb₂ : b₂ ≤ b) (hab₂ : a₂ ≤ b₂)
    (hMf : ∀ x ∈ Set.Icc a b, |f x| ≤ Mf)
    (huc : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |x - y| < δ → |f x - f y| ≤ η)
    (hdist : |a₁ - a₂| + |b₁ - b₂| < δ)
    {k : ℕ} (hk : 0 < k) :
    |unifSum f a₁ b₁ k - unifSum f a₂ b₂ k|
      ≤ (|b₁ - b₂| + |a₁ - a₂|) * Mf + (b₂ - a₂) * η := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  unfold unifSum
  have h1 : (b₁ - a₁) / (k : ℝ) * (∑ j : Fin k, f (a₁ + (((j : ℝ) + 1 / 2) / (k : ℝ)) * (b₁ - a₁)))
      - (b₂ - a₂) / (k : ℝ) * (∑ j : Fin k, f (a₂ + (((j : ℝ) + 1 / 2) / (k : ℝ)) * (b₂ - a₂)))
      = (((b₁ - a₁) - (b₂ - a₂)) / (k : ℝ)) *
          (∑ j : Fin k, f (a₁ + (((j : ℝ) + 1 / 2) / (k : ℝ)) * (b₁ - a₁)))
        + ((b₂ - a₂) / (k : ℝ)) *
          (∑ j : Fin k,
            (f (a₁ + (((j : ℝ) + 1 / 2) / (k : ℝ)) * (b₁ - a₁))
              - f (a₂ + (((j : ℝ) + 1 / 2) / (k : ℝ)) * (b₂ - a₂)))) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [h1]
  have hlen_diff : |(b₁ - a₁) - (b₂ - a₂)| ≤ |b₁ - b₂| + |a₁ - a₂| := by
    have : (b₁ - a₁) - (b₂ - a₂) = (b₁ - b₂) - (a₁ - a₂) := by ring
    rw [this]; exact abs_sub _ _
  have hA : |(((b₁ - a₁) - (b₂ - a₂)) / (k : ℝ)) *
        (∑ j : Fin k, f (a₁ + (((j : ℝ) + 1 / 2) / (k : ℝ)) * (b₁ - a₁)))|
      ≤ (|b₁ - b₂| + |a₁ - a₂|) * Mf := by
    rw [abs_mul, abs_div, abs_of_pos hkpos]
    have hsum : |∑ j : Fin k, f (a₁ + (((j : ℝ) + 1 / 2) / (k : ℝ)) * (b₁ - a₁))| ≤ (k : ℝ) * Mf :=
      by
      calc
        |∑ j : Fin k, f (a₁ + (((j : ℝ) + 1 / 2) / (k : ℝ)) * (b₁ - a₁))|
            ≤ ∑ j : Fin k, |f (a₁ + (((j : ℝ) + 1 / 2) / (k : ℝ)) * (b₁ - a₁))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin k, Mf := Finset.sum_le_sum fun j _ => by
              have hlo : 0 ≤ ((j : ℝ) + 1 / 2) / (k : ℝ) := by positivity
              have hj1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast j.isLt
              have hhi : ((j : ℝ) + 1 / 2) / (k : ℝ) ≤ 1 := by rw [div_le_one hkpos]; linarith
              have hge : a ≤ a₁ + (((j : ℝ) + 1 / 2) / (k : ℝ)) * (b₁ - a₁) :=
                le_trans ha₁ (le_add_of_nonneg_right (mul_nonneg hlo (sub_nonneg.mpr hab₁)))
              have hle : a₁ + (((j : ℝ) + 1 / 2) / (k : ℝ)) * (b₁ - a₁) ≤ b := by
                have := mul_le_mul_of_nonneg_right hhi (sub_nonneg.mpr hab₁); linarith
              exact hMf _ ⟨hge, hle⟩
        _ = (k : ℝ) * Mf := by simp
    calc
      |(b₁ - a₁) - (b₂ - a₂)| / (k : ℝ) * |∑ j : Fin k, _|
          ≤ (|b₁ - b₂| + |a₁ - a₂|) / (k : ℝ) * ((k : ℝ) * Mf) :=
            mul_le_mul (div_le_div_of_nonneg_right hlen_diff (le_of_lt hkpos)) hsum
              (abs_nonneg _) (by positivity)
      _ = (|b₁ - b₂| + |a₁ - a₂|) * Mf := by field_simp [hkpos.ne']
  have hB : |((b₂ - a₂) / (k : ℝ)) *
        (∑ j : Fin k,
          (f (a₁ + (((j : ℝ) + 1 / 2) / (k : ℝ)) * (b₁ - a₁))
            - f (a₂ + (((j : ℝ) + 1 / 2) / (k : ℝ)) * (b₂ - a₂))))|
      ≤ (b₂ - a₂) * η := by
    rw [abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab₂) (le_of_lt hkpos))]
    have hsum : |∑ j : Fin k,
          (f (a₁ + (((j : ℝ) + 1 / 2) / (k : ℝ)) * (b₁ - a₁))
            - f (a₂ + (((j : ℝ) + 1 / 2) / (k : ℝ)) * (b₂ - a₂)))| ≤ (k : ℝ) * η := by
      calc
        |∑ j : Fin k, _| ≤ ∑ j : Fin k, |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin k, η := Finset.sum_le_sum fun j _ => by
              have hlo : 0 ≤ ((j : ℝ) + 1 / 2) / (k : ℝ) := by positivity
              have hj1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast j.isLt
              have hhi : ((j : ℝ) + 1 / 2) / (k : ℝ) ≤ 1 := by rw [div_le_one hkpos]; linarith
              have hx1 : a₁ + (((j : ℝ) + 1 / 2) / (k : ℝ)) * (b₁ - a₁) ∈ Set.Icc a b :=
                ⟨le_trans ha₁ (le_add_of_nonneg_right (mul_nonneg hlo (sub_nonneg.mpr hab₁))),
                 by have := mul_le_mul_of_nonneg_right hhi (sub_nonneg.mpr hab₁); linarith⟩
              have hx2 : a₂ + (((j : ℝ) + 1 / 2) / (k : ℝ)) * (b₂ - a₂) ∈ Set.Icc a b :=
                ⟨le_trans ha₂ (le_add_of_nonneg_right (mul_nonneg hlo (sub_nonneg.mpr hab₂))),
                 by have := mul_le_mul_of_nonneg_right hhi (sub_nonneg.mpr hab₂); linarith⟩
              refine huc _ hx1 _ hx2 ?_
              let s := ((j : ℝ) + 1 / 2) / (k : ℝ)
              have hpt : (a₁ + s * (b₁ - a₁)) - (a₂ + s * (b₂ - a₂))
                  = (1 - s) * (a₁ - a₂) + s * (b₁ - b₂) := by ring
              rw [hpt]
              have hs1 : 0 ≤ 1 - s := by dsimp [s]; linarith
              have h1' : |(1 - s) * (a₁ - a₂)| ≤ |a₁ - a₂| := by
                rw [abs_mul, abs_of_nonneg hs1]
                exact mul_le_of_le_one_left (abs_nonneg _) (by dsimp [s]; linarith)
              have h2' : |s * (b₁ - b₂)| ≤ |b₁ - b₂| := by
                rw [abs_mul, abs_of_nonneg hlo]
                exact mul_le_of_le_one_left (abs_nonneg _) hhi
              exact lt_of_le_of_lt (le_trans (abs_add_le _ _) (add_le_add h1' h2')) hdist
        _ = (k : ℝ) * η := by simp
    calc
      (b₂ - a₂) / (k : ℝ) * |∑ j : Fin k, _|
          ≤ (b₂ - a₂) / (k : ℝ) * ((k : ℝ) * η) :=
            mul_le_mul_of_nonneg_left hsum (div_nonneg (sub_nonneg.mpr hab₂) (le_of_lt hkpos))
      _ = (b₂ - a₂) * η := by field_simp [hkpos.ne']
  exact le_trans (abs_add_le _ _) (add_le_add hA hB)

/-- Interval additivity of `rInt` on `[a, b]` split at `c ∈ [a, b]`. -/
lemma rInt_add_adjacent {f : ℝ → ℝ} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    rInt a c f + rInt c b f = rInt a b f := by
  rcases eq_or_lt_of_le hac with rfl | hac'
  · rw [rInt_self, zero_add]
  rcases eq_or_lt_of_le hcb with rfl | hcb'
  · rw [rInt_self, add_zero]
  have hab : a ≤ b := le_trans hac hcb
  have hba : 0 < b - a := by linarith
  have hca : 0 < c - a := by linarith
  have hbc : 0 < b - c := by linarith
  have hf_ac : ContinuousOn f (Set.Icc a c) := hf.mono (Set.Icc_subset_Icc_right hcb)
  have hf_cb : ContinuousOn f (Set.Icc c b) := hf.mono (Set.Icc_subset_Icc_left hac)
  obtain ⟨xMax, _, hxMax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, Set.left_mem_Icc.mpr hab⟩
    (continuous_abs.comp_continuousOn hf)
  let Mf : ℝ := |f xMax| + 1
  have hMf : ∀ x ∈ Set.Icc a b, |f x| ≤ Mf := fun x hx => by
    have : |f x| ≤ |f xMax| := hxMax hx
    dsimp [Mf]; linarith
  have hMf_pos : 0 < Mf := by dsimp [Mf]; linarith [abs_nonneg (f xMax)]
  suffices ∀ ε : ℝ, 0 < ε → |rInt a c f + rInt c b f - rInt a b f| < ε by
    by_contra hne
    exact absurd (this _ (abs_pos.mpr (sub_ne_zero.mpr hne))) (lt_irrefl _)
  intro ε hε
  have huc := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf)
  obtain ⟨δ, hδpos, hδ⟩ := huc (ε / (12 * (b - a))) (by positivity)
  have huc' : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |x - y| < δ →
    |f x - f y| ≤ ε / (12 * (b - a)) := by
    intro x hx y hy hxy
    exact le_of_lt (by simpa [Real.dist_eq] using hδ x hx y hy (by rwa [Real.dist_eq]))
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp (tendsto_unifSum_rInt hab hf) (ε / 6) (by positivity)
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp (tendsto_unifSum_rInt hac hf_ac) (ε / 6) (by
    positivity)
  obtain ⟨N3, hN3⟩ := Metric.tendsto_atTop.mp (tendsto_unifSum_rInt hcb hf_cb) (ε / 6) (by
    positivity)
  let t : ℝ := (c - a) / (b - a)
  have ht0 : 0 < t := div_pos hca hba
  have ht1 : t < 1 := (div_lt_one hba).mpr (by linarith)
  let N : ℕ := max N1 (max (Nat.ceil ((max N2 1 : ℝ) / t) + 2)
    (max (Nat.ceil ((max N3 1 : ℝ) / (1 - t)) + 2)
      (Nat.ceil ((b - a) / min (δ / 2) (ε / (12 * Mf))) + 2)))
  have hN_ge1 : N1 ≤ N := le_max_left _ _
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 2 ≤ N := le_trans (by omega) (le_trans (le_max_left _ _) (le_max_right _ _))
    exact_mod_cast (by omega : 0 < N)
  let k : ℕ := Nat.floor ((N : ℝ) * t)
  have hk_le : (k : ℝ) ≤ (N : ℝ) * t := Nat.floor_le (by positivity)
  have hk_gt : (N : ℝ) * t - 1 < (k : ℝ) := by
    have := Nat.lt_floor_add_one ((N : ℝ) * t); linarith
  have hk_ge_N2 : max N2 1 ≤ k := by
    have h1 : Nat.ceil ((max N2 1 : ℝ) / t) + 2 ≤ N :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 := Nat.le_ceil ((max N2 1 : ℝ) / t)
    have h3 : (Nat.ceil ((max N2 1 : ℝ) / t) : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast h1
    have hprod := mul_le_mul_of_nonneg_right (show (max N2 1 : ℝ) / t + 1 ≤ (N : ℝ) by linarith)
      (le_of_lt ht0)
    rw [add_mul, div_mul_cancel₀ _ ht0.ne', one_mul] at hprod
    by_contra hlt; push Not at hlt
    have : (k : ℝ) + 1 ≤ (max N2 1 : ℝ) := by exact_mod_cast hlt
    linarith
  have hNk_ge_N3 : max N3 1 ≤ N - k := by
    have h1 : Nat.ceil ((max N3 1 : ℝ) / (1 - t)) + 2 ≤ N :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h2 := Nat.le_ceil ((max N3 1 : ℝ) / (1 - t))
    have h3 : (Nat.ceil ((max N3 1 : ℝ) / (1 - t)) : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast h1
    have h1mt : 0 < 1 - t := sub_pos.mpr ht1
    have hprod :=
      mul_le_mul_of_nonneg_right (show (max N3 1 : ℝ) / (1 - t) + 1 ≤ (N : ℝ) by linarith)
      (le_of_lt h1mt)
    rw [add_mul, div_mul_cancel₀ _ h1mt.ne', one_mul] at hprod
    have hk_le_N : k ≤ N := by
      have : (k : ℝ) ≤ (N : ℝ) := by
        have := mul_le_mul_of_nonneg_left (le_of_lt ht1) (le_of_lt hNpos)
        linarith
      exact_mod_cast this
    have hNk_cast : ((N - k : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := Nat.cast_sub hk_le_N
    by_contra hlt; push Not at hlt
    have : ((N - k : ℕ) : ℝ) + 1 ≤ (max N3 1 : ℝ) := by exact_mod_cast hlt
    linarith
  have hk_lt_N : k < N := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNkpos : (0 : ℝ) < ((N - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let cN : ℝ := a + ((k : ℝ) / (N : ℝ)) * (b - a)
  have hcN_le_c : cN ≤ c := by
    dsimp [cN]
    have h1 : (k : ℝ) / (N : ℝ) ≤ t := (div_le_iff₀ hNpos).mpr (by linarith)
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hba)
    have htval : t * (b - a) = c - a := div_mul_cancel₀ _ hba.ne'
    linarith
  have hcN_dist : c - cN ≤ (b - a) / (N : ℝ) := by
    dsimp [cN]
    have h1 : t - (k : ℝ) / (N : ℝ) ≤ 1 / (N : ℝ) := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hNpos]; linarith
    have htval : t * (b - a) = c - a := div_mul_cancel₀ _ hba.ne'
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hba)
    rw [sub_mul, htval, one_div_mul_eq_div] at h2
    linarith
  have hstep_small : (b - a) / (N : ℝ) < min (δ / 2) (ε / (12 * Mf)) := by
    have hminpos : 0 < min (δ / 2) (ε / (12 * Mf)) := lt_min (by positivity) (by positivity)
    have h1 : Nat.ceil ((b - a) / min (δ / 2) (ε / (12 * Mf))) + 2 ≤ N :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h2 := Nat.le_ceil ((b - a) / min (δ / 2) (ε / (12 * Mf)))
    have h3 : (Nat.ceil ((b - a) / min (δ / 2) (ε / (12 * Mf))) : ℝ) + 2 ≤ (N : ℝ) := by
      exact_mod_cast h1
    rw [div_lt_iff₀ hNpos]
    have h4 := (div_le_iff₀ hminpos).mp (le_trans h2 (by linarith : _ ≤ (N : ℝ) - 1))
    have h5 : ((N : ℝ) - 1) * min (δ / 2) (ε / (12 * Mf)) < (N : ℝ) * min (δ / 2) (ε / (12 * Mf)) :=
      mul_lt_mul_of_pos_right (by linarith) hminpos
    linarith
  have hstep_δ : (b - a) / (N : ℝ) < δ / 2 := lt_of_lt_of_le hstep_small (min_le_left _ _)
  have hstep_Mf : (b - a) / (N : ℝ) < ε / (12 * Mf) := lt_of_lt_of_le hstep_small (min_le_right _ _)
  have hsplit_exact :
      unifSum f a b N = unifSum f a cN k + unifSum f cN b (N - k) := by
    unfold unifSum
    have hsum_split :
        ∑ j : Fin N, f (a + (((j : ℝ) + 1 / 2) / (N : ℝ)) * (b - a)) =
        (∑ j : Fin k, f (a + (((j : ℝ) + 1 / 2) / (N : ℝ)) * (b - a)))
        + (∑ j : Fin (N - k), f (a + ((((k + j.val : ℕ) : ℝ) + 1 / 2) / (N : ℝ)) * (b - a))) := by
      let g : ℕ → ℝ := fun j => f (a + (((j : ℝ) + 1 / 2) / (N : ℝ)) * (b - a))
      change ∑ j : Fin N, g j.val = (∑ j : Fin k, g j.val) + ∑ j : Fin (N - k), g (k + j.val)
      rw [Fin.sum_univ_eq_sum_range g N, Fin.sum_univ_eq_sum_range g k,
        Fin.sum_univ_eq_sum_range (fun j => g (k + j)) (N - k)]
      have hNk_eq : N = k + (N - k) := by omega
      conv_lhs => rw [hNk_eq]
      exact Finset.sum_range_add g k (N - k)
    rw [hsum_split, mul_add]
    have hlen1 : (cN - a) / (k : ℝ) = (b - a) / (N : ℝ) := by
      dsimp [cN]; field_simp [hkpos.ne', hNpos.ne']; ring
    have hlen2 : (b - cN) / ((N - k : ℕ) : ℝ) = (b - a) / (N : ℝ) := by
      dsimp [cN]
      have hNk_cast : ((N - k : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := Nat.cast_sub (le_of_lt hk_lt_N)
      rw [hNk_cast]
      have hneq : (N : ℝ) - (k : ℝ) ≠ 0 := by linarith
      field_simp [hneq, hNpos.ne']; ring
    rw [hlen1, hlen2]
    congr 1
    · congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; dsimp [cN]; field_simp [hkpos.ne', hNpos.ne']; ring
    · congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; dsimp [cN]
      have hNk_cast : ((N - k : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := Nat.cast_sub (le_of_lt hk_lt_N)
      rw [hNk_cast]; push_cast
      have hneq : (N : ℝ) - (k : ℝ) ≠ 0 := by linarith
      field_simp [hneq, hNpos.ne']; ring
  have hcN_ge_a : a ≤ cN := by
    dsimp [cN]; exact le_add_of_nonneg_right (mul_nonneg (by positivity) (le_of_lt hba))
  have hcN_le_b : cN ≤ b := le_trans hcN_le_c hcb
  have hccN_abs : |cN - c| ≤ (b - a) / (N : ℝ) := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hcN_le_c)]; exact hcN_dist
  have hk_pos_nat : 0 < k := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right N2 1) hk_ge_N2)
  have hNk_pos_nat : 0 < N - k :=
    lt_of_lt_of_le zero_lt_one (le_trans (le_max_right N3 1) hNk_ge_N3)
  have hdiff1 : |unifSum f a cN k - unifSum f a c k| ≤ ε / 6 := by
    have hp := unifSum_endpt_pert (a := a) (b := b) (a₁ := a) (b₁ := cN) (a₂ := a) (b₂ := c)
      le_rfl hcN_le_b hcN_ge_a le_rfl hcb hac hMf huc'
      (by simp only [sub_self, abs_zero, zero_add]; linarith) hk_pos_nat
    simp only [sub_self, abs_zero, add_zero] at hp
    have h1 : |cN - c| * Mf ≤ ε / 12 := by
      have hm1 :=
        mul_le_mul_of_nonneg_right (le_trans hccN_abs (le_of_lt hstep_Mf)) (le_of_lt hMf_pos)
      have hs : ε / (12 * Mf) * Mf = ε / 12 := by field_simp [hMf_pos.ne']
      linarith
    have h2 : (c - a) * (ε / (12 * (b - a))) ≤ ε / 12 := by
      have hm := mul_le_mul_of_nonneg_right (le_of_lt (show c - a < b - a by linarith))
        (by positivity : 0 ≤ ε / (12 * (b - a)))
      have hs : (b - a) * (ε / (12 * (b - a))) = ε / 12 := by field_simp [hba.ne']
      linarith
    linarith
  have hdiff2 : |unifSum f cN b (N - k) - unifSum f c b (N - k)| ≤ ε / 6 := by
    have hp := unifSum_endpt_pert (a := a) (b := b) (a₁ := cN) (b₁ := b) (a₂ := c) (b₂ := b)
      hcN_ge_a le_rfl hcN_le_b hac le_rfl hcb hMf huc'
      (by simp only [sub_self, abs_zero, add_zero]; linarith) hNk_pos_nat
    simp only [sub_self, abs_zero, zero_add] at hp
    have h1 : |cN - c| * Mf ≤ ε / 12 := by
      have hm1 :=
        mul_le_mul_of_nonneg_right (le_trans hccN_abs (le_of_lt hstep_Mf)) (le_of_lt hMf_pos)
      have hs : ε / (12 * Mf) * Mf = ε / 12 := by field_simp [hMf_pos.ne']
      linarith
    have h2 : (b - c) * (ε / (12 * (b - a))) ≤ ε / 12 := by
      have hm := mul_le_mul_of_nonneg_right (le_of_lt (show b - c < b - a by linarith))
        (by positivity : 0 ≤ ε / (12 * (b - a)))
      have hs : (b - a) * (ε / (12 * (b - a))) = ε / 12 := by field_simp [hba.ne']
      linarith
    linarith
  have he1 : |unifSum f a b N - rInt a b f| < ε / 6 := by
    simpa [Real.dist_eq] using hN1 N hN_ge1
  have he2 : |unifSum f a c k - rInt a c f| < ε / 6 := by
    simpa [Real.dist_eq] using hN2 k (le_trans (le_max_left _ _) hk_ge_N2)
  have he3 : |unifSum f c b (N - k) - rInt c b f| < ε / 6 := by
    simpa [Real.dist_eq] using hN3 (N - k) (le_trans (le_max_left _ _) hNk_ge_N3)
  have hcomb : rInt a c f + rInt c b f - rInt a b f
      = (rInt a c f - unifSum f a c k) + (rInt c b f - unifSum f c b (N - k))
        + (unifSum f a b N - rInt a b f)
        + (unifSum f a c k - unifSum f a cN k)
        + (unifSum f c b (N - k) - unifSum f cN b (N - k)) := by
    rw [hsplit_exact]; ring
  rw [hcomb]
  have ha1 := abs_add_le
    ((rInt a c f - unifSum f a c k) + (rInt c b f - unifSum f c b (N - k))
      + (unifSum f a b N - rInt a b f) + (unifSum f a c k - unifSum f a cN k))
    (unifSum f c b (N - k) - unifSum f cN b (N - k))
  have ha2 := abs_add_le
    ((rInt a c f - unifSum f a c k) + (rInt c b f - unifSum f c b (N - k))
      + (unifSum f a b N - rInt a b f))
    (unifSum f a c k - unifSum f a cN k)
  have ha3 := abs_add_le
    ((rInt a c f - unifSum f a c k) + (rInt c b f - unifSum f c b (N - k)))
    (unifSum f a b N - rInt a b f)
  have ha4 := abs_add_le
    (rInt a c f - unifSum f a c k) (rInt c b f - unifSum f c b (N - k))
  rw [abs_sub_comm (unifSum f c b (N - k))] at ha1
  rw [abs_sub_comm (unifSum f a c k)] at ha2
  rw [abs_sub_comm (rInt a c f), abs_sub_comm (rInt c b f)] at ha4
  linarith

/-- Continuity of parameter-dependent Riemann integral `x ↦ rInt c d (fun y => F (x, y))`. -/
lemma continuousOn_rInt_param {F : ℝ × ℝ → ℝ} {a b c d : ℝ} (_hab : a ≤ b) (hcd : c ≤ d)
    (hF : ContinuousOn F (Set.Icc a b ×ˢ Set.Icc c d)) :
    ContinuousOn (fun x => rInt c d (fun y => F (x, y))) (Set.Icc a b) := by
  have hcomp : IsCompact (Set.Icc a b ×ˢ Set.Icc c d) := isCompact_Icc.prod isCompact_Icc
  have huc := Metric.uniformContinuousOn_iff.mp (hcomp.uniformContinuousOn_of_continuous hF)
  have hdc0 : 0 ≤ d - c := sub_nonneg.mpr hcd
  have hdc1 : 0 < d - c + 1 := by linarith
  rw [Metric.continuousOn_iff]
  intro x₀ hx₀ ε hε
  obtain ⟨δ, hδpos, hδ⟩ := huc (ε / (d - c + 1)) (div_pos hε hdc1)
  refine ⟨δ, hδpos, fun x hx hdist => ?_⟩
  have hfx : ContinuousOn (fun y => F (x, y)) (Set.Icc c d) :=
    hF.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hx, hy⟩
  have hfx0 : ContinuousOn (fun y => F (x₀, y)) (Set.Icc c d) :=
    hF.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hx₀, hy⟩
  rw [Real.dist_eq, ← rInt_sub hcd hfx hfx0]
  calc
    |rInt c d (fun y => F (x, y) - F (x₀, y))|
        ≤ rInt c d (fun y => |F (x, y) - F (x₀, y)|) := abs_rInt_le hcd (hfx.sub hfx0)
    _ ≤ rInt c d (fun _ => ε / (d - c + 1)) := by
          refine rInt_mono hcd (continuous_abs.comp_continuousOn (hfx.sub hfx0)) continuousOn_const
            fun y hy => le_of_lt ?_
          have hpair : dist (x, y) (x₀, y) < δ := by
            simpa [Prod.dist_eq, dist_self] using hdist
          simpa [Real.dist_eq] using hδ (x, y) ⟨hx, hy⟩ (x₀, y) ⟨hx₀, hy⟩ hpair
    _ = ε / (d - c + 1) * (d - c) := rInt_const c d _
    _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hdc1]
          have h1 : ε * (d - c) < ε * (d - c + 1) := mul_lt_mul_of_pos_left (by linarith) hε
          linarith


end SolveAll.SubaggingOptimalSubsampleSize
end

end

end Papers.subagging_optimal_k
