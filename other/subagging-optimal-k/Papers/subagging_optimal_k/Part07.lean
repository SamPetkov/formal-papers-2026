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

public import Papers.subagging_optimal_k.Part06

/-!
# Underparameterized Optimal Subsample Sizes in Infinite-Ensemble M-Estimator Subagging (Part 7)

Part 7 of 14 of the Lean 4 formalization of Hexagon `2612.01042v1`.
-/

namespace Papers.subagging_optimal_k

@[expose] public section

noncomputable section
open Filter Topology BigOperators Matrix
namespace SolveAll.SubaggingOptimalSubsampleSize

/-- Givens zeroing of tail entries of a vector: given `a : Fin p → ℝ` and index `r < p`,
    there exists orthogonal `G` fixing coordinates `< r` such that `(Gᵀ.mulVec a) j = 0` for all
    `j > r`. -/
lemma exists_orth_zero_tail {p : ℕ} (r : Fin p) :
    ∀ (m : ℕ), r.val + 1 + m ≤ p → ∀ (a : Fin p → ℝ),
      ∃ G : Matrix (Fin p) (Fin p) ℝ,
        Gᵀ * G = 1 ∧
        (∀ l : Fin p, l.val < r.val → ∀ k : Fin p, G l k = if l = k then 1 else 0) ∧
        (∀ l : Fin p, l.val < r.val → ∀ k : Fin p, G k l = if k = l then 1 else 0) ∧
        (∀ j : Fin p, r.val < j.val → j.val < r.val + 1 + m → (Gᵀ.mulVec a) j = 0)
  | 0, _hm, _ => ⟨1, by simp, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ h1 h2 => by omega⟩
  | m + 1, hm, a => by
    obtain ⟨G1, hG1, hrow1, hcol1, hzero1⟩ := exists_orth_zero_tail r m (by omega) a
    let w : Fin p → ℝ := G1ᵀ.mulVec a
    let k : Fin p := ⟨r.val + 1 + m, by omega⟩
    have hrk : r ≠ k := fun h => by have := congrArg Fin.val h; simp [k] at this; omega
    let x := w r
    let y := w k
    by_cases hr0 : x ^ 2 + y ^ 2 = 0
    · have hy0 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      refine ⟨G1, hG1, hrow1, hcol1, fun j hj1 hj2 => ?_⟩
      by_cases hjm : j.val < r.val + 1 + m
      · exact hzero1 j hj1 hjm
      · have hjk : j = k := Fin.ext (by dsimp [k]; omega)
        rw [hjk]; exact hy0
    · have hnorm_pos : 0 < Real.sqrt (x ^ 2 + y ^ 2) :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hr0))
      let ρ := Real.sqrt (x ^ 2 + y ^ 2)
      let c := x / ρ
      let s := y / ρ
      have hcs : c ^ 2 + s ^ 2 = 1 := by
        dsimp [c, s, ρ]
        rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (by positivity)]
        exact div_self hr0
      let R := givensMatrix r k c s
      have hR_orth : Rᵀ * R = 1 := givensMatrix_orth hrk hcs
      refine ⟨G1 * R, orth_mul hG1 hR_orth, ?_, ?_, ?_⟩
      · intro l hl j
        have hlr : l ≠ r := fun h => by rw [h] at hl; exact lt_irrefl _ hl
        have hlk : l ≠ k := fun h => by rw [h] at hl; simp [k] at hl; omega
        simp only [Matrix.mul_apply]
        rw [Finset.sum_eq_single l (fun t _ htl => by rw [hrow1 l hl t]; simp [htl.symm])
          (fun h => absurd (Finset.mem_univ _) h)]
        rw [hrow1 l hl l]; simp [R, givensMatrix, hlr, hlk]
      · intro l hl j
        have hlr : l ≠ r := fun h => by rw [h] at hl; exact lt_irrefl _ hl
        have hlk : l ≠ k := fun h => by rw [h] at hl; simp [k] at hl; omega
        simp only [Matrix.mul_apply]
        rw [Finset.sum_eq_single l (fun t _ htl => by
              have hRt : R t l = 0 := by
                simp only [R, givensMatrix]
                by_cases htr : t = r
                · subst htr; simp [hlr, hlk]
                · by_cases htk : t = k
                  · subst htk; simp [htr, hlr, hlk]
                  · simp [htr, htk, htl]
              rw [hRt, mul_zero])
          (fun h => absurd (Finset.mem_univ _) h)]
        have hRll : R l l = 1 := by simp [R, givensMatrix, hlr, hlk]
        rw [hRll, mul_one, hcol1 l hl j]
      · intro j hj1 hj2
        rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
        change (Rᵀ.mulVec w) j = 0
        have hRt : ∀ v : Fin p → ℝ, (Rᵀ.mulVec v) j =
            if j = r then c * v r + s * v k
            else if j = k then -s * v r + c * v k
            else v j := by
          intro v
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, R, givensMatrix]
          by_cases hjr : j = r
          · rw [hjr]
            rw [Finset.sum_eq_add r k hrk (fun t _ ⟨htr, htk⟩ => by simp [htr, htk])
              (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
            simp [hrk.symm]
          · by_cases hjk : j = k
            · rw [hjk]
              rw [Finset.sum_eq_add r k hrk (fun t _ ⟨htr, htk⟩ => by simp [htr, htk])
                (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
              simp [hrk.symm]
            · rw [Finset.sum_eq_single j (fun t _ htj => by
                    by_cases htr : t = r
                    · rw [htr]; simp [hjr, hjk]
                    · by_cases htk : t = k
                      · rw [htk]; simp [hrk.symm, hjr, hjk]
                      · simp [htr, htk, htj])
                  (fun h => absurd (Finset.mem_univ _) h)]
              simp [hjr, hjk]
        rw [hRt w]
        have hjr : j ≠ r := fun h => by rw [h] at hj1; exact lt_irrefl _ hj1
        by_cases hjk : j = k
        · subst hjk; simp only [hjr, ↓reduceIte]
          dsimp [x, y, c, s]; field_simp [hnorm_pos.ne']; ring
        · simp only [hjr, hjk, ↓reduceIte]
          have hjm : j.val < r.val + 1 + m := by
            have : j.val ≠ r.val + 1 + m := fun h => hjk (Fin.ext (by dsimp [k]; omega))
            omega
          exact hzero1 j hj1 hjm

/-- Givens QR factorization: given any `k` vectors `v : Fin k → Fin p → ℝ`, there exists an
    orthogonal matrix `Q : Matrix (Fin p) (Fin p) ℝ` and `r ≤ min k p` such that every `v i`
    is orthogonal to all columns `j ≥ r` of `Q` (i.e., `(Qᵀ.mulVec (v i)) j = 0` for `j.1 ≥ r`). -/
lemma exists_orth_matrix_orth_to_vectors {p : ℕ} :
    ∀ {k : ℕ} (v : Fin k → Fin p → ℝ),
      ∃ (Q : Matrix (Fin p) (Fin p) ℝ) (r : ℕ),
        Qᵀ * Q = 1 ∧ r ≤ k ∧ r ≤ p ∧
        ∀ (i : Fin k) (j : Fin p), r ≤ j.val → (Qᵀ.mulVec (v i)) j = 0
  | 0, _ => ⟨1, 0, by simp, le_rfl, Nat.zero_le p, fun i => Fin.elim0 i⟩
  | k + 1, v => by
    obtain ⟨Q1, r1, hQ1, hr1k, hr1p, hzero1⟩ :=
      exists_orth_matrix_orth_to_vectors (fun i : Fin k => v i.castSucc)
    by_cases hrp : r1 = p
    · refine ⟨Q1, r1, hQ1, by omega, hr1p, fun i j hj => by omega⟩
    · have hrlt : r1 < p := by omega
      let rFin : Fin p := ⟨r1, hrlt⟩
      let w : Fin p → ℝ := Q1ᵀ.mulVec (v (Fin.last k))
      obtain ⟨G, hG, hrow, hcol, hzeroG⟩ := exists_orth_zero_tail rFin (p - (r1 + 1)) (by
        dsimp [rFin]; omega) w
      refine ⟨Q1 * G, r1 + 1, orth_mul hQ1 hG, by omega, by omega, fun i j hj => ?_⟩
      rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · exact hzeroG j (by dsimp [rFin]; omega) (by dsimp [rFin]; omega)
      · change ∑ l : Fin p, G l j * (Q1ᵀ.mulVec (v i'.castSucc)) l = 0
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases hl : l.val < r1
        · have hGlj : G l j = 0 := by
            rw [hrow l hl j]
            have hlj : l ≠ j := fun h => by rw [h] at hl; omega
            simp [hlj]
          rw [hGlj, zero_mul]
        · have h0 := hzero1 i' l (by omega)
          rw [h0, mul_zero]

/-- Linear combination of standard Gaussian coordinates:
    `E_{G ~ N(0, I_d)}[h(⟨a, G⟩)] = E_{g ~ N(0, 1)}[h(‖a‖₂ g)]`. -/
lemma gaussStdE_dot {d : ℕ} (a : Fin d → ℝ) {h : ℝ → ℝ} (hh : PolyGrowth1 h) :
    gaussStdE d (fun u => h (dot a u)) = g1E (fun g => h (Real.sqrt (sqNorm a) * g)) := by
  cases d with
  | zero =>
    have hdot0 : ∀ u : Fin 0 → ℝ, dot a u = 0 := fun u => by simp [dot]
    have hsq0 : sqNorm a = 0 := by simp [sqNorm]
    simp [gaussStdE, piE, hdot0, hsq0, g1E_const]
  | succ d' =>
    have hpg : PolyGrowth (d' + 1) (fun u => h (dot a u)) := by
      rcases hh with ⟨hhc, C, m, hC, hbd⟩
      have hdot_cont : Continuous (fun u : Fin (d' + 1) → ℝ => dot a u) :=
        continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
      refine ⟨hhc.comp hdot_cont, C * (2 * prodPoly 1 a) ^ m, m,
        mul_nonneg hC (pow_nonneg (mul_nonneg (by norm_num) (prodPoly_nonneg 1 a)) m), fun u => ?_⟩
      have hd : 1 + |dot a u| ≤ (2 * prodPoly 1 a) * prodPoly 1 u := by
        have h1 := abs_dot_le_prodPoly a u
        have hpa := one_le_prodPoly 1 a
        have hpu := one_le_prodPoly 1 u
        nlinarith
      have hpow : (1 + |dot a u|) ^ m ≤ (2 * prodPoly 1 a) ^ m * prodPoly m u := by
        calc
          (1 + |dot a u|) ^ m ≤ ((2 * prodPoly 1 a) * prodPoly 1 u) ^ m :=
            pow_le_pow_left₀ (by linarith [abs_nonneg (dot a u)]) hd m
          _ = (2 * prodPoly 1 a) ^ m * (prodPoly 1 u) ^ m := mul_pow _ _ m
          _ = (2 * prodPoly 1 a) ^ m * prodPoly m u := by rw [prodPoly_pow, one_mul]
      calc
        |h (dot a u)| ≤ C * (1 + |dot a u|) ^ m := hbd (dot a u)
        _ ≤ C * ((2 * prodPoly 1 a) ^ m * prodPoly m u) := mul_le_mul_of_nonneg_left hpow hC
        _ = C * (2 * prodPoly 1 a) ^ m * prodPoly m u := by ring
    obtain ⟨G, hG, _, _, hzero⟩ := exists_orth_zero_tail (0 : Fin (d' + 1)) d' (by simp; omega) a
    have horth := gaussStdE_orth hG hpg
    rw [← horth]
    let b : Fin (d' + 1) → ℝ := Gᵀ.mulVec a
    have hb_rest : ∀ j : Fin d', b j.succ = 0 := fun j =>
      hzero j.succ (Nat.succ_pos _) (by simp; omega)
    have hdot_eq : ∀ u : Fin (d' + 1) → ℝ, dot a (G.mulVec u) = b 0 * u 0 := by
      intro u
      have h1 : dot a (G.mulVec u) = dot b u := by
        change a ⬝ᵥ (G.mulVec u) = (Gᵀ.mulVec a) ⬝ᵥ u
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rw [h1]
      unfold dot
      rw [Fin.sum_univ_succ]
      have h0 : ∑ j : Fin d', b j.succ * u j.succ = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hb_rest j, zero_mul]
      rw [h0, add_zero]
    have hb0_sq : (b 0) ^ 2 = sqNorm a := by
      have hsq : sqNorm b = sqNorm a := by
        have hGt : (Gᵀ)ᵀ * Gᵀ = 1 := by rw [Matrix.transpose_transpose]; exact orth_mul_transpose hG
        exact sqNorm_mulVec_orth hGt a
      rw [← hsq]
      unfold sqNorm
      rw [Fin.sum_univ_succ]
      have h0 : ∑ j : Fin d', (b j.succ) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hb_rest j]; ring
      rw [h0, add_zero]
    have hrew : (fun u => h (dot a (G.mulVec u))) = (fun u => h (b 0 * u 0)) := by
      ext u; rw [hdot_eq]
    rw [hrew]
    have hcoord := piE_coord isLaw1_g1E law1Swap_g1E_g1E (0 : Fin (d' + 1))
      (h := fun g => h (b 0 * g)) (by simpa using polyGrowth1_comp_affine (b 0) 0 hh)
    change piE g1E (d' + 1) (fun u => h (b 0 * u 0)) = g1E (fun g => h (Real.sqrt (sqNorm a) * g))
    rw [hcoord]
    have habs : |b 0| = Real.sqrt (sqNorm a) := by
      rw [← hb0_sq, Real.sqrt_sq_eq_abs]
    rcases le_or_gt 0 (b 0) with hb_nn | hb_neg
    · rw [← habs, abs_of_nonneg hb_nn]
    · rw [← habs, abs_of_neg hb_neg]
      have hneg := g1E_neg_arg (f := fun g => h (b 0 * g))
        (by simpa using polyGrowth1_comp_affine (b 0) 0 hh)
      rw [← hneg]; congr 1; ext g; ring_nf

lemma gaussStdE_sqNorm (d : ℕ) : gaussStdE d sqNorm = (d : ℝ) := by
  unfold gaussStdE sqNorm
  rw [piE_finset_sum isLaw1_g1E]
  · simp only [piE_coord isLaw1_g1E law1Swap_g1E_g1E _ (polyGrowth1_pow polyGrowth1_id 2), g1E_sq]
    simp
  · intro i _
    refine ⟨(continuous_apply i).pow 2, 1, 2, zero_le_one, fun x => ?_⟩
    rw [abs_of_nonneg (sq_nonneg _), one_mul]
    have h1 : (x i) ^ 2 ≤ (1 + |x i|) ^ 2 := by rw [← sq_abs (x i)]; nlinarith [abs_nonneg (x i)]
    have h2 : (1 + |x i|) ^ 2 ≤ prodPoly 2 x :=
      single_le_finset_prod Finset.univ (fun j => (1 + |x j|) ^ 2)
        (fun j _ => one_le_pow₀ (by linarith [abs_nonneg (x j)])) (Finset.mem_univ i)
    exact le_trans h1 h2

lemma signalE_sqNorm (p : ℕ) : signalE p sqNorm = (p : ℝ) * rhoVal ^ 2 := by
  unfold signalE gaussStdE
  have heq : (fun u : Fin p → ℝ => sqNorm (rhoVal • u)) = (fun u => rhoVal ^ 2 * sqNorm u) := by
    ext u; exact sqNorm_smul rhoVal u
  rw [heq, piE_const_mul isLaw1_g1E _ ⟨continuous_sqNorm, 1, 2, zero_le_one, fun u => by
    rw [abs_of_nonneg (sqNorm_nonneg u), one_mul]; exact sqNorm_le_prodPoly_two u⟩]
  have hsq : piE g1E p sqNorm = (p : ℝ) := gaussStdE_sqNorm p
  rw [hsq]; ring

lemma signalE_dot {p : ℕ} (a : Fin p → ℝ) {h : ℝ → ℝ} (hh : PolyGrowth1 h) :
    signalE p (fun θ => h (dot a θ)) = g1E (fun g => h (rhoVal * Real.sqrt (sqNorm a) * g)) := by
  unfold signalE
  have heq : (fun u : Fin p → ℝ => h (dot a (rhoVal • u))) = (fun u => h (dot (rhoVal • a) u)) := by
    ext u; rw [dot_smul_right, dot_smul_left]
  rw [heq, gaussStdE_dot (rhoVal • a) hh, sqNorm_smul, Real.sqrt_mul (sq_nonneg rhoVal),
    Real.sqrt_sq (by unfold rhoVal; norm_num : 0 ≤ rhoVal)]

lemma gaussRowE_dot {p : ℕ} (a : Fin p → ℝ) {h : ℝ → ℝ} (hh : PolyGrowth1 h) :
    gaussRowE p (fun x => h (dot a x))
      = g1E (fun g => h ((Real.sqrt (p : ℝ))⁻¹ * Real.sqrt (sqNorm a) * g)) := by
  unfold gaussRowE
  set s : ℝ := (Real.sqrt (p : ℝ))⁻¹
  have hs0 : 0 ≤ s := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have heq : (fun u : Fin p → ℝ => h (dot a (s • u))) = (fun u => h (dot (s • a) u)) := by
    ext u; rw [dot_smul_right, dot_smul_left]
  rw [heq, gaussStdE_dot (s • a) hh, sqNorm_smul, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs0]

/-! ### Compact-vs-Gaussian Fubini & Laplace-Transform Inverse Chi-Squared Bound -/

/-- Fubini between compact Riemann integral `rInt a b` and 1D Gaussian `g1E`. -/
lemma rInt_g1E_swap {a b : ℝ} (hab : a ≤ b) {F : ℝ × ℝ → ℝ} {C : ℝ} {m : ℕ}
    (hF : Continuous F) (hC : 0 ≤ C)
    (hbd : ∀ t ∈ Set.Icc a b, ∀ x : ℝ, |F (t, x)| ≤ C * (1 + |x|) ^ m) :
    rInt a b (fun t => g1E (fun x => F (t, x)))
      = g1E (fun x => rInt a b (fun t => F (t, x))) := by
  obtain ⟨Cw, hCw, hbw⟩ := exists_tail_mul_gaussWeight m
  have hK_cont : Continuous (fun p : ℝ × ℝ => F p * gaussWeight p.2) :=
    hF.mul (continuous_gaussWeight.comp continuous_snd)
  have hK_bd : ∀ t ∈ Set.Icc a b, ∀ x : ℝ, |F (t, x) * gaussWeight x| ≤ (C * Cw) / (1 + x ^ 2) := by
    intro t ht x
    rw [abs_mul, abs_of_pos (gaussWeight_pos x)]
    calc
      |F (t, x)| * gaussWeight x ≤ (C * (1 + |x|) ^ m) * gaussWeight x :=
        mul_le_mul_of_nonneg_right (hbd t ht x) (le_of_lt (gaussWeight_pos x))
      _ = C * ((1 + |x|) ^ m * gaussWeight x) := by ring
      _ ≤ C * (Cw / (1 + x ^ 2)) := mul_le_mul_of_nonneg_left (hbw x) hC
      _ = (C * Cw) / (1 + x ^ 2) := by ring
  -- Limit of `rInt (-R) R (fun x => rInt a b (fun t => F (t, x)) * gaussWeight x)` as `R → ∞`
  have hF_swap : Continuous (fun p : ℝ × ℝ => F (p.2, p.1)) :=
    hF.comp (continuous_snd.prodMk continuous_fst)
  have hinner_pg : PolyGrowth1 (fun x => rInt a b (fun t => F (t, x))) := by
    refine ⟨continuous_rInt_param (F := fun p : ℝ × ℝ => F (p.2, p.1)) hab hF_swap,
      (b - a) * C, m, mul_nonneg (sub_nonneg.mpr hab) hC, fun x => ?_⟩
    have hfx : ContinuousOn (fun t => F (t, x)) (Set.Icc a b) :=
      (hF.comp (continuous_id.prodMk continuous_const)).continuousOn
    calc
      |rInt a b (fun t => F (t, x))| ≤ rInt a b (fun t => |F (t, x)|) := abs_rInt_le hab hfx
      _ ≤ rInt a b (fun _ => C * (1 + |x|) ^ m) :=
            rInt_mono hab (continuous_abs.comp_continuousOn hfx) continuousOn_const
              (fun t ht => hbd t ht x)
      _ = (b - a) * C * (1 + |x|) ^ m := by rw [rInt_const]; ring
  have hrhs_lim := (hasImpInt_impInt (impIntegrable_mul_gaussWeight hinner_pg)).2
  have hlhs_lim :
    Tendsto (fun R : ℝ => rInt (-R) R (fun x => rInt a b (fun t => F (t, x)) * gaussWeight x))
      atTop (𝓝 (rInt a b (fun t => impInt (fun x => F (t, x) * gaussWeight x)))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hba0 : 0 ≤ b - a := sub_nonneg.mpr hab
    let R₀ : ℝ := max 1 (4 * (C * Cw) * (b - a + 1) / ε + 1)
    filter_upwards [eventually_ge_atTop R₀] with R hR
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hR)
    have hswapR : rInt (-R) R (fun x => rInt a b (fun t => F (t, x)) * gaussWeight x)
        = rInt a b (fun t => rInt (-R) R (fun x => F (t, x) * gaussWeight x)) := by
      have h1 : (fun x => rInt a b (fun t => F (t, x)) * gaussWeight x)
          = (fun x => rInt a b (fun t => F (t, x) * gaussWeight x)) := by
        ext x
        have hfx : ContinuousOn (fun t => F (t, x)) (Set.Icc a b) :=
          (hF.comp (continuous_id.prodMk continuous_const)).continuousOn
        have hmul := rInt_const_mul (gaussWeight x) hab hfx
        have heq : (fun t => gaussWeight x * F (t, x)) = (fun t => F (t, x) * gaussWeight x) := by
          ext t; ring
        rw [heq] at hmul; linarith
      rw [h1]
      exact (rInt_swap hab (by linarith) hK_cont.continuousOn).symm
    rw [hswapR, Real.dist_eq]
    have hc1 :
      ContinuousOn (fun t => rInt (-R) R (fun x => F (t, x) * gaussWeight x)) (Set.Icc a b) :=
      (continuous_rInt_param (by linarith) hK_cont).continuousOn
    have hc2 : ContinuousOn (fun t => impInt (fun x => F (t, x) * gaussWeight x)) (Set.Icc a b) :=
      by
      -- Continuous on `[a, b]` by restricting `continuous_impInt_param` via clamping `t` to `[a,
      -- b]`
      let clamp : ℝ → ℝ := fun t => max a (min b t)
      have hclamp_cont : Continuous clamp :=
        continuous_const.max (continuous_const.min continuous_id)
      have hclamp_mem : ∀ t : ℝ, clamp t ∈ Set.Icc a b := fun t => by
        dsimp [clamp]
        exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
      have hclamp_eq : ∀ t ∈ Set.Icc a b, clamp t = t := fun t ht => by
        dsimp [clamp]; rw [min_eq_right ht.2, max_eq_right ht.1]
      have hcont_all : Continuous (fun t => impInt (fun x => F (clamp t, x) * gaussWeight x)) :=
        continuous_impInt_param (B := fun _ => C * Cw)
          (hK_cont.comp ((hclamp_cont.comp continuous_fst).prodMk continuous_snd))
          continuous_const (fun _ => mul_nonneg hC (le_of_lt hCw))
          (fun t x => hK_bd (clamp t) (hclamp_mem t) x)
      exact hcont_all.continuousOn.congr fun t ht => by dsimp only; rw [hclamp_eq t ht]
    rw [← rInt_sub hab hc1 hc2]
    have hpt : ∀ t ∈ Set.Icc a b,
        |rInt (-R) R (fun x => F (t, x) * gaussWeight x) -
          impInt (fun x => F (t, x) * gaussWeight x)|
          ≤ 2 * (C * Cw) / R := by
      intro t ht
      rw [abs_sub_comm]
      exact abs_impInt_sub_rInt_le (mul_nonneg hC (le_of_lt hCw)) hRpos
        (hK_cont.comp (continuous_const.prodMk continuous_id)) (hK_bd t ht)
    calc
      |rInt a b (fun t => rInt (-R) R (fun x => F (t, x) * gaussWeight x)
          - impInt (fun x => F (t, x) * gaussWeight x))|
          ≤ rInt a b (fun t => |rInt (-R) R (fun x => F (t, x) * gaussWeight x)
              - impInt (fun x => F (t, x) * gaussWeight x)|) := abs_rInt_le hab (hc1.sub hc2)
      _ ≤ rInt a b (fun _ => 2 * (C * Cw) / R) :=
            rInt_mono hab (continuous_abs.comp_continuousOn (hc1.sub hc2)) continuousOn_const hpt
      _ = (2 * (C * Cw) / R) * (b - a) := rInt_const a b _
      _ < ε := by
            have h1 : 4 * (C * Cw) * (b - a + 1) / ε < R := by
              have := le_trans (le_max_right (1 : ℝ) _) hR; linarith
            have h2 := (div_lt_iff₀ hε).mp h1
            have h3 : 2 * (C * Cw) * (b - a) < R * ε := by
              have hnn : 0 ≤ C * Cw := mul_nonneg hC (le_of_lt hCw)
              nlinarith
            rw [div_mul_eq_mul_div, div_lt_iff₀ hRpos]
            linarith
  have heq_imp := tendsto_nhds_unique hlhs_lim hrhs_lim
  -- Pull `gaussNorm⁻¹` out of `rInt a b`
  unfold g1E
  have hc_imp : ContinuousOn (fun t => impInt (fun x => F (t, x) * gaussWeight x)) (Set.Icc a b) :=
    by
    let clamp : ℝ → ℝ := fun t => max a (min b t)
    have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
    have hclamp_mem : ∀ t : ℝ, clamp t ∈ Set.Icc a b :=
      fun t => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
    have hclamp_eq : ∀ t ∈ Set.Icc a b, clamp t = t := fun t ht => by
      dsimp [clamp]; rw [min_eq_right ht.2, max_eq_right ht.1]
    have hcont_all : Continuous (fun t => impInt (fun x => F (clamp t, x) * gaussWeight x)) :=
      continuous_impInt_param (B := fun _ => C * Cw)
        (hK_cont.comp ((hclamp_cont.comp continuous_fst).prodMk continuous_snd))
        continuous_const (fun _ => mul_nonneg hC (le_of_lt hCw))
        (fun t x => hK_bd (clamp t) (hclamp_mem t) x)
    exact hcont_all.continuousOn.congr fun t ht => by dsimp only; rw [hclamp_eq t ht]
  rw [rInt_const_mul gaussNorm⁻¹ hab hc_imp, heq_imp]

/-- Fubini between compact Riemann integral `rInt a b` and `gaussStdE q`. -/
lemma rInt_gaussStdE_swap {a b : ℝ} (hab : a ≤ b) :
    ∀ {q : ℕ} {F : ℝ × (Fin q → ℝ) → ℝ} {C : ℝ} {m : ℕ},
      Continuous F → 0 ≤ C →
      (∀ t ∈ Set.Icc a b, ∀ u : Fin q → ℝ, |F (t, u)| ≤ C * prodPoly m u) →
      rInt a b (fun t => gaussStdE q (fun u => F (t, u)))
        = gaussStdE q (fun u => rInt a b (fun t => F (t, u)))
  | 0, _, _, _, _, _, _ => by simp [gaussStdE, piE]
  | q + 1, F, C, m, hF, hC, hbd => by
    unfold gaussStdE
    change rInt a b (fun t => g1E (fun x => piE g1E q (fun v => F (t, Fin.cons x v))))
      = g1E (fun x => piE g1E q (fun v => rInt a b (fun t => F (t, Fin.cons x v))))
    let clamp : ℝ → ℝ := fun t => max a (min b t)
    have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
    have hclamp_mem : ∀ t : ℝ, clamp t ∈ Set.Icc a b :=
      fun t => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
    have hclamp_eq : ∀ t ∈ Set.Icc a b, clamp t = t := fun t ht => by
      dsimp [clamp]; rw [min_eq_right ht.2, max_eq_right ht.1]
    have hcons : Continuous (fun p : (ℝ × ℝ) × (Fin q → ℝ) =>
        (clamp p.1.1, Fin.cons (α := fun _ => ℝ) p.1.2 p.2)) :=
      (hclamp_cont.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_fin_cons (f := fun p : (ℝ × ℝ) × (Fin q → ℝ) => p.1.2)
          (g := fun p => p.2) (continuous_snd.comp continuous_fst) continuous_snd)
    have hG := continuous_piE_param isLaw1_g1E
      (F := fun p : (ℝ × ℝ) × (Fin q → ℝ) => F (clamp p.1.1, Fin.cons p.1.2 p.2))
      (B := fun p : ℝ × ℝ => C * (1 + |p.2|) ^ m) (m := m)
      (hF.comp hcons)
      (continuous_const.mul ((continuous_const.add (continuous_abs.comp continuous_snd)).pow m))
      (fun _ => by positivity) fun p v => by
        have := hbd (clamp p.1) (hclamp_mem p.1) (Fin.cons p.2 v)
        rw [prodPoly_cons] at this; linarith
    have hM1_nn : 0 ≤ g1E (fun t => (1 + |t|) ^ m) :=
      g1E_nonneg (polyGrowth1_pow (polyGrowth1_add (polyGrowth1_const 1) polyGrowth1_abs) m)
        (fun _ => by positivity)
    have hclamp_int : rInt a b (fun t => g1E (fun x => piE g1E q (fun v => F (t, Fin.cons x v))))
        = rInt a b (fun t => g1E (fun x => piE g1E q (fun v => F (clamp t, Fin.cons x v)))) := by
      have hc1 :
        ContinuousOn (fun t =>
        g1E (fun x => piE g1E q (fun v => F (clamp t, Fin.cons x v)))) (Set.Icc a b) :=
        (continuous_g1E_param hG.1 continuous_const (fun _ => mul_nonneg (pow_nonneg hM1_nn q) hC)
          fun t x => by have := hG.2 (t, x); linarith).continuousOn
      have hc0 :
        ContinuousOn (fun t =>
        g1E (fun x => piE g1E q (fun v => F (t, Fin.cons x v)))) (Set.Icc a b) :=
        hc1.congr fun t ht => by dsimp only; rw [hclamp_eq t ht]
      have h1 := rInt_mono hab hc0 hc1 fun t ht => by rw [hclamp_eq t ht]
      have h2 := rInt_mono hab hc1 hc0 fun t ht => by rw [hclamp_eq t ht]
      linarith
    rw [hclamp_int, rInt_g1E_swap hab hG.1 (mul_nonneg (pow_nonneg hM1_nn q) hC)
      (fun t _ x => by have := hG.2 (t, x); linarith)]
    congr 1; ext x
    have hstep := rInt_gaussStdE_swap hab (q := q)
      (F := fun p : ℝ × (Fin q → ℝ) => F (clamp p.1, Fin.cons x p.2))
      (C := C * (1 + |x|) ^ m) (m := m)
      (hF.comp ((hclamp_cont.comp continuous_fst).prodMk
        (continuous_fin_cons continuous_const continuous_snd)))
      (by positivity) fun t _ v => by
        have := hbd (clamp t) (hclamp_mem t) (Fin.cons x v)
        rw [prodPoly_cons] at this; linarith
    unfold gaussStdE at hstep
    rw [hstep]
    congr 1; ext v
    have hfc : ContinuousOn (fun t => F (clamp t, Fin.cons x v)) (Set.Icc a b) :=
      (hF.comp (hclamp_cont.prodMk continuous_const)).continuousOn
    have hf0 : ContinuousOn (fun t => F (t, Fin.cons x v)) (Set.Icc a b) :=
      (hF.comp (continuous_id.prodMk continuous_const)).continuousOn
    have h1 := rInt_mono hab hfc hf0 fun t ht => by rw [hclamp_eq t ht]
    have h2 := rInt_mono hab hf0 hfc fun t ht => by rw [hclamp_eq t ht]
    linarith

/-- Derivative of `t ↦ (√(1 + 2t))⁻¹` for `t > -1/2`. -/
lemma hasDerivAt_inv_sqrt_one_add_two_mul {t : ℝ} (ht : 0 < 1 + 2 * t) :
    HasDerivAt (fun s : ℝ => (Real.sqrt (1 + 2 * s))⁻¹)
      (-((Real.sqrt (1 + 2 * t))⁻¹ ^ 3)) t := by
  let w : ℝ → ℝ := fun s => Real.sqrt (1 + 2 * s)
  have hwt : 0 < w t := Real.sqrt_pos.mpr ht
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let δ := min ((1 + 2 * t) / 4) (c * (w t) ^ 5 / 16)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
  have hsd : |s - t| < δ := by simpa [Real.dist_eq] using hs
  have hst : |s - t| < (1 + 2 * t) / 4 := lt_of_lt_of_le hsd (min_le_left _ _)
  have hs_pos : (1 + 2 * t) / 2 < 1 + 2 * s := by linarith [(abs_lt.mp hst).1]
  have hws : 0 < w s := Real.sqrt_pos.mpr (by linarith)
  have hw_sq_s : (w s) ^ 2 = 1 + 2 * s := Real.sq_sqrt (by linarith)
  have hw_sq_t : (w t) ^ 2 = 1 + 2 * t := Real.sq_sqrt (le_of_lt ht)
  have hdiff_w : w s - w t = 2 * (s - t) / (w s + w t) := by
    rw [eq_div_iff (by positivity : w s + w t ≠ 0)]
    have : (w s - w t) * (w s + w t) = (w s) ^ 2 - (w t) ^ 2 := by ring
    rw [this, hw_sq_s, hw_sq_t]; ring
  have hdiff_inv : (w s)⁻¹ - (w t)⁻¹ = -2 * (s - t) / (w s * w t * (w s + w t)) := by
    have : (w s)⁻¹ - (w t)⁻¹ = -(w s - w t) / (w s * w t) := by field_simp [hws.ne', hwt.ne']; ring
    rw [this, hdiff_w]; field_simp [hws.ne', hwt.ne', (show w s + w t ≠ 0 by positivity)]
  have hrem : (w s)⁻¹ - (w t)⁻¹ - (s - t) • (-((w t)⁻¹ ^ 3))
      = (s - t) * ((w s - w t) * (w s + 2 * w t) / (w s * (w t) ^ 3 * (w s + w t))) := by
    simp only [smul_eq_mul]
    rw [hdiff_inv]
    have hws_ne : w s ≠ 0 := hws.ne'
    have hwt_ne : w t ≠ 0 := hwt.ne'
    have hsum_ne : w s + w t ≠ 0 := by positivity
    field_simp [hws_ne, hwt_ne, hsum_ne]
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  change |(w s)⁻¹ - (w t)⁻¹ - (s - t) • (-((w t)⁻¹ ^ 3))| ≤ c * |s - t|
  rw [hrem, abs_mul]
  have hws_lb : w t / 2 ≤ w s := by
    have h1 : (w t / 2) ^ 2 ≤ (w s) ^ 2 := by rw [div_pow, hw_sq_t, hw_sq_s]; linarith
    nlinarith [hws, hwt]
  have hws_ub : w s ≤ 2 * w t := by
    have h1 : 1 + 2 * s ≤ 4 * (1 + 2 * t) := by linarith [(abs_lt.mp hst).2]
    have h2 : (w s) ^ 2 ≤ (2 * w t) ^ 2 := by rw [mul_pow, hw_sq_s, hw_sq_t]; linarith
    nlinarith [hws, hwt]
  have hfactor : |(w s - w t) * (w s + 2 * w t) / (w s * (w t) ^ 3 * (w s + w t))| ≤ c := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < w s + 2 * w t),
      abs_of_pos (by positivity : 0 < w s * (w t) ^ 3 * (w s + w t))]
    have hnum_w : |w s - w t| ≤ 2 * |s - t| / w t := by
      rw [hdiff_w, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by positivity : 0 < w s + w t)]
      exact div_le_div_of_nonneg_left (by positivity) hwt (by linarith)
    have hnum_q : w s + 2 * w t ≤ 4 * w t := by linarith
    have hnum : |w s - w t| * (w s + 2 * w t) ≤ 8 * |s - t| := by
      have hmul := mul_le_mul hnum_w hnum_q (by positivity) (by positivity)
      have hsimp : (2 * |s - t| / w t) * (4 * w t) = 8 * |s - t| := by
        field_simp [hwt.ne']; ring
      linarith
    have hden : (w t) ^ 5 / 2 ≤ w s * (w t) ^ 3 * (w s + w t) := by
      have h1 : (w t / 2) * (w t) ^ 3 * (w t) ≤ w s * (w t) ^ 3 * (w s + w t) := by
        have ha : (w t / 2) * (w t) ^ 3 ≤ w s * (w t) ^ 3 :=
          mul_le_mul_of_nonneg_right hws_lb (by positivity)
        exact mul_le_mul ha (by linarith) (by positivity) (by positivity)
      linarith [show (w t / 2) * (w t) ^ 3 * w t = (w t) ^ 5 / 2 by ring]
    have hst_c : |s - t| ≤ c * (w t) ^ 5 / 16 := le_of_lt (lt_of_lt_of_le hsd (min_le_right _ _))
    calc
      |w s - w t| * (w s + 2 * w t) / (w s * (w t) ^ 3 * (w s + w t))
          ≤ (8 * |s - t|) / ((w t) ^ 5 / 2) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 16 * |s - t| / (w t) ^ 5 := by field_simp [hwt.ne']; ring
      _ ≤ c := by
            rw [div_le_iff₀ (by positivity : 0 < (w t) ^ 5)]
            linarith
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hfactor (abs_nonneg _)

/-- Exact Laplace integral `rInt 0 T (fun t => expR (-t * s)) = (1 - expR (-T * s)) / s` (`s > 0`,
`T ≥ 0`). -/
lemma rInt_exp_neg_mul {s T : ℝ} (hs : 0 < s) (hT : 0 ≤ T) :
    rInt 0 T (fun t => expR (-t * s)) = (1 - expR (-T * s)) / s := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun τ => -(expR (-τ * s)) / s) (expR (-t * s)) t := by
    intro t
    have hlin : HasDerivAt (fun τ : ℝ => -τ * s) (-s) t := by
      have h1 := hasDerivAt_const_mul' (-s) (hasDerivAt_id t)
      have hfeq : (fun τ : ℝ => -s * id τ) = (fun τ : ℝ => -τ * s) := by ext τ; simp [id]; ring
      rw [hfeq] at h1
      simpa using h1
    have hexp : HasDerivAt (fun τ => expR (-τ * s)) (expR (-t * s) * -s) t := by
      simpa [Function.comp_def] using (hasDerivAt_expR (-t * s)).comp t hlin
    have hmul := hasDerivAt_const_mul' (-(s⁻¹)) hexp
    have heq : (fun τ => -(s⁻¹) * expR (-τ * s)) = (fun τ => -(expR (-τ * s)) / s) := by
      ext τ; ring
    rw [heq] at hmul
    convert hmul using 1
    field_simp [hs.ne']
  have hfc : Continuous (fun τ => -(expR (-τ * s)) / s) :=
    (continuous_expR.comp (continuous_neg.mul continuous_const)).neg.div_const s
  have hf'c : Continuous (fun τ => expR (-τ * s)) :=
    continuous_expR.comp (continuous_neg.mul continuous_const)
  rw [rInt_eq_sub_of_hasDerivAt hT hfc.continuousOn hf'c.continuousOn (fun t _ => hderiv t)]
  simp only [neg_zero, zero_mul, expR_zero]; ring

/-- Exact FTC upper bound `rInt 0 T (fun t => (√(1 + 2t))⁻¹ ^ q) ≤ 1 / (q - 2)` for `q ≥ 3, T ≥
0`. -/
lemma rInt_inv_sqrt_pow_le {q : ℕ} (hq : 3 ≤ q) {T : ℝ} (hT : 0 ≤ T) :
    rInt 0 T (fun t => ((Real.sqrt (1 + 2 * t))⁻¹) ^ q) ≤ 1 / ((q : ℝ) - 2) := by
  have hq2_pos : (0 : ℝ) < (q : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  let G : ℝ → ℝ := fun t => -(((Real.sqrt (1 + 2 * t))⁻¹) ^ (q - 2)) / ((q : ℝ) - 2)
  have hG_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      HasDerivAt G (((Real.sqrt (1 + 2 * t))⁻¹) ^ q) t := by
    intro t ht
    have h12t : 0 < 1 + 2 * t := by linarith [ht.1]
    have hd1 := hasDerivAt_inv_sqrt_one_add_two_mul h12t
    have hd2 : HasDerivAt (fun s => ((Real.sqrt (1 + 2 * s))⁻¹) ^ (q - 2))
        (((q - 2 : ℕ) : ℝ) * ((Real.sqrt (1 + 2 * t))⁻¹) ^ (q - 2 - 1)
          * -((Real.sqrt (1 + 2 * t))⁻¹) ^ 3) t :=
      (hasDerivAt_pow (q - 2) ((Real.sqrt (1 + 2 * t))⁻¹)).comp t hd1
    have hd3 := hasDerivAt_const_mul' (-(((q : ℝ) - 2)⁻¹)) hd2
    have hG_eq : (fun s => -(((q : ℝ) - 2)⁻¹) * ((Real.sqrt (1 + 2 * s))⁻¹) ^ (q - 2)) = G := by
      ext s; dsimp [G]; ring
    rw [hG_eq] at hd3
    convert hd3 using 1
    have hcast : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ q)]; norm_num
    have hexp_add : (q - 2 - 1) + 3 = q := by omega
    rw [hcast]
    have hpow_eq : ((Real.sqrt (1 + 2 * t))⁻¹) ^ (q - 2 - 1) * ((Real.sqrt (1 + 2 * t))⁻¹) ^ 3
        = ((Real.sqrt (1 + 2 * t))⁻¹) ^ q := by rw [← pow_add, hexp_add]
    have hcalc : -((q : ℝ) - 2)⁻¹ * (((q : ℝ) - 2) * ((Real.sqrt (1 + 2 * t))⁻¹) ^ (q - 2 - 1)
        * -((Real.sqrt (1 + 2 * t))⁻¹) ^ 3)
        = ((Real.sqrt (1 + 2 * t))⁻¹) ^ (q - 2 - 1) * ((Real.sqrt (1 + 2 * t))⁻¹) ^ 3 := by
      field_simp [hq2_pos.ne']
    rw [hcalc, hpow_eq]
  have hwc : ContinuousOn (fun s : ℝ => (Real.sqrt (1 + 2 * s))⁻¹) (Set.Icc 0 T) :=
    (Real.continuous_sqrt.comp
      (continuous_const.add (continuous_const.mul continuous_id))).continuousOn.inv₀
      (fun s hs => ne_of_gt (Real.sqrt_pos.mpr (by change 0 < 1 + 2 * s; linarith [hs.1])))
  have hGc : ContinuousOn G (Set.Icc 0 T) := ((hwc.pow (q - 2)).neg).div_const _
  have hfc : ContinuousOn (fun t : ℝ => ((Real.sqrt (1 + 2 * t))⁻¹) ^ q) (Set.Icc 0 T) := hwc.pow q
  rw [rInt_eq_sub_of_hasDerivAt hT hGc hfc hG_deriv]
  dsimp [G]
  simp only [mul_zero, add_zero, Real.sqrt_one, inv_one, one_pow]
  have hTnn : 0 ≤ ((Real.sqrt (1 + 2 * T))⁻¹) ^ (q - 2) / ((q : ℝ) - 2) := by positivity
  linarith [show -(((Real.sqrt (1 + 2 * T))⁻¹) ^ (q - 2)) / ((q : ℝ) - 2) - -1 / ((q : ℝ) - 2)
    = 1 / ((q : ℝ) - 2) - ((Real.sqrt (1 + 2 * T))⁻¹) ^ (q - 2) / ((q : ℝ) - 2) by ring]

/-- Laplace-transform inverse chi-squared bound:
    for `q ≥ 3` and `ε > 0`, `E_{G ~ N(0, I_q)}[(ε + ‖G‖₂² )⁻¹] ≤ 1 / (q - 2)`. -/
lemma gaussStdE_inv_eps_add_sqNorm_le {q : ℕ} (hq : 3 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    gaussStdE q (fun u => (ε + sqNorm u)⁻¹) ≤ 1 / ((q : ℝ) - 2) := by
  have hpg_inv : PolyGrowth q (fun u => (ε + sqNorm u)⁻¹) := by
    refine ⟨(continuous_const.add continuous_sqNorm).inv₀
      (fun u => ne_of_gt (by change 0 < ε + sqNorm u; linarith [sqNorm_nonneg u])),
      ε⁻¹, 0, by positivity, fun u => ?_⟩
    rw [prodPoly_zero, mul_one, abs_of_pos (inv_pos.mpr (by linarith [sqNorm_nonneg u]))]
    exact inv_anti₀ hε (by linarith [sqNorm_nonneg u])
  have hbound_T : ∀ T : ℝ, 0 ≤ T →
      gaussStdE q (fun u => (ε + sqNorm u)⁻¹) ≤ 1 / ((q : ℝ) - 2) + expR (-T * ε) / ε := by
    intro T hT
    have hF_cont : Continuous (fun p : ℝ × (Fin q → ℝ) => expR (-p.1 * (ε + sqNorm p.2))) :=
      continuous_expR.comp
        (continuous_fst.neg.mul (continuous_const.add (continuous_sqNorm.comp continuous_snd)))
    have hF_swap : Continuous (fun p : (Fin q → ℝ) × ℝ => expR (-p.2 * (ε + sqNorm p.1))) :=
      hF_cont.comp (continuous_snd.prodMk continuous_fst)
    have hF_bd : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ u : Fin q → ℝ,
        |expR (-t * (ε + sqNorm u))| ≤ 1 * prodPoly 0 u := by
      intro t ht u
      rw [prodPoly_zero, mul_one, abs_of_pos (expR_pos _)]
      have hneg : -t * (ε + sqNorm u) ≤ 0 := by
        have h1 : 0 ≤ ε + sqNorm u := by linarith [sqNorm_nonneg u]
        nlinarith [ht.1]
      simpa [expR_zero] using monotone_expR hneg
    have hpg_rInt : PolyGrowth q (fun u => rInt 0 T (fun t => expR (-t * (ε + sqNorm u)))) := by
      refine ⟨continuous_rInt_param (F :=
        fun p : (Fin q → ℝ) × ℝ => expR (-p.2 * (ε + sqNorm p.1))) hT hF_swap,
        T, 0, hT, fun u => ?_⟩
      rw [prodPoly_zero, mul_one]
      have hfu : ContinuousOn (fun t => expR (-t * (ε + sqNorm u))) (Set.Icc 0 T) :=
        (hF_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
      calc
        |rInt 0 T (fun t => expR (-t * (ε + sqNorm u)))|
            ≤ rInt 0 T (fun t => |expR (-t * (ε + sqNorm u))|) := abs_rInt_le hT hfu
        _ ≤ rInt 0 T (fun _ => 1) :=
              rInt_mono hT (continuous_abs.comp_continuousOn hfu) continuousOn_const
                (fun t ht => by simpa [prodPoly_zero] using hF_bd t ht u)
        _ = T := by rw [rInt_const]; ring
    have hpt_le : ∀ u : Fin q → ℝ,
        (ε + sqNorm u)⁻¹ ≤ rInt 0 T (fun t => expR (-t * (ε + sqNorm u))) + expR (-T * ε) / ε := by
      intro u
      have hs : 0 < ε + sqNorm u := by linarith [sqNorm_nonneg u]
      rw [rInt_exp_neg_mul hs hT]
      have hexp_le : expR (-T * (ε + sqNorm u)) ≤ expR (-T * ε) :=
        monotone_expR (by nlinarith [sqNorm_nonneg u])
      have hdiv_le : expR (-T * (ε + sqNorm u)) / (ε + sqNorm u) ≤ expR (-T * ε) / ε :=
        div_le_div₀ (le_of_lt (expR_pos _)) hexp_le hε (by linarith [sqNorm_nonneg u])
      have hident : (ε + sqNorm u)⁻¹ = (1 - expR (-T * (ε + sqNorm u))) / (ε + sqNorm u)
          + expR (-T * (ε + sqNorm u)) / (ε + sqNorm u) := by
        field_simp [hs.ne']; ring
      linarith
    have hmono : gaussStdE q (fun u => (ε + sqNorm u)⁻¹)
        ≤ gaussStdE q (fun u => rInt 0 T (fun t => expR (-t * (ε + sqNorm u)))) +
          expR (-T * ε) / ε := by
      unfold gaussStdE
      have h := piE_mono isLaw1_g1E hpg_inv (polyGrowth_add hpg_rInt (polyGrowth_const _)) hpt_le
      rwa [piE_add isLaw1_g1E hpg_rInt (polyGrowth_const _), piE_const isLaw1_g1E] at h
    have hswap := rInt_gaussStdE_swap hT hF_cont zero_le_one hF_bd
    have heval : ∀ t ∈ Set.Icc (0 : ℝ) T,
        gaussStdE q (fun u => expR (-t * (ε + sqNorm u))) ≤ ((Real.sqrt (1 + 2 * t))⁻¹) ^ q := by
      intro t ht
      have hfactor : (fun u : Fin q → ℝ => expR (-t * (ε + sqNorm u)))
          = (fun u => expR (-t * ε) * ∏ i : Fin q, expR (-t * (u i) ^ 2)) := by
        ext u
        have hsum_exp : ∀ (s : Finset (Fin q)),
            expR (∑ i ∈ s, (-t * (u i) ^ 2)) = ∏ i ∈ s, expR (-t * (u i) ^ 2) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp [expR_zero]
          | insert a s has ih => rw [Finset.sum_insert has, Finset.prod_insert has, expR_add, ih]
        rw [← hsum_exp Finset.univ, ← expR_add]
        congr 1; unfold sqNorm; rw [← Finset.mul_sum]; ring
      have hpg_f : ∀ i : Fin q, PolyGrowth1 (fun x : ℝ => expR (-t * x ^ 2)) := fun _ =>
        ⟨continuous_expR.comp (continuous_const.mul (continuous_id.pow 2)), 1, 0, zero_le_one,
          fun x => by
            rw [pow_zero, mul_one, abs_of_pos (expR_pos _)]
            simpa [expR_zero] using monotone_expR (show -t * x ^ 2 ≤
              0 by nlinarith [ht.1, sq_nonneg x])⟩
      have hpg_prod : PolyGrowth q (fun u : Fin q → ℝ => ∏ i : Fin q, expR (-t * (u i) ^ 2)) :=
        ⟨continuous_finsetProd _ fun i _ => (hpg_f i).1.comp (continuous_apply i),
          1, 0, zero_le_one, fun u => by
            rw [prodPoly_zero, mul_one, Finset.abs_prod]
            calc
              ∏ i : Fin q, |expR (-t * (u i) ^ 2)| ≤ ∏ _i : Fin q, (1 : ℝ) :=
                Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => by
                  rw [abs_of_pos (expR_pos _)]
                  simpa [expR_zero] using monotone_expR
                    (show -t * (u i) ^ 2 ≤ 0 by nlinarith [ht.1, sq_nonneg (u i)])
              _ = 1 := by simp⟩
      unfold gaussStdE
      rw [hfactor, piE_const_mul isLaw1_g1E _ hpg_prod, piE_prod isLaw1_g1E _ hpg_f]
      simp only [g1E_exp_neg_mul_sq ht.1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hle1 : expR (-t * ε) ≤ 1 := by
        simpa [expR_zero] using monotone_expR (by nlinarith [ht.1] : -t * ε ≤ 0)
      have hpow_nn : 0 ≤ ((Real.sqrt (1 + 2 * t))⁻¹) ^ q := by positivity
      nlinarith
    have hc_lhs :
      ContinuousOn (fun t => gaussStdE q (fun u => expR (-t * (ε + sqNorm u)))) (Set.Icc 0 T) := by
      let clamp : ℝ → ℝ := fun t => max 0 (min T t)
      have hclamp_cont : Continuous clamp :=
        continuous_const.max (continuous_const.min continuous_id)
      have hclamp_mem : ∀ t : ℝ, clamp t ∈ Set.Icc 0 T :=
        fun t => ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
      have hclamp_eq : ∀ t ∈ Set.Icc 0 T, clamp t = t := fun t ht => by
        dsimp [clamp]; rw [min_eq_right ht.2, max_eq_right ht.1]
      have hc_all := (continuous_piE_param isLaw1_g1E
        (F := fun p : ℝ × (Fin q → ℝ) => expR (-clamp p.1 * (ε + sqNorm p.2)))
        (B := fun _ => (1 : ℝ)) (m := 0)
        (hF_cont.comp ((hclamp_cont.comp continuous_fst).prodMk continuous_snd))
        continuous_const (fun _ => zero_le_one)
        (fun t u => hF_bd (clamp t) (hclamp_mem t) u)).1
      exact hc_all.continuousOn.congr fun t ht =>
        by unfold gaussStdE; dsimp only; rw [hclamp_eq t ht]
    have hwc : ContinuousOn (fun s : ℝ => (Real.sqrt (1 + 2 * s))⁻¹) (Set.Icc 0 T) :=
      (Real.continuous_sqrt.comp
        (continuous_const.add (continuous_const.mul continuous_id))).continuousOn.inv₀
        (fun s hs => ne_of_gt (Real.sqrt_pos.mpr (by change 0 < 1 + 2 * s; linarith [hs.1])))
    have hrInt_le := rInt_mono (g := fun t : ℝ => ((Real.sqrt (1 + 2 * t))⁻¹) ^ q)
      hT hc_lhs (hwc.pow q) heval
    have hftc := rInt_inv_sqrt_pow_le hq hT
    linarith
  by_contra hlt
  push Not at hlt
  set gap : ℝ := gaussStdE q (fun u => (ε + sqNorm u)⁻¹) - 1 / ((q : ℝ) - 2)
  have hgap : 0 < gap := by dsimp [gap]; linarith
  let T : ℝ := 2 / (gap * ε ^ 2)
  have hTpos : 0 < T := by positivity
  have h1 := hbound_T T (le_of_lt hTpos)
  have hexp := expR_neg_le_div_pow (mul_pos hTpos hε) 1
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at hexp
  have hexp' : expR (-T * ε) ≤ 1 / (T * ε) := by
    have : -(T * ε) = -T * ε := by ring
    rwa [← this]
  have hdiv : expR (-T * ε) / ε ≤ gap / 2 := by
    calc
      expR (-T * ε) / ε ≤ (1 / (T * ε)) / ε := div_le_div_of_nonneg_right hexp' (le_of_lt hε)
      _ = gap / 2 := by dsimp [T]; field_simp [hgap.ne', hε.ne']
  dsimp [gap] at hdiv
  linarith

/-! ## Section 4: Data Expectation API & Part 1 Lower Bound (`1 ≤ k ≤ p / 4`, all `λ > 0`) -/

/-- Separable polynomial growth predicate on the full data space `(X, θ, z)`. -/
def DataPolyGrowth (n p : ℕ)
    (f : (Fin n → Fin p → ℝ) → (Fin p → ℝ) → (Fin n → ℝ) → ℝ) : Prop :=
  Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin p → ℝ) × (Fin n → ℝ) => f q.1 q.2.1 q.2.2) ∧
    ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧
      ∀ X θ z, |f X θ z| ≤ C * matProdPoly m X * prodPoly m θ * prodPoly m z

lemma dataPolyGrowth_const {n p : ℕ} (c : ℝ) : DataPolyGrowth n p (fun _ _ _ => c) :=
  ⟨continuous_const, |c|, 0, abs_nonneg c, fun X θ z => by simp [matProdPoly, prodPoly_zero]⟩

lemma dataPolyGrowth_add {n p : ℕ}
    {f g : (Fin n → Fin p → ℝ) → (Fin p → ℝ) → (Fin n → ℝ) → ℝ}
    (hf : DataPolyGrowth n p f) (hg : DataPolyGrowth n p g) :
    DataPolyGrowth n p (fun X θ z => f X θ z + g X θ z) := by
  rcases hf with ⟨hfc, Cf, mf, hCf, hbf⟩
  rcases hg with ⟨hgc, Cg, mg, hCg, hbg⟩
  let M := max mf mg
  refine ⟨hfc.add hgc, Cf + Cg, M, add_nonneg hCf hCg, fun X θ z => ?_⟩
  have h1 : matProdPoly mf X * prodPoly mf θ * prodPoly mf z
      ≤ matProdPoly M X * prodPoly M θ * prodPoly M z := by
    have ha := matProdPoly_mono (le_max_left mf mg) X
    have hb := prodPoly_mono (le_max_left mf mg) θ
    have hc := prodPoly_mono (le_max_left mf mg) z
    have h12 := mul_le_mul ha hb (prodPoly_nonneg mf θ) (matProdPoly_nonneg M X)
    exact mul_le_mul h12 hc (prodPoly_nonneg mf z)
      (mul_nonneg (matProdPoly_nonneg M X) (prodPoly_nonneg M θ))
  have h2 : matProdPoly mg X * prodPoly mg θ * prodPoly mg z
      ≤ matProdPoly M X * prodPoly M θ * prodPoly M z := by
    have ha := matProdPoly_mono (le_max_right mf mg) X
    have hb := prodPoly_mono (le_max_right mf mg) θ
    have hc := prodPoly_mono (le_max_right mf mg) z
    have h12 := mul_le_mul ha hb (prodPoly_nonneg mg θ) (matProdPoly_nonneg M X)
    exact mul_le_mul h12 hc (prodPoly_nonneg mg z)
      (mul_nonneg (matProdPoly_nonneg M X) (prodPoly_nonneg M θ))
  have hf' : |f X θ z| ≤ Cf * (matProdPoly M X * prodPoly M θ * prodPoly M z) := by
    have := mul_le_mul_of_nonneg_left h1 hCf
    linarith [hbf X θ z]
  have hg' : |g X θ z| ≤ Cg * (matProdPoly M X * prodPoly M θ * prodPoly M z) := by
    have := mul_le_mul_of_nonneg_left h2 hCg
    linarith [hbg X θ z]
  have htri := abs_add_le (f X θ z) (g X θ z)
  linarith

lemma dataPolyGrowth_mul {n p : ℕ}
    {f g : (Fin n → Fin p → ℝ) → (Fin p → ℝ) → (Fin n → ℝ) → ℝ}
    (hf : DataPolyGrowth n p f) (hg : DataPolyGrowth n p g) :
    DataPolyGrowth n p (fun X θ z => f X θ z * g X θ z) := by
  rcases hf with ⟨hfc, Cf, mf, hCf, hbf⟩
  rcases hg with ⟨hgc, Cg, mg, hCg, hbg⟩
  refine ⟨hfc.mul hgc, Cf * Cg, mf + mg, mul_nonneg hCf hCg, fun X θ z => ?_⟩
  rw [abs_mul, matProdPoly_add, prodPoly_add, prodPoly_add]
  have hnn : 0 ≤ Cf * matProdPoly mf X * prodPoly mf θ * prodPoly mf z :=
    mul_nonneg (mul_nonneg (mul_nonneg hCf (matProdPoly_nonneg mf X)) (prodPoly_nonneg mf θ))
      (prodPoly_nonneg mf z)
  have hmul := mul_le_mul (hbf X θ z) (hbg X θ z) (abs_nonneg _) hnn
  linarith

lemma dataPolyGrowth_const_mul {n p : ℕ} (c : ℝ)
    {f : (Fin n → Fin p → ℝ) → (Fin p → ℝ) → (Fin n → ℝ) → ℝ} (hf : DataPolyGrowth n p f) :
    DataPolyGrowth n p (fun X θ z => c * f X θ z) :=
  dataPolyGrowth_mul (dataPolyGrowth_const c) hf

lemma dataPolyGrowth_sub {n p : ℕ}
    {f g : (Fin n → Fin p → ℝ) → (Fin p → ℝ) → (Fin n → ℝ) → ℝ}
    (hf : DataPolyGrowth n p f) (hg : DataPolyGrowth n p g) :
    DataPolyGrowth n p (fun X θ z => f X θ z - g X θ z) := by
  simpa [sub_eq_add_neg] using dataPolyGrowth_add hf (dataPolyGrowth_const_mul (-1) hg)

lemma dataPolyGrowth_pow {n p : ℕ}
    {f : (Fin n → Fin p → ℝ) → (Fin p → ℝ) → (Fin n → ℝ) → ℝ} (hf : DataPolyGrowth n p f) (k : ℕ) :
    DataPolyGrowth n p (fun X θ z => (f X θ z) ^ k) := by
  induction k with
  | zero => simpa using dataPolyGrowth_const 1
  | succ k ih => simpa [pow_succ] using dataPolyGrowth_mul ih hf

lemma dataPolyGrowth_finset_sum {n p : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin n → Fin p → ℝ) → (Fin p → ℝ) → (Fin n → ℝ) → ℝ)
    (hf : ∀ i ∈ s, DataPolyGrowth n p (f i)) :
    DataPolyGrowth n p (fun X θ z => ∑ i ∈ s, f i X θ z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using dataPolyGrowth_const 0
  | insert a s has ih =>
    have ha := hf a (Finset.mem_insert_self a s)
    have hs := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun X θ z => ∑ i ∈ insert a s, f i X θ z)
        = (fun X θ z => f a X θ z + ∑ i ∈ s, f i X θ z) := by
      ext X θ z; exact Finset.sum_insert has
    rw [heq]; exact dataPolyGrowth_add ha hs

lemma dataPolyGrowth_neg_noise {n p : ℕ}
    {f : (Fin n → Fin p → ℝ) → (Fin p → ℝ) → (Fin n → ℝ) → ℝ} (hf : DataPolyGrowth n p f) :
    DataPolyGrowth n p (fun X θ z => f X θ (-z)) := by
  rcases hf with ⟨hfc, C, m, hC, hbd⟩
  refine ⟨hfc.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
    ((continuous_snd.comp continuous_snd).neg))), C, m, hC, fun X θ z => ?_⟩
  simpa [prodPoly_neg] using hbd X θ (-z)

lemma dataPolyGrowth_comp_perm {n p : ℕ} (σ : Equiv.Perm (Fin n))
    {f : (Fin n → Fin p → ℝ) → (Fin p → ℝ) → (Fin n → ℝ) → ℝ} (hf : DataPolyGrowth n p f) :
    DataPolyGrowth n p (fun X θ z => f (X ∘ σ) θ (z ∘ σ)) := by
  rcases hf with ⟨hfc, C, m, hC, hbd⟩
  have hXc : Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin p → ℝ) × (Fin n → ℝ) => q.1 ∘ σ) :=
    continuous_pi fun i => (continuous_apply (σ i)).comp continuous_fst
  have hzc : Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin p → ℝ) × (Fin n → ℝ) => q.2.2 ∘ σ) :=
    continuous_pi fun i => (continuous_apply (σ i)).comp (continuous_snd.comp continuous_snd)
  refine ⟨hfc.comp (hXc.prodMk ((continuous_fst.comp continuous_snd).prodMk hzc)), C, m, hC,
    fun X θ z => ?_⟩
  simpa [matProdPoly_perm, prodPoly_perm] using hbd (X ∘ σ) θ (z ∘ σ)

/-- Slice helpers converting `DataPolyGrowth` to `PolyGrowth` and `MatPolyGrowth` across
expectations. -/
lemma polyGrowth_noise_slice {n p : ℕ}
    {f : (Fin n → Fin p → ℝ) → (Fin p → ℝ) → (Fin n → ℝ) → ℝ} (hf : DataPolyGrowth n p f)
    (X : Fin n → Fin p → ℝ) (θ : Fin p → ℝ) :
    PolyGrowth n (fun z => f X θ z) := by
  rcases hf with ⟨hfc, C, m, hC, hbd⟩
  refine ⟨hfc.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)),
    C * matProdPoly m X * prodPoly m θ, m,
    mul_nonneg (mul_nonneg hC (matProdPoly_nonneg m X)) (prodPoly_nonneg m θ), fun z => hbd X θ z⟩

lemma polyGrowth_signal_noiseE {n p : ℕ}
    {f : (Fin n → Fin p → ℝ) → (Fin p → ℝ) → (Fin n → ℝ) → ℝ} (hf : DataPolyGrowth n p f)
    (X : Fin n → Fin p → ℝ) :
    PolyGrowth p (fun θ => noiseE n (fun z => f X θ z)) := by
  rcases hf with ⟨hfc, C, m, hC, hbd⟩
  have hG := continuous_piE_param isLaw1_noise1E
    (F := fun q : (Fin p → ℝ) × (Fin n → ℝ) => f X q.1 q.2)
    (B := fun θ => C * matProdPoly m X * prodPoly m θ) (m := m)
    (hfc.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
    (continuous_const.mul (continuous_prodPoly m))
    (fun θ => mul_nonneg (mul_nonneg hC (matProdPoly_nonneg m X)) (prodPoly_nonneg m θ))
    (fun θ z => hbd X θ z)
  have hMn : 0 ≤ noise1E (fun t => (1 + |t|) ^ m) :=
    noise1E_nonneg (polyGrowth1_pow (polyGrowth1_add (polyGrowth1_const 1) polyGrowth1_abs) m)
      (fun _ => by positivity)
  refine ⟨hG.1, (noise1E (fun t => (1 + |t|) ^ m)) ^ n * (C * matProdPoly m X), m,
    mul_nonneg (pow_nonneg hMn n) (mul_nonneg hC (matProdPoly_nonneg m X)), fun θ => ?_⟩
  have h1 := hG.2 θ
  unfold noiseE; dsimp only at h1 ⊢; linarith

lemma matPolyGrowth_signalE_noiseE {n p : ℕ}
    {f : (Fin n → Fin p → ℝ) → (Fin p → ℝ) → (Fin n → ℝ) → ℝ} (hf : DataPolyGrowth n p f) :
    MatPolyGrowth n p (fun X => signalE p (fun θ => noiseE n (fun z => f X θ z))) := by
  rcases hf with ⟨hfc, C, m, hC, hbd⟩
  have hN := continuous_piE_param isLaw1_noise1E
    (F := fun q : ((Fin n → Fin p → ℝ) × (Fin p → ℝ)) × (Fin n → ℝ) => f q.1.1 q.1.2 q.2)
    (B := fun q => C * matProdPoly m q.1 * prodPoly m q.2) (m := m)
    (hfc.comp
      ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
    ((continuous_const.mul ((continuous_matProdPoly m).comp continuous_fst)).mul
      ((continuous_prodPoly m).comp continuous_snd))
    (fun q => mul_nonneg (mul_nonneg hC (matProdPoly_nonneg m q.1)) (prodPoly_nonneg m q.2))
    (fun q z => hbd q.1 q.2 z)
  have hMn : 0 ≤ noise1E (fun t => (1 + |t|) ^ m) :=
    noise1E_nonneg (polyGrowth1_pow (polyGrowth1_add (polyGrowth1_const 1) polyGrowth1_abs) m)
      (fun _ => by positivity)
  set Kn : ℝ := (noise1E (fun t => (1 + |t|) ^ m)) ^ n
  have hKn : 0 ≤ Kn := pow_nonneg hMn n
  have hS := continuous_piE_param isLaw1_g1E
    (F := fun q : (Fin n → Fin p → ℝ) × (Fin p → ℝ) => noiseE n (fun z => f q.1 (rhoVal • q.2) z))
    (B := fun X => Kn * C * ((1 + |rhoVal|) ^ m) ^ p * matProdPoly m X) (m := m)
    (hN.1.comp (continuous_fst.prodMk (continuous_snd.const_smul rhoVal)))
    (continuous_const.mul (continuous_matProdPoly m))
    (fun X => mul_nonneg (mul_nonneg (mul_nonneg hKn hC) (by positivity)) (matProdPoly_nonneg m X))
    fun X u => by
      have h1 := hN.2 (X, rhoVal • u)
      have h2 := prodPoly_smul_le m rhoVal u
      have h3 : Kn * (C * matProdPoly m X * prodPoly m (rhoVal • u))
          ≤ Kn * (C * matProdPoly m X * (((1 + |rhoVal|) ^ m) ^ p * prodPoly m u)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h2 (mul_nonneg hC (matProdPoly_nonneg m X))) hKn
      change |piE noise1E n (fun z => f X (rhoVal • u) z)| ≤ _
      linarith
  have hMg : 0 ≤ g1E (fun t => (1 + |t|) ^ m) :=
    g1E_nonneg (polyGrowth1_pow (polyGrowth1_add (polyGrowth1_const 1) polyGrowth1_abs) m)
      (fun _ => by positivity)
  refine ⟨hS.1, (g1E (fun t => (1 + |t|) ^ m)) ^ p * (Kn * C * ((1 + |rhoVal|) ^ m) ^ p), m,
    mul_nonneg (pow_nonneg hMg p) (mul_nonneg (mul_nonneg hKn hC) (by positivity)), fun X => ?_⟩
  change |piE g1E p (fun u => noiseE n (fun z => f X (rhoVal • u) z))| ≤ _
  have := hS.2 X; linarith

lemma dataE_const (n p : ℕ) (c : ℝ) : dataE n p (fun _ _ _ => c) = c := by
  unfold dataE signalE gaussStdE noiseE
  simp only [piE_const isLaw1_noise1E, piE_const isLaw1_g1E, designE_const]

lemma dataE_add {n p : ℕ}
    {f g : (Fin n → Fin p → ℝ) → (Fin p → ℝ) → (Fin n → ℝ) → ℝ}
    (hf : DataPolyGrowth n p f) (hg : DataPolyGrowth n p g) :
    dataE n p (fun X θ z => f X θ z + g X θ z) = dataE n p f + dataE n p g := by
  unfold dataE
  have h1 : ∀ X θ, noiseE n (fun z => f X θ z + g X θ z)
      = noiseE n (fun z => f X θ z) + noiseE n (fun z => g X θ z) := fun X θ =>
    piE_add isLaw1_noise1E (polyGrowth_noise_slice hf X θ) (polyGrowth_noise_slice hg X θ)
  have h2 : ∀ X, signalE p (fun θ => noiseE n (fun z => f X θ z + g X θ z))
      = signalE p (fun θ => noiseE n (fun z => f X θ z))
        + signalE p (fun θ => noiseE n (fun z => g X θ z)) := by
    intro X
    have hrew : (fun θ => noiseE n (fun z => f X θ z + g X θ z))
        = (fun θ => noiseE n (fun z => f X θ z) + noiseE n (fun z => g X θ z)) := funext (h1 X)
    rw [hrew]
    exact piE_add isLaw1_g1E (polyGrowth_comp_smul rhoVal (polyGrowth_signal_noiseE hf X))
      (polyGrowth_comp_smul rhoVal (polyGrowth_signal_noiseE hg X))
  have hrew2 : (fun X => signalE p (fun θ => noiseE n (fun z => f X θ z + g X θ z)))
      = (fun X => signalE p (fun θ => noiseE n (fun z => f X θ z))
          + signalE p (fun θ => noiseE n (fun z => g X θ z))) := funext h2
  rw [hrew2]
  exact designE_add (matPolyGrowth_signalE_noiseE hf) (matPolyGrowth_signalE_noiseE hg)

lemma dataE_const_mul {n p : ℕ} (c : ℝ)
    {f : (Fin n → Fin p → ℝ) → (Fin p → ℝ) → (Fin n → ℝ) → ℝ} (hf : DataPolyGrowth n p f) :
    dataE n p (fun X θ z => c * f X θ z) = c * dataE n p f := by
  unfold dataE
  have h1 : ∀ X θ, noiseE n (fun z => c * f X θ z) = c * noiseE n (fun z => f X θ z) := fun X θ =>
    piE_const_mul isLaw1_noise1E c (polyGrowth_noise_slice hf X θ)
  have h2 : ∀ X, signalE p (fun θ => noiseE n (fun z => c * f X θ z))
      = c * signalE p (fun θ => noiseE n (fun z => f X θ z)) := by
    intro X
    have hrew : (fun θ => noiseE n (fun z => c * f X θ z))
        = (fun θ => c * noiseE n (fun z => f X θ z)) := funext (h1 X)
    rw [hrew]
    exact piE_const_mul isLaw1_g1E c (polyGrowth_comp_smul rhoVal (polyGrowth_signal_noiseE hf X))
  have hrew2 : (fun X => signalE p (fun θ => noiseE n (fun z => c * f X θ z)))
      = (fun X => c * signalE p (fun θ => noiseE n (fun z => f X θ z))) := funext h2
  rw [hrew2]
  exact designE_const_mul c (matPolyGrowth_signalE_noiseE hf)

lemma dataE_sub {n p : ℕ}
    {f g : (Fin n → Fin p → ℝ) → (Fin p → ℝ) → (Fin n → ℝ) → ℝ}
    (hf : DataPolyGrowth n p f) (hg : DataPolyGrowth n p g) :
    dataE n p (fun X θ z => f X θ z - g X θ z) = dataE n p f - dataE n p g := by
  have h := dataE_add hf (dataPolyGrowth_const_mul (-1) hg)
  rw [dataE_const_mul (-1) hg] at h
  have heq : (fun X θ z => f X θ z - g X θ z) = (fun X θ z => f X θ z + (-1) * g X θ z) := by
    ext X θ z; ring
  rw [heq, h]; ring

lemma dataE_finset_sum {n p : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin n → Fin p → ℝ) → (Fin p → ℝ) → (Fin n → ℝ) → ℝ)
    (hf : ∀ i ∈ s, DataPolyGrowth n p (f i)) :
    dataE n p (fun X θ z => ∑ i ∈ s, f i X θ z) = ∑ i ∈ s, dataE n p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dataE_const]
  | insert a s has ih =>
    have ha := hf a (Finset.mem_insert_self a s)
    have hs := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun X θ z => ∑ i ∈ insert a s, f i X θ z)
        = (fun X θ z => f a X θ z + ∑ i ∈ s, f i X θ z) := by ext X θ z; exact Finset.sum_insert has
    rw [heq, dataE_add ha (dataPolyGrowth_finset_sum s f hs), ih hs, Finset.sum_insert has]

lemma dataE_mono {n p : ℕ}
    {f g : (Fin n → Fin p → ℝ) → (Fin p → ℝ) → (Fin n → ℝ) → ℝ}
    (hf : DataPolyGrowth n p f) (hg : DataPolyGrowth n p g) (hle : ∀ X θ z, f X θ z ≤ g X θ z) :
    dataE n p f ≤ dataE n p g := by
  unfold dataE
  refine designE_mono (matPolyGrowth_signalE_noiseE hf) (matPolyGrowth_signalE_noiseE hg) fun X =>
    ?_
  refine piE_mono isLaw1_g1E (polyGrowth_comp_smul rhoVal (polyGrowth_signal_noiseE hf X))
    (polyGrowth_comp_smul rhoVal (polyGrowth_signal_noiseE hg X)) fun u => ?_
  exact piE_mono isLaw1_noise1E (polyGrowth_noise_slice hf X (rhoVal • u))
    (polyGrowth_noise_slice hg X (rhoVal • u)) (fun z => hle X (rhoVal • u) z)

lemma dataE_nonneg {n p : ℕ}
    {f : (Fin n → Fin p → ℝ) → (Fin p → ℝ) → (Fin n → ℝ) → ℝ}
    (hf : DataPolyGrowth n p f) (hnn : ∀ X θ z, 0 ≤ f X θ z) : 0 ≤ dataE n p f := by
  simpa [dataE_const] using dataE_mono (dataPolyGrowth_const 0) hf hnn

lemma dataE_cauchy_schwarz {n p : ℕ}
    {f g : (Fin n → Fin p → ℝ) → (Fin p → ℝ) → (Fin n → ℝ) → ℝ}
    (hf : DataPolyGrowth n p f) (hg : DataPolyGrowth n p g) :
    (dataE n p (fun X θ z => f X θ z * g X θ z)) ^ 2
      ≤ dataE n p (fun X θ z => (f X θ z) ^ 2) * dataE n p (fun X θ z => (g X θ z) ^ 2) := by
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * dataE n p (fun X θ z => (f X θ z) ^ 2)
      - 2 * t * dataE n p (fun X θ z => f X θ z * g X θ z)
      + dataE n p (fun X θ z => (g X θ z) ^ 2) := by
    intro t
    have hnn :=
      dataE_nonneg (dataPolyGrowth_pow (dataPolyGrowth_sub (dataPolyGrowth_const_mul t hf) hg) 2)
      (fun _ _ _ => sq_nonneg _)
    have hexp : (fun X θ z => (t * f X θ z - g X θ z) ^ 2)
        = (fun X θ z => t ^ 2 * (f X θ z) ^ 2 - 2 * t * (f X θ z * g X θ z) + (g X θ z) ^ 2) := by
      ext X θ z; ring
    rw [hexp,
      dataE_add (dataPolyGrowth_sub (dataPolyGrowth_const_mul (t ^ 2) (dataPolyGrowth_pow hf 2))
        (dataPolyGrowth_const_mul (2 * t) (dataPolyGrowth_mul hf hg))) (dataPolyGrowth_pow hg 2),
      dataE_sub (dataPolyGrowth_const_mul (t ^ 2) (dataPolyGrowth_pow hf 2))
        (dataPolyGrowth_const_mul (2 * t) (dataPolyGrowth_mul hf hg)),
      dataE_const_mul _ (dataPolyGrowth_pow hf 2),
      dataE_const_mul _ (dataPolyGrowth_mul hf hg)] at hnn
    exact hnn
  set A := dataE n p (fun X θ z => (f X θ z) ^ 2)
  set B := dataE n p (fun X θ z => f X θ z * g X θ z)
  set C := dataE n p (fun X θ z => (g X θ z) ^ 2)
  have hA0 : 0 ≤ A := dataE_nonneg (dataPolyGrowth_pow hf 2) (fun _ _ _ => sq_nonneg _)
  by_cases hA : A = 0
  · have hlin : ∀ t : ℝ, 0 ≤ -2 * t * B + C := fun t => by
      have := hquad t; rw [hA, mul_zero, zero_sub] at this; linarith
    have hB0 : B = 0 := by
      by_contra hne
      have := hlin ((C + 1) / (2 * B))
      have hcalc : -2 * ((C + 1) / (2 * B)) * B = -(C + 1) := by field_simp [hne]
      linarith
    rw [hB0, hA]; norm_num
  · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
    have ht := hquad (B / A)
    have hcalc : (B / A) ^ 2 * A - 2 * (B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [hApos.ne']; ring
    rw [hcalc] at ht
    have := (div_nonneg_iff.mp ht).resolve_right (fun h => by linarith [h.2])
    linarith [this.1]

lemma dataE_neg_noise {n p : ℕ}
    {f : (Fin n → Fin p → ℝ) → (Fin p → ℝ) → (Fin n → ℝ) → ℝ} (hf : DataPolyGrowth n p f) :
    dataE n p (fun X θ z => f X θ (-z)) = dataE n p f := by
  unfold dataE
  congr 1; ext X; congr 1; ext θ
  exact piE_neg_arg isLaw1_noise1E (fun hg => noise1E_neg_arg hg) (polyGrowth_noise_slice hf X θ)

lemma dataE_perm {n p : ℕ} (σ : Equiv.Perm (Fin n))
    {f : (Fin n → Fin p → ℝ) → (Fin p → ℝ) → (Fin n → ℝ) → ℝ} (hf : DataPolyGrowth n p f) :
    dataE n p (fun X θ z => f (X ∘ σ) θ (z ∘ σ)) = dataE n p f := by
  unfold dataE
  have hinner : ∀ X θ,
    noiseE n (fun z => f (X ∘ σ) θ (z ∘ σ)) = noiseE n (fun z => f (X ∘ σ) θ z) :=
    fun X θ => piE_perm isLaw1_noise1E law1Swap_noise1E_noise1E σ
      (polyGrowth_noise_slice hf (X ∘ σ) θ)
  have hrew : (fun X => signalE p (fun θ => noiseE n (fun z => f (X ∘ σ) θ (z ∘ σ))))
      = (fun X => signalE p (fun θ => noiseE n (fun z => f (X ∘ σ) θ z))) := by
    ext X; congr 1; ext θ; exact hinner X θ
  rw [hrew]
  exact designE_perm σ (matPolyGrowth_signalE_noiseE hf)

lemma dataE_swap_X_theta {n p : ℕ}
    {f : (Fin n → Fin p → ℝ) → (Fin p → ℝ) → (Fin n → ℝ) → ℝ} (hf : DataPolyGrowth n p f) :
    dataE n p f = signalE p (fun θ => designE n p (fun X => noiseE n (fun z => f X θ z))) := by
  rcases hf with ⟨hfc, C, m, hC, hbd⟩
  have hN := continuous_piE_param isLaw1_noise1E
    (F := fun q : ((Fin n → Fin p → ℝ) × (Fin p → ℝ)) × (Fin n → ℝ) => f q.1.1 q.1.2 q.2)
    (B := fun q => C * matProdPoly m q.1 * prodPoly m q.2) (m := m)
    (hfc.comp
      ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
    ((continuous_const.mul ((continuous_matProdPoly m).comp continuous_fst)).mul
      ((continuous_prodPoly m).comp continuous_snd))
    (fun q => mul_nonneg (mul_nonneg hC (matProdPoly_nonneg m q.1)) (prodPoly_nonneg m q.2))
    (fun q z => hbd q.1 q.2 z)
  have hMn : 0 ≤ noise1E (fun t => (1 + |t|) ^ m) :=
    noise1E_nonneg (polyGrowth1_pow (polyGrowth1_add (polyGrowth1_const 1) polyGrowth1_abs) m)
      (fun _ => by positivity)
  set Kn : ℝ := (noise1E (fun t => (1 + |t|) ^ m)) ^ n
  have hKn : 0 ≤ Kn := pow_nonneg hMn n
  unfold dataE signalE gaussStdE
  refine designE_swap_piE isLaw1_g1E law1Swap_g1E_g1E
    (F := fun q : (Fin n → Fin p → ℝ) × (Fin p → ℝ) => noiseE n (fun z => f q.1 (rhoVal • q.2) z))
    (C := Kn * C * ((1 + |rhoVal|) ^ m) ^ p) (m := m)
    (hN.1.comp (continuous_fst.prodMk (continuous_snd.const_smul rhoVal)))
    (mul_nonneg (mul_nonneg hKn hC) (by positivity)) fun X u => ?_
  have h1 := hN.2 (X, rhoVal • u)
  have h2 := prodPoly_smul_le m rhoVal u
  have h3 : Kn * (C * matProdPoly m X * prodPoly m (rhoVal • u))
      ≤ Kn * (C * matProdPoly m X * (((1 + |rhoVal|) ^ m) ^ p * prodPoly m u)) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h2 (mul_nonneg hC (matProdPoly_nonneg m X))) hKn
  change |piE noise1E n (fun z => f X (rhoVal • u) z)| ≤ _
  linarith

/-! ### Polynomial Growth of `baseLearner`, `fullEnsemble`, and Risk Integrand -/

lemma sum_abs_responseVec_le {n p : ℕ} (I : Finset (Fin n))
    (X : Fin n → Fin p → ℝ) (θ : Fin p → ℝ) (z : Fin n → ℝ) :
    ∑ i ∈ I,
      |responseVec X θ z i| ≤ (2 * (n : ℝ)) * matProdPoly 1 X * prodPoly 1 θ * prodPoly 1 z := by
  have hterm : ∀ i : Fin n,
    |responseVec X θ z i| ≤ 2 * matProdPoly 1 X * prodPoly 1 θ * prodPoly 1 z := by
    intro i
    unfold responseVec
    have htri := abs_add_le (dot (X i) θ) (z i)
    have hd : |dot (X i) θ| ≤ matProdPoly 1 X * prodPoly 1 θ * prodPoly 1 z := by
      have h1 := abs_dot_le_prodPoly (X i) θ
      have h2 := prodPoly_row_le_matProdPoly 1 X i
      have h3 := one_le_prodPoly 1 z
      have h4 : prodPoly 1 (X i) * prodPoly 1 θ ≤ matProdPoly 1 X * prodPoly 1 θ :=
        mul_le_mul_of_nonneg_right h2 (prodPoly_nonneg 1 θ)
      have h5 : matProdPoly 1 X * prodPoly 1 θ ≤ matProdPoly 1 X * prodPoly 1 θ * prodPoly 1 z := by
        have hnn := mul_nonneg (matProdPoly_nonneg 1 X) (prodPoly_nonneg 1 θ)
        nlinarith
      linarith
    have hz : |z i| ≤ matProdPoly 1 X * prodPoly 1 θ * prodPoly 1 z := by
      have h1 := abs_apply_le_prodPoly_one z i
      have h2 := one_le_matProdPoly 1 X
      have h3 := one_le_prodPoly 1 θ
      have h4 : 1 ≤ matProdPoly 1 X * prodPoly 1 θ := by nlinarith
      have h5 : prodPoly 1 z ≤ matProdPoly 1 X * prodPoly 1 θ * prodPoly 1 z := by
        nlinarith [prodPoly_nonneg 1 z]
      linarith
    linarith
  calc
    ∑ i ∈ I, |responseVec X θ z i|
        ≤ ∑ _i ∈ I, (2 * matProdPoly 1 X * prodPoly 1 θ * prodPoly 1 z) :=
          Finset.sum_le_sum fun i _ => hterm i
    _ = (I.card : ℝ) * (2 * matProdPoly 1 X * prodPoly 1 θ * prodPoly 1 z) := by simp
    _ ≤ (n : ℝ) * (2 * matProdPoly 1 X * prodPoly 1 θ * prodPoly 1 z) := by
          have hcard : (I.card : ℝ) ≤ (n : ℝ) := by
            have : I.card ≤ n := by simpa using Finset.card_le_univ I
            exact_mod_cast this
          have hnn : 0 ≤ 2 * matProdPoly 1 X * prodPoly 1 θ * prodPoly 1 z :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (matProdPoly_nonneg 1 X))
              (prodPoly_nonneg 1 θ)) (prodPoly_nonneg 1 z)
          exact mul_le_mul_of_nonneg_right hcard hnn
    _ = (2 * (n : ℝ)) * matProdPoly 1 X * prodPoly 1 θ * prodPoly 1 z := by ring


end SolveAll.SubaggingOptimalSubsampleSize
end

end

end Papers.subagging_optimal_k
