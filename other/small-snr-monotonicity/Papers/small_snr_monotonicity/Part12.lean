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

public import Papers.small_snr_monotonicity.Part11

/-!
# Noise-Induced Spectral Outliers and Non-Monotonicity in SNR for High-Dimensional Mixture Models
(Part 12)

Part 12 of 17 of the Lean 4 formalization of Hexagon `2612.01055v1`.
-/

namespace Papers.small_snr_monotonicity

@[expose] public section

open Filter Topology
open scoped BigOperators Matrix
namespace SolveAll.SmallSNRMonotonicity
section EffectiveBulkTheory

/-- Rectangle 3: `∫_{-R}^R bulkS ⟨t, η⟩ / (t - z₀) dt → 2 i * cauchyConst * bulkS (z₀ + iη)`. -/
lemma bulkS_rect3_limit {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β η : ℝ} (hφ : 0 < φ) (hβ : 0 < β) (hη : 0 < η) {z₀ : Cx} (hz₀ : 0 < z₀.im) :
    let L : Cx := Cx.mk 0 (2 * cauchyConst) * bulkS p W φ β (z₀ + Cx.mk 0 η)
    Tendsto (fun R : ℝ =>
      (cRInt (-R) R (fun t => bulkS p W φ β ⟨t, η⟩ / (Cx.ofReal t - z₀))).re) atTop (𝓝 L.re) ∧
    Tendsto (fun R : ℝ =>
      (cRInt (-R) R (fun t => bulkS p W φ β ⟨t, η⟩ / (Cx.ofReal t - z₀))).im) atTop (𝓝 L.im) := by
  intro L
  have hcont_all := bulkS_and_deriv_continuousOn hp hp_sum hW_cont hW0 hW1 hφ hβ
  have htail_all := bulkS_tail_bounds hp hp_sum hW_cont hW0 hW1 hφ hβ
  let z0b : Cx := z₀.conj
  let Sη : Cx → Cx := fun w => bulkS p W φ β (w + Cx.mk 0 η)
  let Sη' : Cx → Cx := fun w => bulkS' p W φ β (w + Cx.mk 0 η)
  let H : Cx → Cx := fun w =>
    open Classical in
    if w = z₀ then Sη' z₀ + Sη z₀ / (z₀ - z0b)
    else (Sη w - Sη z₀) / (w - z₀) + Sη z₀ / (w - z0b)
  let H' : Cx → Cx := fun w =>
    (Sη' w * (w - z₀) - (Sη w - Sη z₀)) / (w - z₀) ^ 2 - Sη z₀ / (w - z0b) ^ 2
  have hS_re : ContinuousOn (fun q : ℝ × ℝ => (Sη ⟨q.1, q.2⟩).re) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (Sη ⟨q.1, q.2⟩).re) = fun q =>
      (bulkS p W φ β ⟨q.1, q.2 + η⟩).re := by
      ext q; dsimp only [Sη]; congr 2; ext <;> simp
    rw [heq]; exact continuousOn_comp_shift_snd hη hcont_all.1
  have hS_im : ContinuousOn (fun q : ℝ × ℝ => (Sη ⟨q.1, q.2⟩).im) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (Sη ⟨q.1, q.2⟩).im) = fun q =>
      (bulkS p W φ β ⟨q.1, q.2 + η⟩).im := by
      ext q; dsimp only [Sη]; congr 2; ext <;> simp
    rw [heq]; exact continuousOn_comp_shift_snd hη hcont_all.2.1
  have hS'_re : ContinuousOn (fun q : ℝ × ℝ => (Sη' ⟨q.1, q.2⟩).re) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (Sη' ⟨q.1, q.2⟩).re) = fun q =>
      (bulkS' p W φ β ⟨q.1, q.2 + η⟩).re := by
      ext q; dsimp only [Sη']; congr 2; ext <;> simp
    rw [heq]; exact continuousOn_comp_shift_snd hη hcont_all.2.2.1
  have hS'_im : ContinuousOn (fun q : ℝ × ℝ => (Sη' ⟨q.1, q.2⟩).im) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (Sη' ⟨q.1, q.2⟩).im) = fun q =>
      (bulkS' p W φ β ⟨q.1, q.2 + η⟩).im := by
      ext q; dsimp only [Sη']; congr 2; ext <;> simp
    rw [heq]; exact continuousOn_comp_shift_snd hη hcont_all.2.2.2
  -- Continuity of second term Sη z₀ / (w - z0b) on {0 ≤ q.2}
  have hdb_re : ContinuousOn (fun q : ℝ × ℝ => (Cx.mk q.1 q.2 - z0b).re) {q | 0 ≤ q.2} :=
    continuousOn_fst.sub continuousOn_const
  have hdb_im : ContinuousOn (fun q : ℝ × ℝ => (Cx.mk q.1 q.2 - z0b).im) {q | 0 ≤ q.2} :=
    continuousOn_snd.sub continuousOn_const
  have hdb_ns : ContinuousOn (fun q : ℝ × ℝ => (Cx.mk q.1 q.2 - z0b).normSq) {q | 0 ≤ q.2} :=
    (hdb_re.pow 2).add (hdb_im.pow 2)
  have hdb_ne : ∀ q : ℝ × ℝ, q ∈ {q : ℝ × ℝ | 0 ≤ q.2} → (Cx.mk q.1 q.2 - z0b).normSq ≠ 0 :=
    fun q hq => by
    have him : 0 < (Cx.mk q.1 q.2 - z0b).im := by
      dsimp only [z0b]; simp; linarith [Set.mem_ofPred_eq.mp hq]
    exact (Cx.normSq_pos fun h0 => by rw [h0, Cx.zero_im] at him; linarith).ne'
  have hT2_re : ContinuousOn (fun q : ℝ × ℝ => (Sη z₀ / (Cx.mk q.1 q.2 - z0b)).re) {q | 0 ≤ q.2} :=
    by
    have heq : (fun q : ℝ × ℝ => (Sη z₀ / (Cx.mk q.1 q.2 - z0b)).re) = fun q =>
        ((Sη z₀).re * (Cx.mk q.1 q.2 - z0b).re + (Sη z₀).im * (Cx.mk q.1 q.2 - z0b).im) /
          (Cx.mk q.1 q.2 - z0b).normSq := by
      ext q; exact Cx.div_re _ _
    rw [heq];
      exact ((continuousOn_const.mul hdb_re).add (continuousOn_const.mul hdb_im)).div hdb_ns hdb_ne
  have hT2_im : ContinuousOn (fun q : ℝ × ℝ => (Sη z₀ / (Cx.mk q.1 q.2 - z0b)).im) {q | 0 ≤ q.2} :=
    by
    have heq : (fun q : ℝ × ℝ => (Sη z₀ / (Cx.mk q.1 q.2 - z0b)).im) = fun q =>
        ((Sη z₀).im * (Cx.mk q.1 q.2 - z0b).re - (Sη z₀).re * (Cx.mk q.1 q.2 - z0b).im) /
          (Cx.mk q.1 q.2 - z0b).normSq := by
      ext q; exact Cx.div_im _ _
    rw [heq];
      exact ((continuousOn_const.mul hdb_re).sub (continuousOn_const.mul hdb_im)).div hdb_ns hdb_ne
  -- Continuity of first term Q(w) := if w = z₀ then Sη' z₀ else (Sη w - Sη z₀) / (w - z₀) on {0 ≤
  -- q.2}
  let Q : Cx → Cx := fun w => open Classical in if w = z₀ then Sη' z₀ else (Sη w - Sη z₀) / (w - z₀)
  have hQ_cont : ContinuousOn (fun q : ℝ × ℝ => (Q ⟨q.1, q.2⟩).re) {q | 0 ≤ q.2} ∧
      ContinuousOn (fun q : ℝ × ℝ => (Q ⟨q.1, q.2⟩).im) {q | 0 ≤ q.2} := by
    have hd_re :
      ContinuousOn (fun q : ℝ × ℝ => (Cx.mk q.1 q.2 - z₀).re) ({q | 0 ≤ q.2} \ {(z₀.re, z₀.im)}) :=
      continuousOn_fst.sub continuousOn_const
    have hd_im :
      ContinuousOn (fun q : ℝ × ℝ => (Cx.mk q.1 q.2 - z₀).im) ({q | 0 ≤ q.2} \ {(z₀.re, z₀.im)}) :=
      continuousOn_snd.sub continuousOn_const
    have hd_ns :
      ContinuousOn (fun q : ℝ × ℝ =>
      (Cx.mk q.1 q.2 - z₀).normSq) ({q | 0 ≤ q.2} \ {(z₀.re, z₀.im)}) :=
      (hd_re.pow 2).add (hd_im.pow 2)
    have hd_ne : ∀ q : ℝ × ℝ, q ∈ ({q : ℝ × ℝ | 0 ≤ q.2} \ {(z₀.re, z₀.im)}) →
      (Cx.mk q.1 q.2 - z₀).normSq ≠ 0 := fun q hq =>
      (Cx.normSq_pos fun h0 => by
        have hmk : Cx.mk q.1 q.2 = z₀ := sub_eq_zero.mp h0
        exact hq.2
          (Set.mem_singleton_iff.mpr (Prod.ext (congrArg Cx.re hmk) (congrArg Cx.im hmk)))).ne'
    have hQoff_re :
      ContinuousOn (fun q : ℝ × ℝ => ((Sη ⟨q.1, q.2⟩ - Sη z₀) / (Cx.mk q.1 q.2 - z₀)).re)
        ({q | 0 ≤ q.2} \ {(z₀.re, z₀.im)}) := by
      have heq : (fun q : ℝ × ℝ => ((Sη ⟨q.1, q.2⟩ - Sη z₀) / (Cx.mk q.1 q.2 - z₀)).re) = fun q =>
          (((Sη ⟨q.1, q.2⟩).re - (Sη z₀).re) * (Cx.mk q.1 q.2 - z₀).re +
           ((Sη ⟨q.1, q.2⟩).im - (Sη z₀).im) *
             (Cx.mk q.1 q.2 - z₀).im) / (Cx.mk q.1 q.2 - z₀).normSq := by
        ext q; exact Cx.div_re _ _
      rw [heq]
      exact (((hS_re.mono Set.sdiff_subset).sub continuousOn_const).mul hd_re |>.add
        (((hS_im.mono Set.sdiff_subset).sub continuousOn_const).mul hd_im)).div hd_ns hd_ne
    have hQoff_im :
      ContinuousOn (fun q : ℝ × ℝ => ((Sη ⟨q.1, q.2⟩ - Sη z₀) / (Cx.mk q.1 q.2 - z₀)).im)
        ({q | 0 ≤ q.2} \ {(z₀.re, z₀.im)}) := by
      have heq : (fun q : ℝ × ℝ => ((Sη ⟨q.1, q.2⟩ - Sη z₀) / (Cx.mk q.1 q.2 - z₀)).im) = fun q =>
          (((Sη ⟨q.1, q.2⟩).im - (Sη z₀).im) * (Cx.mk q.1 q.2 - z₀).re -
           ((Sη ⟨q.1, q.2⟩).re - (Sη z₀).re) *
             (Cx.mk q.1 q.2 - z₀).im) / (Cx.mk q.1 q.2 - z₀).normSq := by
        ext q; exact Cx.div_im _ _
      rw [heq]
      exact (((hS_im.mono Set.sdiff_subset).sub continuousOn_const).mul hd_re |>.sub
        (((hS_re.mono Set.sdiff_subset).sub continuousOn_const).mul hd_im)).div hd_ns hd_ne
    have hpt : ∀ q₀ : ℝ × ℝ, 0 ≤ q₀.2 →
        ContinuousWithinAt (fun q : ℝ × ℝ => (Q ⟨q.1, q.2⟩).re) {q | 0 ≤ q.2} q₀ ∧
        ContinuousWithinAt (fun q : ℝ × ℝ => (Q ⟨q.1, q.2⟩).im) {q | 0 ≤ q.2} q₀ := by
      intro q₀ hq₀
      by_cases hqz : q₀ = (z₀.re, z₀.im)
      · subst hqz
        have hd0 := hasCxDerivAt_shift (c := Cx.mk 0 η)
          (bulkS_hasCxDerivAt hp hp_sum hW_cont hW0 hW1 hφ hβ (z := z₀ + Cx.mk 0 η) (by
            simp; linarith))
        have hQ_at : ∀ ε > 0, ∃ δ > 0, ∀ q : ℝ × ℝ, dist q (z₀.re, z₀.im) < δ →
          (Q ⟨q.1, q.2⟩ - Q z₀).abs < ε := by
          intro ε hε
          obtain ⟨δ, hδ, hδp⟩ := hd0 (ε / 2) (by positivity)
          refine ⟨δ / 2, by positivity, fun q hq => ?_⟩
          have hdz : (Cx.mk q.1 q.2 - z₀).abs < δ := by
            have hle : (Cx.mk q.1 q.2 - z₀).abs ≤ 2 * dist q (z₀.re, z₀.im) := by
              rw [Cx.abs, Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
              unfold Cx.normSq; simp only [Cx.sub_re, Cx.sub_im]
              have h1 : |q.1 - z₀.re| ≤ dist q (z₀.re, z₀.im) := by
                rw [← Real.dist_eq]; exact le_max_left _ _
              have h2 : |q.2 - z₀.im| ≤ dist q (z₀.re, z₀.im) := by
                rw [← Real.dist_eq]; exact le_max_right _ _
              have s1 : (q.1 - z₀.re) ^ 2 ≤ dist q (z₀.re, z₀.im) ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
              have s2 : (q.2 - z₀.im) ^ 2 ≤ dist q (z₀.re, z₀.im) ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
              nlinarith
            linarith
          by_cases heq : Cx.mk q.1 q.2 = z₀
          · rw [heq, sub_self, show (0 : Cx).abs = 0 by simp [Cx.abs, Cx.normSq]]; exact hε
          · have hne : Cx.mk q.1 q.2 - z₀ ≠ 0 := sub_ne_zero.mpr heq
            have hQ1 : Q ⟨q.1, q.2⟩ = (Sη ⟨q.1, q.2⟩ - Sη z₀) / (Cx.mk q.1 q.2 - z₀) := by
              dsimp only [Q]; exact ite_eq_right heq
            have hQ2 : Q z₀ = Sη' z₀ := by dsimp only [Q]; exact ite_eq_left rfl
            rw [hQ1, hQ2]
            have hrew : (Sη ⟨q.1, q.2⟩ - Sη z₀) / (Cx.mk q.1 q.2 - z₀) - Sη' z₀ =
                (Sη ⟨q.1, q.2⟩ - Sη z₀ - Sη' z₀ * (Cx.mk q.1 q.2 - z₀)) / (Cx.mk q.1 q.2 - z₀) := by
              field_simp [hne]
            rw [hrew, Cx.abs_div]
            have hb := hδp ⟨q.1, q.2⟩ hdz
            have hpos : 0 < (Cx.mk q.1 q.2 - z₀).abs := Cx.abs_pos hne
            calc _ ≤ (ε / 2 * (Cx.mk q.1 q.2 - z₀).abs) / (Cx.mk q.1 q.2 - z₀).abs :=
                  div_le_div_of_nonneg_right hb hpos.le
              _ = ε / 2 := by field_simp [hpos.ne']
              _ < ε := by linarith
        constructor
        · rw [Metric.continuousWithinAt_iff]
          intro ε hε
          obtain ⟨δ, hδ, hq⟩ := hQ_at ε hε
          refine ⟨δ, hδ, fun q _ hd => ?_⟩
          rw [Real.dist_eq, ← Cx.sub_re]
          exact (Cx.abs_re_le _).trans_lt (hq q hd)
        · rw [Metric.continuousWithinAt_iff]
          intro ε hε
          obtain ⟨δ, hδ, hq⟩ := hQ_at ε hε
          refine ⟨δ, hδ, fun q _ hd => ?_⟩
          rw [Real.dist_eq, ← Cx.sub_im]
          exact (Cx.abs_im_le _).trans_lt (hq q hd)
      · have hopen : IsOpen ({q : ℝ × ℝ | q ≠ (z₀.re, z₀.im)}) := isOpen_ne
        have hnhds : ({q : ℝ × ℝ | q ≠ (z₀.re, z₀.im)}) ∈ 𝓝 q₀ := hopen.mem_nhds hqz
        have hmem_diff : q₀ ∈ {q : ℝ × ℝ | 0 ≤ q.2} \ {(z₀.re, z₀.im)} :=
          ⟨hq₀, fun h => hqz (Set.mem_singleton_iff.mp h)⟩
        have hsub_nhds : ({q : ℝ × ℝ | 0 ≤ q.2} \ {(z₀.re, z₀.im)}) ∈ 𝓝[{q | 0 ≤ q.2}] q₀ := by
          rw [mem_nhdsWithin]
          exact ⟨{q | q ≠ (z₀.re, z₀.im)}, hopen, hqz, fun q hq =>
            ⟨hq.2, fun h => hq.1 (Set.mem_singleton_iff.mp h)⟩⟩
        have hcongr : ∀ q ∈ {q : ℝ × ℝ | 0 ≤ q.2} \ {(z₀.re, z₀.im)},
            Q ⟨q.1, q.2⟩ = (Sη ⟨q.1, q.2⟩ - Sη z₀) / (Cx.mk q.1 q.2 - z₀) := fun q hq => by
          dsimp only [Q]
          refine ite_eq_right fun heq =>
            hq.2 (Set.mem_singleton_iff.mpr (Prod.ext (congrArg Cx.re heq) (congrArg Cx.im heq)))
        constructor
        · have hc := (hQoff_re q₀ hmem_diff).mono_of_mem_nhdsWithin hsub_nhds
          refine hc.congr_of_eventuallyEq ?_ (by rw [hcongr q₀ hmem_diff])
          filter_upwards [hsub_nhds] with q hq; rw [hcongr q hq]
        · have hc := (hQoff_im q₀ hmem_diff).mono_of_mem_nhdsWithin hsub_nhds
          refine hc.congr_of_eventuallyEq ?_ (by rw [hcongr q₀ hmem_diff])
          filter_upwards [hsub_nhds] with q hq; rw [hcongr q hq]
    exact ⟨fun q hq => (hpt q hq).1, fun q hq => (hpt q hq).2⟩
  have hHre : ContinuousOn (fun q : ℝ × ℝ => (H ⟨q.1, q.2⟩).re) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (H ⟨q.1, q.2⟩).re) = fun q =>
      (Q ⟨q.1, q.2⟩).re + (Sη z₀ / (Cx.mk q.1 q.2 - z0b)).re := by
      ext q; dsimp only [H, Q]; split_ifs with h
      · rw [h]; rfl
      · rfl
    rw [heq]; exact hQ_cont.1.add hT2_re
  have hHim : ContinuousOn (fun q : ℝ × ℝ => (H ⟨q.1, q.2⟩).im) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (H ⟨q.1, q.2⟩).im) = fun q =>
      (Q ⟨q.1, q.2⟩).im + (Sη z₀ / (Cx.mk q.1 q.2 - z0b)).im := by
      ext q; dsimp only [H, Q]; split_ifs with h
      · rw [h]; rfl
      · rfl
    rw [heq]; exact hQ_cont.2.add hT2_im
  -- Continuity of H' off (z₀.re, z₀.im)
  set D_off : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 ≤ q.2} \ {(z₀.re, z₀.im)}
  have hH're_im : ContinuousOn (fun q : ℝ × ℝ => (H' ⟨q.1, q.2⟩).re) D_off ∧
      ContinuousOn (fun q : ℝ × ℝ => (H' ⟨q.1, q.2⟩).im) D_off := by
    have hdz0_re : ContinuousOn (fun q : ℝ × ℝ => (Cx.mk q.1 q.2 - z₀).re) D_off :=
      continuousOn_fst.sub continuousOn_const
    have hdz0_im : ContinuousOn (fun q : ℝ × ℝ => (Cx.mk q.1 q.2 - z₀).im) D_off :=
      continuousOn_snd.sub continuousOn_const
    have hdz0_ne : ∀ q ∈ D_off, (Cx.mk q.1 q.2 - z₀).normSq ≠ 0 := fun q hq =>
      (Cx.normSq_pos fun h0 => by
        have hmk : Cx.mk q.1 q.2 = z₀ := sub_eq_zero.mp h0
        exact hq.2
          (Set.mem_singleton_iff.mpr (Prod.ext (congrArg Cx.re hmk) (congrArg Cx.im hmk)))).ne'
    have hn1_re :
      ContinuousOn (fun q : ℝ × ℝ =>
      (Sη' ⟨q.1, q.2⟩ * (Cx.mk q.1 q.2 - z₀) - (Sη ⟨q.1, q.2⟩ - Sη z₀)).re) D_off :=
      (((hS'_re.mono Set.sdiff_subset).mul hdz0_re).sub
        ((hS'_im.mono Set.sdiff_subset).mul hdz0_im)).sub
        ((hS_re.mono Set.sdiff_subset).sub continuousOn_const)
    have hn1_im :
      ContinuousOn (fun q : ℝ × ℝ =>
      (Sη' ⟨q.1, q.2⟩ * (Cx.mk q.1 q.2 - z₀) - (Sη ⟨q.1, q.2⟩ - Sη z₀)).im) D_off :=
      (((hS'_re.mono Set.sdiff_subset).mul hdz0_im).add
        ((hS'_im.mono Set.sdiff_subset).mul hdz0_re)).sub
        ((hS_im.mono Set.sdiff_subset).sub continuousOn_const)
    have hsq0_re : ContinuousOn (fun q : ℝ × ℝ => ((Cx.mk q.1 q.2 - z₀) ^ 2).re) D_off := by
      have heq : (fun q : ℝ × ℝ => ((Cx.mk q.1 q.2 - z₀) ^ 2).re) = fun q =>
        (Cx.mk q.1 q.2 - z₀).re ^ 2 - (Cx.mk q.1 q.2 - z₀).im ^ 2 := by
        ext q; rw [sq]; simp [Cx.mul_re]; ring
      rw [heq]; exact (hdz0_re.pow 2).sub (hdz0_im.pow 2)
    have hsq0_im : ContinuousOn (fun q : ℝ × ℝ => ((Cx.mk q.1 q.2 - z₀) ^ 2).im) D_off := by
      have heq : (fun q : ℝ × ℝ => ((Cx.mk q.1 q.2 - z₀) ^ 2).im) = fun q =>
        2 * ((Cx.mk q.1 q.2 - z₀).re * (Cx.mk q.1 q.2 - z₀).im) := by
        ext q; rw [sq]; simp [Cx.mul_im]; ring
      rw [heq]; exact continuousOn_const.mul (hdz0_re.mul hdz0_im)
    have hsq0_ns := (hsq0_re.pow 2).add (hsq0_im.pow 2)
    have hsq0_ne : ∀ q ∈ D_off, ((Cx.mk q.1 q.2 - z₀) ^ 2).normSq ≠ 0 := fun q hq => by
      rw [sq, Cx.normSq_mul]; exact mul_ne_zero (hdz0_ne q hq) (hdz0_ne q hq)
    have hsqb_re : ContinuousOn (fun q : ℝ × ℝ => ((Cx.mk q.1 q.2 - z0b) ^ 2).re) D_off := by
      have heq : (fun q : ℝ × ℝ => ((Cx.mk q.1 q.2 - z0b) ^ 2).re) = fun q =>
        (Cx.mk q.1 q.2 - z0b).re ^ 2 - (Cx.mk q.1 q.2 - z0b).im ^ 2 := by
        ext q; rw [sq]; simp [Cx.mul_re]; ring
      rw [heq];
        exact ((hdb_re.mono Set.sdiff_subset).pow 2).sub ((hdb_im.mono Set.sdiff_subset).pow 2)
    have hsqb_im : ContinuousOn (fun q : ℝ × ℝ => ((Cx.mk q.1 q.2 - z0b) ^ 2).im) D_off := by
      have heq : (fun q : ℝ × ℝ => ((Cx.mk q.1 q.2 - z0b) ^ 2).im) = fun q =>
        2 * ((Cx.mk q.1 q.2 - z0b).re * (Cx.mk q.1 q.2 - z0b).im) := by
        ext q; rw [sq]; simp [Cx.mul_im]; ring
      rw [heq];
        exact continuousOn_const.mul
        ((hdb_re.mono Set.sdiff_subset).mul (hdb_im.mono Set.sdiff_subset))
    have hsqb_ns := (hsqb_re.pow 2).add (hsqb_im.pow 2)
    have hsqb_ne : ∀ q ∈ D_off, ((Cx.mk q.1 q.2 - z0b) ^ 2).normSq ≠ 0 := fun q hq => by
      rw [sq, Cx.normSq_mul]; exact mul_ne_zero (hdb_ne q hq.1) (hdb_ne q hq.1)
    constructor
    · have heq : (fun q : ℝ × ℝ => (H' ⟨q.1, q.2⟩).re) = fun q =>
          ((Sη' ⟨q.1, q.2⟩ * (Cx.mk q.1 q.2 - z₀) - (Sη ⟨q.1, q.2⟩ - Sη z₀)).re *
            ((Cx.mk q.1 q.2 - z₀) ^ 2).re +
           (Sη' ⟨q.1, q.2⟩ * (Cx.mk q.1 q.2 - z₀) - (Sη ⟨q.1, q.2⟩ - Sη z₀)).im *
             ((Cx.mk q.1 q.2 - z₀) ^ 2).im) /
            ((Cx.mk q.1 q.2 - z₀) ^ 2).normSq -
          ((Sη z₀).re * ((Cx.mk q.1 q.2 - z0b) ^ 2).re +
            (Sη z₀).im * ((Cx.mk q.1 q.2 - z0b) ^ 2).im) /
            ((Cx.mk q.1 q.2 - z0b) ^ 2).normSq := by
        ext q; dsimp only [H']; rw [Cx.sub_re, Cx.div_re, Cx.div_re]
      rw [heq]
      exact (((hn1_re.mul hsq0_re).add (hn1_im.mul hsq0_im)).div hsq0_ns hsq0_ne).sub
        (((continuousOn_const.mul hsqb_re).add (continuousOn_const.mul hsqb_im)).div hsqb_ns
          hsqb_ne)
    · have heq : (fun q : ℝ × ℝ => (H' ⟨q.1, q.2⟩).im) = fun q =>
          ((Sη' ⟨q.1, q.2⟩ * (Cx.mk q.1 q.2 - z₀) - (Sη ⟨q.1, q.2⟩ - Sη z₀)).im *
            ((Cx.mk q.1 q.2 - z₀) ^ 2).re -
           (Sη' ⟨q.1, q.2⟩ * (Cx.mk q.1 q.2 - z₀) - (Sη ⟨q.1, q.2⟩ - Sη z₀)).re *
             ((Cx.mk q.1 q.2 - z₀) ^ 2).im) /
            ((Cx.mk q.1 q.2 - z₀) ^ 2).normSq -
          ((Sη z₀).im * ((Cx.mk q.1 q.2 - z0b) ^ 2).re -
            (Sη z₀).re * ((Cx.mk q.1 q.2 - z0b) ^ 2).im) /
            ((Cx.mk q.1 q.2 - z0b) ^ 2).normSq := by
        ext q; dsimp only [H']; rw [Cx.sub_im, Cx.div_im, Cx.div_im]
      rw [heq]
      exact (((hn1_im.mul hsq0_re).sub (hn1_re.mul hsq0_im)).div hsq0_ns hsq0_ne).sub
        (((continuousOn_const.mul hsqb_re).sub (continuousOn_const.mul hsqb_im)).div hsqb_ns
          hsqb_ne)
  -- Complex derivative of H off (z₀.re, z₀.im)
  have hH_deriv : ∀ x y : ℝ, 0 ≤ y → (x, y) ≠ (z₀.re, z₀.im) → HasCxDerivAt H (H' ⟨x, y⟩) ⟨x, y⟩ :=
    by
    intro x y hy hne_pt
    have hne0 : Cx.mk x y - z₀ ≠ 0 := fun h0 => by
      have hmk : Cx.mk x y = z₀ := sub_eq_zero.mp h0
      exact hne_pt (Prod.ext (congrArg Cx.re hmk) (congrArg Cx.im hmk))
    have hneb : Cx.mk x y - z0b ≠ 0 := fun h0 => by
      have := congrArg Cx.im h0; dsimp only [z0b] at this; simp at this; linarith
    have hd_S : HasCxDerivAt (fun w => Sη w - Sη z₀) (Sη' ⟨x, y⟩) ⟨x, y⟩ := by
      have h1 := hasCxDerivAt_sub (hasCxDerivAt_shift (c := Cx.mk 0 η)
        (bulkS_hasCxDerivAt hp hp_sum hW_cont hW0 hW1 hφ hβ (by
          simp; linarith))) (hasCxDerivAt_const (Sη z₀) ⟨x, y⟩)
      simpa using h1
    have hd1 := hasCxDerivAt_div_sub hd_S hne0
    have hd2 := hasCxDerivAt_const_mul (Sη z₀) (hasCxDerivAt_inv_sub hneb)
    have hd_sum := hasCxDerivAt_add hd1 hd2
    intro ε hε
    obtain ⟨δ, hδ, hδp⟩ := hd_sum ε hε
    refine ⟨min δ ((Cx.mk x y - z₀).abs / 2), lt_min hδ (by
      positivity [Cx.abs_pos hne0]), fun w hw => ?_⟩
    have hw_ne : w ≠ z₀ := fun h0 => by
      rw [h0] at hw
      have h1 : (z₀ - Cx.mk x y).abs < (Cx.mk x y - z₀).abs / 2 := hw.trans_le (min_le_right _ _)
      rw [Cx.abs_sub_rev] at h1; linarith [Cx.abs_pos hne0]
    have hH_w : H w = (Sη w - Sη z₀) / (w - z₀) + Sη z₀ / (w - z0b) := by
      dsimp only [H]; exact ite_eq_right hw_ne
    have hH_xy : H ⟨x, y⟩ = (Sη ⟨x, y⟩ - Sη z₀) / (Cx.mk x y - z₀) + Sη z₀ / (Cx.mk x y - z0b) := by
      dsimp only [H]; exact ite_eq_right (sub_ne_zero.mp hne0)
    have hH'_eq : H' ⟨x, y⟩ =
      (Sη' ⟨x, y⟩ * (Cx.mk x y - z₀) - (Sη ⟨x, y⟩ - Sη z₀)) / (Cx.mk x y - z₀) ^ 2 +
        Sη z₀ * -((Cx.mk x y - z0b) ^ 2)⁻¹ := by dsimp only [H']; ring
    rw [hH_w, hH_xy, hH'_eq]
    exact hδp w (hw.trans_le (min_le_left _ _))
  -- Outer bound on H: |H w| ≤ (2 (1 + √φ) + 8 z₀.im |Sη z₀|) / R²
  set C₃ : ℝ := 2 * (1 + Real.sqrt φ) + 8 * z₀.im * (Sη z₀).abs
  have hH_bd : ∀ w : Cx, 0 ≤ w.im → ∀ R : ℝ, 2 * z₀.abs + 2 ≤ R → R ≤ w.abs →
    R ≤ (w + Cx.mk 0 η).abs →
      (H w).abs ≤ C₃ / R ^ 2 := by
    intro w hw R hR hwR hwηR
    have hRpos : 0 < R := by linarith [Cx.abs_nonneg z₀]
    have hd0 : R / 2 ≤ (w - z₀).abs := by linarith [Cx.abs_sub_abs_le w z₀]
    have hdb : R / 2 ≤ (w - z0b).abs := by
      have h1 :=
        Cx.abs_sub_abs_le w z0b; rw [show z0b.abs = z₀.abs from Cx.abs_conj z₀] at h1; linarith
    have hw_ne0 : w - z₀ ≠ 0 := Cx.abs_eq_zero.not.mp (ne_of_gt (by linarith))
    have hw_neb : w - z0b ≠ 0 := Cx.abs_eq_zero.not.mp (ne_of_gt (by linarith))
    have hH_eq : H w = Sη w / (w - z₀) + Sη z₀ * (z0b - z₀) / ((w - z0b) * (w - z₀)) := by
      have h1 : H w = (Sη w - Sη z₀) / (w - z₀) + Sη z₀ / (w - z0b) := by
        dsimp only [H]; exact ite_eq_right (sub_ne_zero.mp hw_ne0)
      rw [h1]; field_simp [hw_ne0, hw_neb]; ring
    rw [hH_eq]
    have htri := Cx.abs_add_le (Sη w / (w - z₀)) (Sη z₀ * (z0b - z₀) / ((w - z0b) * (w - z₀)))
    have hb1 : (Sη w / (w - z₀)).abs ≤ 2 * (1 + Real.sqrt φ) / R ^ 2 := by
      rw [Cx.abs_div]
      have hS := (htail_all.1 (w + Cx.mk 0 η) (by simp; linarith)).trans
        (div_le_div_of_nonneg_left (by positivity) hRpos hwηR)
      calc (Sη w).abs / (w - z₀).abs ≤ ((1 + Real.sqrt φ) / R) / (R / 2) :=
            div_le_div₀ (by positivity) hS (by positivity) hd0
        _ = 2 * (1 + Real.sqrt φ) / R ^ 2 := by field_simp [hRpos.ne']
    have hb2 : (Sη z₀ * (z0b - z₀) / ((w - z0b) * (w - z₀))).abs ≤
      8 * z₀.im * (Sη z₀).abs / R ^ 2 := by
      rw [Cx.abs_div, Cx.abs_mul, Cx.abs_mul]
      have hdiff_abs : (z0b - z₀).abs = 2 * z₀.im := by
        have heq : z0b - z₀ = Cx.mk 0 (-(2 * z₀.im)) := by
          dsimp only [z0b]; (ext <;> simp); ring
        rw [heq, Cx.abs, Cx.normSq];
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_add, neg_sq, Real.sqrt_sq (by linarith : 0 ≤ 2 * z₀.im)]
      rw [hdiff_abs]
      have hden : (R / 2) * (R / 2) ≤ (w - z0b).abs * (w - z₀).abs :=
        mul_le_mul hdb hd0 (by positivity) (Cx.abs_nonneg _)
      calc (Sη z₀).abs * (2 * z₀.im) / ((w - z0b).abs * (w - z₀).abs)
          ≤ (Sη z₀).abs * (2 * z₀.im) / ((R / 2) * (R / 2)) :=
            div_le_div_of_nonneg_left (mul_nonneg (Cx.abs_nonneg _) (by positivity)) (by
              positivity) hden
        _ = 8 * z₀.im * (Sη z₀).abs / R ^ 2 := by field_simp [hRpos.ne']; ring
    have hsum : 2 * (1 + Real.sqrt φ) / R ^ 2 + 8 * z₀.im * (Sη z₀).abs / R ^ 2 = C₃ / R ^ 2 := by
      dsimp only [C₃]; ring
    linarith
  have hrect :=
    cauchy_rect_bottom_tendsto_zero_off_point (H := H) (H' := H') (x₀ := z₀.re) (y₀ := z₀.im)
    (R_min := 2 * z₀.abs + 2) (C_bd := C₃) hz₀ (by positivity [Cx.abs_nonneg (Sη z₀)])
    hHre hHim hH're_im.1 hH're_im.2 hH_deriv fun R hR => by
      have hR_ge : 2 * z₀.abs + 2 ≤ R := ((le_max_right 1 _).trans (le_max_left _ _)).trans hR
      have hR_pos : 0 < R := by linarith [Cx.abs_nonneg z₀]
      refine ⟨fun x _ => hH_bd ⟨x, R⟩ hR_pos.le R hR_ge
          ((show R ≤ |(Cx.mk x R).im| by simp [abs_of_pos hR_pos]).trans (Cx.abs_im_le _))
          ((by
            simp only [Cx.add_im]; rw [abs_of_pos (by linarith)]; linarith
            : R ≤ |(Cx.mk x R + Cx.mk 0 η).im|).trans (Cx.abs_im_le _)),
        fun y hy => hH_bd ⟨R, y⟩ hy.1 R hR_ge
          ((show R ≤ |(Cx.mk R y).re| by simp [abs_of_pos hR_pos]).trans (Cx.abs_re_le _))
          ((show R ≤
            |(Cx.mk R y + Cx.mk 0 η).re| by simp [abs_of_pos hR_pos]).trans (Cx.abs_re_le _)),
        fun y hy => hH_bd ⟨-R, y⟩ hy.1 R hR_ge
          ((show R ≤ |(Cx.mk (-R) y).re| by simp [abs_of_pos hR_pos]).trans (Cx.abs_re_le _))
          ((show R ≤
            |(Cx.mk (-R) y + Cx.mk 0 η).re| by simp [abs_of_pos hR_pos]).trans (Cx.abs_re_le _))⟩
  -- Bottom edge: H ⟨t, 0⟩ = S ⟨t, η⟩ / (t - z₀) - (Cx.mk 0 2 * Sη z₀) * (z₀.im / ((t - z₀.re)² +
  -- z₀.im²))
  have hcauchy_z0 := hasImpInt_cauchy_kernel z₀.re hz₀
  have hbot_decomp : ∀ t : ℝ, H ⟨t, 0⟩ =
      bulkS p W φ β ⟨t, η⟩ / (Cx.ofReal t - z₀) -
      (Cx.mk 0 2 * Sη z₀) * Cx.ofReal (z₀.im / ((t - z₀.re) ^ 2 + z₀.im ^ 2)) := fun t => by
    have ht_ne0 : Cx.mk t 0 - z₀ ≠ 0 := fun h0 => by
      have := congrArg Cx.im h0; simp at this; linarith
    have ht_neb : Cx.mk t 0 - z0b ≠ 0 := fun h0 => by
      have := congrArg Cx.im h0; dsimp only [z0b] at this; simp at this; linarith
    have hH_t : H ⟨t, 0⟩ =
      (Sη ⟨t, 0⟩ - Sη z₀) / (Cx.ofReal t - z₀) + Sη z₀ / (Cx.ofReal t - z0b) := by
      dsimp only [H]; exact ite_eq_right (sub_ne_zero.mp ht_ne0)
    have hS_t : Sη ⟨t, 0⟩ = bulkS p W φ β ⟨t, η⟩ := by dsimp only [Sη]; congr 1; ext <;> simp
    have hprod : (Cx.ofReal t - z0b) * (Cx.ofReal t - z₀) =
      Cx.ofReal ((t - z₀.re) ^ 2 + z₀.im ^ 2) := by
      dsimp only [z0b]; ext <;> (simp; ring)
    have hdiff_z : z0b - z₀ = -Cx.mk 0 (2 * z₀.im) := by dsimp only [z0b]; (ext <;> simp); ring
    have hden_ne : Cx.ofReal ((t - z₀.re) ^ 2 + z₀.im ^ 2) ≠ 0 := fun h0 => by
      have := congrArg Cx.re h0; simp at this; nlinarith [sq_nonneg (t - z₀.re), sq_pos_of_pos hz₀]
    rw [hH_t, hS_t]
    have hstep : (bulkS p W φ β ⟨t, η⟩ - Sη z₀) / (Cx.ofReal t - z₀) + Sη z₀ / (Cx.ofReal t - z0b) =
        bulkS p W φ β ⟨t, η⟩ / (Cx.ofReal t - z₀) +
          Sη z₀ * (z0b - z₀) / ((Cx.ofReal t - z0b) * (Cx.ofReal t - z₀)) := by
      have h1 : Cx.ofReal t - z₀ ≠ 0 := ht_ne0
      have h2 : Cx.ofReal t - z0b ≠ 0 := ht_neb
      field_simp [h1, h2]; ring
    rw [hstep, hprod, hdiff_z, Cx.ofReal_div]
    have h2y : Cx.mk 0 (2 * z₀.im) = Cx.mk 0 2 * Cx.ofReal z₀.im := by ext <;> simp
    rw [h2y]; field_simp [hden_ne]; ring
  have hL_eq : L = (Cx.mk 0 2 * Sη z₀) * Cx.ofReal cauchyConst := by
    dsimp only [L, Sη]; ext <;> simp <;> ring
  have hR_split : ∀ R : ℝ, 0 < R →
      cRInt (-R) R (fun t => bulkS p W φ β ⟨t, η⟩ / (Cx.ofReal t - z₀)) =
      cRInt (-R) R (fun t => H ⟨t, 0⟩) +
      (Cx.mk 0 2 * Sη z₀) *
        Cx.ofReal (rInt (-R) R (fun t => z₀.im / ((t - z₀.re) ^ 2 + z₀.im ^ 2))) := by
    intro R hR
    have hHint1 : RIntegrable (fun t => (H ⟨t, 0⟩).re) (-R) R :=
      rIntegrable_of_continuousOn (by linarith) (continuousOn_slice_zero hHre)
    have hHint2 : RIntegrable (fun t => (H ⟨t, 0⟩).im) (-R) R :=
      rIntegrable_of_continuousOn (by linarith) (continuousOn_slice_zero hHim)
    have hc_int := hcauchy_z0.1 R hR
    have hof1 :
      RIntegrable (fun t => (Cx.ofReal (z₀.im / ((t - z₀.re) ^ 2 + z₀.im ^ 2))).re) (-R) R := hc_int
    have hof2 :
      RIntegrable (fun t => (Cx.ofReal (z₀.im / ((t - z₀.re) ^ 2 + z₀.im ^ 2))).im) (-R) R :=
      ⟨0, by simpa only [Cx.ofReal_im, zero_mul] using hasRInt_const (0 : ℝ) (-R) R⟩
    have hcm := cRInt_const_mul (Cx.mk 0 2 * Sη z₀) hof1 hof2
    have hc_of : cRInt (-R) R (fun t => Cx.ofReal (z₀.im / ((t - z₀.re) ^ 2 + z₀.im ^ 2))) =
        Cx.ofReal (rInt (-R) R (fun t => z₀.im / ((t - z₀.re) ^ 2 + z₀.im ^ 2))) := by
      ext
      · rfl
      · exact rInt_eq_of_hasRInt (by
          simpa only [Cx.ofReal_im, zero_mul] using hasRInt_const (0 : ℝ) (-R) R)
    rw [hc_of] at hcm
    have hadd := cRInt_add hHint1 hHint2
      (rIntegrable_of_continuousOn (by linarith) (by
        have hc : Continuous (fun t : ℝ => z₀.im / ((t - z₀.re) ^ 2 + z₀.im ^ 2)) :=
          continuous_const.div (((continuous_id.sub continuous_const).pow 2).add continuous_const)
            fun _ => ne_of_gt (by positivity)
        have heq :
          (fun t => ((Cx.mk 0 2 * Sη z₀) * Cx.ofReal (z₀.im / ((t - z₀.re) ^ 2 + z₀.im ^ 2))).re) =
            fun t => (Cx.mk 0 2 * Sη z₀).re * (z₀.im / ((t - z₀.re) ^ 2 + z₀.im ^ 2)) := by
          ext t; simp only [Cx.mul_re, Cx.ofReal_re, Cx.ofReal_im, mul_zero, sub_zero]
        rw [heq]; exact (continuous_const.mul hc).continuousOn))
      (rIntegrable_of_continuousOn (by linarith) (by
        have hc : Continuous (fun t : ℝ => z₀.im / ((t - z₀.re) ^ 2 + z₀.im ^ 2)) :=
          continuous_const.div (((continuous_id.sub continuous_const).pow 2).add continuous_const)
            fun _ => ne_of_gt (by positivity)
        have heq :
          (fun t => ((Cx.mk 0 2 * Sη z₀) * Cx.ofReal (z₀.im / ((t - z₀.re) ^ 2 + z₀.im ^ 2))).im) =
            fun t => (Cx.mk 0 2 * Sη z₀).im * (z₀.im / ((t - z₀.re) ^ 2 + z₀.im ^ 2)) := by
          ext t; simp only [Cx.mul_im, Cx.ofReal_re, Cx.ofReal_im, mul_zero, zero_add]
        rw [heq]; exact (continuous_const.mul hc).continuousOn))
    rw [hcm] at hadd
    rw [← hadd]
    congr 1; funext t; rw [hbot_decomp t]; ring
  constructor
  · have hlim : Tendsto (fun R : ℝ => (cRInt (-R) R (fun t => H ⟨t, 0⟩)).re +
        (Cx.mk 0 2 * Sη z₀).re * rInt (-R) R (fun t => z₀.im / ((t - z₀.re) ^ 2 + z₀.im ^ 2)))
        atTop (𝓝 (0 + (Cx.mk 0 2 * Sη z₀).re * cauchyConst)) :=
      hrect.1.add (hcauchy_z0.2.const_mul _)
    rw [zero_add] at hlim
    have hLre : L.re = (Cx.mk 0 2 * Sη z₀).re * cauchyConst := by rw [hL_eq]; simp
    rw [hLre]
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have := congrArg Cx.re (hR_split R hR)
    simpa using this.symm
  · have hlim : Tendsto (fun R : ℝ => (cRInt (-R) R (fun t => H ⟨t, 0⟩)).im +
        (Cx.mk 0 2 * Sη z₀).im * rInt (-R) R (fun t => z₀.im / ((t - z₀.re) ^ 2 + z₀.im ^ 2)))
        atTop (𝓝 (0 + (Cx.mk 0 2 * Sη z₀).im * cauchyConst)) :=
      hrect.2.add (hcauchy_z0.2.const_mul _)
    rw [zero_add] at hlim
    have hLim : L.im = (Cx.mk 0 2 * Sη z₀).im * cauchyConst := by rw [hL_eq]; simp
    rw [hLim]
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have := congrArg Cx.im (hR_split R hR)
    simpa using this.symm

/-- Exact Cauchy representation for `F_η`: `(bulkLawApprox η).stieltjes z₀ = bulkS (z₀ + iη)` on
`ℂ⁺`. -/
lemma bulkLawApprox_stieltjes_eq {C k : ℕ} {p : Fin k →
  ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β η : ℝ} (hφ : 0 < φ) (hβ : 0 < β) (hη : 0 < η) {z₀ : Cx} (hz₀ : 0 < z₀.im) :
    (bulkLawApprox hp hp_sum hW_cont hW0 hW1 hφ hβ hη).stieltjes z₀ =
      bulkS p W φ β (z₀ + Cx.mk 0 η) := by
  let Fη := bulkLawApprox hp hp_sum hW_cont hW0 hW1 hφ hβ hη
  let pη : ℝ → ℝ := fun t => cauchyConst⁻¹ * (bulkS p W φ β ⟨t, η⟩).im
  -- Step 1: Subtract Rectangle 2 (conj) from Rectangle 3 and divide by 2 i * cauchyConst
  have h2 := bulkS_rect2_conj_zero hp hp_sum hW_cont hW0 hW1 hφ hβ hη hz₀
  have h3 := bulkS_rect3_limit hp hp_sum hW_cont hW0 hW1 hφ hβ hη hz₀
  have hcont_all := bulkS_and_deriv_continuousOn hp hp_sum hW_cont hW0 hW1 hφ hβ
  have hS_cont : Continuous (fun t : ℝ => (bulkS p W φ β ⟨t, η⟩).re) ∧
      Continuous (fun t : ℝ => (bulkS p W φ β ⟨t, η⟩).im) :=
    ⟨continuous_slice_snd hη hcont_all.1, continuous_slice_snd hη hcont_all.2.1⟩
  have hpη_cont : Continuous pη := continuous_const.mul hS_cont.2
  have hinv_cont : Continuous (fun t : ℝ => ((Cx.ofReal t - z₀)⁻¹).re) ∧
      Continuous (fun t : ℝ => ((Cx.ofReal t - z₀)⁻¹).im) := by
    have hd : Continuous (fun t : ℝ => (t - z₀.re) ^ 2 + z₀.im ^ 2) :=
      ((continuous_id.sub continuous_const).pow 2).add continuous_const
    have hne : ∀ t : ℝ, (t - z₀.re) ^ 2 + z₀.im ^ 2 ≠ 0 := fun t => ne_of_gt (by positivity)
    constructor
    · have heq : (fun t : ℝ => ((Cx.ofReal t - z₀)⁻¹).re) = fun t =>
        (t - z₀.re) / ((t - z₀.re) ^ 2 + z₀.im ^ 2) := by
        ext t; simp [Cx.inv_re, Cx.normSq]
      rw [heq]; exact (continuous_id.sub continuous_const).div hd hne
    · have heq : (fun t : ℝ => ((Cx.ofReal t - z₀)⁻¹).im) = fun t =>
        z₀.im / ((t - z₀.re) ^ 2 + z₀.im ^ 2) := by
        ext t; simp [Cx.inv_im, Cx.normSq]
      rw [heq]; exact continuous_const.div hd hne
  have hS_div_int : ∀ R : ℝ, 0 < R →
      RIntegrable (fun t => (bulkS p W φ β ⟨t, η⟩ / (Cx.ofReal t - z₀)).re) (-R) R ∧
      RIntegrable (fun t => (bulkS p W φ β ⟨t, η⟩ / (Cx.ofReal t - z₀)).im) (-R) R ∧
      RIntegrable (fun t => ((bulkS p W φ β ⟨t, η⟩).conj / (Cx.ofReal t - z₀)).re) (-R) R ∧
      RIntegrable (fun t => ((bulkS p W φ β ⟨t, η⟩).conj / (Cx.ofReal t - z₀)).im) (-R) R :=
        fun R hR => by
    have hc1 : Continuous (fun t => (bulkS p W φ β ⟨t, η⟩ / (Cx.ofReal t - z₀)).re) := by
      have heq : (fun t => (bulkS p W φ β ⟨t, η⟩ / (Cx.ofReal t - z₀)).re) = fun t =>
          (bulkS p W φ β ⟨t, η⟩).re * ((Cx.ofReal t - z₀)⁻¹).re -
            (bulkS p W φ β ⟨t, η⟩).im * ((Cx.ofReal t - z₀)⁻¹).im := by
        ext t; change (bulkS p W φ β ⟨t, η⟩ * (Cx.ofReal t - z₀)⁻¹).re = _; rfl
      rw [heq]; exact (hS_cont.1.mul hinv_cont.1).sub (hS_cont.2.mul hinv_cont.2)
    have hc2 : Continuous (fun t => (bulkS p W φ β ⟨t, η⟩ / (Cx.ofReal t - z₀)).im) := by
      have heq : (fun t => (bulkS p W φ β ⟨t, η⟩ / (Cx.ofReal t - z₀)).im) = fun t =>
          (bulkS p W φ β ⟨t, η⟩).re * ((Cx.ofReal t - z₀)⁻¹).im +
            (bulkS p W φ β ⟨t, η⟩).im * ((Cx.ofReal t - z₀)⁻¹).re := by
        ext t; change (bulkS p W φ β ⟨t, η⟩ * (Cx.ofReal t - z₀)⁻¹).im = _; rfl
      rw [heq]; exact (hS_cont.1.mul hinv_cont.2).add (hS_cont.2.mul hinv_cont.1)
    have hc3 : Continuous (fun t => ((bulkS p W φ β ⟨t, η⟩).conj / (Cx.ofReal t - z₀)).re) := by
      have heq : (fun t => ((bulkS p W φ β ⟨t, η⟩).conj / (Cx.ofReal t - z₀)).re) = fun t =>
          (bulkS p W φ β ⟨t, η⟩).re * ((Cx.ofReal t - z₀)⁻¹).re -
            (-(bulkS p W φ β ⟨t, η⟩).im) * ((Cx.ofReal t - z₀)⁻¹).im := by
        ext t; change ((bulkS p W φ β ⟨t, η⟩).conj * (Cx.ofReal t - z₀)⁻¹).re = _; rfl
      rw [heq]; exact (hS_cont.1.mul hinv_cont.1).sub (hS_cont.2.neg.mul hinv_cont.2)
    have hc4 : Continuous (fun t => ((bulkS p W φ β ⟨t, η⟩).conj / (Cx.ofReal t - z₀)).im) := by
      have heq : (fun t => ((bulkS p W φ β ⟨t, η⟩).conj / (Cx.ofReal t - z₀)).im) = fun t =>
          (bulkS p W φ β ⟨t, η⟩).re * ((Cx.ofReal t - z₀)⁻¹).im +
            (-(bulkS p W φ β ⟨t, η⟩).im) * ((Cx.ofReal t - z₀)⁻¹).re := by
        ext t; change ((bulkS p W φ β ⟨t, η⟩).conj * (Cx.ofReal t - z₀)⁻¹).im = _; rfl
      rw [heq]; exact (hS_cont.1.mul hinv_cont.2).add (hS_cont.2.neg.mul hinv_cont.1)
    exact ⟨rIntegrable_of_continuousOn (by linarith) hc1.continuousOn,
      rIntegrable_of_continuousOn (by linarith) hc2.continuousOn,
      rIntegrable_of_continuousOn (by linarith) hc3.continuousOn,
      rIntegrable_of_continuousOn (by linarith) hc4.continuousOn⟩
  have hpη_lim : Tendsto (fun R : ℝ => rInt (-R) R (fun t => pη t * ((Cx.ofReal t - z₀)⁻¹).re))
        atTop (𝓝 (bulkS p W φ β (z₀ + Cx.mk 0 η)).re) ∧
      Tendsto (fun R : ℝ => rInt (-R) R (fun t => pη t * ((Cx.ofReal t - z₀)⁻¹).im))
        atTop (𝓝 (bulkS p W φ β (z₀ + Cx.mk 0 η)).im) := by
    have hdiff_id : ∀ R : ℝ, 0 < R →
        cRInt (-R) R (fun t => bulkS p W φ β ⟨t, η⟩ / (Cx.ofReal t - z₀)) -
        cRInt (-R) R (fun t => (bulkS p W φ β ⟨t, η⟩).conj / (Cx.ofReal t - z₀)) =
        Cx.mk 0 (2 * cauchyConst) *
          cRInt (-R) R (fun t => Cx.ofReal (pη t) * (Cx.ofReal t - z₀)⁻¹) := fun R hR => by
      have hi := hS_div_int R hR
      rw [← cRInt_sub hi.1 hi.2.1 hi.2.2.1 hi.2.2.2,
        ← cRInt_const_mul (Cx.mk 0 (2 * cauchyConst))
          (rIntegrable_of_continuousOn (by linarith) (by
            have heq : (fun t => (Cx.ofReal (pη t) * (Cx.ofReal t - z₀)⁻¹).re) = fun t =>
              pη t * ((Cx.ofReal t - z₀)⁻¹).re := by ext t; simp
            rw [heq]; exact (hpη_cont.mul hinv_cont.1).continuousOn))
          (rIntegrable_of_continuousOn (by linarith) (by
            have heq : (fun t => (Cx.ofReal (pη t) * (Cx.ofReal t - z₀)⁻¹).im) = fun t =>
              pη t * ((Cx.ofReal t - z₀)⁻¹).im := by ext t; simp
            rw [heq]; exact (hpη_cont.mul hinv_cont.2).continuousOn))]
      congr 1; funext t
      have hsub : bulkS p W φ β ⟨t, η⟩ / (Cx.ofReal t - z₀) -
        (bulkS p W φ β ⟨t, η⟩).conj / (Cx.ofReal t - z₀) =
          (bulkS p W φ β ⟨t, η⟩ - (bulkS p W φ β ⟨t, η⟩).conj) * (Cx.ofReal t - z₀)⁻¹ := by
        rw [div_eq_mul_inv, div_eq_mul_inv, ← sub_mul]
      have hpair : bulkS p W φ β ⟨t, η⟩ - (bulkS p W φ β ⟨t, η⟩).conj =
          Cx.mk 0 (2 * cauchyConst) * Cx.ofReal (pη t) := by
        ext
        · simp [Cx.conj]
        · simp only [Cx.sub_im, Cx.conj_im, Cx.mul_im, Cx.ofReal_re, Cx.ofReal_im, mul_zero,
            zero_add, sub_neg_eq_add, pη]
          field_simp [cauchyConst_pos.ne']; ring
      rw [hsub, ← mul_assoc, hpair]
    have hsub_re := h3.1.sub h2.1; rw [sub_zero] at hsub_re
    have hsub_im := h3.2.sub h2.2; rw [sub_zero] at hsub_im
    have h2c : 2 * cauchyConst ≠ 0 := by positivity [cauchyConst_pos]
    constructor
    · have hlim := hsub_im.const_mul (2 * cauchyConst)⁻¹
      have hval : (2 * cauchyConst)⁻¹ *
        (Cx.mk 0 (2 * cauchyConst) * bulkS p W φ β (z₀ + Cx.mk 0 η)).im =
          (bulkS p W φ β (z₀ + Cx.mk 0 η)).re := by
        simp only [Cx.mul_im, zero_mul, zero_add]
        rw [← mul_assoc, inv_mul_cancel₀ h2c, one_mul]
      rw [hval] at hlim
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hi := congrArg Cx.im (hdiff_id R hR)
      simp only [Cx.sub_im, Cx.mul_im, zero_mul, zero_add] at hi
      rw [hi, ← mul_assoc, inv_mul_cancel₀ h2c, one_mul]
      change rInt (-R) R (fun t => (Cx.ofReal (pη t) * (Cx.ofReal t - z₀)⁻¹).re) = _
      congr 1; ext t; simp
    · have hlim := (hsub_re.const_mul (-(2 * cauchyConst)⁻¹))
      have hval : -(2 * cauchyConst)⁻¹ *
        (Cx.mk 0 (2 * cauchyConst) * bulkS p W φ β (z₀ + Cx.mk 0 η)).re =
          (bulkS p W φ β (z₀ + Cx.mk 0 η)).im := by
        simp only [Cx.mul_re, zero_mul, zero_sub]
        rw [neg_mul, mul_neg, neg_neg, ← mul_assoc, inv_mul_cancel₀ h2c, one_mul]
      rw [hval] at hlim
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hr := congrArg Cx.re (hdiff_id R hR)
      simp only [Cx.sub_re, Cx.mul_re, zero_mul, zero_sub] at hr
      rw [hr, neg_mul, mul_neg, neg_neg, ← mul_assoc, inv_mul_cancel₀ h2c, one_mul]
      change rInt (-R) R (fun t => (Cx.ofReal (pη t) * (Cx.ofReal t - z₀)⁻¹).im) = _
      congr 1; ext t; simp
  -- Step 2: FTC integration by parts on [-R, R] for Fη(t) * (t - z₀)⁻¹
  have hF_deriv : ∀ t : ℝ, HasDerivAt Fη.cdf (pη t) t := fun t => by
    dsimp only [Fη, bulkLawApprox, pη]
    exact hasDerivAt_const_mul_real cauchyConst⁻¹
      ((bulkS_im_total_mass hp hp_sum hW_cont hW0 hW1 hφ hβ hη).2.2.2.1 t)
  have hF_cont : Continuous Fη.cdf :=
    continuous_iff_continuousAt.mpr fun t => (hF_deriv t).continuousAt
  have hinv_deriv : ∀ t : ℝ,
      HasDerivAt (fun s => ((Cx.ofReal s - z₀)⁻¹).re) (-(((Cx.ofReal t - z₀) ^ 2)⁻¹).re) t ∧
      HasDerivAt (fun s => ((Cx.ofReal s - z₀)⁻¹).im) (-(((Cx.ofReal t - z₀) ^ 2)⁻¹).im) t :=
        fun t => by
    have hne : Cx.mk t 0 - z₀ ≠ 0 := fun h0 => by have := congrArg Cx.im h0; simp at this; linarith
    have hd := hasCxDerivAt_to_partial_x (hasCxDerivAt_inv_sub hne)
    exact ⟨by simpa only [Cx.ofReal, Cx.neg_re] using hd.1,
      by simpa only [Cx.ofReal, Cx.neg_im] using hd.2⟩
  have hinv2_cont : Continuous (fun t : ℝ => (((Cx.ofReal t - z₀) ^ 2)⁻¹).re) ∧
      Continuous (fun t : ℝ => (((Cx.ofReal t - z₀) ^ 2)⁻¹).im) := by
    have hd : Continuous (fun t : ℝ => ((t - z₀.re) ^ 2 + z₀.im ^ 2) ^ 2) :=
      (((continuous_id.sub continuous_const).pow 2).add continuous_const).pow 2
    have hne : ∀ t : ℝ, ((t - z₀.re) ^ 2 + z₀.im ^ 2) ^ 2 ≠ 0 := fun t => ne_of_gt (by positivity)
    constructor
    · have heq : (fun t : ℝ => (((Cx.ofReal t - z₀) ^ 2)⁻¹).re) =
          fun t => ((t - z₀.re) ^ 2 - z₀.im ^ 2) / ((t - z₀.re) ^ 2 + z₀.im ^ 2) ^ 2 :=
            funext fun t => (inv_sq_sub_re_im t z₀.re z₀.im).1
      rw [heq]; exact (((continuous_id.sub continuous_const).pow 2).sub continuous_const).div hd hne
    · have heq : (fun t : ℝ => (((Cx.ofReal t - z₀) ^ 2)⁻¹).im) =
          fun t => (2 * z₀.im * (t - z₀.re)) / ((t - z₀.re) ^ 2 + z₀.im ^ 2) ^ 2 :=
            funext fun t => (inv_sq_sub_re_im t z₀.re z₀.im).2
      rw [heq]; exact (continuous_const.mul (continuous_id.sub continuous_const)).div hd hne
  have hibp_re : ∀ R : ℝ, 0 < R →
      rInt (-R) R (fun t => pη t * ((Cx.ofReal t - z₀)⁻¹).re) -
      rInt (-R) R (fun t => Fη.cdf t * (((Cx.ofReal t - z₀) ^ 2)⁻¹).re) =
      Fη.cdf R * ((Cx.ofReal R - z₀)⁻¹).re - Fη.cdf (-R) * ((Cx.ofReal (-R) - z₀)⁻¹).re :=
        fun R hR => by
    have hftc := hasRInt_of_hasDerivAt (by linarith : -R ≤ R)
      ((hpη_cont.mul hinv_cont.1).sub (hF_cont.mul hinv2_cont.1)).continuousOn
      (hF_cont.mul hinv_cont.1).continuousOn
      fun t _ => by
        have hmul := hasDerivAt_mul_real (hF_deriv t) (hinv_deriv t).1
        change HasDerivAt (fun s => Fη.cdf s * ((Cx.ofReal s - z₀)⁻¹).re)
          (pη t * ((Cx.ofReal t - z₀)⁻¹).re - Fη.cdf t * (((Cx.ofReal t - z₀) ^ 2)⁻¹).re) t
        convert hmul using 1; ring
    have hsub := hasRInt_sub
      (hasRInt_rInt (rIntegrable_of_continuousOn (by
        linarith : -R ≤ R) (hpη_cont.mul hinv_cont.1).continuousOn))
      (hasRInt_rInt (rIntegrable_of_continuousOn (by
        linarith : -R ≤ R) (hF_cont.mul hinv2_cont.1).continuousOn))
    exact hasRInt_unique hsub hftc
  have hibp_im : ∀ R : ℝ, 0 < R →
      rInt (-R) R (fun t => pη t * ((Cx.ofReal t - z₀)⁻¹).im) -
      rInt (-R) R (fun t => Fη.cdf t * (((Cx.ofReal t - z₀) ^ 2)⁻¹).im) =
      Fη.cdf R * ((Cx.ofReal R - z₀)⁻¹).im - Fη.cdf (-R) * ((Cx.ofReal (-R) - z₀)⁻¹).im :=
        fun R hR => by
    have hftc := hasRInt_of_hasDerivAt (by linarith : -R ≤ R)
      ((hpη_cont.mul hinv_cont.2).sub (hF_cont.mul hinv2_cont.2)).continuousOn
      (hF_cont.mul hinv_cont.2).continuousOn
      fun t _ => by
        have hmul := hasDerivAt_mul_real (hF_deriv t) (hinv_deriv t).2
        change HasDerivAt (fun s => Fη.cdf s * ((Cx.ofReal s - z₀)⁻¹).im)
          (pη t * ((Cx.ofReal t - z₀)⁻¹).im - Fη.cdf t * (((Cx.ofReal t - z₀) ^ 2)⁻¹).im) t
        convert hmul using 1; ring
    have hsub := hasRInt_sub
      (hasRInt_rInt (rIntegrable_of_continuousOn (by
        linarith : -R ≤ R) (hpη_cont.mul hinv_cont.2).continuousOn))
      (hasRInt_rInt (rIntegrable_of_continuousOn (by
        linarith : -R ≤ R) (hF_cont.mul hinv2_cont.2).continuousOn))
    exact hasRInt_unique hsub hftc
  have hbd_zero : ∀ s : ℝ, s = 1 ∨ s = -1 →
      Tendsto (fun R : ℝ => (Cx.ofReal (s * R) - z₀)⁻¹.abs) atTop (𝓝 0) := fun s hs => by
    have hdom : Tendsto (fun R : ℝ => (2 : ℝ) * R⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 2
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop (max 2 (2 * z₀.abs + 2))] with R hR
    have hR2 : 2 ≤ R := (le_max_left _ _).trans hR
    have hRz : 2 * z₀.abs + 2 ≤ R := (le_max_right _ _).trans hR
    have hsR : (Cx.ofReal (s * R)).abs = R := by
      rw [Cx.abs_ofReal, abs_mul, abs_of_pos (show 0 < R by linarith)]
      rcases hs with rfl | rfl <;> simp
    have hden : R / 2 ≤ (Cx.ofReal (s * R) - z₀).abs := by
      linarith [Cx.abs_sub_abs_le (Cx.ofReal (s * R)) z₀]
    rw [Real.norm_eq_abs, abs_of_nonneg (Cx.abs_nonneg _), Cx.abs_inv]
    calc ((Cx.ofReal (s * R) - z₀).abs)⁻¹ ≤ (R / 2)⁻¹ := inv_anti₀ (by positivity) hden
      _ = 2 * R⁻¹ := by field_simp [show R ≠ 0 by linarith]
  have hbdy_zero :
      Tendsto (fun R : ℝ =>
        Fη.cdf R * ((Cx.ofReal R - z₀)⁻¹).re -
        Fη.cdf (-R) * ((Cx.ofReal (-R) - z₀)⁻¹).re) atTop (𝓝 0) ∧
      Tendsto (fun R : ℝ =>
        Fη.cdf R * ((Cx.ofReal R - z₀)⁻¹).im -
        Fη.cdf (-R) * ((Cx.ofReal (-R) - z₀)⁻¹).im) atTop (𝓝 0) := by
    have hp1 := hbd_zero 1 (Or.inl rfl); simp only [one_mul] at hp1
    have hm1 := hbd_zero (-1) (Or.inr rfl); simp only [neg_one_mul] at hm1
    have hdom :
      Tendsto (fun R : ℝ => (Cx.ofReal R - z₀)⁻¹.abs + (Cx.ofReal (-R) - z₀)⁻¹.abs) atTop (𝓝 0) :=
      by
      simpa using hp1.add hm1
    constructor <;> (
      refine squeeze_zero_norm' (Eventually.of_forall fun R => ?_) hdom
      rw [Real.norm_eq_abs])
    · have h1 : |Fη.cdf R * ((Cx.ofReal R - z₀)⁻¹).re| ≤ (Cx.ofReal R - z₀)⁻¹.abs := by
        rw [abs_mul, abs_of_nonneg (Fη.cdf_nonneg R)]
        exact (mul_le_mul (Fη.cdf_le_one R) (Cx.abs_re_le _) (abs_nonneg _) zero_le_one).trans (by
          rw [one_mul])
      have h2 : |Fη.cdf (-R) * ((Cx.ofReal (-R) - z₀)⁻¹).re| ≤ (Cx.ofReal (-R) - z₀)⁻¹.abs := by
        rw [abs_mul, abs_of_nonneg (Fη.cdf_nonneg (-R))]
        exact (mul_le_mul (Fη.cdf_le_one (-R)) (Cx.abs_re_le _) (abs_nonneg _) zero_le_one).trans
          (by rw [one_mul])
      linarith [abs_sub (Fη.cdf R * ((Cx.ofReal R - z₀)⁻¹).re) (Fη.cdf (-R) *
        ((Cx.ofReal (-R) - z₀)⁻¹).re)]
    · have h1 : |Fη.cdf R * ((Cx.ofReal R - z₀)⁻¹).im| ≤ (Cx.ofReal R - z₀)⁻¹.abs := by
        rw [abs_mul, abs_of_nonneg (Fη.cdf_nonneg R)]
        exact (mul_le_mul (Fη.cdf_le_one R) (Cx.abs_im_le _) (abs_nonneg _) zero_le_one).trans (by
          rw [one_mul])
      have h2 : |Fη.cdf (-R) * ((Cx.ofReal (-R) - z₀)⁻¹).im| ≤ (Cx.ofReal (-R) - z₀)⁻¹.abs := by
        rw [abs_mul, abs_of_nonneg (Fη.cdf_nonneg (-R))]
        exact (mul_le_mul (Fη.cdf_le_one (-R)) (Cx.abs_im_le _) (abs_nonneg _) zero_le_one).trans
          (by rw [one_mul])
      linarith [abs_sub (Fη.cdf R * ((Cx.ofReal R - z₀)⁻¹).im) (Fη.cdf (-R) *
        ((Cx.ofReal (-R) - z₀)⁻¹).im)]
  have hst := Fη.stieltjes_integrable hz₀
  ext
  · have hlim := hpη_lim.1.sub hbdy_zero.1; rw [sub_zero] at hlim
    have hlim' :
      Tendsto (fun R : ℝ => rInt (-R) R (fun t => Fη.cdf t * (((Cx.ofReal t - z₀) ^ 2)⁻¹).re))
        atTop (𝓝 (bulkS p W φ β (z₀ + Cx.mk 0 η)).re) :=
      hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR => by linarith [hibp_re R hR])
    exact tendsto_nhds_unique (hasImpInt_impInt hst.1.1).2 hlim'
  · have hlim := hpη_lim.2.sub hbdy_zero.2; rw [sub_zero] at hlim
    have hlim' :
      Tendsto (fun R : ℝ => rInt (-R) R (fun t => Fη.cdf t * (((Cx.ofReal t - z₀) ^ 2)⁻¹).im))
        atTop (𝓝 (bulkS p W φ β (z₀ + Cx.mk 0 η)).im) :=
      hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR => by linarith [hibp_im R hR])
    exact tendsto_nhds_unique (hasImpInt_impInt hst.2.1).2 hlim'

/-! #### Helly Selection Theorem and Existence/Uniqueness of the Effective Bulk Law -/

/-- Auxiliary definition `pairNat`. -/
def pairNat (a b : ℕ) : ℕ := (a + b) * (a + b + 1) / 2 + b

lemma pairNat_injective {a₁ b₁ a₂ b₂ : ℕ} (h : pairNat a₁ b₁ = pairNat a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hsum : a₁ + b₁ = a₂ + b₂ := by
    have hlt : ∀ s₁ s₂ c₁ c₂ : ℕ, s₁ < s₂ → c₁ ≤ s₁ →
        s₁ * (s₁ + 1) / 2 + c₁ < s₂ * (s₂ + 1) / 2 + c₂ := by
      intro s₁ s₂ c₁ c₂ hs hc
      have h1 : (s₁ + 1) * (s₁ + 2) ≤ s₂ * (s₂ + 1) := by nlinarith
      have h2 : s₁ * (s₁ + 1) + 2 * c₁ + 2 ≤ (s₁ + 1) * (s₁ + 2) := by nlinarith
      omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h2
    · exact absurd h (ne_of_lt (hlt (a₁ + b₁) (a₂ + b₂) b₁ b₂ h1 (Nat.le_add_left _ _)))
    · exact absurd h.symm (ne_of_lt (hlt (a₂ + b₂) (a₁ + b₁) b₂ b₁ h2 (Nat.le_add_left _ _)))
  dsimp only [pairNat] at h
  rw [hsum] at h
  omega

/-- Auxiliary definition `encodeRat`. -/
def encodeRat (q : ℚ) : ℕ :=
  pairNat (if 0 ≤ q.num then 2 * q.num.toNat else 2 * (-q.num - 1).toNat + 1) q.den

lemma encodeRat_injective {q₁ q₂ : ℚ} (h : encodeRat q₁ = encodeRat q₂) : q₁ = q₂ := by
  obtain ⟨ha, hb⟩ := pairNat_injective h
  have hnum : q₁.num = q₂.num := by
    split_ifs at ha with h1 h2 h2
    · omega
    · omega
    · omega
    · omega
  have hq1 := Rat.num_div_den q₁
  have hq2 := Rat.num_div_den q₂
  rw [← hq1, ← hq2, hnum, hb]

/-- Auxiliary definition `enumRat`. -/
noncomputable def enumRat (n : ℕ) : ℚ :=
  open Classical in
  if h : ∃ q : ℚ, encodeRat q = n then Classical.choose h else 0

lemma enumRat_surjective (q : ℚ) : ∃ n : ℕ, enumRat n = q := by
  refine ⟨encodeRat q, ?_⟩
  classical
  have hex : ∃ r : ℚ, encodeRat r = encodeRat q := ⟨q, rfl⟩
  simp only [enumRat, dite_eq_left hex]
  exact encodeRat_injective (Classical.choose_spec hex)

/-- Cantor diagonal subsequence extraction on `ℚ` for sequences valued in `[0, 1]`. -/
lemma exists_diag_subseq (u : ℕ → ℚ → ℝ) (hu : ∀ n q, u n q ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (σ : ℕ → ℕ) (G : ℚ → ℝ), StrictMono σ ∧
      ∀ q : ℚ, Tendsto (fun k => u (σ k) q) atTop (𝓝 (G q)) := by
  have hstep : ∀ (ψ : ℕ → ℕ) (m : ℕ), ∃ (L : ℝ) (τ : ℕ → ℕ),
      StrictMono τ ∧ Tendsto (fun k => u (ψ (τ k)) (enumRat m)) atTop (𝓝 L) := fun ψ m => by
    obtain ⟨L, _, τ, hτ, hlim⟩ := isCompact_Icc.tendsto_subseq (x := fun k => u (ψ k) (enumRat m))
      fun k => hu (ψ k) (enumRat m)
    exact ⟨L, τ, hτ, hlim⟩
  let nextτ : (ℕ → ℕ) → ℕ → (ℕ → ℕ) :=
    fun ψ m => Classical.choose (Classical.choose_spec (hstep ψ m))
  have hnext_mono : ∀ ψ m, StrictMono (nextτ ψ m) := fun ψ m =>
    (Classical.choose_spec (Classical.choose_spec (hstep ψ m))).1
  have hnext_lim : ∀ ψ m, Tendsto (fun k => u (ψ (nextτ ψ m k)) (enumRat m)) atTop
      (𝓝 (Classical.choose (hstep ψ m))) := fun ψ m =>
    (Classical.choose_spec (Classical.choose_spec (hstep ψ m))).2
  let subseq : ℕ → ℕ → ℕ := Nat.rec (nextτ id 0) (fun m prev => prev ∘ nextτ prev (m + 1))
  have hsub_mono : ∀ m, StrictMono (subseq m) := by
    intro m; induction m with
    | zero => exact hnext_mono id 0
    | succ m ih => exact ih.comp (hnext_mono (subseq m) (m + 1))
  have hsub_comp : ∀ m n, m ≤ n → ∃ τ : ℕ → ℕ, StrictMono τ ∧ subseq n = subseq m ∘ τ := by
    intro m n hmn
    induction hmn with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step k _ ih =>
      obtain ⟨τ, hτ, heq⟩ := ih
      refine ⟨τ ∘ nextτ (subseq k) (k + 1), hτ.comp (hnext_mono (subseq k) (k + 1)), ?_⟩
      change subseq k ∘ nextτ (subseq k) (k + 1) = _
      rw [heq]; rfl
  let σ : ℕ → ℕ := fun k => subseq k k
  have hσ_mono : StrictMono σ := strictMono_nat_of_lt_succ fun k => by
    obtain ⟨τ, hτ, heq⟩ := hsub_comp k (k + 1) (Nat.le_succ k)
    change subseq k k < subseq (k + 1) (k + 1)
    rw [heq, Function.comp_apply]
    exact hsub_mono k (lt_of_lt_of_le (Nat.lt_succ_self k) (hτ.id_le (k + 1)))
  have hconv_m : ∀ m : ℕ, ∃ L : ℝ, Tendsto (fun k => u (σ k) (enumRat m)) atTop (𝓝 L) := by
    intro m
    let L : ℝ := match m with
      | 0 => Classical.choose (hstep id 0)
      | m' + 1 => Classical.choose (hstep (subseq m') (m' + 1))
    have hlim_m : Tendsto (fun j => u (subseq m j) (enumRat m)) atTop (𝓝 L) := by
      cases m with
      | zero => exact hnext_lim id 0
      | succ m' => exact hnext_lim (subseq m') (m' + 1)
    refine ⟨L, ?_⟩
    rw [Metric.tendsto_atTop] at hlim_m ⊢
    intro ε hε
    obtain ⟨J, hJ⟩ := hlim_m ε hε
    refine ⟨max m J, fun k hk => ?_⟩
    obtain ⟨τ, hτ, heq⟩ := hsub_comp m k ((le_max_left m J).trans hk)
    have hσk : σ k = subseq m (τ k) := by change subseq k k = _; rw [heq]; rfl
    rw [hσk]
    exact hJ (τ k) (((le_max_right m J).trans hk).trans (hτ.id_le k))
  have hconv_q : ∀ q : ℚ, ∃ L : ℝ, Tendsto (fun k => u (σ k) q) atTop (𝓝 L) := fun q => by
    obtain ⟨m, rfl⟩ := enumRat_surjective q
    exact hconv_m m
  exact ⟨σ, fun q => Classical.choose (hconv_q q), hσ_mono, fun q =>
    Classical.choose_spec (hconv_q q)⟩


end EffectiveBulkTheory
end SolveAll.SmallSNRMonotonicity

end

end Papers.small_snr_monotonicity
