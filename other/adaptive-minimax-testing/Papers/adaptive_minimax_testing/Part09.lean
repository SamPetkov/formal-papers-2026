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

public import Papers.adaptive_minimax_testing.Part08

/-!
# Two-Sided Non-Asymptotic Kraft Duality and Adaptive Minimax Testing over Noncompact and
Anisotropic Sobolev Classes (Part 9)

Part 9 of 19 of the Lean 4 formalization of Hexagon `2612.01046v1`.
-/

namespace Papers.adaptive_minimax_testing

@[expose] public section

open scoped BigOperators ENNReal Topology
open Filter Set Finset
namespace SolveAll.AdaptiveMinimaxNonparametricTesting
section ProblemDefinitionsAndL0

/-- **Lemma L0(c) (Witness W2 — Exterior constant `|c| > L` exit):**
For `θ₀ = c e₀` with `|c| > L`, for ALL `s > 0` and large `n`, `minimaxRadiusUnshifted = 0`. -/
theorem guardrail_exterior_const_exit (d : ℕ) {n L α β s c : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hs : 0 < s) (hc : L < |c|)
    (hn_ge : 2 * (Real.sqrt (rlog (1 / α)) + Real.sqrt (rlog (1 / β))) ^ 2 / (|c| - L) ^ 2 ≤ n) :
    (∀ ρ : ℝ, 0 < ρ →
        AchievableUnshifted n L α β (fun _ : Unit => isoWeight (d := d) s)
          (fun k : Fin d → ℤ => if k = 0 then c else 0) Set.univ (fun _ => ρ)) ∧
      minimaxRadiusUnshifted n L α β (isoWeight (d := d) s) (fun k : Fin d → ℤ =>
        if k = 0 then c else 0) = 0 := by
  let θ₀ : (Fin d → ℤ) → ℝ := fun k => if k = 0 then c else 0
  let σ : ℝ := if 0 < c then 1 else -1
  have hσ2 : σ ^ 2 = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hσc : σ * c = |c| := by
    dsimp only [σ]; split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · have hcne : c ≠ 0 := by intro h0; rw [h0, abs_zero] at hc; linarith
      rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hcne)]
  refine guardrail_single_coord_exit hn hα0 hα1 hβ0 hβ1 (by
    linarith) (0 : Fin d → ℤ) σ hσ2 (fun θ hθ => ?_) hn_ge
  have hcoord :=
    coord_sq_le_of_mem_ellipsoid (fun k => (one_le_isoWeight hs.le k).trans' zero_le_one) hθ 0
  rw [isoWeight_zero, one_mul] at hcoord
  have habs : |θ 0| ≤ L := by nlinarith [sq_abs (θ 0), abs_nonneg (θ 0)]
  have hσθ : σ * θ 0 ≤ |θ 0| := by
    dsimp only [σ]; split_ifs
    · rw [one_mul]; exact le_abs_self _
    · rw [neg_one_mul]; exact neg_le_abs _
  simp only [↓reduceIte]
  linarith [show σ * (c - θ 0) = σ * c - σ * θ 0 by ring]

/-- **Lemma L0(d) (Witness W3 — Boundary constant `|c| = L` tangent collapse):**
For `θ₀ = c e₀` with `|c| = L`, a single 1-coordinate test achieves uniform Type I `≤ α` and Type
II `≤ β`
across ALL `s > 0` at `ρ_1D(s) ≤ δ_req + √(2^{1-s} L δ_req) = O(n^{-1/4})`, which beats
`n^{-2s/(4s+d)}`
for every `0 < s < d / 4`. -/
theorem guardrail_boundary_const_collapse {d : ℕ} {n L α β c : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hc : |c| = L) :
    let θ₀ : (Fin d → ℤ) → ℝ := fun k => if k = 0 then c else 0
    let δreq : ℝ := (Real.sqrt (2 * rlog (1 / α)) + Real.sqrt (2 * rlog (1 / β))) / Real.sqrt n
    let ρ1D : ℝ → ℝ := fun s => Real.sqrt ((1 - rpow 2 (-s)) * δreq ^ 2 + rpow 2 (1 - s) * L * δreq)
    AchievableUnshifted n L α β (fun s : ℝ => isoWeight s) θ₀ {s : ℝ | 0 < s} ρ1D ∧
    ∀ s : ℝ, 0 < s → ρ1D s ≤ δreq + Real.sqrt (rpow 2 (1 - s) * L * δreq) := by
  classical
  intro θ₀ δreq ρ1D
  have hlα : 0 < rlog (1 / α) := rlog_pos (by rw [one_lt_div hα0]; exact hα1)
  have hlβ : 0 < rlog (1 / β) := rlog_pos (by rw [one_lt_div hβ0]; exact hβ1)
  have hδreq_pos : 0 < δreq := div_pos (by positivity) (Real.sqrt_pos.mpr hn)
  let σ : ℝ := if 0 < c then 1 else -1
  have hσ2 : σ ^ 2 = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hσc : σ * c = L := by
    rw [← hc]; dsimp only [σ]; split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · have hcne : c ≠ 0 := by intro h0; rw [h0, abs_zero] at hc; linarith
      rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hcne)]
  let t₁ : ℝ := Real.sqrt (2 * rlog (1 / α) / n)
  let t₂ : ℝ := Real.sqrt (2 * rlog (1 / β) / n)
  have ht_sum : t₁ + t₂ = δreq := by
    dsimp only [t₁, t₂, δreq]
    rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity), add_div]
  let A : Set ((Fin d → ℤ) → ℝ) := {y | t₁ ≤ (-σ) * (y 0 - c)}
  have hA : MeasurableSet A :=
    (measurable_const_mul_real _ (measurable_sub_real (measurable_pi_apply (0 : Fin d →
      ℤ)) measurable_const))
      (measurableSet_Ici_real t₁)
  constructor
  · refine ⟨fun y => if y ∈ A then (1 : ℝ) else 0, isTest_indicator hA, ?_, ?_⟩
    · rw [expectTest_indicator]
      have hAeq : A = {y | t₁ ≤ (-σ) * (y 0 - θ₀ 0)} := by simp [A, θ₀]
      rw [hAeq]
      have ht := seqMeasure_coord_tail_le hn θ₀ (0 : Fin d → ℤ) (σ := -σ) (t := t₁) (by
        nlinarith) (Real.sqrt_nonneg _)
      have hval : rexp (-(n * t₁ ^ 2 / 2)) = α := by
        dsimp only [t₁]; rw [Real.sq_sqrt (by positivity)]
        have : -(n * (2 * rlog (1 / α) / n) / 2) = -rlog (1 / α) := by field_simp [hn.ne']
        rw [this, one_div, rlog_inv hα0, neg_neg, rexp_rlog hα0]
      rw [hval] at ht
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
      rwa [ENNReal.toReal_ofReal hα0.le] at hto
    · intro s hs θ hθ
      change 0 < s at hs
      -- Quadratic tangent bound: `‖θ - c e₀‖₂² ≤ (1 - 2^{-s}) δ₀² + 2^{1-s} L δ₀`
      let δ₀ : ℝ := L - σ * θ 0
      have hθ0_le : |θ 0| ≤ L := by
        have hc0 :=
          coord_sq_le_of_mem_ellipsoid (fun k =>
          (one_le_isoWeight hs.le k).trans' zero_le_one) hθ.1 0
        rw [isoWeight_zero, one_mul] at hc0
        nlinarith [sq_abs (θ 0), abs_nonneg (θ 0)]
      have hδ0_nn : 0 ≤ δ₀ := by
        dsimp only [δ₀]
        have : σ * θ 0 ≤ |θ 0| := by
          dsimp only [σ]; split_ifs
          · rw [one_mul]; exact le_abs_self _
          · rw [neg_one_mul]; exact neg_le_abs _
        linarith
      have hδ0_sq : (θ 0 - c) ^ 2 = δ₀ ^ 2 := by
        have : σ * (c - θ 0) = δ₀ := by dsimp only [δ₀]; linarith
        calc (θ 0 - c) ^ 2 = σ ^ 2 * (c - θ 0) ^ 2 := by rw [hσ2]; ring
          _ = (σ * (c - θ 0)) ^ 2 := by ring
          _ = δ₀ ^ 2 := by rw [this]
      have htail_le : (∑' k : Fin d → ℤ, if k = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal ((θ k) ^ 2)) ≤
          ENNReal.ofReal (rpow 2 (-s) * (2 * L * δ₀ - δ₀ ^ 2)) := by
        have h2s : 0 < rpow 2 s := rpow_pos (by norm_num) s
        have hmul : ENNReal.ofReal (rpow 2 s) *
            (∑' k : Fin d → ℤ, if k = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal ((θ k) ^ 2)) ≤
            ENNReal.ofReal (L ^ 2 - (θ 0) ^ 2) := by
          have hsplit_w : (∑' k : Fin d → ℤ, ENNReal.ofReal (isoWeight s k * (θ k) ^ 2)) =
              ENNReal.ofReal ((θ 0) ^ 2) +
                ∑' k : Fin d →
                  ℤ, (if k = 0 then 0 else ENNReal.ofReal (isoWeight s k * (θ k) ^ 2)) := by
            have hpt : (fun k : Fin d → ℤ => ENNReal.ofReal (isoWeight s k * (θ k) ^ 2)) =
                fun k => (if k = 0 then ENNReal.ofReal (isoWeight s k * (θ k) ^ 2) else 0) +
                  (if k = 0 then 0 else ENNReal.ofReal (isoWeight s k * (θ k) ^ 2)) := by
              ext k; by_cases hk : k = 0 <;> simp [hk]
            rw [hpt, tsum_add, tsum_eq_single (0 : Fin d → ℤ) (fun k hk => by simp [hk])]
            simp [isoWeight_zero]
          have hrest_le :
            (∑' k : Fin d →
            ℤ, if k = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal (isoWeight s k * (θ k) ^ 2)) ≤
              ENNReal.ofReal (L ^ 2 - (θ 0) ^ 2) := by
            have hsum_le : ENNReal.ofReal ((θ 0) ^ 2) +
                (∑' k : Fin d →
                  ℤ, if k = 0 then 0 else ENNReal.ofReal (isoWeight s k * (θ k) ^ 2)) ≤
                ENNReal.ofReal ((θ 0) ^ 2) + ENNReal.ofReal (L ^ 2 - (θ 0) ^ 2) := by
              rw [← ENNReal.ofReal_add (sq_nonneg _) (by
                nlinarith [sq_abs (θ 0), abs_nonneg (θ 0)]), add_sub_cancel, ← hsplit_w]
              exact hθ.1
            exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hsum_le
          refine le_trans ?_ hrest_le
          rw [← ENNReal.tsum_mul_left]
          refine tsum_le_tsum fun k => ?_
          by_cases hk : k = 0
          · simp [hk]
          · simp only [ite_eq_right hk, ← ENNReal.ofReal_mul h2s.le]
            apply ENNReal.ofReal_le_ofReal
            have hge2 : (2 : ℝ) ≤ 1 + (latNormSq k : ℝ) := by
              have : (1 : ℝ) ≤ (latNormSq k : ℝ) := by exact_mod_cast latNormSq_pos_of_ne_zero hk
              linarith
            exact mul_le_mul_of_nonneg_right (rpow_le_rpow (by norm_num) hge2 hs.le) (sq_nonneg _)
        have hinv := mul_le_mul_of_nonneg_left hmul (zero_le (a := ENNReal.ofReal (rpow 2 (-s))))
        rw [← mul_assoc, ← ENNReal.ofReal_mul (rpow_nonneg (by norm_num) _),
          ← rpow_add (by norm_num), neg_add_cancel, rpow_zero (by
            norm_num), ENNReal.ofReal_one, one_mul,
          ← ENNReal.ofReal_mul (rpow_nonneg (by norm_num) _)] at hinv
        have hdiff_eq : L ^ 2 - (θ 0) ^ 2 = 2 * L * δ₀ - δ₀ ^ 2 := by
          have : (θ 0) ^ 2 = (L - δ₀) ^ 2 := by
            calc (θ 0) ^ 2 = σ ^ 2 * (θ 0) ^ 2 := by rw [hσ2, one_mul]
              _ = (σ * θ 0) ^ 2 := by ring
              _ = (L - δ₀) ^ 2 := by dsimp only [δ₀]; ring
          rw [this]; ring
        rwa [hdiff_eq] at hinv
      have hdist_le : l2Sq (fun k => θ k - θ₀ k) ≤
          ENNReal.ofReal ((1 - rpow 2 (-s)) * δ₀ ^ 2 + rpow 2 (1 - s) * L * δ₀) := by
        have hsplit_d : l2Sq (fun k => θ k - θ₀ k) =
            ENNReal.ofReal (δ₀ ^ 2) + ∑' k : Fin d →
              ℤ, (if k = 0 then 0 else ENNReal.ofReal ((θ k) ^ 2)) := by
          unfold l2Sq
          have hpt : (fun k : Fin d → ℤ => ENNReal.ofReal ((θ k - θ₀ k) ^ 2)) =
              fun k => (if k = 0 then ENNReal.ofReal ((θ k - θ₀ k) ^ 2) else 0) +
                (if k = 0 then 0 else ENNReal.ofReal ((θ k) ^ 2)) := by
            ext k; by_cases hk : k = 0
            · subst hk; simp
            · simp [hk, θ₀]
          rw [hpt, tsum_add, tsum_eq_single (0 : Fin d → ℤ) (fun k hk => by simp [hk])]
          simp [θ₀, hδ0_sq]
        have hr2 : rpow 2 (1 - s) = 2 * rpow 2 (-s) := by
          rw [sub_eq_add_neg, rpow_add (by norm_num), rpow_one (by norm_num)]
        have hnn_rest : 0 ≤ rpow 2 (-s) * (2 * L * δ₀ - δ₀ ^ 2) := by
          have h1 : 0 ≤ 2 * L * δ₀ - δ₀ ^ 2 := by
            have : (θ 0) ^ 2 = (L - δ₀) ^ 2 := by
              calc (θ 0) ^ 2 = σ ^ 2 * (θ 0) ^ 2 := by rw [hσ2, one_mul]
                _ = (σ * θ 0) ^ 2 := by ring
                _ = (L - δ₀) ^ 2 := by dsimp only [δ₀]; ring
            nlinarith [sq_abs (θ 0), abs_nonneg (θ 0)]
          exact mul_nonneg (rpow_nonneg (by norm_num) _) h1
        calc l2Sq (fun k => θ k - θ₀ k)
            ≤ ENNReal.ofReal (δ₀ ^ 2) + ENNReal.ofReal (rpow 2 (-s) * (2 * L * δ₀ - δ₀ ^ 2)) := by
              rw [hsplit_d]; exact add_le_add le_rfl htail_le
          _ = ENNReal.ofReal (δ₀ ^ 2 + rpow 2 (-s) * (2 * L * δ₀ - δ₀ ^ 2)) :=
              (ENNReal.ofReal_add (sq_nonneg _) hnn_rest).symm
          _ = ENNReal.ofReal ((1 - rpow 2 (-s)) * δ₀ ^ 2 + rpow 2 (1 - s) * L * δ₀) := by
              congr 1; rw [hr2]; ring
      have h2ms_lt : rpow 2 (-s) < 1 := by
        rw [rpow_neg (by norm_num)]
        have hgt : (1 : ℝ) < rpow 2 s := by
          rw [← rpow_zero (by norm_num : (0 : ℝ) < 2)]
          rw [rpow_of_pos (by norm_num), rpow_of_pos (by norm_num), rexp_lt_rexp]
          nlinarith [rlog_two_pos]
        exact inv_lt_one_of_one_lt₀ hgt
      have hq_nn : 0 ≤ (1 - rpow 2 (-s)) * δreq ^ 2 + rpow 2 (1 - s) * L * δreq :=
        add_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
          (mul_nonneg (mul_nonneg (rpow_nonneg (by norm_num) _) hL.le) hδreq_pos.le)
      have hquad_le : (1 - rpow 2 (-s)) * δreq ^ 2 + rpow 2 (1 - s) * L * δreq ≤
          (1 - rpow 2 (-s)) * δ₀ ^ 2 + rpow 2 (1 - s) * L * δ₀ := by
        have h1 : ENNReal.ofReal ((ρ1D s) ^ 2) ≤
            ENNReal.ofReal ((1 - rpow 2 (-s)) * δ₀ ^ 2 + rpow 2 (1 - s) * L * δ₀) :=
          hθ.2.trans hdist_le
        rw [show (ρ1D s) ^ 2 =
          (1 - rpow 2 (-s)) * δreq ^ 2 + rpow 2 (1 - s) * L * δreq from Real.sq_sqrt hq_nn] at h1
        exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
          (mul_nonneg (mul_nonneg (rpow_nonneg (by norm_num) _) hL.le) hδ0_nn))).mp h1
      have hδ_ge : δreq ≤ δ₀ := by
        by_contra hlt; push Not at hlt
        have hpos1 : 0 < 1 - rpow 2 (-s) := by linarith
        have hpos2 : 0 < rpow 2 (1 - s) * L := mul_pos (rpow_pos (by norm_num) _) hL
        have hsq_lt : δ₀ ^ 2 < δreq ^ 2 := by nlinarith
        nlinarith
      rw [expectTest_indicator_one_sub _ hA]
      have hsub : Aᶜ ⊆ {y : (Fin d → ℤ) → ℝ | t₂ ≤ σ * (y 0 - θ 0)} := by
        intro y hy
        simp only [Set.mem_compl_iff, A, Set.mem_ofPred_eq, not_le] at hy
        change t₂ ≤ σ * (y 0 - θ 0)
        have : σ * (y 0 - θ 0) = δ₀ - (-σ) * (y 0 - c) := by dsimp only [δ₀]; linarith
        linarith
      have ht :=
        ((seqMeasure n θ).mono hsub).trans (seqMeasure_coord_tail_le hn θ (0 : Fin d →
        ℤ) hσ2 (Real.sqrt_nonneg _))
      have hval : rexp (-(n * t₂ ^ 2 / 2)) = β := by
        dsimp only [t₂]; rw [Real.sq_sqrt (by positivity)]
        have : -(n * (2 * rlog (1 / β) / n) / 2) = -rlog (1 / β) := by field_simp [hn.ne']
        rw [this, one_div, rlog_inv hβ0, neg_neg, rexp_rlog hβ0]
      rw [hval] at ht
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
      rwa [ENNReal.toReal_ofReal hβ0.le] at hto
  · intro s hs
    have h2ms : 0 < rpow 2 (-s) := rpow_pos (by norm_num) (-s)
    have hrad : (1 - rpow 2 (-s)) * δreq ^ 2 + rpow 2 (1 - s) * L * δreq ≤
        (δreq + Real.sqrt (rpow 2 (1 - s) * L * δreq)) ^ 2 := by
      rw [add_sq,
        Real.sq_sqrt (mul_nonneg (mul_nonneg (rpow_nonneg (by norm_num) _) hL.le) hδreq_pos.le)]
      nlinarith [Real.sqrt_nonneg (rpow 2 (1 - s) * L * δreq), sq_nonneg δreq]
    calc ρ1D s ≤ Real.sqrt ((δreq + Real.sqrt (rpow 2 (1 - s) * L * δreq)) ^ 2) :=
      Real.sqrt_le_sqrt hrad
      _ = δreq + Real.sqrt (rpow 2 (1 - s) * L * δreq) :=
          Real.sqrt_sq (add_nonneg hδreq_pos.le (Real.sqrt_nonneg _))

/-- **Lemma L0(d') (Interior constant `|c| < L` uniform sandwich):**
For ANY weight `w` with `w k₀ = 1` and `∀ k, 0 ≤ w k`, shifting by `c e_{k₀}` (`|c| < L`) satisfies
`Ellipsoid w (L - |c|) ⊆ Ellipsoid w L - c e_{k₀} ⊆ Ellipsoid w (L + |c|)`. -/
theorem guardrail_interior_const_sandwich {ι : Type*} [DecidableEq ι] {w : ι → ℝ}
    (hw : ∀ k, 0 ≤ w k) (k₀ : ι) (hw0 : w k₀ = 1) {L c : ℝ} (hc : |c| < L) :
    let θ₀ : ι → ℝ := fun k => if k = k₀ then c else 0
    (∀ h ∈ Ellipsoid w (L - |c|), (fun k => h k + θ₀ k) ∈ Ellipsoid w L) ∧
    (∀ θ ∈ Ellipsoid w L, (fun k => θ k - θ₀ k) ∈ Ellipsoid w (L + |c|)) := by
  intro θ₀
  have hL : 0 < L := lt_of_le_of_lt (abs_nonneg c) hc
  have hsplit : ∀ f : ι → ℝ,
      (∑' k : ι, ENNReal.ofReal (w k * (f k) ^ 2)) =
        ENNReal.ofReal ((f k₀) ^ 2) + ∑' k : ι,
          (if k = k₀ then 0 else ENNReal.ofReal (w k * (f k) ^ 2)) := by
    intro f
    have hpt : (fun k : ι => ENNReal.ofReal (w k * (f k) ^ 2)) =
        fun k => (if k = k₀ then ENNReal.ofReal (w k * (f k) ^ 2) else 0) +
          (if k = k₀ then 0 else ENNReal.ofReal (w k * (f k) ^ 2)) := by
      ext k; by_cases hk : k = k₀ <;> simp [hk]
    rw [hpt, tsum_add, tsum_eq_single k₀ (fun k hk => by simp [hk])]
    simp [hw0]
  constructor
  · intro h hh
    change (∑' k : ι, ENNReal.ofReal (w k * (h k + θ₀ k) ^ 2)) ≤ ENNReal.ofReal (L ^ 2)
    have hcoord := coord_sq_le_of_mem_ellipsoid hw hh k₀
    rw [hw0, one_mul] at hcoord
    have habs : |h k₀| ≤ L - |c| := by nlinarith [sq_abs (h k₀), abs_nonneg (h k₀)]
    have htail_eq :
      (∑' k : ι, if k = k₀ then (0 : ℝ≥0∞) else ENNReal.ofReal (w k * (h k + θ₀ k) ^ 2)) =
        ∑' k : ι, if k = k₀ then (0 : ℝ≥0∞) else ENNReal.ofReal (w k * (h k) ^ 2) := by
      congr 1; ext k; by_cases hk : k = k₀ <;> simp [hk, θ₀]
    have hbase : ENNReal.ofReal ((h k₀ + c) ^ 2) ≤
      ENNReal.ofReal ((h k₀) ^ 2) + ENNReal.ofReal (2 * |c| * (L - |c|) + |c| ^ 2) := by
      rw [← ENNReal.ofReal_add (sq_nonneg _) (by nlinarith [abs_nonneg c])]
      apply ENNReal.ofReal_le_ofReal
      have h1 : (h k₀ + c) ^ 2 ≤ (|h k₀| + |c|) ^ 2 := by
        rw [← sq_abs (h k₀ + c)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) 2
      have h2 : (|h k₀| + |c|) ^ 2 = (h k₀) ^ 2 + 2 * |c| * |h k₀| + |c| ^ 2 := by
        rw [add_sq, sq_abs]; ring
      nlinarith [abs_nonneg c]
    calc (∑' k : ι, ENNReal.ofReal (w k * (h k + θ₀ k) ^ 2))
        = ENNReal.ofReal ((h k₀ + c) ^ 2) + ∑' k : ι,
          (if k = k₀ then 0 else ENNReal.ofReal (w k * (h k) ^ 2)) := by
            rw [hsplit (fun k => h k + θ₀ k), htail_eq]; simp [θ₀]
      _ ≤ (ENNReal.ofReal ((h k₀) ^ 2) + ENNReal.ofReal (2 * |c| * (L - |c|) + |c| ^ 2)) +
            ∑' k : ι, (if k = k₀ then 0 else ENNReal.ofReal (w k * (h k) ^ 2)) :=
              add_le_add hbase le_rfl
      _ = (∑' k : ι, ENNReal.ofReal (w k * (h k) ^ 2)) +
        ENNReal.ofReal (2 * |c| * (L - |c|) + |c| ^ 2) := by
            rw [hsplit h]; ac_rfl
      _ ≤ ENNReal.ofReal ((L - |c|) ^ 2) + ENNReal.ofReal (2 * |c| * (L - |c|) + |c| ^ 2) :=
        add_le_add hh le_rfl
      _ = ENNReal.ofReal (L ^ 2) := by
            rw [← ENNReal.ofReal_add (sq_nonneg _) (by nlinarith [abs_nonneg c])]; congr 1; ring
  · intro θ hθ
    change (∑' k : ι, ENNReal.ofReal (w k * (θ k - θ₀ k) ^ 2)) ≤ ENNReal.ofReal ((L + |c|) ^ 2)
    have hcoord := coord_sq_le_of_mem_ellipsoid hw hθ k₀
    rw [hw0, one_mul] at hcoord
    have habs : |θ k₀| ≤ L := by nlinarith [sq_abs (θ k₀), abs_nonneg (θ k₀)]
    have htail_eq :
      (∑' k : ι, if k = k₀ then (0 : ℝ≥0∞) else ENNReal.ofReal (w k * (θ k - θ₀ k) ^ 2)) =
        ∑' k : ι, if k = k₀ then (0 : ℝ≥0∞) else ENNReal.ofReal (w k * (θ k) ^ 2) := by
      congr 1; ext k; by_cases hk : k = k₀ <;> simp [hk, θ₀]
    have hbase : ENNReal.ofReal ((θ k₀ - c) ^ 2) ≤
      ENNReal.ofReal ((θ k₀) ^ 2) + ENNReal.ofReal (2 * |c| * L + |c| ^ 2) := by
      rw [← ENNReal.ofReal_add (sq_nonneg _) (by nlinarith [abs_nonneg c])]
      apply ENNReal.ofReal_le_ofReal
      have h1 : (θ k₀ - c) ^ 2 ≤ (|θ k₀| + |c|) ^ 2 := by
        rw [← sq_abs (θ k₀ - c)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) 2
      have h2 : (|θ k₀| + |c|) ^ 2 = (θ k₀) ^ 2 + 2 * |c| * |θ k₀| + |c| ^ 2 := by
        rw [add_sq, sq_abs]; ring
      nlinarith [abs_nonneg c]
    calc (∑' k : ι, ENNReal.ofReal (w k * (θ k - θ₀ k) ^ 2))
        = ENNReal.ofReal ((θ k₀ - c) ^ 2) + ∑' k : ι,
          (if k = k₀ then 0 else ENNReal.ofReal (w k * (θ k) ^ 2)) := by
            rw [hsplit (fun k => θ k - θ₀ k), htail_eq]; simp [θ₀]
      _ ≤ (ENNReal.ofReal ((θ k₀) ^ 2) + ENNReal.ofReal (2 * |c| * L + |c| ^ 2)) +
            ∑' k : ι, (if k = k₀ then 0 else ENNReal.ofReal (w k * (θ k) ^ 2)) :=
              add_le_add hbase le_rfl
      _ = (∑' k : ι, ENNReal.ofReal (w k * (θ k) ^ 2)) + ENNReal.ofReal (2 * |c| * L + |c| ^ 2) :=
        by
            rw [hsplit θ]; ac_rfl
      _ ≤ ENNReal.ofReal (L ^ 2) + ENNReal.ofReal (2 * |c| * L + |c| ^ 2) := add_le_add hθ le_rfl
      _ = ENNReal.ofReal ((L + |c|) ^ 2) := by
            rw [← ENNReal.ofReal_add (sq_nonneg _) (by nlinarith [abs_nonneg c])]; congr 1; ring

/-- **Lemma L0(e) (Witness W4 — Trivial error levels `α + β ≥ 1`):**
Whenever `α + β ≥ 1`, the constant test `ψ ≡ α` achieves all radii `ρ ≥ 0`, so `minimaxRadius =
0`. -/
theorem guardrail_trivial_levels {ι S : Type*} [Countable ι] {n L α β : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hαβ : 1 ≤ α + β) (w : S → ι → ℝ) (𝒮 : Set S) (ρ : S → ℝ) :
    Achievable n L α β w 𝒮 ρ ∧ ∀ s : S, minimaxRadius n L α β (w s) = 0 := by
  refine ⟨⟨fun _ => α, ⟨measurable_const, fun _ => hα0, fun _ => hα1⟩,
    by rw [expectTest_const _ hα0], fun _ _ _ _ =>
      by rw [expectTest_const _ (by linarith)]; linarith⟩,
    fun s => le_antisymm ?_ (minimaxRadius_nonneg n L α β (w s))⟩
  by_contra hpos; push Not at hpos
  let ρ0 := minimaxRadius n L α β (w s) / 2
  have hach0 : Achievable n L α β (fun _ : Unit => w s) Set.univ (fun _ => ρ0) :=
    ⟨fun _ => α, ⟨measurable_const, fun _ => hα0, fun _ => hα1⟩,
      by rw [expectTest_const _ hα0], fun _ _ _ _ =>
        by rw [expectTest_const _ (by linarith)]; linarith⟩
  have hle := minimaxRadius_le_of_achievable (by dsimp only [ρ0]; linarith) hach0
  dsimp only [ρ0] at hle; linarith

/-- **Lemma L0(f) (Witness W5 — Pathology of naive anisotropic weight Def (A)):**
(i) At `d = 1`, `anisoDefAWeight` disagrees with `isoWeight`;
(ii) For every `d ≥ 1` and every `s ∈ (0, ∞)^d`, all `3^d` points in `{-1, 0, 1}^d` satisfy
`w_s^{(A)}(k) ≤ d + 1`, so `(minimaxRadius)² ≥ min(L²/(d+1), √(2 δ · 3^d)/n)` uniformly as `min
s_r → ∞`. -/
theorem guardrail_defA_pathology :
    (anisoDefAWeight (d := 1) (fun _ => 2) (fun _ => 1) ≠ isoWeight (d := 1) 2 (fun _ => 1)) ∧
    ∀ (d : ℕ), 1 ≤ d → ∀ (n L α β : ℝ), 0 < n → 0 < L → 0 < α → 0 < β → α + β < 1 →
      ∀ (s : Fin d → ℝ), (∀ r, 0 < s r) →
        min (L ^ 2 / ((d : ℝ) + 1)) (Real.sqrt (2 * leCamDelta α β * (3 : ℝ) ^ d) / n) ≤
          (minimaxRadius n L α β (anisoDefAWeight s)) ^ 2 := by
  constructor
  · have hA : anisoDefAWeight (d := 1) (fun _ => 2) (fun _ => 1) = 2 := by
      simp [anisoDefAWeight, one_rpow]; norm_num
    have hI : isoWeight (d := 1) 2 (fun _ => 1) = 4 := by
      simp [isoWeight, latNormSq, rpow_two (by norm_num : (0 : ℝ) < 1 + 1)]
      norm_num
    rw [hA, hI]; norm_num
  · intro d hd n L α β hn hL hα hβ hαβ s hs
    have hw1 : ∀ k : Fin d → ℤ, 1 ≤ anisoDefAWeight s k := fun k => by
      unfold anisoDefAWeight
      have hnn : 0 ≤ ∑ r : Fin d, if k r = 0 then (0 : ℝ) else rpow ((k r).natAbs : ℝ) (2 * s r) :=
        Finset.sum_nonneg fun r _ => by
          split_ifs with h
          · exact le_rfl
          · exact rpow_nonneg (by exact_mod_cast Int.natAbs_pos.mpr h) _
      linarith
    let B : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ : Fin d => ({-1, 0, 1} : Finset ℤ))
    have hB_card : B.card = 3 ^ d := by
      dsimp only [B]; rw [Fintype.card_piFinset]
      have hc : ({-1, 0, 1} : Finset ℤ).card = 3 := by decide
      simp [hc]
    have hB_ne : B.Nonempty := Finset.card_pos.mp (by rw [hB_card]; positivity)
    have hB_wt : ∀ k ∈ B, anisoDefAWeight s k ≤ (d : ℝ) + 1 := by
      intro k hk
      unfold anisoDefAWeight
      have hle : ∑ r : Fin d, (if k r = 0 then (0 : ℝ) else rpow ((k r).natAbs : ℝ) (2 * s r)) ≤
          ∑ _r : Fin d, (1 : ℝ) := by
        refine Finset.sum_le_sum fun r _ => ?_
        have hr : k r ∈ ({-1, 0, 1} : Finset ℤ) := Fintype.mem_piFinset.mp hk r
        rcases Finset.mem_insert.mp hr with h | h
        · rw [h]; simp [one_rpow]
        · rcases Finset.mem_insert.mp h with h | h
          · rw [h]; simp
          · rw [Finset.mem_singleton.mp h]; simp [one_rpow]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hle
      linarith
    let rTarget :=
      Real.sqrt (min (L ^ 2 / ((d : ℝ) + 1)) (Real.sqrt (2 * leCamDelta α β * (3 : ℝ) ^ d) / n))
    have hrt_nn : 0 ≤
      min (L ^ 2 / ((d : ℝ) + 1)) (Real.sqrt (2 * leCamDelta α β * (3 : ℝ) ^ d) / n) :=
      le_min (div_nonneg (sq_nonneg L) (by positivity)) (div_nonneg (Real.sqrt_nonneg _) hn.le)
    have hge : rTarget ≤ minimaxRadius n L α β (anisoDefAWeight s) := by
      refine le_minimaxRadius_of_not_achievable hL hα.le hw1 fun ρ hρ hlt ⟨ψ, ⟨hψm, hψ0, hψ1⟩, hI,
        hII⟩ => ?_
      have hρ2 : ρ ^ 2 <
        min (L ^ 2 / ((d : ℝ) + 1)) (Real.sqrt (2 * leCamDelta α β * (3 : ℝ) ^ d) / n) := by
        have := pow_lt_pow_left₀ hlt hρ.le (by norm_num : 2 ≠ 0)
        rwa [Real.sq_sqrt hrt_nn] at this
      have hρ2_L : ρ ^ 2 < L ^ 2 / ((d : ℝ) + 1) := lt_of_lt_of_le hρ2 (min_le_left _ _)
      have hρ2_n : ρ ^ 2 < Real.sqrt (2 * leCamDelta α β * (3 : ℝ) ^ d) / n :=
        lt_of_lt_of_le hρ2 (min_le_right _ _)
      have hmem : ∀ σ : B → Bool, radVec B ρ σ ∈ H1Centered (anisoDefAWeight s) L ρ := fun σ =>
        radVec_mem_H1Centered (fun k => zero_le_one.trans (hw1 k)) hB_ne (fun k hk => by
          have h1 := mul_le_mul_of_nonneg_right (hB_wt k hk) (sq_nonneg ρ)
          have h2 : ((d : ℝ) + 1) * ρ ^ 2 ≤ L ^ 2 := by
            have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) + 1)).mp hρ2_L
            linarith
          linarith) σ
      have hlc :=
        disjoint_block_rademacher_le_cam (μ := Unit) hn hαβ (M :=
        {()}) (Finset.singleton_nonempty ())
        (fun _ => B) (fun _ _ => hB_ne) (fun _ _ _ _ h => absurd rfl h) (fun _ => ρ) (fun _ _ => hρ)
        hψm hψ0 hψ1 hI (fun _ _ σ => hII () trivial _ (hmem σ))
      simp only [Finset.sum_singleton] at hlc
      have hexp_pos : 0 < min (n ^ 2 * ρ ^ 4 / (2 * (B.card : ℝ))) (n * ρ ^ 2) :=
        lt_min (div_pos (mul_pos (sq_pos_of_pos hn) (pow_pos hρ 4)) (by
          exact_mod_cast Nat.mul_pos (by norm_num) hB_ne.card_pos))
          (mul_pos hn (sq_pos_of_pos hρ))
      have hge_δ := (inv_rexp_sub_one_le_leCamC0_iff hαβ hexp_pos).mp hlc
      have h1 : leCamDelta α β ≤ n ^ 2 * ρ ^ 4 / (2 * (3 : ℝ) ^ d) := by
        have := hge_δ.trans (min_le_left _ _)
        rwa [hB_card, Nat.cast_pow, Nat.cast_ofNat] at this
      have h2 : 2 * leCamDelta α β * (3 : ℝ) ^ d ≤ (n * ρ ^ 2) ^ 2 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (3 : ℝ) ^ d)).mp h1
        linarith [show n ^ 2 * ρ ^ 4 = (n * ρ ^ 2) ^ 2 by ring]
      have h3 : Real.sqrt (2 * leCamDelta α β * (3 : ℝ) ^ d) ≤ n * ρ ^ 2 := by
        calc Real.sqrt (2 * leCamDelta α β * (3 : ℝ) ^ d) ≤ Real.sqrt ((n * ρ ^ 2) ^ 2) :=
          Real.sqrt_le_sqrt h2
          _ = n * ρ ^ 2 := Real.sqrt_sq (mul_nonneg hn.le (sq_nonneg ρ))
      have h4 : Real.sqrt (2 * leCamDelta α β * (3 : ℝ) ^ d) / n ≤ ρ ^ 2 :=
        (div_le_iff₀ hn).mpr (by linarith)
      linarith
    calc min (L ^ 2 / ((d : ℝ) + 1)) (Real.sqrt (2 * leCamDelta α β * (3 : ℝ) ^ d) / n)
        = rTarget ^ 2 := (Real.sq_sqrt hrt_nn).symm
      _ ≤ (minimaxRadius n L α β (anisoDefAWeight s)) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hge 2

end ProblemDefinitionsAndL0

/-! ## Section 6: Lemma L5 (Theorem 2 — Unified ENNReal Kraft Duality) & Lemma L6 (Theorem 1 —
Uniform Non-Adaptive Exactness) -/

section KraftAndNonAdaptive

/-! ### Lemma L5 (Theorem 2): Unified Abstract Block-Selector Kraft Duality -/

/-- Exact `ENNReal` Kraft term: `0` at `⊤`, `⊤` at `0`, and `(exp(t) - 1)⁻¹` for `t ∈ (0, ∞)`. -/
noncomputable def kraftTerm (t : ℝ≥0∞) : ℝ≥0∞ :=
  if t = ⊤ then 0 else (ENNReal.ofReal (rexp t.toReal - 1))⁻¹

lemma kraftTerm_top : kraftTerm ⊤ = 0 := by simp [kraftTerm]

lemma kraftTerm_zero : kraftTerm 0 = ⊤ := by simp [kraftTerm, rexp_zero]

lemma kraftTerm_ofReal {x : ℝ} (hx : 0 < x) :
    kraftTerm (ENNReal.ofReal x) = ENNReal.ofReal (rexp x - 1)⁻¹ := by
  unfold kraftTerm
  rw [ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hx.le,
    ENNReal.ofReal_inv_of_pos (by linarith [one_lt_rexp hx])]

lemma kraftTerm_antitone : Antitone kraftTerm := by
  intro a b hab
  unfold kraftTerm
  by_cases hb : b = ⊤
  · rw [ite_eq_left hb]; exact zero_le
  · have ha : a ≠ ⊤ := ne_top_of_le_ne_top hb hab
    rw [ite_eq_right ha, ite_eq_right hb]
    exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (by
      linarith [rexp_mono (ENNReal.toReal_mono hb hab)]))

/-- Effective Rademacher block exponent `u_m(s, ρ) = min(n² ρ⁴ / (2 K), n ρ²)`. -/
noncomputable def blockExponent (n : ℝ) (K : ℕ) (r : ℝ) : ℝ :=
  min (n ^ 2 * r ^ 4 / (2 * (K : ℝ))) (n * r ^ 2)

lemma blockExponent_pos {n r : ℝ} {K : ℕ} (hn : 0 < n) (hK : 0 < K) (hr : 0 < r) :
    0 < blockExponent n K r :=
  lt_min (div_pos (mul_pos (sq_pos_of_pos hn) (pow_pos hr 4)) (by
    exact_mod_cast Nat.mul_pos (by norm_num) hK))
    (mul_pos hn (sq_pos_of_pos hr))

/-- Active smoothness set on block `R`: `{s ∈ 𝒮 | ∀ i ∈ R, w s i * ρ(s)² ≤ L²}`. -/
def activeSet {ι S : Type*} (L : ℝ) (w : S → ι → ℝ) (𝒮 : Set S) (R : Finset ι) (ρ : S → ℝ) :
  Set S :=
  {s ∈ 𝒮 | ∀ i ∈ R, w s i * (ρ s) ^ 2 ≤ L ^ 2}

/-- Scale-level Kraft infimum `t̃_m(ρ) = ⨅ s ∈ activeSet, ofReal(u_m(s, ρ)) ∈ ℝ≥0∞`. -/
noncomputable def kraftScale {ι S : Type*} (n L : ℝ) (w : S → ι → ℝ) (𝒮 : Set S)
    (R : Finset ι) (ρ : S → ℝ) : ℝ≥0∞ :=
  ⨅ s ∈ activeSet L w 𝒮 R ρ, ENNReal.ofReal (blockExponent n R.card (ρ s))

/-- Unified Kraft functional `Kraft(ρ) = ∑'_m kraftTerm(t̃_m(ρ)) ∈ ℝ≥0∞`. -/
noncomputable def kraftSum {ι μ S : Type*} (n L : ℝ) (w : S → ι → ℝ) (𝒮 : Set S)
    (R : μ → Finset ι) (ρ : S → ℝ) : ℝ≥0∞ :=
  ∑' m : μ, kraftTerm (kraftScale n L w 𝒮 (R m) ρ)

/-- Universal Kraft sufficiency multiplier `γ(α, β)` and constant `K(α, β, κ, B_tail)`. -/
noncomputable def kraftGamma (α β : ℝ) : ℝ :=
  1 + (leCamDelta α β)⁻¹ * max 0 (rlog (leCamC0 α β / α))

/-- Auxiliary definition `kraftConst`. -/
noncomputable def kraftConst (α β κ Btail : ℝ) : ℝ :=
  Real.sqrt (Btail + 4 * (Real.sqrt (κ * kraftGamma α β / 2) + kraftGamma α β) +
    Real.sqrt (8 * κ / (β * leCamDelta α β)) + 32 / (β * leCamDelta α β))

lemma one_le_kraftGamma {α β : ℝ} (hαβ : α + β < 1) : 1 ≤ kraftGamma α β := by
  unfold kraftGamma
  have h1 : 0 ≤ (leCamDelta α β)⁻¹ * max 0 (rlog (leCamC0 α β / α)) :=
    mul_nonneg (inv_nonneg.mpr (leCamDelta_pos hαβ).le) (le_max_left _ _)
  linarith

lemma kraftConst_pos {α β κ Btail : ℝ} (hβ : 0 < β) (hαβ : α + β < 1) (_hκ : 0 ≤ κ) (hB : 1 ≤
  Btail) :
    0 < kraftConst α β κ Btail := by
  unfold kraftConst
  apply Real.sqrt_pos.mpr
  have hγ : 0 < kraftGamma α β := lt_of_lt_of_le zero_lt_one (one_le_kraftGamma hαβ)
  have hδ : 0 < leCamDelta α β := leCamDelta_pos hαβ
  have h1 : 0 ≤ Real.sqrt (κ * kraftGamma α β / 2) := Real.sqrt_nonneg _
  have h2 : 0 ≤ Real.sqrt (8 * κ / (β * leCamDelta α β)) := Real.sqrt_nonneg _
  have h3 : 0 < 32 / (β * leCamDelta α β) := div_pos (by norm_num) (mul_pos hβ hδ)
  linarith

/-- **Lemma L5 / Theorem 2 (Part 1 — Kraft Necessity, no selector assumption):**
For ANY pairwise disjoint nonempty blocks `R_m`, `Achievable 𝒮 ρ → Kraft(ρ) ≤ ofReal(C_0(α, β))`. -/
theorem kraft_necessity {ι μ S : Type*} [Countable ι]
    {n L α β : ℝ} (hn : 0 < n) (hαβ : α + β < 1)
    {𝒮 : Set S} {w : S → ι → ℝ} (hw : ∀ s ∈ 𝒮, ∀ i, 0 ≤ w s i)
    {ρ : S → ℝ} (hρ : ∀ s ∈ 𝒮, 0 < ρ s)
    {R : μ → Finset ι} (hR_ne : ∀ m, (R m).Nonempty)
    (hR_disj : Pairwise (Function.onFun Disjoint R))
    (hach : Achievable n L α β w 𝒮 ρ) :
    kraftSum n L w 𝒮 R ρ ≤ ENNReal.ofReal (leCamC0 α β) := by
  classical
  rcases hach with ⟨ψ, ⟨hψm, hψ0, hψ1⟩, hI, hII⟩
  unfold kraftSum
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  let F' : Finset μ := F.filter (fun m => (activeSet L w 𝒮 (R m) ρ).Nonempty)
  have hF_eq : (∑ m ∈ F, kraftTerm (kraftScale n L w 𝒮 (R m) ρ)) =
      ∑ m ∈ F', kraftTerm (kraftScale n L w 𝒮 (R m) ρ) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ F) fun m hm hm' => ?_
    have hemp : activeSet L w 𝒮 (R m) ρ = ∅ := by
      by_contra hne
      exact hm' (Finset.mem_filter.mpr ⟨hm, Set.ne_empty_iff_nonempty.mp hne⟩)
    unfold kraftScale; rw [hemp]; simp [kraftTerm_top]
  rw [hF_eq]
  by_cases hF'ne : F'.Nonempty
  · -- Each `m ∈ F'` has finite `t_m = (kraftScale ...).toReal`
    have hfin : ∀ m ∈ F', kraftScale n L w 𝒮 (R m) ρ ≠ ⊤ := fun m hm => by
      rcases (Finset.mem_filter.mp hm).2 with ⟨s, hs⟩
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (biInf_le _ hs)
    let t : μ → ℝ := fun m => (kraftScale n L w 𝒮 (R m) ρ).toReal
    -- For every `ε > 0`, pick `s_m ∈ activeSet` with `blockExponent < t m + ε` and apply Lemma L4!
    have hbound_eps : ∀ ε : ℝ, 0 < ε →
        ∑ m ∈ F', (rexp (t m + ε) - 1)⁻¹ ≤ leCamC0 α β := by
      intro ε hε
      have hpick : ∀ m ∈ F', ∃ s ∈ activeSet L w 𝒮 (R m) ρ,
        blockExponent n (R m).card (ρ s) < t m + ε := by
        intro m hm
        have hlt : kraftScale n L w 𝒮 (R m) ρ < ENNReal.ofReal (t m + ε) := by
          rw [← ENNReal.ofReal_toReal (hfin m hm)]
          exact (ENNReal.ofReal_lt_ofReal_iff (by
            linarith [ENNReal.toReal_nonneg (a := kraftScale n L w 𝒮 (R m) ρ)])).mpr
            (by dsimp only [t]; linarith)
        unfold kraftScale at hlt
        simp only [iInf_lt_iff] at hlt
        rcases hlt with ⟨s, hs, hlt'⟩
        have hpos_b : 0 < blockExponent n (R m).card (ρ s) :=
          blockExponent_pos hn (hR_ne m).card_pos (hρ s hs.1)
        exact ⟨s, hs,
          (ENNReal.ofReal_lt_ofReal_iff (by
          linarith [ENNReal.toReal_nonneg (a := kraftScale n L w 𝒮 (R m) ρ)])).mp hlt'⟩
      choose s_of hs_of using fun m : {m // m ∈ F'} => hpick m.val m.property
      let sPick : μ → S :=
        fun m => if hm :
        m ∈ F' then s_of ⟨m,
        hm⟩ else Classical.choice ⟨(hs_of ⟨hF'ne.choose, hF'ne.choose_spec⟩).1.1⟩ |> fun _ =>
        s_of ⟨hF'ne.choose, hF'ne.choose_spec⟩
      have hlc := disjoint_block_rademacher_le_cam hn hαβ hF'ne R (fun m _ => hR_ne m)
        (fun m₁ _ m₂ _ hne => hR_disj hne) (fun m => ρ (sPick m))
        (fun m hm => hρ _ (by simp only [sPick, dite_eq_left hm]; exact (hs_of ⟨m, hm⟩).1.1))
        hψm hψ0 hψ1 hI (fun m hm σ => by
          have hs_mem : sPick m ∈ activeSet L w 𝒮 (R m) ρ := by
            simp only [sPick, dite_eq_left hm]; exact (hs_of ⟨m, hm⟩).1
          exact hII (sPick m) hs_mem.1 _
            (radVec_mem_H1Centered (hw _ hs_mem.1) (hR_ne m) hs_mem.2 σ))
      refine le_trans ?_ hlc
      refine Finset.sum_le_sum fun m hm => ?_
      have hlt_m : blockExponent n (R m).card (ρ (sPick m)) < t m + ε := by
        simp only [sPick, dite_eq_left hm]; exact (hs_of ⟨m, hm⟩).2
      have hpos_u : 0 < blockExponent n (R m).card (ρ (sPick m)) :=
        blockExponent_pos hn (hR_ne m).card_pos (hρ _ (by
          simp only [sPick, dite_eq_left hm]; exact (hs_of ⟨m, hm⟩).1.1))
      unfold blockExponent at hlt_m hpos_u
      exact inv_anti₀ (by linarith [one_lt_rexp hpos_u]) (by linarith [rexp_mono hlt_m.le])
    -- Deduce `0 < t m` for every `m ∈ F'`
    have ht_pos : ∀ m ∈ F', 0 < t m := by
      intro m hm
      by_contra hle; push Not at hle
      have ht0 : t m = 0 := le_antisymm hle ENNReal.toReal_nonneg
      let ε := leCamDelta α β / 2
      have hε : 0 < ε := by dsimp only [ε]; linarith [leCamDelta_pos hαβ]
      have h1 : (rexp ε - 1)⁻¹ ≤ leCamC0 α β := by
        have hsingle : (rexp (t m + ε) - 1)⁻¹ ≤ ∑ j ∈ F', (rexp (t j + ε) - 1)⁻¹ :=
          Finset.single_le_sum (f := fun j => (rexp (t j + ε) - 1)⁻¹) (fun j _ => inv_nonneg.mpr (by
            have : 0 ≤ t j + ε := add_nonneg ENNReal.toReal_nonneg hε.le
            linarith [one_le_rexp this])) hm
        rw [ht0, zero_add] at hsingle
        exact hsingle.trans (hbound_eps ε hε)
      have h2 := (inv_rexp_sub_one_le_leCamC0_iff hαβ hε).mp h1
      dsimp only [ε] at h2; linarith [leCamDelta_pos hαβ]
    -- Take `ε → 0⁺` via continuity of the finite sum
    have hreal_le : ∑ m ∈ F', (rexp (t m) - 1)⁻¹ ≤ leCamC0 α β := by
      have hlim : Tendsto (fun k : ℕ => ∑ m ∈ F', (rexp (t m + ((k : ℝ) + 1)⁻¹) - 1)⁻¹)
          atTop (𝓝 (∑ m ∈ F', (rexp (t m) - 1)⁻¹)) := by
        refine tendsto_finsetSum F' fun m hm => ?_
        have h0 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R :=
            ℝ)).atTop_add tendsto_const_nhds)
        have hadd : Tendsto (fun k : ℕ => t m + ((k : ℝ) + 1)⁻¹) atTop (𝓝 (t m)) := by
          simpa using tendsto_const_nhds.add h0
        have hsub :
          Tendsto (fun k : ℕ => rexp (t m + ((k : ℝ) + 1)⁻¹) - 1) atTop (𝓝 (rexp (t m) - 1)) :=
          (continuous_rexp.continuousAt.tendsto.comp hadd).sub tendsto_const_nhds
        exact hsub.inv₀ (by linarith [one_lt_rexp (ht_pos m hm)])
      exact le_of_tendsto hlim (Eventually.of_forall fun k => hbound_eps _ (by positivity))
    have hsum_eq : (∑ m ∈ F', kraftTerm (kraftScale n L w 𝒮 (R m) ρ)) =
        ENNReal.ofReal (∑ m ∈ F', (rexp (t m) - 1)⁻¹) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun m hm => inv_nonneg.mpr (by
        linarith [one_lt_rexp (ht_pos m hm)]))]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [← ENNReal.ofReal_toReal (hfin m hm)]
      exact kraftTerm_ofReal (ht_pos m hm)
    rw [hsum_eq]
    exact ENNReal.ofReal_le_ofReal hreal_le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF'ne, Finset.sum_empty]
    exact zero_le

/-- **Lemma L5 / Theorem 2 (Part 2 — Kraft Sufficiency via Deterministic Union-of-χ² Test):**
Under `(H-card)` and `(H-sel)`, `Kraft(ρ) ≤ ofReal(C_0(α, β))` implies `AchievableDet` (hence
`Achievable`)
at radius `kraftConst(α, β, κ, B_tail) * ρ`. -/
theorem kraft_sufficiency {ι μ S : Type*} [Countable ι] [Countable μ]
    {n L α β κ Btail : ℝ} (hn : 0 < n) (hL : 0 < L) (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1)
    (hκ : 1 ≤ κ) (hBtail : 1 ≤ Btail)
    {𝒮 : Set S} {w : S → ι → ℝ} (hw : ∀ s ∈ 𝒮, ∀ i, 1 ≤ w s i)
    {ρ : S → ℝ} (hρ : ∀ s ∈ 𝒮, 0 < ρ s)
    {R Q : μ → Finset ι} (hR_ne : ∀ m, (R m).Nonempty) (hQ_ne : ∀ m, (Q m).Nonempty)
    (hcard : ∀ m, ((Q m).card : ℝ) ≤ κ * ((R m).card : ℝ))
    (hsel : ∀ s ∈ 𝒮, (ρ s) ^ 2 ≤ L ^ 2 / Btail →
      ∃ m : μ, s ∈ activeSet L w 𝒮 (R m) ρ ∧ ∀ i ∉ Q m, L ^ 2 / (Btail * (ρ s) ^ 2) ≤ w s i)
    (hkraft : kraftSum n L w 𝒮 R ρ ≤ ENNReal.ofReal (leCamC0 α β)) :
    AchievableDet n L α β w 𝒮 (fun s => kraftConst α β κ Btail * ρ s) := by
  classical
  have hC0 : 0 < leCamC0 α β := leCamC0_pos hαβ
  have hδ : 0 < leCamDelta α β := leCamDelta_pos hαβ
  let γ := kraftGamma α β
  have hγ1 : 1 ≤ γ := one_le_kraftGamma hαβ
  have hγ0 : 0 < γ := lt_of_lt_of_le zero_lt_one hγ1
  let Mact := {m : μ // (activeSet L w 𝒮 (R m) ρ).Nonempty}
  let t : μ → ℝ := fun m => (kraftScale n L w 𝒮 (R m) ρ).toReal
  have ht_ge_δ : ∀ m : Mact, leCamDelta α β ≤ t m.val ∧ kraftScale n L w 𝒮 (R m.val) ρ ≠ ⊤ := by
    intro m
    have hfin : kraftScale n L w 𝒮 (R m.val) ρ ≠ ⊤ := by
      rcases m.property with ⟨s, hs⟩
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (biInf_le _ hs)
    have hterm_le : kraftTerm (kraftScale n L w 𝒮 (R m.val) ρ) ≤ ENNReal.ofReal (leCamC0 α β) :=
      (le_tsum _ m.val).trans hkraft
    have ht_pos : 0 < t m.val := by
      by_contra hle; push Not at hle
      have ht0 : t m.val = 0 := le_antisymm hle ENNReal.toReal_nonneg
      have hsc0 : kraftScale n L w 𝒮 (R m.val) ρ = 0 := by
        dsimp only [t] at ht0
        rw [← ENNReal.ofReal_toReal hfin, ht0, ENNReal.ofReal_zero]
      rw [hsc0, kraftTerm_zero] at hterm_le
      exact ENNReal.ofReal_ne_top (top_le_iff.mp hterm_le)
    rw [← ENNReal.ofReal_toReal hfin, kraftTerm_ofReal ht_pos] at hterm_le
    have hreal := (ENNReal.ofReal_le_ofReal_iff hC0.le).mp hterm_le
    exact ⟨(inv_rexp_sub_one_le_leCamC0_iff hαβ ht_pos).mp hreal, hfin⟩
  let τ : μ → ℝ := fun m => (2 / n) * (Real.sqrt (((Q m).card : ℝ) * (γ * t m)) + γ * t m)
  let A : Set (ι → ℝ) := ⋃ m : Mact, {y | τ m.val < quadStat n (Q m.val) y}
  have hA : MeasurableSet A :=
    MeasurableSet.iUnion fun m =>
      (measurable_quadStat n (Q m.val)) (measurableSet_Ioi_real (τ m.val))
  refine ⟨A, hA, ?_, ?_⟩
  · -- Type I error ≤ α
    have hle1 : seqMeasure n 0 A ≤ ∑' m : Mact, ENNReal.ofReal (rexp (-(γ * t m.val))) := by
      calc seqMeasure n 0 A
          ≤ ∑' m : Mact, seqMeasure n 0 {y | τ m.val < quadStat n (Q m.val) y} :=
            (seqMeasure n 0).iUnion_countable_le _
        _ ≤ ∑' m : Mact, seqMeasure n 0 {y | τ m.val ≤ quadStat n (Q m.val) y} :=
            tsum_le_tsum fun m => (seqMeasure n 0).mono fun y hy => by
              dsimp only [Set.mem_ofPred_eq] at hy ⊢; exact hy.le
        _ ≤ ∑' m : Mact, ENNReal.ofReal (rexp (-(γ * t m.val))) :=
            tsum_le_tsum fun m =>
              laurent_massart_block_tail hn (hQ_ne m.val)
                (mul_nonneg hγ0.le (hδ.le.trans (ht_ge_δ m).1))
    have hle2 : (∑' m : Mact, ENNReal.ofReal (rexp (-(γ * t m.val)))) ≤
        ENNReal.ofReal (α / leCamC0 α β) * kraftSum n L w 𝒮 R ρ := by
      rw [kraftSum, ← ENNReal.tsum_mul_left]
      have hsub : (∑' m : Mact, ENNReal.ofReal (rexp (-(γ * t m.val)))) =
          ∑' m : μ,
            if (activeSet L w 𝒮 (R m) ρ).Nonempty then ENNReal.ofReal (rexp (-(γ * t m))) else 0 :=
            by
        change (∑' m : ({m : μ | (activeSet L w 𝒮 (R m) ρ).Nonempty} : Set μ),
          ENNReal.ofReal (rexp (-(γ * t m.val)))) = _
        rw [← tsum_subtype_eq_of_support_subset (s := {m : μ | (activeSet L w 𝒮 (R m) ρ).Nonempty})
          (f := fun m : μ =>
            if (activeSet L w 𝒮 (R m) ρ).Nonempty then ENNReal.ofReal (rexp (-(γ * t m))) else 0)]
        · refine tsum_congr fun m => (ite_eq_left m.property).symm
        · intro m hm;
            simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hm
          exact hm.1
      rw [hsub]
      refine tsum_le_tsum fun m => ?_
      by_cases hm : (activeSet L w 𝒮 (R m) ρ).Nonempty
      · rw [ite_eq_left hm]
        let ma : Mact := ⟨m, hm⟩
        have htm : leCamDelta α β ≤ t m := (ht_ge_δ ma).1
        have hfin : kraftScale n L w 𝒮 (R m) ρ ≠ ⊤ := (ht_ge_δ ma).2
        have htpos : 0 < t m := lt_of_lt_of_le hδ htm
        rw [← ENNReal.ofReal_toReal hfin, kraftTerm_ofReal htpos,
          ← ENNReal.ofReal_mul (div_nonneg hα.le hC0.le)]
        apply ENNReal.ofReal_le_ofReal
        have hexp_ge : rlog (leCamC0 α β / α) ≤ (γ - 1) * t m := by
          have h1 : γ - 1 = (leCamDelta α β)⁻¹ * max 0 (rlog (leCamC0 α β / α)) := by
            dsimp only [γ, kraftGamma]; ring
          rw [h1]
          calc rlog (leCamC0 α β / α) ≤ max 0 (rlog (leCamC0 α β / α)) := le_max_right _ _
            _ = (leCamDelta α β)⁻¹ * max 0 (rlog (leCamC0 α β / α)) * leCamDelta α β := by
              field_simp [hδ.ne']
            _ ≤ (leCamDelta α β)⁻¹ * max 0 (rlog (leCamC0 α β / α)) * t m :=
                mul_le_mul_of_nonneg_left htm (mul_nonneg (inv_nonneg.mpr hδ.le) (le_max_left _ _))
        have h1 : rexp (-(γ * t m)) ≤ (α / leCamC0 α β) * rexp (-t m) := by
          have hlog_eq : α / leCamC0 α β = rexp (-rlog (leCamC0 α β / α)) := by
            rw [rexp_neg, rexp_rlog (div_pos hC0 hα), inv_div]
          rw [hlog_eq, ← rexp_add]
          apply rexp_mono; linarith
        have h2 : rexp (-t m) ≤ (rexp (t m) - 1)⁻¹ := by
          rw [rexp_neg]
          exact inv_anti₀ (by linarith [one_lt_rexp htpos]) (by linarith)
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (div_nonneg hα.le hC0.le))
      · rw [ite_eq_right hm]; exact zero_le
    calc seqMeasure n 0 A
        ≤ ENNReal.ofReal (α / leCamC0 α β) * kraftSum n L w 𝒮 R ρ := hle1.trans hle2
      _ ≤ ENNReal.ofReal (α / leCamC0 α β) * ENNReal.ofReal (leCamC0 α β) :=
          mul_le_mul_of_nonneg_left hkraft (zero_le)
      _ = ENNReal.ofReal α := by
          rw [← ENNReal.ofReal_mul (div_nonneg hα.le hC0.le), div_mul_cancel₀ _ hC0.ne']
  · -- Type II error ≤ β
    intro s hs θ hθ
    let K := kraftConst α β κ Btail
    have hK_sq : K ^ 2 = Btail + 4 * (Real.sqrt (κ * γ / 2) + γ) +
        Real.sqrt (8 * κ / (β * leCamDelta α β)) + 32 / (β * leCamDelta α β) := by
      dsimp only [K, kraftConst, γ]
      exact Real.sq_sqrt (by
        have : 0 < 32 / (β * leCamDelta α β) := div_pos (by norm_num) (mul_pos hβ hδ)
        have : 0 ≤ Real.sqrt (κ * kraftGamma α β / 2) := Real.sqrt_nonneg _
        have : 0 ≤ Real.sqrt (8 * κ / (β * leCamDelta α β)) := Real.sqrt_nonneg _
        linarith)
    have hρs : 0 < ρ s := hρ s hs
    have hρ_le : (ρ s) ^ 2 ≤ L ^ 2 / Btail := by
      by_contra hgt; push Not at hgt
      have hK_gt : Btail < K ^ 2 := by
        rw [hK_sq]
        have : 0 < 32 / (β * leCamDelta α β) := div_pos (by norm_num) (mul_pos hβ hδ)
        have : 0 ≤ Real.sqrt (κ * γ / 2) := Real.sqrt_nonneg _
        have : 0 ≤ Real.sqrt (8 * κ / (β * leCamDelta α β)) := Real.sqrt_nonneg _
        linarith
      have h1 : L ^ 2 < (K * ρ s) ^ 2 := by
        rw [mul_pow]
        have hBρ : L ^ 2 < (ρ s) ^ 2 * Btail := (div_lt_iff₀ (by linarith)).mp hgt
        nlinarith [sq_pos_of_pos hρs]
      have h2 : ENNReal.ofReal ((K * ρ s) ^ 2) ≤ ENNReal.ofReal (L ^ 2) :=
        hθ.2.trans (l2Sq_le_of_mem_ellipsoid (hw s hs) hθ.1)
      have h3 := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg L)).mp h2
      linarith
    obtain ⟨mStar, hmStar_act, houter⟩ := hsel s hs hρ_le
    let mA : Mact := ⟨mStar, ⟨s, hmStar_act⟩⟩
    have hsub : Aᶜ ⊆ {y | quadStat n (Q mStar) y ≤ τ mStar} := by
      intro y hy
      simp only [Set.mem_compl_iff, A, Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_lt] at hy
      exact hy mA
    refine ((seqMeasure n θ).mono hsub).trans ?_
    have hμ_ge : (K ^ 2 - Btail) * (ρ s) ^ 2 ≤ ∑ i ∈ Q mStar, (θ i) ^ 2 := by
      have h1 := sum_sq_block_ge_of_mem_H1 (fun i => zero_le_one.trans (hw s hs i))
        (div_pos (sq_pos_of_pos hL) (mul_pos (by linarith) (sq_pos_of_pos hρs))) houter hθ
      have h2 : L ^ 2 / (L ^ 2 / (Btail * (ρ s) ^ 2)) = Btail * (ρ s) ^ 2 := by
        have hL2 : L ^ 2 ≠ 0 := (sq_pos_of_pos hL).ne'
        field_simp [hL2]
      rw [h2, mul_pow] at h1
      linarith
    have htm_ge : leCamDelta α β ≤ t mStar := (ht_ge_δ mA).1
    have htm_le : t mStar ≤ blockExponent n (R mStar).card (ρ s) := by
      have hle :=
        biInf_le (f := fun s' => ENNReal.ofReal (blockExponent n (R mStar).card (ρ s'))) hmStar_act
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      rwa [ENNReal.toReal_ofReal (blockExponent_pos hn (hR_ne mStar).card_pos hρs).le] at hto
    have htm_le1 : t mStar ≤ n ^ 2 * (ρ s) ^ 4 / (2 * ((R mStar).card : ℝ)) :=
      htm_le.trans (min_le_left _ _)
    have htm_le2 : t mStar ≤ n * (ρ s) ^ 2 := htm_le.trans (min_le_right _ _)
    have hQm_pos : (0 : ℝ) < ((Q mStar).card : ℝ) := by exact_mod_cast (hQ_ne mStar).card_pos
    have hRm_pos : (0 : ℝ) < ((R mStar).card : ℝ) := by exact_mod_cast (hR_ne mStar).card_pos
    have h1 : 2 * τ mStar ≤ 4 * (Real.sqrt (κ * γ / 2) + γ) * (ρ s) ^ 2 := by
      dsimp only [τ]
      have hrad : ((Q mStar).card : ℝ) * (γ * t mStar) ≤ (κ * γ / 2) * (n * (ρ s) ^ 2) ^ 2 := by
        have hprod : ((R mStar).card : ℝ) * t mStar ≤ n ^ 2 * (ρ s) ^ 4 / 2 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((R mStar).card : ℝ))).mp htm_le1
          linarith
        calc ((Q mStar).card : ℝ) * (γ * t mStar)
            ≤ (κ * ((R mStar).card : ℝ)) * (γ * t mStar) :=
              mul_le_mul_of_nonneg_right (hcard mStar) (mul_nonneg hγ0.le (hδ.le.trans htm_ge))
          _ = κ * γ * (((R mStar).card : ℝ) * t mStar) := by ring
          _ ≤ κ * γ * (n ^ 2 * (ρ s) ^ 4 / 2) :=
            mul_le_mul_of_nonneg_left hprod (mul_nonneg (by linarith) hγ0.le)
          _ = (κ * γ / 2) * (n * (ρ s) ^ 2) ^ 2 := by ring
      have hsq : Real.sqrt (((Q mStar).card : ℝ) * (γ * t mStar)) ≤
        Real.sqrt (κ * γ / 2) * (n * (ρ s) ^ 2) := by
        calc Real.sqrt (((Q mStar).card : ℝ) * (γ * t mStar))
            ≤ Real.sqrt ((κ * γ / 2) * (n * (ρ s) ^ 2) ^ 2) := Real.sqrt_le_sqrt hrad
          _ = Real.sqrt (κ * γ / 2) * Real.sqrt ((n * (ρ s) ^ 2) ^ 2) :=
              Real.sqrt_mul (by positivity) _
          _ = Real.sqrt (κ * γ / 2) * (n * (ρ s) ^ 2) := by
            rw [Real.sqrt_sq (mul_nonneg hn.le (sq_nonneg _))]
      have hγt : γ * t mStar ≤ γ * (n * (ρ s) ^ 2) := mul_le_mul_of_nonneg_left htm_le2 hγ0.le
      calc 2 * ((2 / n) * (Real.sqrt (((Q mStar).card : ℝ) * (γ * t mStar)) + γ * t mStar))
          = (4 / n) * (Real.sqrt (((Q mStar).card : ℝ) * (γ * t mStar)) + γ * t mStar) := by ring
        _ ≤ (4 / n) * (Real.sqrt (κ * γ / 2) * (n * (ρ s) ^ 2) + γ * (n * (ρ s) ^ 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 4 * (Real.sqrt (κ * γ / 2) + γ) * (ρ s) ^ 2 := by field_simp [hn.ne']
    have h2 : 32 / (β * n) ≤ (32 / (β * leCamDelta α β)) * (ρ s) ^ 2 := by
      have hδn : leCamDelta α β ≤ n * (ρ s) ^ 2 := htm_ge.trans htm_le2
      have hinv : 1 / n ≤ (ρ s) ^ 2 / leCamDelta α β := by
        rw [div_le_div_iff₀ hn hδ]; linarith
      calc 32 / (β * n) = (32 / β) * (1 / n) := by ring
        _ ≤ (32 / β) * ((ρ s) ^ 2 / leCamDelta α β) := mul_le_mul_of_nonneg_left hinv (by
          positivity)
        _ = (32 / (β * leCamDelta α β)) * (ρ s) ^ 2 := by ring
    have h3 : 4 * Real.sqrt ((Q mStar).card : ℝ) / (Real.sqrt β * n) ≤
        Real.sqrt (8 * κ / (β * leCamDelta α β)) * (ρ s) ^ 2 := by
      have hQ_le : ((Q mStar).card : ℝ) ≤ κ * (n ^ 2 * (ρ s) ^ 4 / (2 * leCamDelta α β)) := by
        have hR_le : ((R mStar).card : ℝ) ≤ n ^ 2 * (ρ s) ^ 4 / (2 * leCamDelta α β) := by
          have h1' : leCamDelta α β ≤ n ^ 2 * (ρ s) ^ 4 / (2 * ((R mStar).card : ℝ)) :=
            htm_ge.trans htm_le1
          have h2' := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((R mStar).card : ℝ))).mp h1'
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * leCamDelta α β)]
          linarith
        exact (hcard mStar).trans (mul_le_mul_of_nonneg_left hR_le (by linarith))
      have hsq : (4 * Real.sqrt ((Q mStar).card : ℝ) / (Real.sqrt β * n)) ^ 2 ≤
          (Real.sqrt (8 * κ / (β * leCamDelta α β)) * (ρ s) ^ 2) ^ 2 := by
        rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
          Real.sq_sqrt hβ.le,
          Real.sq_sqrt (by positivity : 0 ≤ 8 * κ / (β * leCamDelta α β))]
        have hle' := mul_le_mul_of_nonneg_left hQ_le (by norm_num : (0 : ℝ) ≤ 16)
        have hden : 0 < β * n ^ 2 := mul_pos hβ (sq_pos_of_pos hn)
        rw [div_le_iff₀ hden]
        have heq : 8 * κ / (β * leCamDelta α β) * ((ρ s) ^ 2) ^ 2 * (β * n ^ 2) =
            16 * (κ * (n ^ 2 * (ρ s) ^ 4 / (2 * leCamDelta α β))) := by
          field_simp [hβ.ne', hδ.ne']; ring
        linarith
      nlinarith [div_nonneg (mul_nonneg (by
        norm_num : (0 : ℝ) ≤ 4) (Real.sqrt_nonneg ((Q mStar).card : ℝ)))
          (mul_nonneg (Real.sqrt_nonneg β) hn.le),
        mul_nonneg (Real.sqrt_nonneg (8 * κ / (β * leCamDelta α β))) (sq_nonneg (ρ s))]
    have hτ_nn : 0 ≤ τ mStar := mul_nonneg (by positivity)
      (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hγ0.le (hδ.le.trans htm_ge)))
    have hsum_le : 2 * τ mStar + 32 / (β * n) +
      4 * Real.sqrt ((Q mStar).card : ℝ) / (Real.sqrt β * n) ≤
        ∑ i ∈ Q mStar, (θ i) ^ 2 := by
      have hcoeff : (4 * (Real.sqrt (κ * γ / 2) + γ) + Real.sqrt (8 * κ / (β * leCamDelta α β)) +
          32 / (β * leCamDelta α β)) * (ρ s) ^ 2 = (K ^ 2 - Btail) * (ρ s) ^ 2 := by
        rw [hK_sq]; ring
      linarith
    exact noncentral_chi2_typeII hn θ (hQ_ne mStar) hβ hτ_nn
      (by linarith [show 0 ≤ 32 / (β * n) by positivity,
            show 0 ≤ 4 * Real.sqrt ((Q mStar).card : ℝ) / (Real.sqrt β * n) by positivity])
      (by linarith [show 0 ≤ 4 * Real.sqrt ((Q mStar).card : ℝ) / (Real.sqrt β * n) by positivity])
      (by linarith [show 0 ≤ 32 / (β * n) by positivity])

/-! ### Lemma L6 (Theorem 1): Uniform Non-Adaptive Minimax Exactness -/

/-- Universal `(α, β)`-only lower constant `c_low(α, β) = √(2δ) / (1 + 2 √δ)`. -/
noncomputable def cLow (α β : ℝ) : ℝ :=
  Real.sqrt (2 * leCamDelta α β) / (1 + 2 * Real.sqrt (leCamDelta α β))

/-- Universal `(α, β)`-only upper constant `C_up(α, β)`. -/
noncomputable def cUp (α β : ℝ) : ℝ :=
  4 * Real.sqrt (rlog (1 / α)) + 4 * rlog (1 / α) + 4 / Real.sqrt β + 32 / β

lemma cLow_pos {α β : ℝ} (hαβ : α + β < 1) : 0 < cLow α β :=
  div_pos (Real.sqrt_pos.mpr (by linarith [leCamDelta_pos hαβ])) (by positivity)

lemma cLow_lt_one {α β : ℝ} (hαβ : α + β < 1) : cLow α β < 1 := by
  unfold cLow
  rw [div_lt_one (by positivity : 0 < 1 + 2 * Real.sqrt (leCamDelta α β))]
  have h2 : Real.sqrt (2 * leCamDelta α β) = Real.sqrt 2 * Real.sqrt (leCamDelta α β) :=
    Real.sqrt_mul (by norm_num) _
  have hs2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [h2]; nlinarith [Real.sqrt_pos.mpr (leCamDelta_pos hαβ)]

lemma one_lt_cUp {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    1 < cUp α β := by
  unfold cUp
  have hl : 0 < rlog (1 / α) := rlog_pos (by rw [one_lt_div hα0]; exact hα1)
  have h32 : 32 < 32 / β := by rw [lt_div_iff₀ hβ0]; linarith
  have : 0 ≤ 4 * Real.sqrt (rlog (1 / α)) := by positivity
  have : 0 ≤ 4 / Real.sqrt β := by positivity
  linarith

/-- Non-adaptive minimax proxy `r_n²(s) = min(L², ⨅ D ≥ 1, L² a_{D+1}^{-s} + √D / n)` (0-indexed
`a`). -/
noncomputable def nonAdaptProxy (n L : ℝ) (a : ℕ → ℝ) (s : ℝ) : ℝ :=
  min (L ^ 2) (⨅ k : ℕ, L ^ 2 * rpow (a (k + 1)) (-s) + Real.sqrt ((k + 1 : ℕ) : ℝ) / n)

lemma nonAdaptProxy_le_L_sq (n L : ℝ) (a : ℕ → ℝ) (s : ℝ) : nonAdaptProxy n L a s ≤ L ^ 2 :=
  min_le_left _ _

lemma nonAdaptProxy_le_at {n L : ℝ} (hn : 0 < n) (a : ℕ →
  ℝ) (ha : ∀ j, 0 < a j) (s : ℝ) (D : ℕ) (hD : 1 ≤ D) :
    nonAdaptProxy n L a s ≤ L ^ 2 * rpow (a D) (-s) + Real.sqrt (D : ℝ) / n := by
  refine (min_le_right _ _).trans ?_
  have hbdd :
    BddBelow (Set.range fun k : ℕ =>
    L ^ 2 * rpow (a (k + 1)) (-s) + Real.sqrt ((k + 1 : ℕ) : ℝ) / n) :=
    ⟨0, (by
      rintro _ ⟨k, rfl⟩
      exact add_nonneg (mul_nonneg (sq_nonneg L) (rpow_nonneg (ha _) _))
        (div_nonneg (Real.sqrt_nonneg _) hn.le))⟩
  have hle := ciInf_le hbdd (D - 1)
  rwa [Nat.sub_add_cancel hD] at hle

/-- Oracle cutoff integer `D_0 ≥ 1` for Theorem 1 and Lemma L7.3 (when `n L² ≥ √(2 δ)`). -/
lemma nonAdapt_oracle_exists {n L α β s : ℝ} (hn : 0 < n) (hL : 0 < L)
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) (hs : 0 < s)
    {a : ℕ → ℝ} (ha0 : a 0 = 1) (hamono : Monotone a) (_hatop : Tendsto a atTop atTop)
    (hnL : Real.sqrt (2 * leCamDelta α β) ≤ n * L ^ 2) :
    ∃ D0 : ℕ, 1 ≤ D0 ∧
      Real.sqrt (2 * leCamDelta α β) * Real.sqrt (D0 : ℝ) / n ≤ L ^ 2 * rpow (a (D0 - 1)) (-s) ∧
      L ^ 2 * rpow (a D0) (-s) < Real.sqrt (2 * leCamDelta α β) * Real.sqrt ((D0 + 1 : ℕ) : ℝ) / n ∧
      Real.sqrt (2 * leCamDelta α β) * Real.sqrt (D0 : ℝ) / n ≤
        (minimaxRadius n L α β (fun j => rpow (a j) s)) ^ 2 := by
  classical
  have hδ : 0 < leCamDelta α β := leCamDelta_pos hαβ
  let c1 : ℝ := Real.sqrt (2 * leCamDelta α β)
  have hc1 : 0 < c1 := Real.sqrt_pos.mpr (by linarith)
  have ha1 : ∀ j, 1 ≤ a j := fun j => ha0 ▸ hamono (Nat.zero_le j)
  have ha_pos : ∀ j, 0 < a j := fun j => lt_of_lt_of_le zero_lt_one (ha1 j)
  let P : ℕ → Prop := fun D => 1 ≤ D ∧ c1 * Real.sqrt (D : ℝ) / n ≤ L ^ 2 * rpow (a (D - 1)) (-s)
  have hP1 : P 1 := by
    refine ⟨le_rfl, ?_⟩
    simp only [Nat.cast_one, Real.sqrt_one, mul_one, Nat.sub_self, ha0, one_rpow]
    rw [div_le_iff₀ hn]; linarith
  let Bnd : ℕ := Nat.ceil ((n * L ^ 2 / c1) ^ 2) + 1
  have hPbdd : ∀ D, P D → D ≤ Bnd := by
    intro D ⟨hD1, hDle⟩
    have hrle : rpow (a (D - 1)) (-s) ≤ 1 := by
      rw [← one_rpow (-s), rpow_neg (ha_pos _), one_rpow]
      have : 1 ≤ rpow (a (D - 1)) s := by
        rw [← one_rpow s]; exact rpow_le_rpow zero_lt_one (ha1 _) hs.le
      exact inv_le_one_of_one_le₀ this
    have h1 : c1 * Real.sqrt (D : ℝ) ≤ n * L ^ 2 := by
      have := (div_le_iff₀ hn).mp hDle
      nlinarith [sq_nonneg L]
    have h2 : Real.sqrt (D : ℝ) ≤ n * L ^ 2 / c1 := (le_div_iff₀ hc1).mpr (by linarith)
    have h3 : (D : ℝ) ≤ (n * L ^ 2 / c1) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
      rwa [Real.sq_sqrt (Nat.cast_nonneg D)] at this
    have h4 : D ≤ Nat.ceil ((n * L ^ 2 / c1) ^ 2) := Nat.le_ceil _ |> fun h => by
      exact_mod_cast h3.trans h
    omega
  let D0 : ℕ := Nat.findGreatest P Bnd
  have hD0_P : P D0 := Nat.findGreatest_spec (m := 1) (hPbdd 1 hP1) hP1
  have hD0_not : ¬ P (D0 + 1) := by
    intro hPsucc
    have hle := Nat.le_findGreatest (hPbdd (D0 + 1) hPsucc) hPsucc
    omega
  have hD0_next : L ^ 2 * rpow (a D0) (-s) < c1 * Real.sqrt ((D0 + 1 : ℕ) : ℝ) / n := by
    by_contra hge; push Not at hge
    exact hD0_not ⟨by omega, by simpa using hge⟩
  -- Lower bound `c1 √D0 / n ≤ (minimaxRadius)²` via Lemma L4 on `B = Finset.range D0`
  have hw1 : ∀ j, 1 ≤ rpow (a j) s := fun j => by
    rw [← one_rpow s]; exact rpow_le_rpow zero_lt_one (ha1 j) hs.le
  let ρ0 := Real.sqrt (c1 * Real.sqrt (D0 : ℝ) / n)
  have hρ0_le : ρ0 ≤ minimaxRadius n L α β (fun j => rpow (a j) s) := by
    refine le_minimaxRadius_of_not_achievable hL hα.le hw1 fun ρ hρ hlt ⟨ψ, ⟨hψm, hψ0, hψ1⟩, hI,
      hII⟩ => ?_
    have hρ2 : ρ ^ 2 < c1 * Real.sqrt (D0 : ℝ) / n := by
      have := pow_lt_pow_left₀ hlt hρ.le (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (by positivity)] at this
    let B : Finset ℕ := Finset.range D0
    have hB_card : B.card = D0 := Finset.card_range D0
    have hB_ne : B.Nonempty := Finset.card_pos.mp (by rw [hB_card]; omega)
    have hmem : ∀ σ : B → Bool, radVec B ρ σ ∈ H1Centered (fun j => rpow (a j) s) L ρ := fun σ =>
      radVec_mem_H1Centered (fun j => zero_le_one.trans (hw1 j)) hB_ne (fun j hj => by
        have hj' : j ≤ D0 - 1 := by have := Finset.mem_range.mp hj; omega
        have haj : rpow (a j) s ≤ rpow (a (D0 - 1)) s := rpow_le_rpow (ha_pos j) (hamono hj') hs.le
        have hρ_le_L : ρ ^ 2 ≤ L ^ 2 * rpow (a (D0 - 1)) (-s) := hρ2.le.trans hD0_P.2
        calc rpow (a j) s * ρ ^ 2
            ≤ rpow (a (D0 - 1)) s * (L ^ 2 * rpow (a (D0 - 1)) (-s)) :=
              mul_le_mul haj hρ_le_L (sq_nonneg ρ) (rpow_nonneg (ha_pos _) _)
          _ = L ^ 2 * (rpow (a (D0 - 1)) s * rpow (a (D0 - 1)) (-s)) := by ring
          _ = L ^ 2 := by
            rw [← rpow_add (ha_pos _), add_neg_cancel, rpow_zero (ha_pos _), mul_one]) σ
    have hlc :=
      disjoint_block_rademacher_le_cam (μ := Unit) hn hαβ (M := {()}) (Finset.singleton_nonempty ())
      (fun _ => B) (fun _ _ => hB_ne) (fun _ _ _ _ h => absurd rfl h) (fun _ => ρ) (fun _ _ => hρ)
      hψm hψ0 hψ1 hI (fun _ _ σ => hII () trivial _ (hmem σ))
    simp only [Finset.sum_singleton] at hlc
    have hexp_pos : 0 < min (n ^ 2 * ρ ^ 4 / (2 * (B.card : ℝ))) (n * ρ ^ 2) :=
      lt_min (div_pos (mul_pos (sq_pos_of_pos hn) (pow_pos hρ 4)) (by
        exact_mod_cast Nat.mul_pos (by norm_num) hB_ne.card_pos))
        (mul_pos hn (sq_pos_of_pos hρ))
    have hge_δ := (inv_rexp_sub_one_le_leCamC0_iff hαβ hexp_pos).mp hlc
    have h1 : leCamDelta α β ≤ n ^ 2 * ρ ^ 4 / (2 * (D0 : ℝ)) := by
      have := hge_δ.trans (min_le_left _ _); rwa [hB_card] at this
    have h2 : n * ρ ^ 2 < c1 * Real.sqrt (D0 : ℝ) := (lt_div_iff₀ hn).mp hρ2 |> fun h => by linarith
    have h3 : (n * ρ ^ 2) ^ 2 < (c1 * Real.sqrt (D0 : ℝ)) ^ 2 :=
      pow_lt_pow_left₀ h2 (mul_nonneg hn.le (sq_nonneg ρ)) (by norm_num)
    dsimp only [c1] at h3
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (Nat.cast_nonneg D0)] at h3
    have h4 : 2 * (D0 : ℝ) * leCamDelta α β ≤ n ^ 2 * ρ ^ 4 :=
      (le_div_iff₀ (by
        exact_mod_cast Nat.mul_pos (by norm_num) (by omega : 0 < D0))).mp h1 |> fun h => by linarith
    have h5 : (n * ρ ^ 2) ^ 2 = n ^ 2 * ρ ^ 4 := by ring
    linarith
  refine ⟨D0, hD0_P.1, hD0_P.2, hD0_next, ?_⟩
  calc c1 * Real.sqrt (D0 : ℝ) / n = ρ0 ^ 2 := (Real.sq_sqrt (by positivity)).symm
    _ ≤ (minimaxRadius n L α β (fun j => rpow (a j) s)) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hρ0_le 2


end KraftAndNonAdaptive
end SolveAll.AdaptiveMinimaxNonparametricTesting

end

end Papers.adaptive_minimax_testing
