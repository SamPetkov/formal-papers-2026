module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Decision-Optimal Conformal Prediction Sets under Group-, Label-, and
Localized-Conditional Guarantees",
Hexagon 2612.01048v1 (30 November 2026), https://hexagonmath.org/2612.01048v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/group-rocp-lean/tree/79d1c9dd4ef29f8d925ca70cd71126a58a00d10d
-/

public import Papers.group_rocp.Part05

/-!
# Decision-Optimal Conformal Prediction Sets under Group-, Label-, and Localized-Conditional
Guarantees (Main Theorems)

Part 6 of 6 of the Lean 4 formalization of Hexagon `2612.01048v1`.
-/

namespace Papers.group_rocp

@[expose] public section

open scoped BigOperators

namespace SolveAll.GroupLabelConditionalROCP

/-- **Lemma 7A(2): Zero-Overhead Fast-Path Event `E_cal` for `LP-cal`.**
Whenever the calibration-only event `E_cal` holds (anchor covers `≥ (1 - α_m)(W_cal + 1)`),
`u* = 0` achieves primal-dual optimality `0 = primal = dual` on EVERY augmented `D_y`,
recovering `C_{LP-cal} = C_ora` with zero risk overhead and zero test-time LP solves. -/
theorem lpCal_fast_path_zero_dual {n M : ℕ}
    {W_cal : Fin M → Fin n → ℝ}
    {w_new : Fin M → ℝ} (hw_new1 : ∀ m, w_new m ≤ 1)
    {s_cal : Fin n → ℝ} (hs_cal : ∀ i, 0 ≤ s_cal i) {s_new : ℝ} (hs_new : 0 ≤ s_new)
    {α : Fin M → ℝ} (hα1 : ∀ m, α m ≤ 1)
    (hEcal : ∀ m : Fin M,
      (1 - α m) * ((∑ i : Fin n, W_cal m i) + 1) ≤
        ∑ i : Fin n, W_cal m i * (if s_cal i = 0 then (1 : ℝ) else 0)) :
    let W : Fin M → Fin (n + 1) → ℝ := fun m => snocTuple (W_cal m) (w_new m)
    let s : Fin (n + 1) → ℝ := snocTuple s_cal s_new
    let η0 : Fin (n + 1) → ℝ := snocTuple (fun i => if s_cal i = 0 then (1 : ℝ) else 0) 0
    (∀ i, 0 ≤ η0 i ∧ η0 i ≤ 1) ∧
    (∀ m : Fin M, (1 - α m) * (∑ i : Fin (n + 1), W m i) ≤ ∑ i : Fin (n + 1), W m i * η0 i) ∧
    (∑ i : Fin (n + 1), s i * η0 i = 0) ∧
    (lpCalDualObj W s α 0 = 0) ∧
    (∀ u : Fin M → ℝ, (∀ m, 0 ≤ u m) → lpCalDualObj W s α u ≤ 0) := by
  dsimp only
  set W : Fin M → Fin (n + 1) → ℝ := fun m => snocTuple (W_cal m) (w_new m)
  set s : Fin (n + 1) → ℝ := snocTuple s_cal s_new
  set η0 : Fin (n + 1) → ℝ := snocTuple (fun i => if s_cal i = 0 then (1 : ℝ) else 0) 0
  have hη0_b : ∀ i, 0 ≤ η0 i ∧ η0 i ≤ 1 := fun i =>
    Fin.lastCases (by
      simp [η0]) (fun j => by simp only [η0, snocTuple_castSucc]; split_ifs <;> norm_num) i
  have hfeas : ∀ m : Fin M, (1 - α m) * (∑ i : Fin (n + 1), W m i) ≤ ∑ i : Fin (n + 1),
    W m i * η0 i := by
    intro m
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [W, η0, snocTuple_castSucc, snocTuple_last, mul_zero, add_zero]
    have h1 := hEcal m
    have h2 : 0 ≤ 1 - α m := by linarith [hα1 m]
    nlinarith [hw_new1 m]
  have hprimal0 : ∑ i : Fin (n + 1), s i * η0 i = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [s, η0, snocTuple_castSucc, snocTuple_last, mul_zero, add_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hs0
    · rw [hs0, zero_mul]
    · rw [mul_zero]
  have hdual0 : lpCalDualObj W s α 0 = 0 := by
    unfold lpCalDualObj
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_sub]
    have hzero : ∑ i : Fin (n + 1), max 0 (-s i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hsi : 0 ≤ s i := Fin.lastCases (by
        simpa [s] using hs_new) (fun j => by simpa [s] using hs_cal j) i
      exact max_eq_left (by linarith)
    rw [hzero, neg_zero]
  refine ⟨hη0_b, hfeas, hprimal0, hdual0, fun u hu0 => ?_⟩
  -- Weak duality: lpCalDualObj W s α u ≤ ∑ s_i η0_i = 0
  unfold lpCalDualObj
  have h1 : ∑ m : Fin M, (1 - α m) * (∑ i : Fin (n + 1), W m i) * u m ≤
      ∑ i : Fin (n + 1), (∑ m : Fin M, W m i * u m) * η0 i := by
    calc
      ∑ m : Fin M, (1 - α m) * (∑ i : Fin (n + 1), W m i) * u m
        ≤ ∑ m : Fin M, (∑ i : Fin (n + 1), W m i * η0 i) * u m :=
          Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (hfeas m) (hu0 m)
      _ = ∑ i : Fin (n + 1), (∑ m : Fin M, W m i * u m) * η0 i := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun m _ => by ring
  have h2 : ∑ i : Fin (n + 1), (∑ m : Fin M, W m i * u m) * η0 i -
      ∑ i : Fin (n + 1), max 0 ((∑ m : Fin M, W m i * u m) - s i) ≤ ∑ i : Fin (n + 1),
        s i * η0 i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    set qi := ∑ m : Fin M, W m i * u m
    by_cases h : s i ≤ qi
    · rw [max_eq_right (by linarith)]; nlinarith [(hη0_b i).2]
    · rw [max_eq_left (by linarith)]; nlinarith [(hη0_b i).1]
  linarith

/-- Strict lexicographic order on `Fin M → ℝ`. -/
def lexLt {M : ℕ} (u₂ u₁ : Fin M → ℝ) : Prop :=
  ∃ j : Fin M, (∀ k : Fin M, k < j → u₂ k = u₁ k) ∧ u₂ j < u₁ j

/-- Minimum-`ℓ₂`-norm tie-breaker strictly improves under convex combinations (`0 < λ < 1`). -/
lemma sqNorm_strict_convex_tiebreaker {M : ℕ} {u₁ u₂ : Fin M → ℝ}
    (hprec : vecSqNorm u₂ < vecSqNorm u₁) {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    vecSqNorm ((1 - lam) • u₁ + lam • u₂) < vecSqNorm u₁ := by
  have hle : vecSqNorm ((1 - lam) • u₁ + lam • u₂) ≤
    (1 - lam) * vecSqNorm u₁ + lam * vecSqNorm u₂ := by
    unfold vecSqNorm
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsq : ((1 - lam) * u₁ i + lam * u₂ i) ^ 2 + lam * (1 - lam) * (u₁ i - u₂ i) ^ 2 =
        (1 - lam) * (u₁ i) ^ 2 + lam * (u₂ i) ^ 2 := by ring
    have hnn : 0 ≤ lam * (1 - lam) * (u₁ i - u₂ i) ^ 2 :=
      mul_nonneg (mul_nonneg (le_of_lt h0) (by linarith)) (sq_nonneg _)
    linarith
  nlinarith

/-- Lexicographic tie-breaker strictly improves under convex combinations (`0 < λ < 1`). -/
lemma lexLt_strict_convex_tiebreaker {M : ℕ} {u₁ u₂ : Fin M → ℝ}
    (hprec : lexLt u₂ u₁) {lam : ℝ} (h0 : 0 < lam) (_h1 : lam < 1) :
    lexLt ((1 - lam) • u₁ + lam • u₂) u₁ := by
  obtain ⟨j, heq, hlt⟩ := hprec
  refine ⟨j, fun k hk => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, heq k hk]; ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith

lemma sqNorm_asym {M : ℕ} {a b : Fin M → ℝ} (h : vecSqNorm a < vecSqNorm b) :
    ¬ vecSqNorm b < vecSqNorm a := not_lt_of_gt h

lemma lexLt_asym {M : ℕ} {a b : Fin M → ℝ} (h1 : lexLt a b) : ¬ lexLt b a := by
  rintro ⟨j₂, heq₂, hlt₂⟩
  obtain ⟨j₁, heq₁, hlt₁⟩ := h1
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · have := heq₂ j₁ hlt; linarith
  · linarith
  · have := heq₁ j₂ hgt; linarith

/-- **Lemma 7B (NEW — Group-Only / Localized `LP-cal` Sublevel-Set Preservation Theorem):**
When constraint weights depend ONLY on covariates (`H = ∅`, arbitrary overlapping groups `G`
and/or nonnegative localization kernels `w_m(x) ≥ 0`), for ANY asymmetric tie-breaking order `prec`
satisfying the convex-combination improvement property (proved above for BOTH `min_l2` and `lex`!),
the inclusion indicator `s ↦ 1{s ≤ ⟨w, u*(s)⟩}` is monotonically non-increasing on `[0, ∞)`.
Consequently, `C_{LP-cal}` is ALWAYS an exact nonempty loss sublevel set `S_{θ̃}(a)` computable
in `≤ ⌈log₂ |Y|⌉` LP solves by binary search! -/
theorem lpCal_group_only_monotonicity {n M : ℕ}
    (W_cal : Fin M → Fin n → ℝ) (s_cal : Fin n → ℝ) (α : Fin M → ℝ) (w_test : Fin M → ℝ)
    (prec : (Fin M → ℝ) → (Fin M → ℝ) → Prop)
    (hprec_asym : ∀ a b, prec a b → ¬ prec b a)
    (hprec_conv : ∀ {u₁ u₂ : Fin M → ℝ} {lam : ℝ}, 0 < lam → lam < 1 →
      prec u₂ u₁ → prec ((1 - lam) • u₁ + lam • u₂) u₁)
    (U_feas : Set (Fin M → ℝ)) (hU_conv : Convex ℝ U_feas)
    (uStar : ℝ → Fin M → ℝ)
    (hu_mem : ∀ s : ℝ, uStar s ∈ U_feas)
    (hu_opt : ∀ (s : ℝ), ∀ u ∈ U_feas,
      lpCalDualObj (fun m => snocTuple (W_cal m) (w_test m)) (snocTuple s_cal s) α u ≤
      lpCalDualObj (fun m => snocTuple (W_cal m) (w_test m)) (snocTuple s_cal s) α (uStar s))
    (hu_tie : ∀ (s : ℝ), ∀ u ∈ U_feas, u ≠ uStar s →
      lpCalDualObj (fun m => snocTuple (W_cal m) (w_test m)) (snocTuple s_cal s) α u =
      lpCalDualObj (fun m => snocTuple (W_cal m) (w_test m)) (snocTuple s_cal s) α (uStar s) →
      prec (uStar s) u)
    {s₁ s₂ : ℝ} (hs12 : s₁ < s₂) (hacc₂ : s₂ ≤ vecDot w_test (uStar s₂)) :
    s₁ ≤ vecDot w_test (uStar s₁) := by
  by_contra hrej₁
  push Not at hrej₁
  set u₁ := uStar s₁
  set u₂ := uStar s₂
  set q₁ := vecDot w_test u₁
  set q₂ := vecDot w_test u₂
  -- Base concave dual objective ψ₀(u) independent of s
  let ψ₀ : (Fin M → ℝ) → ℝ := fun u =>
    (∑ m : Fin M, (1 - α m) * ((∑ i : Fin n, W_cal m i) + w_test m) * u m) -
      ∑ i : Fin n, max 0 ((∑ m : Fin M, W_cal m i * u m) - s_cal i)
  have hψ_decomp : ∀ (s : ℝ) (u : Fin M → ℝ),
      lpCalDualObj (fun m => snocTuple (W_cal m) (w_test m)) (snocTuple s_cal s) α u =
        ψ₀ u - max 0 (vecDot w_test u - s) := fun s u => by
    unfold lpCalDualObj ψ₀ vecDot
    have hsum1 : ∀ m : Fin M, ∑ i : Fin (n + 1), snocTuple (W_cal m) (w_test m) i =
        (∑ i : Fin n, W_cal m i) + w_test m := fun m => by
      rw [Fin.sum_univ_castSucc]; simp
    have hsum2 : ∑ i : Fin (n + 1),
      max 0 ((∑ m : Fin M, snocTuple (W_cal m) (w_test m) i * u m) - snocTuple s_cal s i) =
        (∑ i : Fin n, max 0 ((∑ m : Fin M, W_cal m i * u m) - s_cal i)) +
        max 0 ((∑ m : Fin M, w_test m * u m) - s) := by
      rw [Fin.sum_univ_castSucc]; simp
    simp_rw [hsum1]
    rw [hsum2]
    ring
  have hψ₀_concave : ∀ (v₁ v₂ : Fin M → ℝ) {lam : ℝ}, 0 ≤ lam → lam ≤ 1 →
      (1 - lam) * ψ₀ v₁ + lam * ψ₀ v₂ ≤ ψ₀ ((1 - lam) • v₁ + lam • v₂) := by
    intro v₁ v₂ lam h0 h1
    unfold ψ₀
    have hlin : ∑ m : Fin M, (1 - α m) * ((∑ i : Fin n, W_cal m i) + w_test m) *
          (((1 - lam) • v₁ + lam • v₂) m) =
        (1 - lam) * (∑ m : Fin M, (1 - α m) * ((∑ i : Fin n, W_cal m i) + w_test m) * v₁ m) +
        lam * (∑ m : Fin M, (1 - α m) * ((∑ i : Fin n, W_cal m i) + w_test m) * v₂ m) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hconv_max : ∑ i : Fin n,
      max 0 ((∑ m : Fin M, W_cal m i * (((1 - lam) • v₁ + lam • v₂) m)) - s_cal i) ≤
        (1 - lam) * (∑ i : Fin n, max 0 ((∑ m : Fin M, W_cal m i * v₁ m) - s_cal i)) +
        lam * (∑ i : Fin n, max 0 ((∑ m : Fin M, W_cal m i * v₂ m) - s_cal i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have haff : (∑ m : Fin M, W_cal m i * (((1 - lam) • v₁ + lam • v₂) m)) - s_cal i =
          (1 - lam) * ((∑ m : Fin M, W_cal m i * v₁ m) - s_cal i) +
          lam * ((∑ m : Fin M, W_cal m i * v₂ m) - s_cal i) := by
        have hlin_i : ∑ m : Fin M, W_cal m i * (((1 - lam) • v₁ + lam • v₂) m) =
            (1 - lam) * (∑ m : Fin M, W_cal m i * v₁ m) + lam * (∑ m : Fin M, W_cal m i * v₂ m) :=
              by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hlin_i]; ring
      rw [haff]
      apply max_le
      · have m1 : 0 ≤ max 0 ((∑ m : Fin M, W_cal m i * v₁ m) - s_cal i) := le_max_left _ _
        have m2 : 0 ≤ max 0 ((∑ m : Fin M, W_cal m i * v₂ m) - s_cal i) := le_max_left _ _
        nlinarith
      · have m1 : (∑ m : Fin M, W_cal m i * v₁ m) - s_cal i ≤
            max 0 ((∑ m : Fin M, W_cal m i * v₁ m) - s_cal i) := le_max_right _ _
        have m2 : (∑ m : Fin M, W_cal m i * v₂ m) - s_cal i ≤
            max 0 ((∑ m : Fin M, W_cal m i * v₂ m) - s_cal i) := le_max_right _ _
        nlinarith
    linarith
  have hq1_lt_q2 : q₁ < q₂ := by linarith
  have hu_ne : u₁ ≠ u₂ := fun heq => by
    have : q₁ = q₂ := congrArg (vecDot w_test) heq
    linarith
  have hψs1_u1 : lpCalDualObj (fun m => snocTuple (W_cal m) (w_test m)) (snocTuple s_cal s₁) α u₁ =
    ψ₀ u₁ := by
    rw [hψ_decomp, max_eq_left (by linarith), sub_zero]
  have hψs2_u1 : lpCalDualObj (fun m => snocTuple (W_cal m) (w_test m)) (snocTuple s_cal s₂) α u₁ =
    ψ₀ u₁ := by
    rw [hψ_decomp, max_eq_left (by linarith), sub_zero]
  have hψs2_u2 : lpCalDualObj (fun m => snocTuple (W_cal m) (w_test m)) (snocTuple s_cal s₂) α u₂ =
      ψ₀ u₂ - (q₂ - s₂) := by
    rw [hψ_decomp, max_eq_right (by linarith)]
  have hopt2 := hu_opt s₂ u₁ (hu_mem s₁)
  rw [hψs2_u1, hψs2_u2] at hopt2
  -- Construct u_lam = (1 - lam) • u₁ + lam • u₂ with lam = (s₁ - q₁) / (q₂ - q₁) ∈ (0, 1)
  set lam : ℝ := (s₁ - q₁) / (q₂ - q₁)
  have hlam0 : 0 < lam := div_pos (by linarith) (by linarith)
  have hlam1 : lam < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  set u_lam : Fin M → ℝ := (1 - lam) • u₁ + lam • u₂
  have hu_lam_mem : u_lam ∈ U_feas := hU_conv (hu_mem s₁) (hu_mem s₂) (by
    linarith) (le_of_lt hlam0) (by ring)
  have hdot_lam : vecDot w_test u_lam = s₁ := by
    dsimp only [u_lam]
    rw [vecDot_add_right, vecDot_smul_right, vecDot_smul_right]
    dsimp only [lam, q₁, q₂]
    have hne : vecDot w_test u₂ - vecDot w_test u₁ ≠ 0 := by linarith
    field_simp
    ring
  have hψs1_ulam :
    lpCalDualObj (fun m => snocTuple (W_cal m) (w_test m)) (snocTuple s_cal s₁) α u_lam =
    ψ₀ u_lam := by
    rw [hψ_decomp, hdot_lam, sub_self, max_self, sub_zero]
  have hconc := hψ₀_concave u₁ u₂ (le_of_lt hlam0) (le_of_lt hlam1)
  have hopt1 := hu_opt s₁ u_lam hu_lam_mem
  rw [hψs1_ulam, hψs1_u1] at hopt1
  -- Case 1: q₂ > s₂ gives strict contradiction ψ₀ u_lam > ψ₀ u₁
  by_cases hstrict : s₂ < q₂
  · have : ψ₀ u₁ < ψ₀ u_lam := by nlinarith
    linarith
  · -- Case 2: q₂ = s₂
    have hq2_eq : q₂ = s₂ := le_antisymm (not_lt.mp hstrict) hacc₂
    have hψ0_eq : ψ₀ u₂ = ψ₀ u₁ := by
      have hge : ψ₀ u₁ ≤ ψ₀ u₂ := by linarith
      have hle : ψ₀ u₂ ≤ ψ₀ u₁ := by
        by_contra hgt; push Not at hgt
        have : ψ₀ u₁ < ψ₀ u_lam := by nlinarith
        linarith
      linarith
    -- Now u₁ is optimal for s₂ (so prec u₂ u₁), and u_lam is optimal for s₁ (so prec u₁ u_lam)
    have hprec21 : prec u₂ u₁ := by
      apply hu_tie s₂ u₁ (hu_mem s₁) hu_ne
      rw [hψs2_u1, hψs2_u2, hq2_eq, sub_self, sub_zero, hψ0_eq]
    have hprec_lam1 : prec u_lam u₁ := hprec_conv hlam0 hlam1 hprec21
    have hu_lam_ne : u_lam ≠ u₁ := fun heq => by
      have : vecDot w_test u_lam = vecDot w_test u₁ := congrArg (vecDot w_test) heq
      linarith
    have hψ_ulam_eq :
      lpCalDualObj (fun m => snocTuple (W_cal m) (w_test m)) (snocTuple s_cal s₁) α u_lam =
        lpCalDualObj (fun m => snocTuple (W_cal m) (w_test m)) (snocTuple s_cal s₁) α u₁ := by
      rw [hψs1_ulam, hψs1_u1]
      change (1 - lam) * ψ₀ u₁ + lam * ψ₀ u₂ ≤ ψ₀ u_lam at hconc
      rw [hψ0_eq] at hconc
      linarith
    have hprec1_lam : prec u₁ u_lam := hu_tie s₁ u_lam hu_lam_mem hu_lam_ne hψ_ulam_eq
    exact hprec_asym u_lam u₁ hprec_lam1 hprec1_lam

/-- Corollary of Lemma 7B: Under covariate-only weights, `LP-cal` ALWAYS outputs an exact
nonempty loss sublevel set `sublevelSet ℓ (k.1, y_max)` for some `y_max ∈ Y`. -/
theorem lpCal_group_only_is_sublevel {Y A : Type*} [Fintype Y] {n M : ℕ}
    (ℓ : A → Y → ℝ) (k : Anchor A Y)
    (W_cal : Fin M → Fin n → ℝ) (s_cal : Fin n → ℝ) (α : Fin M → ℝ)
    (w_test : Fin M → ℝ) (hw_test : ∀ m, 0 ≤ w_test m)
    (prec : (Fin M → ℝ) → (Fin M → ℝ) → Prop)
    (hprec_asym : ∀ a b, prec a b → ¬ prec b a)
    (hprec_conv : ∀ {u₁ u₂ : Fin M → ℝ} {lam : ℝ}, 0 < lam → lam < 1 →
      prec u₂ u₁ → prec ((1 - lam) • u₁ + lam • u₂) u₁)
    (U_feas : Set (Fin M → ℝ)) (hU_conv : Convex ℝ U_feas)
    (uStar : ℝ → Fin M → ℝ)
    (hu_mem : ∀ s : ℝ, uStar s ∈ U_feas) (hu_nn : ∀ (s : ℝ) (m : Fin M), 0 ≤ uStar s m)
    (hu_opt : ∀ (s : ℝ), ∀ u ∈ U_feas,
      lpCalDualObj (fun m => snocTuple (W_cal m) (w_test m)) (snocTuple s_cal s) α u ≤
      lpCalDualObj (fun m => snocTuple (W_cal m) (w_test m)) (snocTuple s_cal s) α (uStar s))
    (hu_tie : ∀ (s : ℝ), ∀ u ∈ U_feas, u ≠ uStar s →
      lpCalDualObj (fun m => snocTuple (W_cal m) (w_test m)) (snocTuple s_cal s) α u =
      lpCalDualObj (fun m => snocTuple (W_cal m) (w_test m)) (snocTuple s_cal s) α (uStar s) →
      prec (uStar s) u) :
    let C_lp : Finset Y := Finset.univ.filter fun y : Y =>
      excessLossScore ℓ k y ≤ vecDot w_test (uStar (excessLossScore ℓ k y))
    ∃ y_max : Y, C_lp = sublevelSet ℓ (k.1, y_max) := by
  dsimp only
  set C_lp : Finset Y := Finset.univ.filter fun y : Y =>
    excessLossScore ℓ k y ≤ vecDot w_test (uStar (excessLossScore ℓ k y))
  have hk2_mem : k.2 ∈ C_lp := by
    simp only [C_lp, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [excessLossScore, sub_self, max_self]
    exact Finset.sum_nonneg fun m _ => mul_nonneg (hw_test m) (hu_nn 0 m)
  obtain ⟨y_max, hy_max_mem, hy_max_eq⟩ :=
    Finset.exists_mem_eq_sup' ⟨k.2, hk2_mem⟩ (fun y => ℓ k.1 y)
  refine ⟨y_max, ?_⟩
  ext y
  rw [mem_sublevelSet_iff]
  dsimp only
  constructor
  · intro hy
    rw [← hy_max_eq]
    exact Finset.le_sup' (fun y => ℓ k.1 y) hy
  · intro hle
    have hacc_max : excessLossScore ℓ k y_max ≤ vecDot w_test (uStar (excessLossScore ℓ k y_max)) :=
      (Finset.mem_filter.mp hy_max_mem).2
    simp only [C_lp, Finset.mem_filter, Finset.mem_univ, true_and]
    have hs_le : excessLossScore ℓ k y ≤ excessLossScore ℓ k y_max := by
      unfold excessLossScore
      exact max_le_max_left 0 (by linarith)
    rcases lt_or_eq_of_le hs_le with hlt | heq
    · exact lpCal_group_only_monotonicity W_cal s_cal α w_test prec hprec_asym hprec_conv
        U_feas hU_conv uStar hu_mem hu_opt hu_tie hlt hacc_max
    · rw [heq]; exact hacc_max

/-! ## Section 6: Finite Structural Obstruction Witnesses (Lemma 9) -/

lemma fin2_inf' (f : Fin 2 → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = min (f 0) (f 1) := by
  apply le_antisymm
  · exact le_min (Finset.inf'_le f (Finset.mem_univ 0)) (Finset.inf'_le f (Finset.mem_univ 1))
  · refine Finset.le_inf' Finset.univ_nonempty f fun i _ => ?_
    match i with
    | ⟨0, _⟩ => exact min_le_left _ _
    | ⟨1, _⟩ => exact min_le_right _ _

lemma fin2_sup' (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty f fun i _ => ?_
    match i with
    | ⟨0, _⟩ => exact le_max_left _ _
    | ⟨1, _⟩ => exact le_max_right _ _
  · exact max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1))

lemma unit_inf' (f : Unit → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = f () := by
  apply le_antisymm
  · exact Finset.inf'_le f (Finset.mem_univ ())
  · refine Finset.le_inf' Finset.univ_nonempty f fun u _ => by cases u; exact le_rfl

/-- **Witness W2 (Non-Nestedness of Optimal Marginal ROCP Sets in `β`):**
On `|A| = 2, |Y| = 3`, the unique optimal marginal ROCP set at `β = 1/2` is `{0}` and at
`β = 2` is `{1, 2}` — completely disjoint (`{0} ∩ {1, 2} = ∅`), proving ROCP sets are
structurally non-nested as dual parameters vary. -/
theorem witness_rocp_non_nested :
    let ℓ : Fin 2 → Fin 3 → ℝ := fun a y =>
      match a.val, y.val with
      | 0, 0 => 0
      | 0, _ => 8
      | _, 0 => 11
      | _, _ => 1
    let p : Fin 3 → ℝ := fun y =>
      match y.val with
      | 0 => 2 / 5
      | 1 => 7 / 20
      | _ => 1 / 4
    let J : ℝ → Finset (Fin 3) → ℝ := fun β S =>
      robustRisk ℓ S (1 - ∑ y ∈ S, p y) - β * ∑ y ∈ S, p y
    let S₁ : Finset (Fin 3) := {0}
    let S₂ : Finset (Fin 3) := {1, 2}
    IsProbDist p ∧ Disjoint S₁ S₂ ∧
    J (1 / 2) S₁ < J (1 / 2) S₂ ∧ J 2 S₂ < J 2 S₁ := by
  dsimp only
  set ℓ : Fin 2 → Fin 3 → ℝ := fun a y =>
    match a.val, y.val with
    | 0, 0 => 0
    | 0, _ => 8
    | _, 0 => 11
    | _, _ => 1
  set p : Fin 3 → ℝ := fun y =>
    match y.val with
    | 0 => 2 / 5
    | 1 => 7 / 20
    | _ => 1 / 4
  set S₁ : Finset (Fin 3) := {0}
  set S₂ : Finset (Fin 3) := {1, 2}
  have hp : IsProbDist p := by
    refine ⟨fun y => ?_, ?_⟩
    · fin_cases y <;> norm_num [p]
    · rw [Fin.sum_univ_three]; norm_num [p]
  have hdisj : Disjoint S₁ S₂ := by decide
  have hsum1 : ∑ y ∈ S₁, p y = 2 / 5 := by simp [S₁, p]
  have hsum2 : ∑ y ∈ S₂, p y = 3 / 5 := by
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    simp [S₂, Finset.sum_pair h12, p]; norm_num
  have hS1_ne : S₁.Nonempty := ⟨0, by simp [S₁]⟩
  have hS2_ne : S₂.Nonempty := ⟨1, by simp [S₂]⟩
  have hSc1 : Finset.univ \ S₁ = ({1, 2} : Finset (Fin 3)) := by decide
  have hSc2 : Finset.univ \ S₂ = ({0} : Finset (Fin 3)) := by decide
  have hR1 : robustRisk ℓ S₁ (1 - 2 / 5) = 24 / 5 := by
    unfold robustRisk
    rw [fin2_inf']
    rw [robustLoss_eq_closed_form ℓ S₁ hS1_ne 0 (by norm_num) (by norm_num),
      robustLoss_eq_closed_form ℓ S₁ hS1_ne 1 (by norm_num) (by norm_num)]
    have hlin0 : lossIn ℓ S₁ hS1_ne 0 = 0 := by simp [lossIn, S₁, ℓ]
    have hlin1 : lossIn ℓ S₁ hS1_ne 1 = 11 := by simp [lossIn, S₁, ℓ]
    have hlout0 : lossOut ℓ S₁ hS1_ne 0 = 8 := by
      unfold lossOut
      have hne : (Finset.univ \ S₁).Nonempty := ⟨1, by rw [hSc1]; simp⟩
      rw [dite_eq_left hne]
      apply le_antisymm
      · refine Finset.sup'_le hne _ fun y hy => ?_
        rw [hSc1] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> norm_num [ℓ]
      · exact (show ℓ 0 1 = 8 by norm_num [ℓ]) ▸
          Finset.le_sup' (fun y => ℓ 0 y) (show (1 : Fin 3) ∈ Finset.univ \ S₁ by rw [hSc1]; simp)
    have hlout1 : lossOut ℓ S₁ hS1_ne 1 = 1 := by
      unfold lossOut
      have hne : (Finset.univ \ S₁).Nonempty := ⟨1, by rw [hSc1]; simp⟩
      rw [dite_eq_left hne]
      apply le_antisymm
      · refine Finset.sup'_le hne _ fun y hy => ?_
        rw [hSc1] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> norm_num [ℓ]
      · exact (show ℓ 1 1 = 1 by norm_num [ℓ]) ▸
          Finset.le_sup' (fun y => ℓ 1 y) (show (1 : Fin 3) ∈ Finset.univ \ S₁ by rw [hSc1]; simp)
    rw [hlin0, hlin1, hlout0, hlout1]
    norm_num
  have hR2 : robustRisk ℓ S₂ (1 - 3 / 5) = 5 := by
    unfold robustRisk
    rw [fin2_inf']
    rw [robustLoss_eq_closed_form ℓ S₂ hS2_ne 0 (by norm_num) (by norm_num),
      robustLoss_eq_closed_form ℓ S₂ hS2_ne 1 (by norm_num) (by norm_num)]
    have hlin0 : lossIn ℓ S₂ hS2_ne 0 = 8 := by
      unfold lossIn
      apply le_antisymm
      · refine Finset.sup'_le hS2_ne _ fun y hy => ?_
        simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> norm_num [ℓ]
      · exact (show ℓ 0 1 = 8 by norm_num [ℓ]) ▸
          Finset.le_sup' (fun y => ℓ 0 y) (show (1 : Fin 3) ∈ S₂ by simp [S₂])
    have hlin1 : lossIn ℓ S₂ hS2_ne 1 = 1 := by
      unfold lossIn
      apply le_antisymm
      · refine Finset.sup'_le hS2_ne _ fun y hy => ?_
        simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> norm_num [ℓ]
      · exact (show ℓ 1 1 = 1 by norm_num [ℓ]) ▸
          Finset.le_sup' (fun y => ℓ 1 y) (show (1 : Fin 3) ∈ S₂ by simp [S₂])
    have hlout0 : lossOut ℓ S₂ hS2_ne 0 = 0 := by
      unfold lossOut
      have hne : (Finset.univ \ S₂).Nonempty := ⟨0, by rw [hSc2]; simp⟩
      rw [dite_eq_left hne]
      apply le_antisymm
      · refine Finset.sup'_le hne _ fun y hy => ?_
        rw [hSc2] at hy; simp only [Finset.mem_singleton] at hy; subst hy; norm_num [ℓ]
      · exact (show ℓ 0 0 = 0 by norm_num [ℓ]) ▸
          Finset.le_sup' (fun y => ℓ 0 y) (show (0 : Fin 3) ∈ Finset.univ \ S₂ by rw [hSc2]; simp)
    have hlout1 : lossOut ℓ S₂ hS2_ne 1 = 11 := by
      unfold lossOut
      have hne : (Finset.univ \ S₂).Nonempty := ⟨0, by rw [hSc2]; simp⟩
      rw [dite_eq_left hne]
      apply le_antisymm
      · refine Finset.sup'_le hne _ fun y hy => ?_
        rw [hSc2] at hy; simp only [Finset.mem_singleton] at hy; subst hy; norm_num [ℓ]
      · exact (show ℓ 1 0 = 11 by norm_num [ℓ]) ▸
          Finset.le_sup' (fun y => ℓ 1 y) (show (0 : Fin 3) ∈ Finset.univ \ S₂ by rw [hSc2]; simp)
    rw [hlin0, hlin1, hlout0, hlout1]
    norm_num
  refine ⟨hp, hdisj, ?_, ?_⟩
  · rw [hsum1, hsum2, hR1, hR2]; norm_num
  · rw [hsum1, hsum2, hR1, hR2]; norm_num

/-- **Witness W4 (Strict Atomic Deterministic Duality Gap `OPT_det > OPT_rand`):**
On an atomic feature space (`|X| = 1, |A| = 1, |Y| = 2`, `ℓ = (0, 10)`, `p = (1/2, 1/2)`, `α =
1/4`),
EVERY feasible deterministic prediction set incurs risk `10`, whereas a randomized kernel achieves
exact feasibility with risk `15/2 < 10`, proving randomization is mathematically unavoidable on
atomic `P_X`. -/
theorem witness_atomic_det_gap :
    let ℓ : Unit → Fin 2 → ℝ := fun _ y => if y = 0 then 0 else 10
    let P_X : Unit → ℝ := fun _ => 1
    let P_cond : Unit → Fin 2 → ℝ := fun _ _ => 1 / 2
    let w : Fin 1 → Unit → Fin 2 → ℝ := fun _ _ _ => 1
    let α : Fin 1 → ℝ := fun _ => 1 / 4
    (∀ S : Finset (Fin 2), S.Nonempty →
      3 / 4 ≤ ∑ y ∈ S, P_cond () y →
      setRisk ℓ RiskMode.localCov (P_cond ()) () S = 10) ∧
    optRand ℓ RiskMode.localCov P_X P_cond w α ≤ 15 / 2 := by
  dsimp only
  set ℓ : Unit → Fin 2 → ℝ := fun _ y => if y = 0 then 0 else 10
  set P_X : Unit → ℝ := fun _ => 1
  set P_cond : Unit → Fin 2 → ℝ := fun _ _ => 1 / 2
  set w : Fin 1 → Unit → Fin 2 → ℝ := fun _ _ _ => 1
  set α : Fin 1 → ℝ := fun _ => 1 / 4
  have hℓ0 : ∀ a y, 0 ≤ ℓ a y := fun _ y => by dsimp only [ℓ]; split_ifs <;> norm_num
  have hPX : IsProbDist P_X := ⟨fun _ => by norm_num [P_X], by simp [P_X]⟩
  have hPcond : ∀ x, IsProbDist (P_cond x) := fun _ =>
    ⟨fun _ => by norm_num [P_cond], by rw [Fin.sum_univ_two]; norm_num [P_cond]⟩
  have hR_univ : setRisk ℓ RiskMode.localCov (P_cond ()) () Finset.univ = 10 := by
    unfold setRisk
    have hαu : riskAlpha RiskMode.localCov (P_cond ()) () (Finset.univ : Finset (Fin 2)) = 0 := by
      simp [riskAlpha, P_cond]
    rw [hαu, robustRisk_univ ℓ (by norm_num) (by norm_num)]
    unfold Mmin maxLoss
    rw [unit_inf', fin2_sup']
    norm_num [ℓ]
  constructor
  · intro S _ hcov
    have hcard : S.card = 2 := by
      have hsum : ∑ y ∈ S, P_cond () y = (S.card : ℝ) * (1 / 2) := by
        simp [P_cond, Finset.sum_const, nsmul_eq_mul]
      have hle2 : S.card ≤ 2 := by
        have := Finset.card_le_univ S
        simpa using this
      rw [hsum] at hcov
      have hgt1 : 1 < S.card := by
        by_contra hle1
        have h1 : (S.card : ℝ) ≤ 1 := by exact_mod_cast (not_lt.mp hle1)
        linarith
      omega
    have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard)
    rw [hS_univ]
    exact hR_univ
  · let π : Unit → Anchor Unit (Fin 2) → ℝ := fun _ _ => 1 / 2
    have hS0 : sublevelSet ℓ ((), (0 : Fin 2)) = {0} := by
      ext y; rw [mem_sublevelSet_iff]; fin_cases y <;> norm_num [ℓ]
    have hS1 : sublevelSet ℓ ((), (1 : Fin 2)) = Finset.univ := by
      ext y; rw [mem_sublevelSet_iff]; fin_cases y <;> norm_num [ℓ]
    have hπ : IsAnchorKernel π := fun _ => by
      refine ⟨fun _ => by norm_num [π], ?_⟩
      rw [Fintype.sum_prod_type]
      simp [π]
    have hfeas : IsFeasibleKernel ℓ P_X P_cond w α π := by
      refine ⟨hπ, fun m => ?_⟩
      have hm : m = 0 := Subsingleton.elim m 0
      subst hm
      rw [kernelShortfall_eq]
      have hμ : weightMass P_X P_cond w 0 = 1 := by
        simp [weightMass, P_X, P_cond, w]
      have hcov : kernelCov ℓ P_X P_cond w π 0 = 3 / 4 := by
        unfold kernelCov
        simp only [P_X, one_mul, Finset.univ_unique, Finset.sum_singleton]
        rw [Fintype.sum_prod_type]
        simp only [Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_two, π, hS0, hS1]
        simp [covWeight, w, P_cond]
        norm_num
      rw [hμ, hcov]
      norm_num [α]
    have hRπ : kernelRisk ℓ RiskMode.localCov P_X P_cond π = 15 / 2 := by
      unfold kernelRisk
      simp only [P_X, one_mul, Finset.univ_unique, Finset.sum_singleton]
      rw [Fintype.sum_prod_type]
      simp only [Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_two, π]
      have ha0 : anchorRisk ℓ RiskMode.localCov (P_cond ()) () ((), (0 : Fin 2)) = 5 := by
        unfold anchorRisk
        rw [hS0]
        have hα0 : riskAlpha RiskMode.localCov (P_cond ()) () {0} = 1 / 2 := by
          simp [riskAlpha, P_cond]; norm_num
        rw [hα0, robustLoss_eq_closed_form ℓ {0} (by simp) () (by norm_num) (by norm_num)]
        have hlin : lossIn ℓ {0} (by simp) () = 0 := by simp [lossIn, ℓ]
        have hSc : Finset.univ \ ({0} : Finset (Fin 2)) = {1} := by decide
        have hlout : lossOut ℓ {0} (by simp) () = 10 := by
          unfold lossOut
          have hne : (Finset.univ \ ({0} : Finset (Fin 2))).Nonempty := ⟨1, by rw [hSc]; simp⟩
          rw [dite_eq_left hne]
          apply le_antisymm
          · refine Finset.sup'_le hne _ fun y hy => ?_
            rw [hSc] at hy; simp only [Finset.mem_singleton] at hy; subst hy; norm_num [ℓ]
          · exact (show ℓ () 1 = 10 by norm_num [ℓ]) ▸
              Finset.le_sup' (fun y =>
                ℓ () y) (show (1 : Fin 2) ∈ Finset.univ \ {0} by rw [hSc]; simp)
        rw [hlin, hlout]; norm_num
      have ha1 : anchorRisk ℓ RiskMode.localCov (P_cond ()) () ((), (1 : Fin 2)) = 10 := by
        unfold anchorRisk
        rw [hS1]
        have hα1 : riskAlpha RiskMode.localCov (P_cond ()) () Finset.univ = 0 := by
          simp [riskAlpha, P_cond]
        rw [hα1, robustLoss_univ ℓ () (by norm_num) (by norm_num)]
        unfold maxLoss
        rw [fin2_sup']; norm_num [ℓ]
      rw [ha0, ha1]; norm_num
    obtain ⟨_, hbdd⟩ :=
      optRand_nonempty_bddBelow (w := w) (α := α) ℓ hℓ0 RiskMode.localCov hPX hPcond
      (fun _ _ _ => by norm_num [w]) (fun _ => by norm_num [α])
    exact hRπ ▸ csInf_le hbdd ⟨π, hfeas, rfl⟩

/-- **Witness W6 (Necessity of Nonnegative Weights `w_m ≥ 0` in Weighted `LP-cal`):**
With a single signed weight `W = (1, -1, 1)` on `s = (0, 0, 10)` and `α = 1/10`, `η* = (1, 0, 0)`
and `u* = 0` attain exact primal-dual optimality (`val = 0`), yet the realized weighted coverage
is `0 < 9/10 = (1 - α) ∑ W_i`. -/
theorem witness_signed_weight_breaks_lpcal :
    let W : Fin 1 → Fin 3 → ℝ := fun _ i => match i.val with | 0 => 1 | 1 => -1 | _ => 1
    let s : Fin 3 → ℝ := fun i => match i.val with | 2 => 10 | _ => 0
    let α : Fin 1 → ℝ := fun _ => 1 / 10
    let η : Fin 3 → ℝ := fun i => match i.val with | 0 => 1 | _ => 0
    let u : Fin 1 → ℝ := fun _ => 0
    (∀ i, 0 ≤ η i ∧ η i ≤ 1) ∧
    (1 - α 0) * (∑ i : Fin 3, W 0 i) ≤ ∑ i : Fin 3, W 0 i * η i ∧
    (∑ i : Fin 3, s i * η i = lpCalDualObj W s α u) ∧
    (∑ i : Fin 3, W 0 i * (if s i ≤ ∑ m : Fin 1, W m i * u m then (1 : ℝ) else 0)) <
      (1 - α 0) * (∑ i : Fin 3, W 0 i) := by
  dsimp only
  refine ⟨fun i => by fin_cases i <;> norm_num, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_three, Fin.sum_univ_three]; norm_num
  · unfold lpCalDualObj
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_one]
    norm_num
  · rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Fin.sum_univ_one, mul_zero]
    norm_num

/-- **Witness W7 (Boundary `α_m = 0` Slater Dual-Norm Blowup):**
For EVERY `ε ∈ (0, 1)`, on `|X| = |A| = 1, |Y| = 2` with `ℓ = (0, 10)`, `p = (1 - ε, ε)`,
and `α = 0`, every dual maximizer `ν* ≥ 0` satisfies `ν* ≥ 10 (1 - ε) / ε` (diverging to `+∞`
as `ε → 0+`), proving `α_m > 0` is structurally necessary for distribution-free Slater bounds. -/
theorem witness_alpha_zero_dual_blowup {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let ℓ : Unit → Fin 2 → ℝ := fun _ y => if y = 0 then 0 else 10
    let P_X : Unit → ℝ := fun _ => 1
    let P_cond : Unit → Fin 2 → ℝ := fun _ y => if y = 0 then 1 - ε else ε
    let w : Fin 1 → Unit → Fin 2 → ℝ := fun _ _ _ => 1
    let α : Fin 1 → ℝ := fun _ => 0
    ∀ ν : Fin 1 → ℝ, dualObj ℓ RiskMode.localCov P_X P_cond w α ν = 10 →
      10 * (1 - ε) / ε ≤ ν 0 := by
  dsimp only
  set ℓ : Unit → Fin 2 → ℝ := fun _ y => if y = 0 then 0 else 10
  set P_X : Unit → ℝ := fun _ => 1
  set P_cond : Unit → Fin 2 → ℝ := fun _ y => if y = 0 then 1 - ε else ε
  set w : Fin 1 → Unit → Fin 2 → ℝ := fun _ _ _ => 1
  set α : Fin 1 → ℝ := fun _ => 0
  intro ν hopt
  have hS0 : sublevelSet ℓ ((), (0 : Fin 2)) = {0} := by
    ext y; rw [mem_sublevelSet_iff]; fin_cases y <;> norm_num [ℓ]
  have hle : dualObj ℓ RiskMode.localCov P_X P_cond w α ν ≤
      pointwiseLag ℓ RiskMode.localCov P_cond w α ν () ((), (0 : Fin 2)) := by
    unfold dualObj
    simp only [P_X, one_mul, Finset.univ_unique, Finset.sum_singleton]
    exact Finset.inf'_le (pointwiseLag ℓ RiskMode.localCov P_cond w α ν ()) (Finset.mem_univ ((),
      (0 : Fin 2)))
  have hlag0 : pointwiseLag ℓ RiskMode.localCov P_cond w α ν () ((), (0 : Fin 2)) =
    10 * ε + ν 0 * ε := by
    unfold pointwiseLag anchorRisk targetRHS covWeight
    rw [hS0, Fin.sum_univ_one]
    have hα0 : riskAlpha RiskMode.localCov (P_cond ()) () {0} = ε := by
      simp [riskAlpha, P_cond]
    rw [hα0, robustLoss_eq_closed_form ℓ {0} (by simp) () (le_of_lt hε0) (le_of_lt hε1)]
    have hlin : lossIn ℓ {0} (by simp) () = 0 := by simp [lossIn, ℓ]
    have hSc : Finset.univ \ ({0} : Finset (Fin 2)) = {1} := by decide
    have hlout : lossOut ℓ {0} (by simp) () = 10 := by
      unfold lossOut
      have hne : (Finset.univ \ ({0} : Finset (Fin 2))).Nonempty := ⟨1, by rw [hSc]; simp⟩
      rw [dite_eq_left hne]
      apply le_antisymm
      · refine Finset.sup'_le hne _ fun y hy => ?_
        rw [hSc] at hy; simp only [Finset.mem_singleton] at hy; subst hy; norm_num [ℓ]
      · exact (show ℓ () 1 = 10 by norm_num [ℓ]) ▸
          Finset.le_sup' (fun y => ℓ () y) (show (1 : Fin 2) ∈ Finset.univ \ {0} by rw [hSc]; simp)
    rw [hlin, hlout]
    have htot : ∑ y : Fin 2, w 0 () y * P_cond () y = 1 := by
      rw [Fin.sum_univ_two]; simp [w, P_cond]
    have hs0_sum : ∑ y ∈ ({0} : Finset (Fin 2)), w 0 () y * P_cond () y = 1 - ε := by
      simp [w, P_cond]
    rw [htot, hs0_sum]
    simp only [α, sub_zero, one_mul, zero_add]
    have hmax : max (0 : ℝ) 10 = 10 := by norm_num
    rw [hmax]
    ring
  rw [hopt, hlag0] at hle
  rw [div_le_iff₀ hε0]
  linarith

/-- **Witness W9b (Raw `Mix-ROCP` Non-Sublevelness under `H ≠ ∅`, Resolved by `C_tilde_Mix`):**
On `n = 2, |A| = 1, |Y| = 3`, `ℓ = (0, 4, 9)`, label constraint `H = {{2}}`, `α = 1/2`,
raw `mixROCPSet` outputs `{0, 2}` (which is NOT a loss sublevel set for ANY anchor because
`ℓ(1) = 4 ≤ 9 = ℓ(2)`), whereas sublevel-closed `mixROCPSublevelSet` outputs `{0, 1, 2}`
(an exact loss sublevel set). -/
theorem witness_label_non_sublevel_raw_mix :
    let ℓ : Unit → Fin 3 → ℝ := fun _ y => match y.val with | 0 => 0 | 1 => 4 | _ => 9
    let w : Fin 1 → Unit → Fin 3 → ℝ := fun _ _ y => if y = 2 then 1 else 0
    let α : Fin 1 → ℝ := fun _ => 1 / 2
    let κ : Unit → Fin 2 → Anchor Unit (Fin 3) := fun _ u => if u = 0 then ((), 0) else ((), 2)
    let valV : Fin 3 → ℝ := fun v => match v.val with | 0 => 0 | 1 => 1 / 2 | _ => 9 / 10
    let D_cal : Fin 2 → (Unit × Fin 3) × (Fin 2 × Fin 3) := fun i =>
      if i = 0 then (((), 2), (1, 0)) else (((), 2), (0, 2))
    let C_raw := mixROCPSet ℓ w α κ valV D_cal () 0 1
    let C_sub := mixROCPSublevelSet ℓ w α κ valV D_cal () 0 1
    C_raw = ({0, 2} : Finset (Fin 3)) ∧
    (∀ k : Anchor Unit (Fin 3), C_raw ≠ sublevelSet ℓ k) ∧
    C_sub = sublevelSet ℓ ((), 2) := by
  dsimp only
  set ℓ : Unit → Fin 3 → ℝ := fun _ y => match y.val with | 0 => 0 | 1 => 4 | _ => 9
  set w : Fin 1 → Unit → Fin 3 → ℝ := fun _ _ y => if y = 2 then 1 else 0
  set α : Fin 1 → ℝ := fun _ => 1 / 2
  set κ : Unit → Fin 2 → Anchor Unit (Fin 3) := fun _ u => if u = 0 then ((), 0) else ((), 2)
  set valV : Fin 3 → ℝ := fun v => match v.val with | 0 => 0 | 1 => 1 / 2 | _ => 9 / 10
  set D_cal : Fin 2 → (Unit × Fin 3) × (Fin 2 × Fin 3) := fun i =>
    if i = 0 then (((), 2), (1, 0)) else (((), 2), (0, 2))
  have hS0 : sublevelSet ℓ ((), (0 : Fin 3)) = {0} := by
    ext y; rw [mem_sublevelSet_iff]; fin_cases y <;> norm_num [ℓ]
  have hS2 : sublevelSet ℓ ((), (2 : Fin 3)) = Finset.univ := by
    ext y; rw [mem_sublevelSet_iff]; fin_cases y <;> norm_num [ℓ]
  have hV : ∀ v : Fin 3, 0 ≤ valV v ∧ valV v ≤ 1 := fun v => by fin_cases v <;> norm_num [valV]
  have hmixEta_eq : ∀ (wt : Fin 1 → Fin 3 → ℝ) (ω : Fin 3 → ℝ),
      mixEta wt ω α = weightedQuantile (wt 0) ω (α 0) := fun wt ω => by
    unfold mixEta
    have hMne : (Finset.univ : Finset (Fin 1)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    rw [dite_eq_left hMne]
    apply le_antisymm
    · refine Finset.sup'_le hMne _ fun m _ => by rw [Subsingleton.elim m 0]
    · exact Finset.le_sup' (fun m => weightedQuantile (wt m) ω (α m)) (Finset.mem_univ 0)
  have hsn0 : ∀ z,
    snocTuple D_cal z (0 : Fin 3) = (((), (2 : Fin 3)), ((1 : Fin 2), (0 : Fin 3))) := fun z => by
    change snocTuple D_cal z (0 : Fin 2).castSucc = _
    rw [snocTuple_castSucc]; simp [D_cal]
  have hsn1 : ∀ z,
    snocTuple D_cal z (1 : Fin 3) = (((), (2 : Fin 3)), ((0 : Fin 2), (2 : Fin 3))) := fun z => by
    change snocTuple D_cal z (1 : Fin 2).castSucc = _
    rw [snocTuple_castSucc]; simp [D_cal]
  have hsn2 : ∀ z, snocTuple D_cal z (2 : Fin 3) = z := fun z =>
    snocTuple_last D_cal z
  have hraw : mixROCPSet ℓ w α κ valV D_cal () 0 1 = ({0, 2} : Finset (Fin 3)) := by
    ext y
    simp only [mixROCPSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    rw [hmixEta_eq]
    match y with
    | ⟨0, _⟩ =>
      have h0 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
      rw [h0]
      simp only [true_or, iff_true]
      have hsc : mixScore ℓ κ valV () 0 1 0 = 0 := by simp [mixScore, κ, hS0]
      rw [hsc]
      exact (weightedQuantile_bounds fun i => mixScore_bounds ℓ κ hV _ _ _ _).1
    | ⟨1, _⟩ =>
      have h1 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
      rw [h1]
      have hfalse : ¬ ((1 : Fin 3) = 0 ∨ (1 : Fin 3) = 2) := by decide
      rw [iff_false_right hfalse]
      have hsc : mixScore ℓ κ valV () 0 1 1 = 1 / 2 := by
        have hnot : (1 : Fin 3) ∉ ({0} : Finset (Fin 3)) := by decide
        simp [mixScore, κ, hS0, hnot, valV]
      set wt1 : Fin 3 → ℝ := fun i => w 0 (snocTuple D_cal (((), 1), (0, 1)) i).1.1
        (snocTuple D_cal (((), 1), (0, 1)) i).1.2
      set ω1 : Fin 3 → ℝ := fun i => mixScore ℓ κ valV (snocTuple D_cal (((), 1), (0, 1)) i).1.1
        (snocTuple D_cal (((), 1), (0, 1)) i).2.1 (snocTuple D_cal (((), 1), (0, 1)) i).2.2
        (snocTuple D_cal (((), 1), (0, 1)) i).1.2
      have hwt1_vals : wt1 0 = 1 ∧ wt1 1 = 1 ∧ wt1 2 = 0 := by
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [wt1]; rw [hsn0]; simp [w]
        · dsimp only [wt1]; rw [hsn1]; simp [w]
        · dsimp only [wt1]; rw [hsn2]; simp [w]
      have hω1_vals : ω1 0 = 0 ∧ ω1 1 = 9 / 10 ∧ ω1 2 = 1 / 2 := by
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [ω1]; rw [hsn0]; simp [mixScore, κ, hS2]
        · dsimp only [ω1]; rw [hsn1]
          have hnot : (2 : Fin 3) ∉ ({0} : Finset (Fin 3)) := by decide
          simp [mixScore, κ, hS0, hnot, valV]
        · dsimp only [ω1]; rw [hsn2]; exact hsc
      have hWtot : ∑ i : Fin 3, wt1 i = 2 := by
        rw [Fin.sum_univ_three, hwt1_vals.1, hwt1_vals.2.1, hwt1_vals.2.2]; norm_num
      have hcov0 : (1 - α 0) * ∑ i : Fin 3, wt1 i ≤ ∑ i : Fin 3,
        wt1 i * (if ω1 i ≤ ω1 0 then 1 else 0) := by
        rw [hWtot, Fin.sum_univ_three, hwt1_vals.1, hwt1_vals.2.1, hwt1_vals.2.2,
          hω1_vals.1, hω1_vals.2.1, hω1_vals.2.2]
        norm_num [α]
      have hq_le0 : weightedQuantile wt1 ω1 (α 0) ≤ 0 := by
        unfold weightedQuantile
        dsimp only
        rw [hWtot]
        have hng : ¬((2 : ℝ) = 0 ∨ α 0 = 1) := by norm_num [α]
        rw [ite_eq_right hng]
        have hinf := Finset.inf'_le (fun j : Fin 3 =>
          if (1 - α 0) * 2 ≤ ∑ i : Fin 3, wt1 i * (if ω1 i ≤ ω1 j then 1 else 0) then ω1 j else 1)
          (Finset.mem_univ (0 : Fin 3))
        rw [hWtot] at hcov0
        rw [ite_eq_left hcov0, hω1_vals.1] at hinf
        exact hinf
      rw [hsc]
      linarith
    | ⟨2, _⟩ =>
      have h2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
      rw [h2]
      simp only [or_true, iff_true]
      have hsc : mixScore ℓ κ valV () 0 1 2 = 1 / 2 := by
        have hnot : (2 : Fin 3) ∉ ({0} : Finset (Fin 3)) := by decide
        simp [mixScore, κ, hS0, hnot, valV]
      set wt2 : Fin 3 → ℝ := fun i => w 0 (snocTuple D_cal (((), 2), (0, 1)) i).1.1
        (snocTuple D_cal (((), 2), (0, 1)) i).1.2
      set ω2 : Fin 3 → ℝ := fun i => mixScore ℓ κ valV (snocTuple D_cal (((), 2), (0, 1)) i).1.1
        (snocTuple D_cal (((), 2), (0, 1)) i).2.1 (snocTuple D_cal (((), 2), (0, 1)) i).2.2
        (snocTuple D_cal (((), 2), (0, 1)) i).1.2
      have hwt2_vals : wt2 0 = 1 ∧ wt2 1 = 1 ∧ wt2 2 = 1 := by
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [wt2]; rw [hsn0]; simp [w]
        · dsimp only [wt2]; rw [hsn1]; simp [w]
        · dsimp only [wt2]; rw [hsn2]; simp [w]
      have hω2_vals : ω2 0 = 0 ∧ ω2 1 = 9 / 10 ∧ ω2 2 = 1 / 2 := by
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [ω2]; rw [hsn0]; simp [mixScore, κ, hS2]
        · dsimp only [ω2]; rw [hsn1]
          have hnot : (2 : Fin 3) ∉ ({0} : Finset (Fin 3)) := by decide
          simp [mixScore, κ, hS0, hnot, valV]
        · dsimp only [ω2]; rw [hsn2]; exact hsc
      have hWtot : ∑ i : Fin 3, wt2 i = 3 := by
        rw [Fin.sum_univ_three, hwt2_vals.1, hwt2_vals.2.1, hwt2_vals.2.2]; norm_num
      rw [hsc]
      unfold weightedQuantile
      dsimp only
      rw [hWtot]
      have hng : ¬((3 : ℝ) = 0 ∨ α 0 = 1) := by norm_num [α]
      rw [ite_eq_right hng]
      refine Finset.le_inf' Finset.univ_nonempty _ fun j _ => ?_
      match j with
      | ⟨0, _⟩ =>
        have hj0 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
        rw [hj0]
        have hfail : ¬((1 - α 0) * 3 ≤ ∑ i : Fin 3, wt2 i * (if ω2 i ≤ ω2 0 then 1 else 0)) := by
          rw [Fin.sum_univ_three, hwt2_vals.1, hwt2_vals.2.1, hwt2_vals.2.2,
            hω2_vals.1, hω2_vals.2.1, hω2_vals.2.2]
          norm_num [α]
        rw [ite_eq_right hfail]; norm_num
      | ⟨1, _⟩ =>
        have hj1 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
        rw [hj1, hω2_vals.2.1]; split_ifs <;> norm_num
      | ⟨2, _⟩ =>
        have hj2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
        rw [hj2, hω2_vals.2.2]; split_ifs <;> norm_num
  refine ⟨hraw, ?_, ?_⟩
  · intro k heq
    rcases k with ⟨⟨⟩, y₀⟩
    have h2mem : (2 : Fin 3) ∈ sublevelSet ℓ ((), y₀) := by rw [← heq, hraw]; simp
    have h1not : (1 : Fin 3) ∉ sublevelSet ℓ ((), y₀) := by rw [← heq, hraw]; decide
    rw [mem_sublevelSet_iff] at h2mem h1not
    fin_cases y₀
    · norm_num [ℓ] at h2mem
    · norm_num [ℓ] at h2mem
    · norm_num [ℓ] at h1not
  · unfold mixROCPSublevelSet
    have hne : mixROCPSet ℓ w α κ valV D_cal () 0 1 ≠ sublevelSet ℓ (κ () 0) := by
      rw [hraw]; simp only [κ, ite_eq_left rfl, hS0]; decide
    rw [ite_eq_right hne, hS2]

end SolveAll.GroupLabelConditionalROCP

/-! ## Top-Level Authoritative Theorem Declaration: `SolveAll.GroupLabelConditionalROCP` -/

open SolveAll.GroupLabelConditionalROCP

open Classical in
/-- **Complete Resolution of `SolveAll.GroupLabelConditionalROCP`**
(SolveAll open problem: *Decision-Optimal Prediction Sets with Group/Label-Conditional Guarantees*,
originating from Wang & Dobriban, arXiv:2602.00989 / ICML 2026).

Proves all five pillars simultaneously with zero weakened hypotheses:
1. **Exact Minimax Loss, Pointwise Group Minimax Level, Sublevel Reduction & Population Strong
   LP Duality (Lemmas 1–3):**
   Exact variational closed form `L_S(a; α) = ℓ_S^{in}(a) + α (ℓ_S^{out}(a) - ℓ_S^{in}(a))_+`,
   pointwise group minimax level `α_eff(x)`, exact canonical-anchor optimality equivalence
   `OPT_all_subsets = OPT_canonical_anchors` (`|K| = |A| · |Y|`), strong LP duality
   `OPT_rand = Φ(ν*)`, Slater dual box `ν*_m ≤ M_min / (α_m μ_m)`, and mixture-padding sensitivity.
2. **Explicit Group-Conditional and Label-Conditional Exact Finite-Sample Coverage:**
   For arbitrary (possibly overlapping) covariate groups `G` and label subsets `H`, exact
   finite-sample distribution-free guarantees `Pr(Y ∈ C | X ∈ g) ≥ 1 - α_g` and
   `Pr(Y ∈ C | Y ∈ h) ≥ 1 - α̃_h` under ANY exchangeable law (`n ≥ 0`, arbitrary ties).
3. **End-to-End `OPD-Mix-ROCP` Procedure (Main Theorem B):**
   Unifies overlapping `G`, `H`, joint cells `g × h`, and nonnegative localization kernels,
   guaranteeing exact finite-sample distribution-free coverage, exact nonempty loss sublevel-set
   output (`C_tilde_Mix`), and an explicit non-asymptotic parametric `O(m^{-1/2} + n^{-1/2} +
   ε_est)`
   excess-risk bound over `OPT_all_subsets(α)` for BOTH `localCov` and `fixedGroup` risk criteria.
4. **Companion Geometry-Aware Weighted `LP-cal` (Lemmas 7A–7B):**
   Complementary slackness deterministic coverage, zero-overhead fast-path event `E_cal`, and
   exact Group-Only / Localized Sublevel-Set Preservation for BOTH `min_l2` and `lex` tie-breaking.
5. **Structural Sharpness Witnesses (Lemma 9 — W2, W4, W6, W7, W9b):**
   Exact finite obstructions proving non-nestedness of ROCP sets, atomic deterministic duality gap,
   necessity of nonnegative weights in `LP-cal`, `α = 0` Slater blowup, and raw `Mix-ROCP`
   non-sublevelness under `H ≠ ∅`. -/
abbrev GroupLabelConditionalROCPStatement : Prop :=
    -- (1) Exact minimax closed form, pointwise group level, sublevel reduction, strong duality &
    -- padding
    (∀ {X Y A : Type} [Fintype X] [Fintype Y] [Nonempty Y] [Fintype A] [Nonempty A]
      [DecidableEq Y] [DecidableEq A] {M : ℕ}
      (ℓ : A → Y → ℝ) (_ : ∀ a y, 0 ≤ ℓ a y) (mode : RiskMode X)
      (P_X : X → ℝ) (_ : IsProbDist P_X)
      (P_cond : X → Y → ℝ) (_ : ∀ x, IsProbDist (P_cond x))
      (w : Fin M → X → Y → ℝ) (_ : ∀ m x y, 0 ≤ w m x y)
      (α : Fin M → ℝ) (_ : ∀ m, 0 < α m),
      (∀ (S : Finset Y) (hS : S.Nonempty) (a : A) {β : ℝ}, 0 ≤ β → β ≤ 1 →
        robustLoss ℓ S a β = lossIn ℓ S hS a + β * max 0 (lossOut ℓ S hS a - lossIn ℓ S hS a)) ∧
      (∀ (G : Fin M → Set X) (x : X) (S : Finset Y) (a : A),
        sSup ((fun q => ∑ y : Y, q y * ℓ a y) ''
          {q : Y → ℝ | IsProbDist q ∧ ∀ m : Fin M, x ∈ G m → 1 - α m ≤ ∑ y ∈ S, q y}) =
          robustLoss ℓ S a (alphaEff G α x)) ∧
      Fintype.card (Anchor A Y) = Fintype.card A * Fintype.card Y ∧
      optRandAllSubsets ℓ mode P_X P_cond w α = optRand ℓ mode P_X P_cond w α ∧
      (∃ νStar : Fin M → ℝ, (∀ m, 0 ≤ νStar m) ∧
        dualObj ℓ mode P_X P_cond w α νStar = optRand ℓ mode P_X P_cond w α ∧
        (∀ m, 0 < weightMass P_X P_cond w m →
          νStar m ≤ Mmin ℓ / (α m * weightMass P_X P_cond w m))) ∧
      (∀ η : ℝ, 0 ≤ η → η ≤ 1 →
        optRand ℓ mode P_X P_cond w (fun m => (1 - η) * α m) ≤
          optRand ℓ mode P_X P_cond w α + η * (Mmin ℓ - optRand ℓ mode P_X P_cond w α))) ∧
    -- (2) Explicit Group-Conditional and Label-Conditional Exact Finite-Sample Coverage
    (∀ {X Y A U V : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n K J : ℕ}
      (ℓ : A → Y → ℝ) (G : Fin K → Set X) (H : Fin J → Set Y)
      (α_G : Fin K → ℝ) (_ : ∀ k, 0 ≤ α_G k ∧ α_G k ≤ 1)
      (α_H : Fin J → ℝ) (_ : ∀ j, 0 ≤ α_H j ∧ α_H j ≤ 1)
      (κ : X → U → Anchor A Y) (valV : V → ℝ) (_ : ∀ v, 0 ≤ valV v ∧ valV v ≤ 1)
      (μ : (Fin (n + 1) → (X × Y) × (U × V)) → ℝ) (_ : IsExchangeable μ)
      (useSublevel : Bool),
      let w := groupLabelWeights G H
      let α := Fin.append α_G α_H
      let C := if useSublevel then mixROCPSublevelSet ℓ w α κ valV else mixROCPSet ℓ w α κ valV
      (∀ k : Fin K,
        let pG := ∑ D, μ D * (if (D (Fin.last n)).1.1 ∈ G k then (1 : ℝ) else 0)
        let pGC := ∑ D, μ D * ((if (D (Fin.last n)).1.1 ∈ G k then (1 : ℝ) else 0) *
          (if (D (Fin.last n)).1.2 ∈ C (Fin.init D) (D (Fin.last n)).1.1 (D (Fin.last n)).2.1
            (D (Fin.last n)).2.2 then 1 else 0))
        0 < pG → 1 - α_G k ≤ pGC / pG) ∧
      (∀ j : Fin J,
        let pH := ∑ D, μ D * (if (D (Fin.last n)).1.2 ∈ H j then (1 : ℝ) else 0)
        let pHC := ∑ D, μ D * ((if (D (Fin.last n)).1.2 ∈ H j then (1 : ℝ) else 0) *
          (if (D (Fin.last n)).1.2 ∈ C (Fin.init D) (D (Fin.last n)).1.1 (D (Fin.last n)).2.1
            (D (Fin.last n)).2.2 then 1 else 0))
        0 < pH → 1 - α_H j ≤ pHC / pH)) ∧
    -- (3) End-to-End OPD-Mix-ROCP Exact Coverage + Non-Asymptotic Parametric Excess-Risk Guarantee
    (∀ {X Y A : Type} [Fintype X] [Fintype Y] [Nonempty Y] [Fintype A] [Nonempty A]
      [DecidableEq Y] [DecidableEq A] {M m₀ T n L : ℕ}
      (hM : 0 < M) (_ : 0 < m₀) (_ : 0 < T) (_ : 0 < n) (_ : 0 < L)
      (ℓ : A → Y → ℝ) (_ : ∀ a y, 0 ≤ ℓ a y) (mode : RiskMode X)
      (P_X : X → ℝ) (_ : IsProbDist P_X)
      (P_cond f_hat : X → Y → ℝ)
      (_ : ∀ x, IsProbDist (P_cond x)) (_ : ∀ x, IsProbDist (f_hat x))
      (w : Fin M → X → Y → ℝ) (_ : ∀ m x y, 0 ≤ w m x y ∧ w m x y ≤ 1)
      (α : Fin M → ℝ) (_ : ∀ m, 0 < α m ∧ α m < 1)
      (_ : ∀ m : Fin M, 0 < weightMass P_X P_cond w m)
      (_ : ∀ m : Fin M, 0 < weightMass P_X f_hat w m)
      (_ : ∀ m : Fin M, 2 / (m₀ : ℝ) ≤ weightMass P_X f_hat w m)
      {δ₁ δ₂ : ℝ} (_ : 0 < δ₁) (_ : 0 < δ₂) (useSublevel : Bool),
      let hMne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
      let ε := meanTVErr P_X f_hat P_cond
      let δ₀ := (4 / (m₀ : ℝ)) * ∑ m : Fin M, 1 / weightMass P_X f_hat w m
      let S_inv := ∑ m : Fin M, 1 / (α m * weightMass P_X f_hat w m)
      let C_reg_hi :=
        (8 * Mmin ℓ * S_inv / Real.sqrt (T : ℝ)) * (1 + Real.sqrt (((M : ℝ) + 1) / δ₁))
      let r_hat_mu :=
        Finset.univ.sup' hMne fun m : Fin M => weightMass P_X f_hat w m / weightMass P_X P_cond w m
      let err_TV := 2 * riskLip ℓ mode * ε +
        Mmin ℓ * Finset.univ.sup' hMne (fun m : Fin M => ε / (α m * weightMass P_X f_hat w m)) +
        Mmin ℓ * Finset.univ.sup' hMne (fun m : Fin M => ε / (α m * weightMass P_X P_cond w m))
      let err_OGD := (1 + r_hat_mu) * C_reg_hi
      let err_cal := Mmin ℓ * ((1 / (L : ℝ)) +
        Finset.univ.sup' hMne (fun m : Fin M =>
          (1 - α m) / (α m * weightMass P_X P_cond w m * (n : ℝ))) +
        Real.sqrt ((1 / (δ₂ * (n : ℝ))) * ∑ m : Fin M, 1 / ((α m) ^ 2 * weightMass P_X P_cond w m)))
      let B_of := pilotBoxRadius ℓ f_hat w α
      let κ_of :=
        fun (X_pil : Fin m₀ → X) (X_seq : Fin T → X) =>
        ogdAnchorMap ℓ mode f_hat w α (B_of X_pil) X_seq
      let C_of :=
        fun (X_pil : Fin m₀ → X) (X_seq : Fin T → X) (D_cal : Fin n → (X × Y) × (Fin T × Fin L)) =>
        if useSublevel then mixROCPSublevelSet ℓ w α (κ_of X_pil X_seq) (gridVal L) D_cal
        else mixROCPSet ℓ w α (κ_of X_pil X_seq) (gridVal L) D_cal
      let testRisk :=
        fun (X_pil : Fin m₀ → X) (X_seq : Fin T → X) (D_cal : Fin n → (X × Y) × (Fin T × Fin L)) =>
        ∑ x : X, P_X x * ∑ u : Fin T, uniformFin T u *
          ((1 / (L : ℝ)) * ∑ v : Fin L, setRisk ℓ mode (P_cond x) x (C_of X_pil X_seq D_cal x u v))
      (∀ (X_pil : Fin m₀ → X) (X_seq : Fin T → X)
        (μ : (Fin (n + 1) → (X × Y) × (Fin T × Fin L)) → ℝ), IsExchangeable μ → ∀ m : Fin M,
        (1 - α m) * (∑ D, μ D * w m (D (Fin.last n)).1.1 (D (Fin.last n)).1.2) ≤
          ∑ D, μ D * (w m (D (Fin.last n)).1.1 (D (Fin.last n)).1.2 *
            (if (D (Fin.last n)).1.2 ∈ C_of X_pil X_seq (Fin.init D)
                (D (Fin.last n)).1.1 (D (Fin.last n)).2.1 (D (Fin.last n)).2.2 then 1 else 0))) ∧
      (useSublevel = true → ∀ X_pil X_seq D_cal x u v,
        ∃ k : Anchor A Y, C_of X_pil X_seq D_cal x u v = sublevelSet ℓ k) ∧
      (∑ X_pil : Fin m₀ → X, prodDist m₀ P_X X_pil *
        ∑ X_seq : Fin T → X, prodDist T P_X X_seq *
        ∑ D_cal : Fin n → (X × Y) × (Fin T × Fin L),
          prodDist n (calSampleDist (L := L) P_X P_cond (uniformFin T)) D_cal *
          (if ¬ (testRisk X_pil X_seq D_cal ≤ optRandAllSubsets ℓ mode P_X P_cond w α +
                err_TV + err_OGD + err_cal) then (1 : ℝ) else 0) ≤
        δ₀ + δ₁ + δ₂)) ∧
    -- (4) Companion Weighted LP-cal: Complementary Slackness, Zero-Overhead Fast Path & Sublevel
    -- Preservation
    ((∀ {N M : ℕ} (W : Fin M → Fin N → ℝ) (_ : ∀ m i, 0 ≤ W m i) (s : Fin N → ℝ) (α : Fin M → ℝ)
      (η : Fin N → ℝ) (_ : ∀ i, 0 ≤ η i) (_ : ∀ i, η i ≤ 1)
      (_ : ∀ m : Fin M, (1 - α m) * (∑ i : Fin N, W m i) ≤ ∑ i : Fin N, W m i * η i)
      (u : Fin M → ℝ) (_ : ∀ m, 0 ≤ u m)
      (_ : ∑ i : Fin N, s i * η i = lpCalDualObj W s α u),
      ∀ m : Fin M, (1 - α m) * (∑ i : Fin N, W m i) ≤
        ∑ i : Fin N, W m i * (if s i ≤ ∑ m' : Fin M, W m' i * u m' then (1 : ℝ) else 0)) ∧
     (∀ {n M : ℕ} (W_cal : Fin M → Fin n → ℝ) (w_new : Fin M → ℝ) (_ : ∀ m, w_new m ≤ 1)
      (s_cal : Fin n → ℝ) (_ : ∀ i, 0 ≤ s_cal i) (s_new : ℝ) (_ : 0 ≤ s_new)
      (α : Fin M → ℝ) (_ : ∀ m, α m ≤ 1)
      (_ : ∀ m : Fin M, (1 - α m) * ((∑ i : Fin n, W_cal m i) + 1) ≤
        ∑ i : Fin n, W_cal m i * (if s_cal i = 0 then (1 : ℝ) else 0)),
      let W : Fin M → Fin (n + 1) → ℝ := fun m => snocTuple (W_cal m) (w_new m)
      let s : Fin (n + 1) → ℝ := snocTuple s_cal s_new
      let η0 : Fin (n + 1) → ℝ := snocTuple (fun i => if s_cal i = 0 then (1 : ℝ) else 0) 0
      (∀ i, 0 ≤ η0 i ∧ η0 i ≤ 1) ∧
      (∀ m : Fin M, (1 - α m) * (∑ i : Fin (n + 1), W m i) ≤ ∑ i : Fin (n + 1), W m i * η0 i) ∧
      (∑ i : Fin (n + 1), s i * η0 i = 0) ∧
      (lpCalDualObj W s α 0 = 0) ∧
      (∀ u : Fin M → ℝ, (∀ m, 0 ≤ u m) → lpCalDualObj W s α u ≤ 0)) ∧
     (∀ {Y A : Type} [Fintype Y] {n M : ℕ}
      (ℓ : A → Y → ℝ) (k : Anchor A Y)
      (W_cal : Fin M → Fin n → ℝ) (s_cal : Fin n → ℝ) (α : Fin M → ℝ)
      (w_test : Fin M → ℝ) (_ : ∀ m, 0 ≤ w_test m)
      (U_feas : Set (Fin M → ℝ)) (_ : Convex ℝ U_feas)
      (uStar : ℝ → Fin M → ℝ)
      (_ : ∀ s : ℝ, uStar s ∈ U_feas) (_ : ∀ (s : ℝ) (m : Fin M), 0 ≤ uStar s m)
      (_ : ∀ (s : ℝ), ∀ u ∈ U_feas,
        lpCalDualObj (fun m => snocTuple (W_cal m) (w_test m)) (snocTuple s_cal s) α u ≤
        lpCalDualObj (fun m => snocTuple (W_cal m) (w_test m)) (snocTuple s_cal s) α (uStar s))
      (_ : (∀ (s : ℝ), ∀ u ∈ U_feas, u ≠ uStar s →
              lpCalDualObj (fun m => snocTuple (W_cal m) (w_test m)) (snocTuple s_cal s) α u =
              lpCalDualObj (fun m =>
                snocTuple (W_cal m) (w_test m)) (snocTuple s_cal s) α (uStar s) →
              vecSqNorm (uStar s) < vecSqNorm u) ∨
           (∀ (s : ℝ), ∀ u ∈ U_feas, u ≠ uStar s →
              lpCalDualObj (fun m => snocTuple (W_cal m) (w_test m)) (snocTuple s_cal s) α u =
              lpCalDualObj (fun m =>
                snocTuple (W_cal m) (w_test m)) (snocTuple s_cal s) α (uStar s) →
              lexLt (uStar s) u)),
      ∃ y_max : Y,
        (Finset.univ.filter fun y : Y =>
          excessLossScore ℓ k y ≤ vecDot w_test (uStar (excessLossScore ℓ k y))) =
        sublevelSet ℓ (k.1, y_max))) ∧
    -- (5) Full Structural Sharpness Witnesses (W2, W4, W6, W7, W9b)
    ((let ℓ : Fin 2 → Fin 3 → ℝ :=
      fun a y => match a.val, y.val with | 0, 0 => 0 | 0, _ => 8 | _, 0 => 11 | _, _ => 1
      let p : Fin 3 → ℝ := fun y => match y.val with | 0 => 2 / 5 | 1 => 7 / 20 | _ => 1 / 4
      let J : ℝ → Finset (Fin 3) → ℝ :=
        fun β S => robustRisk ℓ S (1 - ∑ y ∈ S, p y) - β * ∑ y ∈ S, p y
      IsProbDist p ∧ Disjoint ({0} : Finset (Fin 3)) {1, 2} ∧
        J (1 / 2) {0} < J (1 / 2) {1, 2} ∧ J 2 {1, 2} < J 2 {0}) ∧
     (let ℓ : Unit → Fin 2 → ℝ := fun _ y => if y = 0 then 0 else 10
      let P_X : Unit → ℝ := fun _ => 1
      let P_cond : Unit → Fin 2 → ℝ := fun _ _ => 1 / 2
      let w : Fin 1 → Unit → Fin 2 → ℝ := fun _ _ _ => 1
      let α : Fin 1 → ℝ := fun _ => 1 / 4
      (∀ S : Finset (Fin 2), S.Nonempty → 3 / 4 ≤ ∑ y ∈ S, P_cond () y →
        setRisk ℓ RiskMode.localCov (P_cond ()) () S = 10) ∧
      optRand ℓ RiskMode.localCov P_X P_cond w α ≤ 15 / 2) ∧
     (let W : Fin 1 → Fin 3 → ℝ := fun _ i => match i.val with | 0 => 1 | 1 => -1 | _ => 1
      let s : Fin 3 → ℝ := fun i => match i.val with | 2 => 10 | _ => 0
      let α : Fin 1 → ℝ := fun _ => 1 / 10
      let η : Fin 3 → ℝ := fun i => match i.val with | 0 => 1 | _ => 0
      let u : Fin 1 → ℝ := fun _ => 0
      (∀ i, 0 ≤ η i ∧ η i ≤ 1) ∧
      (1 - α 0) * (∑ i : Fin 3, W 0 i) ≤ ∑ i : Fin 3, W 0 i * η i ∧
      (∑ i : Fin 3, s i * η i = lpCalDualObj W s α u) ∧
      (∑ i : Fin 3, W 0 i * (if s i ≤ ∑ m : Fin 1, W m i * u m then (1 : ℝ) else 0)) <
        (1 - α 0) * (∑ i : Fin 3, W 0 i)) ∧
     (∀ ε : ℝ, 0 < ε → ε < 1 →
      let ℓ : Unit → Fin 2 → ℝ := fun _ y => if y = 0 then 0 else 10
      let P_X : Unit → ℝ := fun _ => 1
      let P_cond : Unit → Fin 2 → ℝ := fun _ y => if y = 0 then 1 - ε else ε
      let w : Fin 1 → Unit → Fin 2 → ℝ := fun _ _ _ => 1
      let α : Fin 1 → ℝ := fun _ => 0
      ∀ ν : Fin 1 → ℝ, dualObj ℓ RiskMode.localCov P_X P_cond w α ν = 10 →
        10 * (1 - ε) / ε ≤ ν 0) ∧
     (let ℓ : Unit → Fin 3 → ℝ := fun _ y => match y.val with | 0 => 0 | 1 => 4 | _ => 9
      let w : Fin 1 → Unit → Fin 3 → ℝ := fun _ _ y => if y = 2 then 1 else 0
      let α : Fin 1 → ℝ := fun _ => 1 / 2
      let κ : Unit → Fin 2 → Anchor Unit (Fin 3) := fun _ u => if u = 0 then ((), 0) else ((), 2)
      let valV : Fin 3 → ℝ := fun v => match v.val with | 0 => 0 | 1 => 1 / 2 | _ => 9 / 10
      let D_cal : Fin 2 → (Unit × Fin 3) × (Fin 2 × Fin 3) := fun i =>
        if i = 0 then (((), 2), (1, 0)) else (((), 2), (0, 2))
      mixROCPSet ℓ w α κ valV D_cal () 0 1 = ({0, 2} : Finset (Fin 3)) ∧
      (∀ k : Anchor Unit (Fin 3), mixROCPSet ℓ w α κ valV D_cal () 0 1 ≠ sublevelSet ℓ k) ∧
      mixROCPSublevelSet ℓ w α κ valV D_cal () 0 1 = sublevelSet ℓ ((), 2)))

/-- Master resolution theorem for Group- and Label-Conditional ROCP. -/
theorem SolveAll.GroupLabelConditionalROCP :
    GroupLabelConditionalROCPStatement := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X Y A _ _ _ _ _ _ _ M ℓ hℓ mode P_X hPX P_cond hPcond w hw α hα
    obtain ⟨νStar, hν0, _, hνopt, _⟩ := strong_duality ℓ hℓ mode hPX hPcond hw hα
    exact ⟨fun S hS a β hβ0 hβ1 => robustLoss_eq_closed_form ℓ S hS a hβ0 hβ1,
      fun G x S a => pointwise_group_minimax ℓ G α x S a,
      canonical_anchor_card,
      optRandAllSubsets_eq_optRand ℓ hℓ mode hPX hPcond hw (fun m => le_of_lt (hα m)),
      ⟨νStar, hν0, hνopt, (slater_dual_bound ℓ hℓ mode hPX hPcond hw hα hν0 hνopt).2⟩,
      fun η hη0 hη1 =>
        mixture_padding_sensitivity ℓ hℓ mode hPX hPcond hw (fun m => le_of_lt (hα m)) hη0 hη1⟩
  · intro X Y A U V _ _ _ _ n K J ℓ G H α_G hαG α_H hαH κ valV hV μ hμ useSublevel
    exact opdMixROCP_group_label_conditional_coverage ℓ G H hαG hαH κ hV hμ useSublevel
  · intro X Y A _ _ _ _ _ _ _ M m₀ T n L hM hm₀ hT hn hL ℓ hℓ mode P_X hPX P_cond f_hat hPcond hfhat
      w hw α hα hμ hμhat hm₀_big δ₁ δ₂ hδ₁ hδ₂ useSublevel
    have hmain :=
      opdMixROCP_main hM hm₀ hT hn hL ℓ hℓ mode hPX hPcond hfhat hw hα hμ hμhat hm₀_big hδ₁ hδ₂
      useSublevel
    refine ⟨fun X_pil X_seq μ hμex m => ?_, ?_, hmain.2⟩
    · convert hmain.1 X_pil X_seq μ hμex m using 2
      congr 2
      split_ifs <;> rfl
    intro hsu X_pil X_seq D_cal x u v
    dsimp only
    rw [ite_eq_left hsu]
    exact mixROCPSublevelSet_is_sublevel ℓ w α _ (gridVal L) D_cal x u v
  · refine ⟨fun W hW s α η hη0 hη1 hfeas u hu0 hstrong =>
        (lpCal_complementary_slackness hW s α hη0 hη1 hfeas hu0 hstrong).2,
      fun W_cal w_new hw_new1 s_cal hs_cal s_new hs_new α hα1 hEcal =>
        lpCal_fast_path_zero_dual hw_new1 hs_cal hs_new hα1 hEcal, ?_⟩
    intro Y A _ n M ℓ k W_cal s_cal α w_test hw_test U_feas hU_conv uStar hu_mem hu_nn hu_opt htie
    rcases htie with htie_l2 | htie_lex
    · exact lpCal_group_only_is_sublevel ℓ k W_cal s_cal α w_test hw_test
        (fun a b => vecSqNorm a < vecSqNorm b) (fun _ _ h => sqNorm_asym h)
        (fun h0 h1 hp => sqNorm_strict_convex_tiebreaker hp h0 h1)
        U_feas hU_conv uStar hu_mem hu_nn hu_opt htie_l2
    · exact lpCal_group_only_is_sublevel ℓ k W_cal s_cal α w_test hw_test
        lexLt (fun _ _ h => lexLt_asym h)
        (fun h0 h1 hp => lexLt_strict_convex_tiebreaker hp h0 h1)
        U_feas hU_conv uStar hu_mem hu_nn hu_opt htie_lex
  · exact ⟨witness_rocp_non_nested, witness_atomic_det_gap, witness_signed_weight_breaks_lpcal,
      fun ε hε0 hε1 => witness_alpha_zero_dual_blowup hε0 hε1,
      witness_label_non_sublevel_raw_mix⟩

end

end Papers.group_rocp
