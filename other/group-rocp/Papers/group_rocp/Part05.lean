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

public import Papers.group_rocp.Part04

/-!
# Decision-Optimal Conformal Prediction Sets under Group-, Label-, and Localized-Conditional
Guarantees (Part 5)

Part 5 of 6 of the Lean 4 formalization of Hexagon `2612.01048v1`.
-/

namespace Papers.group_rocp

@[expose] public section

open scoped BigOperators

namespace SolveAll.GroupLabelConditionalROCP

/-- **Lemma 6B: Single-Pass Coordinate-Wise OGD Expected & High-Probability Excess Risk +
Shortfall.** -/
theorem ogd_regret_and_shortfall {X Y A : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    [Fintype A] [Nonempty A] [DecidableEq Y] [DecidableEq A] {M T : ℕ} (hT : 0 < T)
    (ℓ : A → Y → ℝ) (hℓ : ∀ a y, 0 ≤ ℓ a y) (mode : RiskMode X)
    {P_X : X → ℝ} (hPX : IsProbDist P_X)
    {f_hat : X → Y → ℝ} (hfhat : ∀ x, IsProbDist (f_hat x))
    {w : Fin M → X → Y → ℝ} (hw : ∀ m x y, 0 ≤ w m x y ∧ w m x y ≤ 1)
    {α : Fin M → ℝ} (hα : ∀ m, 0 < α m ∧ α m < 1)
    (hμhat : ∀ m : Fin M, 0 < weightMass P_X f_hat w m)
    {B : Fin M → ℝ} (hB_ge : ∀ m : Fin M, Mmin ℓ / (α m * weightMass P_X f_hat w m) ≤ B m) :
    let S_B := ∑ m : Fin M, B m
    let π_bar := ogdKernel ℓ mode f_hat w α B
    -- (1) Exact unconditional expected risk bound (ZERO M factor!):
    (∑ X_seq : Fin T → X, prodDist T P_X X_seq * kernelRisk ℓ mode P_X f_hat (π_bar X_seq) ≤
      optRand ℓ mode P_X f_hat w α + 2 * S_B / Real.sqrt (T : ℝ)) ∧
    -- (2) High-probability simultaneous risk & shortfall bound:
    (∀ δ₁ : ℝ, 0 < δ₁ →
      let C_reg := (2 * S_B / Real.sqrt (T : ℝ)) * (1 + Real.sqrt (((M : ℝ) + 1) / δ₁))
      ∑ X_seq : Fin T → X, prodDist T P_X X_seq *
        (if ¬ (kernelRisk ℓ mode P_X f_hat (π_bar X_seq) ≤ optRand ℓ mode P_X f_hat w α + C_reg ∧
               ∀ j : Fin M, B j * max 0 (kernelShortfall ℓ P_X f_hat w α (π_bar X_seq) j) ≤ C_reg)
         then (1 : ℝ) else 0) ≤ δ₁) := by
  dsimp only
  set S_B := ∑ m : Fin M, B m
  set π_bar := ogdKernel ℓ mode f_hat w α B
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hsqT : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hTpos
  have hB0 : ∀ m : Fin M, 0 ≤ B m := fun m =>
    le_trans (div_nonneg (Mmin_nonneg ℓ hℓ) (mul_nonneg (le_of_lt (hα m).1) (le_of_lt (hμhat m))))
      (hB_ge m)
  have hSB0 : 0 ≤ S_B := Finset.sum_nonneg fun m _ => hB0 m
  have hw0 : ∀ m x y, 0 ≤ w m x y := fun m x y => (hw m x y).1
  have hα_pos : ∀ m, 0 < α m := fun m => (hα m).1
  have hα_b : ∀ m, 0 ≤ α m ∧ α m ≤ 1 := fun m => ⟨le_of_lt (hα m).1, le_of_lt (hα m).2⟩
  -- Strong duality + Slater box on the perturbed problem
  obtain ⟨νStar, hνStar0, _, hνStar_opt, _⟩ :=
    strong_duality ℓ hℓ mode hPX hfhat hw0 hα_pos
  have hνStar_le_B : ∀ m : Fin M, νStar m ≤ B m := fun m =>
    le_trans ((slater_dual_bound ℓ hℓ mode hPX hfhat hw0 hα_pos hνStar0 hνStar_opt).2 m (hμhat m))
      (hB_ge m)
  -- For any fixed deterministic ν ∈ [0, 2 B], define the martingale difference step
  let martStep : (Fin M → ℝ) → ∀ k : ℕ, (Fin k → X) → X → ℝ := fun ν k hist x =>
    let νk := ogdDualIterate ℓ mode f_hat w α B T k hist
    let πk : X → Anchor A Y → ℝ := fun x' => diracDist (bestRespAnchor ℓ mode f_hat w α νk x')
    ∑ m : Fin M, (ν m - νk m) *
      (kernelShortfall ℓ P_X f_hat w α πk m -
        ogdSubgrad ℓ f_hat w α x (bestRespAnchor ℓ mode f_hat w α νk x) m)
  -- Key deterministic Lagrangian inequality for any ν ∈ [0, 2 B]
  have hlag_det : ∀ (ν : Fin M → ℝ), (∀ m, 0 ≤ ν m ∧ ν m ≤ 2 * B m) →
      ∀ X_seq : Fin T → X,
        kernelRisk ℓ mode P_X f_hat (π_bar X_seq) +
          ∑ m : Fin M, ν m * kernelShortfall ℓ P_X f_hat w α (π_bar X_seq) m ≤
        optRand ℓ mode P_X f_hat w α + 2 * S_B / Real.sqrt (T : ℝ) +
          (1 / (T : ℝ)) * adaptedSum (martStep ν) T X_seq := by
    intro ν hν X_seq
    -- Decompose R_hat(π_bar) and g_hat(π_bar) as averages over t : Fin T of dirac best-responses
    -- π_t
    let πt : Fin T → X → Anchor A Y → ℝ := fun t x =>
      diracDist (ogdAnchorMap ℓ mode f_hat w α B X_seq x t)
    have hR_avg : kernelRisk ℓ mode P_X f_hat (π_bar X_seq) =
        (1 / (T : ℝ)) * ∑ t : Fin T, kernelRisk ℓ mode P_X f_hat (πt t) := by
      unfold kernelRisk π_bar ogdKernel
      have h1 : ∀ x : X, ∑ k : Anchor A Y,
        inducedKernel (ogdAnchorMap ℓ mode f_hat w α B X_seq) (uniformFin T) x k *
          anchorRisk ℓ mode (f_hat x) x k =
          (1 / (T : ℝ)) * ∑ t : Fin T, ∑ k : Anchor A Y,
            πt t x k * anchorRisk ℓ mode (f_hat x) x k := fun x => by
        rw [sum_inducedKernel, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        dsimp only [uniformFin, πt]
        rw [sum_dirac_mul]
      simp_rw [h1]
      have hpull : ∀ x : X,
        P_X x * ((1 / (T : ℝ)) * ∑ t : Fin T, ∑ k : Anchor A Y,
        πt t x k * anchorRisk ℓ mode (f_hat x) x k) =
          ∑ t : Fin T,
            (1 / (T : ℝ)) *
            (P_X x * ∑ k : Anchor A Y, πt t x k * anchorRisk ℓ mode (f_hat x) x k) := fun x => by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring
      simp_rw [hpull]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
    have hg_avg : ∀ m : Fin M, kernelShortfall ℓ P_X f_hat w α (π_bar X_seq) m =
        (1 / (T : ℝ)) * ∑ t : Fin T, kernelShortfall ℓ P_X f_hat w α (πt t) m := fun m => by
      unfold kernelShortfall π_bar ogdKernel
      have h1 : ∀ x : X, targetRHS f_hat w α m x -
          ∑ k : Anchor A Y,
            inducedKernel (ogdAnchorMap ℓ mode f_hat w α B X_seq) (uniformFin T) x k *
            covWeight f_hat w m x (sublevelSet ℓ k) =
          (1 / (T : ℝ)) * ∑ t : Fin T, (targetRHS f_hat w α m x -
            ∑ k : Anchor A Y, πt t x k * covWeight f_hat w m x (sublevelSet ℓ k)) := fun x => by
        rw [sum_inducedKernel]
        simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        have hT0 : (T : ℝ) ≠ 0 := ne_of_gt hTpos
        rw [mul_sub]
        congr 1
        · field_simp
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          dsimp only [uniformFin, πt]
          rw [sum_dirac_mul]
      simp_rw [h1]
      have hpull : ∀ x : X, P_X x * ((1 / (T : ℝ)) * ∑ t : Fin T, (targetRHS f_hat w α m x -
            ∑ k : Anchor A Y, πt t x k * covWeight f_hat w m x (sublevelSet ℓ k))) =
          ∑ t : Fin T, (1 / (T : ℝ)) * (P_X x * (targetRHS f_hat w α m x -
            ∑ k : Anchor A Y, πt t x k * covWeight f_hat w m x (sublevelSet ℓ k))) := fun x => by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring
      simp_rw [hpull]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
    have hstep_opt : ∀ t : Fin T,
        kernelRisk ℓ mode P_X f_hat (πt t) +
          ∑ m : Fin M,
            ogdDualIterate ℓ mode f_hat w α B T t.val (takePrefix X_seq t.val (le_of_lt t.isLt)) m *
            kernelShortfall ℓ P_X f_hat w α (πt t) m ≤
        optRand ℓ mode P_X f_hat w α := by
      intro t
      set νt := ogdDualIterate ℓ mode f_hat w α B T t.val (takePrefix X_seq t.val (le_of_lt t.isLt))
      have hπt : IsAnchorKernel (πt t) := fun x => isProbDist_dirac _
      have heq : kernelRisk ℓ mode P_X f_hat (πt t) +
          ∑ m : Fin M, νt m * kernelShortfall ℓ P_X f_hat w α (πt t) m =
          dualObj ℓ mode P_X f_hat w α νt := by
        rw [← lagrangian_identity ℓ mode P_X f_hat w α νt hπt]
        unfold dualObj
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1
        dsimp only [πt, ogdAnchorMap]
        rw [sum_dirac_mul, bestRespAnchor_spec]
      rw [heq]
      exact weak_duality ℓ hℓ mode hPX hfhat hw0 (fun m => le_of_lt (hα m).1)
        (fun m => (ogdDualIterate_bounds ℓ mode f_hat w α hB0 T _ _ m).1)
    have hcomb : kernelRisk ℓ mode P_X f_hat (π_bar X_seq) +
        ∑ m : Fin M, ν m * kernelShortfall ℓ P_X f_hat w α (π_bar X_seq) m =
        (1 / (T : ℝ)) * ∑ t : Fin T, (kernelRisk ℓ mode P_X f_hat (πt t) +
          ∑ m : Fin M,
            ogdDualIterate ℓ mode f_hat w α B T t.val (takePrefix X_seq t.val (le_of_lt t.isLt)) m *
            kernelShortfall ℓ P_X f_hat w α (πt t) m) +
        (1 / (T : ℝ)) * ∑ t : Fin T, ∑ m : Fin M,
          (ν m - ogdDualIterate ℓ mode f_hat w α B T t.val
            (takePrefix X_seq t.val (le_of_lt t.isLt)) m) *
            ogdSubgrad ℓ f_hat w α (X_seq t) (ogdAnchorMap ℓ mode f_hat w α B X_seq (X_seq t) t) m +
        (1 / (T : ℝ)) * adaptedSum (martStep ν) T X_seq := by
      rw [hR_avg]
      simp_rw [hg_avg]
      unfold adaptedSum martStep
      have hlin : ∑ m : Fin M,
        ν m * ((1 / (T : ℝ)) * ∑ t : Fin T, kernelShortfall ℓ P_X f_hat w α (πt t) m) =
          (1 / (T : ℝ)) * ∑ t : Fin T, ∑ m : Fin M,
            ν m * kernelShortfall ℓ P_X f_hat w α (πt t) m := by
        have : ∀ m : Fin M,
          ν m * ((1 / (T : ℝ)) * ∑ t : Fin T, kernelShortfall ℓ P_X f_hat w α (πt t) m) =
            (1 / (T : ℝ)) * ∑ t : Fin T, ν m * kernelShortfall ℓ P_X f_hat w α (πt t) m :=
              fun m => by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by ring
        simp_rw [this]
        rw [← Finset.mul_sum, Finset.sum_comm]
      rw [hlin, ← mul_add, ← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      have hinner : ∑ m : Fin M, ν m * kernelShortfall ℓ P_X f_hat w α (πt t) m =
          (∑ m : Fin M,
            ogdDualIterate ℓ mode f_hat w α B T t.val (takePrefix X_seq t.val (le_of_lt t.isLt)) m *
            kernelShortfall ℓ P_X f_hat w α (πt t) m) +
          (∑ m : Fin M,
            (ν m - ogdDualIterate ℓ mode f_hat w α B T t.val
            (takePrefix X_seq t.val (le_of_lt t.isLt)) m) *
            ogdSubgrad ℓ f_hat w α (X_seq t) (ogdAnchorMap ℓ mode f_hat w α B X_seq (X_seq t) t) m)
              +
          (∑ m : Fin M,
            (ν m - ogdDualIterate ℓ mode f_hat w α B T t.val
            (takePrefix X_seq t.val (le_of_lt t.isLt)) m) *
            (kernelShortfall ℓ P_X f_hat w α (πt t) m -
              ogdSubgrad ℓ f_hat w α (X_seq t) (ogdAnchorMap ℓ mode f_hat w α B X_seq (X_seq t) t)
                m)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => by ring
      dsimp only
      have heq_πt : (fun x' => diracDist (bestRespAnchor ℓ mode f_hat w α
          (ogdDualIterate ℓ mode f_hat w α B T t.val (takePrefix X_seq t.val (le_of_lt t.isLt)))
            x')) = πt t := rfl
      rw [heq_πt]
      unfold ogdAnchorMap at hinner ⊢
      change kernelRisk ℓ mode P_X f_hat (πt t) + ∑ m : Fin M,
        ν m * kernelShortfall ℓ P_X f_hat w α (πt t) m = _
      linarith
    have hopt_avg : (1 / (T : ℝ)) * ∑ t : Fin T, (kernelRisk ℓ mode P_X f_hat (πt t) +
        ∑ m : Fin M,
          ogdDualIterate ℓ mode f_hat w α B T t.val (takePrefix X_seq t.val (le_of_lt t.isLt)) m *
          kernelShortfall ℓ P_X f_hat w α (πt t) m) ≤ optRand ℓ mode P_X f_hat w α := by
      calc
        (1 / (T : ℝ)) * ∑ t : Fin T, (kernelRisk ℓ mode P_X f_hat (πt t) +
            ∑ m : Fin M,
              ogdDualIterate ℓ mode f_hat w α B T t.val (takePrefix X_seq t.val (le_of_lt t.isLt))
              m *
              kernelShortfall ℓ P_X f_hat w α (πt t) m)
          ≤ (1 / (T : ℝ)) * ∑ _ : Fin T, optRand ℓ mode P_X f_hat w α :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hstep_opt t) (by positivity)
        _ = optRand ℓ mode P_X f_hat w α := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hT0 : (T : ℝ) ≠ 0 := ne_of_gt hTpos
            field_simp
    have htele := ogd_telescoping_regret hT ℓ mode hfhat hw hα_b hB0 X_seq hν
    linarith
  -- Martingale mean zero & variance ≤ (2 * S_B)^2 for every ν ∈ [0, 2 B]
  have hmart_props : ∀ (ν : Fin M → ℝ), (∀ m, 0 ≤ ν m ∧ ν m ≤ 2 * B m) →
      (∑ X_seq : Fin T → X, prodDist T P_X X_seq * adaptedSum (martStep ν) T X_seq = 0) ∧
      (∑ X_seq : Fin T → X, prodDist T P_X X_seq * (adaptedSum (martStep ν) T X_seq) ^ 2 ≤
        (T : ℝ) * (2 * S_B) ^ 2) := by
    intro ν hν
    refine martingale_sum_mean_and_sq hPX (martStep ν) ((2 * S_B) ^ 2) ?_ ?_ T
    · intro k hist
      dsimp only [martStep]
      set νk := ogdDualIterate ℓ mode f_hat w α B T k hist
      set πk : X → Anchor A Y → ℝ := fun x' => diracDist (bestRespAnchor ℓ mode f_hat w α νk x')
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun m _ => ?_
      have hfactor : ∑ x : X, P_X x * ((ν m - νk m) * (kernelShortfall ℓ P_X f_hat w α πk m -
          ogdSubgrad ℓ f_hat w α x (bestRespAnchor ℓ mode f_hat w α νk x) m)) =
          (ν m - νk m) * ((∑ x : X, P_X x) * kernelShortfall ℓ P_X f_hat w α πk m -
            ∑ x : X, P_X x * ogdSubgrad ℓ f_hat w α x (bestRespAnchor ℓ mode f_hat w α νk x) m) :=
              by
        rw [Finset.sum_mul, mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      have hEsub : ∑ x : X,
        P_X x * ogdSubgrad ℓ f_hat w α x (bestRespAnchor ℓ mode f_hat w α νk x) m =
          kernelShortfall ℓ P_X f_hat w α πk m := by
        unfold ogdSubgrad kernelShortfall πk
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 2
        exact (sum_dirac_mul (bestRespAnchor ℓ mode f_hat w α νk x)
          (fun k => covWeight f_hat w m x (sublevelSet ℓ k))).symm
      rw [hfactor, hPX.2, one_mul, hEsub, sub_self, mul_zero]
    · intro k hist
      set νk := ogdDualIterate ℓ mode f_hat w α B T k hist
      set πk : X → Anchor A Y → ℝ := fun x' => diracDist (bestRespAnchor ℓ mode f_hat w α νk x')
      have hbd : ∀ x : X, |martStep ν k hist x| ≤ 2 * S_B := fun x => by
        dsimp only [martStep]
        calc
          |∑ m : Fin M, (ν m - νk m) * (kernelShortfall ℓ P_X f_hat w α πk m -
              ogdSubgrad ℓ f_hat w α x (bestRespAnchor ℓ mode f_hat w α νk x) m)|
            ≤ ∑ m : Fin M, |(ν m - νk m) * (kernelShortfall ℓ P_X f_hat w α πk m -
                ogdSubgrad ℓ f_hat w α x (bestRespAnchor ℓ mode f_hat w α νk x) m)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ m : Fin M, (2 * B m) * 1 := by
              refine Finset.sum_le_sum fun m _ => ?_
              rw [abs_mul]
              have h1 : |ν m - νk m| ≤ 2 * B m := by
                have hb := ogdDualIterate_bounds ℓ mode f_hat w α hB0 T k hist m
                rw [abs_le]; exact ⟨by linarith [(hν m).1, hb.2], by linarith [(hν m).2, hb.1]⟩
              -- Both kernelShortfall πk m and ogdSubgrad x k m lie in [-α m, 1 - α m], interval
              -- width 1!
              have hsub_range : ∀ x' : X,
                -α m ≤ ogdSubgrad ℓ f_hat w α x' (bestRespAnchor ℓ mode f_hat w α νk x') m ∧
                  ogdSubgrad ℓ f_hat w α x' (bestRespAnchor ℓ mode f_hat w α νk x') m ≤ 1 - α m :=
                    fun x' => by
                unfold ogdSubgrad targetRHS covWeight
                have hc0 : 0 ≤ ∑ y ∈ sublevelSet ℓ (bestRespAnchor ℓ mode f_hat w α νk x'),
                  w m x' y * f_hat x' y :=
                  Finset.sum_nonneg fun y _ => mul_nonneg (hw m x' y).1 ((hfhat x').1 y)
                have hcle : ∑ y ∈ sublevelSet ℓ (bestRespAnchor ℓ mode f_hat w α νk x'),
                  w m x' y * f_hat x' y ≤
                    ∑ y : Y, w m x' y * f_hat x' y :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ =>
                    mul_nonneg (hw m x' y).1 ((hfhat x').1 y)
                have htot1 : ∑ y : Y, w m x' y * f_hat x' y ≤ 1 := by
                  calc ∑ y : Y, w m x' y * f_hat x' y ≤ ∑ y : Y, 1 * f_hat x' y :=
                        Finset.sum_le_sum fun y _ =>
                          mul_le_mul_of_nonneg_right (hw m x' y).2 ((hfhat x').1 y)
                    _ = 1 := by simp [(hfhat x').2]
                exact ⟨by nlinarith [(hα m).1], by nlinarith [(hα m).2]⟩
              have hE_eq : kernelShortfall ℓ P_X f_hat w α πk m =
                  ∑ x' : X,
                    P_X x' * ogdSubgrad ℓ f_hat w α x' (bestRespAnchor ℓ mode f_hat w α νk x') m :=
                    by
                unfold ogdSubgrad kernelShortfall πk
                refine Finset.sum_congr rfl fun x' _ => ?_
                congr 2
                exact sum_dirac_mul (bestRespAnchor ℓ mode f_hat w α νk x')
                  (fun k => covWeight f_hat w m x' (sublevelSet ℓ k))
              have hE_lo : -α m ≤ kernelShortfall ℓ P_X f_hat w α πk m := by
                rw [hE_eq]
                calc
                  -α m = ∑ x' : X, P_X x' * (-α m) := by rw [← Finset.sum_mul, hPX.2, one_mul]
                  _ ≤ ∑ x' : X,
                    P_X x' * ogdSubgrad ℓ f_hat w α x' (bestRespAnchor ℓ mode f_hat w α νk x') m :=
                    Finset.sum_le_sum fun x' _ =>
                      mul_le_mul_of_nonneg_left (hsub_range x').1 (hPX.1 x')
              have hE_hi : kernelShortfall ℓ P_X f_hat w α πk m ≤ 1 - α m := by
                rw [hE_eq]
                calc
                  ∑ x' : X,
                    P_X x' * ogdSubgrad ℓ f_hat w α x' (bestRespAnchor ℓ mode f_hat w α νk x') m
                    ≤ ∑ x' : X, P_X x' * (1 - α m) :=
                      Finset.sum_le_sum fun x' _ =>
                        mul_le_mul_of_nonneg_left (hsub_range x').2 (hPX.1 x')
                  _ = 1 - α m := by rw [← Finset.sum_mul, hPX.2, one_mul]
              have h2 : |kernelShortfall ℓ P_X f_hat w α πk m -
                  ogdSubgrad ℓ f_hat w α x (bestRespAnchor ℓ mode f_hat w α νk x) m| ≤ 1 := by
                rw [abs_le]; exact ⟨by linarith [(hsub_range x).2], by linarith [(hsub_range x).1]⟩
              exact mul_le_mul h1 h2 (abs_nonneg _) (by linarith [hB0 m])
          _ = 2 * S_B := by
              simp_rw [mul_one, ← Finset.mul_sum]; rfl
      calc
        ∑ x : X, P_X x * (martStep ν k hist x) ^ 2
          ≤ ∑ x : X, P_X x * (2 * S_B) ^ 2 := by
            refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hPX.1 x)
            have h1 : |martStep ν k hist x| ^ 2 ≤ (2 * S_B) ^ 2 := by
              nlinarith [hbd x, abs_nonneg (martStep ν k hist x)]
            rwa [sq_abs] at h1
        _ = (2 * S_B) ^ 2 := by rw [← Finset.sum_mul, hPX.2, one_mul]
  constructor
  · -- Part (1): Unconditional expected risk bound with ν = 0
    have hν0 : ∀ m : Fin M, (0 : ℝ) ≤ (0 : Fin M → ℝ) m ∧ (0 : Fin M → ℝ) m ≤ 2 * B m :=
      fun m => by simp only [Pi.zero_apply]; exact ⟨le_rfl, by linarith [hB0 m]⟩
    have hmean0 := (hmart_props 0 hν0).1
    calc
      ∑ X_seq : Fin T → X, prodDist T P_X X_seq * kernelRisk ℓ mode P_X f_hat (π_bar X_seq)
        ≤ ∑ X_seq : Fin T → X, prodDist T P_X X_seq *
            (optRand ℓ mode P_X f_hat w α + 2 * S_B / Real.sqrt (T : ℝ) +
              (1 / (T : ℝ)) * adaptedSum (martStep 0) T X_seq) := by
          refine Finset.sum_le_sum fun X_seq _ =>
            mul_le_mul_of_nonneg_left ?_ (prodDist_nonneg hPX X_seq)
          have h := hlag_det 0 hν0 X_seq
          simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h
          exact h
      _ = optRand ℓ mode P_X f_hat w α + 2 * S_B / Real.sqrt (T : ℝ) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
            (isProbDist_prodDist T hPX).2, one_mul]
          have hpull : ∑ X_seq : Fin T →
            X, prodDist T P_X X_seq * ((1 / (T : ℝ)) * adaptedSum (martStep 0) T X_seq) =
              (1 / (T : ℝ)) * ∑ X_seq : Fin T →
                X, prodDist T P_X X_seq * adaptedSum (martStep 0) T X_seq := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun X_seq _ => by ring
          rw [hpull, hmean0, mul_zero, add_zero]
  · -- Part (2): High-probability simultaneous risk & shortfall bound on M + 1 fixed test vectors
    intro δ₁ hδ₁
    set C_reg := (2 * S_B / Real.sqrt (T : ℝ)) * (1 + Real.sqrt (((M : ℝ) + 1) / δ₁))
    set rad := (2 * S_B / Real.sqrt (T : ℝ)) * Real.sqrt (((M : ℝ) + 1) / δ₁)
    -- Define the M + 1 fixed deterministic test vectors: ν_0 = 0 and ν_{j+1} = νStar + B j • e_j
    let νTest : Fin (M + 1) → Fin M → ℝ :=
      Fin.cons 0 (fun j : Fin M => fun m => νStar m + if m = j then B j else 0)
    have hνTest_b : ∀ (a : Fin (M + 1)) (m : Fin M), 0 ≤ νTest a m ∧ νTest a m ≤ 2 * B m := by
      intro a m
      refine Fin.cases ?_ (fun j => ?_) a
      · simp only [νTest, Fin.cons_zero, Pi.zero_apply]
        exact ⟨le_rfl, by linarith [hB0 m]⟩
      · simp only [νTest, Fin.cons_succ]
        split_ifs with hmj
        · subst hmj; exact ⟨by linarith [hνStar0 m, hB0 m], by linarith [hνStar_le_B m]⟩
        · simp only [add_zero]; exact ⟨hνStar0 m, by linarith [hνStar_le_B m, hB0 m]⟩
    -- If all M+1 martingale averages are ≤ rad, then BOTH risk and all M shortfalls satisfy C_reg
    have hgood_imp : ∀ X_seq : Fin T → X,
        (∀ a : Fin (M + 1), (1 / (T : ℝ)) * adaptedSum (martStep (νTest a)) T X_seq ≤ rad) →
        kernelRisk ℓ mode P_X f_hat (π_bar X_seq) ≤ optRand ℓ mode P_X f_hat w α + C_reg ∧
        ∀ j : Fin M, B j * max 0 (kernelShortfall ℓ P_X f_hat w α (π_bar X_seq) j) ≤ C_reg := by
      intro X_seq hall
      have hC_eq : 2 * S_B / Real.sqrt (T : ℝ) + rad = C_reg := by dsimp only [C_reg, rad]; ring
      constructor
      · have h0 := hlag_det (νTest 0) (hνTest_b 0) X_seq
        have hm0 := hall 0
        simp only [νTest, Fin.cons_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
          add_zero] at h0 hm0 ⊢
        linarith
      · intro j
        have hj := hlag_det (νTest j.succ) (hνTest_b j.succ) X_seq
        have hmj := hall j.succ
        have hπ_bar : IsAnchorKernel (π_bar X_seq) :=
          isAnchorKernel_inducedKernel _ (isProbDist_uniformFin hT)
        have hweak_j := dualObj_le_lagrangian ℓ mode hPX f_hat w α νStar hπ_bar
        rw [hνStar_opt] at hweak_j
        have hsplit : ∑ m : Fin M,
          νTest j.succ m * kernelShortfall ℓ P_X f_hat w α (π_bar X_seq) m =
            (∑ m : Fin M, νStar m * kernelShortfall ℓ P_X f_hat w α (π_bar X_seq) m) +
            B j * kernelShortfall ℓ P_X f_hat w α (π_bar X_seq) j := by
          simp only [νTest, Fin.cons_succ]
          simp_rw [add_mul, Finset.sum_add_distrib]
          congr 1
          simp
        rw [hsplit] at hj
        have hBj_le : B j * kernelShortfall ℓ P_X f_hat w α (π_bar X_seq) j ≤ C_reg := by linarith
        have hC_nn : 0 ≤ C_reg := by
          dsimp only [C_reg]
          have : 0 ≤ Real.sqrt (((M : ℝ) + 1) / δ₁) := Real.sqrt_nonneg _
          have : 0 ≤ 2 * S_B / Real.sqrt (T : ℝ) := div_nonneg (by linarith) (le_of_lt hsqT)
          nlinarith
        by_cases hpos : 0 ≤ kernelShortfall ℓ P_X f_hat w α (π_bar X_seq) j
        · rw [max_eq_right hpos]; exact hBj_le
        · rw [max_eq_left (le_of_not_ge hpos), mul_zero]; exact hC_nn
    by_cases hSB_eq0 : S_B = 0
    -- S_B = 0 implies B = 0, so martStep = 0 everywhere, C_reg = 0, probability of failure is 0 ≤
    -- δ₁
    · have hzero_all : ∀ (a : Fin (M + 1)) (X_seq : Fin T → X),
          adaptedSum (martStep (νTest a)) T X_seq = 0 := by
        intro a X_seq
        unfold adaptedSum martStep
        refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun m _ => ?_
        have hBm : B m = 0 := by
          have := Finset.single_le_sum (fun j _ => hB0 j) (Finset.mem_univ m)
          linarith [hB0 m]
        have h1 := hνTest_b a m
        have h2 :=
          ogdDualIterate_bounds ℓ mode f_hat w α hB0 T t.val
          (takePrefix X_seq t.val (le_of_lt t.isLt)) m
        have hdiff0 : νTest a m -
          ogdDualIterate ℓ mode f_hat w α B T t.val (takePrefix X_seq t.val (le_of_lt t.isLt)) m =
          0 := by
          linarith
        rw [hdiff0, zero_mul]
      have hsum0 : ∑ X_seq : Fin T → X, prodDist T P_X X_seq *
          (if ¬ (kernelRisk ℓ mode P_X f_hat (π_bar X_seq) ≤ optRand ℓ mode P_X f_hat w α + C_reg ∧
                 ∀ j : Fin M, B j * max 0 (kernelShortfall ℓ P_X f_hat w α (π_bar X_seq) j) ≤ C_reg)
           then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun X_seq _ => ?_
        have hok := hgood_imp X_seq (fun a => by
          rw [hzero_all a X_seq, mul_zero]; dsimp only [rad]; rw [hSB_eq0]; simp)
        rw [ite_eq_right (not_not.mpr hok), mul_zero]
      rw [hsum0]; exact le_of_lt hδ₁
    · have hSB_pos : 0 < S_B := lt_of_le_of_ne hSB0 (Ne.symm hSB_eq0)
      have hrad_pos : 0 < rad := by
        dsimp only [rad]
        have h1 : 0 < 2 * S_B / Real.sqrt (T : ℝ) := by positivity
        have h2 : 0 < Real.sqrt (((M : ℝ) + 1) / δ₁) := Real.sqrt_pos.mpr (by positivity)
        exact mul_pos h1 h2
      -- Union bound over a : Fin (M + 1)
      have hunion : ∀ X_seq : Fin T → X,
          (if ¬ (kernelRisk ℓ mode P_X f_hat (π_bar X_seq) ≤ optRand ℓ mode P_X f_hat w α + C_reg ∧
                 ∀ j : Fin M, B j * max 0 (kernelShortfall ℓ P_X f_hat w α (π_bar X_seq) j) ≤ C_reg)
           then (1 : ℝ) else 0) ≤
          ∑ a : Fin (M + 1), if rad < (1 / (T : ℝ)) * adaptedSum (martStep (νTest a)) T X_seq
            then (1 : ℝ) else 0 := by
        intro X_seq
        by_cases hok : kernelRisk ℓ mode P_X f_hat (π_bar X_seq) ≤
          optRand ℓ mode P_X f_hat w α + C_reg ∧
            ∀ j : Fin M, B j * max 0 (kernelShortfall ℓ P_X f_hat w α (π_bar X_seq) j) ≤ C_reg
        · rw [ite_eq_right (not_not.mpr hok)]
          exact Finset.sum_nonneg fun a _ => by split_ifs <;> linarith
        · rw [ite_eq_left hok]
          have hex : ∃ a : Fin (M + 1),
            rad < (1 / (T : ℝ)) * adaptedSum (martStep (νTest a)) T X_seq := by
            by_contra hall
            push Not at hall
            exact hok (hgood_imp X_seq hall)
          obtain ⟨a₀, ha₀⟩ := hex
          calc
            (1 : ℝ) =
              if rad <
              (1 / (T : ℝ)) * adaptedSum (martStep (νTest a₀)) T X_seq then (1 : ℝ) else 0 :=
              (ite_eq_left ha₀).symm
            _ ≤ ∑ a : Fin (M + 1), if rad < (1 / (T : ℝ)) * adaptedSum (martStep (νTest a)) T X_seq
                then (1 : ℝ) else 0 :=
              Finset.single_le_sum
                (f := fun a : Fin (M + 1) =>
                  if rad < (1 / (T : ℝ)) * adaptedSum (martStep (νTest a)) T X_seq
                  then (1 : ℝ) else 0)
                (fun a _ => by split_ifs <;> linarith) (Finset.mem_univ a₀)
      have hcoord : ∀ a : Fin (M + 1),
          ∑ X_seq : Fin T → X, prodDist T P_X X_seq *
            (if rad < (1 / (T : ℝ)) * adaptedSum (martStep (νTest a)) T X_seq then (1 : ℝ) else 0) ≤
          δ₁ / ((M : ℝ) + 1) := by
        intro a
        have hsq := (hmart_props (νTest a) (hνTest_b a)).2
        have hmarkov := finite_markov_lt (isProbDist_prodDist T hPX)
          (f := fun X_seq => ((1 / (T : ℝ)) * adaptedSum (martStep (νTest a)) T X_seq) ^ 2)
          (fun _ => sq_nonneg _) (sq_pos_of_pos hrad_pos)
        have hdom : ∀ X_seq : Fin T → X,
            (if rad < (1 / (T : ℝ)) * adaptedSum (martStep (νTest a)) T X_seq then (1 : ℝ) else 0) ≤
            (if rad ^ 2 <
              ((1 / (T : ℝ)) * adaptedSum (martStep (νTest a)) T X_seq) ^ 2 then (1 : ℝ) else 0) :=
              by
          intro X_seq
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; apply h2; nlinarith
          · exact zero_le_one
          · exact le_rfl
        have hEsq : ∑ X_seq : Fin T → X, prodDist T P_X X_seq *
            ((1 / (T : ℝ)) * adaptedSum (martStep (νTest a)) T X_seq) ^ 2 ≤
            (2 * S_B) ^ 2 / (T : ℝ) := by
          have hfac : ∑ X_seq : Fin T → X, prodDist T P_X X_seq *
              ((1 / (T : ℝ)) * adaptedSum (martStep (νTest a)) T X_seq) ^ 2 =
              (1 / (T : ℝ) ^ 2) * ∑ X_seq : Fin T → X, prodDist T P_X X_seq *
                (adaptedSum (martStep (νTest a)) T X_seq) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun X_seq _ => by ring
          rw [hfac]
          calc
            (1 / (T : ℝ) ^ 2) * ∑ X_seq : Fin T → X, prodDist T P_X X_seq *
                (adaptedSum (martStep (νTest a)) T X_seq) ^ 2
              ≤ (1 / (T : ℝ) ^ 2) * ((T : ℝ) * (2 * S_B) ^ 2) :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = (2 * S_B) ^ 2 / (T : ℝ) := by
                have hT0 : (T : ℝ) ≠ 0 := ne_of_gt hTpos
                field_simp
        have hrad_sq : rad ^ 2 = ((2 * S_B) ^ 2 / (T : ℝ)) * (((M : ℝ) + 1) / δ₁) := by
          dsimp only [rad]
          rw [mul_pow, div_pow, Real.sq_sqrt (le_of_lt hTpos), Real.sq_sqrt (by positivity)]
        calc
          ∑ X_seq : Fin T → X, prodDist T P_X X_seq *
              (if rad < (1 / (T : ℝ)) * adaptedSum (martStep (νTest a)) T X_seq then (1 : ℝ) else 0)
            ≤ ∑ X_seq : Fin T → X, prodDist T P_X X_seq *
                (if rad ^ 2 <
                  ((1 / (T : ℝ)) *
                  adaptedSum (martStep (νTest a)) T X_seq) ^ 2 then (1 : ℝ) else 0) :=
              Finset.sum_le_sum fun X_seq _ =>
                mul_le_mul_of_nonneg_left (hdom X_seq) (prodDist_nonneg hPX X_seq)
          _ ≤ (∑ X_seq : Fin T → X, prodDist T P_X X_seq *
                ((1 / (T : ℝ)) * adaptedSum (martStep (νTest a)) T X_seq) ^ 2) / rad ^ 2 := hmarkov
          _ ≤ ((2 * S_B) ^ 2 / (T : ℝ)) / rad ^ 2 := div_le_div_of_nonneg_right hEsq (sq_nonneg rad)
          _ = δ₁ / ((M : ℝ) + 1) := by
              rw [hrad_sq]
              have hT0 : (T : ℝ) ≠ 0 := ne_of_gt hTpos
              have hSB0' : S_B ≠ 0 := ne_of_gt hSB_pos
              have hδ0 : δ₁ ≠ 0 := ne_of_gt hδ₁
              have hM0 : (M : ℝ) + 1 ≠ 0 := by positivity
              field_simp
      calc
        ∑ X_seq : Fin T → X, prodDist T P_X X_seq *
            (if ¬ (kernelRisk ℓ mode P_X f_hat (π_bar X_seq) ≤
              optRand ℓ mode P_X f_hat w α + C_reg ∧
                   ∀ j : Fin M,
                     B j * max 0 (kernelShortfall ℓ P_X f_hat w α (π_bar X_seq) j) ≤ C_reg)
             then (1 : ℝ) else 0)
          ≤ ∑ X_seq : Fin T → X, prodDist T P_X X_seq *
              ∑ a : Fin (M + 1), if rad < (1 / (T : ℝ)) * adaptedSum (martStep (νTest a)) T X_seq
                then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun X_seq _ =>
              mul_le_mul_of_nonneg_left (hunion X_seq) (prodDist_nonneg hPX X_seq)
        _ = ∑ a : Fin (M + 1), ∑ X_seq : Fin T → X, prodDist T P_X X_seq *
              (if rad <
                (1 / (T : ℝ)) * adaptedSum (martStep (νTest a)) T X_seq then (1 : ℝ) else 0) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        _ ≤ ∑ _ : Fin (M + 1), δ₁ / ((M : ℝ) + 1) := Finset.sum_le_sum fun a _ => hcoord a
        _ = δ₁ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            have hM0 : (M : ℝ) + 1 ≠ 0 := by positivity
            field_simp

/-! ## Section 5: Main Theorem B (`OPD-Mix-ROCP`) & Companion `LP-cal` Theorems (Lemma 7A–7B) -/

/-- Explicit canonical anchor cardinality certificate: `|K| = |A| · |Y|` (polynomial search space,
avoiding the exponential `2^{|Y|} - 1` subset enumeration). -/
theorem canonical_anchor_card {Y A : Type*} [Fintype Y] [Fintype A] :
    Fintype.card (Anchor A Y) = Fintype.card A * Fintype.card Y :=
  Fintype.card_prod A Y

open Classical in
/-- Indicator weight encoding covariate group membership `1_{x ∈ g}` for `g : Set X`. -/
noncomputable def groupWeight {X Y : Type*} (g : Set X) : X → Y → ℝ :=
  fun x _ => if x ∈ g then 1 else 0

open Classical in
/-- Indicator weight encoding label subset membership `1_{y ∈ h}` for `h : Set Y`. -/
noncomputable def labelWeight {X Y : Type*} (h : Set Y) : X → Y → ℝ :=
  fun _ y => if y ∈ h then 1 else 0

/-- Joint unified weight family combining `K` covariate groups `G` and `J` label subsets `H`
into `M = K + J` weights in `[0, 1]`. -/
noncomputable def groupLabelWeights {X Y : Type*} {K J : ℕ}
    (G : Fin K → Set X) (H : Fin J → Set Y) : Fin (K + J) → X → Y → ℝ :=
  Fin.append (fun k => groupWeight (G k)) (fun j => labelWeight (H j))

lemma groupLabelWeights_bounds {X Y : Type*} {K J : ℕ}
    (G : Fin K → Set X) (H : Fin J → Set Y) (m : Fin (K + J)) (x : X) (y : Y) :
    0 ≤ groupLabelWeights G H m x y ∧ groupLabelWeights G H m x y ≤ 1 := by
  unfold groupLabelWeights
  refine Fin.addCases (fun k => ?_) (fun j => ?_) m
  · simp only [Fin.append_left, groupWeight]; split_ifs <;> norm_num
  · simp only [Fin.append_right, labelWeight]; split_ifs <;> norm_num

open Classical in
/-- **Corollary (Explicit Group-Conditional and Label-Conditional Coverage Guarantees):**
For ANY family of (possibly overlapping) covariate groups `G : Fin K → Set X` with targets `α_G`
and label subsets `H : Fin J → Set Y` with targets `α_H`, Weighted `Mix-ROCP` (raw or
sublevel-closed)
achieves exact finite-sample distribution-free coverage:
`Pr(Y ∈ C(X) | X ∈ g_k) ≥ 1 - α_G(k)` for every `k` with `Pr(X ∈ g_k) > 0`, AND
`Pr(Y ∈ C(X) | Y ∈ h_j) ≥ 1 - α_H(j)` for every `j` with `Pr(Y ∈ h_j) > 0`. -/
theorem opdMixROCP_group_label_conditional_coverage {X Y A U V : Type*}
    [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n K J : ℕ}
    (ℓ : A → Y → ℝ)
    (G : Fin K → Set X) (H : Fin J → Set Y)
    {α_G : Fin K → ℝ} (hαG : ∀ k, 0 ≤ α_G k ∧ α_G k ≤ 1)
    {α_H : Fin J → ℝ} (hαH : ∀ j, 0 ≤ α_H j ∧ α_H j ≤ 1)
    (κ : X → U → Anchor A Y) {valV : V → ℝ} (hV : ∀ v, 0 ≤ valV v ∧ valV v ≤ 1)
    {μ : (Fin (n + 1) → (X × Y) × (U × V)) → ℝ} (hμ : IsExchangeable μ)
    (useSublevel : Bool) :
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
      0 < pH → 1 - α_H j ≤ pHC / pH) := by
  dsimp only
  set w := groupLabelWeights G H
  set α := Fin.append α_G α_H
  have hw0 : ∀ m x y, 0 ≤ w m x y := fun m x y => (groupLabelWeights_bounds G H m x y).1
  have hα : ∀ m, 0 ≤ α m ∧ α m ≤ 1 := fun m =>
    Fin.addCases (fun k => by simp [α, hαG k]) (fun j => by simp [α, hαH j]) m
  constructor
  · intro k hpG
    rw [le_div_iff₀ hpG]
    have hcov := mixROCP_exact_coverage ℓ hw0 hα κ hV hμ (Fin.castAdd J k)
    have hw_eq : ∀ x y, w (Fin.castAdd J k) x y = if x ∈ G k then (1 : ℝ) else 0 := fun x y => by
      simp [w, groupLabelWeights, groupWeight]
    have hα_eq : α (Fin.castAdd J k) = α_G k := by simp [α]
    rw [hα_eq] at hcov
    simp_rw [hw_eq] at hcov
    cases useSublevel
    · exact hcov.1
    · exact le_trans hcov.1 hcov.2
  · intro j hpH
    rw [le_div_iff₀ hpH]
    have hcov := mixROCP_exact_coverage ℓ hw0 hα κ hV hμ (Fin.natAdd K j)
    have hw_eq : ∀ x y, w (Fin.natAdd K j) x y = if y ∈ H j then (1 : ℝ) else 0 := fun x y => by
      simp [w, groupLabelWeights, labelWeight]
    have hα_eq : α (Fin.natAdd K j) = α_H j := by simp [α]
    rw [hα_eq] at hcov
    simp_rw [hw_eq] at hcov
    cases useSublevel
    · exact hcov.1
    · exact le_trans hcov.1 hcov.2

open Classical in
/-- **Main Theorem B (`OPD-Mix-ROCP`): End-to-End Exact Coverage + Non-Asymptotic Parametric
`O(m^{-1/2} + n^{-1/2} + ε_est)` Excess-Risk Guarantee with Zero Padding Hyperparameter.**
Given arbitrary nonnegative bounded weights `w : Fin M → X → Y → [0, 1]` (unifying arbitrary
overlapping covariate groups `G`, label subsets `H`, joint cells `g × h`, and localization kernels),
heterogeneous targets `α_m ∈ (0, 1)`, fixed estimator `f_hat` with mean TV error `ε_est`,
pilot size `m₀ > 0`, OGD horizon `T > 0`, calibration size `n > 0`, and grid resolution `L > 0`:
1. **(Exact Finite-Sample Coverage)** Holds simultaneously for all `m ∈ Fin M` under ANY
exchangeable
   calibration+test law for BOTH `C_Mix` and sublevel-closed `C_tilde_Mix`;
2. **(Exact Sublevel Output)** `C_tilde_Mix` is always an exact nonempty loss sublevel set;
3. **(Non-Asymptotic Parametric Excess Risk)** On the joint training+calibration event
   `(X_pil, X_seq, D_cal)` of probability `≥ 1 - (δ₀ + δ₁ + δ₂)` (where `δ₀ = (4/m₀) ∑_m
   1/μ_hat_m`),
   for BOTH risk criteria `r_loc` and `r_fix`, and BOTH `C ∈ {C_Mix, C_tilde_Mix}`, the conditional
   test-time decision risk excess over the unrestricted all-subset optimum `OPT_all_subsets(α)`
   satisfies
   an explicit `O(ε_est + T^{-1/2} + n^{-1/2} + L^{-1})` non-asymptotic bound with zero `|X|`
   dependence
   and zero padding hyperparameter! -/
theorem opdMixROCP_main {X Y A : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    [Fintype A] [Nonempty A] {M m₀ T n L : ℕ}
    (hM : 0 < M) (hm₀ : 0 < m₀) (hT : 0 < T) (hn : 0 < n) (hL : 0 < L)
    (ℓ : A → Y → ℝ) (hℓ : ∀ a y, 0 ≤ ℓ a y) (mode : RiskMode X)
    {P_X : X → ℝ} (hPX : IsProbDist P_X)
    {P_cond f_hat : X → Y → ℝ}
    (hPcond : ∀ x, IsProbDist (P_cond x)) (hfhat : ∀ x, IsProbDist (f_hat x))
    {w : Fin M → X → Y → ℝ} (hw : ∀ m x y, 0 ≤ w m x y ∧ w m x y ≤ 1)
    {α : Fin M → ℝ} (hα : ∀ m, 0 < α m ∧ α m < 1)
    (hμ : ∀ m : Fin M, 0 < weightMass P_X P_cond w m)
    (hμhat : ∀ m : Fin M, 0 < weightMass P_X f_hat w m)
    (hm₀_big : ∀ m : Fin M, 2 / (m₀ : ℝ) ≤ weightMass P_X f_hat w m)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (useSublevel : Bool) :
    let hMne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
    let ε := meanTVErr P_X f_hat P_cond
    let δ₀ := (4 / (m₀ : ℝ)) * ∑ m : Fin M, 1 / weightMass P_X f_hat w m
    let S_inv := ∑ m : Fin M, 1 / (α m * weightMass P_X f_hat w m)
    let C_reg_hi := (8 * Mmin ℓ * S_inv / Real.sqrt (T : ℝ)) * (1 + Real.sqrt (((M : ℝ) + 1) / δ₁))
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
    -- Full data-driven OPD-Mix-ROCP predictor given (X_pil, X_seq, D_cal)
    let B_of : (Fin m₀ → X) → Fin M → ℝ := pilotBoxRadius ℓ f_hat w α
    let κ_of : (Fin m₀ → X) → (Fin T → X) → X → Fin T → Anchor A Y :=
      fun X_pil X_seq => ogdAnchorMap ℓ mode f_hat w α (B_of X_pil) X_seq
    let C_of : (Fin m₀ → X) → (Fin T → X) → (Fin n → (X × Y) × (Fin T × Fin L)) →
        X → Fin T → Fin L → Finset Y :=
      fun X_pil X_seq D_cal =>
        if useSublevel then mixROCPSublevelSet ℓ w α (κ_of X_pil X_seq) (gridVal L) D_cal
        else mixROCPSet ℓ w α (κ_of X_pil X_seq) (gridVal L) D_cal
    -- Conditional test-time risk given (X_pil, X_seq, D_cal)
    let testRisk : (Fin m₀ → X) → (Fin T → X) → (Fin n → (X × Y) × (Fin T × Fin L)) → ℝ :=
      fun X_pil X_seq D_cal =>
        ∑ x : X, P_X x * ∑ u : Fin T, uniformFin T u *
          ((1 / (L : ℝ)) * ∑ v : Fin L, setRisk ℓ mode (P_cond x) x (C_of X_pil X_seq D_cal x u v))
    -- (A) Exact finite-sample coverage for ANY trained (X_pil, X_seq) & ANY exchangeable law
    (∀ (X_pil : Fin m₀ → X) (X_seq : Fin T → X)
      (μ : (Fin (n + 1) → (X × Y) × (Fin T × Fin L)) → ℝ), IsExchangeable μ → ∀ m : Fin M,
      (1 - α m) * (∑ D, μ D * w m (D (Fin.last n)).1.1 (D (Fin.last n)).1.2) ≤
        ∑ D, μ D * (w m (D (Fin.last n)).1.1 (D (Fin.last n)).1.2 *
          (if (D (Fin.last n)).1.2 ∈ C_of X_pil X_seq (Fin.init D)
              (D (Fin.last n)).1.1 (D (Fin.last n)).2.1 (D (Fin.last n)).2.2 then 1 else 0))) ∧
    -- (B) High-probability parametric excess-risk bound over joint (X_pil, X_seq, D_cal)
    (∑ X_pil : Fin m₀ → X, prodDist m₀ P_X X_pil *
      ∑ X_seq : Fin T → X, prodDist T P_X X_seq *
      ∑ D_cal : Fin n → (X × Y) × (Fin T × Fin L),
        prodDist n (calSampleDist (L := L) P_X P_cond (uniformFin T)) D_cal *
        (if ¬ (testRisk X_pil X_seq D_cal ≤ optRandAllSubsets ℓ mode P_X P_cond w α +
              err_TV + err_OGD + err_cal) then (1 : ℝ) else 0) ≤
      δ₀ + δ₁ + δ₂) := by
  dsimp only
  have hMne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  set ε := meanTVErr P_X f_hat P_cond
  set δ₀ := (4 / (m₀ : ℝ)) * ∑ m : Fin M, 1 / weightMass P_X f_hat w m
  set S_inv := ∑ m : Fin M, 1 / (α m * weightMass P_X f_hat w m)
  set C_reg_hi := (8 * Mmin ℓ * S_inv / Real.sqrt (T : ℝ)) * (1 + Real.sqrt (((M : ℝ) + 1) / δ₁))
  set r_hat_mu :=
    Finset.univ.sup' hMne fun m : Fin M => weightMass P_X f_hat w m / weightMass P_X P_cond w m
  set err_TV := 2 * riskLip ℓ mode * ε +
    Mmin ℓ * Finset.univ.sup' hMne (fun m : Fin M => ε / (α m * weightMass P_X f_hat w m)) +
    Mmin ℓ * Finset.univ.sup' hMne (fun m : Fin M => ε / (α m * weightMass P_X P_cond w m))
  set err_OGD := (1 + r_hat_mu) * C_reg_hi
  set t_cal :=
    Real.sqrt ((1 / (δ₂ * (n : ℝ))) * ∑ m : Fin M, 1 / ((α m) ^ 2 * weightMass P_X P_cond w m))
  set err_cal := Mmin ℓ * ((1 / (L : ℝ)) +
    Finset.univ.sup' hMne (fun m : Fin M =>
      (1 - α m) / (α m * weightMass P_X P_cond w m * (n : ℝ))) + t_cal)
  set B_of : (Fin m₀ → X) → Fin M → ℝ := pilotBoxRadius ℓ f_hat w α
  set κ_of : (Fin m₀ → X) → (Fin T → X) → X → Fin T → Anchor A Y :=
    fun X_pil X_seq => ogdAnchorMap ℓ mode f_hat w α (B_of X_pil) X_seq
  set C_of : (Fin m₀ → X) → (Fin T → X) → (Fin n → (X × Y) × (Fin T × Fin L)) →
      X → Fin T → Fin L → Finset Y :=
    fun X_pil X_seq D_cal =>
      if useSublevel then mixROCPSublevelSet ℓ w α (κ_of X_pil X_seq) (gridVal L) D_cal
      else mixROCPSet ℓ w α (κ_of X_pil X_seq) (gridVal L) D_cal
  set testRisk : (Fin m₀ → X) → (Fin T → X) → (Fin n → (X × Y) × (Fin T × Fin L)) → ℝ :=
    fun X_pil X_seq D_cal =>
      ∑ x : X, P_X x * ∑ u : Fin T, uniformFin T u *
        ((1 / (L : ℝ)) * ∑ v : Fin L, setRisk ℓ mode (P_cond x) x (C_of X_pil X_seq D_cal x u v))
  have hw0 : ∀ m x y, 0 ≤ w m x y := fun m x y => (hw m x y).1
  have hα01 : ∀ m, 0 ≤ α m ∧ α m ≤ 1 := fun m => ⟨le_of_lt (hα m).1, le_of_lt (hα m).2⟩
  have hα_pos : ∀ m, 0 < α m := fun m => (hα m).1
  have hV := gridVal_bounds hL
  have hpU := isProbDist_uniformFin hT
  have hqcal := isProbDist_calSampleDist hL hPX hPcond hpU
  have hMmin0 : 0 ≤ Mmin ℓ := Mmin_nonneg ℓ hℓ
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqT : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hTpos
  constructor
  · -- Part (A): Exact finite-sample coverage for any (X_pil, X_seq) & any exchangeable μ
    intro X_pil X_seq μ hμex m
    have hcov := mixROCP_exact_coverage ℓ hw0 hα01 (κ_of X_pil X_seq) hV hμex m
    cases useSublevel
    · simp only [Bool.false_eq_true, ite_false]
      exact hcov.1
    · simp only [ite_true]
      exact le_trans hcov.1 hcov.2
  · -- Part (B): Combine Lemma 6A + Lemma 6B + Lemma 6C + Lemma 5(3) + Lemma 5(4) + Lemma 2B
    rw [optRandAllSubsets_eq_optRand ℓ hℓ mode hPX hPcond hw0 (fun m => le_of_lt (hα m).1)]
    have hpil := pilot_box_concentration hm₀ ℓ hℓ hPX hfhat hw hα_pos hμhat
    have htv := tv_perturbation_transfer hM ℓ hℓ mode hPX hPcond hfhat hw hα hμhat
    -- Positive t_cal for Chebyshev tail
    have ht_cal_pos : 0 < t_cal := by
      dsimp only [t_cal]
      apply Real.sqrt_pos.mpr
      have hterm0 : 0 <
        1 / ((α (⟨0, hM⟩ : Fin M)) ^ 2 * weightMass P_X P_cond w (⟨0, hM⟩ : Fin M)) := by
        have h1 := (hα (⟨0, hM⟩ : Fin M)).1; have h2 := hμ (⟨0, hM⟩ : Fin M); positivity
      have hle : 1 / ((α (⟨0, hM⟩ : Fin M)) ^ 2 * weightMass P_X P_cond w (⟨0, hM⟩ : Fin M)) ≤
          ∑ m : Fin M, 1 / ((α m) ^ 2 * weightMass P_X P_cond w m) :=
        Finset.single_le_sum
          (f := fun m : Fin M => 1 / ((α m) ^ 2 * weightMass P_X P_cond w m))
          (fun m _ => by have h1 := (hα m).1; have h2 := hμ m; positivity)
          (Finset.mem_univ (⟨0, hM⟩ : Fin M))
      exact mul_pos (by positivity) (lt_of_lt_of_le hterm0 hle)
    -- Step 1: For fixed X_pil satisfying pilotGood and X_seq satisfying OGD event,
    -- show the calibration failure probability over D_cal is ≤ δ₂
    have hcal_step : ∀ (X_pil : Fin m₀ → X) (X_seq : Fin T → X),
        pilotGood P_X f_hat w X_pil →
        (let π := ogdKernel ℓ mode f_hat w α (B_of X_pil) X_seq
         let S_B := ∑ m : Fin M, B_of X_pil m
         let C_reg := (2 * S_B / Real.sqrt (T : ℝ)) * (1 + Real.sqrt (((M : ℝ) + 1) / δ₁))
         kernelRisk ℓ mode P_X f_hat π ≤ optRand ℓ mode P_X f_hat w α + C_reg ∧
         ∀ j : Fin M, B_of X_pil j * max 0 (kernelShortfall ℓ P_X f_hat w α π j) ≤ C_reg) →
        ∑ D_cal : Fin n → (X × Y) × (Fin T × Fin L),
          prodDist n (calSampleDist (L := L) P_X P_cond (uniformFin T)) D_cal *
          (if ¬ (testRisk X_pil X_seq D_cal ≤ optRand ℓ mode P_X P_cond w α +
                err_TV + err_OGD + err_cal) then (1 : ℝ) else 0) ≤ δ₂ := by
      intro X_pil X_seq hpg hOGD
      dsimp only at hOGD
      set π := ogdKernel ℓ mode f_hat w α (B_of X_pil) X_seq
      set S_B := ∑ m : Fin M, B_of X_pil m
      set C_reg := (2 * S_B / Real.sqrt (T : ℝ)) * (1 + Real.sqrt (((M : ℝ) + 1) / δ₁))
      have hπ : IsAnchorKernel π := isAnchorKernel_inducedKernel _ hpU
      have hB_bounds := hpil.2 X_pil hpg hm₀_big
      have hSB_le : S_B ≤ 4 * Mmin ℓ * S_inv := by
        unfold S_B S_inv
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m _ => ?_
        have h1 := (hB_bounds m).2
        have : 4 * Mmin ℓ * (1 / (α m * weightMass P_X f_hat w m)) =
            4 * Mmin ℓ / (α m * weightMass P_X f_hat w m) := by ring
        linarith
      have hCreg_le : C_reg ≤ C_reg_hi := by
        unfold C_reg C_reg_hi
        have hfac : 0 ≤ 1 + Real.sqrt (((M : ℝ) + 1) / δ₁) := by positivity
        have hnum : 2 * S_B / Real.sqrt (T : ℝ) ≤ 8 * Mmin ℓ * S_inv / Real.sqrt (T : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hsqT)
        exact mul_le_mul_of_nonneg_right hnum hfac
      -- Bound true risk R(π) - OPT_rand
      have hR_true : kernelRisk ℓ mode P_X P_cond π ≤
          optRand ℓ mode P_X P_cond w α + 2 * riskLip ℓ mode * ε +
          Mmin ℓ * Finset.univ.sup' hMne (fun m : Fin M => ε / (α m * weightMass P_X f_hat w m)) +
          C_reg_hi := by
        have h1 := (abs_sub_le_iff.mp (htv.2.1 π hπ).2).2
        have h2 := htv.2.2
        have h3 : Mmin ℓ *
          min 1 (Finset.univ.sup' hMne fun m : Fin M => ε / (α m * weightMass P_X f_hat w m)) ≤
            Mmin ℓ *
              Finset.univ.sup' hMne (fun m : Fin M => ε / (α m * weightMass P_X f_hat w m)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hMmin0
        linarith [hOGD.1]
      -- Bound M_min * c₀(π)
      set η_hi_fn : (Fin n → (X × Y) × (Fin T × Fin L)) → ℝ := fun D_cal =>
        mixEtaHi (fun m i => w m (D_cal i).1.1 (D_cal i).1.2)
          (fun i => mixScore ℓ (κ_of X_pil X_seq) (gridVal L)
            (D_cal i).1.1 (D_cal i).2.1 (D_cal i).2.2 (D_cal i).1.2) α
      set c₀ := (1 / (L : ℝ)) + Finset.univ.sup' hMne fun m : Fin M =>
        (max 0 (kernelShortfall ℓ P_X P_cond w α π m) + (1 - α m) / (n : ℝ)) /
          (α m * weightMass P_X P_cond w m)
      have hMmin_c0 : Mmin ℓ * (c₀ + t_cal) ≤
          Mmin ℓ * Finset.univ.sup' hMne (fun m : Fin M => ε / (α m * weightMass P_X P_cond w m)) +
          r_hat_mu * C_reg_hi + err_cal := by
        -- Show for each m, M_min * (δ_m + (1-α_m)/n) / (α_m μ_m) ≤ M_min * ε/(α_m μ_m) + r_hat_mu
        -- * C_reg_hi + M_min*(1-α_m)/(α_m μ_m n)
        have hsup_bound : Mmin ℓ * Finset.univ.sup' hMne (fun m : Fin M =>
            (max 0 (kernelShortfall ℓ P_X P_cond w α π m) + (1 - α m) / (n : ℝ)) /
              (α m * weightMass P_X P_cond w m)) ≤
            Mmin ℓ *
              Finset.univ.sup' hMne (fun m : Fin M => ε / (α m * weightMass P_X P_cond w m)) +
            r_hat_mu * C_reg_hi +
            Mmin ℓ *
              Finset.univ.sup' hMne (fun m : Fin M =>
              (1 - α m) / (α m * weightMass P_X P_cond w m * (n : ℝ))) := by
          obtain ⟨m₀_sup, _, hm₀_sup⟩ := Finset.exists_mem_eq_sup' hMne (fun m : Fin M =>
            (max 0 (kernelShortfall ℓ P_X P_cond w α π m) + (1 - α m) / (n : ℝ)) /
              (α m * weightMass P_X P_cond w m))
          rw [hm₀_sup]
          have hshort_tv : max 0 (kernelShortfall ℓ P_X P_cond w α π m₀_sup) ≤
              max 0 (kernelShortfall ℓ P_X f_hat w α π m₀_sup) + ε := by
            have hdiff := (abs_sub_le_iff.mp ((htv.2.1 π hπ).1 m₀_sup)).2
            have hε0 := meanTVErr_nonneg hPX f_hat P_cond
            exact max_le (by
              linarith [le_max_left (0 : ℝ) (kernelShortfall ℓ P_X f_hat w α π m₀_sup)])
              (by linarith [le_max_right (0 : ℝ) (kernelShortfall ℓ P_X f_hat w α π m₀_sup)])
          have hpos_m : 0 < α m₀_sup * weightMass P_X P_cond w m₀_sup :=
            mul_pos (hα m₀_sup).1 (hμ m₀_sup)
          have hOg_m : Mmin ℓ * max 0 (kernelShortfall ℓ P_X f_hat w α π m₀_sup) /
              (α m₀_sup * weightMass P_X P_cond w m₀_sup) ≤ r_hat_mu * C_reg_hi := by
            have h1 := hOGD.2 m₀_sup
            have h2 : Mmin ℓ / (α m₀_sup * weightMass P_X f_hat w m₀_sup) *
                max 0 (kernelShortfall ℓ P_X f_hat w α π m₀_sup) ≤ C_reg_hi := by
              have hnn : 0 ≤ max 0 (kernelShortfall ℓ P_X f_hat w α π m₀_sup) := le_max_left _ _
              have h3 := mul_le_mul_of_nonneg_right (hB_bounds m₀_sup).1 hnn
              linarith
            have hrat : weightMass P_X f_hat w m₀_sup / weightMass P_X P_cond w m₀_sup ≤ r_hat_mu :=
              Finset.le_sup' (fun m : Fin M => weightMass P_X f_hat w m / weightMass P_X P_cond w m)
                (Finset.mem_univ m₀_sup)
            have hrat_pos : 0 < weightMass P_X f_hat w m₀_sup / weightMass P_X P_cond w m₀_sup :=
              div_pos (hμhat m₀_sup) (hμ m₀_sup)
            have hC_nn : 0 ≤ C_reg_hi := by
              have hS0 : 0 ≤ S_inv := Finset.sum_nonneg fun m _ =>
                div_nonneg zero_le_one (mul_nonneg (le_of_lt (hα m).1) (le_of_lt (hμhat m)))
              unfold C_reg_hi; positivity
            have heq : Mmin ℓ * max 0 (kernelShortfall ℓ P_X f_hat w α π m₀_sup) /
                (α m₀_sup * weightMass P_X P_cond w m₀_sup) =
                (weightMass P_X f_hat w m₀_sup / weightMass P_X P_cond w m₀_sup) *
                (Mmin ℓ / (α m₀_sup * weightMass P_X f_hat w m₀_sup) *
                  max 0 (kernelShortfall ℓ P_X f_hat w α π m₀_sup)) := by
              have hα0 : α m₀_sup ≠ 0 := ne_of_gt (hα m₀_sup).1
              have hμ0 : weightMass P_X P_cond w m₀_sup ≠ 0 := ne_of_gt (hμ m₀_sup)
              have hμh0 : weightMass P_X f_hat w m₀_sup ≠ 0 := ne_of_gt (hμhat m₀_sup)
              field_simp
            rw [heq]
            calc
              (weightMass P_X f_hat w m₀_sup / weightMass P_X P_cond w m₀_sup) *
                (Mmin ℓ / (α m₀_sup * weightMass P_X f_hat w m₀_sup) *
                  max 0 (kernelShortfall ℓ P_X f_hat w α π m₀_sup))
                ≤ (weightMass P_X f_hat w m₀_sup / weightMass P_X P_cond w m₀_sup) * C_reg_hi :=
                  mul_le_mul_of_nonneg_left h2 (le_of_lt hrat_pos)
              _ ≤ r_hat_mu * C_reg_hi := mul_le_mul_of_nonneg_right hrat hC_nn
          have hε_le : Mmin ℓ * (ε / (α m₀_sup * weightMass P_X P_cond w m₀_sup)) ≤
              Mmin ℓ *
                Finset.univ.sup' hMne (fun m : Fin M => ε / (α m * weightMass P_X P_cond w m)) :=
            mul_le_mul_of_nonneg_left (Finset.le_sup' (fun m : Fin M =>
              ε / (α m * weightMass P_X P_cond w m))
              (Finset.mem_univ m₀_sup)) hMmin0
          have h1n_le : Mmin ℓ *
            ((1 - α m₀_sup) / (α m₀_sup * weightMass P_X P_cond w m₀_sup * (n : ℝ))) ≤
              Mmin ℓ *
                Finset.univ.sup' hMne (fun m : Fin M =>
                (1 - α m) / (α m * weightMass P_X P_cond w m * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (Finset.le_sup'
              (fun m : Fin M => (1 - α m) / (α m * weightMass P_X P_cond w m * (n : ℝ)))
              (Finset.mem_univ m₀_sup)) hMmin0
          have hsplit : Mmin ℓ *
            ((max 0 (kernelShortfall ℓ P_X P_cond w α π m₀_sup) + (1 - α m₀_sup) / (n : ℝ)) /
              (α m₀_sup * weightMass P_X P_cond w m₀_sup)) ≤
              Mmin ℓ *
                max 0 (kernelShortfall ℓ P_X f_hat w α π m₀_sup) /
                (α m₀_sup * weightMass P_X P_cond w m₀_sup) +
              Mmin ℓ * (ε / (α m₀_sup * weightMass P_X P_cond w m₀_sup)) +
              Mmin ℓ * ((1 - α m₀_sup) / (α m₀_sup * weightMass P_X P_cond w m₀_sup * (n : ℝ))) :=
                by
            have hnum_le : max 0 (kernelShortfall ℓ P_X P_cond w α π m₀_sup) +
              (1 - α m₀_sup) / (n : ℝ) ≤
                max 0 (kernelShortfall ℓ P_X f_hat w α π m₀_sup) + ε + (1 - α m₀_sup) / (n : ℝ) :=
                  by linarith
            have hdiv := div_le_div_of_nonneg_right hnum_le (le_of_lt hpos_m)
            have hmul := mul_le_mul_of_nonneg_left hdiv hMmin0
            have heq_r : Mmin ℓ *
              ((max 0 (kernelShortfall ℓ P_X f_hat w α π m₀_sup) + ε + (1 - α m₀_sup) / (n : ℝ)) /
                (α m₀_sup * weightMass P_X P_cond w m₀_sup)) =
                Mmin ℓ *
                  max 0 (kernelShortfall ℓ P_X f_hat w α π m₀_sup) /
                  (α m₀_sup * weightMass P_X P_cond w m₀_sup) +
                Mmin ℓ * (ε / (α m₀_sup * weightMass P_X P_cond w m₀_sup)) +
                Mmin ℓ *
                  ((1 - α m₀_sup) / (α m₀_sup * weightMass P_X P_cond w m₀_sup * (n : ℝ))) := by
              have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
              have hp0 : α m₀_sup * weightMass P_X P_cond w m₀_sup ≠ 0 := ne_of_gt hpos_m
              field_simp
            linarith
          linarith
        dsimp only [c₀, err_cal]
        linarith
      -- Now connect testRisk ≤ R(π) + M_min * η_hi via Lemma 5(3c) and apply Lemma 5(4) tail!
      have hdom : ∀ D_cal : Fin n → (X × Y) × (Fin T × Fin L),
          (if ¬ (testRisk X_pil X_seq D_cal ≤ optRand ℓ mode P_X P_cond w α +
                err_TV + err_OGD + err_cal) then (1 : ℝ) else 0) ≤
          (if c₀ + t_cal < η_hi_fn D_cal then (1 : ℝ) else 0) := by
        intro D_cal
        by_cases hbad : ¬ (testRisk X_pil X_seq D_cal ≤ optRand ℓ mode P_X P_cond w α +
              err_TV + err_OGD + err_cal)
        · rw [ite_eq_left hbad]
          have hgt : c₀ + t_cal < η_hi_fn D_cal := by
            by_contra hle
            apply hbad
            have hη_le : η_hi_fn D_cal ≤ c₀ + t_cal := not_lt.mp hle
            have hrisk_dec := mixROCP_cond_risk_bound hL ℓ hℓ mode hPX hPcond hw hα01
              (κ_of X_pil X_seq) hpU D_cal useSublevel
            have hR_le : testRisk X_pil X_seq D_cal ≤
              kernelRisk ℓ mode P_X P_cond π + η_hi_fn D_cal * Mmin ℓ :=
              le_trans hrisk_dec.1 hrisk_dec.2
            have hηM : η_hi_fn D_cal * Mmin ℓ ≤ Mmin ℓ * (c₀ + t_cal) := by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_left hη_le hMmin0
            dsimp only [err_TV, err_OGD] at *
            linarith
          rw [ite_eq_left hgt]
        · rw [ite_eq_right hbad]
          split_ifs <;> linarith
      have htail :=
        (mixEtaHi_concentration hn hM hL ℓ hPX hPcond hw hα hμ (κ_of X_pil X_seq) hpU).1 t_cal
        ht_cal_pos
      have hC_div : ((1 / (n : ℝ)) * ∑ m : Fin M, 1 / ((α m) ^ 2 * weightMass P_X P_cond w m)) /
        t_cal ^ 2 = δ₂ := by
        have ht_sq : t_cal ^ 2 = (1 / (δ₂ * (n : ℝ))) * ∑ m : Fin M,
          1 / ((α m) ^ 2 * weightMass P_X P_cond w m) := by
          dsimp only [t_cal]
          refine Real.sq_sqrt ?_
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => by
            have h1 := (hα m).1; have h2 := hμ m; positivity)
        rw [ht_sq]
        have hsum_pos : 0 < ∑ m : Fin M, 1 / ((α m) ^ 2 * weightMass P_X P_cond w m) := by
          have hterm0 : 0 <
            1 / ((α (⟨0, hM⟩ : Fin M)) ^ 2 * weightMass P_X P_cond w (⟨0, hM⟩ : Fin M)) := by
            have h1 := (hα (⟨0, hM⟩ : Fin M)).1; have h2 := hμ (⟨0, hM⟩ : Fin M); positivity
          exact lt_of_lt_of_le hterm0 (Finset.single_le_sum
            (f := fun m : Fin M => 1 / ((α m) ^ 2 * weightMass P_X P_cond w m))
            (fun m _ => by have h1 := (hα m).1; have h2 := hμ m; positivity)
            (Finset.mem_univ (⟨0, hM⟩ : Fin M)))
        have hsum0 : (∑ m : Fin M, 1 / ((α m) ^ 2 * weightMass P_X P_cond w m)) ≠ 0 :=
          ne_of_gt hsum_pos
        have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
        have hδ0' : δ₂ ≠ 0 := ne_of_gt hδ₂
        field_simp
      calc
        ∑ D_cal : Fin n → (X × Y) × (Fin T × Fin L),
            prodDist n (calSampleDist (L := L) P_X P_cond (uniformFin T)) D_cal *
            (if ¬ (testRisk X_pil X_seq D_cal ≤ optRand ℓ mode P_X P_cond w α +
                  err_TV + err_OGD + err_cal) then (1 : ℝ) else 0)
          ≤ ∑ D_cal : Fin n → (X × Y) × (Fin T × Fin L),
              prodDist n (calSampleDist (L := L) P_X P_cond (uniformFin T)) D_cal *
              (if c₀ + t_cal < η_hi_fn D_cal then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun D_cal _ =>
              mul_le_mul_of_nonneg_left (hdom D_cal) (prodDist_nonneg hqcal D_cal)
        _ ≤ ((1 / (n : ℝ)) * ∑ m : Fin M, 1 / ((α m) ^ 2 * weightMass P_X P_cond w m)) /
          t_cal ^ 2 := htail
        _ = δ₂ := hC_div
    -- Step 2: Integrate over X_seq (using Lemma 6B on pilotGood) and then over X_pil (using Lemma
    -- 6A)
    have hXseq_step : ∀ X_pil : Fin m₀ → X,
        ∑ X_seq : Fin T → X, prodDist T P_X X_seq *
          ∑ D_cal : Fin n → (X × Y) × (Fin T × Fin L),
            prodDist n (calSampleDist (L := L) P_X P_cond (uniformFin T)) D_cal *
            (if ¬ (testRisk X_pil X_seq D_cal ≤ optRand ℓ mode P_X P_cond w α +
                  err_TV + err_OGD + err_cal) then (1 : ℝ) else 0) ≤
        (if ¬ pilotGood P_X f_hat w X_pil then (1 : ℝ) else 0) + δ₁ + δ₂ := by
      intro X_pil
      by_cases hpg : pilotGood P_X f_hat w X_pil
      · rw [ite_eq_right (not_not.mpr hpg), zero_add]
        have hOGD_tail := (ogd_regret_and_shortfall hT ℓ hℓ mode hPX hfhat hw hα hμhat
          (fun m => (hpil.2 X_pil hpg hm₀_big m).1)).2 δ₁ hδ₁
        set S_B := ∑ m : Fin M, B_of X_pil m
        set C_reg := (2 * S_B / Real.sqrt (T : ℝ)) * (1 + Real.sqrt (((M : ℝ) + 1) / δ₁))
        have hinner_le : ∀ X_seq : Fin T → X,
            ∑ D_cal : Fin n → (X × Y) × (Fin T × Fin L),
              prodDist n (calSampleDist (L := L) P_X P_cond (uniformFin T)) D_cal *
              (if ¬ (testRisk X_pil X_seq D_cal ≤ optRand ℓ mode P_X P_cond w α +
                    err_TV + err_OGD + err_cal) then (1 : ℝ) else 0) ≤
            (if ¬ (kernelRisk ℓ mode P_X f_hat (ogdKernel ℓ mode f_hat w α (B_of X_pil) X_seq) ≤
                    optRand ℓ mode P_X f_hat w α + C_reg ∧
                  ∀ j : Fin M, B_of X_pil j * max 0 (kernelShortfall ℓ P_X f_hat w α
                    (ogdKernel ℓ mode f_hat w α (B_of X_pil) X_seq) j) ≤ C_reg)
             then (1 : ℝ) else 0) + δ₂ := by
          intro X_seq
          by_cases hgood_seq :
            kernelRisk ℓ mode P_X f_hat (ogdKernel ℓ mode f_hat w α (B_of X_pil) X_seq) ≤
                optRand ℓ mode P_X f_hat w α + C_reg ∧
              ∀ j : Fin M, B_of X_pil j * max 0 (kernelShortfall ℓ P_X f_hat w α
                (ogdKernel ℓ mode f_hat w α (B_of X_pil) X_seq) j) ≤ C_reg
          · rw [ite_eq_right (not_not.mpr hgood_seq), zero_add]
            exact hcal_step X_pil X_seq hpg hgood_seq
          · rw [ite_eq_left hgood_seq]
            have hle1 : ∑ D_cal : Fin n → (X × Y) × (Fin T × Fin L),
                prodDist n (calSampleDist (L := L) P_X P_cond (uniformFin T)) D_cal *
                (if ¬ (testRisk X_pil X_seq D_cal ≤ optRand ℓ mode P_X P_cond w α +
                      err_TV + err_OGD + err_cal) then (1 : ℝ) else 0) ≤ 1 := by
              calc
                _ ≤ ∑ D_cal : Fin n → (X × Y) × (Fin T × Fin L),
                      prodDist n (calSampleDist (L := L) P_X P_cond (uniformFin T)) D_cal * 1 :=
                  Finset.sum_le_sum fun D_cal _ => mul_le_mul_of_nonneg_left
                    (by split_ifs <;> linarith) (prodDist_nonneg hqcal D_cal)
                _ = 1 := by simp [(isProbDist_prodDist n hqcal).2]
            linarith
        calc
          ∑ X_seq : Fin T → X, prodDist T P_X X_seq *
              ∑ D_cal : Fin n → (X × Y) × (Fin T × Fin L),
                prodDist n (calSampleDist (L := L) P_X P_cond (uniformFin T)) D_cal *
                (if ¬ (testRisk X_pil X_seq D_cal ≤ optRand ℓ mode P_X P_cond w α +
                      err_TV + err_OGD + err_cal) then (1 : ℝ) else 0)
            ≤ ∑ X_seq : Fin T → X, prodDist T P_X X_seq *
                ((if ¬ (kernelRisk ℓ mode P_X f_hat (ogdKernel ℓ mode f_hat w α (B_of X_pil) X_seq)
                  ≤
                        optRand ℓ mode P_X f_hat w α + C_reg ∧
                      ∀ j : Fin M, B_of X_pil j * max 0 (kernelShortfall ℓ P_X f_hat w α
                        (ogdKernel ℓ mode f_hat w α (B_of X_pil) X_seq) j) ≤ C_reg)
                 then (1 : ℝ) else 0) + δ₂) :=
              Finset.sum_le_sum fun X_seq _ =>
                mul_le_mul_of_nonneg_left (hinner_le X_seq) (prodDist_nonneg hPX X_seq)
          _ = (∑ X_seq : Fin T → X, prodDist T P_X X_seq *
                (if ¬ (kernelRisk ℓ mode P_X f_hat (ogdKernel ℓ mode f_hat w α (B_of X_pil) X_seq) ≤
                        optRand ℓ mode P_X f_hat w α + C_reg ∧
                      ∀ j : Fin M, B_of X_pil j * max 0 (kernelShortfall ℓ P_X f_hat w α
                        (ogdKernel ℓ mode f_hat w α (B_of X_pil) X_seq) j) ≤ C_reg)
                 then (1 : ℝ) else 0)) + δ₂ := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
                (isProbDist_prodDist T hPX).2, one_mul]
          _ ≤ δ₁ + δ₂ := by linarith
      · rw [ite_eq_left hpg]
        have hle1 : ∑ X_seq : Fin T → X, prodDist T P_X X_seq *
            ∑ D_cal : Fin n → (X × Y) × (Fin T × Fin L),
              prodDist n (calSampleDist (L := L) P_X P_cond (uniformFin T)) D_cal *
              (if ¬ (testRisk X_pil X_seq D_cal ≤ optRand ℓ mode P_X P_cond w α +
                    err_TV + err_OGD + err_cal) then (1 : ℝ) else 0) ≤ 1 := by
          calc
            _ ≤ ∑ X_seq : Fin T → X, prodDist T P_X X_seq * 1 := by
              refine Finset.sum_le_sum fun X_seq _ =>
                mul_le_mul_of_nonneg_left ?_ (prodDist_nonneg hPX X_seq)
              calc
                _ ≤ ∑ D_cal : Fin n → (X × Y) × (Fin T × Fin L),
                      prodDist n (calSampleDist (L := L) P_X P_cond (uniformFin T)) D_cal * 1 :=
                  Finset.sum_le_sum fun D_cal _ => mul_le_mul_of_nonneg_left
                    (by split_ifs <;> linarith) (prodDist_nonneg hqcal D_cal)
                _ = 1 := by simp [(isProbDist_prodDist n hqcal).2]
            _ = 1 := by simp [(isProbDist_prodDist T hPX).2]
        linarith
    calc
      ∑ X_pil : Fin m₀ → X, prodDist m₀ P_X X_pil *
        ∑ X_seq : Fin T → X, prodDist T P_X X_seq *
        ∑ D_cal : Fin n → (X × Y) × (Fin T × Fin L),
          prodDist n (calSampleDist (L := L) P_X P_cond (uniformFin T)) D_cal *
          (if ¬ (testRisk X_pil X_seq D_cal ≤ optRand ℓ mode P_X P_cond w α +
                err_TV + err_OGD + err_cal) then (1 : ℝ) else 0)
        ≤ ∑ X_pil : Fin m₀ → X, prodDist m₀ P_X X_pil *
            ((if ¬ pilotGood P_X f_hat w X_pil then (1 : ℝ) else 0) + δ₁ + δ₂) :=
          Finset.sum_le_sum fun X_pil _ =>
            mul_le_mul_of_nonneg_left (hXseq_step X_pil) (prodDist_nonneg hPX X_pil)
      _ = (∑ X_pil : Fin m₀ → X, prodDist m₀ P_X X_pil *
            (if ¬ pilotGood P_X f_hat w X_pil then (1 : ℝ) else 0)) + δ₁ + δ₂ := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
            (isProbDist_prodDist m₀ hPX).2, one_mul]
      _ ≤ δ₀ + δ₁ + δ₂ := by linarith [hpil.1]

/-! ### Companion Weighted `LP-cal` Theorems (Lemma 7A & NEW Lemma 7B) -/

/-- Dual objective of Weighted `LP-cal`: `ψ(u) = ⟨r, u⟩ - ∑_i max 0 ((W^T u)_i - s_i)`. -/
def lpCalDualObj {N M : ℕ} (W : Fin M → Fin N → ℝ) (s : Fin N → ℝ) (α : Fin M → ℝ) (u : Fin M →
  ℝ) : ℝ :=
  (∑ m : Fin M, (1 - α m) * (∑ i : Fin N, W m i) * u m) -
    ∑ i : Fin N, max 0 ((∑ m : Fin M, W m i * u m) - s i)

/-- **Lemma 7A(1): Weighted `LP-cal` 5-Line Complementary Slackness & Deterministic Coverage.**
For ANY primal-feasible `η* ∈ [0, 1]^N` and dual-feasible `u* ∈ ℝ_+^M` attaining strong duality
`∑_i s_i η*_i = ψ(u*)`, with `q_i := ∑_m W_{m,i} u*_m`:
1. `1_{s_i < q_i} ≤ η*_i ≤ 1_{s_i ≤ q_i}` for every `i ∈ Fin N`, and
2. `(1 - α_m) ∑_i W_{m,i} ≤ ∑_i W_{m,i} 1_{s_i ≤ q_i}` for every `m ∈ Fin M`. -/
theorem lpCal_complementary_slackness {N M : ℕ}
    {W : Fin M → Fin N → ℝ} (hW : ∀ m i, 0 ≤ W m i)
    (s : Fin N → ℝ) (α : Fin M → ℝ)
    {η : Fin N → ℝ} (hη0 : ∀ i, 0 ≤ η i) (hη1 : ∀ i, η i ≤ 1)
    (hfeas : ∀ m : Fin M, (1 - α m) * (∑ i : Fin N, W m i) ≤ ∑ i : Fin N, W m i * η i)
    {u : Fin M → ℝ} (hu0 : ∀ m, 0 ≤ u m)
    (hstrong : ∑ i : Fin N, s i * η i = lpCalDualObj W s α u) :
    let q : Fin N → ℝ := fun i => ∑ m : Fin M, W m i * u m
    (∀ i : Fin N, (if s i < q i then (1 : ℝ) else 0) ≤ η i ∧
      η i ≤ (if s i ≤ q i then (1 : ℝ) else 0)) ∧
    (∀ m : Fin M, (1 - α m) * (∑ i : Fin N, W m i) ≤
      ∑ i : Fin N, W m i * (if s i ≤ q i then (1 : ℝ) else 0)) := by
  dsimp only
  set q : Fin N → ℝ := fun i => ∑ m : Fin M, W m i * u m
  let T : Fin N → ℝ := fun i => (s i - q i) * η i + max 0 (q i - s i)
  have hT_nonneg : ∀ i : Fin N, 0 ≤ T i := fun i => by
    dsimp only [T]
    by_cases h : s i ≤ q i
    · rw [max_eq_right (by linarith)]
      nlinarith [hη1 i]
    · push Not at h
      rw [max_eq_left (by linarith)]
      nlinarith [hη0 i]
  have hsum_T_le0 : ∑ i : Fin N, T i ≤ 0 := by
    have hru : ∑ m : Fin M, (1 - α m) * (∑ i : Fin N, W m i) * u m ≤
        ∑ i : Fin N, q i * η i := by
      calc
        ∑ m : Fin M, (1 - α m) * (∑ i : Fin N, W m i) * u m
          ≤ ∑ m : Fin M, (∑ i : Fin N, W m i * η i) * u m :=
            Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (hfeas m) (hu0 m)
        _ = ∑ i : Fin N, q i * η i := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [q]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ => by ring
    unfold lpCalDualObj at hstrong
    have hsum_T : ∑ i : Fin N, T i =
        (∑ i : Fin N, s i * η i) - (∑ i : Fin N, q i * η i) + ∑ i : Fin N, max 0 (q i - s i) := by
      unfold T
      rw [Finset.sum_add_distrib]
      congr 1
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    linarith
  have hT_zero : ∀ i : Fin N, T i = 0 := fun i => by
    have hle := Finset.single_le_sum (fun j _ => hT_nonneg j) (Finset.mem_univ i)
    linarith [hT_nonneg i]
  have hcs : ∀ i : Fin N,
      (if s i < q i then (1 : ℝ) else 0) ≤ η i ∧ η i ≤ (if s i ≤ q i then (1 : ℝ) else 0) := by
    intro i
    have hTi := hT_zero i
    dsimp only [T] at hTi
    constructor
    · by_cases hlt : s i < q i
      · rw [ite_eq_left hlt]
        rw [max_eq_right (by linarith)] at hTi
        have hfac : (q i - s i) * (1 - η i) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h0 | h1
        · linarith
        · linarith
      · rw [ite_eq_right hlt]; exact hη0 i
    · by_cases hle : s i ≤ q i
      · rw [ite_eq_left hle]; exact hη1 i
      · push Not at hle
        rw [ite_eq_right (not_le.mpr hle)]
        rw [max_eq_left (by linarith)] at hTi
        have hfac : (s i - q i) * η i = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h0 | h1
        · linarith
        · linarith
  refine ⟨hcs, fun m => le_trans (hfeas m) (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hcs i).2 (hW m i))⟩


end SolveAll.GroupLabelConditionalROCP

end

end Papers.group_rocp
