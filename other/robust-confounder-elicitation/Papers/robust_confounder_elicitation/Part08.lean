module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Robust Confounder Selection Under Imperfect Primary-Set Elicitation: Sharp
Thresholds and Adaptive Query Complexity",
Hexagon 2612.01047v1 (30 November 2026), https://hexagonmath.org/2612.01047v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/robust-confounder-elicitation-lean/tree/3bfe0a146ccdf52894b899235501ee806be6f5c8
-/

public import Papers.robust_confounder_elicitation.Part07

/-!
# Robust Confounder Selection Under Imperfect Primary-Set Elicitation: Sharp Thresholds and
Adaptive Query Complexity (Part 8)

Part 8 of 10 of the Lean 4 formalization of Hexagon `2612.01047v1`.
-/

namespace Papers.robust_confounder_elicitation

@[expose] public section

open scoped BigOperators

namespace SolveAll.RobustConfounderSelectionElicitation
section AdaptiveKLAndBridges

open Classical in
lemma adaptive_kl_tree_bound {Q Ans Out : Type*} [Fintype Ans]
    (K₀ K₁ : Q → PMFFin Ans)
    (hsym : ∀ q a, 0 < (K₀ q).prob a ↔ 0 < (K₁ q).prob a)
    (S_hit : Q → Prop) {D : ℝ} (_hD : 0 ≤ D)
    (hstep : ∀ q, ∑ a : Ans, (K₀ q).prob a * rlog ((K₀ q).prob a / (K₁ q).prob a) ≤
      (if S_hit q then (1 : ℝ) else 0) * D)
    (P : DetProtocol Q Ans Out) (E : Out → Prop) :
    ∀ hist, kl0 (evalProbAt hist P (memNoise K₀) E) (evalProbAt hist P (memNoise K₁) E) ≤
      D * expHits S_hit K₀ P := by
  induction P with
  | halt out =>
    intro hist
    simp only [evalProbAt, expHits, mul_zero, kl0]
    by_cases hE : E out
    · simp [hE, rlog_one, rlog_zero]
    · simp [hE, rlog_one, rlog_zero]
  | ask q cont ih =>
    intro hist
    unfold evalProbAt expHits
    rw [show memNoise K₀ hist q = K₀ q from rfl, show memNoise K₁ hist q = K₁ q from rfl]
    set p_a : Ans → ℝ := fun a => evalProbAt ((q, a) :: hist) (cont a) (memNoise K₀) E
    set q_a : Ans → ℝ := fun a => evalProbAt ((q, a) :: hist) (cont a) (memNoise K₁) E
    have hp_nn : ∀ a, 0 ≤ p_a a := fun a => evalProbAt_nonneg _ _ _ _
    have hp_le1 : ∀ a, p_a a ≤ 1 := fun a => evalProbAt_le_one _ _ _ _
    have hq_nn : ∀ a, 0 ≤ q_a a := fun a => evalProbAt_nonneg _ _ _ _
    have hq_le1 : ∀ a, q_a a ≤ 1 := fun a => evalProbAt_le_one _ _ _ _
    have hsupp_pos : ∀ a, 0 < p_a a → 0 < q_a a := fun a h =>
      (same_support_evalProbAt K₀ K₁ hsym (cont a) E ((q, a) :: hist)).mp h
    have hsupp_compl : ∀ a, 0 < 1 - p_a a → 0 < 1 - q_a a := by
      intro a h
      have h1 : 1 - p_a a = evalProbAt ((q, a) :: hist) (cont a) (memNoise K₀) (fun x => ¬ E x) :=
        by
        linarith [evalProbAt_add_compl ((q, a) :: hist) (cont a) (memNoise K₀) E]
      have h2 : 1 - q_a a = evalProbAt ((q, a) :: hist) (cont a) (memNoise K₁) (fun x => ¬ E x) :=
        by
        linarith [evalProbAt_add_compl ((q, a) :: hist) (cont a) (memNoise K₁) E]
      rw [h2]; rw [h1] at h
      exact (same_support_evalProbAt K₀ K₁ hsym (cont a) (fun x => ¬ E x) ((q, a) :: hist)).mp h
    -- Express `1 - ∑ K_i * f_i = ∑ K_i * (1 - f_i)`
    have h1sub : ∀ (K : Q → PMFFin Ans) (f : Ans → ℝ),
        1 - ∑ a : Ans, (K q).prob a * f a = ∑ a : Ans, (K q).prob a * (1 - f a) := by
      intro K f
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, (K q).sum_eq_one]
    unfold kl0
    rw [h1sub K₀ p_a, h1sub K₁ q_a]
    have hls1 := log_sum_ineq (fun a => (K₀ q).prob a * p_a a) (fun a => (K₁ q).prob a * q_a a)
      (fun a => mul_nonneg ((K₀ q).nonneg a) (hp_nn a))
      (fun a => mul_nonneg ((K₁ q).nonneg a) (hq_nn a))
      (fun a h => by
        have hK0 : 0 < (K₀ q).prob a := by
          by_contra hle; push Not at hle
          have h0 : (K₀ q).prob a = 0 := le_antisymm hle ((K₀ q).nonneg a)
          rw [h0, zero_mul] at h; exact lt_irrefl 0 h
        have hp0 : 0 < p_a a := by
          by_contra hle; push Not at hle
          have h0 : p_a a = 0 := le_antisymm hle (hp_nn a)
          rw [h0, mul_zero] at h; exact lt_irrefl 0 h
        exact mul_pos ((hsym q a).mp hK0) (hsupp_pos a hp0))
    have hls2 :=
      log_sum_ineq (fun a => (K₀ q).prob a * (1 - p_a a)) (fun a => (K₁ q).prob a * (1 - q_a a))
      (fun a => mul_nonneg ((K₀ q).nonneg a) (by linarith [hp_le1 a]))
      (fun a => mul_nonneg ((K₁ q).nonneg a) (by linarith [hq_le1 a]))
      (fun a h => by
        have hK0 : 0 < (K₀ q).prob a := by
          by_contra hle; push Not at hle
          have h0 : (K₀ q).prob a = 0 := le_antisymm hle ((K₀ q).nonneg a)
          rw [h0, zero_mul] at h; exact lt_irrefl 0 h
        have h1p0 : 0 < 1 - p_a a := by
          by_contra hle; push Not at hle
          have h0 : 1 - p_a a = 0 := le_antisymm hle (by linarith [hp_le1 a])
          rw [h0, mul_zero] at h; exact lt_irrefl 0 h
        exact mul_pos ((hsym q a).mp hK0) (hsupp_compl a h1p0))
    -- Term-by-term chain-rule splitting identity
    have hsplit : ∀ a : Ans,
        ((K₀ q).prob a * p_a a) * rlog (((K₀ q).prob a * p_a a) / ((K₁ q).prob a * q_a a)) +
        ((K₀ q).prob a * (1 - p_a a)) *
          rlog (((K₀ q).prob a * (1 - p_a a)) / ((K₁ q).prob a * (1 - q_a a))) =
        (K₀ q).prob a * rlog ((K₀ q).prob a / (K₁ q).prob a) +
          (K₀ q).prob a * kl0 (p_a a) (q_a a) := by
      intro a
      rcases eq_or_lt_of_le ((K₀ q).nonneg a) with hK0 | hK0pos
      · rw [← hK0]; simp
      · have hK1pos : 0 < (K₁ q).prob a := (hsym q a).mp hK0pos
        have hpart1 : ((K₀ q).prob a * p_a a) *
          rlog (((K₀ q).prob a * p_a a) / ((K₁ q).prob a * q_a a)) =
            (K₀ q).prob a * p_a a * rlog ((K₀ q).prob a / (K₁ q).prob a) +
            (K₀ q).prob a * (p_a a * rlog (p_a a / q_a a)) := by
          rcases eq_or_lt_of_le (hp_nn a) with hp0 | hppos
          · rw [← hp0]; simp
          · have hqpos : 0 < q_a a := hsupp_pos a hppos
            have hdiv : ((K₀ q).prob a * p_a a) / ((K₁ q).prob a * q_a a) =
                ((K₀ q).prob a / (K₁ q).prob a) * (p_a a / q_a a) := mul_div_mul_comm _ _ _ _
            rw [hdiv, rlog_mul (div_pos hK0pos hK1pos) (div_pos hppos hqpos)]
            ring
        have hpart2 : ((K₀ q).prob a * (1 - p_a a)) *
          rlog (((K₀ q).prob a * (1 - p_a a)) / ((K₁ q).prob a * (1 - q_a a))) =
            (K₀ q).prob a * (1 - p_a a) * rlog ((K₀ q).prob a / (K₁ q).prob a) +
            (K₀ q).prob a * ((1 - p_a a) * rlog ((1 - p_a a) / (1 - q_a a))) := by
          rcases eq_or_lt_of_le (sub_nonneg.mpr (hp_le1 a)) with h1p0 | h1ppos
          · rw [← h1p0]; simp
          · have h1qpos : 0 < 1 - q_a a := hsupp_compl a h1ppos
            have hdiv : ((K₀ q).prob a * (1 - p_a a)) / ((K₁ q).prob a * (1 - q_a a)) =
                ((K₀ q).prob a / (K₁ q).prob a) * ((1 - p_a a) / (1 - q_a a)) :=
                  mul_div_mul_comm _ _ _ _
            rw [hdiv, rlog_mul (div_pos hK0pos hK1pos) (div_pos h1ppos h1qpos)]
            ring
        rw [hpart1, hpart2]; unfold kl0; ring
    have hih_sum : ∑ a : Ans, (K₀ q).prob a * kl0 (p_a a) (q_a a) ≤
        D * ∑ a : Ans, (K₀ q).prob a * expHits S_hit K₀ (cont a) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro a _
      have h1 := mul_le_mul_of_nonneg_left (ih a ((q, a) :: hist)) ((K₀ q).nonneg a)
      linarith
    have hstep_q := hstep q
    calc (∑ a, (K₀ q).prob a * p_a a) *
      rlog ((∑ a, (K₀ q).prob a * p_a a) / (∑ a, (K₁ q).prob a * q_a a)) +
          (∑ a, (K₀ q).prob a * (1 - p_a a)) *
            rlog ((∑ a, (K₀ q).prob a * (1 - p_a a)) / (∑ a, (K₁ q).prob a * (1 - q_a a)))
        ≤ ∑ a, ((K₀ q).prob a * p_a a * rlog (((K₀ q).prob a * p_a a) / ((K₁ q).prob a * q_a a)) +
            (K₀ q).prob a * (1 - p_a a) *
              rlog (((K₀ q).prob a * (1 - p_a a)) / ((K₁ q).prob a * (1 - q_a a)))) := by
          rw [Finset.sum_add_distrib]; linarith
      _ = (∑ a, (K₀ q).prob a * rlog ((K₀ q).prob a / (K₁ q).prob a)) +
          (∑ a, (K₀ q).prob a * kl0 (p_a a) (q_a a)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun a _ => hsplit a)
      _ ≤ (if S_hit q then (1 : ℝ) else 0) * D +
          D * ∑ a, (K₀ q).prob a * expHits S_hit K₀ (cont a) := by linarith
      _ = D * ((if S_hit q then (1 : ℝ) else 0) + ∑ a,
        (K₀ q).prob a * expHits S_hit K₀ (cont a)) := by ring

open Classical in
lemma adaptive_kl_rand_bound {Q Ans Out : Type*} [Fintype Ans] {B : ℕ}
    (K₀ K₁ : Q → PMFFin Ans)
    (hsym : ∀ q a, 0 < (K₀ q).prob a ↔ 0 < (K₁ q).prob a)
    (S_hit : Q → Prop) {D : ℝ} (hD : 0 ≤ D)
    (hstep : ∀ q, ∑ a : Ans, (K₀ q).prob a * rlog ((K₀ q).prob a / (K₁ q).prob a) ≤
      (if S_hit q then (1 : ℝ) else 0) * D)
    (π : RandProtocol Q Ans Out B) (E : Out → Prop) :
    kl0 (evalRand π (memNoise K₀) E) (evalRand π (memNoise K₁) E) ≤
      D * expHitsRand S_hit K₀ π := by
  unfold evalRand evalProb expHitsRand kl0
  set p_i : Fin π.numCoins → ℝ := fun i => evalProbAt [] (π.tree i) (memNoise K₀) E
  set q_i : Fin π.numCoins → ℝ := fun i => evalProbAt [] (π.tree i) (memNoise K₁) E
  have h1sub : ∀ f : Fin π.numCoins → ℝ,
      1 - ∑ i : Fin π.numCoins, π.weights.prob i * f i = ∑ i : Fin π.numCoins,
        π.weights.prob i * (1 - f i) := by
    intro f; simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, π.weights.sum_eq_one]
  rw [h1sub p_i, h1sub q_i]
  have hsupp_pos : ∀ i, 0 < p_i i → 0 < q_i i := fun i h =>
    (same_support_evalProbAt K₀ K₁ hsym (π.tree i) E []).mp h
  have hsupp_compl : ∀ i, 0 < 1 - p_i i → 0 < 1 - q_i i := by
    intro i h
    have h1 : 1 - p_i i = evalProbAt [] (π.tree i) (memNoise K₀) (fun x => ¬ E x) := by
      linarith [evalProbAt_add_compl [] (π.tree i) (memNoise K₀) E]
    have h2 : 1 - q_i i = evalProbAt [] (π.tree i) (memNoise K₁) (fun x => ¬ E x) := by
      linarith [evalProbAt_add_compl [] (π.tree i) (memNoise K₁) E]
    rw [h2]; rw [h1] at h
    exact (same_support_evalProbAt K₀ K₁ hsym (π.tree i) (fun x => ¬ E x) []).mp h
  have hls1 := log_sum_ineq (fun i => π.weights.prob i * p_i i) (fun i => π.weights.prob i * q_i i)
    (fun i => mul_nonneg (π.weights.nonneg i) (evalProbAt_nonneg _ _ _ _))
    (fun i => mul_nonneg (π.weights.nonneg i) (evalProbAt_nonneg _ _ _ _))
    (fun i h => by
      have hw : 0 < π.weights.prob i := by
        by_contra hle; push Not at hle
        rw [le_antisymm hle (π.weights.nonneg i), zero_mul] at h; exact lt_irrefl 0 h
      have hp : 0 < p_i i := by
        by_contra hle; push Not at hle
        rw [le_antisymm hle (evalProbAt_nonneg _ _ _ _), mul_zero] at h; exact lt_irrefl 0 h
      exact mul_pos hw (hsupp_pos i hp))
  have hls2 :=
    log_sum_ineq (fun i => π.weights.prob i * (1 - p_i i)) (fun i => π.weights.prob i * (1 - q_i i))
    (fun i => mul_nonneg (π.weights.nonneg i) (by
      linarith [evalProbAt_le_one [] (π.tree i) (memNoise K₀) E]))
    (fun i => mul_nonneg (π.weights.nonneg i) (by
      linarith [evalProbAt_le_one [] (π.tree i) (memNoise K₁) E]))
    (fun i h => by
      have hw : 0 < π.weights.prob i := by
        by_contra hle; push Not at hle
        rw [le_antisymm hle (π.weights.nonneg i), zero_mul] at h; exact lt_irrefl 0 h
      have h1p : 0 < 1 - p_i i := by
        by_contra hle; push Not at hle
        rw [le_antisymm hle (by
          linarith [evalProbAt_le_one [] (π.tree i) (memNoise K₀) E]), mul_zero] at h
        exact lt_irrefl 0 h
      exact mul_pos hw (hsupp_compl i h1p))
  have hterm : ∀ i : Fin π.numCoins,
      π.weights.prob i * p_i i * rlog ((π.weights.prob i * p_i i) / (π.weights.prob i * q_i i)) +
      π.weights.prob i * (1 - p_i i) *
        rlog ((π.weights.prob i * (1 - p_i i)) / (π.weights.prob i * (1 - q_i i))) =
      π.weights.prob i * kl0 (p_i i) (q_i i) := by
    intro i
    rcases eq_or_lt_of_le (π.weights.nonneg i) with hw0 | hwpos
    · rw [← hw0]; simp
    · have hwne : π.weights.prob i ≠ 0 := ne_of_gt hwpos
      rw [mul_div_mul_left _ _ hwne, mul_div_mul_left _ _ hwne]
      unfold kl0; ring
  calc (∑ i, π.weights.prob i * p_i i) *
    rlog ((∑ i, π.weights.prob i * p_i i) / (∑ i, π.weights.prob i * q_i i)) +
        (∑ i, π.weights.prob i * (1 - p_i i)) *
          rlog ((∑ i, π.weights.prob i * (1 - p_i i)) / (∑ i, π.weights.prob i * (1 - q_i i)))
      ≤ ∑ i, (π.weights.prob i * p_i i *
        rlog ((π.weights.prob i * p_i i) / (π.weights.prob i * q_i i)) +
          π.weights.prob i * (1 - p_i i) *
            rlog ((π.weights.prob i * (1 - p_i i)) / (π.weights.prob i * (1 - q_i i)))) := by
        rw [Finset.sum_add_distrib]; linarith
    _ = ∑ i, π.weights.prob i * kl0 (p_i i) (q_i i) :=
        Finset.sum_congr rfl (fun i _ => hterm i)
    _ ≤ ∑ i, π.weights.prob i * (D * expHits S_hit K₀ (π.tree i)) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
          (adaptive_kl_tree_bound K₀ K₁ hsym S_hit hD hstep (π.tree i) E []) (π.weights.nonneg i))
    _ = D * ∑ i, π.weights.prob i * expHits S_hit K₀ (π.tree i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)

/-! ### Theorem B1b: Impossibility of `η = 0` under Any Positive Noise `0 < ε < 1` -/

/-- Theorem B1b: For all `n ≥ 2`, `0 < ε < 1`, and finite budget `B`,
no randomized protocol achieves exact correctness (`η = 0`) under Model (i). -/
theorem model1_eta_zero_impossibility (mode : OracleMode) {n : ℕ} (_hn : 2 ≤ n)
    {X Y : Fin n} (hXY : X ≠ Y) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {B : ℕ} :
    ¬ AchievableModel1 mode n X Y ε 0 B := by
  rintro ⟨π, hπ⟩
  let G₀ := chainDAG X Y hXY ∅ (Finset.empty_subset _)
  let G₁ := unadjChainDAG X Y hXY
  let O₀ : Query n → Answer n mode := fun q =>
    match mode with
    | .familySet => MinPrimarySets G₀ X Y q
    | .singleSet => extractPrimary .familySet (MinPrimarySets G₀ X Y q)
  let O₁ : Query n → Answer n mode := fun q =>
    match mode with
    | .familySet => MinPrimarySets G₁ X Y q
    | .singleSet => extractPrimary .familySet (MinPrimarySets G₁ X Y q)
  have hO₀ : IsValidOracle mode G₀ X Y O₀ := by
    cases mode <;> intro q
    · exact extractPrimary_valid .familySet G₀ X Y (fun _ => rfl) q
    · rfl
  have hO₁ : IsValidOracle mode G₁ X Y O₁ := by
    cases mode <;> intro q
    · exact extractPrimary_valid .familySet G₁ X Y (fun _ => rfl) q
    · rfl
  let K₀ : Query n → PMFFin (Answer n mode) := fun q =>
    if hne : O₀ q ≠ O₁ q then
      PMFFin.twoPoint (O₀ q) (O₁ q) hne (1 - ε) (by linarith) (by linarith)
    else PMFFin.dirac (O₀ q)
  let K₁ : Query n → PMFFin (Answer n mode) := fun q =>
    if hne : O₀ q ≠ O₁ q then
      PMFFin.twoPoint (O₀ q) (O₁ q) hne ε (le_of_lt hε0) (le_of_lt hε1)
    else PMFFin.dirac (O₀ q)
  have hsym : ∀ q a, 0 < (K₀ q).prob a ↔ 0 < (K₁ q).prob a := by
    intro q a
    dsimp [K₀, K₁]
    by_cases hne : O₀ q ≠ O₁ q
    · rw [dite_eq_left hne, dite_eq_left hne]
      dsimp [PMFFin.twoPoint]
      by_cases ha0 : a = O₀ q
      · rw [ite_eq_left ha0, ite_eq_left ha0]; constructor <;> intro _ <;> linarith
      · rw [ite_eq_right ha0, ite_eq_right ha0]
        by_cases ha1 : a = O₁ q
        · rw [ite_eq_left ha1, ite_eq_left ha1]; constructor <;> intro _ <;> linarith
        · rw [ite_eq_right ha1, ite_eq_right ha1]
    · rw [dite_eq_right hne, dite_eq_right hne]
  have hN₀ : ObeysModel1 O₀ ε (memNoise K₀) := by
    intro hist q; dsimp [memNoise, K₀]
    by_cases hne : O₀ q ≠ O₁ q
    · rw [dite_eq_left hne]; simp [PMFFin.twoPoint]
    · rw [dite_eq_right hne]; simp [PMFFin.dirac]; linarith
  have hN₁ : ObeysModel1 O₁ ε (memNoise K₁) := by
    intro hist q; dsimp [memNoise, K₁]
    by_cases hne : O₀ q ≠ O₁ q
    · rw [dite_eq_left hne]; simp [PMFFin.twoPoint, hne.symm]
    · rw [dite_eq_right hne, ← not_ne_iff.mp hne]; simp [PMFFin.dirac]; linarith
  have hw0 := hπ 0 G₀ (chainDAG_no_Y_to_X X Y hXY ∅ _) O₀ hO₀ (memNoise K₀) hN₀
  have hw1 := hπ 1 G₁ (unadjChainDAG_no_Y_to_X X Y hXY) O₁ hO₁ (memNoise K₁) hN₁
  -- Since `evalRand π K₀ (Correct G₀) = 1`, its complement has prob `0`, hence also `0` under `K₁`!
  have hcompl0 : evalRand π (memNoise K₀) (fun out => ¬ Correct G₀ X Y out) = 0 := by
    have hadd := evalRand_add_compl π (memNoise K₀) (Correct G₀ X Y)
    have hnn := evalRand_nonneg π (memNoise K₀) (fun out => ¬ Correct G₀ X Y out)
    linarith
  have hcompl1 : evalRand π (memNoise K₁) (fun out => ¬ Correct G₀ X Y out) = 0 := by
    have hnn := evalRand_nonneg π (memNoise K₁) (fun out => ¬ Correct G₀ X Y out)
    by_contra hne0
    have hpos1 : 0 < evalRand π (memNoise K₁) (fun out => ¬ Correct G₀ X Y out) :=
      lt_of_le_of_ne hnn (Ne.symm hne0)
    have hpos0 := (same_support_evalRand K₀ K₁ hsym π (fun out => ¬ Correct G₀ X Y out)).mpr hpos1
    linarith
  have hG0_under_K1 : evalRand π (memNoise K₁) (Correct G₀ X Y) = 1 := by
    linarith [evalRand_add_compl π (memNoise K₁) (Correct G₀ X Y)]
  -- Yet `Correct G₁ ⊆ ¬ Correct G₀`, contradiction!
  have hle_compl : evalRand π (memNoise K₁) (Correct G₁ X Y) ≤
      evalRand π (memNoise K₁) (fun out => ¬ Correct G₀ X Y out) := by
    apply evalRand_mono
    intro out hc1 hc0
    rcases hc0 with ⟨_, S, _, hout⟩ | ⟨hnA, _⟩
    · rcases hc1 with ⟨hA1, _⟩ | ⟨_, hnone⟩
      · exact unadjChainDAG_not_adjustable X Y hXY hA1
      · rw [hout] at hnone; cases hnone
    · exact hnA ⟨∅, (chainDAG_valid_iff X Y ∅).mpr rfl⟩
  linarith

/-! ### Lemma L5.3 & Lemma L5.4: Adaptive TV Tree Bound & Disjoint-Hits Budget Conservation -/

open Classical in
lemma adaptive_tv_tree_bound {Q Ans Out : Type*} [Fintype Ans]
    (K₀ K₁ : Q → PMFFin Ans) (S_hit : Q → Prop) {c : ℝ} (_hc : 0 ≤ c)
    (hstep : ∀ q, tv (K₀ q) (K₁ q) ≤ (if S_hit q then (1 : ℝ) else 0) * c)
    (P : DetProtocol Q Ans Out) (E : Out → Prop) :
    ∀ hist, |evalProbAt hist P (memNoise K₀) E - evalProbAt hist P (memNoise K₁) E| ≤
      c * expHits S_hit K₀ P := by
  induction P with
  | halt out =>
    intro hist; simp [evalProbAt, expHits]
  | ask q cont ih =>
    intro hist
    unfold evalProbAt expHits
    rw [show memNoise K₀ hist q = K₀ q from rfl, show memNoise K₁ hist q = K₁ q from rfl]
    set f₀ : Ans → ℝ := fun a => evalProbAt ((q, a) :: hist) (cont a) (memNoise K₀) E
    set f₁ : Ans → ℝ := fun a => evalProbAt ((q, a) :: hist) (cont a) (memNoise K₁) E
    have hdecomp :
        (∑ a : Ans, (K₀ q).prob a * f₀ a) - (∑ a : Ans, (K₁ q).prob a * f₁ a) =
        (∑ a : Ans, (K₀ q).prob a * (f₀ a - f₁ a)) +
        (∑ a : Ans, ((K₀ q).prob a - (K₁ q).prob a) * (f₁ a - 1 / 2)) := by
      have hzero : ∑ a : Ans, ((K₀ q).prob a - (K₁ q).prob a) * (1 / 2) = 0 := by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, (K₀ q).sum_eq_one, (K₁ q).sum_eq_one]
        ring
      have hsum1 : (∑ a : Ans, (K₀ q).prob a * f₀ a) - (∑ a : Ans, (K₁ q).prob a * f₁ a) =
          (∑ a : Ans, (K₀ q).prob a * (f₀ a - f₁ a)) +
          (∑ a : Ans, ((K₀ q).prob a - (K₁ q).prob a) * f₁ a) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun a _ => by ring)
      have hsum2 : ∑ a : Ans, ((K₀ q).prob a - (K₁ q).prob a) * (f₁ a - 1 / 2) =
          (∑ a : Ans, ((K₀ q).prob a - (K₁ q).prob a) * f₁ a) -
          (∑ a : Ans, ((K₀ q).prob a - (K₁ q).prob a) * (1 / 2)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun a _ => by ring)
      linarith
    have hpart1 : |∑ a : Ans, (K₀ q).prob a * (f₀ a - f₁ a)| ≤
        c * ∑ a : Ans, (K₀ q).prob a * expHits S_hit K₀ (cont a) := by
      calc |∑ a : Ans, (K₀ q).prob a * (f₀ a - f₁ a)|
          ≤ ∑ a : Ans, |(K₀ q).prob a * (f₀ a - f₁ a)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ a : Ans, (K₀ q).prob a * |f₀ a - f₁ a| := by
            apply Finset.sum_congr rfl; intro a _
            rw [abs_mul, abs_of_nonneg ((K₀ q).nonneg a)]
        _ ≤ ∑ a : Ans, (K₀ q).prob a * (c * expHits S_hit K₀ (cont a)) :=
            Finset.sum_le_sum (fun a _ =>
              mul_le_mul_of_nonneg_left (ih a ((q, a) :: hist)) ((K₀ q).nonneg a))
        _ = c * ∑ a : Ans, (K₀ q).prob a * expHits S_hit K₀ (cont a) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun a _ => by ring)
    have hpart2 : |∑ a : Ans, ((K₀ q).prob a - (K₁ q).prob a) * (f₁ a - 1 / 2)| ≤
        (if S_hit q then (1 : ℝ) else 0) * c := by
      calc |∑ a : Ans, ((K₀ q).prob a - (K₁ q).prob a) * (f₁ a - 1 / 2)|
          ≤ ∑ a : Ans, |((K₀ q).prob a - (K₁ q).prob a) * (f₁ a - 1 / 2)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ a : Ans, |(K₀ q).prob a - (K₁ q).prob a| * |f₁ a - 1 / 2| := by
            apply Finset.sum_congr rfl; intro a _; rw [abs_mul]
        _ ≤ ∑ a : Ans, |(K₀ q).prob a - (K₁ q).prob a| * (1 / 2) := by
            apply Finset.sum_le_sum; intro a _
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            rw [abs_le]
            have h0 := evalProbAt_nonneg ((q, a) :: hist) (cont a) (memNoise K₁) E
            have h1 := evalProbAt_le_one ((q, a) :: hist) (cont a) (memNoise K₁) E
            constructor <;> linarith
        _ = tv (K₀ q) (K₁ q) := by unfold tv; rw [← Finset.sum_mul, mul_comm]
        _ ≤ (if S_hit q then (1 : ℝ) else 0) * c := hstep q
    rw [hdecomp]
    calc |(∑ a, (K₀ q).prob a * (f₀ a - f₁ a)) +
      (∑ a, ((K₀ q).prob a - (K₁ q).prob a) * (f₁ a - 1 / 2))|
        ≤ |∑ a, (K₀ q).prob a * (f₀ a - f₁ a)| + |∑ a,
          ((K₀ q).prob a - (K₁ q).prob a) * (f₁ a - 1 / 2)| :=
          abs_add_le _ _
      _ ≤ c * (∑ a, (K₀ q).prob a * expHits S_hit K₀ (cont a)) +
        (if S_hit q then (1 : ℝ) else 0) * c := by
          linarith
      _ = c * ((if S_hit q then (1 : ℝ) else 0) + ∑ a,
        (K₀ q).prob a * expHits S_hit K₀ (cont a)) := by ring

open Classical in
lemma adaptive_tv_rand_bound {Q Ans Out : Type*} [Fintype Ans] {B : ℕ}
    (K₀ K₁ : Q → PMFFin Ans) (S_hit : Q → Prop) {c : ℝ} (hc : 0 ≤ c)
    (hstep : ∀ q, tv (K₀ q) (K₁ q) ≤ (if S_hit q then (1 : ℝ) else 0) * c)
    (π : RandProtocol Q Ans Out B) (E : Out → Prop) :
    |evalRand π (memNoise K₀) E - evalRand π (memNoise K₁) E| ≤
      c * expHitsRand S_hit K₀ π := by
  unfold evalRand evalProb expHitsRand
  rw [← Finset.sum_sub_distrib]
  calc |∑ i : Fin π.numCoins, (π.weights.prob i * evalProbAt [] (π.tree i) (memNoise K₀) E -
          π.weights.prob i * evalProbAt [] (π.tree i) (memNoise K₁) E)|
      ≤ ∑ i : Fin π.numCoins, |π.weights.prob i * (evalProbAt [] (π.tree i) (memNoise K₀) E -
          evalProbAt [] (π.tree i) (memNoise K₁) E)| := by
        calc _ ≤ ∑ i, |π.weights.prob i * evalProbAt [] (π.tree i) (memNoise K₀) E -
                π.weights.prob i * evalProbAt [] (π.tree i) (memNoise K₁) E| :=
                  Finset.abs_sum_le_sum_abs _ _
          _ = _ := Finset.sum_congr rfl (fun i _ => by rw [← mul_sub])
    _ = ∑ i : Fin π.numCoins, π.weights.prob i *
          |evalProbAt [] (π.tree i) (memNoise K₀) E - evalProbAt [] (π.tree i) (memNoise K₁) E| :=
            by
        apply Finset.sum_congr rfl; intro i _; rw [abs_mul, abs_of_nonneg (π.weights.nonneg i)]
    _ ≤ ∑ i : Fin π.numCoins, π.weights.prob i * (c * expHits S_hit K₀ (π.tree i)) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
          (adaptive_tv_tree_bound K₀ K₁ S_hit hc hstep (π.tree i) E []) (π.weights.nonneg i))
    _ = c * ∑ i : Fin π.numCoins, π.weights.prob i * expHits S_hit K₀ (π.tree i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)

open Classical in
/-- Lemma L5.4: Pairwise-disjoint expected query hits sum to at most the query budget `B`. -/
lemma disjoint_hits_sum_le_budget {I Q Ans Out : Type*} [Fintype I] [Fintype Ans]
    (S_e : I → Q → Prop)
    (hdisj : ∀ q (i j : I), i ≠ j → ¬ (S_e i q ∧ S_e j q))
    (K₀ : Q → PMFFin Ans) :
    ∀ {B : ℕ} (P : DetProtocol Q Ans Out), P.UsesAtMost B →
      ∑ i : I, expHits (S_e i) K₀ P ≤ (B : ℝ) := by
  intro B P
  induction P generalizing B with
  | halt out =>
    intro _; simp [expHits]
  | ask q cont ih =>
    intro hB
    cases B with
    | zero => exact False.elim hB
    | succ b =>
      unfold expHits
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      have hhit_le1 : ∑ i : I, (if S_e i q then (1 : ℝ) else 0) ≤ 1 := by
        by_cases hex : ∃ i₀ : I, S_e i₀ q
        · rcases hex with ⟨i₀, hi₀⟩
          rw [Finset.sum_eq_single i₀]
          · simp [hi₀]
          · intro j _ hne
            have hnj : ¬ S_e j q := fun hj => hdisj q j i₀ hne ⟨hj, hi₀⟩
            simp [hnj]
          · intro h; exact absurd (Finset.mem_univ _) h
        · push Not at hex
          have h0 : ∑ i : I, (if S_e i q then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero (fun i _ => by simp [hex i])
          linarith
      have hcont_le : ∑ a : Ans, ∑ i : I, (K₀ q).prob a * expHits (S_e i) K₀ (cont a) ≤ (b : ℝ) :=
        by
        calc ∑ a : Ans, ∑ i : I, (K₀ q).prob a * expHits (S_e i) K₀ (cont a)
            = ∑ a : Ans, (K₀ q).prob a * ∑ i : I, expHits (S_e i) K₀ (cont a) := by
              apply Finset.sum_congr rfl; intro a _; rw [← Finset.mul_sum]
          _ ≤ ∑ a : Ans, (K₀ q).prob a * (b : ℝ) :=
              Finset.sum_le_sum (fun a _ =>
                mul_le_mul_of_nonneg_left (ih a (hB a)) ((K₀ q).nonneg a))
          _ = (b : ℝ) := by rw [← Finset.sum_mul, (K₀ q).sum_eq_one, one_mul]
      push_cast
      linarith

lemma disjoint_hits_rand_sum_le_budget {I Q Ans Out : Type*} [Fintype I] [Fintype Ans] {B : ℕ}
    (S_e : I → Q → Prop)
    (hdisj : ∀ q (i j : I), i ≠ j → ¬ (S_e i q ∧ S_e j q))
    (K₀ : Q → PMFFin Ans) (π : RandProtocol Q Ans Out B) :
    ∑ i : I, expHitsRand (S_e i) K₀ π ≤ (B : ℝ) := by
  unfold expHitsRand
  rw [Finset.sum_comm]
  calc ∑ j : Fin π.numCoins, ∑ i : I, π.weights.prob j * expHits (S_e i) K₀ (π.tree j)
      = ∑ j : Fin π.numCoins, π.weights.prob j * ∑ i : I, expHits (S_e i) K₀ (π.tree j) := by
        apply Finset.sum_congr rfl; intro j _; rw [← Finset.mul_sum]
    _ ≤ ∑ j : Fin π.numCoins, π.weights.prob j * (B : ℝ) :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
          (disjoint_hits_sum_le_budget S_e hdisj K₀ (π.tree j) (π.hBudget j)) (π.weights.nonneg j))
    _ = (B : ℝ) := by rw [← Finset.sum_mul, π.weights.sum_eq_one, one_mul]

/-! ### Unified Bridge-Family Lower Bound Engine & Small/Bipartite-Star Families (L5.5 & Thm B3) -/

lemma extractPrimary_family_singleton {n : ℕ} (S : Finset (Fin n)) :
    extractPrimary .familySet ({S} : Finset (Finset (Fin n))) = some S := by
  dsimp only [extractPrimary]
  have hne : ({S} : Finset (Finset (Fin n))).Nonempty := Finset.singleton_nonempty S
  rw [dite_eq_left hne]
  congr 1
  exact Finset.mem_singleton.mp hne.choose_spec

lemma extractPrimary_family_empty {n : ℕ} :
    extractPrimary .familySet (∅ : Finset (Finset (Fin n))) = none := by
  dsimp only [extractPrimary]
  rw [dite_eq_right Finset.not_nonempty_empty]

/-- Generic adaptive TV + KL lower-bound engine for any zero-leakage bridge family `{H_e}_{e ∈ I}`
over a base graph `H₀`. -/
theorem bridge_family_lower_bound (mode : OracleMode) {n m₀ m₁ : ℕ}
    {X Y : Fin n}
    {I : Type*} [Fintype I] (ep : I → Pair n) (hep : Function.Injective ep)
    (H₀ : CausalDAG n m₀) (hnoYX₀ : ¬ Reaches H₀.edge (Sum.inl Y) (Sum.inl X))
    (H : I → CausalDAG n m₁) (hnoYX : ∀ i, ¬ Reaches (H i).edge (Sum.inl Y) (Sum.inl X))
    (hA₀ : ∃ S, IsValidAdjSet H₀ X Y S) (hA₁ : ∀ i, ¬ ∃ S, IsValidAdjSet (H i) X Y S)
    (hdiff : ∀ i q, q.pair = ep i →
      MinPrimarySets H₀ X Y q = {∅} ∧ MinPrimarySets (H i) X Y q = ∅)
    (hsame : ∀ i q, q.pair ≠ ep i →
      MinPrimarySets (H i) X Y q = MinPrimarySets H₀ X Y q)
    {ε η : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) (_hη0 : 0 ≤ η) (hη1 : η < 1 / 2) {B : ℕ}
    (hach : AchievableModel1 mode n X Y ε η B) :
    ((Fintype.card I : ℝ) * (1 - 2 * η) ≤ (1 - 2 * ε) * (B : ℝ)) ∧
    (0 < ε → 0 < η → (Fintype.card I : ℝ) * dKL η ≤ dKL ε * (B : ℝ)) := by
  rcases hach with ⟨π, hπ⟩
  let O₀ : Query n → Answer n mode := fun q =>
    match mode with
    | .familySet => MinPrimarySets H₀ X Y q
    | .singleSet => extractPrimary .familySet (MinPrimarySets H₀ X Y q)
  let O_i : I → Query n → Answer n mode := fun i q =>
    match mode with
    | .familySet => MinPrimarySets (H i) X Y q
    | .singleSet => extractPrimary .familySet (MinPrimarySets (H i) X Y q)
  have hO₀ : IsValidOracle mode H₀ X Y O₀ := by
    cases mode <;> intro q
    · exact extractPrimary_valid .familySet H₀ X Y (fun _ => rfl) q
    · rfl
  have hO_i : ∀ i, IsValidOracle mode (H i) X Y (O_i i) := by
    intro i; cases mode <;> intro q
    · exact extractPrimary_valid .familySet (H i) X Y (fun _ => rfl) q
    · rfl
  let a_blk : Answer n mode := match mode with | .familySet => {∅} | .singleSet => some ∅
  let a_unb : Answer n mode := match mode with | .familySet => ∅ | .singleSet => none
  have hne_ab : a_blk ≠ a_unb := by
    cases mode <;> simp [a_blk, a_unb]
  have hO₀_hit : ∀ i q, q.pair = ep i → O₀ q = a_blk := by
    intro i q hq
    have hd := (hdiff i q hq).1
    cases mode with
    | familySet => exact hd
    | singleSet => dsimp [O₀, a_blk]; rw [hd, extractPrimary_family_singleton]
  have hOi_hit : ∀ i q, q.pair = ep i → O_i i q = a_unb := by
    intro i q hq
    have hd := (hdiff i q hq).2
    cases mode with
    | familySet => exact hd
    | singleSet => dsimp [O_i, a_unb]; rw [hd, extractPrimary_family_empty]
  have hOi_miss : ∀ i q, q.pair ≠ ep i → O_i i q = O₀ q := by
    intro i q hq
    have hs := hsame i q hq
    cases mode with
    | familySet => exact hs
    | singleSet => dsimp [O_i, O₀]; rw [hs]
  -- Shared base channel `K₀` and per-bridge swapped channel `K_e i`
  let K₀ : Query n → PMFFin (Answer n mode) := fun q =>
    if ∃ i : I, q.pair = ep i then
      PMFFin.twoPoint a_blk a_unb hne_ab (1 - ε) (by linarith) (by linarith)
    else PMFFin.dirac (O₀ q)
  let K_e : I → Query n → PMFFin (Answer n mode) := fun i q =>
    if q.pair = ep i then
      PMFFin.twoPoint a_blk a_unb hne_ab ε hε0 (by linarith)
    else K₀ q
  have hN₀ : ObeysModel1 O₀ ε (memNoise K₀) := by
    intro hist q; dsimp [memNoise, K₀]
    by_cases hhit : ∃ i : I, q.pair = ep i
    · rw [ite_eq_left hhit]
      rcases hhit with ⟨i, hi⟩
      rw [hO₀_hit i q hi]
      simp [PMFFin.twoPoint]
    · rw [ite_eq_right hhit]; simp [PMFFin.dirac, hε0]
  have hNe : ∀ i, ObeysModel1 (O_i i) ε (memNoise (K_e i)) := by
    intro i hist q; dsimp [memNoise, K_e]
    by_cases hhit : q.pair = ep i
    · rw [ite_eq_left hhit, hOi_hit i q hhit]
      simp [PMFFin.twoPoint, hne_ab.symm]
    · rw [ite_eq_right hhit, hOi_miss i q hhit]
      exact hN₀ hist q
  -- Protocol performance on `H₀` vs `H i`
  let E₀ : Output n → Prop := Correct H₀ X Y
  have hp₀_ge : 1 - η ≤ evalRand π (memNoise K₀) E₀ :=
    hπ m₀ H₀ hnoYX₀ O₀ hO₀ (memNoise K₀) hN₀
  have hqi_le : ∀ i, evalRand π (memNoise (K_e i)) E₀ ≤ η := by
    intro i
    have hwin_i : 1 - η ≤ evalRand π (memNoise (K_e i)) (Correct (H i) X Y) :=
      hπ m₁ (H i) (hnoYX i) (O_i i) (hO_i i) (memNoise (K_e i)) (hNe i)
    have hle_compl : evalRand π (memNoise (K_e i)) (Correct (H i) X Y) ≤
        evalRand π (memNoise (K_e i)) (fun out => ¬ E₀ out) := by
      apply evalRand_mono
      intro out hci hc0
      rcases hc0 with ⟨_, S, _, hout⟩ | ⟨hnA, _⟩
      · rcases hci with ⟨hA, _⟩ | ⟨_, hnone⟩
        · exact hA₁ i hA
        · rw [hout] at hnone; cases hnone
      · exact hnA hA₀
    linarith [evalRand_add_compl π (memNoise (K_e i)) E₀]
  let S_e : I → Query n → Prop := fun i q => q.pair = ep i
  have hS_disj : ∀ q (i j : I), i ≠ j → ¬ (S_e i q ∧ S_e j q) := by
    intro q i j hne ⟨hi, hj⟩
    exact hne (hep (hi.symm.trans hj))
  have hbudget : ∑ i : I, expHitsRand (S_e i) K₀ π ≤ (B : ℝ) :=
    disjoint_hits_rand_sum_le_budget S_e hS_disj K₀ π
  constructor
  · -- Part 1: TV bound
    have htv_step : ∀ i q, tv (K₀ q) (K_e i q) ≤ (if S_e i q then (1 : ℝ) else 0) * (1 - 2 * ε) :=
      by
      intro i q
      by_cases hq : q.pair = ep i
      · simp only [S_e, hq, ite_true, one_mul]
        have hex : ∃ j : I, q.pair = ep j := ⟨i, hq⟩
        dsimp [tv, K₀, K_e]
        rw [ite_eq_left hex, ite_eq_left hq]
        have hsum : ∑ a : Answer n mode,
            |(PMFFin.twoPoint a_blk a_unb hne_ab (1 - ε) (by linarith) (by linarith)).prob a -
             (PMFFin.twoPoint a_blk a_unb hne_ab ε hε0 (by linarith)).prob a| =
            2 * (1 - 2 * ε) := by
          have hsupp : ∀ a : Answer n mode, a ∉ ({a_blk, a_unb} : Finset (Answer n mode)) →
              |(PMFFin.twoPoint a_blk a_unb hne_ab (1 - ε) (by linarith) (by linarith)).prob a -
               (PMFFin.twoPoint a_blk a_unb hne_ab ε hε0 (by linarith)).prob a| = 0 := by
            intro a ha
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
            simp [PMFFin.twoPoint, ha.1, ha.2]
          rw [← Finset.sum_subset (Finset.subset_univ ({a_blk, a_unb} : Finset _)) (fun a _ ha =>
            hsupp a ha)]
          rw [Finset.sum_pair hne_ab]
          simp only [PMFFin.twoPoint, ite_true, ite_eq_right hne_ab.symm]
          have hpos : 0 ≤ 1 - 2 * ε := by linarith
          rw [show 1 - ε - ε = 1 - 2 * ε by ring, show 1 - (1 - ε) - (1 - ε) = -(1 - 2 * ε) by ring,
              abs_neg, abs_of_nonneg hpos]
          ring
        rw [hsum]; linarith
      · simp only [S_e, hq, ite_false, zero_mul]
        dsimp [tv, K_e]
        rw [ite_eq_right hq]
        simp
    have hper_i : ∀ i : I, 1 - 2 * η ≤ (1 - 2 * ε) * expHitsRand (S_e i) K₀ π := by
      intro i
      have htv := adaptive_tv_rand_bound K₀ (K_e i) (S_e i) (c := 1 - 2 * ε) (by linarith)
        (fun q => by convert htv_step i q) π E₀
      have hdiff_le : evalRand π (memNoise K₀) E₀ - evalRand π (memNoise (K_e i)) E₀ ≤
          |evalRand π (memNoise K₀) E₀ - evalRand π (memNoise (K_e i)) E₀| := le_abs_self _
      linarith [hqi_le i]
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hper_i i)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at hsum
    have h12ε : 0 ≤ 1 - 2 * ε := by linarith
    calc (Fintype.card I : ℝ) * (1 - 2 * η)
        ≤ (1 - 2 * ε) * ∑ i : I, expHitsRand (S_e i) K₀ π := hsum
      _ ≤ (1 - 2 * ε) * (B : ℝ) := mul_le_mul_of_nonneg_left hbudget h12ε
  · -- Part 2: KL bound (`0 < ε`, `0 < η`)
    intro hε_pos hη_pos
    have hsym : ∀ i q a, 0 < (K₀ q).prob a ↔ 0 < (K_e i q).prob a := by
      intro i q a
      dsimp [K_e]
      by_cases hq : q.pair = ep i
      · rw [ite_eq_left hq]
        dsimp [K₀]
        rw [ite_eq_left ⟨i, hq⟩]
        dsimp [PMFFin.twoPoint]
        by_cases ha1 : a = a_blk
        · rw [ite_eq_left ha1, ite_eq_left ha1]; constructor <;> intro _ <;> linarith
        · rw [ite_eq_right ha1, ite_eq_right ha1]
          by_cases ha2 : a = a_unb
          · rw [ite_eq_left ha2, ite_eq_left ha2]; constructor <;> intro _ <;> linarith
          · rw [ite_eq_right ha2, ite_eq_right ha2]
      · rw [ite_eq_right hq]
    have hkl_step : ∀ i q, ∑ a : Answer n mode,
      (K₀ q).prob a * rlog ((K₀ q).prob a / (K_e i q).prob a) ≤
        (if S_e i q then (1 : ℝ) else 0) * dKL ε := by
      intro i q
      by_cases hq : q.pair = ep i
      · simp only [S_e, hq, ite_true, one_mul]
        dsimp [K₀, K_e]
        rw [ite_eq_left ⟨i, hq⟩, ite_eq_left hq]
        have hsupp : ∀ a : Answer n mode, a ∉ ({a_blk, a_unb} : Finset (Answer n mode)) →
            (PMFFin.twoPoint a_blk a_unb hne_ab (1 - ε) (by linarith) (by linarith)).prob a *
              rlog ((PMFFin.twoPoint a_blk a_unb hne_ab (1 - ε) (by linarith) (by
                linarith)).prob a /
                (PMFFin.twoPoint a_blk a_unb hne_ab ε hε0 (by linarith)).prob a) = 0 := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
          simp [PMFFin.twoPoint, ha.1, ha.2]
        rw [← Finset.sum_subset (Finset.subset_univ ({a_blk, a_unb} : Finset _)) (fun a _ ha =>
          hsupp a ha)]
        rw [Finset.sum_pair hne_ab]
        simp only [PMFFin.twoPoint, ite_true, ite_eq_right hne_ab.symm]
        have h1e : 1 - (1 - ε) = ε := by ring
        rw [h1e]
        have hkl_eq := kl0_symm_eq_dKL hε_pos (by linarith : ε < 1)
        unfold kl0 at hkl_eq
        rw [h1e] at hkl_eq
        linarith
      · simp only [S_e, hq, ite_false, zero_mul]
        dsimp [K_e]
        rw [ite_eq_right hq]
        have hzero : ∑ a : Answer n mode,
          (K₀ q).prob a * rlog ((K₀ q).prob a / (K₀ q).prob a) = 0 := by
          apply Finset.sum_eq_zero; intro a _
          by_cases h0 : (K₀ q).prob a = 0
          · rw [h0, zero_mul]
          · rw [div_self h0, rlog_one, mul_zero]
        linarith
    have hper_i : ∀ i : I, dKL η ≤ dKL ε * expHitsRand (S_e i) K₀ π := by
      intro i
      have hp0_pos : 0 < evalRand π (memNoise K₀) E₀ := by linarith
      have hqi_pos : 0 < evalRand π (memNoise (K_e i)) E₀ :=
        (same_support_evalRand K₀ (K_e i) (hsym i) π E₀).mp hp0_pos
      have hqi_compl_pos : 0 < evalRand π (memNoise (K_e i)) (fun out => ¬ E₀ out) := by
        linarith [hqi_le i, evalRand_add_compl π (memNoise (K_e i)) E₀]
      have hp0_compl_pos : 0 < evalRand π (memNoise K₀) (fun out => ¬ E₀ out) :=
        (same_support_evalRand K₀ (K_e i) (hsym i) π (fun out => ¬ E₀ out)).mpr hqi_compl_pos
      have hp0_lt1 : evalRand π (memNoise K₀) E₀ < 1 := by
        linarith [evalRand_add_compl π (memNoise K₀) E₀]
      have hmono := kl0_mono_bregman hqi_pos (hqi_le i) hη1 hp₀_ge hp0_lt1
      have hkl := adaptive_kl_rand_bound K₀ (K_e i) (hsym i) (S_e i) (D := dKL ε)
        (le_of_lt (dKL_pos hε_pos hε1)) (fun q => by convert hkl_step i q) π E₀
      exact le_trans hmono hkl
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hper_i i)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at hsum
    calc (Fintype.card I : ℝ) * dKL η
        ≤ dKL ε * ∑ i : I, expHitsRand (S_e i) K₀ π := hsum
      _ ≤ dKL ε * (B : ℝ) := mul_le_mul_of_nonneg_left hbudget (le_of_lt (dKL_pos hε_pos hε1))

/-! ### Small Bridge Pair (`n ≥ 2`, `M = 1`): `smallBaseDAG` vs `smallUnadjDAG` -/

section SmallBridgePair

variable {n : ℕ} {X Y : Fin n} (hXY : X ≠ Y)

/-- Auxiliary definition `smallBaseDAG`. -/
def smallBaseDAG : CausalDAG n 0 where
  edgeSet := fun a => Set.ofPred fun b =>
    match a, b with
    | Sum.inl u, Sum.inl v => u = X ∧ v = Y
    | _, _ => False
  topo := fun a =>
    match a with
    | Sum.inr i => Fin.elim0 i
    | Sum.inl v => if v = X then 1 else if v = Y then 2 else 0
  acyclic := by
    intro a b hab
    cases a with
    | inr i => exact Fin.elim0 i
    | inl u =>
      cases b with
      | inr i => exact Fin.elim0 i
      | inl v =>
        rcases hab with ⟨rfl, rfl⟩
        simp [hXY.symm]

/-- Auxiliary definition `smallUnadjDAG`. -/
def smallUnadjDAG : CausalDAG n 1 where
  edgeSet := fun a => Set.ofPred fun b =>
    match a, b with
    | Sum.inl u, Sum.inl v => u = X ∧ v = Y
    | Sum.inr _, Sum.inl v => v = X ∨ v = Y
    | _, _ => False
  topo := fun a =>
    match a with
    | Sum.inr _ => 0
    | Sum.inl v => if v = X then 1 else if v = Y then 2 else 0
  acyclic := by
    intro a b hab
    cases a with
    | inr _ =>
      cases b with
      | inr _ => exact False.elim hab
      | inl v => rcases hab with rfl | rfl <;> simp [hXY.symm]
    | inl u =>
      cases b with
      | inr _ => exact False.elim hab
      | inl v => rcases hab with ⟨rfl, rfl⟩; simp [hXY.symm]

/-- Auxiliary definition `pairXY`. -/
def pairXY : Pair n :=
  if h : X < Y then ⟨X, Y, h⟩ else ⟨Y, X, lt_of_le_of_ne (not_lt.mp h) hXY.symm⟩

lemma pairXY_eq_iff (p : Pair n) :
    p = pairXY hXY ↔ (p.fst = X ∧ p.snd = Y) ∨ (p.fst = Y ∧ p.snd = X) := by
  constructor
  · rintro rfl
    dsimp [pairXY]; split_ifs
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · intro h
    cases p with | mk a b hab =>
    dsimp only at h
    dsimp only [pairXY]
    split_ifs with hlt
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd hab (not_lt.mpr (le_of_lt hlt))
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hab hlt
      · rfl

lemma smallBaseDAG_no_Y_to_X : ¬ Reaches (smallBaseDAG hXY).edge (Sum.inl Y) (Sum.inl X) := by
  intro h; have hle :=
    reaches_topo_le (smallBaseDAG hXY).acyclic h; simp [smallBaseDAG, hXY.symm] at hle

lemma smallUnadjDAG_no_Y_to_X : ¬ Reaches (smallUnadjDAG hXY).edge (Sum.inl Y) (Sum.inl X) := by
  intro h; have hle :=
    reaches_topo_le (smallUnadjDAG hXY).acyclic h; simp [smallUnadjDAG, hXY.symm] at hle

lemma smallBaseDAG_valid_empty : IsValidAdjSet (smallBaseDAG hXY) X Y ∅ := by
  refine ⟨by simp, by simp, fun _ h => absurd h (Finset.notMem_empty _), ?_⟩
  intro w _ _
  cases w with
  | nil => exact hXY rfl
  | @cons _ mid _ h1 _ =>
    rcases h1 with ⟨he, hnot⟩ | ⟨he, hnot⟩
    · cases mid with
      | inr i => exact Fin.elim0 i
      | inl mv =>
        rcases he with ⟨_, rfl⟩
        exact hnot ⟨rfl, ⟨fun h => hXY (Sum.inl.inj h).symm,
          Relation.ReflTransGen.single ⟨rfl, rfl⟩, Relation.ReflTransGen.refl⟩⟩
    · cases mid with
      | inr i => exact Fin.elim0 i
      | inl mv => exact hXY he.2

lemma smallUnadjDAG_not_adjustable : ¬ ∃ S, IsValidAdjSet (smallUnadjDAG hXY) X Y S := by
  rintro ⟨S, hS⟩
  have he1 : pbdRel (smallUnadjDAG hXY) X Y (Sum.inr 0) (Sum.inl X) :=
    ⟨Or.inl rfl, fun h => by cases h.1⟩
  have he2 : pbdRel (smallUnadjDAG hXY) X Y (Sum.inr 0) (Sum.inl Y) :=
    ⟨Or.inr rfl, fun h => by cases h.1⟩
  let w : DAGWalk (pbdRel (smallUnadjDAG hXY) X Y) (Sum.inl X) (Sum.inl Y) :=
    .cons (Or.inr he1) (.cons (Or.inl he2) .nil)
  have hsimp : w.IsSimple := by simp [w, DAGWalk.IsSimple, DAGWalk.support, hXY]
  have hopen : IsAncOpen (pbdRel (smallUnadjDAG hXY) X Y) (obsSet S) w := by
    dsimp [w, IsAncOpen, DAGWalk.IsOpenWith]
    have hnc : ¬ (pbdRel (smallUnadjDAG hXY) X Y (Sum.inl X) (Sum.inr 0) ∧
        pbdRel (smallUnadjDAG hXY) X Y (Sum.inl Y) (Sum.inr 0)) :=
      fun hc => acyclic_asymm (pbdRel_acyclic _ X Y) he1 hc.1
    rw [ite_eq_right hnc]; exact ⟨inr_not_mem_obsSet, trivial⟩
  exact hS.2.2.2 w hsimp hopen

lemma smallBaseDAG_minPrimarySets (q : Query n) :
    MinPrimarySets (smallBaseDAG hXY) X Y q = {∅} := by
  have hnoarc : ∀ {P Q : Fin n} (hPQ : P ≠ Q) (T : Finset (Fin n)),
      ¬ HasConfoundingArc (smallBaseDAG hXY) P Q T := by
    intro P Q hPQ T harc
    rcases confoundingArc_exists_branch_peak (smallBaseDAG hXY) hPQ harc with
      ⟨c, a₁, b₁, _, hca, hcb, hab₁, _, _⟩
    cases c with
    | inr i => exact Fin.elim0 i
    | inl cv =>
      cases a₁ with
      | inr i => exact Fin.elim0 i
      | inl va =>
        cases b₁ with
        | inr i => exact Fin.elim0 i
        | inl vb =>
          rcases hca with ⟨_, rfl⟩
          rcases hcb with ⟨_, rfl⟩
          exact hab₁ rfl
  ext C
  rw [mem_minPrimarySets, Finset.mem_singleton]
  have h0adm : IsAdmissibleBlocker (smallBaseDAG hXY) X Y q ∅ :=
    ⟨Finset.disjoint_empty_left _, hnoarc (ne_of_lt q.pair.hlt) _⟩
  constructor
  · rintro ⟨_, hmin⟩
    by_contra hne
    exact hmin ∅ (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset C, Ne.symm hne⟩) h0adm
  · rintro rfl
    exact ⟨h0adm, fun C' hss _ => Finset.not_ssubset_empty C' hss⟩

lemma smallUnadjDAG_minPrimarySets (q : Query n) :
    (q.pair = pairXY hXY → MinPrimarySets (smallUnadjDAG hXY) X Y q = ∅) ∧
    (q.pair ≠ pairXY hXY → MinPrimarySets (smallUnadjDAG hXY) X Y q = {∅}) := by
  have harc_iff : ∀ {P Q : Fin n} (hPQ : P ≠ Q) (T : Finset (Fin n)),
      HasConfoundingArc (smallUnadjDAG hXY) P Q T ↔ (P = X ∧ Q = Y) ∨ (P = Y ∧ Q = X) := by
    intro P Q hPQ T
    have hstep : ∀ {u t : Fin n} {Obs : Set (Fin n ⊕ Fin 1)},
        DirPathAvoid (smallUnadjDAG hXY).edge Obs (Sum.inl u) (Sum.inl t) → u = X ∧ t = Y := by
      intro u t Obs ⟨w, hlw, hfw, _, _⟩
      cases w with
      | nil => exact absurd hlw (Nat.lt_irrefl 0)
      | @cons _ mid _ _ rest =>
        cases mid with
        | inr _ => exact False.elim hfw.1
        | inl m₁ =>
          rcases hfw.1 with ⟨huX, hmY⟩
          subst m₁
          cases rest with
          | nil => exact ⟨huX, rfl⟩
          | @cons _ m₂ _ _ _ =>
            cases m₂ with
            | inr _ => exact False.elim hfw.2.1
            | inl _ => exact absurd hfw.2.1.1 hXY.symm
    constructor
    · intro harc
      rcases confoundingArc_exists_branch_peak (smallUnadjDAG hXY) hPQ harc with
        ⟨c, a₁, b₁, _, hca, hcb, hab₁, ha_path, hb_path⟩
      cases c with
      | inl cv =>
        cases a₁ with | inr _ => exact False.elim hca | inl va =>
        cases b₁ with | inr _ => exact False.elim hcb | inl vb =>
        rcases hca with ⟨_, rfl⟩; rcases hcb with ⟨_, rfl⟩; exact absurd rfl hab₁
      | inr lu =>
        cases a₁ with | inr _ => exact False.elim hca | inl va =>
        cases b₁ with | inr _ => exact False.elim hcb | inl vb =>
        have hva : va = X ∨ va = Y := hca
        have hvb : vb = X ∨ vb = Y := hcb
        rcases hva with hva | hva <;> rcases hvb with hvb | hvb
        · subst va; subst vb; exact absurd rfl hab₁
        · subst va; subst vb
          have hQY : Q = Y := by
            rcases hb_path with h | hdp
            · exact (Sum.inl.inj h).symm
            · exact absurd (hstep hdp).1 hXY.symm
          rcases ha_path with h | hdp
          · exact Or.inl ⟨(Sum.inl.inj h).symm, hQY⟩
          · exact absurd ((hstep hdp).2.trans hQY.symm) hPQ
        · subst va; subst vb
          have hPY : P = Y := by
            rcases ha_path with h | hdp
            · exact (Sum.inl.inj h).symm
            · exact absurd (hstep hdp).1 hXY.symm
          rcases hb_path with h | hdp
          · exact Or.inr ⟨hPY, (Sum.inl.inj h).symm⟩
          · exact absurd (hPY.trans (hstep hdp).2.symm) hPQ
        · subst va; subst vb; exact absurd rfl hab₁
    · rintro (⟨hP, hQ⟩ | ⟨hP, hQ⟩)
      · subst P; subst Q
        have he1 : (smallUnadjDAG hXY).edge (Sum.inr 0) (Sum.inl X) := Or.inl rfl
        have he2 : (smallUnadjDAG hXY).edge (Sum.inr 0) (Sum.inl Y) := Or.inr rfl
        exact ⟨Sum.inr 0,
          ⟨.cons (Or.inl he1) .nil, Nat.succ_pos 0, ⟨he1, trivial⟩, inr_not_mem_obsSet, trivial⟩,
          ⟨.cons (Or.inl he2) .nil, Nat.succ_pos 0, ⟨he2, trivial⟩, inr_not_mem_obsSet, trivial⟩⟩
      · subst P; subst Q
        have he1 : (smallUnadjDAG hXY).edge (Sum.inr 0) (Sum.inl Y) := Or.inr rfl
        have he2 : (smallUnadjDAG hXY).edge (Sum.inr 0) (Sum.inl X) := Or.inl rfl
        exact ⟨Sum.inr 0,
          ⟨.cons (Or.inl he1) .nil, Nat.succ_pos 0, ⟨he1, trivial⟩, inr_not_mem_obsSet, trivial⟩,
          ⟨.cons (Or.inl he2) .nil, Nat.succ_pos 0, ⟨he2, trivial⟩, inr_not_mem_obsSet, trivial⟩⟩
  constructor
  · intro hpair
    apply Finset.eq_empty_of_forall_notMem
    intro C hC
    apply ((mem_minPrimarySets _ X Y).mp hC).1.2
    rw [harc_iff (ne_of_lt q.pair.hlt)]
    exact (pairXY_eq_iff hXY q.pair).mp hpair
  · intro hne
    have hnoarc : ∀ T, ¬ HasConfoundingArc (smallUnadjDAG hXY) q.pair.fst q.pair.snd T := by
      intro T harc
      exact hne ((pairXY_eq_iff hXY q.pair).mpr ((harc_iff (ne_of_lt q.pair.hlt) T).mp harc))
    ext C
    rw [mem_minPrimarySets, Finset.mem_singleton]
    have h0adm : IsAdmissibleBlocker (smallUnadjDAG hXY) X Y q ∅ :=
      ⟨Finset.disjoint_empty_left _, hnoarc _⟩
    constructor
    · rintro ⟨_, hmin⟩
      by_contra hCne
      exact hmin ∅ (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset C, Ne.symm hCne⟩) h0adm
    · rintro rfl
      exact ⟨h0adm, fun C' hss _ => Finset.not_ssubset_empty C' hss⟩

end SmallBridgePair

/-! ### Lemma L5.5: Bipartite-Star Bridge Family (`n ≥ 4`, `M(n) = ⌊(n-2)²/4⌋`) -/

section BipartiteStarBridge

/-- Auxiliary definition `bridgeP`. -/
def bridgeP (n : ℕ) : ℕ := (n - 2) / 2
/-- Auxiliary definition `bridgeQ`. -/
def bridgeQ (n : ℕ) : ℕ := (n - 2) - (n - 2) / 2

lemma bridgeP_add_bridgeQ (n : ℕ) : bridgeP n + bridgeQ n = n - 2 := by
  unfold bridgeP bridgeQ; omega

lemma bridgeP_mul_bridgeQ (n : ℕ) : bridgeP n * bridgeQ n = (n - 2) ^ 2 / 4 := by
  unfold bridgeP bridgeQ
  set d := n - 2
  set p := d / 2
  set q := d - p
  have hmod : d % 2 = 0 ∨ d % 2 = 1 := Nat.mod_two_eq_zero_or_one d
  rcases hmod with h0 | h1
  · have hd : d = 2 * p := by omega
    have hq : q = p := by omega
    have hsq : d ^ 2 = 4 * (p * q) := by rw [hd, hq]; ring
    omega
  · have hd : d = 2 * p + 1 := by omega
    have hq : q = p + 1 := by omega
    have hsq : d ^ 2 = 4 * (p * q) + 1 := by rw [hd, hq]; ring
    omega

variable {n : ℕ} {X Y : Fin n} (hXY : X ≠ Y)

/-- Auxiliary definition `bridgeA`. -/
noncomputable def bridgeA (i : Fin (bridgeP n)) : Fin n :=
  (otherEquiv hXY ⟨i.val, by have := bridgeP_add_bridgeQ n; omega⟩).val

/-- Auxiliary definition `bridgeB`. -/
noncomputable def bridgeB (j : Fin (bridgeQ n)) : Fin n :=
  (otherEquiv hXY ⟨bridgeP n + j.val, by have := bridgeP_add_bridgeQ n; omega⟩).val

lemma bridgeA_ne_X (i : Fin (bridgeP n)) : bridgeA hXY i ≠ X :=
  (mem_otherVerts.mp (otherEquiv hXY _).property).1
lemma bridgeA_ne_Y (i : Fin (bridgeP n)) : bridgeA hXY i ≠ Y :=
  (mem_otherVerts.mp (otherEquiv hXY _).property).2
lemma bridgeB_ne_X (j : Fin (bridgeQ n)) : bridgeB hXY j ≠ X :=
  (mem_otherVerts.mp (otherEquiv hXY _).property).1
lemma bridgeB_ne_Y (j : Fin (bridgeQ n)) : bridgeB hXY j ≠ Y :=
  (mem_otherVerts.mp (otherEquiv hXY _).property).2

lemma bridgeA_inj : Function.Injective (bridgeA hXY) := by
  intro i₁ i₂ h
  have heq := (otherEquiv hXY).injective (Subtype.ext h)
  exact Fin.ext (by simpa using congrArg Fin.val heq)

lemma bridgeB_inj : Function.Injective (bridgeB hXY) := by
  intro j₁ j₂ h
  have heq := (otherEquiv hXY).injective (Subtype.ext h)
  have hv := congrArg Fin.val heq
  dsimp at hv
  exact Fin.ext (by omega)

lemma bridgeA_ne_B (i : Fin (bridgeP n)) (j : Fin (bridgeQ n)) :
    bridgeA hXY i ≠ bridgeB hXY j := by
  intro h
  have heq := (otherEquiv hXY).injective (Subtype.ext h)
  have hv := congrArg Fin.val heq
  dsimp at hv
  omega

lemma otherVerts_eq_bridgeA_or_bridgeB {v : Fin n} (hv : v ∈ otherVerts X Y) :
    (∃ i : Fin (bridgeP n), v = bridgeA hXY i) ∨ (∃ j : Fin (bridgeQ n), v = bridgeB hXY j) := by
  set idx := (otherEquiv hXY).symm ⟨v, hv⟩
  have hval : (otherEquiv hXY idx).val = v :=
    congrArg Subtype.val ((otherEquiv hXY).apply_symm_apply ⟨v, hv⟩)
  by_cases hlt : idx.val < bridgeP n
  · refine Or.inl ⟨⟨idx.val, hlt⟩, ?_⟩
    unfold bridgeA
    rw [← hval]
  · refine Or.inr ⟨⟨idx.val - bridgeP n, by have := bridgeP_add_bridgeQ n; omega⟩, ?_⟩
    unfold bridgeB
    symm
    trans (otherEquiv hXY idx).val
    · congr 1; apply congrArg (otherEquiv hXY); apply Fin.ext; dsimp; omega
    · exact hval

/-- Auxiliary definition `bridgeUX`. -/
def bridgeUX (i : Fin (bridgeP n)) : Fin (bridgeP n + bridgeQ n + 1) :=
  ⟨i.val, by omega⟩
/-- Auxiliary definition `bridgeUY`. -/
def bridgeUY (j : Fin (bridgeQ n)) : Fin (bridgeP n + bridgeQ n + 1) :=
  ⟨bridgeP n + j.val, by omega⟩
/-- Auxiliary definition `bridgeUbr`. -/
def bridgeUbr (n : ℕ) : Fin (bridgeP n + bridgeQ n + 1) :=
  ⟨bridgeP n + bridgeQ n, by omega⟩

/-- Unified bipartite-star DAG family: `opt = none` is base `H₀`; `opt = some (i₀, j₀)` adds
bridge `U_br → A_{i₀}, B_{j₀}`. -/
noncomputable def bridgeDAG (opt : Option (Fin (bridgeP n) × Fin (bridgeQ n))) :
    CausalDAG n (bridgeP n + bridgeQ n + 1) where
  edgeSet := fun a => Set.ofPred fun b =>
    match a, b with
    | Sum.inl u, Sum.inl v =>
        (u = X ∧ v = Y) ∨
        (∃ i : Fin (bridgeP n), u = bridgeA hXY i ∧ v = Y) ∨
        (∃ j : Fin (bridgeQ n), u = bridgeB hXY j ∧ v = X)
    | Sum.inr lu, Sum.inl v =>
        (∃ i : Fin (bridgeP n), lu = bridgeUX i ∧ (v = X ∨ v = bridgeA hXY i)) ∨
        (∃ j : Fin (bridgeQ n), lu = bridgeUY j ∧ (v = Y ∨ v = bridgeB hXY j)) ∨
        (∃ i₀ j₀, opt = some (i₀, j₀) ∧ lu = bridgeUbr n ∧
          (v = bridgeA hXY i₀ ∨ v = bridgeB hXY j₀))
    | _, _ => False
  topo := fun a =>
    match a with
    | Sum.inr _ => 0
    | Sum.inl v => if v = X then 2 else if v = Y then 3 else 1
  acyclic := by
    intro a b hab
    cases a with
    | inr _ =>
      cases b with
      | inr _ => exact False.elim hab
      | inl v =>
        rcases hab with ⟨i, _, rfl | rfl⟩ | ⟨j, _, rfl | rfl⟩ | ⟨i₀, j₀, _, _, rfl | rfl⟩ <;>
          simp [hXY.symm, bridgeA_ne_X hXY, bridgeA_ne_Y hXY, bridgeB_ne_X hXY, bridgeB_ne_Y hXY]
    | inl u =>
      cases b with
      | inr _ => exact False.elim hab
      | inl v =>
        rcases hab with ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨j, rfl, rfl⟩ <;>
          simp [hXY.symm, bridgeA_ne_X hXY, bridgeA_ne_Y hXY, bridgeB_ne_X hXY, bridgeB_ne_Y hXY]

/-- Auxiliary definition `bridgePair`. -/
noncomputable def bridgePair (e : Fin (bridgeP n) × Fin (bridgeQ n)) : Pair n :=
  if h : bridgeA hXY e.1 < bridgeB hXY e.2 then
    ⟨bridgeA hXY e.1, bridgeB hXY e.2, h⟩
  else
    ⟨bridgeB hXY e.2, bridgeA hXY e.1,
      lt_of_le_of_ne (not_lt.mp h) (bridgeA_ne_B hXY e.1 e.2).symm⟩

lemma bridgePair_eq_iff (p : Pair n) (i₀ : Fin (bridgeP n)) (j₀ : Fin (bridgeQ n)) :
    p = bridgePair hXY (i₀, j₀) ↔
      (p.fst = bridgeA hXY i₀ ∧ p.snd = bridgeB hXY j₀) ∨
      (p.fst = bridgeB hXY j₀ ∧ p.snd = bridgeA hXY i₀) := by
  constructor
  · rintro rfl; dsimp [bridgePair]; split_ifs
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · intro h
    cases p with | mk a b hab =>
    dsimp only at h
    dsimp only [bridgePair]
    split_ifs with hlt
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd hab (not_lt.mpr (le_of_lt hlt))
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hab hlt
      · rfl

lemma bridgePair_inj : Function.Injective (bridgePair hXY) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have hiff := (bridgePair_eq_iff hXY (bridgePair hXY (i₁, j₁)) i₂ j₂).mp h
  have h1 := (bridgePair_eq_iff hXY (bridgePair hXY (i₁, j₁)) i₁ j₁).mp rfl
  rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases hiff with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
  · exact Prod.ext (bridgeA_inj hXY (ha1.symm.trans ha2)) (bridgeB_inj hXY (hb1.symm.trans hb2))
  · exact absurd (ha1.symm.trans ha2) (bridgeA_ne_B hXY i₁ j₂)
  · exact absurd (ha2.symm.trans ha1) (bridgeA_ne_B hXY i₂ j₁)
  · exact Prod.ext (bridgeA_inj hXY (hb1.symm.trans hb2)) (bridgeB_inj hXY (ha1.symm.trans ha2))

lemma bridgeDAG_no_Y_to_X (opt : Option (Fin (bridgeP n) × Fin (bridgeQ n))) :
    ¬ Reaches (bridgeDAG hXY opt).edge (Sum.inl Y) (Sum.inl X) := by
  intro h; have hle :=
    reaches_topo_le (bridgeDAG hXY opt).acyclic h; simp [bridgeDAG, hXY.symm] at hle

lemma bridgeDAG_descXY (opt : Option (Fin (bridgeP n) × Fin (bridgeQ n))) (v : Fin n) :
    v ∈ descXY (bridgeDAG hXY opt) X Y ↔ v = X ∨ v = Y := by
  rw [mem_descXY]
  constructor
  · rintro (hXv | hYv)
    · have hle := reaches_topo_le (bridgeDAG hXY opt).acyclic hXv
      by_cases hvX : v = X; · exact Or.inl hvX
      by_cases hvY : v = Y; · exact Or.inr hvY
      simp [bridgeDAG, hvX, hvY] at hle
    · have hle := reaches_topo_le (bridgeDAG hXY opt).acyclic hYv
      by_cases hvX : v = X; · exact Or.inl hvX
      by_cases hvY : v = Y; · exact Or.inr hvY
      simp [bridgeDAG, hvX, hvY, hXY.symm] at hle
  · rintro (rfl | rfl)
    · exact Or.inl Relation.ReflTransGen.refl
    · exact Or.inr Relation.ReflTransGen.refl


end BipartiteStarBridge
end AdaptiveKLAndBridges
end SolveAll.RobustConfounderSelectionElicitation

end

end Papers.robust_confounder_elicitation
