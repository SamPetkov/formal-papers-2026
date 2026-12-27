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

public import Papers.robust_confounder_elicitation.Part03

/-!
# Robust Confounder Selection Under Imperfect Primary-Set Elicitation: Sharp Thresholds and
Adaptive Query Complexity (Part 4)

Part 4 of 10 of the Lean 4 formalization of Hexagon `2612.01047v1`.
-/

namespace Papers.robust_confounder_elicitation

@[expose] public section

open scoped BigOperators

namespace SolveAll.RobustConfounderSelectionElicitation
section NoisyProtocols
section EvalProbBasic
variable {Q Ans Out : Type*} [Fintype Ans]

lemma evalProb_mono (P : DetProtocol Q Ans Out) (N : NoiseKernel Q Ans)
    {E₁ E₂ : Out → Prop} (h : ∀ x, E₁ x → E₂ x) :
    evalProb P N E₁ ≤ evalProb P N E₂ := evalProbAt_mono [] P N h

lemma evalRand_nonneg {B : ℕ} (π : RandProtocol Q Ans Out B) (N : NoiseKernel Q Ans) (E : Out →
  Prop) :
    0 ≤ evalRand π N E :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (π.weights.nonneg i) (evalProb_nonneg _ _ _))

lemma evalRand_le_one {B : ℕ} (π : RandProtocol Q Ans Out B) (N : NoiseKernel Q Ans) (E : Out →
  Prop) :
    evalRand π N E ≤ 1 := by
  unfold evalRand
  calc ∑ i : Fin π.numCoins, π.weights.prob i * evalProb (π.tree i) N E
      ≤ ∑ i : Fin π.numCoins, π.weights.prob i * 1 := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (evalProb_le_one _ _ _) (π.weights.nonneg i)
    _ = 1 := by simp [π.weights.sum_eq_one]

lemma evalRand_add_compl {B : ℕ} (π : RandProtocol Q Ans Out B) (N : NoiseKernel Q Ans) (E : Out →
  Prop) :
    evalRand π N E + evalRand π N (fun x => ¬ E x) = 1 := by
  unfold evalRand
  rw [← Finset.sum_add_distrib]
  calc ∑ i : Fin π.numCoins, (π.weights.prob i * evalProb (π.tree i) N E +
          π.weights.prob i * evalProb (π.tree i) N (fun x => ¬ E x))
      = ∑ i : Fin π.numCoins, π.weights.prob i * 1 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← mul_add, evalProb_add_compl]
    _ = 1 := by simp [π.weights.sum_eq_one]

lemma evalRand_mono {B : ℕ} (π : RandProtocol Q Ans Out B) (N : NoiseKernel Q Ans)
    {E₁ E₂ : Out → Prop} (h : ∀ x, E₁ x → E₂ x) :
    evalRand π N E₁ ≤ evalRand π N E₂ :=
  Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (evalProb_mono _ _ h) (π.weights.nonneg i))

open Classical in
lemma disjoint_evalProbAt_sum_le_one {ι : Type*} (s : Finset ι) (E : ι → Out → Prop)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ out, ¬ (E i out ∧ E j out))
    (hist : List (Q × Ans)) (P : DetProtocol Q Ans Out) (N : NoiseKernel Q Ans) :
    ∑ i ∈ s, evalProbAt hist P N (E i) ≤ 1 := by
  induction P generalizing hist with
  | halt out =>
    unfold evalProbAt
    by_cases hex : ∃ i ∈ s, E i out
    · rcases hex with ⟨i₀, hi₀, hE₀⟩
      have hsum : ∑ i ∈ s, (if E i out then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single i₀]
        · simp [hE₀]
        · intro i hi hne
          have hnot : ¬ E i out := fun hEi => hdisj i hi i₀ hi₀ hne out ⟨hEi, hE₀⟩
          simp [hnot]
        · intro h; exact absurd hi₀ h
      linarith
    · push Not at hex
      have hsum : ∑ i ∈ s, (if E i out then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero (fun i hi => by simp [hex i hi])
      linarith
  | ask q cont ih =>
    unfold evalProbAt
    rw [Finset.sum_comm]
    calc ∑ a : Ans, ∑ i ∈ s, (N hist q).prob a * evalProbAt ((q, a) :: hist) (cont a) N (E i)
        = ∑ a : Ans, (N hist q).prob a * ∑ i ∈ s, evalProbAt ((q, a) :: hist) (cont a) N (E i) := by
          apply Finset.sum_congr rfl; intro a _; rw [← Finset.mul_sum]
      _ ≤ ∑ a : Ans, (N hist q).prob a * 1 := by
          apply Finset.sum_le_sum; intro a _
          exact mul_le_mul_of_nonneg_left (ih a ((q, a) :: hist)) ((N hist q).nonneg a)
      _ = 1 := by simp [(N hist q).sum_eq_one]

lemma disjoint_evalRand_sum_le_one {ι : Type*} {B : ℕ} (s : Finset ι) (E : ι → Out → Prop)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ out, ¬ (E i out ∧ E j out))
    (π : RandProtocol Q Ans Out B) (N : NoiseKernel Q Ans) :
    ∑ i ∈ s, evalRand π N (E i) ≤ 1 := by
  unfold evalRand
  rw [Finset.sum_comm]
  calc ∑ c : Fin π.numCoins, ∑ i ∈ s, π.weights.prob c * evalProb (π.tree c) N (E i)
      = ∑ c : Fin π.numCoins, π.weights.prob c * ∑ i ∈ s, evalProb (π.tree c) N (E i) := by
        apply Finset.sum_congr rfl; intro c _; rw [← Finset.mul_sum]
    _ ≤ ∑ c : Fin π.numCoins, π.weights.prob c * 1 := by
        apply Finset.sum_le_sum; intro c _
        exact mul_le_mul_of_nonneg_left (disjoint_evalProbAt_sum_le_one s E hdisj [] _ N)
          (π.weights.nonneg c)
    _ = 1 := by simp [π.weights.sum_eq_one]

/-- Lemma L3.1(3): Pigeonhole lower bound from `M` pairwise-disjoint winning events sharing one
kernel. -/
lemma pigeonhole_lower_bound {ι : Type*} {B : ℕ} (s : Finset ι) (hne : s.Nonempty)
    (E : ι → Out → Prop)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ out, ¬ (E i out ∧ E j out))
    (π : RandProtocol Q Ans Out B) (N : NoiseKernel Q Ans) {η : ℝ}
    (hwin : ∀ i ∈ s, 1 - η ≤ evalRand π N (E i)) :
    1 - (s.card : ℝ)⁻¹ ≤ η := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hsum : (s.card : ℝ) * (1 - η) ≤ 1 := by
    calc (s.card : ℝ) * (1 - η)
        = ∑ _i ∈ s, (1 - η) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ s, evalRand π N (E i) := Finset.sum_le_sum hwin
      _ ≤ 1 := disjoint_evalRand_sum_le_one s E hdisj π N
  have hle : 1 - η ≤ (s.card : ℝ)⁻¹ := by
    rw [← one_div, le_div_iff₀' hcard_pos]
    linarith
  linarith

end EvalProbBasic

/-! ### Lemma L3.2: Binomial tail `F_ε(r, s)` and division-free majority tail bound. -/
section BinomialTail

/-- Auxiliary definition `binomTail`. -/
noncomputable def binomTail (ε : ℝ) (r : ℕ) (s : ℤ) : ℝ :=
  if s ≤ 0 then 1
  else if (r : ℤ) < s then 0
  else ∑ i ∈ Finset.Icc s.toNat r, (r.choose i : ℝ) * ε ^ i * (1 - ε) ^ (r - i)

lemma binomTail_mono {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (r : ℕ) (s : ℤ) :
    binomTail ε r s ≤ binomTail ε r (s - 1) := by
  unfold binomTail
  have h1ε : 0 ≤ 1 - ε := by linarith
  have hfull : ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * ε ^ i * (1 - ε) ^ (r - i) = 1 := by
    have hb := add_pow ε (1 - ε) r
    rw [show ε + (1 - ε) = 1 by ring, one_pow] at hb
    calc ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * ε ^ i * (1 - ε) ^ (r - i)
        = ∑ m ∈ Finset.range (r + 1), ε ^ m * (1 - ε) ^ (r - m) * (r.choose m : ℝ) :=
          Finset.sum_congr rfl (fun i _ => by ring)
      _ = 1 := hb.symm
  by_cases hs0 : s ≤ 0
  · have hs1 : s - 1 ≤ 0 := by omega
    simp [hs0, hs1]
  · by_cases hs1 : s - 1 ≤ 0
    · have hseq : s = 1 := by omega
      subst hseq
      simp only [show ¬ ((1 : ℤ) ≤ 0) by omega, ite_false, show (1 : ℤ) - 1 ≤ 0 by omega, ite_true]
      split_ifs with hr
      · norm_num
      · have hsub : Finset.Icc (1 : ℕ) r ⊆ Finset.range (r + 1) := by
          intro i hi; rw [Finset.mem_Icc] at hi; exact Finset.mem_range.mpr (by omega)
        calc ∑ i ∈ Finset.Icc 1 r, (r.choose i : ℝ) * ε ^ i * (1 - ε) ^ (r - i)
            ≤ ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * ε ^ i * (1 - ε) ^ (r - i) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
          _ = 1 := hfull
    · simp only [hs0, hs1, ite_false]
      by_cases hrs : (r : ℤ) < s
      · rw [ite_eq_left hrs]
        split_ifs
        · exact le_rfl
        · exact Finset.sum_nonneg (fun i _ => by positivity)
      · have hrs1 : ¬ ((r : ℤ) < s - 1) := by omega
        rw [ite_eq_right hrs, ite_eq_right hrs1]
        have hsub : Finset.Icc s.toNat r ⊆ Finset.Icc (s - 1).toNat r := by
          intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)

lemma binomTail_pascal (ε : ℝ) (r : ℕ) (s : ℤ) :
    binomTail ε (r + 1) s = ε * binomTail ε r (s - 1) + (1 - ε) * binomTail ε r s := by
  unfold binomTail
  have hfull : ∀ m : ℕ, ∑ i ∈ Finset.range (m + 1),
    (m.choose i : ℝ) * ε ^ i * (1 - ε) ^ (m - i) = 1 := by
    intro m
    have hb := add_pow ε (1 - ε) m
    rw [show ε + (1 - ε) = 1 by ring, one_pow] at hb
    calc ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ε ^ i * (1 - ε) ^ (m - i)
        = ∑ i ∈ Finset.range (m + 1), ε ^ i * (1 - ε) ^ (m - i) * (m.choose i : ℝ) :=
          Finset.sum_congr rfl (fun i _ => by ring)
      _ = 1 := hb.symm
  by_cases hs0 : s ≤ 0
  · have hs1 : s - 1 ≤ 0 := by omega
    simp [hs0, hs1]
  · by_cases hs1 : s - 1 ≤ 0
    · have hseq : s = 1 := by omega
      subst hseq
      simp only [show ¬ ((1 : ℤ) ≤ 0) by omega, ite_false, show (1 : ℤ) - 1 ≤ 0 by omega, ite_true,
        show ¬ (((r + 1 : ℕ) : ℤ) < 1) by omega]
      have hIcc_eq : ∀ m : ℕ, (∑ i ∈ Finset.Icc 1 m, (m.choose i : ℝ) * ε ^ i * (1 - ε) ^ (m - i)) =
          1 - (1 - ε) ^ m := by
        intro m
        have hsplit := hfull m
        rw [Finset.sum_range_succ'] at hsplit
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul,
          Nat.sub_zero] at hsplit
        have hshift : ∑ k ∈ Finset.range m,
          ((m.choose (k + 1) : ℝ) * ε ^ (k + 1) * (1 - ε) ^ (m - (k + 1))) =
            ∑ i ∈ Finset.Icc 1 m, (m.choose i : ℝ) * ε ^ i * (1 - ε) ^ (m - i) := by
          refine Finset.sum_nbij (fun k => k + 1) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
          · intro a _ b _ h; dsimp at h; omega
          · intro i hi; rw [Finset.mem_coe, Finset.mem_Icc] at hi
            exact ⟨i - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩
          · intro _ _; rfl
        linarith
      by_cases hr0 : r = 0
      · subst hr0; simp
      · have hr1 : ¬ ((r : ℤ) < 1) := by omega
        rw [ite_eq_right hr1]
        have h1 := hIcc_eq (r + 1)
        have h2 := hIcc_eq r
        simp only [Int.toNat_one]
        rw [h1, h2, pow_succ]
        ring
    · simp only [hs0, hs1, ite_false]
      by_cases hrs_gt : ((r + 1 : ℕ) : ℤ) < s
      · have h1 : (r : ℤ) < s - 1 := by omega
        have h2 : (r : ℤ) < s := by omega
        rw [ite_eq_left hrs_gt, ite_eq_left h1, ite_eq_left h2]
        ring
      · by_cases hreq : s = (r + 1 : ℕ)
        · subst hreq
          simp only [show ¬ (((r + 1 : ℕ) : ℤ) < (r + 1 : ℕ)) by omega, ite_false,
            show (r : ℤ) < (r + 1 : ℕ) by omega, ite_true,
            show ¬ ((r : ℤ) < ((r + 1 : ℕ) : ℤ) - 1) by omega]
          have hto1 : ((r + 1 : ℕ) : ℤ).toNat = r + 1 := by omega
          have hto2 : (((r + 1 : ℕ) : ℤ) - 1).toNat = r := by omega
          rw [hto1, hto2, Finset.Icc_self, Finset.Icc_self]
          simp [pow_succ']
        · have h1 : ¬ ((r : ℤ) < s - 1) := by omega
          have h2 : ¬ ((r : ℤ) < s) := by omega
          rw [ite_eq_right hrs_gt, ite_eq_right h1, ite_eq_right h2]
          set k := s.toNat
          have hk2 : 2 ≤ k := by omega
          have hkr : k ≤ r := by omega
          have hto1 : (s - 1).toNat = k - 1 := by omega
          rw [hto1]
          have hterm : ∀ i ∈ Finset.Icc k (r + 1),
              ((r + 1).choose i : ℝ) * ε ^ i * (1 - ε) ^ (r + 1 - i) =
              ε * ((r.choose (i - 1) : ℝ) * ε ^ (i - 1) * (1 - ε) ^ (r - (i - 1))) +
              (1 - ε) * ((r.choose i : ℝ) * ε ^ i * (1 - ε) ^ (r - i)) := by
            intro i hi
            rw [Finset.mem_Icc] at hi
            have hi1 : i = (i - 1) + 1 := by omega
            have hch : (r + 1).choose i = r.choose (i - 1) + r.choose i := by
              conv_lhs => rw [hi1]
              rw [Nat.choose_succ_succ, show (i - 1).succ = i by omega]
            have hpow1 : ε ^ i = ε * ε ^ (i - 1) := by
              conv_lhs => rw [hi1]
              rw [pow_succ']
            have hsub1 : r + 1 - i = r - (i - 1) := by omega
            by_cases hir : i ≤ r
            · have hpow2 : (1 - ε) ^ (r + 1 - i) = (1 - ε) * (1 - ε) ^ (r - i) := by
                rw [show r + 1 - i = (r - i) + 1 by omega, pow_succ']
              rw [hch, Nat.cast_add, add_mul, add_mul]
              have hpart1 : (r.choose (i - 1) : ℝ) * ε ^ i * (1 - ε) ^ (r + 1 - i) =
                  ε * ((r.choose (i - 1) : ℝ) * ε ^ (i - 1) * (1 - ε) ^ (r - (i - 1))) := by
                rw [hpow1, hsub1]; ring
              have hpart2 : (r.choose i : ℝ) * ε ^ i * (1 - ε) ^ (r + 1 - i) =
                  (1 - ε) * ((r.choose i : ℝ) * ε ^ i * (1 - ε) ^ (r - i)) := by
                rw [hpow2]; ring
              linarith
            · have hireq : i = r + 1 := by omega
              subst hireq
              simp [pow_succ']
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum]
          congr 1
          · congr 1
            refine Finset.sum_nbij (fun i => i - 1) ?_ ?_ ?_ ?_
            · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
            · intro a ha b hb h; rw [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp at h; omega
            · intro j hj; rw [Finset.mem_coe, Finset.mem_Icc] at hj
              exact ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), rfl⟩
            · intro _ _; rfl
          · congr 1
            have hsplit : Finset.Icc k (r + 1) = insert (r + 1) (Finset.Icc k r) := by
              ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
            simp

lemma sum_Icc_choose_odd (k : ℕ) :
    ∑ j ∈ Finset.Icc (k + 1) (2 * k + 1), (2 * k + 1).choose j = 4 ^ k := by
  have hfull := Nat.sum_range_choose (2 * k + 1)
  have hsplit : Finset.range (2 * k + 2) = Finset.range (k + 1) ∪ Finset.Icc (k + 1) (2 * k + 1) :=
    by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range (k + 1)) (Finset.Icc (k + 1) (2 * k + 1)) := by
    rw [Finset.disjoint_left]; intro i h1 h2; rw [Finset.mem_range] at h1;
      rw [Finset.mem_Icc] at h2; omega
  rw [hsplit, Finset.sum_union hdisj] at hfull
  have hsymm : ∑ j ∈ Finset.range (k + 1), (2 * k + 1).choose j =
      ∑ j ∈ Finset.Icc (k + 1) (2 * k + 1), (2 * k + 1).choose j := by
    refine Finset.sum_nbij (fun j => 2 * k + 1 - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
    · intro a ha b hb h; rw [Finset.mem_coe, Finset.mem_range] at ha hb; dsimp at h; omega
    · intro i hi; rw [Finset.mem_coe, Finset.mem_Icc] at hi
      exact ⟨2 * k + 1 - i, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩
    · intro j hj; rw [Finset.mem_range] at hj
      exact (Nat.choose_symm (by omega : j ≤ 2 * k + 1)).symm
  rw [hsymm] at hfull
  have hpow : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
    rw [pow_succ', show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  omega

/-- Lemma L3.2(3): Division-free 3-line binomial majority tail bound valid on `[0, 1/2]`. -/
lemma binomTail_maj_bound (k : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hεhalf : ε ≤ 1 / 2) :
    binomTail ε (2 * k + 1) (k + 1) ≤ ε * (4 * ε * (1 - ε)) ^ k := by
  unfold binomTail
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hcast : ((k : ℤ) + 1).toNat = k + 1 := by omega
  rw [hcast]
  have hterm : ∀ j ∈ Finset.Icc (k + 1) (2 * k + 1),
      ((2 * k + 1).choose j : ℝ) * ε ^ j * (1 - ε) ^ (2 * k + 1 - j) ≤
      ((2 * k + 1).choose j : ℝ) * (ε * (ε * (1 - ε)) ^ k) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    set r := j - (k + 1)
    have hj_eq : j = 1 + k + r := by omega
    have hrem : 2 * k + 1 - j = k - r := by omega
    have hrk : r ≤ k := by omega
    have h1ε : ε ≤ 1 - ε := by linarith
    have hpow_le : ε ^ r ≤ (1 - ε) ^ r := pow_le_pow_left₀ hε0 h1ε r
    have hmul : ε ^ j * (1 - ε) ^ (2 * k + 1 - j) ≤ ε * (ε * (1 - ε)) ^ k := by
      rw [hrem, hj_eq, pow_add, pow_add, pow_one, mul_pow]
      calc ε * ε ^ k * ε ^ r * (1 - ε) ^ (k - r)
          ≤ ε * ε ^ k * (1 - ε) ^ r * (1 - ε) ^ (k - r) := by
            have hnn1 : 0 ≤ ε * ε ^ k := by positivity
            have hnn2 : 0 ≤ (1 - ε) ^ (k - r) := by
              have : 0 ≤ 1 - ε := by linarith
              positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hnn1) hnn2
        _ = ε * ε ^ k * ((1 - ε) ^ r * (1 - ε) ^ (k - r)) := by ring
        _ = ε * (ε ^ k * (1 - ε) ^ k) := by
            rw [← pow_add, show r + (k - r) = k by omega]; ring
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)
  calc ∑ j ∈ Finset.Icc (k + 1) (2 * k + 1),
          ((2 * k + 1).choose j : ℝ) * ε ^ j * (1 - ε) ^ (2 * k + 1 - j)
      ≤ ∑ j ∈ Finset.Icc (k + 1) (2 * k + 1),
          ((2 * k + 1).choose j : ℝ) * (ε * (ε * (1 - ε)) ^ k) := Finset.sum_le_sum hterm
    _ = (∑ j ∈ Finset.Icc (k + 1) (2 * k + 1), ((2 * k + 1).choose j : ℝ)) *
          (ε * (ε * (1 - ε)) ^ k) := by rw [Finset.sum_mul]
    _ = (4 : ℝ) ^ k * (ε * (ε * (1 - ε)) ^ k) := by
          have hs : (∑ j ∈ Finset.Icc (k + 1) (2 * k + 1), ((2 * k + 1).choose j : ℝ)) =
              ((∑ j ∈ Finset.Icc (k + 1) (2 * k + 1), (2 * k + 1).choose j : ℕ) : ℝ) := by
            push_cast; rfl
          rw [hs, sum_Icc_choose_odd k]; push_cast; rfl
    _ = ε * (4 * ε * (1 - ε)) ^ k := by
          rw [mul_pow, mul_pow]; ring

end BinomialTail

/-! ### Lemma L3.3 & L3.4: Adaptive repetition block dominance, majority vote, and noisy tree
compiler. -/
section NoisyTreeCompiler

variable {Q Ans Out : Type*}

/-- Repeat query `q` sequentially `m` times and pass the `Fin m → Ans` vector to `cont`. -/
def repeatAsk : (m : ℕ) → Q → ((Fin m → Ans) → DetProtocol Q Ans Out) → DetProtocol Q Ans Out
  | 0, _, cont => cont Fin.elim0
  | m + 1, q, cont => .ask q (fun a₀ => repeatAsk m q (fun rest => cont (Fin.cons a₀ rest)))

lemma repeatAsk_usesAtMost (m b : ℕ) (q : Q) (cont : (Fin m → Ans) → DetProtocol Q Ans Out)
    (h : ∀ v, (cont v).UsesAtMost b) :
    (repeatAsk m q cont).UsesAtMost (m + b) := by
  induction m with
  | zero => simpa [repeatAsk] using h Fin.elim0
  | succ m ih =>
    rw [show m + 1 + b = (m + b) + 1 by omega]
    intro a₀
    exact ih (fun rest => cont (Fin.cons a₀ rest)) (fun rest => h (Fin.cons a₀ rest))

lemma evalProbAt_repeatAsk_halt_comp.{u_q, u} {Q : Type u_q} {Ans Out' : Type u} [Fintype Ans]
    (m : ℕ) (q : Q) (N : NoiseKernel Q Ans)
    (g : (Fin m → Ans) → Out') (E : Out' → Prop) (hist : List (Q × Ans)) :
    evalProbAt hist (repeatAsk m q (fun r => .halt (g r))) N E =
    evalProbAt hist (repeatAsk m q .halt) N (fun r => E (g r)) := by
  induction m generalizing Out' hist with
  | zero => rfl
  | succ m ih =>
    unfold repeatAsk evalProbAt
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    dsimp only
    rw [ih (fun rest : Fin m → Ans => g (Fin.cons (α := fun _ => Ans) a rest)) E ((q, a) :: hist)]
    rw [ih (fun rest : Fin m → Ans => Fin.cons (α := fun _ => Ans) a rest) (fun r =>
      E (g r)) ((q, a) :: hist)]

variable [DecidableEq Ans]

/-- Count of corrupted responses in a length-`m` repetition vector. -/
def countErr (aStar : Ans) {m : ℕ} (v : Fin m → Ans) : ℕ :=
  (Finset.univ.filter (fun j : Fin m => v j ≠ aStar)).card

lemma countErr_cons (aStar a₀ : Ans) {m : ℕ} (rest : Fin m → Ans) :
    countErr aStar (Fin.cons a₀ rest) = (if a₀ ≠ aStar then 1 else 0) + countErr aStar rest := by
  unfold countErr
  have huniv : (Finset.univ : Finset (Fin (m + 1))) =
      insert (0 : Fin (m + 1)) (Finset.univ.image Fin.succ) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
    exact Fin.cases (Or.inl rfl) (fun i => Or.inr ⟨i, rfl⟩) j
  have h0not : (0 : Fin (m + 1)) ∉ Finset.univ.image Fin.succ := by simp
  rw [Finset.card_filter, huniv, Finset.sum_insert h0not,
      Finset.sum_image (fun _ _ _ _ h => Fin.succ_injective _ h), Finset.card_filter]
  simp

variable [Fintype Ans]

/-- Lemma L3.3: Adaptive supermartingale stochastic dominance over `m` repetitions. -/
lemma adaptive_block_dominance (m : ℕ) (q : Q) (O : Q → Ans) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (N : NoiseKernel Q Ans) (hN : ObeysModel1 O ε N) :
    ∀ (hist : List (Q × Ans)) (s : ℤ),
      evalProbAt hist (repeatAsk m q .halt) N (fun v => s ≤ (countErr (O q) v : ℤ)) ≤
      binomTail ε m s := by
  induction m with
  | zero =>
    intro hist s
    unfold repeatAsk evalProbAt binomTail countErr
    simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    by_cases hs : s ≤ 0
    · simp [hs]
    · simp [hs, show (0 : ℤ) < s by omega]
  | succ m ih =>
    intro hist s
    unfold repeatAsk evalProbAt
    set p := 1 - (N hist q).prob (O q)
    have hp_le : p ≤ ε := hN hist q
    have hp_eq : (∑ a : Ans, if a ≠ O q then (N hist q).prob a else 0) = p :=
      (N hist q).sum_ne_eq_one_sub (O q)
    have hstep : ∀ a₀ : Ans,
        (N hist q).prob a₀ *
          evalProbAt ((q, a₀) :: hist) (repeatAsk m q (fun rest => .halt (Fin.cons a₀ rest))) N
            (fun v => s ≤ (countErr (O q) v : ℤ)) ≤
        (N hist q).prob a₀ * (if a₀ ≠ O q then binomTail ε m (s - 1) else binomTail ε m s) := by
      intro a₀
      apply mul_le_mul_of_nonneg_left _ ((N hist q).nonneg a₀)
      rw [evalProbAt_repeatAsk_halt_comp m q N (fun rest : Fin m → Ans =>
        Fin.cons (α := fun _ => Ans) a₀ rest)]
      by_cases hne : a₀ ≠ O q
      · rw [ite_eq_left hne]
        have hev : (fun r : Fin m → Ans => s ≤ (countErr (O q) (Fin.cons a₀ r) : ℤ)) =
            (fun r : Fin m → Ans => s - 1 ≤ (countErr (O q) r : ℤ)) := by
          ext r; rw [countErr_cons, ite_eq_left hne]; push_cast; omega
        rw [hev]
        exact ih ((q, a₀) :: hist) (s - 1)
      · rw [ite_eq_right hne]
        have hev : (fun r : Fin m → Ans => s ≤ (countErr (O q) (Fin.cons a₀ r) : ℤ)) =
            (fun r : Fin m → Ans => s ≤ (countErr (O q) r : ℤ)) := by
          ext r; rw [countErr_cons, ite_eq_right hne]; simp
        rw [hev]
        exact ih ((q, a₀) :: hist) s
    have hsum_rhs : (∑ a₀ : Ans, (N hist q).prob a₀ *
        (if a₀ ≠ O q then binomTail ε m (s - 1) else binomTail ε m s)) =
        p * binomTail ε m (s - 1) + (1 - p) * binomTail ε m s := by
      have hsplit : ∀ a₀ : Ans,
          (N hist q).prob a₀ * (if a₀ ≠ O q then binomTail ε m (s - 1) else binomTail ε m s) =
          (if a₀ ≠ O q then (N hist q).prob a₀ else 0) * binomTail ε m (s - 1) +
          (if a₀ = O q then (N hist q).prob a₀ else 0) * binomTail ε m s := by
        intro a₀; by_cases h : a₀ = O q <;> simp [h]
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul]
      have h1p : (∑ a₀ : Ans, if a₀ = O q then (N hist q).prob a₀ else 0) = 1 - p := by
        simp [p]
      rw [hp_eq, h1p]
    calc ∑ a₀ : Ans, (N hist q).prob a₀ *
            evalProbAt ((q, a₀) :: hist) (repeatAsk m q (fun rest => .halt (Fin.cons a₀ rest))) N
              (fun v => s ≤ (countErr (O q) v : ℤ))
        ≤ p * binomTail ε m (s - 1) + (1 - p) * binomTail ε m s := by
          rw [← hsum_rhs]; exact Finset.sum_le_sum (fun a₀ _ => hstep a₀)
      _ = binomTail ε m s + p * (binomTail ε m (s - 1) - binomTail ε m s) := by ring
      _ ≤ binomTail ε m s + ε * (binomTail ε m (s - 1) - binomTail ε m s) := by
          have hdiff : 0 ≤ binomTail ε m (s - 1) - binomTail ε m s :=
            sub_nonneg.mpr (binomTail_mono hε0 hε1 m s)
          nlinarith
      _ = ε * binomTail ε m (s - 1) + (1 - ε) * binomTail ε m s := by ring
      _ = binomTail ε (m + 1) s := (binomTail_pascal ε m s).symm

/-- Strict majority vote over `2k + 1` samples (returns unique majority element if any, else
`default`). -/
noncomputable def majVote [Inhabited Ans] {k : ℕ} (v : Fin (2 * k + 1) → Ans) : Ans :=
  if h : ∃ x : Ans, k + 1 ≤ (Finset.univ.filter (fun j : Fin (2 * k + 1) => v j = x)).card
  then h.choose
  else default

lemma countErr_ge_of_majVote_ne [Inhabited Ans] {k : ℕ} {aStar : Ans} {v : Fin (2 * k + 1) → Ans}
    (hne : majVote v ≠ aStar) : k + 1 ≤ countErr aStar v := by
  by_contra hlt
  push Not at hlt
  have hpart : (Finset.univ.filter (fun j : Fin (2 * k + 1) => v j = aStar)).card +
      (Finset.univ.filter (fun j : Fin (2 * k + 1) => v j ≠ aStar)).card = 2 * k + 1 := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * k + 1))))
      (p := fun j => v j = aStar)
    simpa [Fintype.card_fin] using h
  have hgood : k + 1 ≤ (Finset.univ.filter (fun j : Fin (2 * k + 1) => v j = aStar)).card := by
    unfold countErr at hlt; omega
  have hex : ∃ x : Ans, k + 1 ≤ (Finset.univ.filter (fun j : Fin (2 * k + 1) => v j = x)).card :=
    ⟨aStar, hgood⟩
  have hmaj : majVote v = hex.choose := dite_eq_left hex
  have hchoose_ge : k + 1 ≤
    (Finset.univ.filter (fun j : Fin (2 * k + 1) => v j = hex.choose)).card :=
    hex.choose_spec
  have hne' : hex.choose ≠ aStar := hmaj ▸ hne
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin (2 * k + 1) => v j = hex.choose))
      (Finset.univ.filter (fun j : Fin (2 * k + 1) => v j = aStar)) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact hne' (h1.2.symm.trans h2.2)
  have hunion_le : (Finset.univ.filter (fun j : Fin (2 * k + 1) => v j = hex.choose) ∪
      Finset.univ.filter (fun j : Fin (2 * k + 1) => v j = aStar)).card ≤ 2 * k + 1 := by
    calc _ ≤ (Finset.univ : Finset (Fin (2 * k + 1))).card :=
      Finset.card_le_card (Finset.subset_univ _)
      _ = 2 * k + 1 := Fintype.card_fin _
  rw [Finset.card_union_of_disjoint hdisj] at hunion_le
  omega

omit [DecidableEq Ans] in
/-- Union bound chaining a repetition block into a continuation tree (zero transcript
boilerplate!). -/
lemma repeatAsk_union_bound (m : ℕ) (q : Q) (N : NoiseKernel Q Ans)
    (cont : (Fin m → Ans) → DetProtocol Q Ans Out) (E : Out → Prop)
    (Ebad : (Fin m → Ans) → Prop) {c : ℝ} (hc : 0 ≤ c)
    (hgood : ∀ v hist', ¬ Ebad v → evalProbAt hist' (cont v) N E ≤ c) :
    ∀ hist, evalProbAt hist (repeatAsk m q cont) N E ≤
      evalProbAt hist (repeatAsk m q .halt) N Ebad + c := by
  induction m with
  | zero =>
    intro hist
    dsimp only [repeatAsk]
    by_cases hb : Ebad Fin.elim0
    · have h1 : evalProbAt hist (.halt Fin.elim0) N Ebad = 1 := by simp [evalProbAt, hb]
      rw [h1]
      linarith [evalProbAt_le_one hist (cont Fin.elim0) N E]
    · have h0 : evalProbAt hist (.halt Fin.elim0) N Ebad = 0 := by simp [evalProbAt, hb]
      rw [h0, zero_add]
      exact hgood Fin.elim0 hist hb
  | succ m ih =>
    intro hist
    unfold repeatAsk evalProbAt
    calc ∑ a₀ : Ans, (N hist q).prob a₀ *
            evalProbAt ((q, a₀) :: hist) (repeatAsk m q (fun rest => cont (Fin.cons a₀ rest))) N E
        ≤ ∑ a₀ : Ans, (N hist q).prob a₀ *
            (evalProbAt ((q, a₀) :: hist) (repeatAsk m q .halt) N (fun rest =>
              Ebad (Fin.cons a₀ rest)) + c) := by
          apply Finset.sum_le_sum
          intro a₀ _
          apply mul_le_mul_of_nonneg_left _ ((N hist q).nonneg a₀)
          exact ih (fun rest => cont (Fin.cons a₀ rest)) (fun rest => Ebad (Fin.cons a₀ rest))
            (fun rest hist' hnb => hgood (Fin.cons a₀ rest) hist' hnb) ((q, a₀) :: hist)
      _ = (∑ a₀ : Ans, (N hist q).prob a₀ *
            evalProbAt ((q, a₀) :: hist) (repeatAsk m q .halt) N (fun rest =>
              Ebad (Fin.cons a₀ rest))) +
          (∑ a₀ : Ans, (N hist q).prob a₀) * c := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = evalProbAt hist (repeatAsk (m + 1) q .halt) N Ebad + c := by
          rw [(N hist q).sum_eq_one, one_mul]
          congr 1
          change _ = ∑ a₀ : Ans, (N hist q).prob a₀ *
            evalProbAt ((q, a₀) :: hist) (repeatAsk m q (fun rest =>
              .halt (Fin.cons a₀ rest))) N Ebad
          apply Finset.sum_congr rfl
          intro a₀ _
          congr 1
          exact (evalProbAt_repeatAsk_halt_comp m q N
            (fun rest : Fin m → Ans =>
              Fin.cons (α := fun _ => Ans) a₀ rest) Ebad ((q, a₀) :: hist)).symm

/-- Majority-vote noisy decision-tree compiler: repeats every logical query `2k + 1` times. -/
noncomputable def compileTree [Inhabited Ans] (k : ℕ) : DetProtocol Q Ans Out →
  DetProtocol Q Ans Out
  | .halt out => .halt out
  | .ask q cont => repeatAsk (2 * k + 1) q (fun v => compileTree k (cont (majVote v)))

lemma compileTree_usesAtMost [Inhabited Ans] (k : ℕ) :
    ∀ {d : ℕ} {T : DetProtocol Q Ans Out}, T.UsesAtMost d →
      (compileTree k T).UsesAtMost (d * (2 * k + 1)) := by
  intro d
  induction d with
  | zero =>
    intro T hT
    cases T with
    | halt out => simp [compileTree, DetProtocol.UsesAtMost]
    | ask _ _ => exact False.elim hT
  | succ d ih =>
    intro T hT
    cases T with
    | halt out => simp [compileTree, DetProtocol.UsesAtMost]
    | ask q cont =>
      unfold compileTree
      have heq : (d + 1) * (2 * k + 1) = (2 * k + 1) + d * (2 * k + 1) := by ring
      rw [heq]
      exact repeatAsk_usesAtMost (2 * k + 1) (d * (2 * k + 1)) q _ (fun v => ih (hT (majVote v)))

/-- Lemma L3.4: Noisy decision-tree compiler error bound under arbitrary adaptive Model (i) noise.
-/
lemma noisy_tree_compiler [Inhabited Ans] (k : ℕ) (O : Q →
  Ans) {ε : ℝ} (hε0 : 0 ≤ ε) (hεhalf : ε ≤ 1 / 2)
    (N : NoiseKernel Q Ans) (hN : ObeysModel1 O ε N) :
    ∀ {d : ℕ} (T : DetProtocol Q Ans Out), T.UsesAtMost d → ∀ hist,
      evalProbAt hist (compileTree k T) N (fun out => out ≠ T.evalDet O) ≤
        (d : ℝ) * (ε * (4 * ε * (1 - ε)) ^ k) := by
  intro d
  induction d with
  | zero =>
    intro T hT hist
    cases T with
    | halt out => simp [compileTree, DetProtocol.evalDet, evalProbAt]
    | ask _ _ => exact False.elim hT
  | succ d ih =>
    intro T hT hist
    cases T with
    | halt out =>
      simp only [compileTree, DetProtocol.evalDet, evalProbAt, ne_eq, not_true_eq_false, ite_false]
      have h1ε : 0 ≤ 1 - ε := by linarith
      positivity
    | ask q cont =>
      unfold compileTree DetProtocol.evalDet
      have hc_nn : 0 ≤ (d : ℝ) * (ε * (4 * ε * (1 - ε)) ^ k) := by
        have h1ε : 0 ≤ 1 - ε := by linarith
        positivity
      have hub := repeatAsk_union_bound (2 * k + 1) q N
        (fun v => compileTree k (cont (majVote v)))
        (fun out => out ≠ (cont (O q)).evalDet O)
        (fun v => majVote v ≠ O q)
        hc_nn
        (fun v hist' hgood => by
          push Not at hgood
          rw [hgood]
          exact ih (cont (O q)) (hT (O q)) hist')
        hist
      have hblk : evalProbAt hist (repeatAsk (2 * k + 1) q .halt) N (fun v => majVote v ≠ O q) ≤
          ε * (4 * ε * (1 - ε)) ^ k := by
        calc evalProbAt hist (repeatAsk (2 * k + 1) q .halt) N (fun v => majVote v ≠ O q)
            ≤ evalProbAt hist (repeatAsk (2 * k + 1) q .halt) N
                (fun v => ((k : ℤ) + 1) ≤ (countErr (O q) v : ℤ)) := by
              apply evalProbAt_mono
              intro v hne
              have := countErr_ge_of_majVote_ne hne
              omega
          _ ≤ binomTail ε (2 * k + 1) (k + 1) :=
              adaptive_block_dominance (2 * k + 1) q O hε0 (by linarith) N hN hist (k + 1)
          _ ≤ ε * (4 * ε * (1 - ε)) ^ k := binomTail_maj_bound k hε0 hεhalf
      calc evalProbAt hist (repeatAsk (2 * k + 1) q (fun v => compileTree k (cont (majVote v)))) N
              (fun out => out ≠ (cont (O q)).evalDet O)
          ≤ evalProbAt hist (repeatAsk (2 * k + 1) q .halt) N (fun v => majVote v ≠ O q) +
              (d : ℝ) * (ε * (4 * ε * (1 - ε)) ^ k) := hub
        _ ≤ ε * (4 * ε * (1 - ε)) ^ k + (d : ℝ) * (ε * (4 * ε * (1 - ε)) ^ k) := by linarith
        _ = ((d + 1 : ℕ) : ℝ) * (ε * (4 * ε * (1 - ε)) ^ k) := by push_cast; ring

end NoisyTreeCompiler

/-- Lemma L3.5: Exact collapse of Model (ii) for `0 ≤ δ < 1`. -/
lemma withinDist_iff_eq_of_lt_one {n : ℕ} (mode : OracleMode) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (a b : Answer n mode) : WithinDist mode a b δ ↔ a = b := by
  cases mode with
  | singleSet =>
    cases a with
    | none =>
      cases b with
      | none => simp [WithinDist, hδ0]
      | some C₂ => simp [WithinDist]
    | some C₁ =>
      cases b with
      | none => simp [WithinDist]
      | some C₂ =>
        dsimp [WithinDist]
        constructor
        · intro h
          have h0 : (symmDiff C₁ C₂).card = 0 := by
            by_contra hne
            have h1 : (1 : ℝ) ≤ ((symmDiff C₁ C₂).card : ℝ) := by
              exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
            linarith
          have hemp : symmDiff C₁ C₂ = ∅ := Finset.card_eq_zero.mp h0
          rw [Option.some.injEq]
          exact symmDiff_eq_bot.mp hemp
        · intro h
          rw [Option.some.injEq] at h; subst h
          simp [symmDiff_self, hδ0]
  | familySet =>
    dsimp [WithinDist]
    constructor
    · intro h
      have h0 : (symmDiff a b).card = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ ((symmDiff a b).card : ℝ) := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
        linarith
      exact symmDiff_eq_bot.mp (Finset.card_eq_zero.mp h0)
    · rintro rfl
      simp [symmDiff_self, hδ0]

open Classical in
lemma obeysModel2Prob_iff_model1_of_lt_one {n : ℕ} (mode : OracleMode) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (O : Query n → Answer n mode) (ε : ℝ)
    (N : NoiseKernel (Query n) (Answer n mode)) :
    ObeysModel2Prob mode O δ ε N ↔ ObeysModel1 O ε N := by
  unfold ObeysModel2Prob ObeysModel1
  apply forall_congr'; intro hist
  apply forall_congr'; intro q
  have hsum : (∑ a : Answer n mode, if ¬ WithinDist mode a (O q) δ then (N hist q).prob a else 0) =
      1 - (N hist q).prob (O q) := by
    rw [← (N hist q).sum_ne_eq_one_sub (O q)]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : a = O q
    · simp [h, withinDist_iff_eq_of_lt_one mode hδ0 hδ1]
    · simp [h, withinDist_iff_eq_of_lt_one mode hδ0 hδ1]
  rw [hsum]

lemma obeysModel2Det_iff_model1_zero_of_lt_one {n : ℕ} (mode : OracleMode) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (O : Query n → Answer n mode)
    (N : NoiseKernel (Query n) (Answer n mode)) :
    ObeysModel2Det mode O δ N ↔ ObeysModel1 O 0 N :=
  obeysModel2Prob_iff_model1_of_lt_one mode hδ0 hδ1 O 0 N

/-- Explicit constructive upper-bound budget `B_up(n, ε, η)`. -/
noncomputable def upperRepK (n : ℕ) (ε η : ℝ) : ℕ :=
  if ε = 0 then 0
  else Nat.ceil (rlog ((n.choose 2 : ℝ) * ε / η) / rlog (1 / (4 * ε * (1 - ε))))

/-- Auxiliary definition `upperBudget`. -/
noncomputable def upperBudget (n : ℕ) (ε η : ℝ) : ℕ :=
  n.choose 2 * (2 * upperRepK n ε η + 1)

/-- Theorem B2: Constructive Model (i) upper bound for all `n ≥ 2`, `ε ∈ [0, 1/2)`. -/
theorem model1_upper_bound (mode : OracleMode) {n : ℕ} (hn : 2 ≤ n) {X Y : Fin n} (hXY : X ≠ Y)
    {ε η : ℝ} (hε0 : 0 ≤ ε) (hεhalf : ε < 1 / 2) (hη0 : 0 ≤ η)
    (hcase : ε = 0 ∨ 0 < η) {B : ℕ} (hB : upperBudget n ε η ≤ B) :
    AchievableModel1 mode n X Y ε η B := by
  set k := upperRepK n ε η
  set P := compileTree k (closureTree mode X Y)
  have hP_use : P.UsesAtMost B :=
    DetProtocol.usesAtMost_mono hB (compileTree_usesAtMost k (closureTree_usesAtMost mode X Y))
  refine ⟨RandProtocol.ofDet P hP_use, ?_⟩
  intro m G hnoYX O hO N hN
  rw [evalRand_ofDet]
  have hdet_ok : Correct G X Y ((closureTree mode X Y).evalDet O) :=
    closureTree_correct mode G hXY hnoYX hO
  have herr_le : evalProb P N (fun out => ¬ Correct G X Y out) ≤
      (n.choose 2 : ℝ) * (ε * (4 * ε * (1 - ε)) ^ k) := by
    calc evalProb P N (fun out => ¬ Correct G X Y out)
        ≤ evalProb P N (fun out => out ≠ (closureTree mode X Y).evalDet O) := by
          apply evalProb_mono
          intro out hnc heq
          exact hnc (heq ▸ hdet_ok)
      _ ≤ (n.choose 2 : ℝ) * (ε * (4 * ε * (1 - ε)) ^ k) :=
          noisy_tree_compiler k O hε0 (le_of_lt hεhalf) N hN (closureTree mode X Y)
            (closureTree_usesAtMost mode X Y) []
  have htail_le_η : (n.choose 2 : ℝ) * (ε * (4 * ε * (1 - ε)) ^ k) ≤ η := by
    by_cases hεz : ε = 0
    · subst hεz; simp [hη0]
    · have hεpos : 0 < ε := lt_of_le_of_ne hε0 (Ne.symm hεz)
      have hηpos : 0 < η := hcase.resolve_left hεz
      have hDpos_nat : 0 < n.choose 2 := Nat.choose_pos hn
      have hDpos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr hDpos_nat
      have hq_pos : 0 < 4 * ε * (1 - ε) := by
        have : 0 < 1 - ε := by linarith
        positivity
      have hq_lt1 : 4 * ε * (1 - ε) < 1 := by
        have hsq : 0 < (1 - 2 * ε) ^ 2 := sq_pos_of_pos (by linarith)
        nlinarith
      have hinv_gt1 : 1 < 1 / (4 * ε * (1 - ε)) := by
        rw [one_lt_div hq_pos]; exact hq_lt1
      have hlog_pos : 0 < rlog (1 / (4 * ε * (1 - ε))) := rlog_pos hinv_gt1
      have hk_ge : rlog ((n.choose 2 : ℝ) * ε / η) / rlog (1 / (4 * ε * (1 - ε))) ≤ (k : ℝ) := by
        dsimp [k, upperRepK]
        rw [ite_eq_right hεz]
        exact Nat.le_ceil _
      have hk_mul : rlog ((n.choose 2 : ℝ) * ε / η) ≤ (k : ℝ) * rlog (1 / (4 * ε * (1 - ε))) :=
        (div_le_iff₀ hlog_pos).mp hk_ge
      have hlog_lhs : rlog ((n.choose 2 : ℝ) * (ε * (4 * ε * (1 - ε)) ^ k) / η) ≤ 0 := by
        have hnum_pos : 0 < (n.choose 2 : ℝ) * ε := mul_pos hDpos hεpos
        have hpow_pos : 0 < (4 * ε * (1 - ε)) ^ k := pow_pos hq_pos k
        have hrew : (n.choose 2 : ℝ) * (ε * (4 * ε * (1 - ε)) ^ k) / η =
            ((n.choose 2 : ℝ) * ε / η) * (4 * ε * (1 - ε)) ^ k := by ring
        rw [hrew, rlog_mul (div_pos hnum_pos hηpos) hpow_pos, rlog_pow hq_pos k]
        have hlog_inv : rlog (1 / (4 * ε * (1 - ε))) = -rlog (4 * ε * (1 - ε)) := by
          rw [one_div, rlog_inv hq_pos]
        rw [hlog_inv] at hk_mul
        linarith
      have hratio_pos : 0 < (n.choose 2 : ℝ) * (ε * (4 * ε * (1 - ε)) ^ k) / η := by positivity
      have hratio_le1 : (n.choose 2 : ℝ) * (ε * (4 * ε * (1 - ε)) ^ k) / η ≤ 1 := by
        calc (n.choose 2 : ℝ) * (ε * (4 * ε * (1 - ε)) ^ k) / η
            = rexp (rlog ((n.choose 2 : ℝ) * (ε * (4 * ε * (1 - ε)) ^ k) / η)) :=
              (rexp_rlog hratio_pos).symm
          _ ≤ rexp 0 := rexp_le_rexp.mpr hlog_lhs
          _ = 1 := rexp_zero
      exact (div_le_one hηpos).mp hratio_le1
  linarith [evalProb_add_compl P N (Correct G X Y)]

/-- Proposition B0: Trivial 0-query uniform guessing achieves `η = 1 - 1 / (2^(n-2) + 1)`. -/
theorem trivial_zero_query_guessing (mode : OracleMode) {n : ℕ} (_hn : 2 ≤ n)
    {X Y : Fin n} (hXY : X ≠ Y) {η : ℝ}
    (hη : 1 - ((2 ^ (n - 2) + 1 : ℕ) : ℝ)⁻¹ ≤ η) (B : ℕ) :
    ∃ π : RandProtocol (Query n) (Answer n mode) (Output n) B,
      ∀ (m : ℕ) (G : CausalDAG n m) (N : NoiseKernel (Query n) (Answer n mode)),
        1 - η ≤ evalRand π N (Correct G X Y) := by
  set W : Finset (Fin n) := (Finset.univ.erase X).erase Y
  have hW_card : W.card = n - 2 := by
    have hY_in : Y ∈ (Finset.univ : Finset (Fin n)).erase X :=
      Finset.mem_erase.mpr ⟨hXY.symm, Finset.mem_univ Y⟩
    rw [Finset.card_erase_of_mem hY_in, Finset.card_erase_of_mem (Finset.mem_univ X),
        Finset.card_univ, Fintype.card_fin]
    omega
  set Cand : Finset (Output n) := insert none (W.powerset.image some)
  have hCand_card : Cand.card = 2 ^ (n - 2) + 1 := by
    have hnone_not : (none : Output n) ∉ W.powerset.image some := by simp
    rw [Finset.card_insert_of_notMem hnone_not,
        Finset.card_image_of_injective _ (Option.some_injective _),
        Finset.card_powerset, hW_card]
  have hpos : 0 < Cand.card := by rw [hCand_card]; exact Nat.succ_pos _
  let e : Fin Cand.card ≃ { o : Output n // o ∈ Cand } :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Cand)).symm
  let π : RandProtocol (Query n) (Answer n mode) (Output n) B :=
    { numCoins := Cand.card
      hCoins := hpos
      weights := @PMFFin.uniform (Fin Cand.card) _ ⟨⟨0, hpos⟩⟩
      tree := fun i => .halt (e i).val
      hBudget := fun _ => by cases B <;> trivial }
  refine ⟨π, ?_⟩
  intro m G N
  have hex_win : ∃ o ∈ Cand, Correct G X Y o := by
    by_cases hA : ∃ S : Finset (Fin n), IsValidAdjSet G X Y S
    · rcases hA with ⟨S, hS⟩
      have hSW : S ⊆ W := by
        intro v hv
        simp only [W, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => hS.2.1 (h ▸ hv), fun h => hS.1 (h ▸ hv)⟩
      refine ⟨some S,
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨S, Finset.mem_powerset.mpr hSW, rfl⟩), ?_⟩
      exact Or.inl ⟨⟨S, hS⟩, ⟨S, hS, rfl⟩⟩
    · exact ⟨none, Finset.mem_insert_self none _, Or.inr ⟨hA, rfl⟩⟩
  rcases hex_win with ⟨o₀, ho₀, hok⟩
  set i₀ : Fin Cand.card := e.symm ⟨o₀, ho₀⟩
  have hterm : ((2 ^ (n - 2) + 1 : ℕ) : ℝ)⁻¹ ≤ evalRand π N (Correct G X Y) := by
    unfold evalRand
    have hsingle : π.weights.prob i₀ * evalProb (π.tree i₀) N (Correct G X Y) ≤
        ∑ i : Fin π.numCoins, π.weights.prob i * evalProb (π.tree i) N (Correct G X Y) :=
      Finset.single_le_sum (fun i _ => mul_nonneg (π.weights.nonneg i) (evalProb_nonneg _ _ _))
        (Finset.mem_univ i₀)
    have hval : π.weights.prob i₀ * evalProb (π.tree i₀) N (Correct G X Y) =
        ((2 ^ (n - 2) + 1 : ℕ) : ℝ)⁻¹ := by
      have heval : evalProb (π.tree i₀) N (Correct G X Y) = 1 := by
        change evalProb (.halt (e (e.symm ⟨o₀, ho₀⟩)).val) N (Correct G X Y) = 1
        rw [Equiv.apply_symm_apply]
        simp [evalProb, evalProbAt, hok]
      rw [heval, mul_one]
      change (Fintype.card (Fin Cand.card) : ℝ)⁻¹ = _
      rw [Fintype.card_fin, hCand_card]
    linarith
  linarith

end NoisyProtocols

/-!
## Section 4: Model (ii) Set-Erasure (`δ ≥ 1`) & Model (i) Threshold (`ε ≥ 1/2`)
-/

section ImpossibilityFamilies

/-- Observed vertices other than `X` and `Y`. -/
def otherVerts {n : ℕ} (X Y : Fin n) : Finset (Fin n) :=
  (Finset.univ.erase X).erase Y

lemma mem_otherVerts {n : ℕ} {X Y v : Fin n} :
    v ∈ otherVerts X Y ↔ v ≠ X ∧ v ≠ Y := by
  simp [otherVerts, and_comm]

lemma card_otherVerts {n : ℕ} {X Y : Fin n} (hXY : X ≠ Y) :
    (otherVerts X Y).card = n - 2 := by
  have hY_in : Y ∈ (Finset.univ : Finset (Fin n)).erase X :=
    Finset.mem_erase.mpr ⟨hXY.symm, Finset.mem_univ Y⟩
  rw [otherVerts, Finset.card_erase_of_mem hY_in, Finset.card_erase_of_mem (Finset.mem_univ X),
      Finset.card_univ, Fintype.card_fin]
  omega

/-- Canonical equivalence indexing `V \ {X, Y}` by `Fin (n - 2)`. -/
noncomputable def otherEquiv {n : ℕ} {X Y : Fin n} (hXY : X ≠ Y) :
    Fin (n - 2) ≃ { v : Fin n // v ∈ otherVerts X Y } :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, card_otherVerts hXY])).symm

/-! ### Lemma L4.1: Chain Family `chainDAG` and `unadjChainDAG` (All `n ≥ 2`) -/

section ChainFamily

variable {n : ℕ} (X Y : Fin n)

/-- Auxiliary definition `chainRem`. -/
def chainRem (S : Finset (Fin n)) : Finset (Fin n) :=
  otherVerts X Y \ S

/-- Auxiliary definition `isMinRem`. -/
def isMinRem (S : Finset (Fin n)) (w : Fin n) : Prop :=
  w ∈ chainRem X Y S ∧ ∀ u ∈ chainRem X Y S, w ≤ u

/-- Auxiliary definition `isNextRem`. -/
def isNextRem (S : Finset (Fin n)) (u v : Fin n) : Prop :=
  u ∈ chainRem X Y S ∧ v ∈ chainRem X Y S ∧ u < v ∧ ∀ w ∈ chainRem X Y S, u < w → v ≤ w

/-- Pure-observed chain DAG `G^(S)` (`m = 0`) for `S ⊆ V \ {X, Y}`:
edges `X → Y`, `z → X, z → Y` (`z ∈ S`), and directed chain `Y → w₁ → ... → w_r` on `(V \ {X, Y})
\ S`. -/
noncomputable def chainDAG (hXY : X ≠ Y) (S : Finset (Fin n)) (hS : S ⊆ otherVerts X Y) :
    CausalDAG n 0 where
  edgeSet := fun a => Set.ofPred fun b =>
    match a, b with
    | Sum.inl u, Sum.inl v =>
        (u = X ∧ v = Y) ∨
        (u ∈ S ∧ (v = X ∨ v = Y)) ∨
        (u = Y ∧ isMinRem X Y S v) ∨
        isNextRem X Y S u v
    | _, _ => False
  topo a :=
    match a with
    | Sum.inr i => Fin.elim0 i
    | Sum.inl v =>
        if v ∈ S then 1
        else if v = X then 2
        else if v = Y then 3
        else 4 + v.val
  acyclic := by
    intro a b hab
    cases a with
    | inr i => exact Fin.elim0 i
    | inl u =>
      cases b with
      | inr j => exact Fin.elim0 j
      | inl v =>
        have hXS : X ∉ S := fun h => (mem_otherVerts.mp (hS h)).1 rfl
        have hYS : Y ∉ S := fun h => (mem_otherVerts.mp (hS h)).2 rfl
        rcases hab with ⟨rfl, rfl⟩ | ⟨huS, rfl | rfl⟩ | ⟨rfl, hvmin⟩ | hnext
        · simp [hXS, hYS, hXY.symm]
        · simp [huS, hXS]
        · simp [huS, hYS, hXY.symm]
        · have hvS : v ∉ S := (Finset.mem_sdiff.mp hvmin.1).2
          have hvO := mem_otherVerts.mp (Finset.mem_sdiff.mp hvmin.1).1
          simp only [hYS, hvS, hvO.1, hvO.2, hXY.symm, ite_false, ite_true]
          omega
        · have huS : u ∉ S := (Finset.mem_sdiff.mp hnext.1).2
          have huO := mem_otherVerts.mp (Finset.mem_sdiff.mp hnext.1).1
          have hvS : v ∉ S := (Finset.mem_sdiff.mp hnext.2.1).2
          have hvO := mem_otherVerts.mp (Finset.mem_sdiff.mp hnext.2.1).1
          simp only [huS, huO.1, huO.2, hvS, hvO.1, hvO.2, ite_false]
          have hlt : u.val < v.val := hnext.2.2.1
          omega

/-- Unadjustable chain DAG `G_unadj` (`m = 1`): `U₀ → X, U₀ → Y, X → Y`, chain `Y → w₁ → ... →
w_{n-2}`. -/
noncomputable def unadjChainDAG (hXY : X ≠ Y) : CausalDAG n 1 where
  edgeSet := fun a => Set.ofPred fun b =>
    match a, b with
    | Sum.inr _, Sum.inl v => v = X ∨ v = Y
    | Sum.inl u, Sum.inl v =>
        (u = X ∧ v = Y) ∨
        (u = Y ∧ isMinRem X Y ∅ v) ∨
        isNextRem X Y ∅ u v
    | _, _ => False
  topo a :=
    match a with
    | Sum.inr _ => 0
    | Sum.inl v =>
        if v = X then 2
        else if v = Y then 3
        else 4 + v.val
  acyclic := by
    intro a b hab
    cases a with
    | inr i =>
      cases b with
      | inr j => exact False.elim hab
      | inl v =>
        rcases hab with rfl | rfl
        · simp
        · simp [hXY.symm]
    | inl u =>
      cases b with
      | inr j => exact False.elim hab
      | inl v =>
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, hvmin⟩ | hnext
        · simp [hXY.symm]
        · have hvO := mem_otherVerts.mp (Finset.mem_sdiff.mp hvmin.1).1
          simp only [hvO.1, hvO.2, hXY.symm, ite_false, ite_true]
          omega
        · have huO := mem_otherVerts.mp (Finset.mem_sdiff.mp hnext.1).1
          have hvO := mem_otherVerts.mp (Finset.mem_sdiff.mp hnext.2.1).1
          simp only [huO.1, huO.2, hvO.1, hvO.2, ite_false]
          have hlt : u.val < v.val := hnext.2.2.1
          omega

lemma chainDAG_no_Y_to_X (hXY : X ≠ Y) (S : Finset (Fin n)) (hS : S ⊆ otherVerts X Y) :
    ¬ Reaches (chainDAG X Y hXY S hS).edge (Sum.inl Y) (Sum.inl X) := by
  intro h
  have hle := reaches_topo_le (chainDAG X Y hXY S hS).acyclic h
  have hXS : X ∉ S := fun hx => (mem_otherVerts.mp (hS hx)).1 rfl
  have hYS : Y ∉ S := fun hy => (mem_otherVerts.mp (hS hy)).2 rfl
  simp [chainDAG, hXS, hYS, hXY.symm] at hle

lemma unadjChainDAG_no_Y_to_X (hXY : X ≠ Y) :
    ¬ Reaches (unadjChainDAG X Y hXY).edge (Sum.inl Y) (Sum.inl X) := by
  intro h
  have hle := reaches_topo_le (unadjChainDAG X Y hXY).acyclic h
  simp [unadjChainDAG, hXY.symm] at hle

/-- Every vertex in `rem S` is reachable from `Y` in `chainDAG S` via a forward path avoiding `{X}`
and avoiding every vertex `> w` (in fact visiting only `{Y} ∪ {u ∈ rem S | u ≤ w}`). -/
lemma chain_reaches_rem_avoid {hXY : X ≠ Y} {S : Finset (Fin n)} {hS : S ⊆ otherVerts X Y}
    {Avoid : Set (Fin n ⊕ Fin 0)} {w : Fin n} (hw : w ∈ chainRem X Y S)
    (hY : Sum.inl Y ∉ Avoid) (hprev : ∀ u ∈ chainRem X Y S, u < w → Sum.inl u ∉ Avoid) :
    DirPathAvoid (chainDAG X Y hXY S hS).edge Avoid (Sum.inl Y) (Sum.inl w) := by
  suffices ∀ k (v : Fin n), v.val ≤ k → v ∈ chainRem X Y S →
      (∀ u ∈ chainRem X Y S, u < v → Sum.inl u ∉ Avoid) →
      DirPathAvoid (chainDAG X Y hXY S hS).edge Avoid (Sum.inl Y) (Sum.inl v) from
    this w.val w le_rfl hw hprev
  intro k
  induction k with
  | zero =>
    intro v hv_le hv _
    have hvmin : isMinRem X Y S v := ⟨hv, fun u _ => by change v.val ≤ u.val; omega⟩
    have hedge : (chainDAG X Y hXY S hS).edge (Sum.inl Y) (Sum.inl v) :=
      Or.inr (Or.inr (Or.inl ⟨rfl, hvmin⟩))
    exact ⟨.cons (Or.inl hedge) .nil, Nat.succ_pos 0, ⟨hedge, trivial⟩, hY, trivial⟩
  | succ k ih =>
    intro v hv_le hv hprev_v
    set below := (chainRem X Y S).filter (fun u => u < v)
    by_cases hne : below.Nonempty
    · set u := below.max' hne
      have hu_mem : u ∈ below := Finset.max'_mem below hne
      have hu_rem : u ∈ chainRem X Y S := (Finset.mem_filter.mp hu_mem).1
      have hu_lt : u < v := (Finset.mem_filter.mp hu_mem).2
      have hnext : isNextRem X Y S u v := by
        refine ⟨hu_rem, hv, hu_lt, fun w' hw' huw => ?_⟩
        by_contra hgt
        push Not at hgt
        have hw_below : w' ∈ below := Finset.mem_filter.mpr ⟨hw', hgt⟩
        have hle := Finset.le_max' below w' hw_below
        exact not_lt.mpr hle huw
      have hu_le_k : u.val ≤ k := by have : u.val < v.val := hu_lt; omega
      rcases ih u hu_le_k hu_rem (fun x hx hxu => hprev_v x hx (lt_trans hxu hu_lt)) with
        ⟨wp, hlp, hfp, hYp, hip⟩
      have hedge : (chainDAG X Y hXY S hS).edge (Sum.inl u) (Sum.inl v) :=
        Or.inr (Or.inr (Or.inr hnext))
      refine ⟨wp.append (.cons (Or.inl hedge) .nil),
        (by simp only [DAGWalk.length_append]; omega),
        DAGWalk.allFwd_append hfp ⟨hedge, trivial⟩, hYp, ?_⟩
      rw [DAGWalk.internalSatisfies_append_iff hlp (q :=
        .cons (Or.inl hedge) .nil) (Nat.succ_pos 0)]
      exact ⟨hip, trivial, hprev_v u hu_rem hu_lt⟩
    · have hvmin : isMinRem X Y S v := by
        refine ⟨hv, fun u hu => ?_⟩
        by_contra hlt
        push Not at hlt
        exact hne ⟨u, Finset.mem_filter.mpr ⟨hu, hlt⟩⟩
      have hedge : (chainDAG X Y hXY S hS).edge (Sum.inl Y) (Sum.inl v) :=
        Or.inr (Or.inr (Or.inl ⟨rfl, hvmin⟩))
      exact ⟨.cons (Or.inl hedge) .nil, Nat.succ_pos 0, ⟨hedge, trivial⟩, hY, trivial⟩

/-- No-jump lemma on `chainDAG`: a forward path from `Y` or `{x ∈ rem S | x < u}` to `w > u` (`u,
w ∈ rem S`)
MUST pass through `u`, hence cannot avoid `u` internally. -/
lemma chain_no_jump {hXY : X ≠ Y} {S : Finset (Fin n)} {hS : S ⊆ otherVerts X Y}
    {Avoid : Set (Fin n ⊕ Fin 0)} {a w : Fin n} (u : Fin n) (hu : u ∈ chainRem X Y S)
    (hu_av : Sum.inl u ∈ Avoid) (ha : a = Y ∨ (a ∈ chainRem X Y S ∧ a < u))
    (hw : w ∈ chainRem X Y S) (huw : u < w) :
    ¬ DirPathAvoid (chainDAG X Y hXY S hS).edge Avoid (Sum.inl a) (Sum.inl w) := by
  rintro ⟨p, hlp, hfp, hav, hip⟩
  suffices ∀ {x y : Fin n ⊕ Fin 0} (p' : DAGWalk (chainDAG X Y hXY S hS).edge x y),
      0 < p'.length → p'.AllFwd → x ∉ Avoid →
      DAGWalk.InternalSatisfies (fun z => z ∉ Avoid) p' →
      (∃ a', x = Sum.inl a' ∧ (a' = Y ∨ (a' ∈ chainRem X Y S ∧ a' < u))) →
      y = Sum.inl w → False from
    this p hlp hfp hav hip ⟨a, rfl, ha⟩ rfl
  intro x y p'
  induction p' with
  | nil => intro hl; exact absurd hl (Nat.lt_irrefl 0)
  | @cons x₁ mid y₁ _ rest ih =>
    intro _ hfd hx_av hint ⟨a', hx', ha'⟩ hy'
    subst hx'; subst hy'
    cases mid with
    | inr i => exact Fin.elim0 i
    | inl m₁ =>
      have hm_le_u : m₁ ∈ chainRem X Y S ∧ m₁ ≤ u := by
        have hXS : X ∉ S := fun hx => (mem_otherVerts.mp (hS hx)).1 rfl
        have hYS : Y ∉ S := fun hy => (mem_otherVerts.mp (hS hy)).2 rfl
        rcases ha' with rfl | ⟨ha_rem, ha_lt⟩
        · rcases hfd.1 with ⟨hYX, _⟩ | ⟨hYS', _⟩ | ⟨_, hmin⟩ | hnext
          · exact absurd hYX.symm hXY
          · exact absurd hYS' hYS
          · exact ⟨hmin.1, hmin.2 u hu⟩
          · exact absurd (mem_otherVerts.mp (Finset.mem_sdiff.mp hnext.1).1).2 (by simp)
        · have haO := mem_otherVerts.mp (Finset.mem_sdiff.mp ha_rem).1
          have haS := (Finset.mem_sdiff.mp ha_rem).2
          rcases hfd.1 with ⟨haX, _⟩ | ⟨haS', _⟩ | ⟨haY, _⟩ | hnext
          · exact absurd haX haO.1
          · exact absurd haS' haS
          · exact absurd haY haO.2
          · exact ⟨hnext.2.1, hnext.2.2.2 u hu ha_lt⟩
      cases rest with
      | nil =>
        exact not_lt.mpr hm_le_u.2 huw
      | cons _ _ =>
        by_cases hmu : m₁ = u
        · subst hmu; exact hint.1 hu_av
        · have hmlt : m₁ < u := lt_of_le_of_ne hm_le_u.2 hmu
          exact ih (Nat.succ_pos _) hfd.2 hint.1 hint.2 ⟨m₁, rfl, Or.inr ⟨hm_le_u.1, hmlt⟩⟩ rfl

/-- Descendants of `{X, Y}` in `chainDAG S` are exactly `{X, Y} ∪ rem S` (disjoint from `S`). -/
lemma chainDAG_descXY {hXY : X ≠ Y} {S : Finset (Fin n)} {hS : S ⊆ otherVerts X Y} (v : Fin n) :
    v ∈ descXY (chainDAG X Y hXY S hS) X Y ↔ v = X ∨ v = Y ∨ v ∈ chainRem X Y S := by
  rw [mem_descXY]
  constructor
  · rintro (hXv | hYv)
    · by_cases hvS : v ∈ S
      · have hle := reaches_topo_le (chainDAG X Y hXY S hS).acyclic hXv
        have hXS : X ∉ S := fun hx => (mem_otherVerts.mp (hS hx)).1 rfl
        simp [chainDAG, hXS, hvS] at hle
      · by_cases hvX : v = X
        · exact Or.inl hvX
        · by_cases hvY : v = Y
          · exact Or.inr (Or.inl hvY)
          · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨mem_otherVerts.mpr ⟨hvX, hvY⟩, hvS⟩))
    · by_cases hvS : v ∈ S
      · have hle := reaches_topo_le (chainDAG X Y hXY S hS).acyclic hYv
        have hYS : Y ∉ S := fun hy => (mem_otherVerts.mp (hS hy)).2 rfl
        simp [chainDAG, hYS, hvS, hXY.symm] at hle
      · by_cases hvX : v = X
        · exact Or.inl hvX
        · by_cases hvY : v = Y
          · exact Or.inr (Or.inl hvY)
          · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨mem_otherVerts.mpr ⟨hvX, hvY⟩, hvS⟩))
  · rintro (rfl | rfl | hvrem)
    · exact Or.inl Relation.ReflTransGen.refl
    · exact Or.inr Relation.ReflTransGen.refl
    · rcases chain_reaches_rem_avoid X Y (hXY := hXY) (hS := hS) (Avoid := ∅) hvrem (by simp) (by
        simp) with
        ⟨wp, _, hfp, _, _⟩
      exact Or.inr (DAGWalk.allFwd_reaches hfp)

/-- Predicate capturing when `(A, B; T)` is open to a confounding arc from `{X, Y}`-common-cause
in `chainDAG S`. -/
def ChainPairOpen (S : Finset (Fin n)) (A B : Fin n) (T : Finset (Fin n)) : Prop :=
  (A = X ∧ (B = Y ∨ (B ∈ chainRem X Y S ∧ Y ∉ T ∧ ∀ u ∈ chainRem X Y S, u < B → u ∉ T))) ∨
  (B = X ∧ (A = Y ∨ (A ∈ chainRem X Y S ∧ Y ∉ T ∧ ∀ u ∈ chainRem X Y S, u < A → u ∉ T)))


end ChainFamily
end ImpossibilityFamilies
end SolveAll.RobustConfounderSelectionElicitation

end

end Papers.robust_confounder_elicitation
