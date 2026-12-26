module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "General-Rank Intrinsic Cramér–Rao Lower Bounds and Curvature Geometry on Tucker
Manifolds",
Hexagon 2612.01057v1 (30 November 2026), https://hexagonmath.org/2612.01057v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/tucker-crlb-lean/tree/d0de2c50a5c798576f5e88943bd70189560ae060
-/

public import Papers.tucker_crlb.Part05

/-!
# General-Rank Intrinsic Cramér–Rao Lower Bounds and Curvature Geometry on Tucker Manifolds (Part
6)

Part 6 of 13 of the Lean 4 formalization of Hexagon `2612.01057v1`.
-/

namespace Papers.tucker_crlb

@[expose] public section

open scoped BigOperators Matrix ENNReal
open Finset Filter Topology
namespace SolveAll.TuckerManifoldIntrinsicCRLB
section RealExp

lemma realExp_continuous : Continuous realExp := by
  rw [Metric.continuous_iff]
  intro x ε hε
  let M := realExp x
  have hM : 0 < M := realExp_pos x
  refine ⟨min 1 (ε / (4 * M)), lt_min one_pos (by positivity), fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have h1 : |y - x| ≤ 1 := le_of_lt (lt_of_lt_of_le hy (min_le_left _ _))
  have h2 : |y - x| < ε / (4 * M) := lt_of_lt_of_le hy (min_le_right _ _)
  have hdiff : realExp y - realExp x = M * (realExp (y - x) - 1) := by
    simp only [M]; rw [mul_sub, mul_one, ← realExp_add]; congr 1; ring
  rw [hdiff, abs_mul, abs_of_pos hM]
  have ht := realExp_taylor1_bound h1
  have hsub : |realExp (y - x) - 1| ≤ 3 * |y - x| := by
    have htri := abs_add_le (realExp (y - x) - (1 + (y - x))) (y - x)
    have heq : (realExp (y - x) - (1 + (y - x))) + (y - x) = realExp (y - x) - 1 := by ring
    rw [heq] at htri
    have hsq : |y - x| ^ 2 ≤ |y - x| := by nlinarith [abs_nonneg (y - x)]
    linarith
  have hbound : M * |realExp (y - x) - 1| ≤ 3 * M * |y - x| := by nlinarith
  have hlt : 3 * M * |y - x| < ε := by
    have h4 : 4 * M * |y - x| < ε := by
      have := mul_lt_mul_of_pos_left h2 (by positivity : (0 : ℝ) < 4 * M)
      rwa [mul_div_cancel₀ _ (by positivity : (4 * M) ≠ 0)] at this
    nlinarith [abs_nonneg (y - x)]
  linarith

/-- Even hyperbolic cosine Taylor sandwich for the 1D Gaussian variance identity:
for all `x : ℝ` and `0 < t ≤ 1`,
`x² ≤ (realExp (t * x) + realExp (-(t * x)) - 2) / t² ≤ x² + t² * (realExp x + realExp (-x))`. -/
lemma realExp_cosh_sandwich (x : ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    x ^ 2 ≤ (realExp (t * x) + realExp (-(t * x)) - 2) / t ^ 2 ∧
    (realExp (t * x) + realExp (-(t * x)) - 2) / t ^ 2 ≤
      x ^ 2 + t ^ 2 * (realExp x + realExp (-x)) := by
  -- Express realExp u + realExp (-u) = ∑' k, ((u^k + (-u)^k) / k!)
  have hsum_even : ∀ u : ℝ, realExp u + realExp (-u) =
      ∑' k : ℕ, (u ^ k + (-u) ^ k) / (k.factorial : ℝ) := by
    intro u
    rw [realExp, realExp, ← (summable_exp_term u).tsum_add (summable_exp_term (-u))]
    congr 1; ext k; ring
  have hterm_nn : ∀ (u : ℝ) (k : ℕ), 0 ≤ (u ^ k + (-u) ^ k) / (k.factorial : ℝ) := by
    intro u k
    refine div_nonneg ?_ (factorial_pos_real k).le
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [neg_pow, show (-1 : ℝ) ^ (j + j) = 1 by rw [← two_mul, pow_mul]; norm_num]
      have hsq : 0 ≤ u ^ (j + j) := by rw [← two_mul, pow_mul]; exact pow_nonneg (sq_nonneg u) j
      linarith
    · rw [neg_pow, show (-1 : ℝ) ^ (2 * j + 1) = -1 by rw [pow_succ, pow_mul]; norm_num]
      ring_nf; exact le_rfl
  have hsumm_even : ∀ u : ℝ, Summable (fun k : ℕ => (u ^ k + (-u) ^ k) / (k.factorial : ℝ)) := by
    intro u
    convert (summable_exp_term u).add (summable_exp_term (-u)) using 1
    ext k; ring
  have hsplit := (hsumm_even (t * x)).sum_add_tsum_nat_add 4
  have hsum4 : ∑ k ∈ Finset.range 4, ((t * x) ^ k + (-(t * x)) ^ k) / (k.factorial : ℝ) =
      2 + t ^ 2 * x ^ 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]; ring
  rw [hsum4, ← hsum_even (t * x)] at hsplit
  have htail_eq : realExp (t * x) + realExp (-(t * x)) - 2 - t ^ 2 * x ^ 2 =
      ∑' j : ℕ, ((t * x) ^ (j + 4) + (-(t * x)) ^ (j + 4)) / ((j + 4).factorial : ℝ) := by
    linarith
  have htail_nn : 0 ≤ ∑' j : ℕ,
    ((t * x) ^ (j + 4) + (-(t * x)) ^ (j + 4)) / ((j + 4).factorial : ℝ) :=
    tsum_nonneg fun j => hterm_nn (t * x) (j + 4)
  have htail_ub : ∑' j : ℕ, ((t * x) ^ (j + 4) + (-(t * x)) ^ (j + 4)) / ((j + 4).factorial : ℝ) ≤
      t ^ 4 * (realExp x + realExp (-x)) := by
    rw [hsum_even x, ← tsum_mul_left]
    have hsumm_shift :
      Summable (fun j : ℕ =>
      ((t * x) ^ (j + 4) + (-(t * x)) ^ (j + 4)) / ((j + 4).factorial : ℝ)) :=
      (summable_nat_add_iff 4).mpr (hsumm_even (t * x))
    have hsumm_rhs :
      Summable (fun j : ℕ => t ^ 4 * ((x ^ (j + 4) + (-x) ^ (j + 4)) / ((j + 4).factorial : ℝ))) :=
      ((summable_nat_add_iff 4).mpr (hsumm_even x)).mul_left _
    have h1 : ∑' j : ℕ, ((t * x) ^ (j + 4) + (-(t * x)) ^ (j + 4)) / ((j + 4).factorial : ℝ) ≤
        ∑' j : ℕ, t ^ 4 * ((x ^ (j + 4) + (-x) ^ (j + 4)) / ((j + 4).factorial : ℝ)) := by
      refine hsumm_shift.tsum_le_tsum (fun j => ?_) hsumm_rhs
      have hfac_eq : ((t * x) ^ (j + 4) + (-(t * x)) ^ (j + 4)) / ((j + 4).factorial : ℝ) =
          t ^ (j + 4) * ((x ^ (j + 4) + (-x) ^ (j + 4)) / ((j + 4).factorial : ℝ)) := by
        rw [show -(t * x) = t * (-x) by ring, mul_pow, mul_pow]; ring
      rw [hfac_eq]
      have htpow : t ^ (j + 4) ≤ t ^ 4 := by
        rw [pow_add]
        have h1 : t ^ j ≤ 1 := pow_le_one₀ ht0.le ht1
        nlinarith [pow_nonneg ht0.le 4]
      exact mul_le_mul_of_nonneg_right htpow (hterm_nn x (j + 4))
    have h2 : ∑' j : ℕ, t ^ 4 * ((x ^ (j + 4) + (-x) ^ (j + 4)) / ((j + 4).factorial : ℝ)) ≤
        ∑' k : ℕ, t ^ 4 * ((x ^ k + (-x) ^ k) / (k.factorial : ℝ)) := by
      have hs := ((hsumm_even x).mul_left (t ^ 4)).sum_add_tsum_nat_add 4
      have hnn : 0 ≤ ∑ k ∈ Finset.range 4, t ^ 4 * ((x ^ k + (-x) ^ k) / (k.factorial : ℝ)) :=
        Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg ht0.le 4) (hterm_nn x k)
      linarith
    exact le_trans h1 h2
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht0
  constructor
  · rw [le_div_iff₀ ht2]; linarith
  · rw [div_le_iff₀ ht2]; nlinarith

end RealExp

section DaniellLebesgue

/-- Half-open 1D interval indicator `1_{[a, b)}`. -/
noncomputable def box1 (a b x : ℝ) : ℝ := if a ≤ x ∧ x < b then 1 else 0

/-- Half-open `n`-dimensional box `∏_t [lo t, hi t)`. -/
structure Box (n : ℕ) where
  /-- Lower coordinate endpoints of the half-open box. -/
  lo : Fin n → ℝ
  /-- Upper coordinate endpoints of the half-open box. -/
  hi : Fin n → ℝ
  le : ∀ t : Fin n, lo t ≤ hi t

/-- Indicator function of a half-open `n`-dimensional box. -/
noncomputable def boxInd {n : ℕ} (B : Box n) (y : Fin n → ℝ) : ℝ :=
  ∏ t : Fin n, box1 (B.lo t) (B.hi t) (y t)

/-- Elementary Euclidean volume of a half-open `n`-dimensional box. -/
def boxVol {n : ℕ} (B : Box n) : ℝ :=
  ∏ t : Fin n, (B.hi t - B.lo t)

lemma box1_nonneg (a b x : ℝ) : 0 ≤ box1 a b x := by
  unfold box1; split_ifs <;> norm_num

lemma boxInd_nonneg {n : ℕ} (B : Box n) (y : Fin n → ℝ) : 0 ≤ boxInd B y :=
  Finset.prod_nonneg fun _t _ => box1_nonneg _ _ _

lemma boxInd_le_one {n : ℕ} (B : Box n) (y : Fin n → ℝ) : boxInd B y ≤ 1 := by
  refine Finset.prod_le_one₀ (fun _t _ => box1_nonneg _ _ _) fun _t _ => ?_
  unfold box1; split_ifs <;> norm_num

lemma boxVol_nonneg {n : ℕ} (B : Box n) : 0 ≤ boxVol B :=
  Finset.prod_nonneg fun t _ => sub_nonneg.mpr (B.le t)

/-- Evaluation of a step function representation `L : List (ℝ × Box n)`. -/
noncomputable def evalStep {n : ℕ} (L : List (ℝ × Box n)) (y : Fin n → ℝ) : ℝ :=
  (L.map fun p => p.1 * boxInd p.2 y).sum

/-- Elementary integral of a step function representation `L : List (ℝ × Box n)`. -/
def stepInt {n : ℕ} (L : List (ℝ × Box n)) : ℝ :=
  (L.map fun p => p.1 * boxVol p.2).sum

lemma evalStep_nil {n : ℕ} (y : Fin n → ℝ) : evalStep ([] : List (ℝ × Box n)) y = 0 := rfl
lemma stepInt_nil {n : ℕ} : stepInt ([] : List (ℝ × Box n)) = 0 := rfl

lemma evalStep_append {n : ℕ} (L₁ L₂ : List (ℝ × Box n)) (y : Fin n → ℝ) :
    evalStep (L₁ ++ L₂) y = evalStep L₁ y + evalStep L₂ y := by
  simp [evalStep, List.map_append, List.sum_append]

lemma stepInt_append {n : ℕ} (L₁ L₂ : List (ℝ × Box n)) :
    stepInt (L₁ ++ L₂) = stepInt L₁ + stepInt L₂ := by
  simp [stepInt, List.map_append, List.sum_append]

/-- Scale every coefficient of a step-function representation by `c`. -/
def scaleStep {n : ℕ} (c : ℝ) (L : List (ℝ × Box n)) : List (ℝ × Box n) :=
  L.map fun p => (c * p.1, p.2)

lemma evalStep_scale {n : ℕ} (c : ℝ) (L : List (ℝ × Box n)) (y : Fin n → ℝ) :
    evalStep (scaleStep c L) y = c * evalStep L y := by
  induction L with
  | nil => simp [evalStep, scaleStep]
  | cons p L ih => simp [evalStep, scaleStep, mul_assoc, mul_add] at ih ⊢; linarith

lemma stepInt_scale {n : ℕ} (c : ℝ) (L : List (ℝ × Box n)) :
    stepInt (scaleStep c L) = c * stepInt L := by
  induction L with
  | nil => simp [stepInt, scaleStep]
  | cons p L ih => simp [stepInt, scaleStep, mul_assoc, mul_add] at ih ⊢; linarith

/-- 1D step-function positivity by strong induction on the cardinality of the endpoint set. -/
lemma stepInt1_nonneg_aux :
    ∀ (k : ℕ) (s : Finset ℝ), s.card ≤ k →
      ∀ (L : List (ℝ × Box 1)),
        (∀ p ∈ L, p.2.lo 0 ∈ s ∧ p.2.hi 0 ∈ s) →
        (∀ x : ℝ, 0 ≤ evalStep L (fun _ => x)) →
        0 ≤ stepInt L
  | 0, s, hs, L, hL_mem, _ => by
      have hs_empty : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
      cases L with
      | nil => simp [stepInt]
      | cons p L =>
          exfalso
          have hmem := (hL_mem p List.mem_cons_self).1
          rw [hs_empty] at hmem; exact Finset.notMem_empty _ hmem
  | k + 1, s, hs, L, hL_mem, hL_nn => by
      by_cases hcard : s.card ≤ 1
      · -- All boxes have lo = hi, hence volume 0
        have hzero : stepInt L = 0 := by
          have hsub : ∀ p ∈ L, p.1 * boxVol p.2 = 0 := by
            intro p hp
            have h1 := (hL_mem p hp).1
            have h2 := (hL_mem p hp).2
            have heq : p.2.lo 0 = p.2.hi 0 := Finset.card_le_one.mp hcard _ h1 _ h2
            simp [boxVol, heq]
          clear hL_nn hL_mem hs hcard
          induction L with
          | nil => rfl
          | cons p L ih =>
              simp only [stepInt, List.map_cons, List.sum_cons]
              rw [hsub p List.mem_cons_self, zero_add]
              exact ih fun q hq => hsub q (List.mem_cons_of_mem _ hq)
        linarith
      · have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
        let p₀ := s.min' hs_ne
        have hp₀_mem : p₀ ∈ s := Finset.min'_mem s hs_ne
        let s' := s.erase p₀
        have hs'_eq : s'.card = s.card - 1 := Finset.card_erase_of_mem hp₀_mem
        have hs'_card : s'.card ≤ k := by omega
        have hs'_ne : s'.Nonempty := Finset.card_pos.mp (by omega)
        let p₁ := s'.min' hs'_ne
        have hp₁_mem : p₁ ∈ s' := Finset.min'_mem s' hs'_ne
        have hp₀_lt_p₁ : p₀ < p₁ := by
          have hle : p₀ ≤ p₁ := Finset.min'_le s p₁ (Finset.mem_of_mem_erase hp₁_mem)
          have hne : p₁ ≠ p₀ := (Finset.mem_erase.mp hp₁_mem).1
          exact lt_of_le_of_ne hle hne.symm
        let shiftBox1 (p : ℝ × Box 1) : List (ℝ × Box 1) :=
          if h : p.2.lo 0 = p₀ ∧ p₀ < p.2.hi 0 then
            if h1 : p₁ ≤
              p.2.hi 0 then [(p.1, ⟨fun _ => p₁, p.2.hi, fun t => by fin_cases t; exact h1⟩)]
            else []
          else if p.2.lo 0 = p₀ then [] else [p]
        let L' : List (ℝ × Box 1) := L.flatMap shiftBox1
        let c₀ : ℝ := (L.map fun p => if p.2.lo 0 = p₀ ∧ p₀ < p.2.hi 0 then p.1 else 0).sum
        have hc₀_eq : c₀ = evalStep L (fun _ => (p₀ + p₁) / 2) := by
          have hpt : ∀ p ∈ L, (if p.2.lo 0 = p₀ ∧ p₀ < p.2.hi 0 then p.1 else 0) =
              p.1 * boxInd p.2 (fun _ => (p₀ + p₁) / 2) := by
            intro p hp
            have hlo_mem := (hL_mem p hp).1
            have hhi_mem := (hL_mem p hp).2
            have hlo_ge : p₀ ≤ p.2.lo 0 := Finset.min'_le s _ hlo_mem
            simp only [boxInd, Fin.prod_univ_one, box1]
            by_cases hcond : p.2.lo 0 = p₀ ∧ p₀ < p.2.hi 0
            · have hhi_ge : p₁ ≤ p.2.hi 0 :=
                Finset.min'_le s' _ (Finset.mem_erase.mpr ⟨ne_of_gt hcond.2, hhi_mem⟩)
              rw [ite_eq_left hcond, ite_eq_left ⟨by linarith, by linarith⟩, mul_one]
            · rw [ite_eq_right hcond]
              have hnot : ¬(p.2.lo 0 ≤ (p₀ + p₁) / 2 ∧ (p₀ + p₁) / 2 < p.2.hi 0) := by
                rintro ⟨h1, h2⟩
                apply hcond
                have hlo_eq : p.2.lo 0 = p₀ := by
                  by_contra hne
                  have hge : p₁ ≤ p.2.lo 0 :=
                    Finset.min'_le s' _ (Finset.mem_erase.mpr ⟨hne, hlo_mem⟩)
                  linarith
                exact ⟨hlo_eq, by linarith⟩
              rw [ite_eq_right hnot, mul_zero]
          clear hL_nn hs hcard
          induction L with
          | nil => rfl
          | cons p L ih =>
              simp only [c₀, evalStep, List.map_cons, List.sum_cons]
              rw [hpt p List.mem_cons_self, ih (fun q hq => hL_mem q (List.mem_cons_of_mem _ hq))
                (fun q hq => hpt q (List.mem_cons_of_mem _ hq))]
              rfl
        have hc₀_nn : 0 ≤ c₀ := hc₀_eq ▸ hL_nn ((p₀ + p₁) / 2)
        have hstep_split : stepInt L = c₀ * (p₁ - p₀) + stepInt L' := by
          have hone : ∀ p ∈ L, p.1 * boxVol p.2 =
              (if p.2.lo 0 = p₀ ∧ p₀ < p.2.hi 0 then p.1 else 0) * (p₁ - p₀) +
              stepInt (shiftBox1 p) := by
            intro p hp
            have hhi_mem := (hL_mem p hp).2
            by_cases hcond : p.2.lo 0 = p₀ ∧ p₀ < p.2.hi 0
            · have hhi_ge : p₁ ≤ p.2.hi 0 :=
                Finset.min'_le s' _ (Finset.mem_erase.mpr ⟨ne_of_gt hcond.2, hhi_mem⟩)
              dsimp only [shiftBox1]
              rw [dite_eq_left hcond, dite_eq_left hhi_ge, ite_eq_left hcond]
              simp only [stepInt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                add_zero, boxVol, Fin.prod_univ_one, hcond.1]
              ring
            · by_cases hlo : p.2.lo 0 = p₀
              · have hhi_eq : p.2.hi 0 = p₀ :=
                  le_antisymm (not_lt.mp fun h => hcond ⟨hlo, h⟩) (hlo ▸ p.2.le 0)
                dsimp only [shiftBox1]
                rw [dite_eq_right hcond, ite_eq_left hlo, ite_eq_right hcond]
                simp [stepInt, boxVol, hlo, hhi_eq]
              · dsimp only [shiftBox1]
                rw [dite_eq_right hcond, ite_eq_right hlo, ite_eq_right hcond]
                simp [stepInt]
          clear hL_nn hc₀_eq hc₀_nn hs hcard
          induction L with
          | nil => simp [stepInt, c₀, L']
          | cons p L ih =>
              simp only [stepInt, c₀, L', List.map_cons, List.sum_cons, List.flatMap_cons,
                List.map_append, List.sum_append, add_mul]
              have h1 := hone p List.mem_cons_self
              have h2 := ih (fun q hq => hL_mem q (List.mem_cons_of_mem _ hq))
                (fun q hq => hone q (List.mem_cons_of_mem _ hq))
              simp only [stepInt] at h1 h2
              linarith
        have hL'_mem : ∀ q ∈ L', q.2.lo 0 ∈ s' ∧ q.2.hi 0 ∈ s' := by
          intro q hq
          rcases List.mem_flatMap.mp hq with ⟨p, hpL, hqp⟩
          have hlo_m := (hL_mem p hpL).1
          have hhi_m := (hL_mem p hpL).2
          simp only [shiftBox1] at hqp
          split_ifs at hqp with hcond h1 hlo
          · simp only [List.mem_singleton] at hqp
            subst hqp
            exact ⟨hp₁_mem, Finset.mem_erase.mpr ⟨ne_of_gt hcond.2, hhi_m⟩⟩
          · simp at hqp
          · simp at hqp
          · simp only [List.mem_singleton] at hqp
            subst hqp
            have hlo_gt : p₀ < q.2.lo 0 := lt_of_le_of_ne (Finset.min'_le s _ hlo_m) (Ne.symm hlo)
            have hhi_gt : p₀ < q.2.hi 0 := lt_of_lt_of_le hlo_gt (q.2.le 0)
            exact ⟨Finset.mem_erase.mpr ⟨hlo, hlo_m⟩, Finset.mem_erase.mpr ⟨ne_of_gt hhi_gt, hhi_m⟩⟩
        have hL'_nn : ∀ x : ℝ, 0 ≤ evalStep L' (fun _ => x) := by
          intro x
          by_cases hx : x < p₁
          · have h0 : evalStep L' (fun _ => x) = 0 := by
              have hall0 : ∀ q ∈ L', q.1 * boxInd q.2 (fun _ => x) = 0 := by
                intro q hq
                have hlo_ge : p₁ ≤ q.2.lo 0 := Finset.min'_le s' _ (hL'_mem q hq).1
                simp only [boxInd, Fin.prod_univ_one, box1]
                rw [ite_eq_right (by intro h; linarith), mul_zero]
              have hsum0 : ∀ (M : List (ℝ × Box 1)),
                  (∀ q ∈ M, q.1 * boxInd q.2 (fun _ => x) = 0) → evalStep M (fun _ => x) = 0 := by
                intro M hM
                induction M with
                | nil => rfl
                | cons q M ih =>
                    simp only [evalStep, List.map_cons, List.sum_cons]
                    rw [hM q List.mem_cons_self, zero_add]
                    exact ih fun r hr => hM r (List.mem_cons_of_mem _ hr)
              exact hsum0 L' hall0
            linarith
          · push Not at hx
            have heq : evalStep L' (fun _ => x) = evalStep L (fun _ => x) := by
              have hone : ∀ p ∈ L,
                evalStep (shiftBox1 p) (fun _ => x) = p.1 * boxInd p.2 (fun _ => x) := by
                intro p hp
                have hhi_mem := (hL_mem p hp).2
                by_cases hcond : p.2.lo 0 = p₀ ∧ p₀ < p.2.hi 0
                · have hhi_ge : p₁ ≤ p.2.hi 0 :=
                    Finset.min'_le s' _ (Finset.mem_erase.mpr ⟨ne_of_gt hcond.2, hhi_mem⟩)
                  dsimp only [shiftBox1]
                  rw [dite_eq_left hcond, dite_eq_left hhi_ge]
                  simp only [evalStep, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                    add_zero, boxInd, Fin.prod_univ_one, box1, hcond.1]
                  have h1 : (p₁ ≤ x ∧ x < p.2.hi 0) ↔ (p₀ ≤ x ∧ x < p.2.hi 0) :=
                    ⟨fun h => ⟨le_trans hp₀_lt_p₁.le h.1, h.2⟩, fun h => ⟨hx, h.2⟩⟩
                  by_cases hb : p₁ ≤ x ∧ x < p.2.hi 0
                  · rw [ite_eq_left hb, ite_eq_left (h1.mp hb)]
                  · rw [ite_eq_right hb, ite_eq_right (mt h1.mpr hb)]
                · by_cases hlo : p.2.lo 0 = p₀
                  · have hhi_eq : p.2.hi 0 = p₀ :=
                      le_antisymm (not_lt.mp fun h => hcond ⟨hlo, h⟩) (hlo ▸ p.2.le 0)
                    dsimp only [shiftBox1]
                    rw [dite_eq_right hcond, ite_eq_left hlo]
                    simp only [evalStep, List.map_nil, List.sum_nil, boxInd, Fin.prod_univ_one,
                      box1, hlo, hhi_eq]
                    rw [ite_eq_right (by rintro ⟨h1, h2⟩; linarith), mul_zero]
                  · dsimp only [shiftBox1]
                    rw [dite_eq_right hcond, ite_eq_right hlo]
                    simp [evalStep]
              clear hL_nn hc₀_eq hc₀_nn hstep_split hL'_mem hs hcard
              induction L with
              | nil => rfl
              | cons p L ih =>
                  simp only [L', List.flatMap_cons]
                  rw [evalStep_append, hone p List.mem_cons_self]
                  simp only [evalStep, List.map_cons, List.sum_cons]
                  congr 1
                  exact ih (fun q hq => hL_mem q (List.mem_cons_of_mem _ hq))
                    (fun q hq => hone q (List.mem_cons_of_mem _ hq))
            rw [heq]; exact hL_nn x
        have hL'_int_nn : 0 ≤ stepInt L' :=
          stepInt1_nonneg_aux k s' hs'_card L' hL'_mem hL'_nn
        rw [hstep_split]
        nlinarith

/-- Master positivity theorem for `n`-dimensional step functions:
`(∀ y, 0 ≤ evalStep L y) → 0 ≤ stepInt L` (by induction on `n`). -/
lemma stepInt_nonneg_of_eval_nonneg :
    ∀ {n : ℕ} (L : List (ℝ × Box n)), (∀ y : Fin n → ℝ, 0 ≤ evalStep L y) → 0 ≤ stepInt L
  | 0, L, hnn => by
      have hEq : stepInt L = evalStep L Fin.elim0 := by
        induction L with
        | nil => rfl
        | cons p L _ih =>
            simp only [stepInt, evalStep, List.map_cons, List.sum_cons, boxVol, boxInd,
              Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      rw [hEq]; exact hnn Fin.elim0
  | 1, L, hnn => by
      classical
      let s : Finset ℝ := (L.flatMap fun p => [p.2.lo 0, p.2.hi 0]).toFinset
      refine stepInt1_nonneg_aux s.card s le_rfl L (fun p hp => ?_) (fun x => hnn (fun _ => x))
      constructor <;> exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨p, hp, by simp⟩)
  | n + 2, L, hnn => by
      let tailBox (B : Box (n + 2)) : Box (n + 1) :=
        ⟨fun t => B.lo t.succ, fun t => B.hi t.succ, fun t => B.le t.succ⟩
      let headBox (B : Box (n + 2)) : Box 1 :=
        ⟨fun _ => B.lo 0, fun _ => B.hi 0, fun _ => B.le 0⟩
      let L_head : List (ℝ × Box 1) := L.map fun p => (p.1 * boxVol (tailBox p.2), headBox p.2)
      have hhead_nn : ∀ x : ℝ, 0 ≤ evalStep L_head (fun _ => x) := by
        intro x
        let L_tail : List (ℝ × Box (n + 1)) :=
          L.map fun p => (p.1 * box1 (p.2.lo 0) (p.2.hi 0) x, tailBox p.2)
        have htail_nn : ∀ y : Fin (n + 1) → ℝ, 0 ≤ evalStep L_tail y := by
          intro y
          have hEq : evalStep L_tail y = evalStep L (Fin.cons x y) := by
            clear hnn
            induction L with
            | nil => rfl
            | cons p L ih =>
                simp only [L_tail, evalStep, List.map_cons, List.sum_cons] at ih ⊢
                rw [ih]
                congr 1
                simp only [boxInd, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, tailBox]
                ring
          rw [hEq]; exact hnn (Fin.cons x y)
        have htail_int : stepInt L_tail = evalStep L_head (fun _ => x) := by
          clear hnn htail_nn
          induction L with
          | nil => rfl
          | cons p L ih =>
              simp only [L_tail, L_head, stepInt, evalStep, List.map_cons, List.sum_cons,
                boxInd, Fin.prod_univ_one, headBox] at ih ⊢
              rw [ih]; ring
        rw [← htail_int]
        exact stepInt_nonneg_of_eval_nonneg L_tail htail_nn
      have hstep_eq : stepInt L = stepInt L_head := by
        have hvol_split : ∀ B : Box (n + 2), boxVol B = boxVol (tailBox B) * boxVol (headBox B) :=
          by
          intro B
          simp only [boxVol, headBox, tailBox, Fin.prod_univ_one]
          rw [Fin.prod_univ_succ, mul_comm]
        clear hnn hhead_nn
        induction L with
        | nil => rfl
        | cons p L ih =>
            simp only [L_head, stepInt, List.map_cons, List.sum_cons] at ih ⊢
            rw [ih, hvol_split p.2, mul_assoc]
      rw [hstep_eq]
      exact stepInt_nonneg_of_eval_nonneg L_head (fun z => by
        have hz : z = fun _ => z 0 := funext fun i => by fin_cases i; rfl
        rw [hz]; exact hhead_nn (z 0))

lemma stepInt_le_of_eval_le {n : ℕ} {L₁ L₂ : List (ℝ × Box n)}
    (h : ∀ y, evalStep L₁ y ≤ evalStep L₂ y) : stepInt L₁ ≤ stepInt L₂ := by
  have hnn : ∀ y, 0 ≤ evalStep (L₂ ++ scaleStep (-1) L₁) y := fun y => by
    rw [evalStep_append, evalStep_scale]; linarith [h y]
  have hi := stepInt_nonneg_of_eval_nonneg _ hnn
  rw [stepInt_append, stepInt_scale] at hi
  linarith

lemma stepInt_eq_of_eval_eq {n : ℕ} {L₁ L₂ : List (ℝ × Box n)}
    (h : ∀ y, evalStep L₁ y = evalStep L₂ y) : stepInt L₁ = stepInt L₂ :=
  le_antisymm (stepInt_le_of_eval_le fun y => (h y).le) (stepInt_le_of_eval_le fun y => (h y).ge)

/-- Exact Daniell–Lebesgue outer/upper integral on `ℝⁿ := Fin n → ℝ`. -/
noncomputable def upperInt {n : ℕ} (f : (Fin n → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  sInf { v : ℝ≥0∞ | ∃ (c : ℕ → ℝ) (B : ℕ → Box n),
    (∀ k, 0 ≤ c k) ∧
    (∀ y, f y ≤ ∑' k : ℕ, ENNReal.ofReal (c k * boxInd (B k) y)) ∧
    v = ∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k)) }

lemma upperInt_mono {n : ℕ} {f g : (Fin n → ℝ) → ℝ≥0∞} (h : ∀ y, f y ≤ g y) :
    upperInt f ≤ upperInt g := by
  refine sInf_le_sInf ?_
  rintro v ⟨c, B, hc, hcov, rfl⟩
  exact ⟨c, B, hc, fun y => le_trans (h y) (hcov y), rfl⟩

lemma upperInt_zero {n : ℕ} : upperInt (fun _ : Fin n → ℝ => (0 : ℝ≥0∞)) = 0 := by
  refine le_antisymm ?_ zero_le
  refine sInf_le ⟨fun _ => 0, fun _ => ⟨fun _ => 0, fun _ => 0, fun _ => le_rfl⟩,
    fun _ => le_rfl, fun _ => zero_le, by simp⟩

lemma upperInt_boxInd_le {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (B : Box n) :
    upperInt (fun y => ENNReal.ofReal (c * boxInd B y)) ≤ ENNReal.ofReal (c * boxVol B) := by
  refine sInf_le ⟨fun k => if k = 0 then c else 0, fun _ => B,
    fun k => by dsimp only; split_ifs <;> [exact hc; exact le_rfl], fun y => ?_, ?_⟩
  · rw [tsum_eq_single 0]
    · simp
    · intro k hk; simp [hk]
  · rw [tsum_eq_single 0]
    · simp
    · intro k hk; simp [hk]

/-- Explicit Cantor bijection `ℕ × ℕ ≃ ℕ` for product covers. -/
def natProdEquiv : ℕ × ℕ ≃ ℕ where
  toFun p := Nat.pair p.1 p.2
  invFun n := Nat.unpair n
  left_inv p := Nat.unpair_pair p.1 p.2
  right_inv n := Nat.pair_unpair n

lemma tsum_interleave_ennreal (a b : ℕ → ℝ≥0∞) :
    ∑' k : ℕ, (if k % 2 = 0 then a (k / 2) else b (k / 2)) = (∑' k : ℕ, a k) + (∑' k : ℕ, b k) := by
  let f : ℕ → ℝ≥0∞ := fun k => if k % 2 = 0 then a (k / 2) else b (k / 2)
  have h2N : ∀ N : ℕ, ∑ k ∈ Finset.range (2 * N), f k =
      (∑ k ∈ Finset.range N, a k) + (∑ k ∈ Finset.range N, b k) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ,
          ih, Finset.sum_range_succ, Finset.sum_range_succ]
        have hf1 : f (2 * N) = a N := by dsimp only [f]; simp
        have hf2 : f (2 * N + 1) = b N := by
          dsimp only [f]
          rw [ite_eq_right (by omega), show (2 * N + 1) / 2 = N by omega]
        rw [hf1, hf2]
        abel
  refine le_antisymm ?_ ?_
  · rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun M => ?_
    have hle : ∑ k ∈ Finset.range M, f k ≤ ∑ k ∈ Finset.range (2 * M), f k :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    rw [h2N M] at hle
    exact le_trans hle (add_le_add (sum_le_tsum _) (sum_le_tsum _))
  · rw [ENNReal.tsum_eq_iSup_nat (f := a), ENNReal.tsum_eq_iSup_nat (f := b)]
    rw [ENNReal.iSup_add]
    refine iSup_le fun N => ?_
    rw [ENNReal.add_iSup]
    refine iSup_le fun M => ?_
    let K := max N M
    have h1 : ∑ k ∈ Finset.range N, a k ≤ ∑ k ∈ Finset.range K, a k :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_left N M))
    have h2 : ∑ k ∈ Finset.range M, b k ≤ ∑ k ∈ Finset.range K, b k :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_right N M))
    calc (∑ k ∈ Finset.range N, a k) + (∑ k ∈ Finset.range M, b k)
        ≤ (∑ k ∈ Finset.range K, a k) + (∑ k ∈ Finset.range K, b k) := add_le_add h1 h2
      _ = ∑ k ∈ Finset.range (2 * K), f k := (h2N K).symm
      _ ≤ ∑' k : ℕ, f k := sum_le_tsum _

lemma upperInt_add_le {n : ℕ} (f g : (Fin n → ℝ) → ℝ≥0∞) :
    upperInt (fun y => f y + g y) ≤ upperInt f + upperInt g := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε htop => ?_
  have hf_lt : upperInt f < ⊤ := lt_of_le_of_lt le_self_add htop
  have hg_lt : upperInt g < ⊤ := lt_of_le_of_lt le_add_self htop
  have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 :=
    ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' (by norm_num)
  obtain ⟨vf, ⟨cf, Bf, hcf, hcovf, rfl⟩, hvf⟩ :=
    sInf_lt_iff.mp (ENNReal.lt_add_right hf_lt.ne hε2.ne')
  obtain ⟨vg, ⟨cg, Bg, hcg, hcovg, rfl⟩, hvg⟩ :=
    sInf_lt_iff.mp (ENNReal.lt_add_right hg_lt.ne hε2.ne')
  let c : ℕ → ℝ := fun k => if k % 2 = 0 then cf (k / 2) else cg (k / 2)
  let B : ℕ → Box n := fun k => if k % 2 = 0 then Bf (k / 2) else Bg (k / 2)
  have hc : ∀ k, 0 ≤ c k := fun k => by dsimp [c]; split_ifs <;> [exact hcf _; exact hcg _]
  have hcov : ∀ y, f y + g y ≤ ∑' k : ℕ, ENNReal.ofReal (c k * boxInd (B k) y) := by
    intro y
    have heq : (∑' k : ℕ, ENNReal.ofReal (c k * boxInd (B k) y)) =
        (∑' k : ℕ, ENNReal.ofReal (cf k * boxInd (Bf k) y)) +
        (∑' k : ℕ, ENNReal.ofReal (cg k * boxInd (Bg k) y)) := by
      rw [← tsum_interleave_ennreal]
      congr 1; ext k; dsimp [c, B]; split_ifs <;> rfl
    rw [heq]
    exact add_le_add (hcovf y) (hcovg y)
  have hvol : (∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k))) =
      (∑' k : ℕ, ENNReal.ofReal (cf k * boxVol (Bf k))) +
      (∑' k : ℕ, ENNReal.ofReal (cg k * boxVol (Bg k))) := by
    rw [← tsum_interleave_ennreal]
    congr 1; ext k; dsimp [c, B]; split_ifs <;> rfl
  have hle : upperInt (fun y => f y + g y) ≤ ∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k)) :=
    sInf_le ⟨c, B, hc, hcov, rfl⟩
  rw [hvol] at hle
  have hε_split : (ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2 = (ε : ℝ≥0∞) := ENNReal.add_halves _
  calc upperInt (fun y => f y + g y)
      ≤ (∑' k : ℕ, ENNReal.ofReal (cf k * boxVol (Bf k))) +
        (∑' k : ℕ, ENNReal.ofReal (cg k * boxVol (Bg k))) := hle
    _ ≤ (upperInt f + (ε : ℝ≥0∞) / 2) + (upperInt g + (ε : ℝ≥0∞) / 2) :=
        add_le_add hvf.le hvg.le
    _ = upperInt f + upperInt g + ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2) := by ring
    _ = upperInt f + upperInt g + (ε : ℝ≥0∞) := by rw [hε_split]

lemma upperInt_finset_sum_le {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin n → ℝ) → ℝ≥0∞) :
    upperInt (fun y => ∑ i ∈ s, f i y) ≤ ∑ i ∈ s, upperInt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [upperInt_zero]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact le_trans (upperInt_add_le _ _) (add_le_add le_rfl ih)

lemma upperInt_smul_le {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (f : (Fin n → ℝ) → ℝ≥0∞) :
    upperInt (fun y => ENNReal.ofReal a * f y) ≤ ENNReal.ofReal a * upperInt f := by
  by_cases ha0 : a = 0
  · subst ha0; simp [upperInt_zero]
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  by_cases htop : upperInt f = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha_pos).ne']; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have ha_ne : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha_pos).ne'
  have hδ : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / ENNReal.ofReal a :=
    ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' ENNReal.ofReal_ne_top
  obtain ⟨v, ⟨c, B, hc, hcov, rfl⟩, hv⟩ :=
    sInf_lt_iff.mp (ENNReal.lt_add_right htop hδ.ne')
  have hle : upperInt (fun y => ENNReal.ofReal a * f y) ≤
      ∑' k : ℕ, ENNReal.ofReal ((a * c k) * boxVol (B k)) := by
    refine sInf_le ⟨fun k => a * c k, B, fun k => mul_nonneg ha (hc k), fun y => ?_, rfl⟩
    calc ENNReal.ofReal a * f y
        ≤ ENNReal.ofReal a * ∑' k : ℕ, ENNReal.ofReal (c k * boxInd (B k) y) :=
          mul_le_mul_right (hcov y) _
      _ = ∑' k : ℕ, ENNReal.ofReal a * ENNReal.ofReal (c k * boxInd (B k) y) :=
          (ENNReal.tsum_mul_left).symm
      _ = ∑' k : ℕ, ENNReal.ofReal ((a * c k) * boxInd (B k) y) := by
          congr 1; ext k; rw [← ENNReal.ofReal_mul ha, mul_assoc]
  have hvol : (∑' k : ℕ, ENNReal.ofReal ((a * c k) * boxVol (B k))) =
      ENNReal.ofReal a * ∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k)) := by
    rw [← ENNReal.tsum_mul_left]
    congr 1; ext k; rw [← ENNReal.ofReal_mul ha, mul_assoc]
  rw [hvol] at hle
  calc upperInt (fun y => ENNReal.ofReal a * f y)
      ≤ ENNReal.ofReal a * ∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k)) := hle
    _ ≤ ENNReal.ofReal a * (upperInt f + (ε : ℝ≥0∞) / ENNReal.ofReal a) :=
        mul_le_mul_right hv.le _
    _ = ENNReal.ofReal a * upperInt f + ENNReal.ofReal a * ((ε : ℝ≥0∞) / ENNReal.ofReal a) :=
        mul_add _ _ _
    _ = ENNReal.ofReal a * upperInt f + (ε : ℝ≥0∞) := by
        rw [ENNReal.mul_div_cancel ha_ne ENNReal.ofReal_ne_top]

lemma upperInt_smul_eq {n : ℕ} {a : ℝ} (ha : 0 < a) (f : (Fin n → ℝ) → ℝ≥0∞) :
    upperInt (fun y => ENNReal.ofReal a * f y) = ENNReal.ofReal a * upperInt f := by
  refine le_antisymm (upperInt_smul_le ha.le f) ?_
  have h := upperInt_smul_le (inv_nonneg.mpr ha.le) (fun y => ENNReal.ofReal a * f y)
  have heq : (fun y => ENNReal.ofReal a⁻¹ * (ENNReal.ofReal a * f y)) = f := by
    ext y
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le), inv_mul_cancel₀ ha.ne',
      ENNReal.ofReal_one, one_mul]
  rw [heq] at h
  have hmul := mul_le_mul_right h (ENNReal.ofReal a)
  rwa [← mul_assoc, ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne',
    ENNReal.ofReal_one, one_mul] at hmul

/-- Translate a box by `a : Fin n → ℝ`. -/
def shiftBox {n : ℕ} (a : Fin n → ℝ) (B : Box n) : Box n :=
  ⟨fun t => B.lo t + a t, fun t => B.hi t + a t, fun t => by linarith [B.le t]⟩

lemma boxInd_shiftBox {n : ℕ} (a : Fin n → ℝ) (B : Box n) (y : Fin n → ℝ) :
    boxInd (shiftBox a B) y = boxInd B (fun t => y t - a t) := by
  simp only [boxInd, shiftBox, box1]
  refine Finset.prod_congr rfl fun t _ => ?_
  have hiff : (B.lo t + a t ≤ y t ∧ y t < B.hi t + a t) ↔
    (B.lo t ≤ y t - a t ∧ y t - a t < B.hi t) := by
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  by_cases h : B.lo t + a t ≤ y t ∧ y t < B.hi t + a t
  · simp [h, hiff.mp h]
  · simp [h, mt hiff.mpr h]

lemma boxVol_shiftBox {n : ℕ} (a : Fin n → ℝ) (B : Box n) : boxVol (shiftBox a B) = boxVol B := by
  simp only [boxVol, shiftBox]
  exact Finset.prod_congr rfl fun t _ => by ring

lemma upperInt_translate {n : ℕ} (a : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ≥0∞) :
    upperInt (fun y => f (fun t => y t - a t)) = upperInt f := by
  have hle : ∀ (b : Fin n → ℝ) (g : (Fin n → ℝ) → ℝ≥0∞),
      upperInt (fun y => g (fun t => y t - b t)) ≤ upperInt g := by
    intro b g
    refine sInf_le_sInf ?_
    rintro v ⟨c, B, hc, hcov, rfl⟩
    refine ⟨c, fun k => shiftBox b (B k), hc, fun y => ?_, ?_⟩
    · simpa [boxInd_shiftBox] using hcov (fun t => y t - b t)
    · simp [boxVol_shiftBox]
  refine le_antisymm (hle a f) ?_
  have h := hle (-a) (fun y => f (fun t => y t - a t))
  convert h using 1
  congr 1; ext y; congr 1; ext t; simp

/-- Scale a box by `s > 0`. -/
def dilateBox {n : ℕ} {s : ℝ} (hs : 0 < s) (B : Box n) : Box n :=
  ⟨fun t => s * B.lo t, fun t => s * B.hi t, fun t => mul_le_mul_of_nonneg_left (B.le t) hs.le⟩

lemma boxInd_dilateBox {n : ℕ} {s : ℝ} (hs : 0 < s) (B : Box n) (y : Fin n → ℝ) :
    boxInd (dilateBox hs B) y = boxInd B (fun t => s⁻¹ * y t) := by
  simp only [boxInd, dilateBox, box1]
  refine Finset.prod_congr rfl fun t _ => ?_
  have hiff : (s * B.lo t ≤ y t ∧ y t < s * B.hi t) ↔
      (B.lo t ≤ s⁻¹ * y t ∧ s⁻¹ * y t < B.hi t) := by
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hs.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul] at this
      · have := mul_lt_mul_of_pos_left h2 (inv_pos.mpr hs)
        rwa [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul] at this
    · rintro ⟨h1, h2⟩
      constructor
      · have := mul_le_mul_of_nonneg_left h1 hs.le
        rwa [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at this
      · have := mul_lt_mul_of_pos_left h2 hs
        rwa [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at this
  by_cases h : s * B.lo t ≤ y t ∧ y t < s * B.hi t
  · simp [h, hiff.mp h]
  · simp [h, mt hiff.mpr h]

lemma boxVol_dilateBox {n : ℕ} {s : ℝ} (hs : 0 < s) (B : Box n) :
    boxVol (dilateBox hs B) = s ^ n * boxVol B := by
  simp only [boxVol, dilateBox]
  calc ∏ t : Fin n, (s * B.hi t - s * B.lo t)
      = ∏ t : Fin n, (s * (B.hi t - B.lo t)) := Finset.prod_congr rfl fun t _ => by ring
    _ = (∏ _t : Fin n, s) * ∏ t : Fin n, (B.hi t - B.lo t) := Finset.prod_mul_distrib
    _ = s ^ n * ∏ t : Fin n, (B.hi t - B.lo t) := by simp

lemma upperInt_dilate {n : ℕ} {s : ℝ} (hs : 0 < s) (f : (Fin n → ℝ) → ℝ≥0∞) :
    upperInt (fun y => f (fun t => s * y t)) = ENNReal.ofReal ((s⁻¹) ^ n) * upperInt f := by
  have hle : ∀ {r : ℝ} (hr : 0 < r) (g : (Fin n → ℝ) → ℝ≥0∞),
      upperInt (fun y => g (fun t => r * y t)) ≤ ENNReal.ofReal ((r⁻¹) ^ n) * upperInt g := by
    intro r hr g
    by_cases htop : upperInt g = ⊤
    · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (pow_pos (inv_pos.mpr hr) n)).ne']
      exact le_top
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hrn_pos : 0 < (r⁻¹) ^ n := pow_pos (inv_pos.mpr hr) n
    have hrn_ne : ENNReal.ofReal ((r⁻¹) ^ n) ≠ 0 := (ENNReal.ofReal_pos.mpr hrn_pos).ne'
    have hδ : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / ENNReal.ofReal ((r⁻¹) ^ n) :=
      ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' ENNReal.ofReal_ne_top
    obtain ⟨v, ⟨c, B, hc, hcov, rfl⟩, hv⟩ := sInf_lt_iff.mp (ENNReal.lt_add_right htop hδ.ne')
    have h1 : upperInt (fun y => g (fun t => r * y t)) ≤
        ∑' k : ℕ, ENNReal.ofReal (c k * boxVol (dilateBox (inv_pos.mpr hr) (B k))) := by
      refine sInf_le ⟨c, fun k => dilateBox (inv_pos.mpr hr) (B k), hc, fun y => ?_, rfl⟩
      simpa [boxInd_dilateBox, inv_inv] using hcov (fun t => r * y t)
    have hvol : (∑' k : ℕ, ENNReal.ofReal (c k * boxVol (dilateBox (inv_pos.mpr hr) (B k)))) =
        ENNReal.ofReal ((r⁻¹) ^ n) * ∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k)) := by
      rw [← ENNReal.tsum_mul_left]
      congr 1; ext k
      rw [boxVol_dilateBox, ← ENNReal.ofReal_mul hrn_pos.le]
      congr 1; ring
    rw [hvol] at h1
    calc upperInt (fun y => g (fun t => r * y t))
        ≤ ENNReal.ofReal ((r⁻¹) ^ n) * ∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k)) := h1
      _ ≤ ENNReal.ofReal ((r⁻¹) ^ n) * (upperInt g + (ε : ℝ≥0∞) / ENNReal.ofReal ((r⁻¹) ^ n)) :=
          mul_le_mul_right hv.le _
      _ = ENNReal.ofReal ((r⁻¹) ^ n) * upperInt g + (ε : ℝ≥0∞) := by
          rw [mul_add, ENNReal.mul_div_cancel hrn_ne ENNReal.ofReal_ne_top]
  refine le_antisymm (hle hs f) ?_
  have h2 := hle (inv_pos.mpr hs) (fun y => f (fun t => s * y t))
  have heq : (fun y : Fin n → ℝ => f (fun t => s * (s⁻¹ * y t))) = f := by
    ext y; congr 1; ext t; rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  rw [heq, inv_inv] at h2
  have hmul := mul_le_mul_right h2 (ENNReal.ofReal ((s⁻¹) ^ n))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hs.le) n), ← mul_pow,
    inv_mul_cancel₀ hs.ne', one_pow, ENNReal.ofReal_one, one_mul] at hmul
  exact hmul

/-- Continuous enlargement of box volume: for any box `B` and `δ > 0`, there exists `η > 0`
such that enlarging `hi` by `η` in every coordinate increases `boxVol` by at most `δ`. -/
lemma exists_enlarge_boxVol_le {n : ℕ} (B : Box n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, (∏ t : Fin n, (B.hi t - B.lo t + η)) ≤ boxVol B + δ := by
  have hcont : Continuous (fun η : ℝ => ∏ t : Fin n, (B.hi t - B.lo t + η)) :=
    continuous_finsetProd _ fun t _ => continuous_const.add continuous_id
  have h0 : (∏ t : Fin n, (B.hi t - B.lo t + (0 : ℝ))) = boxVol B := by simp [boxVol]
  have hlim : Tendsto (fun η : ℝ => ∏ t : Fin n, (B.hi t - B.lo t + η)) (𝓝 0) (𝓝 (boxVol B)) := by
    rw [← h0]; exact hcont.continuousAt
  rw [Metric.tendsto_nhds_nhds] at hlim
  obtain ⟨r, hr, hball⟩ := hlim δ hδ
  refine ⟨r / 2, half_pos hr, ?_⟩
  have hdist := hball (show dist (r / 2) 0 < r by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; linarith)
  rw [Real.dist_eq] at hdist
  linarith [(abs_lt.mp hdist).2]

lemma upperInt_neg {n : ℕ} (f : (Fin n → ℝ) → ℝ≥0∞) :
    upperInt (fun y => f (-y)) = upperInt f := by
  have hle : ∀ g : (Fin n → ℝ) → ℝ≥0∞, upperInt (fun y => g (-y)) ≤ upperInt g := by
    intro g
    refine ENNReal.le_of_forall_pos_le_add fun ε hε htop => ?_
    have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 :=
      ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' (by norm_num)
    obtain ⟨v, ⟨c, B, hc, hcov, rfl⟩, hv⟩ := sInf_lt_iff.mp (ENNReal.lt_add_right htop.ne hε2.ne')
    -- For each k, enlarge negated box [-hi, -lo] to [-hi, -lo + η_k) with excess ≤ (ε/4) *
    -- (1/2)^k / (c k + 1)
    have hη_ex : ∀ k : ℕ, ∃ η > 0,
        (∏ t : Fin n, ((B k).hi t - (B k).lo t + η)) ≤
          boxVol (B k) + ((ε : ℝ) / 4) * (1 / 2 : ℝ) ^ k / (c k + 1) := by
      intro k
      have hpos : 0 < ((ε : ℝ) / 4) * (1 / 2 : ℝ) ^ k / (c k + 1) := by
        have hεr : (0 : ℝ) < (ε : ℝ) := hε
        have hck : 0 < c k + 1 := by linarith [hc k]
        positivity
      exact exists_enlarge_boxVol_le (B k) hpos
    choose η hη_pos hη_vol using hη_ex
    let B' : ℕ → Box n := fun k =>
      ⟨fun t => -(B k).hi t, fun t => -(B k).lo t + η k,
        fun t => by linarith [(B k).le t, hη_pos k]⟩
    have hcov' : ∀ y, g (-y) ≤ ∑' k : ℕ, ENNReal.ofReal (c k * boxInd (B' k) y) := by
      intro y
      refine le_trans (hcov (-y)) (tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal ?_)
      refine mul_le_mul_of_nonneg_left ?_ (hc k)
      refine Finset.prod_le_prod₀ (fun t _ => box1_nonneg _ _ _) fun t _ => ?_
      simp only [box1, B', Pi.neg_apply]
      by_cases h : (B k).lo t ≤ -y t ∧ -y t < (B k).hi t
      · have h' : -(B k).hi t ≤ y t ∧ y t < -(B k).lo t + η k :=
          ⟨by linarith, by linarith [hη_pos k]⟩
        simp [h, h']
      · simp only [h, ↓reduceIte]; split_ifs <;> norm_num
    have h1 : upperInt (fun y => g (-y)) ≤ ∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B' k)) :=
      sInf_le ⟨c, B', hc, hcov', rfl⟩
    have hvol_k : ∀ k : ℕ, ENNReal.ofReal (c k * boxVol (B' k)) ≤
        ENNReal.ofReal (c k * boxVol (B k)) + ENNReal.ofReal (((ε : ℝ) / 4) * (1 / 2 : ℝ) ^ k) := by
      intro k
      rw [← ENNReal.ofReal_add (mul_nonneg (hc k) (boxVol_nonneg _))
        (by have hεr : (0 : ℝ) < (ε : ℝ) := hε; positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hbv : boxVol (B' k) = ∏ t : Fin n, ((B k).hi t - (B k).lo t + η k) := by
        simp only [boxVol, B']; exact Finset.prod_congr rfl fun t _ => by ring
      rw [hbv]
      have hmul := mul_le_mul_of_nonneg_left (hη_vol k) (hc k)
      have hfrac : c k * (((ε : ℝ) / 4) * (1 / 2 : ℝ) ^ k / (c k + 1)) ≤
          ((ε : ℝ) / 4) * (1 / 2 : ℝ) ^ k := by
        have hεr : (0 : ℝ) < (ε : ℝ) := hε
        have hck : 0 < c k + 1 := by linarith [hc k]
        have hnum : 0 ≤ ((ε : ℝ) / 4) * (1 / 2 : ℝ) ^ k := by positivity
        rw [mul_div_assoc', div_le_iff₀ hck]
        nlinarith [hc k]
      linarith
    have hgeom_sum : (∑' k : ℕ, ENNReal.ofReal (((ε : ℝ) / 4) * (1 / 2 : ℝ) ^ k)) =
        (ε : ℝ≥0∞) / 2 := by
      have hsumm : Summable (fun k : ℕ => ((ε : ℝ) / 4) * (1 / 2 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hnn : ∀ k : ℕ, 0 ≤ ((ε : ℝ) / 4) * (1 / 2 : ℝ) ^ k := fun k => by
        have hεr : (0 : ℝ) < (ε : ℝ) := hε; positivity
      rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsumm, tsum_mul_left,
        tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      have hval : ((ε : ℝ) / 4) * (1 - (1 / 2 : ℝ))⁻¹ = (ε : ℝ) / 2 := by ring
      rw [hval, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      simp [ENNReal.ofReal_coe_nnreal]
    calc upperInt (fun y => g (-y))
        ≤ ∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B' k)) := h1
      _ ≤ ∑' k : ℕ, (ENNReal.ofReal (c k * boxVol (B k)) +
            ENNReal.ofReal (((ε : ℝ) / 4) * (1 / 2 : ℝ) ^ k)) := tsum_le_tsum hvol_k
      _ = (∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k))) +
          (∑' k : ℕ, ENNReal.ofReal (((ε : ℝ) / 4) * (1 / 2 : ℝ) ^ k)) := tsum_add
      _ = (∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k))) + (ε : ℝ≥0∞) / 2 := by rw [hgeom_sum]
      _ ≤ (upperInt g + (ε : ℝ≥0∞) / 2) + (ε : ℝ≥0∞) / 2 := add_le_add hv.le le_rfl
      _ = upperInt g + ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2) := add_assoc _ _ _
      _ = upperInt g + (ε : ℝ≥0∞) := by rw [ENNReal.add_halves]
  refine le_antisymm (hle f) ?_
  have h := hle (fun y => f (-y))
  simpa using h

/-- Combine a 1D box and an `n`-dimensional box into an `(n + 1)`-dimensional box. -/
def consBox {n : ℕ} (B₀ : Box 1) (B₁ : Box n) : Box (n + 1) :=
  ⟨Fin.cons (B₀.lo 0) B₁.lo, Fin.cons (B₀.hi 0) B₁.hi, Fin.cases (B₀.le 0) B₁.le⟩

lemma boxInd_consBox {n : ℕ} (B₀ : Box 1) (B₁ : Box n) (y : Fin (n + 1) → ℝ) :
    boxInd (consBox B₀ B₁) y = boxInd B₀ (fun _ => y 0) * boxInd B₁ (fun t => y t.succ) := by
  simp [boxInd, consBox, Fin.prod_univ_succ]

lemma boxVol_consBox {n : ℕ} (B₀ : Box 1) (B₁ : Box n) :
    boxVol (consBox B₀ B₁) = boxVol B₀ * boxVol B₁ := by
  simp [boxVol, consBox, Fin.prod_univ_succ]

/-- Product upper integral bound (1D × `n`D, finite factors). -/
lemma upperInt_cons_prod_le {n : ℕ} (f₀ : (Fin 1 → ℝ) → ℝ≥0∞) (g : (Fin n → ℝ) → ℝ≥0∞)
    (hf : upperInt f₀ ≠ ⊤) (hg : upperInt g ≠ ⊤) :
    upperInt (fun y : Fin (n + 1) → ℝ => f₀ (fun _ => y 0) * g (fun t => y t.succ)) ≤
      upperInt f₀ * upperInt g := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  set a := (upperInt f₀).toReal
  set b := (upperInt g).toReal
  have ha_nn : 0 ≤ a := ENNReal.toReal_nonneg
  have hb_nn : 0 ≤ b := ENNReal.toReal_nonneg
  have ha_eq : ENNReal.ofReal a = upperInt f₀ := ENNReal.ofReal_toReal hf
  have hb_eq : ENNReal.ofReal b = upperInt g := ENNReal.ofReal_toReal hg
  let δ : ℝ := min 1 ((ε : ℝ) / (a + b + 1))
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε (by linarith))
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_mul : δ * (a + b + 1) ≤ (ε : ℝ) := by
    have h1 : δ ≤ (ε : ℝ) / (a + b + 1) := min_le_right _ _
    have hden : 0 < a + b + 1 := by linarith
    exact (le_div_iff₀ hden).mp h1
  obtain ⟨v₀, ⟨c₀, B₀, hc₀, hcov₀, rfl⟩, hv₀⟩ :=
    sInf_lt_iff.mp (ENNReal.lt_add_right hf (ENNReal.ofReal_pos.mpr hδ_pos).ne')
  obtain ⟨v₁, ⟨c₁, B₁, hc₁, hcov₁, rfl⟩, hv₁⟩ :=
    sInf_lt_iff.mp (ENNReal.lt_add_right hg (ENNReal.ofReal_pos.mpr hδ_pos).ne')
  let c : ℕ → ℝ := fun k => c₀ (natProdEquiv.symm k).1 * c₁ (natProdEquiv.symm k).2
  let B : ℕ → Box (n + 1) :=
    fun k => consBox (B₀ (natProdEquiv.symm k).1) (B₁ (natProdEquiv.symm k).2)
  have hc : ∀ k, 0 ≤ c k := fun k => mul_nonneg (hc₀ _) (hc₁ _)
  have htsum_prod : ∀ (u v : ℕ → ℝ≥0∞),
      (∑' k : ℕ, u (natProdEquiv.symm k).1 * v (natProdEquiv.symm k).2) =
        (∑' i : ℕ, u i) * (∑' j : ℕ, v j) := by
    intro u v
    calc (∑' k : ℕ, u (natProdEquiv.symm k).1 * v (natProdEquiv.symm k).2)
        = ∑' p : ℕ × ℕ, u p.1 * v p.2 := by
            rw [← natProdEquiv.tsum_eq]
            congr 1; ext p; simp
      _ = ∑' i : ℕ, ∑' j : ℕ, u i * v j := tsum_prod'
      _ = ∑' i : ℕ, u i * (∑' j : ℕ, v j) := by
            congr 1; ext i; exact ENNReal.tsum_mul_left
      _ = (∑' i : ℕ, u i) * (∑' j : ℕ, v j) := ENNReal.tsum_mul_right
  have hcov : ∀ y : Fin (n + 1) → ℝ,
      f₀ (fun _ => y 0) * g (fun t => y t.succ) ≤
        ∑' k : ℕ, ENNReal.ofReal (c k * boxInd (B k) y) := by
    intro y
    have hsplit : (∑' k : ℕ, ENNReal.ofReal (c k * boxInd (B k) y)) =
        (∑' i : ℕ, ENNReal.ofReal (c₀ i * boxInd (B₀ i) (fun _ => y 0))) *
        (∑' j : ℕ, ENNReal.ofReal (c₁ j * boxInd (B₁ j) (fun t => y t.succ))) := by
      rw [← htsum_prod]
      congr 1; ext k
      dsimp only [c, B]
      rw [boxInd_consBox, ← ENNReal.ofReal_mul (mul_nonneg (hc₀ _) (boxInd_nonneg _ _))]
      congr 1; ring
    rw [hsplit]
    exact mul_le_mul' (hcov₀ (fun _ => y 0)) (hcov₁ (fun t => y t.succ))
  have hvol : (∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k))) =
      (∑' i : ℕ, ENNReal.ofReal (c₀ i * boxVol (B₀ i))) *
      (∑' j : ℕ, ENNReal.ofReal (c₁ j * boxVol (B₁ j))) := by
    rw [← htsum_prod]
    congr 1; ext k
    dsimp only [c, B]
    rw [boxVol_consBox, ← ENNReal.ofReal_mul (mul_nonneg (hc₀ _) (boxVol_nonneg _))]
    congr 1; ring
  have h1 : upperInt (fun y : Fin (n + 1) → ℝ => f₀ (fun _ => y 0) * g (fun t => y t.succ)) ≤
      ∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k)) :=
    sInf_le ⟨c, B, hc, hcov, rfl⟩
  rw [hvol] at h1
  have hmul_le : (upperInt f₀ + ENNReal.ofReal δ) * (upperInt g + ENNReal.ofReal δ) ≤
      upperInt f₀ * upperInt g + (ε : ℝ≥0∞) := by
    rw [← ha_eq, ← hb_eq, ← ENNReal.ofReal_add ha_nn hδ_pos.le,
      ← ENNReal.ofReal_add hb_nn hδ_pos.le,
      ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul ha_nn,
      ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_add (mul_nonneg ha_nn hb_nn) (NNReal.coe_nonneg ε)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith
  exact le_trans h1 (le_trans (mul_le_mul' hv₀.le hv₁.le) hmul_le)

/-- Product upper integral bound for arbitrary `n` factors with finite upper integrals. -/
lemma upperInt_prod_le :
    ∀ {n : ℕ} (f : Fin n → (Fin 1 → ℝ) → ℝ≥0∞),
      (∀ t, upperInt (f t) ≠ ⊤) →
      upperInt (fun y : Fin n → ℝ => ∏ t : Fin n, f t (fun _ => y t)) ≤
        ∏ t : Fin n, upperInt (f t)
  | 0, _, _ => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      refine sInf_le ⟨fun k => if k = 0 then 1 else 0, fun _ =>
        ⟨Fin.elim0, Fin.elim0, fun t => Fin.elim0 t⟩,
        fun k => by dsimp only; split_ifs <;> norm_num, fun y => ?_, ?_⟩
      · rw [tsum_eq_single 0]
        · simp [boxInd]
        · intro k hk; simp [hk]
      · rw [tsum_eq_single 0]
        · simp [boxVol]
        · intro k hk; simp [hk]
  | n + 1, f, hf => by
      have htail_lt : upperInt (fun y : Fin n → ℝ => ∏ t : Fin n, f t.succ (fun _ => y t)) ≠ ⊤ := by
        have hle := upperInt_prod_le (fun t : Fin n => f t.succ) (fun t => hf t.succ)
        have hprod_ne : (∏ t : Fin n, upperInt (f t.succ)) ≠ ⊤ :=
          ENNReal.prod_ne_top fun t _ => hf t.succ
        exact ne_of_lt (lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr hprod_ne))
      have h1 := upperInt_cons_prod_le (f 0)
        (fun y : Fin n → ℝ => ∏ t : Fin n, f t.succ (fun _ => y t)) (hf 0) htail_lt
      have h2 := upperInt_prod_le (fun t : Fin n => f t.succ) (fun t => hf t.succ)
      simp_rw [Fin.prod_univ_succ]
      exact le_trans h1 (mul_le_mul_right h2 _)

/-- Helper: shrinking a strictly non-degenerate box loses arbitrarily little volume. -/
lemma exists_shrink_boxVol_ge {n : ℕ} (B : Box n) (hstrict : ∀ t, B.lo t < B.hi t)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, (∀ t, B.lo t + η < B.hi t - η) ∧
      boxVol B - δ ≤ ∏ t : Fin n, ((B.hi t - η) - (B.lo t + η)) := by
  have hcont : Continuous (fun η : ℝ => ∏ t : Fin n, ((B.hi t - η) - (B.lo t + η))) :=
    continuous_finsetProd _ fun t _ =>
      (continuous_const.sub continuous_id).sub (continuous_const.add continuous_id)
  have h0 : (∏ t : Fin n, ((B.hi t - (0 : ℝ)) - (B.lo t + (0 : ℝ)))) = boxVol B := by
    simp [boxVol]
  have hlim :
    Tendsto (fun η : ℝ => ∏ t : Fin n, ((B.hi t - η) - (B.lo t + η))) (𝓝 0) (𝓝 (boxVol B)) := by
    rw [← h0]; exact hcont.continuousAt
  rw [Metric.tendsto_nhds_nhds] at hlim
  obtain ⟨r, hr, hball⟩ := hlim δ hδ
  have hgap : ∃ m > 0, ∀ t : Fin n, m ≤ (B.hi t - B.lo t) / 2 := by
    by_cases hn : n = 0
    · subst hn; exact ⟨1, one_pos, fun t => Fin.elim0 t⟩
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
      let s := Finset.univ.image (fun t : Fin n => (B.hi t - B.lo t) / 2)
      have hs : s.Nonempty := hne.image _
      refine ⟨s.min' hs, ?_, fun t =>
        Finset.min'_le s _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))⟩
      obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (Finset.min'_mem s hs)
      rw [← ht]; linarith [hstrict t]
  obtain ⟨m, hm, hgap⟩ := hgap
  let η : ℝ := min (r / 2) (m / 2)
  have hη_pos : 0 < η := lt_min (half_pos hr) (half_pos hm)
  refine ⟨η, hη_pos, fun t => ?_, ?_⟩
  · have h1 : η ≤ m / 2 := min_le_right _ _
    have h2 : m ≤ (B.hi t - B.lo t) / 2 := hgap t
    linarith
  · have hdist := hball (show dist η 0 < r by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr))
    rw [Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).1]


end DaniellLebesgue
end SolveAll.TuckerManifoldIntrinsicCRLB

end

end Papers.tucker_crlb
