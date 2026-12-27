module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Anytime Query Sub-Optimality of Non-Adaptive First-Order Algorithms in Stochastic
Least Squares",
Hexagon 2612.01041v1 (3 December 2026), https://hexagonmath.org/2612.01041v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/colt19-bad-queries-lean/tree/6737e036469fe5648da26345795f108d07ab140e
-/

public import Papers.colt19_bad_queries.Part02

/-!
# Anytime Query Sub-Optimality of Non-Adaptive First-Order Algorithms in Stochastic Least Squares
(Part 3)

Part 3 of 9 of the Lean 4 formalization of Hexagon `2612.01041v1`.
-/

namespace Papers.colt19_bad_queries

@[expose] public section

open scoped BigOperators Matrix
open Filter
namespace SolveAll.NonAdaptiveAlgorithmsQueryBadPoints

/-- Strictly positive lower bound on `minimaxRate d (InLSClass d μ L D σ) t` over ALL
randomized adaptive `t`-query algorithms (`t ≥ 1`, `d ≥ 1`, `0 < L`, `μ ≤ L`, `0 < D`, `0 < σ`). -/
theorem minimaxRate_pos {d t : ℕ} {μ L D σ : ℝ}
    (hd : 0 < d) (ht : 0 < t) (hL : 0 < L) (hμL : μ ≤ L) (hD : 0 < D) (hσ : 0 < σ) :
    0 < minimaxRate d (InLSClass d μ L D σ) t := by
  obtain ⟨δ, hu, hδ_pos, hP_in, hdet⟩ :=
    det_minimax_lower_bound hd ht hL hμL hD hσ
  have hc_pos : 0 < σ ^ 2 * (d : ℝ) * δ ^ 2 := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    positivity
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hc_pos) ?_
  refine le_iInf fun A => ?_
  -- Average over `s : Fin d → Bool` in `ENNReal`, commute with `tsum` unconditionally!
  let c : ENNReal := ENNReal.ofReal (1 / (2 : ℝ) ^ d)
  have hc_sum : ∑ _s : Fin d → Bool, c = 1 := by
    simp only [c, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [mul_one_div_cancel (pow_ne_zero d (two_ne_zero (α := ℝ))), ENNReal.ofReal_one]
  have hsup_ge_avg :
      ∑ s : Fin d → Bool, c * randAlgoRisk A (bernoulliLSInstance d hL σ (hu s)) ≤
      ⨆ (P : StochConvexProblem d) (_ : InLSClass d μ L D σ P), randAlgoRisk A P := by
    calc
      ∑ s : Fin d → Bool, c * randAlgoRisk A (bernoulliLSInstance d hL σ (hu s))
        ≤ ∑ _s : Fin d → Bool,
            c * ⨆ (P : StochConvexProblem d) (_ : InLSClass d μ L D σ P), randAlgoRisk A P := by
          refine Finset.sum_le_sum fun s _ => mul_le_mul_right ?_ c
          exact le_iSup₂_of_le (bernoulliLSInstance d hL σ (hu s)) (hP_in s) le_rfl
      _ = (∑ _s : Fin d → Bool, c) *
            ⨆ (P : StochConvexProblem d) (_ : InLSClass d μ L D σ P), randAlgoRisk A P := by
          rw [Finset.sum_mul]
      _ = ⨆ (P : StochConvexProblem d) (_ : InLSClass d μ L D σ P), randAlgoRisk A P := by
          rw [hc_sum, one_mul]
  refine le_trans ?_ hsup_ge_avg
  unfold randAlgoRisk
  simp_rw [← ENNReal.tsum_mul_left]
  have htsum_fin : ∀ (S : Finset (Fin d → Bool)) (F : (Fin d → Bool) → A.Seed → ENNReal),
      ∑ s ∈ S, ∑' ω : A.Seed, F s ω = ∑' ω : A.Seed, ∑ s ∈ S, F s ω := by
    intro S F
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
        simp only [Finset.sum_cons, ih, tsum_add]
  rw [htsum_fin Finset.univ]
  have hterm : ∀ ω : A.Seed,
      A.weight ω * ENNReal.ofReal (σ ^ 2 * (d : ℝ) * δ ^ 2) ≤
        ∑ s : Fin d → Bool,
          c * (A.weight ω * ENNReal.ofReal
            (detAlgoRisk (A.algo ω) (bernoulliLSInstance d hL σ (hu s)))) := by
    intro ω
    have hrw : ∑ s : Fin d → Bool,
        c * (A.weight ω * ENNReal.ofReal
          (detAlgoRisk (A.algo ω) (bernoulliLSInstance d hL σ (hu s)))) =
        A.weight ω * ENNReal.ofReal ((1 / (2 : ℝ) ^ d) * ∑ s : Fin d → Bool,
          detAlgoRisk (A.algo ω) (bernoulliLSInstance d hL σ (hu s))) := by
      have hcomm : ∀ s : Fin d → Bool,
          c * (A.weight ω * ENNReal.ofReal
            (detAlgoRisk (A.algo ω) (bernoulliLSInstance d hL σ (hu s)))) =
          A.weight ω * (c * ENNReal.ofReal
            (detAlgoRisk (A.algo ω) (bernoulliLSInstance d hL σ (hu s)))) := fun _ => by ring
      simp_rw [hcomm, ← Finset.mul_sum]
      congr 1
      rw [ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_sum_of_nonneg (fun s _ => detAlgoRisk_nonneg _ _)]
    rw [hrw]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hdet (A.algo ω))) (A.weight ω)
  calc
    ENNReal.ofReal (σ ^ 2 * (d : ℝ) * δ ^ 2)
      = (∑' ω : A.Seed, A.weight ω) * ENNReal.ofReal (σ ^ 2 * (d : ℝ) * δ ^ 2) := by
          rw [A.weight_sum, one_mul]
    _ = ∑' ω : A.Seed, A.weight ω * ENNReal.ofReal (σ ^ 2 * (d : ℝ) * δ ^ 2) := by
          rw [ENNReal.tsum_mul_right]
    _ ≤ ∑' ω : A.Seed, ∑ s : Fin d → Bool,
          c * (A.weight ω * ENNReal.ofReal
            (detAlgoRisk (A.algo ω) (bernoulliLSInstance d hL σ (hu s)))) :=
          tsum_le_tsum hterm

lemma minimaxRate_ne_top_smooth {d t : ℕ} {L D σ : ℝ} (ht : 0 < t) (hL : 0 < L) :
    minimaxRate d (InLSClass d 0 L D σ) t ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (minimaxRate_le_smooth ht hL)

lemma minimaxRate_ne_top_stronglyConvex {d t : ℕ} {μ L D σ : ℝ}
    (ht : 0 < t) (hμ : 0 < μ) (hL : 0 < L) :
    minimaxRate d (InLSClass d μ L D σ) t ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (minimaxRate_le_stronglyConvex ht hμ hL)

/-! ## Section 4: Block Resolvent Decomposition & Shift Elimination -/

/-- Block strictly lower-triangular response kernel `K_λ = λ (I + λ M)⁻¹ M` (where `M = -A`),
defined directly by strong recursion on the row index `k`. -/
def KMat {d : ℕ} (alg : NonAdaptiveAlgorithm d) (lam : ℝ) :
    ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ
  | k, j =>
      if j < k then
        lam • (-alg.A k j) -
          ∑ m : Fin k, (lam • (-alg.A k m.val)) * KMat alg lam m.val j
      else 0
termination_by k _ => k

lemma K_mat_eq_zero_of_le {d : ℕ} (alg : NonAdaptiveAlgorithm d) (lam : ℝ) {k j : ℕ}
    (h : k ≤ j) : KMat alg lam k j = 0 := by
  rw [KMat, ite_eq_right (not_lt.mpr h)]

lemma K_mat_rec {d : ℕ} (alg : NonAdaptiveAlgorithm d) (lam : ℝ) (k j : ℕ) :
    KMat alg lam k j + ∑ m ∈ Finset.range k, (lam • (-alg.A k m)) * KMat alg lam m j =
      if j < k then lam • (-alg.A k j) else 0 := by
  rw [KMat]
  by_cases hjk : j < k
  · simp only [hjk, ↓reduceIte]
    rw [Fin.sum_univ_eq_sum_range (fun m => (lam • (-alg.A k m)) * KMat alg lam m j)]
    abel
  · simp only [hjk, ↓reduceIte, zero_add]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hmj : m ≤ j := le_trans (Nat.le_of_lt (Finset.mem_range.mp hm)) (not_lt.mp hjk)
    rw [K_mat_eq_zero_of_le alg lam hmj, Matrix.mul_zero]

/-- Bias matrix `C_λ(k) = I_d - ∑_{j < k} K_λ(k, j)`. -/
def CMat {d : ℕ} (alg : NonAdaptiveAlgorithm d) (lam : ℝ) (k : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  1 - ∑ j ∈ Finset.range k, KMat alg lam k j

/-- Deterministic offset contribution `β_λ(k) = b_k - ∑_{j < k} K_λ(k, j) b_j`. -/
def betaVec {d : ℕ} (alg : NonAdaptiveAlgorithm d) (lam : ℝ) (k : ℕ) : Fin d → ℝ :=
  alg.b k - ∑ j ∈ Finset.range k, KMat alg lam k j *ᵥ alg.b j

/-- Matrix-vector sum helper: `(∑ j ∈ s, M j) *ᵥ v = ∑ j ∈ s, M j *ᵥ v`. -/
lemma sum_mulVec {d : ℕ} {ι : Type*} (s : Finset ι) (M : ι → Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) :
    (∑ j ∈ s, M j) *ᵥ v = ∑ j ∈ s, M j *ᵥ v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- Matrix-vector sum helper: `A *ᵥ (∑ j ∈ s, v j) = ∑ j ∈ s, A *ᵥ v j`. -/
lemma mulVec_sum {d : ℕ} {ι : Type*} (s : Finset ι) (A : Matrix (Fin d) (Fin d) ℝ)
    (v : ι → Fin d → ℝ) :
    A *ᵥ (∑ j ∈ s, v j) = ∑ j ∈ s, A *ᵥ v j := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- Exact closed-form error decomposition of `nonAdaptiveQueryFin` on `rademacherLSInstance`. -/
lemma nonAdaptiveQueryFin_rademacher_error {d k : ℕ} (alg : NonAdaptiveAlgorithm d)
    {lam : ℝ} (hlam : 0 < lam) (wStar : Fin d → ℝ) (σ : ℝ)
    (ξs : Fin k → Fin d → Bool) :
    ∀ (m : ℕ) (hm : m ≤ k),
      nonAdaptiveQueryFin alg (rademacherLSInstance d hlam wStar σ) ξs m hm - wStar =
        betaVec alg lam m - CMat alg lam m *ᵥ wStar +
          (1 / lam) • ∑ j : Fin m,
            KMat alg lam m j.val *ᵥ
              (fun i => σ * Real.sqrt lam * radSign (ξs ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ i)) := by
  let eps : (Fin d → Bool) → Fin d → ℝ := fun ξ i => σ * Real.sqrt lam * radSign (ξ i)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      intro hm
      let e : ∀ l : ℕ, l ≤ k → Fin d → ℝ := fun l hl =>
        nonAdaptiveQueryFin alg (rademacherLSInstance d hlam wStar σ) ξs l hl - wStar
      -- Rewrite the query definition in terms of `e` and `M = -A`
      have hrec : e m hm + ∑ j : Fin m, (lam • (-alg.A m j.val)) *ᵥ
            e j.val (le_trans (Nat.le_of_lt j.isLt) hm) =
          (alg.b m - wStar) +
            ∑ j : Fin m, (-alg.A m j.val) *ᵥ eps (ξs ⟨j.val, lt_of_lt_of_le j.isLt hm⟩) := by
        dsimp only [e]
        rw [nonAdaptiveQueryFin_eq alg (rademacherLSInstance d hlam wStar σ) ξs m hm]
        have hgrad_rad : ∀ (w : Fin d → ℝ) (ξ : Fin d → Bool) (i : Fin d),
            (rademacherLSInstance d hlam wStar σ).gradSample w ξ i =
              lam * (w i - wStar i) - eps ξ i := fun _ _ _ => rfl
        ext i
        simp only [hgrad_rad, Pi.add_apply, Pi.sub_apply, Finset.sum_apply,
          Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, eps]
        have hsum_combine :
            (∑ j : Fin m, ∑ r : Fin d,
              alg.A m j.val i r * (lam * (nonAdaptiveQueryFin alg
                (rademacherLSInstance d hlam wStar σ) ξs j.val (le_trans (Nat.le_of_lt j.isLt) hm)
                  r -
                  wStar r) -
                σ * Real.sqrt lam * radSign (ξs ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ r))) +
            (∑ j : Fin m, ∑ r : Fin d,
              lam * -(alg.A m j.val i r) * (nonAdaptiveQueryFin alg
                (rademacherLSInstance d hlam wStar σ) ξs j.val (le_trans (Nat.le_of_lt j.isLt) hm)
                  r -
                  wStar r)) =
            ∑ j : Fin m, ∑ r : Fin d,
              -(alg.A m j.val i r) *
                (σ * Real.sqrt lam * radSign (ξs ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ r)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => by ring
        linarith
      -- Substitute IH into `∑ j : Fin m, (lam • (-alg.A m j)) *ᵥ e j`
      have hsub : ∑ j : Fin m, (lam • (-alg.A m j.val)) *ᵥ
            e j.val (le_trans (Nat.le_of_lt j.isLt) hm) =
          (∑ j ∈ Finset.range m, KMat alg lam m j *ᵥ alg.b j) -
          (∑ j ∈ Finset.range m, KMat alg lam m j) *ᵥ wStar +
          ∑ j : Fin m, (-alg.A m j.val - (1 / lam) • KMat alg lam m j.val) *ᵥ
            eps (ξs ⟨j.val, lt_of_lt_of_le j.isLt hm⟩) := by
        have hih_rw : ∀ j : Fin m,
            (lam • (-alg.A m j.val)) *ᵥ e j.val (le_trans (Nat.le_of_lt j.isLt) hm) =
            (lam • (-alg.A m j.val)) *ᵥ betaVec alg lam j.val -
            (lam • (-alg.A m j.val)) *ᵥ (CMat alg lam j.val *ᵥ wStar) +
            (lam • (-alg.A m j.val)) *ᵥ ((1 / lam) • ∑ l : Fin j.val,
              KMat alg lam j.val l.val *ᵥ
                eps (ξs ⟨l.val, lt_of_lt_of_le (lt_trans l.isLt j.isLt) hm⟩)) := by
          intro j
          dsimp only [e]
          rw [ih j.val j.isLt (le_trans (Nat.le_of_lt j.isLt) hm), Matrix.mulVec_add,
            Matrix.mulVec_sub]
        simp_rw [hih_rw, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        -- Helper: swap double sum over `j < m` and `l < j`
        have hswap_b :
            ∑ j : Fin m, (lam • (-alg.A m j.val)) *ᵥ betaVec alg lam j.val =
            ∑ l ∈ Finset.range m, KMat alg lam m l *ᵥ alg.b l := by
          rw [Fin.sum_univ_eq_sum_range (fun j => (lam • (-alg.A m j)) *ᵥ betaVec alg lam j)]
          simp only [betaVec, Matrix.mulVec_sub, Finset.sum_sub_distrib]
          have hdouble :
              ∑ j ∈ Finset.range m, (lam • (-alg.A m j)) *ᵥ
                (∑ l ∈ Finset.range j, KMat alg lam j l *ᵥ alg.b l) =
              ∑ l ∈ Finset.range m,
                (∑ j ∈ Finset.range m, (lam • (-alg.A m j)) * KMat alg lam j l) *ᵥ alg.b l := by
            have h1 : ∀ j ∈ Finset.range m,
                (lam • (-alg.A m j)) *ᵥ (∑ l ∈ Finset.range j, KMat alg lam j l *ᵥ alg.b l) =
                ∑ l ∈ Finset.range m, ((lam • (-alg.A m j)) * KMat alg lam j l) *ᵥ alg.b l := by
              intro j hj
              rw [mulVec_sum]
              have hjm : j ≤ m := Nat.le_of_lt (Finset.mem_range.mp hj)
              rw [← Finset.sum_subset (Finset.range_mono hjm)]
              · refine Finset.sum_congr rfl fun l _ => Matrix.mulVec_mulVec _ _ _
              · intro l _ hlj
                have hjl : j ≤ l := not_lt.mp (by simpa [Finset.mem_range] using hlj)
                rw [K_mat_eq_zero_of_le alg lam hjl, Matrix.mul_zero, Matrix.zero_mulVec]
            rw [Finset.sum_congr rfl h1, Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => (sum_mulVec _ _ _).symm
          rw [hdouble, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun l hl => ?_
          have hlm : l < m := Finset.mem_range.mp hl
          have hkr := K_mat_rec alg lam m l
          simp only [hlm, ↓reduceIte] at hkr
          rw [← Matrix.sub_mulVec]
          congr 1
          exact (eq_sub_of_add_eq hkr).symm
        have hswap_c :
            ∑ j : Fin m, (lam • (-alg.A m j.val)) *ᵥ (CMat alg lam j.val *ᵥ wStar) =
            (∑ l ∈ Finset.range m, KMat alg lam m l) *ᵥ wStar := by
          rw [Fin.sum_univ_eq_sum_range (fun j =>
            (lam • (-alg.A m j)) *ᵥ (CMat alg lam j *ᵥ wStar)),
            sum_mulVec]
          simp only [CMat, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub,
            Finset.sum_sub_distrib]
          have hdouble :
              ∑ j ∈ Finset.range m, (lam • (-alg.A m j)) *ᵥ
                ((∑ l ∈ Finset.range j, KMat alg lam j l) *ᵥ wStar) =
              ∑ l ∈ Finset.range m,
                (∑ j ∈ Finset.range m, (lam • (-alg.A m j)) * KMat alg lam j l) *ᵥ wStar := by
            have h1 : ∀ j ∈ Finset.range m,
                (lam • (-alg.A m j)) *ᵥ ((∑ l ∈ Finset.range j, KMat alg lam j l) *ᵥ wStar) =
                ∑ l ∈ Finset.range m, ((lam • (-alg.A m j)) * KMat alg lam j l) *ᵥ wStar := by
              intro j hj
              rw [sum_mulVec, mulVec_sum]
              have hjm : j ≤ m := Nat.le_of_lt (Finset.mem_range.mp hj)
              rw [← Finset.sum_subset (Finset.range_mono hjm)]
              · refine Finset.sum_congr rfl fun l _ => Matrix.mulVec_mulVec _ _ _
              · intro l _ hlj
                have hjl : j ≤ l := not_lt.mp (by simpa [Finset.mem_range] using hlj)
                rw [K_mat_eq_zero_of_le alg lam hjl, Matrix.mul_zero, Matrix.zero_mulVec]
            rw [Finset.sum_congr rfl h1, Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => (sum_mulVec _ _ _).symm
          rw [hdouble, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun l hl => ?_
          have hlm : l < m := Finset.mem_range.mp hl
          have hkr := K_mat_rec alg lam m l
          simp only [hlm, ↓reduceIte] at hkr
          rw [← Matrix.sub_mulVec]
          congr 1
          exact (eq_sub_of_add_eq hkr).symm
        have hswap_eps :
            ∑ j : Fin m, (lam • (-alg.A m j.val)) *ᵥ
              ((1 / lam) • ∑ l : Fin j.val, KMat alg lam j.val l.val *ᵥ
                eps (ξs ⟨l.val, lt_of_lt_of_le (lt_trans l.isLt j.isLt) hm⟩)) =
            ∑ l : Fin m, (-alg.A m l.val - (1 / lam) • KMat alg lam m l.val) *ᵥ
              eps (ξs ⟨l.val, lt_of_lt_of_le l.isLt hm⟩) := by
          have h1 : ∀ j : Fin m,
              (lam • (-alg.A m j.val)) *ᵥ
                ((1 / lam) • ∑ l : Fin j.val, KMat alg lam j.val l.val *ᵥ
                  eps (ξs ⟨l.val, lt_of_lt_of_le (lt_trans l.isLt j.isLt) hm⟩)) =
              ∑ l : Fin m, ((1 / lam) • ((lam • (-alg.A m j.val)) * KMat alg lam j.val l.val)) *ᵥ
                eps (ξs ⟨l.val, lt_of_lt_of_le l.isLt hm⟩) := by
            intro j
            rw [Matrix.mulVec_smul, mulVec_sum, Finset.smul_sum]
            have hleft : ∑ l : Fin j.val, (1 / lam) • ((lam • (-alg.A m j.val)) *ᵥ
                  (KMat alg lam j.val l.val *ᵥ
                    eps (ξs ⟨l.val, lt_of_lt_of_le (lt_trans l.isLt j.isLt) hm⟩))) =
                ∑ l ∈ Finset.univ.filter (fun l : Fin m => l.val < j.val),
                  ((1 / lam) • ((lam • (-alg.A m j.val)) * KMat alg lam j.val l.val)) *ᵥ
                    eps (ξs ⟨l.val, lt_of_lt_of_le l.isLt hm⟩) := by
              symm
              refine Finset.sum_bij (fun (l : Fin m) hl =>
                  (⟨l.val, (Finset.mem_filter.mp hl).2⟩ : Fin j.val)) ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro l₁ _ l₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
              · intro l _
                exact ⟨⟨l.val, lt_trans l.isLt j.isLt⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩, rfl⟩
              · intro l _
                rw [Matrix.smul_mulVec, Matrix.mulVec_mulVec]
            rw [hleft]
            refine Finset.sum_subset (Finset.filter_subset _ _) fun l _ hl => ?_
            have hjl : j.val ≤ l.val := not_lt.mp fun hlt =>
              hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
            rw [K_mat_eq_zero_of_le alg lam hjl, Matrix.mul_zero, smul_zero, Matrix.zero_mulVec]
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← sum_mulVec]
          congr 1
          rw [← Finset.smul_sum, Fin.sum_univ_eq_sum_range (fun j =>
            (lam • (-alg.A m j)) * KMat alg lam j l.val)]
          have hkr := K_mat_rec alg lam m l.val
          simp only [l.isLt, ↓reduceIte] at hkr
          have hsum_eq : ∑ j ∈ Finset.range m, (lam • (-alg.A m j)) * KMat alg lam j l.val =
              lam • (-alg.A m l.val) - KMat alg lam m l.val := eq_sub_of_add_eq' hkr
          rw [hsum_eq, smul_sub, smul_smul]
          have hcancel : 1 / lam * lam = 1 := one_div_mul_cancel hlam.ne'
          rw [hcancel, one_smul]
        rw [hswap_b, hswap_c, hswap_eps]
      -- Combine `hrec` and `hsub`
      have hfinal : e m hm =
          betaVec alg lam m - CMat alg lam m *ᵥ wStar +
            (1 / lam) • ∑ j : Fin m,
              KMat alg lam m j.val *ᵥ eps (ξs ⟨j.val, lt_of_lt_of_le j.isLt hm⟩) := by
        rw [hsub] at hrec
        have hcancel_eps :
            ∑ j : Fin m, (-alg.A m j.val) *ᵥ eps (ξs ⟨j.val, lt_of_lt_of_le j.isLt hm⟩) -
            ∑ j : Fin m, (-alg.A m j.val - (1 / lam) • KMat alg lam m j.val) *ᵥ
              eps (ξs ⟨j.val, lt_of_lt_of_le j.isLt hm⟩) =
            (1 / lam) • ∑ j : Fin m,
              KMat alg lam m j.val *ᵥ eps (ξs ⟨j.val, lt_of_lt_of_le j.isLt hm⟩) := by
          rw [← Finset.sum_sub_distrib, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec]
          abel
        ext i
        have hri := congrFun hrec i
        have hci := congrFun hcancel_eps i
        simp only [betaVec, CMat, Matrix.sub_mulVec, Matrix.one_mulVec,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hri hci ⊢
        linarith
      exact hfinal

/-- Exact block resolvent identity:
`λ₂ • K_{λ₁}(k, j) - λ₁ • K_{λ₂}(k, j) = (λ₂ - λ₁) • ∑_{m < k} K_{λ₂}(k, m) * K_{λ₁}(m, j)`
for all `λ₁ ≠ 0`, `λ₂ ≠ 0` and all `k, j : ℕ`. -/
theorem K_mat_resolvent {d : ℕ} (alg : NonAdaptiveAlgorithm d) {lam₁ lam₂ : ℝ}
    (h1 : lam₁ ≠ 0) :
    ∀ k j : ℕ,
      lam₂ • KMat alg lam₁ k j - lam₁ • KMat alg lam₂ k j =
        (lam₂ - lam₁) • ∑ m ∈ Finset.range k, KMat alg lam₂ k m * KMat alg lam₁ m j := by
  let D : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ := fun k j =>
    lam₂ • KMat alg lam₁ k j - lam₁ • KMat alg lam₂ k j -
      (lam₂ - lam₁) • ∑ m ∈ Finset.range k, KMat alg lam₂ k m * KMat alg lam₁ m j
  suffices hD : ∀ k j : ℕ, D k j = 0 by
    intro k j
    exact sub_eq_zero.mp (hD k j)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro j
      -- Show `D k j + ∑ m ∈ Finset.range k, (lam₂ • (-alg.A k m)) * D m j = 0`
      have hrecD : D k j + ∑ m ∈ Finset.range k, (lam₂ • (-alg.A k m)) * D m j = 0 := by
        let M : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ := fun a b => -alg.A a b
        have hrec1 : KMat alg lam₁ k j + ∑ m ∈ Finset.range k,
          (lam₁ • M k m) * KMat alg lam₁ m j =
            if j < k then lam₁ • M k j else 0 := K_mat_rec alg lam₁ k j
        have hrec2 : ∀ l : ℕ,
            KMat alg lam₂ k l + ∑ m ∈ Finset.range k, (lam₂ • M k m) * KMat alg lam₂ m l =
            if l < k then lam₂ • M k l else 0 := fun l => K_mat_rec alg lam₂ k l
        -- Multiply `K_mat_rec` for `lam₁` by `lam₂ / lam₁` to get `(I + lam₂ M) K_{lam₁}`
        have hMK1 : ∑ m ∈ Finset.range k, (lam₂ • M k m) * KMat alg lam₁ m j =
            (if j < k then lam₂ • M k j else 0) - (lam₂ / lam₁) • KMat alg lam₁ k j := by
          have hscale : (lam₂ / lam₁) • (KMat alg lam₁ k j +
              ∑ m ∈ Finset.range k, (lam₁ • M k m) * KMat alg lam₁ m j) =
              (lam₂ / lam₁) • (if j < k then lam₁ • M k j else 0) :=
            congrArg ((lam₂ / lam₁) • ·) hrec1
          rw [smul_add, Finset.smul_sum] at hscale
          have hlhs : ∑ m ∈ Finset.range k, (lam₂ / lam₁) • ((lam₁ • M k m) * KMat alg lam₁ m j) =
              ∑ m ∈ Finset.range k, (lam₂ • M k m) * KMat alg lam₁ m j := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Matrix.smul_mul, Matrix.smul_mul, smul_smul, div_mul_cancel₀ _ h1]
          have hrhs : (lam₂ / lam₁) • (if j < k then lam₁ • M k j else 0) =
              if j < k then lam₂ • M k j else 0 := by
            by_cases hjk : j < k <;> simp [hjk, smul_smul, div_mul_cancel₀ _ h1]
          rw [hlhs, hrhs] at hscale
          exact eq_sub_of_add_eq' hscale
        -- Expand `∑ m < k, (lam₂ • M k m) * (∑ l < m, K_{lam₂} m l * K_{lam₁} l j)`
        have hdouble :
            ∑ m ∈ Finset.range k, (lam₂ • M k m) *
              (∑ l ∈ Finset.range m, KMat alg lam₂ m l * KMat alg lam₁ l j) =
            ∑ l ∈ Finset.range k,
              (∑ m ∈ Finset.range k, (lam₂ • M k m) * KMat alg lam₂ m l) * KMat alg lam₁ l j := by
          have h1step : ∀ m ∈ Finset.range k,
              (lam₂ • M k m) * (∑ l ∈ Finset.range m, KMat alg lam₂ m l * KMat alg lam₁ l j) =
              ∑ l ∈ Finset.range k, ((lam₂ • M k m) * KMat alg lam₂ m l) * KMat alg lam₁ l j := by
            intro m hm
            rw [Matrix.mul_sum]
            have hmk : m ≤ k := Nat.le_of_lt (Finset.mem_range.mp hm)
            rw [← Finset.sum_subset (Finset.range_mono hmk)]
            · refine Finset.sum_congr rfl fun l _ => (Matrix.mul_assoc _ _ _).symm
            · intro l _ hlm
              have hml : m ≤ l := not_lt.mp (by simpa [Finset.mem_range] using hlm)
              rw [K_mat_eq_zero_of_le alg lam₂ hml, Matrix.mul_zero, Matrix.zero_mul]
          rw [Finset.sum_congr rfl h1step, Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => (Finset.sum_mul _ _ _).symm
        -- Expand `D k j + ∑ m < k, (lam₂ • M k m) * D m j`
        have hexpand : D k j + ∑ m ∈ Finset.range k, (lam₂ • M k m) * D m j =
            lam₂ • (KMat alg lam₁ k j + ∑ m ∈ Finset.range k,
              (lam₂ • M k m) * KMat alg lam₁ m j) -
            lam₁ • (KMat alg lam₂ k j + ∑ m ∈ Finset.range k,
              (lam₂ • M k m) * KMat alg lam₂ m j) -
            (lam₂ - lam₁) • ∑ l ∈ Finset.range k,
              (KMat alg lam₂ k l + ∑ m ∈ Finset.range k, (lam₂ • M k m) * KMat alg lam₂ m l) *
                KMat alg lam₁ l j := by
          dsimp only [D]
          simp only [Matrix.mul_sub, Matrix.mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
            hdouble]
          simp only [smul_add, add_mul, Finset.sum_add_distrib]
          abel
        rw [hexpand, hMK1, hrec2 j]
        have hterm3 : ∑ l ∈ Finset.range k,
            (KMat alg lam₂ k l + ∑ m ∈ Finset.range k, (lam₂ • M k m) * KMat alg lam₂ m l) *
              KMat alg lam₁ l j =
            ∑ l ∈ Finset.range k, (lam₂ • M k l) * KMat alg lam₁ l j := by
          refine Finset.sum_congr rfl fun l hl => ?_
          rw [hrec2 l, ite_eq_left (Finset.mem_range.mp hl)]
        rw [hterm3, hMK1]
        ext a b
        by_cases hjk : j < k <;>
          simp only [hjk, ↓reduceIte, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
            Matrix.zero_apply, smul_eq_mul] <;>
          field_simp [h1] <;> ring
      have hzero : ∑ m ∈ Finset.range k, (lam₂ • (-alg.A k m)) * D m j = 0 :=
        Finset.sum_eq_zero fun m hm => by rw [ih m (Finset.mem_range.mp hm) j, Matrix.mul_zero]
      rw [hzero, add_zero] at hrecD
      exact hrecD

/-- Commutative resolvent identity (in terms of `κ = L / μ`):
`κ • K_μ - K_L = (κ - 1) • K_L * K_μ = (κ - 1) • K_μ * K_L`. -/
lemma K_mat_resolvent_kappa {d : ℕ} (alg : NonAdaptiveAlgorithm d) {μ L : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (k j : ℕ) :
    (L / μ) • KMat alg μ k j - KMat alg L k j =
      (L / μ - 1) • ∑ m ∈ Finset.range k, KMat alg L k m * KMat alg μ m j ∧
    (L / μ) • KMat alg μ k j - KMat alg L k j =
      (L / μ - 1) • ∑ m ∈ Finset.range k, KMat alg μ k m * KMat alg L m j := by
  have h1 := K_mat_resolvent alg (lam₂ := L) hμ.ne' k j
  have h2 := K_mat_resolvent alg (lam₂ := μ) hL.ne' k j
  constructor
  · ext a b
    have hpt := congrFun (congrFun h1 a) b
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hpt ⊢
    field_simp [hμ.ne']
    linarith
  · ext a b
    have hpt := congrFun (congrFun h2 a) b
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hpt ⊢
    field_simp [hμ.ne']
    linarith

/-- Exact expected excess risk of a non-adaptive algorithm at step `k + 1` on
`rademacherLSInstance`. -/
theorem nonAdaptiveQueryRisk_rademacher {d : ℕ} (alg : NonAdaptiveAlgorithm d)
    {lam : ℝ} (hlam : 0 < lam) (wStar : Fin d → ℝ) (σ : ℝ) (k : ℕ) :
    nonAdaptiveQueryRisk alg (rademacherLSInstance d hlam wStar σ) (k + 1) =
      (lam / 2) * normSq (betaVec alg lam k - CMat alg lam k *ᵥ wStar) +
        (σ ^ 2 / 2) * ∑ j ∈ Finset.range k, frobSq (KMat alg lam k j) := by
  let P := rademacherLSInstance d hlam wStar σ
  change ∑ ξs : Fin k → P.Xi, trajProb P k ξs * P.excess (nonAdaptiveQueryFin alg P ξs k le_rfl) = _
  simp only [P, rademacherLSInstance_excess]
  let b0 : Fin d → ℝ := betaVec alg lam k - CMat alg lam k *ᵥ wStar
  let eps : (Fin d → Bool) → Fin d → ℝ := fun ξ r => σ * Real.sqrt lam * radSign (ξ r)
  have herr : ∀ ξs : Fin k → P.Xi,
      normSq (nonAdaptiveQueryFin alg (rademacherLSInstance d hlam wStar σ) ξs k le_rfl - wStar) =
        ∑ i : Fin d, (b0 i + ∑ j : Fin k,
          (1 / lam) * dotProduct (fun r => KMat alg lam k j.val i r) (eps (ξs j))) ^ 2 := by
    intro ξs
    rw [nonAdaptiveQueryFin_rademacher_error alg hlam wStar σ ξs k le_rfl]
    unfold normSq
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [b0, eps, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      Matrix.mulVec, dotProduct, Finset.mul_sum]
  simp_rw [herr]
  have hswap : ∑ ξs : Fin k → P.Xi, trajProb P k ξs * ((lam / 2) * ∑ i : Fin d,
        (b0 i + ∑ j : Fin k,
          (1 / lam) * dotProduct (fun r => KMat alg lam k j.val i r) (eps (ξs j))) ^ 2) =
      (lam / 2) * ∑ i : Fin d, ∑ ξs : Fin k → P.Xi, trajProb P k ξs *
        (b0 i + ∑ j : Fin k,
          (1 / lam) * dotProduct (fun r => KMat alg lam k j.val i r) (eps (ξs j))) ^ 2 := by
    have hstep : ∀ ξs : Fin k → P.Xi,
        trajProb P k ξs * ((lam / 2) * ∑ i : Fin d,
          (b0 i + ∑ j : Fin k,
            (1 / lam) * dotProduct (fun r => KMat alg lam k j.val i r) (eps (ξs j))) ^ 2) =
        (lam / 2) * ∑ i : Fin d, trajProb P k ξs *
          (b0 i + ∑ j : Fin k,
            (1 / lam) * dotProduct (fun r => KMat alg lam k j.val i r) (eps (ξs j))) ^ 2 := by
      intro ξs
      rw [← mul_assoc, mul_comm (trajProb P k ξs) (lam / 2), mul_assoc, Finset.mul_sum]
    simp_rw [hstep]
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [hswap]
  -- Evaluate each coordinate via `sum_trajProb_affine_sq`
  have hcoord : ∀ i : Fin d,
      ∑ ξs : Fin k → P.Xi, trajProb P k ξs *
        (b0 i + ∑ j : Fin k,
          (1 / lam) * dotProduct (fun r => KMat alg lam k j.val i r) (eps (ξs j))) ^ 2 =
      (b0 i) ^ 2 + ∑ j : Fin k, (σ ^ 2 / lam) * ∑ r : Fin d, (KMat alg lam k j.val i r) ^ 2 := by
    intro i
    have hmean : ∀ j : Fin k,
        ∑ ξ : P.Xi,
          P.prob ξ * ((1 / lam) * dotProduct (fun r => KMat alg lam k j.val i r) (eps ξ)) = 0 := by
      intro j
      dsimp only [P, rademacherLSInstance, dotProduct, eps]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hpull : ∑ ξ : Fin d → Bool,
          (1 / (2 : ℝ) ^ d) *
            (1 / lam * (KMat alg lam k j.val i r * (σ * Real.sqrt lam * radSign (ξ r)))) =
          (1 / lam * KMat alg lam k j.val i r * (σ * Real.sqrt lam)) *
            ∑ ξ : Fin d → Bool, (1 / (2 : ℝ) ^ d) * radSign (ξ r) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ξ _ => by ring
      change ∑ ξ : Fin d → Bool, _ = 0
      rw [hpull, sum_uniform_radSign, mul_zero]
    rw [sum_trajProb_affine_sq P k (b0 i)
      (fun j ξ => (1 / lam) * dotProduct (fun r => KMat alg lam k j.val i r) (eps ξ)) hmean]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [P, rademacherLSInstance, dotProduct, eps]
    have hsq : ∀ ξ : Fin d → Bool,
        (1 / lam * ∑ r : Fin d,
          KMat alg lam k j.val i r * (σ * Real.sqrt lam * radSign (ξ r))) ^ 2 =
        (σ ^ 2 / lam) * ∑ r₁ : Fin d, ∑ r₂ : Fin d,
          (KMat alg lam k j.val i r₁ * KMat alg lam k j.val i r₂) *
            (radSign (ξ r₁) * radSign (ξ r₂)) := by
      intro ξ
      rw [mul_pow, sq (∑ r : Fin d, _), Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      have hsqrt : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
      refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
      field_simp [hlam.ne']
      ring_nf
      rw [hsqrt]
      ring
    simp_rw [hsq]
    calc
      ∑ ξ : Fin d → Bool, (1 / (2 : ℝ) ^ d) * ((σ ^ 2 / lam) *
          ∑ r₁ : Fin d, ∑ r₂ : Fin d,
            (KMat alg lam k j.val i r₁ * KMat alg lam k j.val i r₂) *
              (radSign (ξ r₁) * radSign (ξ r₂)))
        = (σ ^ 2 / lam) * ∑ r₁ : Fin d, ∑ r₂ : Fin d,
            (KMat alg lam k j.val i r₁ * KMat alg lam k j.val i r₂) *
            ∑ ξ : Fin d → Bool, (1 / (2 : ℝ) ^ d) * (radSign (ξ r₁) * radSign (ξ r₂)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r₂ _ => ?_
          refine Finset.sum_congr rfl fun ξ _ => by ring
      _ = (σ ^ 2 / lam) * ∑ r₁ : Fin d, ∑ r₂ : Fin d,
            (KMat alg lam k j.val i r₁ * KMat alg lam k j.val i r₂) *
              (if r₁ = r₂ then 1 else 0) := by
          congr 1; refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
          rw [sum_uniform_radSign_mul]
      _ = (σ ^ 2 / lam) * ∑ r : Fin d, (KMat alg lam k j.val i r) ^ 2 := by
          simp [sq]
  simp_rw [hcoord, Finset.sum_add_distrib]
  rw [mul_add]
  congr 1
  rw [Finset.sum_comm, Fin.sum_univ_eq_sum_range (fun j =>
    ∑ x : Fin d, σ ^ 2 / lam * ∑ r : Fin d, (KMat alg lam k j x r) ^ 2),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold frobSq
  rw [← Finset.mul_sum, ← mul_assoc]
  have hcoeff : lam / 2 * (σ ^ 2 / lam) = σ ^ 2 / 2 := by field_simp [hlam.ne']
  rw [hcoeff]

/-- Shift elimination via `w* = ± D e_r`: from a worst-case risk bound `≤ V σ² d / (2 (k + 1))`
at step `k + 1`, extract simultaneously the row Frobenius variance bound and the column/Frobenius
bias bounds for `K_λ` and `C_λ`. -/
lemma extract_row_and_bias_bounds {d : ℕ} (alg : NonAdaptiveAlgorithm d)
    {μ L D σ lam V : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hμ : μ ≤ lam) (hL : lam ≤ L)
    (hD : 0 < D) (hσ : 0 < σ) (hV : 0 ≤ V) {k : ℕ}
    (hsup : supNonAdaptiveRisk alg (InLSClass d μ L D σ) (k + 1) ≤
      ENNReal.ofReal (V * σ ^ 2 * (d : ℝ) / (2 * ((k : ℝ) + 1)))) :
    (∑ j ∈ Finset.range k, frobSq (KMat alg lam k j) ≤ V * (d : ℝ) / ((k : ℝ) + 1)) ∧
    (∀ r : Fin d, normSq (CMat alg lam k *ᵥ Pi.single r 1) ≤
      V * σ ^ 2 * (d : ℝ) / (lam * D ^ 2 * ((k : ℝ) + 1))) ∧
    (frobSq (CMat alg lam k) ≤
      V * σ ^ 2 * (d : ℝ) ^ 2 / (lam * D ^ 2 * ((k : ℝ) + 1))) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hbound_w : ∀ wStar : Fin d → ℝ, normSq wStar ≤ D ^ 2 →
      (lam / 2) * normSq (betaVec alg lam k - CMat alg lam k *ᵥ wStar) +
        (σ ^ 2 / 2) * ∑ j ∈ Finset.range k, frobSq (KMat alg lam k j) ≤
      V * σ ^ 2 * (d : ℝ) / (2 * ((k : ℝ) + 1)) := by
    intro wStar hw
    have hin := rademacherLSInstance_inLSClass hlam hμ hL hw (σ := σ)
    have hle : ENNReal.ofReal (nonAdaptiveQueryRisk alg
        (rademacherLSInstance d hlam wStar σ) (k + 1)) ≤
        ENNReal.ofReal (V * σ ^ 2 * (d : ℝ) / (2 * ((k : ℝ) + 1))) :=
      le_trans (le_iSup₂_of_le (rademacherLSInstance d hlam wStar σ) hin le_rfl) hsup
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
    rwa [nonAdaptiveQueryRisk_rademacher] at hreal
  -- Eliminate `betaVec` for every `r : Fin d` by averaging `+D e_r` and `-D e_r`
  have hpair : ∀ r : Fin d,
      (lam * D ^ 2 / 2) * normSq (CMat alg lam k *ᵥ Pi.single r 1) +
        (σ ^ 2 / 2) * ∑ j ∈ Finset.range k, frobSq (KMat alg lam k j) ≤
      V * σ ^ 2 * (d : ℝ) / (2 * ((k : ℝ) + 1)) := by
    intro r
    let e_r : Fin d → ℝ := Pi.single r D
    have hw_pos : normSq e_r ≤ D ^ 2 := by rw [normSq_single]
    have hw_neg : normSq (-e_r) ≤ D ^ 2 := by rw [normSq_neg, normSq_single]
    have hpos := hbound_w e_r hw_pos
    have hneg := hbound_w (-e_r) hw_neg
    have hneg_rw : betaVec alg lam k - CMat alg lam k *ᵥ (-e_r) =
        betaVec alg lam k + CMat alg lam k *ᵥ e_r := by
      rw [Matrix.mulVec_neg, sub_neg_eq_add]
    rw [hneg_rw] at hneg
    have hpara := normSq_add_normSq_sub (betaVec alg lam k) (CMat alg lam k *ᵥ e_r)
    have hscale : CMat alg lam k *ᵥ e_r = D • (CMat alg lam k *ᵥ Pi.single r 1) := by
      have he : e_r = D • (Pi.single r 1 : Fin d → ℝ) := by
        ext i; simp [e_r, Pi.single_apply]
      rw [he, Matrix.mulVec_smul]
    rw [hscale, normSq_smul] at hpara
    rw [hscale] at hpos hneg
    have hbeta_nn : 0 ≤ normSq (betaVec alg lam k) := normSq_nonneg _
    nlinarith
  have hvar : ∑ j ∈ Finset.range k, frobSq (KMat alg lam k j) ≤ V * (d : ℝ) / ((k : ℝ) + 1) := by
    have hr0 := hpair ⟨0, hd⟩
    have hbn : 0 ≤ (lam * D ^ 2 / 2) * normSq (CMat alg lam k *ᵥ Pi.single ⟨0, hd⟩ 1) :=
      mul_nonneg (by positivity) (normSq_nonneg _)
    have h1 : (σ ^ 2 / 2) * ∑ j ∈ Finset.range k, frobSq (KMat alg lam k j) ≤
        V * σ ^ 2 * (d : ℝ) / (2 * ((k : ℝ) + 1)) := by linarith
    have h2 : (σ ^ 2 / 2) * ∑ j ∈ Finset.range k, frobSq (KMat alg lam k j) ≤
        (σ ^ 2 / 2) * (V * (d : ℝ) / ((k : ℝ) + 1)) := by
      convert h1 using 1; field_simp [hk1.ne']
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hcol : ∀ r : Fin d, normSq (CMat alg lam k *ᵥ Pi.single r 1) ≤
      V * σ ^ 2 * (d : ℝ) / (lam * D ^ 2 * ((k : ℝ) + 1)) := by
    intro r
    have hr := hpair r
    have hvn : 0 ≤ (σ ^ 2 / 2) * ∑ j ∈ Finset.range k, frobSq (KMat alg lam k j) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => frobSq_nonneg _)
    have h1 : (lam * D ^ 2 / 2) * normSq (CMat alg lam k *ᵥ Pi.single r 1) ≤
        V * σ ^ 2 * (d : ℝ) / (2 * ((k : ℝ) + 1)) := by linarith
    have h2 : (lam * D ^ 2 / 2) * normSq (CMat alg lam k *ᵥ Pi.single r 1) ≤
        (lam * D ^ 2 / 2) * (V * σ ^ 2 * (d : ℝ) / (lam * D ^ 2 * ((k : ℝ) + 1))) := by
      convert h1 using 1; field_simp [hlam.ne', hD.ne', hk1.ne']
    exact le_of_mul_le_mul_left h2 (by positivity)
  refine ⟨hvar, hcol, ?_⟩
  rw [frobSq_eq_sum_col_normSq]
  calc
    ∑ r : Fin d, normSq (CMat alg lam k *ᵥ Pi.single r 1)
      ≤ ∑ _r : Fin d, (V * σ ^ 2 * (d : ℝ) / (lam * D ^ 2 * ((k : ℝ) + 1))) :=
        Finset.sum_le_sum fun r _ => hcol r
    _ = V * σ ^ 2 * (d : ℝ) ^ 2 / (lam * D ^ 2 * ((k : ℝ) + 1)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-! ## Section 5: Tier 1 — Elementary Trace Obstruction (Claim (II) `> 1` for All `κ > 1`, `d ≥
1`) -/

/-- Frobenius Cauchy-Schwarz for trace: `|tr(A)| ≤ √d * √(frobSq A)`. -/
lemma abs_trace_le_sqrt_mul_frob {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    |Matrix.trace A| ≤ Real.sqrt (d : ℝ) * Real.sqrt (frobSq A) := by
  have hcs :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d => (1 : ℝ)) (fun i : Fin d => A i i)
  have hdiag : ∑ i : Fin d, (A i i) ^ 2 ≤ frobSq A := by
    unfold frobSq
    refine Finset.sum_le_sum fun i _ => ?_
    exact Finset.single_le_sum (fun j _ => sq_nonneg (A i j)) (Finset.mem_univ i)
  have htr : Matrix.trace A = ∑ i : Fin d, 1 * A i i := by
    simp [Matrix.trace, Matrix.diag]
  have hsq : (Matrix.trace A) ^ 2 ≤ (d : ℝ) * frobSq A := by
    rw [htr]
    calc
      (∑ i : Fin d, 1 * A i i) ^ 2
        ≤ (∑ _i : Fin d, (1 : ℝ) ^ 2) * ∑ i : Fin d, (A i i) ^ 2 := hcs
      _ = (d : ℝ) * ∑ i : Fin d, (A i i) ^ 2 := by simp
      _ ≤ (d : ℝ) * frobSq A := mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg d)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Nat.cast_nonneg d)] at hsqrt
  exact hsqrt

/-- Frobenius Cauchy-Schwarz for product trace (NO extra `√d` factor!):
`|tr(A * B)| ≤ √(frobSq A) * √(frobSq B)`. -/
lemma abs_trace_mul_le_frob_mul_frob {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    |Matrix.trace (A * B)| ≤ Real.sqrt (frobSq A) * Real.sqrt (frobSq B) := by
  have htr : Matrix.trace (A * B) = ∑ p : Fin d × Fin d, A p.1 p.2 * B p.2 p.1 := by
    rw [Fintype.sum_prod_type]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : Fin d × Fin d => A p.1 p.2) (fun p : Fin d × Fin d => B p.2 p.1)
  have hA : ∑ p : Fin d × Fin d, (A p.1 p.2) ^ 2 = frobSq A := by
    rw [Fintype.sum_prod_type]; rfl
  have hB : ∑ p : Fin d × Fin d, (B p.2 p.1) ^ 2 = frobSq B := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]; rfl
  rw [← htr, hA, hB] at hcs
  have hsqrt := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (frobSq_nonneg A)] at hsqrt
  exact hsqrt

/-- Triangle inequality for Frobenius norm `√(frobSq (∑ j ∈ s, M j)) ≤ ∑ j ∈ s, √(frobSq (M j))`. -/
lemma sqrt_frobSq_add_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    Real.sqrt (frobSq (A + B)) ≤ Real.sqrt (frobSq A) + Real.sqrt (frobSq B) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : Fin d × Fin d => A p.1 p.2) (fun p : Fin d × Fin d => B p.1 p.2)
  have hA : ∑ p : Fin d × Fin d, (A p.1 p.2) ^ 2 = frobSq A := by rw [Fintype.sum_prod_type]; rfl
  have hB : ∑ p : Fin d × Fin d, (B p.1 p.2) ^ 2 = frobSq B := by rw [Fintype.sum_prod_type]; rfl
  rw [hA, hB] at hcs
  have hinner : ∑ p : Fin d × Fin d, A p.1 p.2 * B p.1 p.2 ≤
      Real.sqrt (frobSq A) * Real.sqrt (frobSq B) := by
    have h1 := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (frobSq_nonneg A)] at h1
    exact le_trans (le_abs_self _) h1
  have hexp : frobSq (A + B) =
      frobSq A + frobSq B + 2 * ∑ p : Fin d × Fin d, A p.1 p.2 * B p.1 p.2 := by
    rw [Fintype.sum_prod_type]
    unfold frobSq
    simp only [Matrix.add_apply, add_sq, Finset.sum_add_distrib, Finset.mul_sum]
    ring_nf
  have hsq : frobSq (A + B) ≤ (Real.sqrt (frobSq A) + Real.sqrt (frobSq B)) ^ 2 := by
    rw [hexp, add_sq, Real.sq_sqrt (frobSq_nonneg A), Real.sq_sqrt (frobSq_nonneg B)]
    linarith
  calc
    Real.sqrt (frobSq (A + B))
      ≤ Real.sqrt ((Real.sqrt (frobSq A) + Real.sqrt (frobSq B)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (frobSq A) + Real.sqrt (frobSq B) :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

lemma sqrt_frobSq_sum_le {d : ℕ} {ι : Type*} (s : Finset ι)
    (M : ι → Matrix (Fin d) (Fin d) ℝ) :
    Real.sqrt (frobSq (∑ j ∈ s, M j)) ≤ ∑ j ∈ s, Real.sqrt (frobSq (M j)) := by
  induction s using Finset.cons_induction with
  | empty =>
      simp [frobSq]
  | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact le_trans (sqrt_frobSq_add_le (M a) (∑ j ∈ s, M j)) (add_le_add le_rfl ih)

lemma sqrt_frobSq_smul {d : ℕ} (c : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    Real.sqrt (frobSq (c • A)) = |c| * Real.sqrt (frobSq A) := by
  have h : frobSq (c • A) = c ^ 2 * frobSq A := by
    unfold frobSq
    simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Elementary sum-of-squares upper bound: `∑ j ∈ Finset.range m, (j : ℝ)^2 ≤ m^3 / 3`. -/
lemma sum_range_sq_le_cube_div_three :
    ∀ m : ℕ, ∑ j ∈ Finset.range m, ((j : ℝ) ^ 2) ≤ (m : ℝ) ^ 3 / 3
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ]
      have ih := sum_range_sq_le_cube_div_three m
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      push_cast
      nlinarith

/-- Elementary sum of integers: `∑ j ∈ Finset.range m, (j : ℝ) = (m : ℝ) * (m - 1) / 2`. -/
lemma sum_range_nat_real :
    ∀ m : ℕ, ∑ j ∈ Finset.range m, (j : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ, sum_range_nat_real m]
      push_cast
      ring

/-- Uniform averaging block matrix `U(k, j) = (1/k) I_d` for `j < k`. -/
noncomputable def UMat (d : ℕ) (k j : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  if j < k then ((1 / (k : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)) else 0

/-- Deviation block matrix `Δ_λ(k, j) = K_λ(k, j) - U(k, j)` for `j < k`. -/
noncomputable def DeltaMat {d : ℕ} (alg : NonAdaptiveAlgorithm d) (lam : ℝ)
    (k j : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  if j < k then KMat alg lam k j - UMat d k j else 0

/-- Frobenius Pythagorean bound for `DeltaMat`. -/
lemma delta_mat_pythagorean {d : ℕ} (alg : NonAdaptiveAlgorithm d) {lam ε B : ℝ}
    (hε0 : 0 ≤ ε) (hB0 : 0 ≤ B) {k : ℕ} (hk : 1 ≤ k)
    (hv : ∑ j ∈ Finset.range k, frobSq (KMat alg lam k j) ≤ (1 + ε) * (d : ℝ) / ((k : ℝ) + 1))
    (hb : frobSq (CMat alg lam k) ≤ B ^ 2 / ((k : ℝ) + 1)) :
    ∑ j ∈ Finset.range k, frobSq (DeltaMat alg lam k j) ≤
      ε * (d : ℝ) / (k : ℝ) + 2 * B * Real.sqrt (d : ℝ) / ((k : ℝ) * Real.sqrt ((k : ℝ) + 1)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hexpand : ∑ j ∈ Finset.range k, frobSq (DeltaMat alg lam k j) =
      ∑ j ∈ Finset.range k, frobSq (KMat alg lam k j) -
      (d : ℝ) / (k : ℝ) + 2 * Matrix.trace (CMat alg lam k) / (k : ℝ) := by
    have hterm : ∀ j ∈ Finset.range k,
        frobSq (DeltaMat alg lam k j) =
          frobSq (KMat alg lam k j) - (2 / (k : ℝ)) * Matrix.trace (KMat alg lam k j) +
            (d : ℝ) / (k : ℝ) ^ 2 := by
      intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      simp only [DeltaMat, UMat, hjk, ↓reduceIte]
      unfold frobSq
      have h1 : ∀ a b : Fin d,
          (KMat alg lam k j a b - (1 / (k : ℝ)) * (if a = b then (1 : ℝ) else 0)) ^ 2 =
          (KMat alg lam k j a b) ^ 2 -
            (2 / (k : ℝ)) * (if a = b then KMat alg lam k j a b else 0) +
            (1 / (k : ℝ) ^ 2) * (if a = b then (1 : ℝ) else 0) := by
        intro a b
        by_cases hab : a = b
        · simp [hab]; ring
        · simp [hab]
      have hmat : ∀ a b : Fin d,
          (KMat alg lam k j - (1 / (k : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)) a b =
          KMat alg lam k j a b - (1 / (k : ℝ)) * (if a = b then (1 : ℝ) else 0) := by
        intro a b; simp [Matrix.one_apply]
      simp_rw [hmat, h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.trace, Matrix.diag,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have htr_sum : ∑ j ∈ Finset.range k, Matrix.trace (KMat alg lam k j) =
        (d : ℝ) - Matrix.trace (CMat alg lam k) := by
      have hC : Matrix.trace (CMat alg lam k) =
          (d : ℝ) - ∑ j ∈ Finset.range k, Matrix.trace (KMat alg lam k j) := by
        unfold CMat
        rw [Matrix.trace_sub, Matrix.trace_sum, Matrix.trace_one, Fintype.card_fin]
      linarith
    rw [htr_sum]
    field_simp [hk_pos.ne']
    ring
  rw [hexpand]
  have htr_le : Matrix.trace (CMat alg lam k) ≤ B * Real.sqrt (d : ℝ) / Real.sqrt ((k : ℝ) + 1) :=
    by
    have h1 := le_trans (le_abs_self _) (abs_trace_le_sqrt_mul_frob (CMat alg lam k))
    have h2 : Real.sqrt (frobSq (CMat alg lam k)) ≤ B / Real.sqrt ((k : ℝ) + 1) := by
      calc
        Real.sqrt (frobSq (CMat alg lam k))
          ≤ Real.sqrt (B ^ 2 / ((k : ℝ) + 1)) := Real.sqrt_le_sqrt hb
        _ = Real.sqrt (B ^ 2) / Real.sqrt ((k : ℝ) + 1) := Real.sqrt_div (sq_nonneg B) _
        _ = B / Real.sqrt ((k : ℝ) + 1) := by rw [Real.sqrt_sq hB0]
    calc
      Matrix.trace (CMat alg lam k) ≤ Real.sqrt (d : ℝ) * Real.sqrt (frobSq (CMat alg lam k)) :=
        h1
      _ ≤ Real.sqrt (d : ℝ) * (B / Real.sqrt ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
      _ = B * Real.sqrt (d : ℝ) / Real.sqrt ((k : ℝ) + 1) := by ring
  have hdiff : (1 + ε) * (d : ℝ) / ((k : ℝ) + 1) - (d : ℝ) / (k : ℝ) ≤ ε * (d : ℝ) / (k : ℝ) := by
    have hle1 : (1 + ε) * (d : ℝ) / ((k : ℝ) + 1) ≤ (1 + ε) * (d : ℝ) / (k : ℝ) := by
      gcongr
      linarith
    linarith [show (1 + ε) * (d : ℝ) / (k : ℝ) - (d : ℝ) / (k : ℝ) = ε * (d : ℝ) / (k : ℝ) by ring]
  have htr_div : 2 * Matrix.trace (CMat alg lam k) / (k : ℝ) ≤
      2 * B * Real.sqrt (d : ℝ) / ((k : ℝ) * Real.sqrt ((k : ℝ) + 1)) := by
    calc
      2 * Matrix.trace (CMat alg lam k) / (k : ℝ)
        ≤ 2 * (B * Real.sqrt (d : ℝ) / Real.sqrt ((k : ℝ) + 1)) / (k : ℝ) := by gcongr
      _ = 2 * B * Real.sqrt (d : ℝ) / ((k : ℝ) * Real.sqrt ((k : ℝ) + 1)) := by ring
  linarith

/-- Test vector action `R_lam(m) = ∑_{j < m} j • Δ_λ(m, j)`. -/
noncomputable def RMat {d : ℕ} (alg : NonAdaptiveAlgorithm d) (lam : ℝ) (m : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ j ∈ Finset.range m, ((j : ℝ) • DeltaMat alg lam m j)

/-- Action of `U` on `V_j = j • I_d`: `UV(m) = ∑_{j < m} j • U(m, j)`. -/
noncomputable def UVMat (d : ℕ) (m : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ j ∈ Finset.range m, ((j : ℝ) • UMat d m j)

lemma UV_mat_eq (d : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    UVMat d m = (((m : ℝ) - 1) / 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  unfold UVMat
  have hterm : ∀ j ∈ Finset.range m, (j : ℝ) • UMat d m j =
      ((j : ℝ) * (m : ℝ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    intro j hj
    simp only [UMat, Finset.mem_range.mp hj, ↓reduceIte, smul_smul]
    congr 1; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, ← Finset.sum_mul, sum_range_nat_real]
  congr 1
  field_simp [hm_pos.ne']

lemma UUV_mat_eq (d : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∑ m ∈ Finset.range k, UMat d k m * UVMat d m =
      (((k : ℝ) - 1) * ((k : ℝ) - 2) / (4 * (k : ℝ))) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hUV0 : UVMat d 0 = 0 := by simp [UVMat]
  have hterm : ∀ m ∈ Finset.range k,
      UMat d k m * UVMat d m =
        (if m = 0 then (0 : ℝ) else ((m : ℝ) - 1) * (2 * (k : ℝ))⁻¹) •
          (1 : Matrix (Fin d) (Fin d) ℝ) := by
    intro m hm
    have hmk : m < k := Finset.mem_range.mp hm
    by_cases hm0 : m = 0
    · subst hm0; simp [hUV0]
    · simp only [hm0, ↓reduceIte, UMat, hmk, UV_mat_eq d (Nat.pos_of_ne_zero hm0),
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      congr 1; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
  congr 1
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk]; simp
  have hsplit : ∑ m ∈ Finset.range k, (if m = 0 then (0 : ℝ) else ((m : ℝ) - 1) * (2 * (k : ℝ))⁻¹) =
      ∑ m ∈ Finset.range (k - 1), (m : ℝ) * (2 * (k : ℝ))⁻¹ := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    conv_lhs => rw [hk_eq, Finset.sum_range_succ']
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, add_zero, Nat.cast_add,
      Nat.cast_one, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hcast]
    ring
  rw [hsplit, ← Finset.sum_mul, sum_range_nat_real, hcast]
  field_simp [hk_pos.ne']
  ring

/-- Exact resolvent identity applied to `V_j = j • I_d`. -/
lemma trace_resolvent_V_identity {d : ℕ} (alg : NonAdaptiveAlgorithm d) {μ L : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (k : ℕ) :
    (L / μ - 1) • (UVMat d k - ∑ m ∈ Finset.range k, UMat d k m * UVMat d m) =
      RMat alg L k - (L / μ) • RMat alg μ k +
      (L / μ - 1) • (∑ m ∈ Finset.range k, UMat d k m * RMat alg L m) +
      (L / μ - 1) • (∑ m ∈ Finset.range k, DeltaMat alg μ k m * UVMat d m) +
      (L / μ - 1) • (∑ m ∈ Finset.range k, DeltaMat alg μ k m * RMat alg L m) := by
  let κ : ℝ := L / μ
  have hK_split : ∀ (lam : ℝ) (a b : ℕ), b < a →
      KMat alg lam a b = UMat d a b + DeltaMat alg lam a b := by
    intro lam a b hab; simp [DeltaMat, hab]
  have hsum_res :
      ∑ j ∈ Finset.range k, (j : ℝ) • (κ • KMat alg μ k j - KMat alg L k j) =
      (κ - 1) • ∑ m ∈ Finset.range k, KMat alg μ k m *
        (∑ j ∈ Finset.range m, (j : ℝ) • KMat alg L m j) := by
    have hstep1 : ∀ j ∈ Finset.range k,
        (j : ℝ) • (κ • KMat alg μ k j - KMat alg L k j) =
        (κ - 1) • ∑ m ∈ Finset.range k, KMat alg μ k m * ((j : ℝ) • KMat alg L m j) := by
      intro j _
      have hkr := (K_mat_resolvent_kappa alg hμ hL k j).2
      rw [hkr, smul_comm, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ => (Matrix.mul_smul _ _ _).symm
    rw [Finset.sum_congr rfl hstep1, ← Finset.smul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← Matrix.mul_sum]
    congr 1
    have hmk : m ≤ k := Nat.le_of_lt (Finset.mem_range.mp hm)
    symm
    refine Finset.sum_subset (Finset.range_mono hmk) fun j _ hjm => ?_
    have hmj : m ≤ j := not_lt.mp (by simpa [Finset.mem_range] using hjm)
    rw [K_mat_eq_zero_of_le alg L hmj, smul_zero]
  have hKV : ∀ (lam : ℝ) (a : ℕ),
      ∑ j ∈ Finset.range a, (j : ℝ) • KMat alg lam a j = UVMat d a + RMat alg lam a := by
    intro lam a
    unfold UVMat RMat
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hK_split lam a j (Finset.mem_range.mp hj), smul_add]
  have hlhs_rw : ∑ j ∈ Finset.range k, (j : ℝ) • (κ • KMat alg μ k j - KMat alg L k j) =
      κ • (UVMat d k + RMat alg μ k) - (UVMat d k + RMat alg L k) := by
    rw [← hKV μ k, ← hKV L k, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_sub, smul_comm]
  have hrhs_rw : ∑ m ∈ Finset.range k, KMat alg μ k m * (UVMat d m + RMat alg L m) =
      (∑ m ∈ Finset.range k, UMat d k m * UVMat d m) +
      (∑ m ∈ Finset.range k, UMat d k m * RMat alg L m) +
      (∑ m ∈ Finset.range k, DeltaMat alg μ k m * UVMat d m) +
      (∑ m ∈ Finset.range k, DeltaMat alg μ k m * RMat alg L m) := by
    have h1 : ∀ m ∈ Finset.range k,
        KMat alg μ k m * (UVMat d m + RMat alg L m) =
        UMat d k m * UVMat d m + UMat d k m * RMat alg L m +
          DeltaMat alg μ k m * UVMat d m + DeltaMat alg μ k m * RMat alg L m := by
      intro m hm
      rw [hK_split μ k m (Finset.mem_range.mp hm), add_mul, mul_add, mul_add]
      abel
    rw [Finset.sum_congr rfl h1]
    simp only [Finset.sum_add_distrib]
  rw [hlhs_rw] at hsum_res
  simp_rw [hKV L] at hsum_res
  rw [hrhs_rw] at hsum_res
  ext a b
  have hpt := congrFun (congrFun hsum_res a) b
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hpt ⊢
  linarith

/-- Frobenius norm bound on `RMat alg lam m` from a row-sum bound on `DeltaMat`. -/
lemma R_mat_frob_bound {d : ℕ} (alg : NonAdaptiveAlgorithm d) {lam η : ℝ} (hη : 0 ≤ η)
    {m : ℕ} (hm1 : 1 ≤ m)
    (hrow : ∑ j ∈ Finset.range m, frobSq (DeltaMat alg lam m j) ≤ η * (d : ℝ) / (m : ℝ)) :
    Real.sqrt (frobSq (RMat alg lam m)) ≤ Real.sqrt (η * (d : ℝ) / 3) * (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have htri : Real.sqrt (frobSq (RMat alg lam m)) ≤
      ∑ j ∈ Finset.range m, (j : ℝ) * Real.sqrt (frobSq (DeltaMat alg lam m j)) := by
    calc
      Real.sqrt (frobSq (RMat alg lam m))
        ≤ ∑ j ∈ Finset.range m, Real.sqrt (frobSq ((j : ℝ) • DeltaMat alg lam m j)) :=
          sqrt_frobSq_sum_le _ _
      _ = ∑ j ∈ Finset.range m, (j : ℝ) * Real.sqrt (frobSq (DeltaMat alg lam m j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [sqrt_frobSq_smul, abs_of_nonneg (Nat.cast_nonneg j)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m)
    (fun j : ℕ => (j : ℝ)) (fun j : ℕ => Real.sqrt (frobSq (DeltaMat alg lam m j)))
  have hsq_frob : ∑ j ∈ Finset.range m, Real.sqrt (frobSq (DeltaMat alg lam m j)) ^ 2 =
      ∑ j ∈ Finset.range m, frobSq (DeltaMat alg lam m j) :=
    Finset.sum_congr rfl fun j _ => Real.sq_sqrt (frobSq_nonneg _)
  rw [hsq_frob] at hcs
  have hprod : (∑ j ∈ Finset.range m, (j : ℝ) ^ 2) * ∑ j ∈ Finset.range m,
    frobSq (DeltaMat alg lam m j) ≤
      (η * (d : ℝ) / 3) * (m : ℝ) ^ 2 := by
    calc
      (∑ j ∈ Finset.range m, (j : ℝ) ^ 2) * ∑ j ∈ Finset.range m, frobSq (DeltaMat alg lam m j)
        ≤ ((m : ℝ) ^ 3 / 3) * (η * (d : ℝ) / (m : ℝ)) :=
          mul_le_mul (sum_range_sq_le_cube_div_three m) hrow
            (Finset.sum_nonneg fun _ _ => frobSq_nonneg _) (by positivity)
      _ = (η * (d : ℝ) / 3) * (m : ℝ) ^ 2 := by field_simp [hm_pos.ne']
  have hsq_le : (∑ j ∈ Finset.range m, (j : ℝ) * Real.sqrt (frobSq (DeltaMat alg lam m j))) ^ 2 ≤
      (Real.sqrt (η * (d : ℝ) / 3) * (m : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact le_trans hcs hprod
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq (Finset.sum_nonneg fun j _ =>
    mul_nonneg (Nat.cast_nonneg j) (Real.sqrt_nonneg _)),
    Real.sqrt_sq (by positivity)] at hsqrt
  exact le_trans htri hsqrt


end SolveAll.NonAdaptiveAlgorithmsQueryBadPoints

end

end Papers.colt19_bad_queries
