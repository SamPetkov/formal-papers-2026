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

public import Papers.subagging_optimal_k.Part07

/-!
# Underparameterized Optimal Subsample Sizes in Infinite-Ensemble M-Estimator Subagging (Part 8)

Part 8 of 14 of the Lean 4 formalization of Hexagon `2612.01042v1`.
-/

namespace Papers.subagging_optimal_k

@[expose] public section

noncomputable section
open Filter Topology BigOperators Matrix
namespace SolveAll.SubaggingOptimalSubsampleSize

lemma continuous_responseVec_triple {n p : ℕ} :
    Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin p → ℝ) × (Fin n → ℝ) =>
      responseVec q.1 q.2.1 q.2.2) := by
  refine continuous_pi fun i => ?_
  have h1 :
    Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin p → ℝ) × (Fin n → ℝ) => dot (q.1 i) q.2.1) := by
    have hpair :
      Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin p → ℝ) × (Fin n → ℝ) => (q.1 i, q.2.1)) :=
      ((continuous_apply i).comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)
    exact continuous_dot.comp hpair
  have h2 : Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin p → ℝ) × (Fin n → ℝ) => q.2.2 i) :=
    (continuous_apply i).comp (continuous_snd.comp continuous_snd)
  exact h1.add h2

lemma continuous_baseLearner_triple {n p : ℕ} (I : Finset (Fin n)) {lam : ℝ} (hlam : 0 < lam) :
    Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin p → ℝ) × (Fin n → ℝ) =>
      baseLearner I lam q.1 (responseVec q.1 q.2.1 q.2.2)) := by
  have harg : Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin p → ℝ) × (Fin n → ℝ) =>
      (q.1, responseVec q.1 q.2.1 q.2.2)) :=
    continuous_fst.prodMk continuous_responseVec_triple
  have hcomp := (continuous_baseLearner I hlam).comp harg
  exact hcomp

lemma continuous_fullEnsemble_triple {n p : ℕ} {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin p → ℝ) × (Fin n → ℝ) =>
      fullEnsemble lam k q.1 (responseVec q.1 q.2.1 q.2.2)) := by
  have harg : Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin p → ℝ) × (Fin n → ℝ) =>
      (q.1, responseVec q.1 q.2.1 q.2.2)) :=
    continuous_fst.prodMk continuous_responseVec_triple
  have hcomp := (continuous_fullEnsemble hlam k).comp harg
  exact hcomp

lemma continuous_neg_noise_triple {n p : ℕ} :
    Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin p → ℝ) × (Fin n → ℝ) => (q.1, q.2.1, -q.2.2)) :=
  continuous_fst.prodMk
    ((continuous_fst.comp continuous_snd).prodMk ((continuous_snd.comp continuous_snd).neg))

lemma sqNorm_finset_sum_le {p : ℕ} {ι : Type*} (s : Finset ι) (v : ι → Fin p → ℝ) :
    sqNorm (∑ a ∈ s, v a) ≤ (s.card : ℝ) * ∑ a ∈ s, sqNorm (v a) := by
  unfold sqNorm
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_apply, ← Finset.mul_sum]
  have hcs : (∑ a ∈ s, v a j) ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, (v a j) ^ 2 := by
    have hnn : 0 ≤ ∑ a ∈ s, ∑ b ∈ s, (v a j - v b j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hid : ∑ a ∈ s, ∑ b ∈ s, (v a j - v b j) ^ 2
        = 2 * ((s.card : ℝ) * ∑ a ∈ s, (v a j) ^ 2 - (∑ a ∈ s, v a j) ^ 2) := by
      have hexp : ∀ a ∈ s, ∑ b ∈ s, (v a j - v b j) ^ 2
          = (s.card : ℝ) * (v a j) ^ 2 - 2 * (v a j * ∑ b ∈ s, v b j) + ∑ b ∈ s, (v b j) ^ 2 := by
        intro a _
        have h1 : ∀ b : ι, (v a j - v b j) ^ 2 = (v a j) ^ 2 - 2 * (v a j * v b j) + (v b j) ^ 2 :=
          fun b => by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum]
      rw [Finset.sum_congr rfl hexp]
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        Finset.sum_const, nsmul_eq_mul]
      ring
    linarith
  exact hcs

lemma dataPolyGrowth_sqNorm_baseLearner {n p : ℕ} (I : Finset (Fin n)) {lam : ℝ} (hlam : 0 < lam) :
    DataPolyGrowth n p (fun X θ z => sqNorm (baseLearner I lam X (responseVec X θ z))) := by
  refine ⟨continuous_sqNorm.comp (continuous_baseLearner_triple I hlam),
    (2 / lam) * (2 * (n : ℝ)), 1, by positivity, fun X θ z => ?_⟩
  rw [abs_of_nonneg (sqNorm_nonneg _)]
  have h1 := baseLearner_sqNorm_le I hlam X (responseVec X θ z)
  have h2 := sum_abs_responseVec_le I X θ z
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 / lam)
  linarith

lemma sqNorm_fullEnsemble_le {n p : ℕ} {lam : ℝ} (hlam : 0 < lam) {k : ℕ} (hkn : k ≤ n)
    (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) :
    sqNorm (fullEnsemble lam k X y) ≤ (2 / lam) * ∑ i : Fin n, |y i| := by
  set S := (Finset.univ : Finset (Fin n)).powersetCard k
  have hcard : S.card = Nat.choose n k := by simp [S]
  have hpos : (0 : ℝ) < (Nat.choose n k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  unfold fullEnsemble
  rw [sqNorm_smul]
  have hsum_le := sqNorm_finset_sum_le S (fun I => baseLearner I lam X y)
  have hterm : ∀ I ∈ S, sqNorm (baseLearner I lam X y) ≤ (2 / lam) * ∑ i : Fin n, |y i| := by
    intro I _
    refine le_trans (baseLearner_sqNorm_le I hlam X y) ?_
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_univ_sum_of_nonneg fun i => abs_nonneg (y i)) (by positivity)
  have htot : ∑ I ∈ S, sqNorm (baseLearner I lam X y)
      ≤ (S.card : ℝ) * ((2 / lam) * ∑ i : Fin n, |y i|) := by
    simpa using Finset.sum_le_sum hterm
  calc
    ((Nat.choose n k : ℝ)⁻¹) ^ 2 * sqNorm (∑ I ∈ S, baseLearner I lam X y)
        ≤ ((Nat.choose n k : ℝ)⁻¹) ^ 2 *
          ((S.card : ℝ) * ((S.card : ℝ) * ((2 / lam) * ∑ i : Fin n, |y i|))) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          exact le_trans hsum_le (mul_le_mul_of_nonneg_left htot (Nat.cast_nonneg _))
    _ = (2 / lam) * ∑ i : Fin n, |y i| := by rw [hcard]; field_simp [hpos.ne']

lemma dataPolyGrowth_sqNorm_fullEnsemble {n p : ℕ} {lam : ℝ} (hlam : 0 < lam) {k : ℕ} (hkn : k ≤
  n) :
    DataPolyGrowth n p (fun X θ z => sqNorm (fullEnsemble lam k X (responseVec X θ z))) := by
  refine ⟨continuous_sqNorm.comp (continuous_fullEnsemble_triple hlam k),
    (2 / lam) * (2 * (n : ℝ)), 1, by positivity, fun X θ z => ?_⟩
  rw [abs_of_nonneg (sqNorm_nonneg _)]
  have h1 := sqNorm_fullEnsemble_le hlam hkn X (responseVec X θ z)
  have h2 := sum_abs_responseVec_le Finset.univ X θ z
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 / lam)
  linarith

lemma dataPolyGrowth_sqNorm_theta {n p : ℕ} :
    DataPolyGrowth n p (fun _ θ _ => sqNorm θ) := by
  refine ⟨continuous_sqNorm.comp (continuous_fst.comp continuous_snd), 1, 2, zero_le_one,
    fun X θ z => ?_⟩
  rw [abs_of_nonneg (sqNorm_nonneg θ), one_mul]
  have h1 := sqNorm_le_prodPoly_two θ
  have h2 := one_le_matProdPoly 2 X
  have h3 := one_le_prodPoly 2 z
  have h4 : prodPoly 2 θ ≤ matProdPoly 2 X * prodPoly 2 θ := by nlinarith [prodPoly_nonneg 2 θ]
  have h5 : matProdPoly 2 X * prodPoly 2 θ ≤ matProdPoly 2 X * prodPoly 2 θ * prodPoly 2 z := by
    nlinarith [mul_nonneg (matProdPoly_nonneg 2 X) (prodPoly_nonneg 2 θ)]
  linarith

lemma dataPolyGrowth_sqNorm_vec_sub_theta {n p : ℕ}
    {v : (Fin n → Fin p → ℝ) → (Fin p → ℝ) → (Fin n → ℝ) → (Fin p → ℝ)}
    (hv_cont :
      Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin p → ℝ) × (Fin n → ℝ) => v q.1 q.2.1 q.2.2))
    (hv_sq : DataPolyGrowth n p (fun X θ z => sqNorm (v X θ z))) :
    DataPolyGrowth n p (fun X θ z => sqNorm (v X θ z - θ)) := by
  rcases hv_sq with ⟨_, Cv, mv, hCv, hbv⟩
  let M := max mv 2
  refine ⟨continuous_sqNorm.comp (hv_cont.sub (continuous_fst.comp continuous_snd)),
    2 * Cv + 2, M, by linarith, fun X θ z => ?_⟩
  rw [abs_of_nonneg (sqNorm_nonneg _)]
  have htri : sqNorm (v X θ z - θ) ≤ 2 * sqNorm (v X θ z) + 2 * sqNorm θ := by
    have hnn : 0 ≤ sqNorm (v X θ z + θ) := sqNorm_nonneg _
    have hid : sqNorm (v X θ z - θ) + sqNorm (v X θ z + θ) = 2 * sqNorm (v X θ z) + 2 * sqNorm θ :=
      by
      rw [sqNorm_sub, sqNorm_add]; ring
    linarith
  have h1 : sqNorm (v X θ z) ≤ Cv * matProdPoly M X * prodPoly M θ * prodPoly M z := by
    have ha := matProdPoly_mono (le_max_left mv 2) X
    have hb := prodPoly_mono (le_max_left mv 2) θ
    have hc := prodPoly_mono (le_max_left mv 2) z
    have h12 := mul_le_mul ha hb (prodPoly_nonneg mv θ) (matProdPoly_nonneg M X)
    have h123 := mul_le_mul h12 hc (prodPoly_nonneg mv z)
      (mul_nonneg (matProdPoly_nonneg M X) (prodPoly_nonneg M θ))
    have h0 := hbv X θ z
    rw [abs_of_nonneg (sqNorm_nonneg _)] at h0
    have := mul_le_mul_of_nonneg_left h123 hCv
    linarith
  have h2 : sqNorm θ ≤ matProdPoly M X * prodPoly M θ * prodPoly M z := by
    have ha := one_le_matProdPoly M X
    have hb := le_trans (sqNorm_le_prodPoly_two θ) (prodPoly_mono (le_max_right mv 2) θ)
    have hc := one_le_prodPoly M z
    have h4 : prodPoly M θ ≤ matProdPoly M X * prodPoly M θ := by nlinarith [prodPoly_nonneg M θ]
    have h5 : matProdPoly M X * prodPoly M θ ≤ matProdPoly M X * prodPoly M θ * prodPoly M z := by
      nlinarith [mul_nonneg (matProdPoly_nonneg M X) (prodPoly_nonneg M θ)]
    linarith
  linarith

lemma dataPolyGrowth_dot_vec_theta {n p : ℕ}
    {v : (Fin n → Fin p → ℝ) → (Fin p → ℝ) → (Fin n → ℝ) → (Fin p → ℝ)}
    (hv_cont :
      Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin p → ℝ) × (Fin n → ℝ) => v q.1 q.2.1 q.2.2))
    (hv_sq : DataPolyGrowth n p (fun X θ z => sqNorm (v X θ z))) :
    DataPolyGrowth n p (fun X θ z => dot (v X θ z) θ) := by
  rcases hv_sq with ⟨_, Cv, mv, hCv, hbv⟩
  let M := max mv 2
  refine ⟨continuous_dot.comp (hv_cont.prodMk (continuous_fst.comp continuous_snd)),
    Cv + 1, M, by linarith, fun X θ z => ?_⟩
  have hcs : |dot (v X θ z) θ| ≤ sqNorm (v X θ z) + sqNorm θ := by
    have h1 := abs_dot_le_sqrt_mul_sqrt (v X θ z) θ
    have h2 : Real.sqrt (sqNorm (v X θ z)) * Real.sqrt (sqNorm θ)
        ≤ (sqNorm (v X θ z) + sqNorm θ) / 2 := by
      have hsq := sq_nonneg (Real.sqrt (sqNorm (v X θ z)) - Real.sqrt (sqNorm θ))
      have ha : (Real.sqrt (sqNorm (v X θ z))) ^ 2 = sqNorm (v X θ z) :=
        Real.sq_sqrt (sqNorm_nonneg _)
      have hb : (Real.sqrt (sqNorm θ)) ^ 2 = sqNorm θ := Real.sq_sqrt (sqNorm_nonneg _)
      nlinarith
    linarith [sqNorm_nonneg (v X θ z), sqNorm_nonneg θ]
  have h1 : sqNorm (v X θ z) ≤ Cv * matProdPoly M X * prodPoly M θ * prodPoly M z := by
    have ha := matProdPoly_mono (le_max_left mv 2) X
    have hb := prodPoly_mono (le_max_left mv 2) θ
    have hc := prodPoly_mono (le_max_left mv 2) z
    have h12 := mul_le_mul ha hb (prodPoly_nonneg mv θ) (matProdPoly_nonneg M X)
    have h123 := mul_le_mul h12 hc (prodPoly_nonneg mv z)
      (mul_nonneg (matProdPoly_nonneg M X) (prodPoly_nonneg M θ))
    have h0 := hbv X θ z
    rw [abs_of_nonneg (sqNorm_nonneg _)] at h0
    have := mul_le_mul_of_nonneg_left h123 hCv
    linarith
  have h2 : sqNorm θ ≤ matProdPoly M X * prodPoly M θ * prodPoly M z := by
    have ha := one_le_matProdPoly M X
    have hb := le_trans (sqNorm_le_prodPoly_two θ) (prodPoly_mono (le_max_right mv 2) θ)
    have hc := one_le_prodPoly M z
    have h4 : prodPoly M θ ≤ matProdPoly M X * prodPoly M θ := by nlinarith [prodPoly_nonneg M θ]
    have h5 : matProdPoly M X * prodPoly M θ ≤ matProdPoly M X * prodPoly M θ * prodPoly M z := by
      nlinarith [mul_nonneg (matProdPoly_nonneg M X) (prodPoly_nonneg M θ)]
    linarith
  linarith

/-! ### Part 1: Deterministic Symmetrized KKT Projection Bound (`1 ≤ k ≤ p / 4`, all `λ > 0`) -/

/-- Symmetrized base learner `v_I = (1/2)(θ̂_I(Xθ + z) + θ̂_I(Xθ - z))`. -/
def symmBaseLearner {n p : ℕ} (I : Finset (Fin n)) (lam : ℝ)
    (X : Fin n → Fin p → ℝ) (θ : Fin p → ℝ) (z : Fin n → ℝ) : Fin p → ℝ :=
  (1 / 2 : ℝ) • (baseLearner I lam X (responseVec X θ z) +
    baseLearner I lam X (responseVec X θ (-z)))

lemma continuous_symmBaseLearner_triple {n p : ℕ} (I : Finset (Fin n)) {lam : ℝ} (hlam : 0 < lam) :
    Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin p → ℝ) × (Fin n → ℝ) =>
      symmBaseLearner I lam q.1 q.2.1 q.2.2) := by
  have h1 := continuous_baseLearner_triple (n := n) (p := p) I hlam
  have h2 : Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin p → ℝ) × (Fin n → ℝ) =>
      baseLearner I lam q.1 (responseVec q.1 q.2.1 (-q.2.2))) :=
    (h1.comp continuous_neg_noise_triple).congr fun _ => rfl
  exact (h1.add h2).const_smul (1 / 2 : ℝ)

/-- Deterministic KKT characterization of `symmBaseLearner`:
    (1) `v ∈ span {X i | i ∈ I}`, and (2) `‖v‖₂² ≤ ⟨v, θ⟩` for EVERY `X, θ, z, I, λ > 0`! -/
lemma symmBaseLearner_kkt {n p : ℕ} (I : Finset (Fin n)) {lam : ℝ} (hlam : 0 < lam)
    (X : Fin n → Fin p → ℝ) (θ : Fin p → ℝ) (z : Fin n → ℝ) :
    (∃ c : Fin n → ℝ, ∀ j : Fin p, symmBaseLearner I lam X θ z j = ∑ i ∈ I, c i * X i j) ∧
      sqNorm (symmBaseLearner I lam X θ z) ≤ dot (symmBaseLearner I lam X θ z) θ := by
  let b1 := baseLearner I lam X (responseVec X θ z)
  let b2 := baseLearner I lam X (responseVec X θ (-z))
  let v := symmBaseLearner I lam X θ z
  have hg1 := baseLearner_grad_eq_zero I hlam X (responseVec X θ z)
  have hg2 := baseLearner_grad_eq_zero I hlam X (responseVec X θ (-z))
  let r1 : Fin n → ℝ := fun i => dot (X i) (θ - b1) + z i
  let r2 : Fin n → ℝ := fun i => dot (X i) (b2 - θ) + z i
  have hr1 : ∀ i, responseVec X θ z i - dot (X i) b1 = r1 i := fun i => by
    unfold responseVec; dsimp [r1]; rw [dot_sub_right]; ring
  have hr2 : ∀ i, responseVec X θ (-z) i - dot (X i) b2 = -r2 i := fun i => by
    unfold responseVec; dsimp [r2]; rw [dot_sub_right]; ring
  have hv_coord : ∀ j : Fin p,
      2 * lam * v j = ∑ i ∈ I, (huberDeriv (r1 i) - huberDeriv (r2 i)) * X i j := by
    intro j
    have h1 : lam * b1 j = ∑ i ∈ I, huberDeriv (r1 i) * X i j := by
      have h := congrFun hg1 j
      simp only [mEstGrad, Pi.zero_apply] at h
      have hrew : (∑ i ∈ I, huberDeriv (responseVec X θ z i - dot (X i) b1) * X i j)
          = ∑ i ∈ I, huberDeriv (r1 i) * X i j :=
        Finset.sum_congr rfl fun i _ => by rw [hr1 i]
      linarith
    have h2 : lam * b2 j = ∑ i ∈ I, (-huberDeriv (r2 i)) * X i j := by
      have h := congrFun hg2 j
      simp only [mEstGrad, Pi.zero_apply] at h
      have hrew : (∑ i ∈ I, huberDeriv (responseVec X θ (-z) i - dot (X i) b2) * X i j)
          = ∑ i ∈ I, (-huberDeriv (r2 i)) * X i j :=
        Finset.sum_congr rfl fun i _ => by rw [hr2 i, huberDeriv_neg]
      linarith
    have hsum : 2 * lam * v j = lam * b1 j + lam * b2 j := by
      change 2 * lam * ((1 / 2 : ℝ) * (b1 j + b2 j)) = lam * b1 j + lam * b2 j; ring
    rw [hsum, h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  constructor
  · refine ⟨fun i => (2 * lam)⁻¹ * (huberDeriv (r1 i) - huberDeriv (r2 i)), fun j => ?_⟩
    have h := hv_coord j
    have hmul : ∑ i ∈ I, (2 * lam)⁻¹ * (huberDeriv (r1 i) - huberDeriv (r2 i)) * X i j
        = (2 * lam)⁻¹ * ∑ i ∈ I, (huberDeriv (r1 i) - huberDeriv (r2 i)) * X i j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    change v j = _
    rw [hmul, ← h]; field_simp [hlam.ne']
  · have hr_diff : ∀ i : Fin n, r1 i - r2 i = 2 * dot (X i) (θ - v) := by
      intro i
      dsimp [r1, r2, v, symmBaseLearner]
      rw [dot_sub_right, dot_sub_right, dot_sub_right, dot_smul_right, dot_add_right]
      ring
    have h4lam : 4 * lam * dot v (θ - v)
        = ∑ i ∈ I, (huberDeriv (r1 i) - huberDeriv (r2 i)) * (r1 i - r2 i) := by
      have h1 : 4 * lam * dot v (θ - v) = ∑ j : Fin p, (2 * lam * v j) * (2 * (θ - v) j) := by
        unfold dot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1]
      simp_rw [hv_coord, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hr_diff i]
      unfold dot
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hnn : 0 ≤ ∑ i ∈ I, (huberDeriv (r1 i) - huberDeriv (r2 i)) * (r1 i - r2 i) := by
      refine Finset.sum_nonneg fun i _ => ?_
      rcases le_total (r2 i) (r1 i) with hle | hle
      · exact mul_nonneg (sub_nonneg.mpr (monotone_huberDeriv hle)) (sub_nonneg.mpr hle)
      · have h1 : huberDeriv (r1 i) - huberDeriv (r2 i) ≤ 0 :=
          sub_nonpos.mpr (monotone_huberDeriv hle)
        have h2 : r1 i - r2 i ≤ 0 := sub_nonpos.mpr hle
        nlinarith
    have hdot_nn : 0 ≤ dot v (θ - v) := by nlinarith
    rw [dot_sub_right, ← sqNorm_eq_dot] at hdot_nn
    linarith

/-- Subspace projection bound for `symmBaseLearner` at fixed `X`:
    `E_{θ, z}[‖v_I‖₂²] ≤ |I| * ρ²` for EVERY `X`, `I`, and `λ > 0`. -/
lemma signalE_noiseE_sqNorm_symmBaseLearner_le {n p : ℕ} (I : Finset (Fin n)) {lam : ℝ} (hlam : 0 <
  lam)
    (X : Fin n → Fin p → ℝ) :
    signalE p (fun θ => noiseE n (fun z => sqNorm (symmBaseLearner I lam X θ z)))
      ≤ (I.card : ℝ) * rhoVal ^ 2 := by
  let k := I.card
  let e : Fin k ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  obtain ⟨Q, r, hQ, hrk, hrp, hzero⟩ :=
    exists_orth_matrix_orth_to_vectors (fun s : Fin k => X (e s))
  have hQt_orth : (Qᵀ)ᵀ * Qᵀ = 1 := by rw [Matrix.transpose_transpose]; exact orth_mul_transpose hQ
  -- Deterministic pointwise bound: `sqNorm (v_I X θ z) ≤ ∑ j < r, ((Qᵀ *ᵥ θ) j)^2`
  have hdet : ∀ θ z, sqNorm (symmBaseLearner I lam X θ z)
      ≤ ∑ j : Fin p, if j.val < r then ((Qᵀ.mulVec θ) j) ^ 2 else 0 := by
    intro θ z
    obtain ⟨⟨c, hc⟩, hv_le⟩ := symmBaseLearner_kkt I hlam X θ z
    let w := Qᵀ.mulVec (symmBaseLearner I lam X θ z)
    let u := Qᵀ.mulVec θ
    have hw_zero : ∀ j : Fin p, r ≤ j.val → w j = 0 := by
      intro j hj
      dsimp [w]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      have hrew : (∑ l : Fin p, Q l j * symmBaseLearner I lam X θ z l)
          = ∑ l : Fin p, Q l j * ∑ i ∈ I, c i * X i l :=
        Finset.sum_congr rfl fun l _ => by rw [hc l]
      rw [hrew]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hfactor : ∑ l : Fin p, Q l j * (c i * X i l) = c i * (Qᵀ.mulVec (X i)) j := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hfactor]
      have h0 : (Qᵀ.mulVec (X i)) j = 0 := by
        have := hzero (e.symm ⟨i, hi⟩) j hj
        simpa using this
      rw [h0, mul_zero]
    let u_trunc : Fin p → ℝ := fun j => if j.val < r then u j else 0
    have hdot_eq : dot w u = dot w u_trunc := by
      unfold dot
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [u_trunc]
      split_ifs with hlt
      · rfl
      · rw [hw_zero j (by omega), zero_mul, zero_mul]
    have hsq_w : sqNorm w = sqNorm (symmBaseLearner I lam X θ z) := sqNorm_mulVec_orth hQt_orth _
    have hdot_w : dot w u = dot (symmBaseLearner I lam X θ z) θ := dot_mulVec_orth hQt_orth _ _
    have hcs : (dot w u_trunc) ^ 2 ≤ sqNorm w * sqNorm u_trunc := by
      have h1 := abs_dot_le_sqrt_mul_sqrt w u_trunc
      have hsq : |dot w u_trunc| ^ 2 ≤ (Real.sqrt (sqNorm w) * Real.sqrt (sqNorm u_trunc)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs, mul_pow, Real.sq_sqrt (sqNorm_nonneg _), Real.sq_sqrt (sqNorm_nonneg _)] at hsq
      exact hsq
    rw [← hdot_eq, hdot_w, hsq_w] at hcs
    have htrunc_sq : sqNorm u_trunc = ∑ j : Fin p, if j.val < r then (u j) ^ 2 else 0 := by
      unfold sqNorm u_trunc
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [htrunc_sq] at hcs
    have hv0 : 0 ≤ sqNorm (symmBaseLearner I lam X θ z) := sqNorm_nonneg _
    have hu0 : 0 ≤ ∑ j : Fin p, if j.val < r then (u j) ^ 2 else 0 :=
      Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
    by_cases hvz : sqNorm (symmBaseLearner I lam X θ z) = 0
    · rw [hvz]; exact hu0
    · have hvpos : 0 < sqNorm (symmBaseLearner I lam X θ z) := lt_of_le_of_ne hv0 (Ne.symm hvz)
      nlinarith
  -- Integrate `hdet` over `z` and `θ`
  have hv_cont := continuous_symmBaseLearner_triple (n := n) (p := p) I hlam
  have hv_pg : DataPolyGrowth n p (fun X θ z => sqNorm (symmBaseLearner I lam X θ z)) := by
    have h1 := dataPolyGrowth_sqNorm_baseLearner (p := p) I hlam
    have h2 := dataPolyGrowth_neg_noise h1
    rcases h1 with ⟨_, C1, m1, hC1, hb1⟩
    refine ⟨continuous_sqNorm.comp hv_cont, C1, m1, hC1, fun X θ z => ?_⟩
    rw [abs_of_nonneg (sqNorm_nonneg _)]
    have hmid : sqNorm (symmBaseLearner I lam X θ z)
        ≤ (1 / 2 : ℝ) * sqNorm (baseLearner I lam X (responseVec X θ z))
          + (1 / 2 : ℝ) * sqNorm (baseLearner I lam X (responseVec X θ (-z))) := by
      unfold symmBaseLearner
      rw [sqNorm_smul, sqNorm_add]
      have hnn := sqNorm_nonneg (baseLearner I lam X (responseVec X θ z)
        - baseLearner I lam X (responseVec X θ (-z)))
      rw [sqNorm_sub] at hnn; linarith
    have hb1' := hb1 X θ z
    have hb2' := hb1 X θ (-z)
    rw [abs_of_nonneg (sqNorm_nonneg _)] at hb1' hb2'
    rw [prodPoly_neg] at hb2'
    linarith
  let gRhs : (Fin p → ℝ) → ℝ := fun θ => ∑ j : Fin p, if j.val < r then ((Qᵀ.mulVec θ) j) ^ 2 else 0
  have hg_pg : PolyGrowth p gRhs := by
    have hsub :
      PolyGrowth p (fun u : Fin p → ℝ => ∑ j : Fin p, if j.val < r then (u j) ^ 2 else 0) := by
      refine polyGrowth_finset_sum Finset.univ _ fun j _ => ?_
      split_ifs
      · refine ⟨(continuous_apply j).pow 2, 1, 2, zero_le_one, fun u => ?_⟩
        rw [abs_of_nonneg (sq_nonneg _), one_mul]
        have h1 : (u j) ^ 2 ≤ (1 + |u j|) ^ 2 := by
          rw [← sq_abs (u j)]; nlinarith [abs_nonneg (u j)]
        exact le_trans h1 (single_le_finset_prod Finset.univ (fun l => (1 + |u l|) ^ 2)
          (fun l _ => one_le_pow₀ (by linarith [abs_nonneg (u l)])) (Finset.mem_univ j))
      · exact polyGrowth_const 0
    exact polyGrowth_comp_mulVec Qᵀ hsub
  have hmono_z : ∀ θ, noiseE n (fun z => sqNorm (symmBaseLearner I lam X θ z)) ≤ gRhs θ := by
    intro θ
    have h := piE_mono isLaw1_noise1E (polyGrowth_noise_slice hv_pg X θ)
      (polyGrowth_const (gRhs θ)) (fun z => hdet θ z)
    rwa [piE_const isLaw1_noise1E] at h
  have hmono_th : signalE p (fun θ => noiseE n (fun z => sqNorm (symmBaseLearner I lam X θ z)))
      ≤ signalE p gRhs :=
    piE_mono isLaw1_g1E (polyGrowth_comp_smul rhoVal (polyGrowth_signal_noiseE hv_pg X))
      (polyGrowth_comp_smul rhoVal hg_pg) (fun u => hmono_z (rhoVal • u))
  have hval : signalE p gRhs = (r : ℝ) * rhoVal ^ 2 := by
    unfold signalE gRhs
    have hlin :
      (fun u : Fin p → ℝ => ∑ j : Fin p, if j.val < r then ((Qᵀ.mulVec (rhoVal • u)) j) ^ 2 else 0)
        = (fun u =>
          (fun w : Fin p → ℝ =>
          ∑ j : Fin p, if j.val < r then (rhoVal * w j) ^ 2 else 0) (Qᵀ.mulVec u)) := by
      ext u; refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [Matrix.mulVec_smul]; rfl
      · rfl
    rw [hlin]
    have hpg_w :
      PolyGrowth p (fun w : Fin p → ℝ =>
        ∑ j : Fin p, if j.val < r then (rhoVal * w j) ^ 2 else 0) :=
      by
      refine polyGrowth_finset_sum Finset.univ _ fun j _ => ?_
      split_ifs
      · refine ⟨(continuous_const.mul (continuous_apply j)).pow 2, rhoVal ^ 2, 2, sq_nonneg _,
          fun w => ?_⟩
        dsimp only; rw [abs_of_nonneg (sq_nonneg _), mul_pow]
        have h1 : (w j) ^ 2 ≤ prodPoly 2 w :=
          le_trans (by rw [← sq_abs (w j)]; nlinarith [abs_nonneg (w j)])
            (single_le_finset_prod Finset.univ (fun l => (1 + |w l|) ^ 2)
              (fun l _ => one_le_pow₀ (by linarith [abs_nonneg (w l)])) (Finset.mem_univ j))
        exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      · exact polyGrowth_const 0
    rw [gaussStdE_orth hQt_orth hpg_w]
    unfold gaussStdE
    rw [piE_finset_sum isLaw1_g1E]
    · have hterm_val : ∀ j : Fin p,
          piE g1E p (fun w => if j.val < r then (rhoVal * w j) ^ 2 else 0)
            = if j.val < r then rhoVal ^ 2 else 0 := by
        intro j
        split_ifs
        · have heq : (fun w : Fin p → ℝ => (rhoVal * w j) ^ 2)
              = (fun w => (fun x : ℝ => rhoVal ^ 2 * x ^ 2) (w j)) := by ext w; ring
          rw [heq, piE_coord isLaw1_g1E law1Swap_g1E_g1E j
            (polyGrowth1_const_mul _ (polyGrowth1_pow polyGrowth1_id 2)),
            g1E_const_mul _ (polyGrowth1_pow polyGrowth1_id 2), g1E_sq, mul_one]
        · exact piE_const isLaw1_g1E p 0
      simp_rw [hterm_val, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun j : Fin p => j.val < r)).card = r := by
        have hbij : (Finset.univ.filter (fun j : Fin p => j.val < r)).card =
          (Finset.univ : Finset (Fin r)).card := by
          refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) h)
          · intro b _; refine ⟨⟨b.val, lt_of_lt_of_le b.isLt hrp⟩, ?_, Fin.ext rfl⟩
            simp [b.isLt]
        simpa using hbij
      rw [hcard]
    · intro j _
      split_ifs
      · refine ⟨(continuous_const.mul (continuous_apply j)).pow 2, rhoVal ^ 2, 2, sq_nonneg _,
          fun w => ?_⟩
        dsimp only; rw [abs_of_nonneg (sq_nonneg _), mul_pow]
        have h1 : (w j) ^ 2 ≤ prodPoly 2 w :=
          le_trans (by rw [← sq_abs (w j)]; nlinarith [abs_nonneg (w j)])
            (single_le_finset_prod Finset.univ (fun l => (1 + |w l|) ^ 2)
              (fun l _ => one_le_pow₀ (by linarith [abs_nonneg (w l)])) (Finset.mem_univ j))
        exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      · exact polyGrowth_const 0
  have hrk_real : (r : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast hrk
  calc
    signalE p (fun θ => noiseE n (fun z => sqNorm (symmBaseLearner I lam X θ z)))
        ≤ signalE p gRhs := hmono_th
    _ = (r : ℝ) * rhoVal ^ 2 := hval
    _ ≤ (I.card : ℝ) * rhoVal ^ 2 := mul_le_mul_of_nonneg_right hrk_real (sq_nonneg _)

/-- **Part 1 Main Theorem**: for ALL `p ≥ 1`, `1 ≤ k ≤ n` with `4 * k ≤ p`, and ALL `λ > 0`,
    `expectedRisk n p lam k ≥ 2500`. -/
theorem expectedRisk_ge_part1 {n p k : ℕ} (hp : 1 ≤ p) (hkn : k ≤ n) (h4k : 4 * k ≤ p)
    {lam : ℝ} (hlam : 0 < lam) :
    (2500 : ℝ) ≤ expectedRisk n p lam k := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  let S := (Finset.univ : Finset (Fin n)).powersetCard k
  have hScard : S.card = Nat.choose n k := by simp [S]
  have hCpos : (0 : ℝ) < (Nat.choose n k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  let vBar : (Fin n → Fin p → ℝ) → (Fin p → ℝ) → (Fin n → ℝ) → (Fin p → ℝ) := fun X θ z =>
    (1 / 2 : ℝ) • (fullEnsemble lam k X (responseVec X θ z) +
      fullEnsemble lam k X (responseVec X θ (-z)))
  have hvBar_avg : ∀ X θ z, vBar X θ z = ((Nat.choose n k : ℝ)⁻¹) • ∑ I ∈ S,
    symmBaseLearner I lam X θ z := by
    intro X θ z
    ext j
    simp only [vBar, fullEnsemble, symmBaseLearner, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Finset.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ => by ring
  have hvBar_cont : Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin p → ℝ) × (Fin n → ℝ) =>
      vBar q.1 q.2.1 q.2.2) := by
    have h1 := continuous_fullEnsemble_triple (n := n) (p := p) hlam k
    have h2 : Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin p → ℝ) × (Fin n → ℝ) =>
        fullEnsemble lam k q.1 (responseVec q.1 q.2.1 (-q.2.2))) :=
      (h1.comp continuous_neg_noise_triple).congr fun _ => rfl
    exact (h1.add h2).const_smul (1 / 2 : ℝ)
  have hfe_sq := dataPolyGrowth_sqNorm_fullEnsemble (n := n) (p := p) hlam hkn
  have hvBar_sq_pg : DataPolyGrowth n p (fun X θ z => sqNorm (vBar X θ z)) := by
    rcases hfe_sq with ⟨_, C1, m1, hC1, hb1⟩
    refine ⟨continuous_sqNorm.comp hvBar_cont, C1, m1, hC1, fun X θ z => ?_⟩
    rw [abs_of_nonneg (sqNorm_nonneg _)]
    have hmid : sqNorm (vBar X θ z)
        ≤ (1 / 2 : ℝ) * sqNorm (fullEnsemble lam k X (responseVec X θ z))
          + (1 / 2 : ℝ) * sqNorm (fullEnsemble lam k X (responseVec X θ (-z))) := by
      dsimp [vBar]; rw [sqNorm_smul, sqNorm_add]
      have hnn := sqNorm_nonneg (fullEnsemble lam k X (responseVec X θ z)
        - fullEnsemble lam k X (responseVec X θ (-z)))
      rw [sqNorm_sub] at hnn; linarith
    have ha := hb1 X θ z
    have hb := hb1 X θ (-z)
    rw [abs_of_nonneg (sqNorm_nonneg _)] at ha hb
    rw [prodPoly_neg] at hb
    linarith
  -- Step 1: `dataE[sqNorm vBar] ≤ k * rhoVal^2`
  have hEvBar_le : dataE n p (fun X θ z => sqNorm (vBar X θ z)) ≤ (k : ℝ) * rhoVal ^ 2 := by
    have hpt : ∀ X θ z, sqNorm (vBar X θ z)
        ≤ (Nat.choose n k : ℝ)⁻¹ * ∑ I ∈ S, sqNorm (symmBaseLearner I lam X θ z) := by
      intro X θ z
      rw [hvBar_avg, sqNorm_smul]
      have hsum := sqNorm_finset_sum_le S (fun I => symmBaseLearner I lam X θ z)
      have hmul := mul_le_mul_of_nonneg_left hsum (sq_nonneg ((Nat.choose n k : ℝ)⁻¹))
      rw [hScard] at hmul
      have hsimp : ((Nat.choose n k : ℝ)⁻¹) ^ 2 *
        ((Nat.choose n k : ℝ) * ∑ I ∈ S, sqNorm (symmBaseLearner I lam X θ z))
          = (Nat.choose n k : ℝ)⁻¹ * ∑ I ∈ S, sqNorm (symmBaseLearner I lam X θ z) := by
        field_simp [hCpos.ne']
      linarith
    have hpg_symm : ∀ I ∈ S,
      DataPolyGrowth n p (fun X θ z => sqNorm (symmBaseLearner I lam X θ z)) := by
      intro I _
      have h1 := dataPolyGrowth_sqNorm_baseLearner (p := p) I hlam
      rcases h1 with ⟨_, C1, m1, hC1, hb1⟩
      have hcI := continuous_symmBaseLearner_triple (n := n) (p := p) I hlam
      refine ⟨continuous_sqNorm.comp hcI, C1, m1, hC1, fun X θ z => ?_⟩
      rw [abs_of_nonneg (sqNorm_nonneg _)]
      have hmid : sqNorm (symmBaseLearner I lam X θ z)
          ≤ (1 / 2 : ℝ) * sqNorm (baseLearner I lam X (responseVec X θ z))
            + (1 / 2 : ℝ) * sqNorm (baseLearner I lam X (responseVec X θ (-z))) := by
        unfold symmBaseLearner; rw [sqNorm_smul, sqNorm_add]
        have hnn := sqNorm_nonneg (baseLearner I lam X (responseVec X θ z)
          - baseLearner I lam X (responseVec X θ (-z)))
        rw [sqNorm_sub] at hnn; linarith
      have ha := hb1 X θ z; have hb := hb1 X θ (-z)
      rw [abs_of_nonneg (sqNorm_nonneg _)] at ha hb; rw [prodPoly_neg] at hb; linarith
    have hmono := dataE_mono hvBar_sq_pg
      (dataPolyGrowth_const_mul _ (dataPolyGrowth_finset_sum S _ hpg_symm)) hpt
    rw [dataE_const_mul _ (dataPolyGrowth_finset_sum S _ hpg_symm),
        dataE_finset_sum S _ hpg_symm] at hmono
    have hI_le : ∀ I ∈ S,
      dataE n p (fun X θ z => sqNorm (symmBaseLearner I lam X θ z)) ≤ (k : ℝ) * rhoVal ^ 2 := by
      intro I hI
      have hIcard : I.card = k := (Finset.mem_powersetCard.mp hI).2
      unfold dataE
      have hdm := designE_mono (g := fun _ => (k : ℝ) * rhoVal ^ 2)
        (matPolyGrowth_signalE_noiseE (hpg_symm I hI))
        ⟨continuous_const, (k : ℝ) * rhoVal ^ 2, 0, by positivity, fun X => by
          rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) * rhoVal ^ 2)]
          simp [matProdPoly, prodPoly_zero]⟩
        (fun X => by simpa [hIcard] using signalE_noiseE_sqNorm_symmBaseLearner_le I hlam X)
      rwa [designE_const] at hdm
    have hsum_le : ∑ I ∈ S, dataE n p (fun X θ z => sqNorm (symmBaseLearner I lam X θ z))
        ≤ (Nat.choose n k : ℝ) * ((k : ℝ) * rhoVal ^ 2) := by
      have := Finset.sum_le_sum hI_le
      simpa [hScard] using this
    calc
      dataE n p (fun X θ z => sqNorm (vBar X θ z))
          ≤ (Nat.choose n k : ℝ)⁻¹ * ∑ I ∈ S,
            dataE n p (fun X θ z => sqNorm (symmBaseLearner I lam X θ z)) := hmono
      _ ≤ (Nat.choose n k : ℝ)⁻¹ * ((Nat.choose n k : ℝ) * ((k : ℝ) * rhoVal ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (le_of_lt hCpos))
      _ = (k : ℝ) * rhoVal ^ 2 := by field_simp [hCpos.ne']
  -- Step 2: `dataE[sqNorm (vBar - θ)] ≤ p * expectedRisk n p lam k`
  have hfe_sub_pg := dataPolyGrowth_sqNorm_vec_sub_theta
    (continuous_fullEnsemble_triple hlam k) hfe_sq
  have hvBar_sub_pg := dataPolyGrowth_sqNorm_vec_sub_theta hvBar_cont hvBar_sq_pg
  have hrisk_ge_vBar : dataE n p (fun X θ z => sqNorm (vBar X θ z - θ))
      ≤ (p : ℝ) * expectedRisk n p lam k := by
    have hpt : ∀ X θ z, sqNorm (vBar X θ z - θ)
        ≤ (1 / 2 : ℝ) * sqNorm (fullEnsemble lam k X (responseVec X θ z) - θ)
          + (1 / 2 : ℝ) * sqNorm (fullEnsemble lam k X (responseVec X θ (-z)) - θ) := by
      intro X θ z
      have hmid_eq : vBar X θ z - θ = (1 / 2 : ℝ) •
          ((fullEnsemble lam k X (responseVec X θ z) - θ)
            + (fullEnsemble lam k X (responseVec X θ (-z)) - θ)) := by
        ext j
        change (1 / 2 : ℝ) * (fullEnsemble lam k X (responseVec X θ z) j
            + fullEnsemble lam k X (responseVec X θ (-z)) j) - θ j
          = (1 / 2 : ℝ) * ((fullEnsemble lam k X (responseVec X θ z) j - θ j)
            + (fullEnsemble lam k X (responseVec X θ (-z)) j - θ j))
        ring
      rw [hmid_eq, sqNorm_smul, sqNorm_add]
      have hnn := sqNorm_nonneg ((fullEnsemble lam k X (responseVec X θ z) - θ)
        - (fullEnsemble lam k X (responseVec X θ (-z)) - θ))
      rw [sqNorm_sub] at hnn; linarith
    have hmono := dataE_mono hvBar_sub_pg
      (dataPolyGrowth_add (dataPolyGrowth_const_mul _ hfe_sub_pg)
        (dataPolyGrowth_const_mul _ (dataPolyGrowth_neg_noise hfe_sub_pg))) hpt
    rw [dataE_add (dataPolyGrowth_const_mul _ hfe_sub_pg)
        (dataPolyGrowth_const_mul _ (dataPolyGrowth_neg_noise hfe_sub_pg)),
      dataE_const_mul _ hfe_sub_pg,
      dataE_const_mul _ (dataPolyGrowth_neg_noise hfe_sub_pg),
      dataE_neg_noise hfe_sub_pg] at hmono
    unfold expectedRisk
    rw [dataE_const_mul _ hfe_sub_pg]
    have hp_cancel : (p : ℝ) *
      ((p : ℝ)⁻¹ * dataE n p (fun X θ z => sqNorm (fullEnsemble lam k X (responseVec X θ z) - θ)))
        = dataE n p (fun X θ z => sqNorm (fullEnsemble lam k X (responseVec X θ z) - θ)) := by
      field_simp [hp_pos.ne']
    linarith
  -- Step 3: Reverse triangle inequality via `dataE_cauchy_schwarz`
  have hEtheta : dataE n p (fun _ θ _ => sqNorm θ) = (p : ℝ) * rhoVal ^ 2 := by
    unfold dataE noiseE
    simp only [piE_const isLaw1_noise1E, signalE_sqNorm, designE_const]
  have hEvBar_nn : 0 ≤ dataE n p (fun X θ z => sqNorm (vBar X θ z)) :=
    dataE_nonneg hvBar_sq_pg (fun _ _ _ => sqNorm_nonneg _)
  have hcs_dot : (dataE n p (fun X θ z => dot (vBar X θ z) θ)) ^ 2
      ≤ dataE n p (fun X θ z => sqNorm (vBar X θ z)) * ((p : ℝ) * rhoVal ^ 2) := by
    -- Coordinate-wise Cauchy-Schwarz: `E[∑ v_j θ_j] ≤ √(E[∑ v_j^2]) √(E[∑ θ_j^2])`
    have hpt : ∀ X θ z, dot (vBar X θ z) θ
        ≤ Real.sqrt (sqNorm (vBar X θ z)) * Real.sqrt (sqNorm θ) :=
      fun X θ z => le_trans (le_abs_self _) (abs_dot_le_sqrt_mul_sqrt _ _)
    -- Avoid `sqrt` inside `dataE` by using quadratic discriminant `0 ≤ E[sqNorm (t • vBar - θ)]`!
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * dataE n p (fun X θ z => sqNorm (vBar X θ z))
        - 2 * t * dataE n p (fun X θ z => dot (vBar X θ z) θ) + (p : ℝ) * rhoVal ^ 2 := by
      intro t
      have hdot_pg := dataPolyGrowth_dot_vec_theta hvBar_cont hvBar_sq_pg
      have hnn := dataE_nonneg
        (dataPolyGrowth_add (dataPolyGrowth_sub (dataPolyGrowth_const_mul (t ^ 2) hvBar_sq_pg)
          (dataPolyGrowth_const_mul (2 * t) hdot_pg)) dataPolyGrowth_sqNorm_theta)
        fun X θ z => by
          have := sqNorm_nonneg (t • vBar X θ z - θ)
          rw [sqNorm_sub, sqNorm_smul, dot_smul_left] at this
          linarith
      rw [dataE_add (dataPolyGrowth_sub (dataPolyGrowth_const_mul (t ^ 2) hvBar_sq_pg)
          (dataPolyGrowth_const_mul (2 * t) hdot_pg)) dataPolyGrowth_sqNorm_theta,
        dataE_sub (dataPolyGrowth_const_mul (t ^ 2) hvBar_sq_pg)
          (dataPolyGrowth_const_mul (2 * t) hdot_pg),
        dataE_const_mul _ hvBar_sq_pg, dataE_const_mul _ hdot_pg, hEtheta] at hnn
      exact hnn
    set A := dataE n p (fun X θ z => sqNorm (vBar X θ z))
    set B := dataE n p (fun X θ z => dot (vBar X θ z) θ)
    set C := (p : ℝ) * rhoVal ^ 2
    by_cases hA : A = 0
    · have hlin : ∀ t : ℝ, 0 ≤ -2 * t * B + C := fun t => by
        have := hquad t; rw [hA, mul_zero, zero_sub] at this; linarith
      have hB0 : B = 0 := by
        by_contra hne
        have := hlin ((C + 1) / (2 * B))
        have hcalc : -2 * ((C + 1) / (2 * B)) * B = -(C + 1) := by field_simp [hne]
        linarith
      rw [hB0, hA]; norm_num
    · have hApos : 0 < A := lt_of_le_of_ne hEvBar_nn (Ne.symm hA)
      have ht := hquad (B / A)
      have hcalc : (B / A) ^ 2 * A - 2 * (B / A) * B + C = (A * C - B ^ 2) / A := by
        field_simp [hApos.ne']; ring
      rw [hcalc] at ht
      have := (div_nonneg_iff.mp ht).resolve_right (fun h => by linarith [h.2])
      linarith [this.1]
  have h4k_real : 4 * (k : ℝ) ≤ (p : ℝ) := by exact_mod_cast h4k
  have hEvBar_quarter : dataE n p (fun X θ z => sqNorm (vBar X θ z)) ≤
    (1 / 4 : ℝ) * ((p : ℝ) * rhoVal ^ 2) := by
    have h1 : (k : ℝ) * rhoVal ^ 2 ≤ ((p : ℝ) / 4) * rhoVal ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith
  have hdot_le : dataE n p (fun X θ z => dot (vBar X θ z) θ) ≤
    (1 / 2 : ℝ) * ((p : ℝ) * rhoVal ^ 2) := by
    have hsq : (dataE n p (fun X θ z => dot (vBar X θ z) θ)) ^ 2 ≤
      ((1 / 2 : ℝ) * ((p : ℝ) * rhoVal ^ 2)) ^ 2 := by
      have h1 : dataE n p (fun X θ z => sqNorm (vBar X θ z)) * ((p : ℝ) * rhoVal ^ 2)
          ≤ (1 / 4 : ℝ) * ((p : ℝ) * rhoVal ^ 2) * ((p : ℝ) * rhoVal ^ 2) :=
        mul_le_mul_of_nonneg_right hEvBar_quarter (by positivity)
      linarith [show ((1 / 2 : ℝ) * ((p : ℝ) * rhoVal ^ 2)) ^ 2
        = (1 / 4 : ℝ) * ((p : ℝ) * rhoVal ^ 2) * ((p : ℝ) * rhoVal ^ 2) by ring]
    nlinarith [show 0 ≤ (1 / 2 : ℝ) * ((p : ℝ) * rhoVal ^ 2) by positivity]
  have hdot_pg := dataPolyGrowth_dot_vec_theta hvBar_cont hvBar_sq_pg
  have hexpand : dataE n p (fun X θ z => sqNorm (vBar X θ z - θ))
      = dataE n p (fun X θ z => sqNorm (vBar X θ z))
        - 2 * dataE n p (fun X θ z => dot (vBar X θ z) θ) + (p : ℝ) * rhoVal ^ 2 := by
    have heq : (fun X θ z => sqNorm (vBar X θ z - θ))
        = (fun X θ z => sqNorm (vBar X θ z) - 2 * dot (vBar X θ z) θ + sqNorm θ) := by
      ext X θ z; exact sqNorm_sub (vBar X θ z) θ
    rw [heq,
      dataE_add (dataPolyGrowth_sub hvBar_sq_pg (dataPolyGrowth_const_mul 2 hdot_pg))
        dataPolyGrowth_sqNorm_theta,
      dataE_sub hvBar_sq_pg (dataPolyGrowth_const_mul 2 hdot_pg),
      dataE_const_mul 2 hdot_pg, hEtheta]
  -- Even simpler: `E[‖vBar - θ‖²] = A - 2B + C ≥ (√C - √A)²`!
  -- Wait: if `B ≤ (1/2) C`, `A - 2B + C` only gives `A ≥ 0`, NOT `C / 4`!
  -- To get `C / 4`, use `0 ≤ (2√A - √C)²` or `2 B ≤ 2 √A √C` AND `A - 2√A √C + C = (√C - √A)² ≥
  -- (√C / 2)² = C / 4`!
  have hrev_tri : (1 / 4 : ℝ) * ((p : ℝ) * rhoVal ^ 2) ≤
    dataE n p (fun X θ z => sqNorm (vBar X θ z - θ)) := by
    set A := dataE n p (fun X θ z => sqNorm (vBar X θ z))
    set B := dataE n p (fun X θ z => dot (vBar X θ z) θ)
    set C := (p : ℝ) * rhoVal ^ 2
    have hCnn : 0 ≤ C := by positivity
    have hB_le : B ≤ Real.sqrt A * Real.sqrt C := by
      have hsq : B ^ 2 ≤ (Real.sqrt A * Real.sqrt C) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hEvBar_nn, Real.sq_sqrt hCnn]; exact hcs_dot
      nlinarith [mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg C)]
    have hrtA_le : Real.sqrt A ≤ Real.sqrt C / 2 := by
      have h1 : Real.sqrt A ≤ Real.sqrt (C / 4) := Real.sqrt_le_sqrt (by linarith)
      have h2 : Real.sqrt (C / 4) = Real.sqrt C / 2 := by
        rw [Real.sqrt_div hCnn, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hdiff_ge : Real.sqrt C / 2 ≤ Real.sqrt C - Real.sqrt A := by linarith
    have hsq_ge : (Real.sqrt C / 2) ^ 2 ≤ (Real.sqrt C - Real.sqrt A) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdiff_ge 2
    have h1 : (Real.sqrt C / 2) ^ 2 = (1 / 4 : ℝ) * C := by
      rw [div_pow, Real.sq_sqrt hCnn]; ring
    have h2 : (Real.sqrt C - Real.sqrt A) ^ 2 = A - 2 * (Real.sqrt A * Real.sqrt C) + C := by
      have : (Real.sqrt C - Real.sqrt A) ^ 2 =
        (Real.sqrt A) ^ 2 - 2 * (Real.sqrt A * Real.sqrt C) + (Real.sqrt C) ^ 2 := by ring
      rw [this, Real.sq_sqrt hEvBar_nn, Real.sq_sqrt hCnn]
    linarith
  have hrho : rhoVal = 100 := rfl
  have hp_risk : (2500 : ℝ) * (p : ℝ) ≤ (p : ℝ) * expectedRisk n p lam k := by
    have h1 : (1 / 4 : ℝ) * ((p : ℝ) * rhoVal ^ 2) = 2500 * (p : ℝ) := by rw [hrho]; ring
    linarith
  nlinarith

/-! ## Section 5: Part 2 Lower Bound (`p / 4 < k ≤ ⌊101 p / 100⌋`, `0 < λ ≤ λ₀`, `p ≥ 100`) -/

/-! ### Section 5a: Smooth Ridge Gram Matrix, Variational Schur Bound, and Expected Residual Bound
-/

/-- Pull `gaussRowE p` inside `designE n p` for the head row of `Fin (n + 1) → Fin p → ℝ`. -/
lemma designE_cons_swap {p : ℕ} :
    ∀ {n : ℕ} {F : (Fin (n + 1) → Fin p → ℝ) → ℝ}, MatPolyGrowth (n + 1) p F →
      designE (n + 1) p F = designE n p (fun X' => gaussRowE p (fun x₀ => F (Fin.cons x₀ X')))
  | 0, F, _ => by
    simp only [designE]
  | n + 1, F, hF => by
    rcases hF with ⟨hFc, C, m, hC, hbd⟩
    have hcons : Continuous (fun q : ((Fin p → ℝ) × (Fin p → ℝ)) × (Fin n → Fin p → ℝ) =>
        Fin.cons (α := fun _ => Fin p → ℝ) q.1.1 (Fin.cons (α := fun _ => Fin p → ℝ) q.1.2 q.2)) :=
      continuous_fin_cons (f := fun q : ((Fin p → ℝ) × (Fin p → ℝ)) × (Fin n → Fin p → ℝ) => q.1.1)
        (g := fun q => Fin.cons (α := fun _ => Fin p → ℝ) q.1.2 q.2)
        (continuous_fst.comp continuous_fst)
        (continuous_fin_cons (f :=
          fun q : ((Fin p → ℝ) × (Fin p → ℝ)) × (Fin n → Fin p → ℝ) => q.1.2)
          (g := fun q => q.2) (continuous_snd.comp continuous_fst) continuous_snd)
    have hG := continuous_designE_param (p := p) (n := n)
      (F := fun q : ((Fin p → ℝ) × (Fin p → ℝ)) × (Fin n → Fin p → ℝ) =>
        F (Fin.cons q.1.1 (Fin.cons q.1.2 q.2)))
      (B := fun q : (Fin p → ℝ) × (Fin p → ℝ) => C * prodPoly m q.1 * prodPoly m q.2) (m := m)
      (hFc.comp hcons)
      ((continuous_const.mul ((continuous_prodPoly m).comp continuous_fst)).mul
        ((continuous_prodPoly m).comp continuous_snd))
      (fun q => mul_nonneg (mul_nonneg hC (prodPoly_nonneg m q.1)) (prodPoly_nonneg m q.2))
      fun q X => by
        have := hbd (Fin.cons q.1 (Fin.cons q.2 X))
        rw [matProdPoly_cons, matProdPoly_cons] at this; linarith
    have hM1_nn : 0 ≤ g1E (fun t => (1 + |t|) ^ m) :=
      g1E_nonneg (polyGrowth1_pow (polyGrowth1_add (polyGrowth1_const 1) polyGrowth1_abs) m)
        (fun _ => by positivity)
    have hK_nn : 0 ≤ ((g1E (fun t => (1 + |t|) ^ m) * (1 + |(Real.sqrt (p : ℝ))⁻¹|) ^ m) ^ p) ^ n :=
      pow_nonneg (pow_nonneg (mul_nonneg hM1_nn (by positivity)) p) n
    change gaussRowE p (fun x₀ =>
      gaussRowE p (fun x₁ => designE n p (fun X => F (Fin.cons x₀ (Fin.cons x₁ X)))))
      = gaussRowE p (fun x₁ =>
        designE n p (fun X => gaussRowE p (fun x₀ => F (Fin.cons x₀ (Fin.cons x₁ X)))))
    rw [gaussRowE_swap_gaussRowE hG.1 (mul_nonneg hK_nn hC)
      (fun x₀ x₁ => by have := hG.2 (x₀, x₁); linarith)]
    congr 1; ext x₁
    have hslice : MatPolyGrowth (n + 1) p (fun Y : Fin (n + 1) → Fin p → ℝ =>
        F (Fin.cons (Y 0) (Fin.cons x₁ (fun j => Y j.succ)))) := by
      have harg : Continuous (fun Y : Fin (n + 1) → Fin p → ℝ =>
          Fin.cons (α :=
            fun _ => Fin p →
            ℝ) (Y 0) (Fin.cons (α := fun _ => Fin p → ℝ) x₁ (fun j => Y j.succ))) :=
        continuous_fin_cons (continuous_apply 0)
          (continuous_fin_cons continuous_const (continuous_pi fun j => continuous_apply j.succ))
      refine ⟨hFc.comp harg, C * prodPoly m x₁, m, mul_nonneg hC (prodPoly_nonneg m x₁), fun Y =>
        ?_⟩
      have h1 := hbd (Fin.cons (Y 0) (Fin.cons x₁ (fun j => Y j.succ)))
      rw [matProdPoly_cons, matProdPoly_cons] at h1
      have hY : matProdPoly m Y = prodPoly m (Y 0) * matProdPoly m (fun j : Fin n => Y j.succ) := by
        unfold matProdPoly; rw [Fin.prod_univ_succ]
      rw [hY]; linarith
    exact designE_cons_swap (n := n) hslice

/-- Pull `noise1E` inside `noiseE n` for the head coordinate of `Fin (n + 1) → ℝ`. -/
lemma noiseE_cons_swap :
    ∀ {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}, PolyGrowth (n + 1) f →
      noiseE (n + 1) f = noiseE n (fun z' => noise1E (fun z₀ => f (Fin.cons z₀ z')))
  | 0, f, _ => by
    simp only [noiseE, piE]
  | n + 1, f, hf => by
    rcases hf with ⟨hfc, C, m, hC, hbd⟩
    have hcons : Continuous (fun q : (ℝ × ℝ) × (Fin n → ℝ) =>
        Fin.cons (α := fun _ => ℝ) q.1.1 (Fin.cons (α := fun _ => ℝ) q.1.2 q.2)) :=
      continuous_fin_cons (f := fun q : (ℝ × ℝ) × (Fin n → ℝ) => q.1.1)
        (g := fun q => Fin.cons (α := fun _ => ℝ) q.1.2 q.2)
        (continuous_fst.comp continuous_fst)
        (continuous_fin_cons (f := fun q : (ℝ × ℝ) × (Fin n → ℝ) => q.1.2)
          (g := fun q => q.2) (continuous_snd.comp continuous_fst) continuous_snd)
    have hG := continuous_piE_param isLaw1_noise1E
      (F := fun q : (ℝ × ℝ) × (Fin n → ℝ) => f (Fin.cons q.1.1 (Fin.cons q.1.2 q.2)))
      (B := fun q : ℝ × ℝ => C * (1 + |q.1|) ^ m * (1 + |q.2|) ^ m) (m := m)
      (hfc.comp hcons)
      ((continuous_const.mul
        ((continuous_const.add (continuous_abs.comp continuous_fst)).pow m)).mul
        ((continuous_const.add (continuous_abs.comp continuous_snd)).pow m))
      (fun _ => by positivity) fun q z => by
        have := hbd (Fin.cons q.1 (Fin.cons q.2 z))
        rw [prodPoly_cons, prodPoly_cons] at this; linarith
    have hMn : 0 ≤ noise1E (fun t => (1 + |t|) ^ m) :=
      noise1E_nonneg (polyGrowth1_pow (polyGrowth1_add (polyGrowth1_const 1) polyGrowth1_abs) m)
        (fun _ => by positivity)
    change noise1E (fun z₀ =>
      noise1E (fun z₁ => piE noise1E n (fun z => f (Fin.cons z₀ (Fin.cons z₁ z)))))
      = noise1E (fun z₁ =>
        piE noise1E n (fun z => noise1E (fun z₀ => f (Fin.cons z₀ (Fin.cons z₁ z)))))
    rw [law1Swap_noise1E_noise1E hG.1 (mul_nonneg (pow_nonneg hMn n) hC)
      (fun z₀ z₁ => by have := hG.2 (z₀, z₁); linarith)]
    congr 1; ext z₁
    have hslice : PolyGrowth (n + 1) (fun y : Fin (n + 1) → ℝ =>
        f (Fin.cons (y 0) (Fin.cons z₁ (fun j => y j.succ)))) := by
      have harg : Continuous (fun y : Fin (n + 1) → ℝ =>
          Fin.cons (α := fun _ => ℝ) (y 0) (Fin.cons (α := fun _ => ℝ) z₁ (fun j => y j.succ))) :=
        continuous_fin_cons (continuous_apply 0)
          (continuous_fin_cons continuous_const (continuous_pi fun j => continuous_apply j.succ))
      refine ⟨hfc.comp harg, C * (1 + |z₁|) ^ m, m, by positivity, fun y => ?_⟩
      have h1 := hbd (Fin.cons (y 0) (Fin.cons z₁ (fun j => y j.succ)))
      rw [prodPoly_cons, prodPoly_cons] at h1
      have hy : prodPoly m y = (1 + |y 0|) ^ m * prodPoly m (fun j : Fin n => y j.succ) := by
        unfold prodPoly; rw [Fin.prod_univ_succ]
      rw [hy]; linarith
    exact noiseE_cons_swap hslice

/-- Smooth ridge Gram matrix `G_ε(A) = A * Aᵀ + ε • 1` on `Fin m`. -/
def gramEps {m p : ℕ} (ε : ℝ) (A : Matrix (Fin m) (Fin p) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  A * Aᵀ + ε • (1 : Matrix (Fin m) (Fin m) ℝ)

lemma gramEps_symm {m p : ℕ} (ε : ℝ) (A : Matrix (Fin m) (Fin p) ℝ) :
    (gramEps ε A)ᵀ = gramEps ε A := by
  unfold gramEps
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_smul, Matrix.transpose_one]

lemma dot_gramEps_mulVec {m p : ℕ} (ε : ℝ) (A : Matrix (Fin m) (Fin p) ℝ) (v : Fin m → ℝ) :
    dot v ((gramEps ε A).mulVec v) = sqNorm (Aᵀ.mulVec v) + ε * sqNorm v := by
  unfold gramEps
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dot_add_right, dot_smul_right,
    ← sqNorm_eq_dot]
  congr 1
  change v ⬝ᵥ ((A * Aᵀ).mulVec v) = sqNorm (Aᵀ.mulVec v)
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, sqNorm_eq_dot]
  rfl

/-- Every symmetric strictly positive-definite matrix on `Fin m` has strictly positive determinant
    (elementary Schur-complement induction). -/
lemma posDef_det_pos : ∀ {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ),
    Gᵀ = G → (∀ v : Fin m → ℝ, v ≠ 0 → 0 < dot v (G.mulVec v)) → 0 < G.det
  | 0, G, _, _ => by simp
  | m + 1, G, hsymm, hpd => by
    let a : ℝ := G 0 0
    have ha : 0 < a := by
      have hne : (Pi.single 0 (1 : ℝ) : Fin (m + 1) → ℝ) ≠ 0 := by
        intro h; have := congrFun h 0; simp at this
      have h1 := hpd _ hne
      have heq : dot (Pi.single 0 (1 : ℝ) : Fin (m + 1) → ℝ) (G.mulVec (Pi.single 0 1)) = G 0 0 :=
        by
        unfold dot; simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (fun h =>
          absurd (Finset.mem_univ _) h)]
        rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (fun h =>
          absurd (Finset.mem_univ _) h)]
        simp
      linarith
    let b : Fin m → ℝ := fun i => G 0 i.succ
    have hsym : ∀ i : Fin m, G i.succ 0 = b i := fun i => by
      have := congrFun (congrFun hsymm 0) i.succ
      simpa [b, Matrix.transpose_apply] using this
    let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun r c =>
      Fin.cases (if c = 0 then 1 else 0)
        (fun i => Fin.cases (- b i / a) (fun j => if i = j then 1 else 0) c) r
    have hL_succ : ∀ (r : Fin (m + 1)) (j : Fin m), L r j.succ = if r = j.succ then 1 else 0 := by
      intro r j
      refine Fin.cases ?_ (fun i => ?_) r
      · simp [L, (Fin.succ_ne_zero j).symm]
      · simp [L]
    have hLdet : L.det = 1 := by
      rw [Matrix.det_apply]
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (m + 1)))]
      · simp only [map_one, one_smul, Equiv.Perm.coe_one, id_eq]
        refine Finset.prod_eq_one fun j _ => ?_
        refine Fin.cases ?_ (fun i => ?_) j
        · simp [L]
        · rw [hL_succ]; simp
      · intro σ _ hσ1
        have hex : ∃ j : Fin m, σ j.succ ≠ j.succ := by
          by_contra hall; push Not at hall
          apply hσ1; apply Equiv.ext; intro r
          refine Fin.cases ?_ (fun j => by simpa using hall j) r
          by_contra h0
          have h0' : σ 0 ≠ 0 := by simpa using h0
          obtain ⟨j, hj⟩ := Fin.eq_succ_of_ne_zero h0'
          have h1 : σ 0 = σ j.succ := by rw [hj, hall j]
          exact Fin.succ_ne_zero j (σ.injective h1).symm
        obtain ⟨j, hj⟩ := hex
        have hzero : ∏ k : Fin (m + 1), L (σ k) k = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j.succ) (by rw [hL_succ, ite_eq_right hj])
        rw [hzero, smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    let S : Matrix (Fin m) (Fin m) ℝ := fun i j => G i.succ j.succ - b i * b j / a
    have hLG_00 : (L * G) 0 0 = a := by
      simp only [Matrix.mul_apply]
      rw [Finset.sum_eq_single 0 (fun k _ hk => by simp [L, hk]) (fun h =>
        absurd (Finset.mem_univ _) h)]
      simp [L, a]
    have hLG_succ0 : ∀ i : Fin m, (L * G) i.succ 0 = 0 := by
      intro i
      simp only [Matrix.mul_apply, Fin.sum_univ_succ]
      have htail : ∑ j : Fin m, L i.succ j.succ * G j.succ 0 = G i.succ 0 := by
        rw [Finset.sum_eq_single i (fun j _ hji => by rw [hL_succ]; simp [hji.symm])
          (fun h => absurd (Finset.mem_univ _) h)]
        rw [hL_succ]; simp
      rw [htail, hsym i]
      have hL0 : L i.succ 0 = - b i / a := by simp [L]
      rw [hL0]
      change (- b i / a) * a + b i = 0
      field_simp [ha.ne']
      ring
    have hLG_sub : (L * G).submatrix (0 : Fin (m + 1)).succAbove Fin.succ = S := by
      ext i j
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.mul_apply, Fin.sum_univ_succ]
      have htail : ∑ k : Fin m, L i.succ k.succ * G k.succ j.succ = G i.succ j.succ := by
        rw [Finset.sum_eq_single i (fun k _ hki => by rw [hL_succ]; simp [hki.symm])
          (fun h => absurd (Finset.mem_univ _) h)]
        rw [hL_succ]; simp
      rw [htail]
      have hL0 : L i.succ 0 = - b i / a := by simp [L]
      rw [hL0]
      change (- b i / a) * b j + G i.succ j.succ = G i.succ j.succ - b i * b j / a
      ring
    have hdet_eq : G.det = a * S.det := by
      have h1 : (L * G).det = G.det := by rw [Matrix.det_mul, hLdet, one_mul]
      rw [← h1, Matrix.det_succ_column_zero]
      rw [Finset.sum_eq_single 0]
      · rw [hLG_00, hLG_sub]; simp
      · intro r _ hr
        obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hr
        simp [hLG_succ0 i]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hS_symm : Sᵀ = S := by
      ext i j
      have hGij : G j.succ i.succ = G i.succ j.succ := by
        have := congrFun (congrFun hsymm i.succ) j.succ; simpa [Matrix.transpose_apply] using this
      rw [Matrix.transpose_apply]; dsimp only [S]; rw [hGij]; ring
    have hS_pd : ∀ w : Fin m → ℝ, w ≠ 0 → 0 < dot w (S.mulVec w) := by
      intro w hw
      let t : ℝ := - dot b w / a
      let v : Fin (m + 1) → ℝ := Fin.cons t w
      have hv_ne : v ≠ 0 := by
        intro h0; apply hw; ext j
        have := congrFun h0 j.succ; simpa [v] using this
      have hpos := hpd v hv_ne
      have heq : dot v (G.mulVec v) = dot w (S.mulVec w) := by
        unfold dot;
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, v, Fin.cons_zero, Fin.cons_succ]
        have h0 : ∑ j : Fin m, G 0 j.succ * w j = dot b w := rfl
        have h1 : ∑ i : Fin m, w i * (G i.succ 0 * t + ∑ j : Fin m, G i.succ j.succ * w j)
            = t * dot b w + ∑ i : Fin m, ∑ j : Fin m, w i * G i.succ j.succ * w j := by
          have hlin : ∀ i : Fin m, w i * (G i.succ 0 * t + ∑ j : Fin m, G i.succ j.succ * w j)
              = t * (b i * w i) + ∑ j : Fin m, w i * G i.succ j.succ * w j := by
            intro i; rw [hsym i, mul_add, Finset.mul_sum]; congr 1
            · ring
            · refine Finset.sum_congr rfl fun j _ => by ring
          simp_rw [hlin, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
        have hSexp : ∑ i : Fin m, w i * ∑ j : Fin m, S i j * w j
            = (∑ i : Fin m, ∑ j : Fin m, w i * G i.succ j.succ * w j) - (dot b w) ^ 2 / a := by
          have hlin : ∀ i : Fin m, w i * ∑ j : Fin m, S i j * w j
              = (∑ j : Fin m, w i * G i.succ j.succ * w j) - (b i * w i) * (dot b w / a) := by
            intro i; rw [Finset.mul_sum]
            have hsub : ∀ j : Fin m,
              w i * (S i j * w j) = w i * G i.succ j.succ * w j - (b i * w i / a) * (b j * w j) :=
              by
              intro j; dsimp [S]; ring
            simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.mul_sum]
            change _ - (b i * w i / a) * dot b w = _ - b i * w i * (dot b w / a)
            ring
          simp_rw [hlin, Finset.sum_sub_distrib, ← Finset.sum_mul]
          change _ - dot b w * (dot b w / a) = _ - (dot b w) ^ 2 / a
          ring
        rw [h0, h1, hSexp]
        change t * (a * t + dot b w) + (t * dot b w + _) = _ - (dot b w) ^ 2 / a
        dsimp [t]; field_simp [ha.ne']; ring
      linarith
    rw [hdet_eq]
    exact mul_pos ha (posDef_det_pos S hS_symm hS_pd)

lemma gramEps_det_ne_zero {m p : ℕ} {ε : ℝ} (hε : 0 < ε) (A : Matrix (Fin m) (Fin p) ℝ) :
    (gramEps ε A).det ≠ 0 := by
  refine (posDef_det_pos (gramEps ε A) (gramEps_symm ε A) fun v hv => ?_).ne'
  rw [dot_gramEps_mulVec]
  have hsq_pos : 0 < sqNorm v :=
    lt_of_le_of_ne (sqNorm_nonneg v) (fun h => hv ((sqNorm_eq_zero_iff v).mp h.symm))
  have hAt : 0 ≤ sqNorm (Aᵀ.mulVec v) := sqNorm_nonneg _
  nlinarith

lemma gramEps_mul_inv {m p : ℕ} {ε : ℝ} (hε : 0 < ε) (A : Matrix (Fin m) (Fin p) ℝ) :
    gramEps ε A * (gramEps ε A)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (gramEps_det_ne_zero hε A))

lemma gramEps_inv_mul {m p : ℕ} {ε : ℝ} (hε : 0 < ε) (A : Matrix (Fin m) (Fin p) ℝ) :
    (gramEps ε A)⁻¹ * gramEps ε A = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (gramEps_det_ne_zero hε A))

lemma gramEps_inv_symm {m p : ℕ} {ε : ℝ} (hε : 0 < ε) (A : Matrix (Fin m) (Fin p) ℝ) :
    ((gramEps ε A)⁻¹)ᵀ = (gramEps ε A)⁻¹ := by
  have h1 : (gramEps ε A) * ((gramEps ε A)⁻¹)ᵀ = 1 := by
    have h := congrArg Matrix.transpose (gramEps_inv_mul hε A)
    rw [Matrix.transpose_mul, gramEps_symm, Matrix.transpose_one] at h
    exact h
  calc
    ((gramEps ε A)⁻¹)ᵀ = 1 * ((gramEps ε A)⁻¹)ᵀ := (Matrix.one_mul _).symm
    _ = ((gramEps ε A)⁻¹ * gramEps ε A) * ((gramEps ε A)⁻¹)ᵀ := by rw [gramEps_inv_mul hε A]
    _ = (gramEps ε A)⁻¹ * (gramEps ε A * ((gramEps ε A)⁻¹)ᵀ) := Matrix.mul_assoc _ _ _
    _ = (gramEps ε A)⁻¹ * 1 := by rw [h1]
    _ = (gramEps ε A)⁻¹ := Matrix.mul_one _

/-- Continuity of `A ↦ (gramEps ε A)⁻¹` via `Matrix.inv_def = det⁻¹ • adjugate`. -/
lemma continuous_gramEps_inv {m p : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun A : Fin m → Fin p → ℝ => fun i j : Fin m => (gramEps ε A)⁻¹ i j) := by
  have hM_cont : Continuous (fun A : Fin m → Fin p → ℝ => fun i j : Fin m => gramEps ε A i j) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    change Continuous (fun A : Fin m → Fin p → ℝ =>
      (∑ l : Fin p, A i l * A j l) + ε * (if i = j then 1 else 0))
    refine Continuous.add (continuous_finsetSum _ fun l _ => ?_) continuous_const
    exact (continuous_apply_apply i l).mul (continuous_apply_apply j l)
  have hdet_cont : ∀ (M : (Fin m → Fin p → ℝ) → (Fin m → Fin m → ℝ)),
      Continuous M → Continuous (fun A => Matrix.det (M A)) := by
    intro M hMc
    have heq : (fun A => Matrix.det (M A)) =
        fun A => ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin m,
          M A (σ i) i := by
      ext A
      change Matrix.det (Matrix.of (M A)) = _
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by rw [Units.smul_def, zsmul_eq_mul]; rfl
    rw [heq]
    refine continuous_finsetSum _ fun σ _ =>
      continuous_const.mul (continuous_finsetProd _ fun i _ => ?_)
    exact (continuous_apply i).comp ((continuous_apply (σ i)).comp hMc)
  have hadj_cont :
    Continuous (fun A : Fin m → Fin p → ℝ => fun i j : Fin m => (gramEps ε A).adjugate i j) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have heq : (fun A : Fin m → Fin p → ℝ => (gramEps ε A).adjugate i j)
        = fun A => Matrix.det (fun r c : Fin m => (gramEps ε A).updateRow j (Pi.single i 1) r c) :=
          by
      ext A; exact Matrix.adjugate_apply (gramEps ε A) i j
    rw [heq]
    refine hdet_cont (fun A r c => (gramEps ε A).updateRow j (Pi.single i 1) r c)
      (continuous_pi fun r => continuous_pi fun c => ?_)
    by_cases hrj : r = j
    · subst hrj; simpa [Matrix.updateRow_self] using continuous_const
    · exact ((continuous_apply_apply r c).comp hM_cont).congr fun A => by
        simp [Matrix.updateRow_ne hrj]
  have hinv_eq : (fun A : Fin m → Fin p → ℝ => fun i j : Fin m => (gramEps ε A)⁻¹ i j)
      = fun A =>
        (Matrix.det (fun i j : Fin m => gramEps ε A i j))⁻¹ • (fun i j : Fin m =>
        (gramEps ε A).adjugate i j) := by
    ext A i j
    rw [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
  rw [hinv_eq]
  exact ((hdet_cont _ hM_cont).inv₀ (fun A => gramEps_det_ne_zero hε A)).smul hadj_cont

/-- Operator-norm bound `‖(gramEps ε A)⁻¹ v‖₂² ≤ ε⁻² ‖v‖₂²` and quadratic identity for `d_ε = Aᵀ
(gramEps ε A)⁻¹ v`. -/
lemma gramEps_inv_bounds {m p : ℕ} {ε : ℝ} (hε : 0 < ε) (A : Matrix (Fin m) (Fin p) ℝ) (v : Fin m →
  ℝ) :
    let u := (gramEps ε A)⁻¹.mulVec v
    let d := Aᵀ.mulVec u
    sqNorm d + ε * sqNorm u = dot v u ∧
      sqNorm u ≤ ε⁻¹ ^ 2 * sqNorm v ∧
      sqNorm d ≤ ε⁻¹ * sqNorm v ∧
      v - A.mulVec d = ε • u := by
  intro u d
  have hGu : (gramEps ε A).mulVec u = v := by
    dsimp [u]; rw [Matrix.mulVec_mulVec, gramEps_mul_inv hε A, Matrix.one_mulVec]
  have hquad : sqNorm d + ε * sqNorm u = dot v u := by
    have h1 := dot_gramEps_mulVec ε A u
    rw [hGu, dot_comm] at h1
    exact h1.symm
  have hu_le : sqNorm u ≤ ε⁻¹ ^ 2 * sqNorm v := by
    have h1 : ε * sqNorm u ≤ dot v u := by linarith [sqNorm_nonneg d]
    have hcs : dot v u ≤ Real.sqrt (sqNorm v) * Real.sqrt (sqNorm u) :=
      le_trans (le_abs_self _) (abs_dot_le_sqrt_mul_sqrt v u)
    have h2 : ε * sqNorm u ≤ Real.sqrt (sqNorm v) * Real.sqrt (sqNorm u) := le_trans h1 hcs
    have hrt : ε * Real.sqrt (sqNorm u) ≤ Real.sqrt (sqNorm v) := by
      by_cases hu0 : sqNorm u = 0
      · rw [hu0, Real.sqrt_zero, mul_zero]; exact Real.sqrt_nonneg _
      · have hpos : 0 < Real.sqrt (sqNorm u) :=
          Real.sqrt_pos.mpr (lt_of_le_of_ne (sqNorm_nonneg u) (Ne.symm hu0))
        have hsq : sqNorm u = Real.sqrt (sqNorm u) * Real.sqrt (sqNorm u) :=
          (Real.mul_self_sqrt (sqNorm_nonneg u)).symm
        nlinarith
    have hsq2 : (ε * Real.sqrt (sqNorm u)) ^ 2 ≤ (Real.sqrt (sqNorm v)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (le_of_lt hε) (Real.sqrt_nonneg _)) hrt 2
    rw [mul_pow, Real.sq_sqrt (sqNorm_nonneg u), Real.sq_sqrt (sqNorm_nonneg v)] at hsq2
    have : ε⁻¹ ^ 2 * (ε ^ 2 * sqNorm u) ≤ ε⁻¹ ^ 2 * sqNorm v :=
      mul_le_mul_of_nonneg_left hsq2 (sq_nonneg _)
    have hcancel : ε⁻¹ ^ 2 * (ε ^ 2 * sqNorm u) = sqNorm u := by field_simp [hε.ne']
    linarith
  have hd_le : sqNorm d ≤ ε⁻¹ * sqNorm v := by
    have h1 : sqNorm d ≤ dot v u := by linarith [mul_nonneg (le_of_lt hε) (sqNorm_nonneg u)]
    have hcs : dot v u ≤ Real.sqrt (sqNorm v) * Real.sqrt (sqNorm u) :=
      le_trans (le_abs_self _) (abs_dot_le_sqrt_mul_sqrt v u)
    have hrt : Real.sqrt (sqNorm u) ≤ ε⁻¹ * Real.sqrt (sqNorm v) := by
      have h := Real.sqrt_le_sqrt hu_le
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr (le_of_lt hε))] at h
      exact h
    have hmul : Real.sqrt (sqNorm v) * Real.sqrt (sqNorm u) ≤ ε⁻¹ * sqNorm v := by
      calc
        Real.sqrt (sqNorm v) * Real.sqrt (sqNorm u)
            ≤ Real.sqrt (sqNorm v) * (ε⁻¹ * Real.sqrt (sqNorm v)) :=
              mul_le_mul_of_nonneg_left hrt (Real.sqrt_nonneg _)
        _ = ε⁻¹ * (Real.sqrt (sqNorm v) * Real.sqrt (sqNorm v)) := by ring
        _ = ε⁻¹ * sqNorm v := by rw [Real.mul_self_sqrt (sqNorm_nonneg v)]
    linarith
  have hres : v - A.mulVec d = ε • u := by
    have h := hGu
    unfold gramEps at h
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at h
    change A.mulVec d + ε • u = v at h
    ext i; have hi :=
      congrFun h i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢;
      linarith
  exact ⟨hquad, hu_le, hd_le, hres⟩


end SolveAll.SubaggingOptimalSubsampleSize
end

end

end Papers.subagging_optimal_k
