module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Unconditional Impossibility of Consistent and Everywhere-Nontrivial
Goodness-of-Fit Testing for the Hüsler–Reiss Domain of Attraction",
Hexagon 2612.00918v1 (1 December 2026), https://hexagonmath.org/2612.00918v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/hr-gof-lean/tree/db7115ccf2bdbad16c307770f93df95fb476e4e5
-/

public import Papers.hr_gof.Part06

/-!
# Unconditional Impossibility of Consistent and Everywhere-Nontrivial Goodness-of-Fit Testing for
the Hüsler–Reiss Domain of Attraction (Part 7)

Part 7 of 13 of the Lean 4 formalization of Hexagon `2612.00918v1`.
-/

namespace Papers.hr_gof

@[expose] public section

open Filter Topology Matrix Set
open scoped ENNReal NNReal BigOperators Function
namespace SolveAll.HuslerReissDomainGoodnessOfFit
section HuslerReissDefinitions
open SubProbMeasure

/-- Taking the first `N₁` coordinates of `stdNormalPi N₂` (`N₁ ≤ N₂`) gives `stdNormalPi N₁`. -/
lemma stdNormalPi_take {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    SubProbEq ((stdNormalPi N₂).map (fun (z : Fin N₂ → ℝ) (i : Fin N₁) => z ⟨i.val, by omega⟩)
      (measurable_pi_iff.mpr fun i => measurable_pi_apply (⟨i.val, by omega⟩ : Fin N₂)))
      (stdNormalPi N₁) := by
  refine SubProbMeasure.ext_of_pi_fin fun s hs => ?_
  change (stdNormalPi N₂).prob ((fun z (i : Fin N₁) =>
    z ⟨i.val, by omega⟩) ⁻¹' {v | ∀ i, v i ∈ s i}) =
    (stdNormalPi N₁).prob {v | ∀ i, v i ∈ s i}
  let t : Fin N₂ → Set ℝ := fun k => if h : k.val < N₁ then s ⟨k.val, h⟩ else Set.univ
  have ht_m : ∀ k, MeasurableSet (t k) := fun k => by
    unfold t; split_ifs with h
    · exact hs ⟨k.val, h⟩
    · exact MeasurableSet.univ
  have hpre :
    (fun z : Fin N₂ → ℝ => fun i : Fin N₁ => z ⟨i.val, by omega⟩) ⁻¹' {v | ∀ i, v i ∈ s i} =
      {z | ∀ k, z k ∈ t k} := by
    ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, t]
    constructor
    · intro h k; split_ifs with hk
      · exact h ⟨k.val, hk⟩
      · trivial
    · intro h i
      have hi := h ⟨i.val, by omega⟩
      simpa [i.isLt] using hi
  rw [hpre, stdNormalPi, stdNormalPi, iidSubProb_box stdNormal ht_m, iidSubProb_box stdNormal hs]
  -- Product over Fin N₂ splits into Fin N₁ and factors of stdNormal.prob Set.univ = 1!
  let S₁ : Finset (Fin N₂) := Finset.univ.filter (fun k : Fin N₂ => k.val < N₁)
  have hprod_sub : ∏ k : Fin N₂, stdNormal.prob (t k) = ∏ k ∈ S₁, stdNormal.prob (t k) := by
    symm
    refine Finset.prod_subset (Finset.subset_univ S₁) fun k _ hk => ?_
    have hnot : ¬ k.val < N₁ := by simpa [S₁] using hk
    simp [t, hnot, stdNormal_univ]
  rw [hprod_sub]
  refine Finset.prod_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro i _
    exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩
  · intro k hk
    have hlt : k.val < N₁ := (Finset.mem_filter.mp hk).2
    simp [t, hlt]

/-- Covariance uniqueness of `centeredGaussian`: for ANY `N ≥ n` and ANY `B : Matrix (Fin n) (Fin
N) ℝ`
with `B * Bᵀ = C`, the pushforward `(stdNormalPi N).map (B *ᵥ ·)` equals `centeredGaussian C hC`! -/
theorem centeredGaussian_eq_of_mul_transpose_eq {n N : ℕ} (hN : n ≤ N)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsRealPosSemidef C)
    (B : Matrix (Fin n) (Fin N) ℝ) (hB : B * Bᵀ = C) :
    SubProbEq ((stdNormalPi N).map (fun z => B *ᵥ z) (measurable_mulVec B))
      (centeredGaussian C hC) := by
  let A := Classical.choose (exists_mul_transpose_eq_of_posSemidef hC)
  have hA : A * Aᵀ = C := Classical.choose_spec (exists_mul_transpose_eq_of_posSemidef hC)
  -- Zero-pad A : n × n to Apad : n × N
  let Apad : Matrix (Fin n) (Fin N) ℝ :=
    fun i k => if h : k.val < n then A i ⟨k.val, h⟩ else 0
  have hApad_gram : Apad * Apadᵀ = B * Bᵀ := by
    rw [hB, ← hA]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    let S₁ : Finset (Fin N) := Finset.univ.filter (fun k : Fin N => k.val < n)
    have hsum_sub : ∑ k : Fin N, Apad i k * Apad j k = ∑ k ∈ S₁, Apad i k * Apad j k := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S₁) fun k _ hk => ?_
      have hnot : ¬ k.val < n := by simpa [S₁] using hk
      simp [Apad, hnot]
    rw [hsum_sub]
    refine Finset.sum_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro k _;
        exact ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩
    · intro k hk
      have hlt : k.val < n := (Finset.mem_filter.mp hk).2
      simp [Apad, hlt]
  obtain ⟨Q, hQ_tr, _, hQ_eq⟩ := exists_orthogonal_mul_eq Apad B hApad_gram
  -- Step 1: (stdNormalPi N).map (B *ᵥ ·) = (stdNormalPi N).map (Apad *ᵥ ·) via Q ∈ O(N)
  have hstep1 : SubProbEq ((stdNormalPi N).map (fun z => B *ᵥ z) (measurable_mulVec B))
      ((stdNormalPi N).map (fun z => Apad *ᵥ z) (measurable_mulVec Apad)) := by
    have hQ_inv := stdNormalPi_orthogonal Q hQ_tr
    have h1 := hQ_inv.symm.map (measurable_mulVec B)
    have h2 : SubProbEq (((stdNormalPi N).map (fun z => Q *ᵥ z) (measurable_mulVec Q)).map
        (fun z => B *ᵥ z) (measurable_mulVec B))
        ((stdNormalPi N).map (fun z => Apad *ᵥ z) (measurable_mulVec Apad)) := by
      refine (map_comp _ _ _).trans (map_congr _ _ _ fun z => ?_)
      simp only [Function.comp_apply, Matrix.mulVec_mulVec, ← hQ_eq]
    exact h1.trans h2
  -- Step 2: (stdNormalPi N).map (Apad *ᵥ ·) = (stdNormalPi n).map (A *ᵥ ·) via stdNormalPi_take
  have hstep2 : SubProbEq ((stdNormalPi N).map (fun z => Apad *ᵥ z) (measurable_mulVec Apad))
      (centeredGaussian C hC) := by
    let take_n : (Fin N → ℝ) → (Fin n → ℝ) := fun z i => z ⟨i.val, by omega⟩
    have htake_m : Measurable take_n :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply (⟨i.val, by omega⟩ : Fin N)
    have hApad_eq : ∀ z : Fin N → ℝ, Apad *ᵥ z = ((fun w => A *ᵥ w) ∘ take_n) z := fun z => by
      ext i
      simp only [Function.comp_apply, Matrix.mulVec, dotProduct, take_n]
      let S₁ : Finset (Fin N) := Finset.univ.filter (fun k : Fin N => k.val < n)
      have hsum_sub : ∑ k : Fin N, Apad i k * z k = ∑ k ∈ S₁, Apad i k * z k := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S₁) fun k _ hk => ?_
        have hnot : ¬ k.val < n := by simpa [S₁] using hk
        simp [Apad, hnot]
      rw [hsum_sub]
      refine Finset.sum_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro k _;
          exact ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩
      · intro k hk
        have hlt : k.val < n := (Finset.mem_filter.mp hk).2
        simp [Apad, hlt]
    have h1 :=
      map_congr (stdNormalPi N) (measurable_mulVec Apad) ((measurable_mulVec A).comp htake_m)
      hApad_eq
    have h2 := (map_comp (stdNormalPi N) htake_m (measurable_mulVec A)).symm
    have h3 := (stdNormalPi_take hN).map (measurable_mulVec A)
    exact h1.trans (h2.trans h3)
  exact hstep1.trans hstep2

/-- Exact 1D coordinate marginal of `centeredGaussian C hC`: coordinate `i` has law
`stdNormal.map (√(C i i) * ·)`. -/
lemma centeredGaussian_coord_marginal {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsRealPosSemidef C) (i : Fin n) :
    SubProbEq ((centeredGaussian C hC).map (fun v => v i) (measurable_pi_apply i))
      (stdNormal.map (fun z => Real.sqrt (C i i) * z)
        (measurable_const_mul_real _ measurable_id)) := by
  have hCii : 0 ≤ C i i := by
    have h := hC.2 (Pi.single i 1)
    simpa [dotProduct, Matrix.mulVec_single, Pi.single_apply] using h
  let A := Classical.choose (exists_mul_transpose_eq_of_posSemidef hC)
  have hA : A * Aᵀ = C := Classical.choose_spec (exists_mul_transpose_eq_of_posSemidef hC)
  let rowA : Matrix (Fin 1) (Fin n) ℝ := fun _ j => A i j
  let C₁ : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => C i i
  have hC₁ : IsRealPosSemidef C₁ := by
    constructor
    · ext a b; rfl
    · intro w
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, C₁]
      have : w 0 * (C i i * w 0) = C i i * (w 0) ^ 2 := by ring
      rw [this]; exact mul_nonneg hCii (sq_nonneg _)
  have hrow_gram : rowA * rowAᵀ = C₁ := by
    ext a b
    rw [Matrix.mul_apply]; simp_rw [Matrix.transpose_apply]; dsimp only [rowA, C₁]
    have h := congrFun (congrFun hA i) i
    rw [Matrix.mul_apply] at h; simp_rw [Matrix.transpose_apply] at h
    exact h
  have h1n : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (fun hn => by subst hn; exact i.elim0)
  have heq1 := centeredGaussian_eq_of_mul_transpose_eq h1n hC₁ rowA hrow_gram
  let scM : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => Real.sqrt (C i i)
  have hsc_gram : scM * scMᵀ = C₁ := by
    ext a b
    rw [Matrix.mul_apply]; simp_rw [Matrix.transpose_apply]
    simp [scM, C₁, ← sq, Real.sq_sqrt hCii]
  have heq2 := centeredGaussian_eq_of_mul_transpose_eq le_rfl hC₁ scM hsc_gram
  have heq12 := heq1.trans heq2.symm
  -- Push both sides forward by evaluation at 0 : Fin 1!
  have heval := heq12.map (measurable_pi_apply (0 : Fin 1))
  have hL : SubProbEq ((centeredGaussian C hC).map (fun v => v i) (measurable_pi_apply i))
      (((stdNormalPi n).map (fun z => rowA *ᵥ z) (measurable_mulVec rowA)).map
        (fun w => w 0) (measurable_pi_apply 0)) := by
    change SubProbEq (((stdNormalPi n).map (fun z => A *ᵥ z) (measurable_mulVec A)).map
        (fun v => v i) (measurable_pi_apply i)) _
    refine (map_comp (stdNormalPi n) (measurable_mulVec A) (measurable_pi_apply i)).trans ?_
    refine (map_congr (stdNormalPi n) ((measurable_pi_apply i).comp (measurable_mulVec A))
        ((measurable_pi_apply 0).comp (measurable_mulVec rowA)) fun z => ?_).trans
      (map_comp (stdNormalPi n) (measurable_mulVec rowA) (measurable_pi_apply 0)).symm
    simp [Function.comp_apply, Matrix.mulVec, dotProduct, rowA]
  have hR : SubProbEq (((stdNormalPi 1).map (fun z => scM *ᵥ z) (measurable_mulVec scM)).map
        (fun w => w 0) (measurable_pi_apply 0))
      (stdNormal.map (fun z => Real.sqrt (C i i) * z)
        (measurable_const_mul_real _ measurable_id)) := by
    refine (map_comp _ _ _).trans ?_
    have hstep : ∀ z : Fin 1 → ℝ, ((fun w : Fin 1 → ℝ => w 0) ∘ (fun z => scM *ᵥ z)) z =
        ((fun x => Real.sqrt (C i i) * x) ∘ (fun z : Fin 1 → ℝ => z 0)) z := fun z => by
      simp [Function.comp_apply, Matrix.mulVec, dotProduct, scM]
    refine (map_congr (stdNormalPi 1) ((measurable_pi_apply 0).comp (measurable_mulVec scM))
      ((measurable_const_mul_real _ measurable_id).comp (measurable_pi_apply 0)) hstep).trans ?_
    refine (map_comp (stdNormalPi 1) (measurable_pi_apply 0)
      (measurable_const_mul_real _ measurable_id)).symm.trans ?_
    have htake1 :
      SubProbEq ((stdNormalPi 1).map (fun z : Fin 1 → ℝ =>
      z 0) (measurable_pi_apply 0)) stdNormal := by
      refine SubProbMeasure.ext_of_Iic ?_ fun c => ?_
      · exact (stdNormalPi_univ 1).trans stdNormal_univ.symm
      · change (stdNormalPi 1).prob {z : Fin 1 → ℝ | z 0 ∈ Set.Iic c} = stdNormal.prob (Set.Iic c)
        have hbox : {z : Fin 1 → ℝ | z 0 ∈ Set.Iic c} =
          {z : Fin 1 → ℝ | ∀ k : Fin 1, z k ∈ Set.Iic c} := by
          ext z; simp [Fin.forall_fin_one]
        rw [hbox, stdNormalPi, iidSubProb_box stdNormal (fun _ => measurableSet_Iic_real c)]
        simp
    exact htake1.map (measurable_const_mul_real _ measurable_id)
  exact hL.trans (heval.trans hR)

lemma centeredGaussian_coord_prob_Iic {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsRealPosSemidef C) (i : Fin n) (c : ℝ) :
    (centeredGaussian C hC).prob {v | v i ≤ c} =
      (stdNormal.map (fun z => Real.sqrt (C i i) * z)
        (measurable_const_mul_real _ measurable_id)).prob (Set.Iic c) :=
  centeredGaussian_coord_marginal hC i (Set.Iic c) (measurableSet_Iic_real c)

lemma centeredGaussian_coord_prob_Ioc_le {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsRealPosSemidef C) (i : Fin n) {a b : ℝ} (_hab : a ≤ b) :
    (centeredGaussian C hC).prob {v | a < v i ∧ v i ≤ b} =
      (stdNormal.map (fun z => Real.sqrt (C i i) * z)
        (measurable_const_mul_real _ measurable_id)).prob (Set.Ioc a b) :=
  centeredGaussian_coord_marginal hC i (Set.Ioc a b) (measurableSet_Ioc_real a b)

/-- Standard isotropic variogram matrix `Γ₀` (`Γ₀ a b = 2` for `a ≠ b`, `0` on diagonal). -/
def isoVariogram (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  fun a b => if a = b then 0 else 2

lemma isoVariogram_strict (d : ℕ) : IsStrictVariogramMatrix (isoVariogram d) := by
  refine ⟨?_, ?_, ?_⟩
  · ext a b; simp [isoVariogram, eq_comm]
  · intro a; simp [isoVariogram]
  · intro v hv hne
    have hcalc : dotProduct v (isoVariogram d *ᵥ v) = -2 * ∑ a : Fin d, (v a) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, isoVariogram]
      have hrow : ∀ a : Fin d, ∑ b : Fin d, (if a = b then (0 : ℝ) else 2) * v b = -2 * v a :=
        fun a => by
        have h1 : ∀ b : Fin d, (if a = b then (0 : ℝ) else 2) * v b =
            2 * v b - if b = a then 2 * v a else 0 := fun b => by
          by_cases h : b = a
          · subst h; simp
          · have h' : a ≠ b := Ne.symm h; simp [h, h']
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
        simp [hv]
      simp_rw [hrow]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hcalc]
    have hex : ∃ a : Fin d, v a ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨a₀, ha₀⟩ := hex
    have hsum_pos : 0 < ∑ a : Fin d, (v a) ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_ne_zero ha₀)
        (Finset.single_le_sum (f :=
          fun a : Fin d => (v a) ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ a₀))
    linarith

/-- Exact realization of the isotropic Hüsler–Reiss covariance `hrCovMatrix (isoVariogram d) m`:
the law of `i ↦ Z (deleteIdx m i) - Z m` under `stdNormalPi d` equals
`centeredGaussian (hrCovMatrix (isoVariogram d) m)`. -/
lemma isoVariogram_hrCov_realization {d : ℕ} (m : Fin d) :
    SubProbEq ((stdNormalPi d).map (fun z (i : Fin (d - 1)) => z (deleteIdx m i) - z m)
      (measurable_pi_iff.mpr fun i =>
        measurable_sub_real (measurable_pi_apply (deleteIdx m i)) (measurable_pi_apply m)))
      (centeredGaussian (hrCovMatrix (isoVariogram d) m)
        (hrCovMatrix_posSemidef (isoVariogram_strict d).toVariogram m)) := by
  let B : Matrix (Fin (d - 1)) (Fin d) ℝ :=
    fun i k => (if k = deleteIdx m i then 1 else 0) - (if k = m then 1 else 0)
  have hB_mv : ∀ z : Fin d → ℝ, B *ᵥ z = fun i => z (deleteIdx m i) - z m := fun z => by
    ext i
    simp only [Matrix.mulVec, dotProduct, B]
    simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
    simp
  have hB_gram : B * Bᵀ = hrCovMatrix (isoVariogram d) m := by
    ext i j
    rw [Matrix.mul_apply]; simp_rw [Matrix.transpose_apply]
    simp only [B, hrCovMatrix, isoVariogram]
    have hterm : ∀ k : Fin d,
        ((if k = deleteIdx m i then (1 : ℝ) else 0) - (if k = m then 1 else 0)) *
        ((if k = deleteIdx m j then 1 else 0) - (if k = m then 1 else 0)) =
        (if k = deleteIdx m i then (if k = deleteIdx m j then (1 : ℝ) else 0) else 0) -
        (if k = deleteIdx m i then (if k = m then 1 else 0) else 0) -
        (if k = m then (if k = deleteIdx m j then 1 else 0) else 0) +
        (if k = m then 1 else 0) := fun k => by
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, deleteIdx_ne m i, (deleteIdx_ne m j).symm]
    by_cases hij : i = j
    · subst hij; simp [deleteIdx_ne m i]; norm_num
    · have hne : deleteIdx m i ≠ deleteIdx m j := fun h => hij (deleteIdx_injective m h)
      simp [hne, deleteIdx_ne m j]
  have hdm : d - 1 ≤ d := Nat.sub_le d 1
  exact (map_congr (stdNormalPi d) _ (measurable_mulVec B) (fun z => (hB_mv z).symm)).trans
    (centeredGaussian_eq_of_mul_transpose_eq hdm _ B hB_gram)

/-! #### 4.3 Authoritative Hüsler–Reiss Exponent, CDF, Margins & Domain-of-Attraction Definitions -/

/-- Centered multivariate Gaussian CDF `Φ_n(u; C) = P(W ≤ u)` for `W ~ N(0, C)`. -/
noncomputable def gaussianCDF {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (hC : IsRealPosSemidef C) (u : Fin n → ℝ) : ℝ :=
  (centeredGaussian C hC).prob {v : Fin n → ℝ | ∀ i : Fin n, v i ≤ u i}

/-- Exact `d`-variate Hüsler–Reiss exponent function `V_Γ(z)` for `z ∈ (0, ∞)^d`. -/
noncomputable def huslerReissExponent {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ)
    (hΓ : IsVariogramMatrix Γ) (z : Fin d → ℝ) : ℝ :=
  ∑ m : Fin d, (1 / z m) *
    gaussianCDF (hrCovMatrix Γ m) (hrCovMatrix_posSemidef hΓ m)
      (fun i => rlog (z (deleteIdx m i) / z m) + Γ (deleteIdx m i) m / 2)

/-- Exact `d`-variate Hüsler–Reiss max-stable CDF `G_Γ(z) = exp(-V_Γ(z))` on `(0, ∞)^d`
and `0` outside `(0, ∞)^d`. -/
noncomputable def huslerReissCDF {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ)
    (hΓ : IsVariogramMatrix Γ) (z : Fin d → ℝ) : ℝ :=
  by classical exact if ∀ m : Fin d, 0 < z m then rexp (-(huslerReissExponent Γ hΓ z)) else 0

/-- Univariate marginal CDF `F_j(t) = P(X_j ≤ t)`. -/
noncomputable def marginalCDF {d : ℕ} (P : SubProbMeasure (Fin d → ℝ)) (j : Fin d) (t : ℝ) : ℝ :=
  P.prob {x : Fin d → ℝ | x j ≤ t}

/-- A probability measure on `ℝ^d` with continuous univariate marginal CDFs `F_1, ..., F_d`. -/
def HasContinuousMargins {d : ℕ} (P : SubProbMeasure (Fin d → ℝ)) : Prop :=
  P.prob Set.univ = 1 ∧ ∀ j : Fin d, Continuous (marginalCDF P j)

/-- Marginal Pareto standardization `U_j = 1 / (1 - F_j(X_j))` (with Lean convention `1 / 0 = 0`
on the probability-0 upper endpoint `{F_j = 1}`). -/
noncomputable def standardizedVec {d : ℕ} (P : SubProbMeasure (Fin d → ℝ)) (x : Fin d → ℝ) :
  Fin d → ℝ :=
  fun j => 1 / (1 - marginalCDF P j (x j))

lemma measurable_inv_real {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ} (hf : Measurable f) :
    Measurable (fun ω => 1 / f ω) := by
  rw [measurable_real_iff]
  intro c
  -- {ω | c < 1 / f ω} splits cleanly by sign of c!
  by_cases hc : 0 < c
  · have heq : {ω | c < 1 / f ω} = {ω | 0 < f ω} ∩ {ω | f ω < 1 / c} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · intro h
        have hpos : 0 < f ω := by
          by_contra hle; push Not at hle
          rcases lt_or_eq_of_le hle with hneg | h0
          · have : 1 / f ω < 0 := div_neg_of_pos_of_neg one_pos hneg; linarith
          · rw [h0, div_zero] at h; linarith
        refine ⟨hpos, ?_⟩
        rw [lt_div_iff₀ hc, mul_comm]
        exact (lt_div_iff₀ hpos).mp h
      · rintro ⟨hpos, hlt⟩
        rw [lt_div_iff₀ hpos, mul_comm]
        exact (lt_div_iff₀ hc).mp hlt
    rw [heq]
    exact (measurable_real_iff.mp hf 0).inter (hf (measurableSet_Iio_real (1 / c)))
  · push Not at hc
    by_cases hc0 : c = 0
    · subst hc0
      have heq : {ω | (0 : ℝ) < 1 / f ω} = {ω | 0 < f ω} := by
        ext ω; simp only [Set.mem_ofPred_eq, one_div, inv_pos]
      rw [heq]; exact measurable_real_iff.mp hf 0
    · have hc_neg : c < 0 := lt_of_le_of_ne hc hc0
      have heq : {ω | c < 1 / f ω} = {ω | 0 ≤ f ω} ∪ {ω | f ω < 1 / c} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union]
        constructor
        · intro h
          by_cases hf0 : 0 ≤ f ω
          · exact Or.inl hf0
          · right
            have hf_neg : f ω < 0 := lt_of_not_ge hf0
            -- c < 1 / f ω with c < 0 and f ω < 0 ⇔ f ω < 1 / c
            have hmul : 1 < c * f ω := by
              have h1 := mul_lt_mul_of_neg_right h hf_neg
              rwa [div_mul_cancel₀ _ hf_neg.ne] at h1
            rw [lt_div_iff_of_neg hc_neg, mul_comm]
            exact hmul
        · rintro (hf0 | hlt)
          · rcases lt_or_eq_of_le hf0 with hpos | h0
            · exact lt_trans hc_neg (div_pos one_pos hpos)
            · rw [← h0, div_zero]; exact hc_neg
          · have h1c_neg : 1 / c < 0 := div_neg_of_pos_of_neg one_pos hc_neg
            have hf_neg : f ω < 0 := lt_trans hlt h1c_neg
            have hmul : 1 < f ω * c := (lt_div_iff_of_neg hc_neg).mp hlt
            rw [lt_div_iff_of_neg hf_neg]; linarith
      rw [heq]
      exact (hf (measurableSet_Ici_real 0)).union (hf (measurableSet_Iio_real (1 / c)))

lemma measurable_standardizedVec {d : ℕ} {P : SubProbMeasure (Fin d → ℝ)}
    (hP : HasContinuousMargins P) : Measurable (standardizedVec P) := by
  rw [measurable_pi_iff]
  intro j
  unfold standardizedVec
  exact measurable_inv_real
    (measurable_sub_real measurable_const
      ((measurable_of_continuous_real (hP.2 j)).comp (measurable_pi_apply j)))

/-- Exact affine max-domain of attraction `P ∈ D(G)`: there exist normalizing sequences
`a n j > 0`, `b n j ∈ ℝ` such that for every continuity point `x ∈ ℝ^d` of `G`,
`Pr(max_{1 ≤ i ≤ n} (X_{i,j} - b_{n,j}) / a_{n,j} ≤ x_j, ∀ j) → G(x)`. -/
def InAffineMDA {d : ℕ} (P : SubProbMeasure (Fin d → ℝ)) (G : (Fin d → ℝ) → ℝ) : Prop :=
  ∃ (a b : ℕ → Fin d → ℝ), (∀ n j, 0 < a n j) ∧
    ∀ x : Fin d → ℝ, ContinuousAt G x →
      Tendsto (fun n : ℕ =>
        (iidSubProb P n).prob {X : Fin n → Fin d → ℝ | ∀ i j, (X i j - b n j) / a n j ≤ x j})
        atTop (𝓝 (G x))

/-- Marginally standardized (copula-level) max-domain of attraction `P ∈ D_std(G)`:
`P` has continuous univariate margins and the standardized vector `U = standardizedVec P X`
lies in `InAffineMDA` of `G`. -/
def InStandardizedMDA {d : ℕ} (P : SubProbMeasure (Fin d → ℝ)) (G : (Fin d → ℝ) → ℝ) : Prop :=
  ∃ hP : HasContinuousMargins P,
    InAffineMDA (P.map (standardizedVec P) (measurable_standardizedVec hP)) G

/-- Weak (full) Hüsler–Reiss affine domain of attraction `D_HR = ⋃_{Γ weakly CND} D(G_Γ)`. -/
def InHuslerReissDomain {d : ℕ} (P : SubProbMeasure (Fin d → ℝ)) : Prop :=
  ∃ (Γ : Matrix (Fin d) (Fin d) ℝ) (hΓ : IsVariogramMatrix Γ),
    InAffineMDA P (huslerReissCDF Γ hΓ)

/-- Weak (full) Hüsler–Reiss marginally standardized domain of attraction
`D_HR^std = ⋃_{Γ weakly CND} D_std(G_Γ)`. -/
def InHuslerReissDomainStd {d : ℕ} (P : SubProbMeasure (Fin d → ℝ)) : Prop :=
  ∃ (Γ : Matrix (Fin d) (Fin d) ℝ) (hΓ : IsVariogramMatrix Γ),
    InStandardizedMDA P (huslerReissCDF Γ hΓ)

/-- Strict Hüsler–Reiss domain of attraction (strictly CND variogram `Γ`, continuous margins,
and convergence in BOTH affine MDA `InAffineMDA` and marginally standardized MDA
`InStandardizedMDA`). -/
def InStrictHuslerReissDomain {d : ℕ} (P : SubProbMeasure (Fin d → ℝ)) : Prop :=
  HasContinuousMargins P ∧
  ∃ (Γ : Matrix (Fin d) (Fin d) ℝ) (hΓ : IsStrictVariogramMatrix Γ),
    InAffineMDA P (huslerReissCDF Γ hΓ.toVariogram) ∧
    InStandardizedMDA P (huslerReissCDF Γ hΓ.toVariogram)

/-- Identity rewriting the `n`-sample maximum probability as the `n`-th power of the single-sample
CDF. -/
lemma iidSubProb_max_prob_eq_pow {d : ℕ} (P : SubProbMeasure (Fin d → ℝ)) (n : ℕ)
    (a b x : Fin d → ℝ) (ha : ∀ j, 0 < a j) :
    (iidSubProb P n).prob {X : Fin n → Fin d → ℝ | ∀ i j, (X i j - b j) / a j ≤ x j} =
      (P.prob {v : Fin d → ℝ | ∀ j, v j ≤ a j * x j + b j}) ^ n := by
  let A : Set (Fin d → ℝ) := {v | ∀ j, v j ≤ a j * x j + b j}
  have hA_meas : MeasurableSet A := by
    have : A = ⋂ j : Fin d, (fun v : Fin d → ℝ => v j) ⁻¹' Set.Iic (a j * x j + b j) := by
      ext v; simp [A]
    rw [this]; exact MeasurableSet.iInter fun j =>
      (measurable_pi_apply j) (measurableSet_Iic_real _)
  have hset : {X : Fin n → Fin d → ℝ | ∀ i j, (X i j - b j) / a j ≤ x j} =
      {X : Fin n → Fin d → ℝ | ∀ i, X i ∈ A} := by
    ext X; simp only [Set.mem_ofPred_eq, A]
    refine forall_congr' fun i => forall_congr' fun j => ?_
    rw [div_le_iff₀ (ha j)]
    constructor <;> intro h <;> linarith
  rw [hset, iidSubProb_pi_const P n hA_meas]

/-! #### 4.4 Continuity Points, Marginal Limits, Bivariate Symmetry & Pareto Affine-to-Tail
Theorem -/

/-- Continuity of `gaussianCDF C hC` at any point `u : Fin n → ℝ` where every degenerate
coordinate (`C i i = 0`) satisfies `u i ≠ 0`. -/
lemma continuousAt_gaussianCDF {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsRealPosSemidef C) {u : Fin n → ℝ}
    (hnd : ∀ i : Fin n, C i i = 0 → u i ≠ 0) :
    ContinuousAt (gaussianCDF C hC) u := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  -- For each coordinate i, find δ_i > 0 so that |t - u i| < δ_i implies
  -- P(v i between t and u i) < ε / (n + 1)!
  have hcoord : ∀ i : Fin n, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t - u i| < δ →
      (centeredGaussian C hC).prob {v | min t (u i) < v i ∧ v i ≤ max t (u i)} <
        ε / ((n : ℝ) + 1) := by
    intro i
    have hCii : 0 ≤ C i i := by
      have h := hC.2 (Pi.single i 1)
      simpa [dotProduct, Matrix.mulVec_single, Pi.single_apply] using h
    by_cases h0 : C i i = 0
    · have hu_ne : u i ≠ 0 := hnd i h0
      refine ⟨|u i| / 2, by positivity [abs_pos.mpr hu_ne], fun t ht => ?_⟩
      have hprob0 : (centeredGaussian C hC).prob {v | min t (u i) < v i ∧ v i ≤ max t (u i)} = 0 :=
        by
        rw [centeredGaussian_coord_prob_Ioc_le hC i (min_le_max)]
        change stdNormal.prob ((fun z =>
          Real.sqrt (C i i) * z) ⁻¹' Set.Ioc (min t (u i)) (max t (u i))) = 0
        have hemp : (fun z => Real.sqrt (C i i) * z) ⁻¹' Set.Ioc (min t (u i)) (max t (u i)) = ∅ :=
          by
          ext z; simp only [Set.mem_preimage, Set.mem_Ioc, h0, Real.sqrt_zero, zero_mul,
            Set.mem_empty_iff_false, iff_false, not_and, not_le]
          intro hlt
          rcases lt_or_gt_of_ne hu_ne with hu_neg | hu_pos
          · have habs : |u i| = -u i := abs_of_neg hu_neg
            rw [habs, abs_lt] at ht
            have hmax : max t (u i) < 0 := max_lt (by linarith) hu_neg
            linarith
          · have habs : |u i| = u i := abs_of_pos hu_pos
            rw [habs, abs_lt] at ht
            have hmin : 0 < min t (u i) := lt_min (by linarith) hu_pos
            linarith
        rw [hemp, stdNormal.prob_empty]
      rw [hprob0]; positivity
    · have hpos : 0 < C i i := lt_of_le_of_ne hCii (Ne.symm h0)
      let σ := Real.sqrt (C i i)
      have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hpos
      obtain ⟨δ', hδ', hcont⟩ :=
        Metric.continuous_iff.mp normalCDF_continuous (u i / σ) (ε / ((n : ℝ) + 1)) (by positivity)
      refine ⟨δ' * σ, mul_pos hδ' hσ_pos, fun t ht => ?_⟩
      rw [centeredGaussian_coord_prob_Ioc_le hC i min_le_max]
      change stdNormal.prob ((fun z => σ * z) ⁻¹' Set.Ioc (min t (u i)) (max t (u i))) <
        ε / ((n : ℝ) + 1)
      have hpre : (fun z => σ * z) ⁻¹' Set.Ioc (min t (u i)) (max t (u i)) =
          Set.Ioc (min t (u i) / σ) (max t (u i) / σ) := by
        ext z; simp only [Set.mem_preimage, Set.mem_Ioc]
        rw [div_lt_iff₀ hσ_pos, le_div_iff₀ hσ_pos, mul_comm z σ]
      rw [hpre, stdNormal_Ioc (div_le_div_of_nonneg_right min_le_max hσ_pos.le)]
      have hdist : dist (t / σ) (u i / σ) < δ' := by
        rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hσ_pos, div_lt_iff₀ hσ_pos]
        exact ht
      have hc := hcont (t / σ) hdist
      rw [Real.dist_eq] at hc
      rcases le_total t (u i) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (normalCDF_strictMono.monotone
          (div_le_div_of_nonneg_right hle hσ_pos.le)))] at hc
        exact hc
      · rw [min_eq_right hle, max_eq_left hle]
        rw [abs_of_nonneg (sub_nonneg.mpr (normalCDF_strictMono.monotone
          (div_le_div_of_nonneg_right hle hσ_pos.le)))] at hc
        exact hc
  choose δ hδ_pos hδ_bd using hcoord
  cases n with
  | zero =>
    refine ⟨1, one_pos, fun u' _ => ?_⟩
    have heq : gaussianCDF C hC u' = gaussianCDF C hC u := by
      unfold gaussianCDF
      congr 1; ext v; simp
    rw [heq, dist_self]; exact hε
  | succ m =>
    let Δ : ℝ := Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ δ
    have hΔ_pos : 0 < Δ := (Finset.lt_inf'_iff _).mpr fun i _ => hδ_pos i
    refine ⟨Δ, hΔ_pos, fun u' hu' => ?_⟩
    have hdist_i : ∀ i : Fin (m + 1), |u' i - u i| < δ i := fun i => by
      have h1 : dist (u' i) (u i) ≤ dist u' u := dist_le_pi_dist u' u i
      have h2 : Δ ≤ δ i := Finset.inf'_le δ (Finset.mem_univ i)
      rw [Real.dist_eq] at h1
      linarith
    let A : Set (Fin (m + 1) → ℝ) := {v | ∀ i, v i ≤ u' i}
    let B : Set (Fin (m + 1) → ℝ) := {v | ∀ i, v i ≤ u i}
    let D : Fin (m + 1) → Set (Fin (m + 1) → ℝ) :=
      fun i => {v | min (u' i) (u i) < v i ∧ v i ≤ max (u' i) (u i)}
    have hA_m : MeasurableSet A := by
      have : A = ⋂ i, (fun v : Fin (m + 1) → ℝ => v i) ⁻¹' Set.Iic (u' i) := by ext v; simp [A]
      rw [this]; exact MeasurableSet.iInter fun i =>
        (measurable_pi_apply i) (measurableSet_Iic_real _)
    have hB_m : MeasurableSet B := by
      have : B = ⋂ i, (fun v : Fin (m + 1) → ℝ => v i) ⁻¹' Set.Iic (u i) := by ext v; simp [B]
      rw [this]; exact MeasurableSet.iInter fun i =>
        (measurable_pi_apply i) (measurableSet_Iic_real _)
    have hD_m : ∀ i, MeasurableSet (D i) := fun i =>
      show MeasurableSet ((fun v : Fin (m + 1) → ℝ =>
        v i) ⁻¹' Set.Ioc (min (u' i) (u i)) (max (u' i) (u i))) from
        (measurable_pi_apply i) (measurableSet_Ioc_real _ _)
    have hAB_sub : A \ B ⊆ ⋃ i ∈ Finset.univ, D i := by
      rintro v ⟨hvA, hvB⟩
      simp only [B, Set.mem_ofPred_eq, not_forall, not_le] at hvB
      obtain ⟨i, hi⟩ := hvB
      refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, ?_, ?_⟩
      · exact lt_of_le_of_lt (min_le_right _ _) hi
      · exact le_trans (hvA i) (le_max_left _ _)
    have hBA_sub : B \ A ⊆ ⋃ i ∈ Finset.univ, D i := by
      rintro v ⟨hvB, hvA⟩
      simp only [A, Set.mem_ofPred_eq, not_forall, not_le] at hvA
      obtain ⟨i, hi⟩ := hvA
      refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, ?_, ?_⟩
      · exact lt_of_le_of_lt (min_le_left _ _) hi
      · exact le_trans (hvB i) (le_max_right _ _)
    have hU_m : MeasurableSet (⋃ i ∈ (Finset.univ : Finset (Fin (m + 1))), D i) :=
      MeasurableSet.biUnion Finset.univ.countable_toSet fun i _ => hD_m i
    have hAB_le : (centeredGaussian C hC).prob A - (centeredGaussian C hC).prob B ≤
        ∑ i : Fin (m + 1), (centeredGaussian C hC).prob (D i) := by
      have h1 : (centeredGaussian C hC).prob A ≤
          (centeredGaussian C hC).prob B + (centeredGaussian C hC).prob (A \ B) := by
        have hsub : A ⊆ B ∪ (A \ B) := fun v hv => by
          by_cases h : v ∈ B
          · exact Or.inl h
          · exact Or.inr ⟨hv, h⟩
        exact le_trans ((centeredGaussian C hC).prob_mono hA_m (hB_m.union (hA_m.diff hB_m)) hsub)
          ((centeredGaussian C hC).prob_union_le hB_m (hA_m.diff hB_m))
      have h2 := le_trans ((centeredGaussian C hC).prob_mono (hA_m.diff hB_m) hU_m hAB_sub)
        ((centeredGaussian C hC).prob_finset_biUnion_le Finset.univ fun i _ => hD_m i)
      linarith
    have hBA_le : (centeredGaussian C hC).prob B - (centeredGaussian C hC).prob A ≤
        ∑ i : Fin (m + 1), (centeredGaussian C hC).prob (D i) := by
      have h1 : (centeredGaussian C hC).prob B ≤
          (centeredGaussian C hC).prob A + (centeredGaussian C hC).prob (B \ A) := by
        have hsub : B ⊆ A ∪ (B \ A) := fun v hv => by
          by_cases h : v ∈ A
          · exact Or.inl h
          · exact Or.inr ⟨hv, h⟩
        exact le_trans ((centeredGaussian C hC).prob_mono hB_m (hA_m.union (hB_m.diff hA_m)) hsub)
          ((centeredGaussian C hC).prob_union_le hA_m (hB_m.diff hA_m))
      have h2 := le_trans ((centeredGaussian C hC).prob_mono (hB_m.diff hA_m) hU_m hBA_sub)
        ((centeredGaussian C hC).prob_finset_biUnion_le Finset.univ fun i _ => hD_m i)
      linarith
    have hsum_lt : ∑ i : Fin (m + 1), (centeredGaussian C hC).prob (D i) < ε := by
      calc ∑ i : Fin (m + 1), (centeredGaussian C hC).prob (D i)
          ≤ ∑ _i : Fin (m + 1), (ε / (((m + 1 : ℕ) : ℝ) + 1)) :=
            Finset.sum_le_sum fun i _ => (hδ_bd i (u' i) (hdist_i i)).le
        _ = ((m + 1 : ℕ) : ℝ) * (ε / (((m + 1 : ℕ) : ℝ) + 1)) := by simp
        _ < ε := by
            have hd_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
            rw [mul_div_assoc', div_lt_iff₀ hd_pos]
            have : ((m + 1 : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by linarith
            exact mul_lt_mul_of_pos_right this hε |> fun h => by linarith
    rw [Real.dist_eq, abs_lt]
    change -(ε) < (centeredGaussian C hC).prob A - (centeredGaussian C hC).prob B ∧
      (centeredGaussian C hC).prob A - (centeredGaussian C hC).prob B < ε
    exact ⟨by linarith, by linarith⟩

/-- Every point `z ∈ (0, ∞)^d` with pairwise distinct coordinates (`Function.Injective z`) is a
continuity point of `huslerReissCDF Γ hΓ`, for EVERY weakly CND variogram matrix `Γ`! -/
lemma huslerReissCDF_continuousAt_of_injective {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℝ}
    (hΓ : IsVariogramMatrix Γ) {z : Fin d → ℝ}
    (hz_pos : ∀ m : Fin d, 0 < z m) (hz_inj : Function.Injective z) :
    ContinuousAt (huslerReissCDF Γ hΓ) z := by
  -- First show huslerReissExponent Γ hΓ is continuous at z!
  have hexp_cont : ContinuousAt (huslerReissExponent Γ hΓ) z := by
    unfold huslerReissExponent
    exact tendsto_finsetSum Finset.univ fun m _ => by
      have h1 : ContinuousAt (fun x : Fin d → ℝ => 1 / x m) z :=
        continuousAt_const.div (continuous_apply m).continuousAt (hz_pos m).ne'
      let arg : (Fin d → ℝ) → Fin (d - 1) → ℝ :=
        fun x i => rlog (x (deleteIdx m i) / x m) + Γ (deleteIdx m i) m / 2
      have harg_cont : ContinuousAt arg z := by
        rw [continuousAt_pi]
        intro i
        have hdiv : ContinuousAt (fun x : Fin d → ℝ => x (deleteIdx m i) / x m) z :=
          (continuous_apply (deleteIdx m i)).continuousAt.div (continuous_apply m).continuousAt
            (hz_pos m).ne'
        exact (ContinuousAt.comp (g := rlog) (f := fun x : Fin d → ℝ => x (deleteIdx m i) / x m)
          (rlog_continuousAt (div_pos (hz_pos (deleteIdx m i)) (hz_pos m))) hdiv).add
            continuousAt_const
      have hg_cont :
        ContinuousAt (gaussianCDF (hrCovMatrix Γ m) (hrCovMatrix_posSemidef hΓ m)) (arg z) := by
        refine continuousAt_gaussianCDF (hrCovMatrix_posSemidef hΓ m) fun i h0 => ?_
        have hdiag : hrCovMatrix Γ m i i = Γ (deleteIdx m i) m := by
          simp only [hrCovMatrix, hΓ.2.1 (deleteIdx m i)]; ring
        rw [hdiag] at h0
        simp only [arg, h0, zero_div, add_zero]
        intro hr0
        have heq1 : z (deleteIdx m i) / z m = 1 := by
          have := congrArg rexp hr0
          rwa [rexp_rlog (div_pos (hz_pos (deleteIdx m i)) (hz_pos m)), rexp_zero] at this
        have hzm : z (deleteIdx m i) = z m := (div_eq_one_iff_eq (hz_pos m).ne').mp heq1
        exact deleteIdx_ne m i (hz_inj hzm)
      exact h1.mul (hg_cont.comp harg_cont)
  -- On an open neighborhood of z, all coordinates stay > 0, so huslerReissCDF = rexp (-V_Γ)!
  have hopen : IsOpen {x : Fin d → ℝ | ∀ m : Fin d, 0 < x m} := by
    have : {x : Fin d → ℝ | ∀ m : Fin d, 0 < x m} = ⋂ m : Fin d,
      (fun x : Fin d → ℝ => x m) ⁻¹' Set.Ioi 0 := by
      ext x; simp
    rw [this]
    exact isOpen_iInter_of_finite fun m => isOpen_Ioi.preimage (continuous_apply m)
  have hev : ∀ᶠ x in 𝓝 z, huslerReissCDF Γ hΓ x = rexp (-(huslerReissExponent Γ hΓ x)) := by
    filter_upwards [hopen.mem_nhds hz_pos] with x hx
    classical simp [huslerReissCDF, hx]
  exact (rexp_continuous.continuousAt.comp hexp_cont.neg).congr_of_eventuallyEq hev

/-- Helper: if all coordinates `i ≠ i₀` of `u_M : Fin n → ℝ` tend to `+∞` while `u_M i₀` is fixed,
then `gaussianCDF C hC (u_M)` tends to the 1D marginal probability `P(W_{i₀} ≤ u i₀)`. -/
lemma tendsto_gaussianCDF_single_coord {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsRealPosSemidef C) (i₀ : Fin n) (c : ℝ) {u : ℝ → Fin n → ℝ}
    (hu0 : ∀ M, u M i₀ = c) (hu_top : ∀ i : Fin n, i ≠ i₀ → Tendsto (fun M => u M i) atTop atTop) :
    Tendsto (fun M => gaussianCDF C hC (u M)) atTop
      (𝓝 ((stdNormal.map (fun z => Real.sqrt (C i₀ i₀) * z)
        (measurable_const_mul_real _ measurable_id)).prob (Set.Iic c))) := by
  let P := centeredGaussian C hC
  have htarget : P.prob {v | v i₀ ≤ c} =
      (stdNormal.map (fun z => Real.sqrt (C i₀ i₀) * z)
        (measurable_const_mul_real _ measurable_id)).prob (Set.Iic c) :=
    centeredGaussian_coord_prob_Iic hC i₀ c
  rw [← htarget, Metric.tendsto_nhds]
  intro ε hε
  -- For each i ≠ i₀, P(v i > u M i) → 0 as M → ∞!
  have htail : ∀ i : Fin n, i ≠ i₀ →
      Tendsto (fun M => P.prob {v | u M i < v i}) atTop (𝓝 0) := by
    intro i hi
    have hCii : 0 ≤ C i i := by
      have h := hC.2 (Pi.single i 1)
      simpa [dotProduct, Matrix.mulVec_single, Pi.single_apply] using h
    have hprob_eq : ∀ M, P.prob {v | u M i < v i} =
        (stdNormal.map (fun z => Real.sqrt (C i i) * z)
          (measurable_const_mul_real _ measurable_id)).prob (Set.Ioi (u M i)) := fun M =>
      centeredGaussian_coord_marginal hC i (Set.Ioi (u M i)) (measurableSet_Ioi_real _)
    simp_rw [hprob_eq]
    by_cases h0 : C i i = 0
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_atTop.mp (hu_top i hi)) 1] with M hM
      symm
      change stdNormal.prob ((fun z => Real.sqrt (C i i) * z) ⁻¹' Set.Ioi (u M i)) = 0
      have hemp : (fun z => Real.sqrt (C i i) * z) ⁻¹' Set.Ioi (u M i) = ∅ := by
        ext z; simp only [Set.mem_preimage, Set.mem_Ioi, h0, Real.sqrt_zero, zero_mul,
          Set.mem_empty_iff_false, iff_false, not_lt]; linarith
      rw [hemp, stdNormal.prob_empty]
    · have hpos : 0 < C i i := lt_of_le_of_ne hCii (Ne.symm h0)
      let σ := Real.sqrt (C i i)
      have hσ : 0 < σ := Real.sqrt_pos.mpr hpos
      have hpre : ∀ M,
        (stdNormal.map (fun z =>
        σ * z) (measurable_const_mul_real _ measurable_id)).prob (Set.Ioi (u M i)) =
          1 - normalCDF (u M i / σ) := fun M => by
        change stdNormal.prob ((fun z => σ * z) ⁻¹' Set.Ioi (u M i)) = 1 - normalCDF (u M i / σ)
        have hset : (fun z => σ * z) ⁻¹' Set.Ioi (u M i) = Set.Ioi (u M i / σ) := by
          ext z; simp only [Set.mem_preimage, Set.mem_Ioi, div_lt_iff₀ hσ, mul_comm z σ]
        rw [hset, stdNormal_Ioi]
      change Tendsto (fun M =>
        (stdNormal.map (fun z =>
        σ * z) (measurable_const_mul_real _ measurable_id)).prob (Set.Ioi (u M i))) atTop (𝓝 0)
      simp_rw [hpre]
      have hdiv_top : Tendsto (fun M => u M i / σ) atTop atTop :=
        (hu_top i hi).atTop_div_const hσ
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (normalCDF_tendsto_atTop.comp hdiv_top)
  have hsum_zero :
    Tendsto (fun M => ∑ i ∈ Finset.univ.erase i₀, P.prob {v | u M i < v i}) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ.erase i₀) fun i hi => htail i (Finset.mem_erase.mp hi).1
    simpa using this
  filter_upwards [(tendsto_order.mp hsum_zero).2 ε hε] with M hM
  have hA_m : MeasurableSet {v : Fin n → ℝ | ∀ i, v i ≤ u M i} := by
    have : {v : Fin n → ℝ | ∀ i, v i ≤ u M i} = ⋂ i,
      (fun v : Fin n → ℝ => v i) ⁻¹' Set.Iic (u M i) := by ext v; simp
    rw [this]; exact MeasurableSet.iInter fun i =>
      (measurable_pi_apply i) (measurableSet_Iic_real _)
  have hB_m : MeasurableSet {v : Fin n → ℝ | v i₀ ≤ c} :=
    show MeasurableSet ((fun v : Fin n → ℝ => v i₀) ⁻¹' Set.Iic c) from
      (measurable_pi_apply i₀) (measurableSet_Iic_real c)
  have hle1 : P.prob {v | ∀ i, v i ≤ u M i} ≤ P.prob {v | v i₀ ≤ c} :=
    P.prob_mono hA_m hB_m (fun v hv => by rw [← hu0 M]; exact hv i₀)
  have hdiff_sub : {v : Fin n → ℝ | v i₀ ≤ c} \ {v | ∀ i, v i ≤ u M i} ⊆
      ⋃ i ∈ Finset.univ.erase i₀, {v | u M i < v i} := by
    rintro v ⟨hv0, hnot⟩
    simp only [Set.mem_ofPred_eq, not_forall, not_le] at hnot
    obtain ⟨i, hi⟩ := hnot
    have hne : i ≠ i₀ := by rintro rfl; rw [hu0 M] at hi; exact not_lt.mpr hv0 hi
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩, hi⟩
  have hU_m : MeasurableSet (⋃ i ∈ Finset.univ.erase i₀, {v : Fin n → ℝ | u M i < v i}) :=
    MeasurableSet.biUnion (Finset.univ.erase i₀).countable_toSet fun i _ => by
      change MeasurableSet ((fun v : Fin n → ℝ => v i) ⁻¹' Set.Ioi (u M i))
      exact (measurable_pi_apply i) (measurableSet_Ioi_real (u M i))
  have hle2 : P.prob {v | v i₀ ≤ c} ≤ P.prob {v | ∀ i, v i ≤ u M i} +
      ∑ i ∈ Finset.univ.erase i₀, P.prob {v | u M i < v i} := by
    have hsub : {v : Fin n → ℝ | v i₀ ≤ c} ⊆ {v | ∀ i, v i ≤ u M i} ∪
        ({v | v i₀ ≤ c} \ {v | ∀ i, v i ≤ u M i}) := fun v hv => by
      by_cases h : v ∈ {v | ∀ i, v i ≤ u M i}
      · exact Or.inl h
      · exact Or.inr ⟨hv, h⟩
    have h1 := le_trans (P.prob_mono hB_m (hA_m.union (hB_m.diff hA_m)) hsub)
      (P.prob_union_le hA_m (hB_m.diff hA_m))
    have h2 := le_trans (P.prob_mono (hB_m.diff hA_m) hU_m hdiff_sub)
      (P.prob_finset_biUnion_le (Finset.univ.erase i₀) fun i _ => by
        change MeasurableSet ((fun v : Fin n → ℝ => v i) ⁻¹' Set.Ioi (u M i))
        exact (measurable_pi_apply i) (measurableSet_Ioi_real (u M i)))
    linarith
  rw [Real.dist_eq, abs_sub_comm]
  change |P.prob {v | v i₀ ≤ c} - P.prob {v | ∀ i, v i ≤ u M i}| < ε
  rw [abs_of_nonneg (sub_nonneg.mpr hle1)]
  linarith

/-- Helper: if ALL coordinates of `u_M : Fin n → ℝ` tend to `+∞`, then `gaussianCDF C hC (u_M) →
1`. -/
lemma tendsto_gaussianCDF_all_top {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsRealPosSemidef C) {u : ℝ → Fin n → ℝ}
    (hu_top : ∀ i : Fin n, Tendsto (fun M => u M i) atTop atTop) :
    Tendsto (fun M => gaussianCDF C hC (u M)) atTop (𝓝 1) := by
  let P := centeredGaussian C hC
  have htail : ∀ i : Fin n, Tendsto (fun M => P.prob {v | u M i < v i}) atTop (𝓝 0) := by
    intro i
    have hCii : 0 ≤ C i i := by
      have h := hC.2 (Pi.single i 1)
      simpa [dotProduct, Matrix.mulVec_single, Pi.single_apply] using h
    have hprob_eq : ∀ M, P.prob {v | u M i < v i} =
        (stdNormal.map (fun z => Real.sqrt (C i i) * z)
          (measurable_const_mul_real _ measurable_id)).prob (Set.Ioi (u M i)) := fun M =>
      centeredGaussian_coord_marginal hC i (Set.Ioi (u M i)) (measurableSet_Ioi_real _)
    simp_rw [hprob_eq]
    by_cases h0 : C i i = 0
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_atTop.mp (hu_top i)) 1] with M hM
      symm
      change stdNormal.prob ((fun z => Real.sqrt (C i i) * z) ⁻¹' Set.Ioi (u M i)) = 0
      have hemp : (fun z => Real.sqrt (C i i) * z) ⁻¹' Set.Ioi (u M i) = ∅ := by
        ext z; simp only [Set.mem_preimage, Set.mem_Ioi, h0, Real.sqrt_zero, zero_mul,
          Set.mem_empty_iff_false, iff_false, not_lt]; linarith
      rw [hemp, stdNormal.prob_empty]
    · have hpos : 0 < C i i := lt_of_le_of_ne hCii (Ne.symm h0)
      let σ := Real.sqrt (C i i)
      have hσ : 0 < σ := Real.sqrt_pos.mpr hpos
      have hpre : ∀ M,
        (stdNormal.map (fun z =>
        σ * z) (measurable_const_mul_real _ measurable_id)).prob (Set.Ioi (u M i)) =
          1 - normalCDF (u M i / σ) := fun M => by
        change stdNormal.prob ((fun z => σ * z) ⁻¹' Set.Ioi (u M i)) = 1 - normalCDF (u M i / σ)
        have hset : (fun z => σ * z) ⁻¹' Set.Ioi (u M i) = Set.Ioi (u M i / σ) := by
          ext z; simp only [Set.mem_preimage, Set.mem_Ioi, div_lt_iff₀ hσ, mul_comm z σ]
        rw [hset, stdNormal_Ioi]
      change Tendsto (fun M =>
        (stdNormal.map (fun z =>
        σ * z) (measurable_const_mul_real _ measurable_id)).prob (Set.Ioi (u M i))) atTop (𝓝 0)
      simp_rw [hpre]
      simpa using (tendsto_const_nhds (x :=
        (1 : ℝ))).sub (normalCDF_tendsto_atTop.comp ((hu_top i).atTop_div_const hσ))
  have hsum_zero : Tendsto (fun M => ∑ i : Fin n, P.prob {v | u M i < v i}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => htail i
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsum_zero) tendsto_const_nhds
    (Eventually.of_forall fun M => ?_) (Eventually.of_forall fun M => ?_)
  · have hA_m : MeasurableSet {v : Fin n → ℝ | ∀ i, v i ≤ u M i} := by
      have : {v : Fin n → ℝ | ∀ i, v i ≤ u M i} = ⋂ i,
        (fun v : Fin n → ℝ => v i) ⁻¹' Set.Iic (u M i) := by ext v; simp
      rw [this]; exact MeasurableSet.iInter fun i =>
        (measurable_pi_apply i) (measurableSet_Iic_real _)
    have hcompl : ({v : Fin n → ℝ | ∀ i, v i ≤ u M i})ᶜ = ⋃ i ∈ (Finset.univ : Finset (Fin n)),
      {v | u M i < v i} := by
      ext v; simp [not_le]
    have hle :=
      P.prob_finset_biUnion_le (Finset.univ : Finset (Fin n)) (f := fun i => {v | u M i < v i})
      (fun i _ => by
        change MeasurableSet ((fun v : Fin n → ℝ => v i) ⁻¹' Set.Ioi (u M i))
        exact (measurable_pi_apply i) (measurableSet_Ioi_real (u M i)))
    rw [← hcompl, P.prob_compl hA_m, centeredGaussian_univ] at hle
    change 1 - ∑ i : Fin n, P.prob {v | u M i < v i} ≤ P.prob {v | ∀ i, v i ≤ u M i}
    linarith
  · have hA_m : MeasurableSet {v : Fin n → ℝ | ∀ i, v i ≤ u M i} := by
      have : {v : Fin n → ℝ | ∀ i, v i ≤ u M i} = ⋂ i,
        (fun v : Fin n → ℝ => v i) ⁻¹' Set.Iic (u M i) := by ext v; simp
      rw [this]; exact MeasurableSet.iInter fun i =>
        (measurable_pi_apply i) (measurableSet_Iic_real _)
    exact P.prob_le_one hA_m

/-- Marginal probe vector putting `y` at coordinate `j` and distinct large values `M + k`
elsewhere. -/
def margVec {d : ℕ} (j : Fin d) (y M : ℝ) : Fin d → ℝ :=
  fun k => if k = j then y else M + (k.val : ℝ)

lemma margVec_pos_inj {d : ℕ} (j : Fin d) {y M : ℝ} (hy : 0 < y) (hM : y < M) :
    (∀ k : Fin d, 0 < margVec j y M k) ∧ Function.Injective (margVec j y M) := by
  constructor
  · intro k; unfold margVec; split_ifs
    · exact hy
    · linarith [Nat.cast_nonneg (α := ℝ) k.val]
  · intro k₁ k₂ h
    unfold margVec at h
    by_cases h1 : k₁ = j <;> by_cases h2 : k₂ = j
    · rw [h1, h2]
    · simp only [h1, h2, ↓reduceIte] at h
      linarith [Nat.cast_nonneg (α := ℝ) k₂.val]
    · simp only [h1, h2, ↓reduceIte] at h
      linarith [Nat.cast_nonneg (α := ℝ) k₁.val]
    · simp only [h1, h2, ↓reduceIte] at h
      have hval : (k₁.val : ℝ) = (k₂.val : ℝ) := by linarith
      exact Fin.ext (Nat.cast_injective hval)

/-- Marginal limit of the Hüsler–Reiss exponent: `V_Γ(margVec j y M) → 1 / y` as `M → ∞`. -/
lemma huslerReissExponent_marginal_tendsto {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℝ}
    (hΓ : IsVariogramMatrix Γ) (j : Fin d) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun M : ℝ => huslerReissExponent Γ hΓ (margVec j y M)) atTop (𝓝 (1 / y)) := by
  unfold huslerReissExponent
  have hsum : Tendsto (fun M : ℝ => ∑ m : Fin d, (1 / margVec j y M m) *
      gaussianCDF (hrCovMatrix Γ m) (hrCovMatrix_posSemidef hΓ m)
        (fun i => rlog (margVec j y M (deleteIdx m i) / margVec j y M m) + Γ (deleteIdx m i) m / 2))
      atTop (𝓝 (∑ m : Fin d, if m = j then 1 / y else 0)) := by
    refine tendsto_finsetSum Finset.univ fun m _ => ?_
    by_cases hmj : m = j
    · subst hmj
      rw [ite_eq_left rfl]
      have h1 : ∀ M : ℝ, 1 / margVec m y M m = 1 / y := fun M => by simp [margVec]
      simp_rw [h1]
      have htop : ∀ i : Fin (d - 1),
          Tendsto (fun M : ℝ =>
            rlog (margVec m y M (deleteIdx m i) / margVec m y M m) + Γ (deleteIdx m i) m / 2)
            atTop atTop := fun i => by
        have hne : deleteIdx m i ≠ m := deleteIdx_ne m i
        have harg : Tendsto (fun M : ℝ => (M + ((deleteIdx m i).val : ℝ)) / y) atTop atTop :=
          (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hy
        have hcongr :
          (fun M : ℝ =>
          rlog (margVec m y M (deleteIdx m i) / margVec m y M m) + Γ (deleteIdx m i) m / 2) =
            fun M => rlog ((M + ((deleteIdx m i).val : ℝ)) / y) + Γ (deleteIdx m i) m / 2 := by
          ext M; simp [margVec, hne]
        rw [hcongr]
        exact (rlog_tendsto_atTop.comp harg).atTop_add tendsto_const_nhds
      simpa using (tendsto_gaussianCDF_all_top (hrCovMatrix_posSemidef hΓ m) htop).const_mul (1 / y)
    · rw [ite_eq_right hmj]
      have h0 : Tendsto (fun M : ℝ => 1 / (M + (m.val : ℝ))) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp
          (tendsto_id.atTop_add (tendsto_const_nhds (x := (m.val : ℝ))))).congr
          fun M => (one_div (M + (m.val : ℝ))).symm
      refine squeeze_zero' ?_ ?_ h0
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
        have hpos : 0 < margVec j y M m := by
          simp only [margVec, ite_eq_right hmj]; linarith [Nat.cast_nonneg (α := ℝ) m.val]
        exact mul_nonneg (div_nonneg zero_le_one hpos.le) ((centeredGaussian _ _).prob_nonneg _)
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
        have heq : margVec j y M m = M + (m.val : ℝ) := by simp [margVec, hmj]
        rw [heq]
        have hpos : 0 < M + (m.val : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m.val]
        have hA_m :
          MeasurableSet {v : Fin (d - 1) →
          ℝ | ∀ i,
          v i ≤ rlog (margVec j y M (deleteIdx m i) / (M + (m.val : ℝ))) +
          Γ (deleteIdx m i) m / 2} := by
          have : {v : Fin (d - 1) →
            ℝ | ∀ i,
            v i ≤ rlog (margVec j y M (deleteIdx m i) / (M + (m.val : ℝ))) +
            Γ (deleteIdx m i) m / 2} =
              ⋂ i, (fun v : Fin (d - 1) → ℝ =>
                v i) ⁻¹' Set.Iic (rlog (margVec j y M (deleteIdx m i) / (M + (m.val : ℝ))) +
                Γ (deleteIdx m i) m / 2) := by ext v; simp
          rw [this]; exact MeasurableSet.iInter fun i =>
            (measurable_pi_apply i) (measurableSet_Iic_real _)
        have hle1 : gaussianCDF (hrCovMatrix Γ m) (hrCovMatrix_posSemidef hΓ m) _ ≤ 1 :=
          (centeredGaussian _ _).prob_le_one hA_m
        calc 1 / (M + (m.val : ℝ)) * gaussianCDF _ _ _ ≤ 1 / (M + (m.val : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left hle1 (div_nonneg zero_le_one hpos.le)
          _ = 1 / (M + (m.val : ℝ)) := mul_one _
  simpa using hsum

/-- Bivariate probe vector putting `u` at `0`, `v` at `1`, and distinct large values `M + k`
elsewhere. -/
def bivVec {d : ℕ} (hd : 2 ≤ d) (u v M : ℝ) : Fin d → ℝ :=
  fun k => if k = ⟨0, by omega⟩ then u else if k = ⟨1, by omega⟩ then v else M + (k.val : ℝ)

lemma bivVec_pos_inj {d : ℕ} (hd : 2 ≤ d) {u v M : ℝ} (hu : 0 < u) (hv : 0 < v)
    (huv : u ≠ v) (hM : max u v < M) :
    (∀ k : Fin d, 0 < bivVec hd u v M k) ∧ Function.Injective (bivVec hd u v M) := by
  have huM : u < M := lt_of_le_of_lt (le_max_left _ _) hM
  have hvM : v < M := lt_of_le_of_lt (le_max_right _ _) hM
  constructor
  · intro k; unfold bivVec; split_ifs
    · exact hu
    · exact hv
    · linarith [Nat.cast_nonneg (α := ℝ) k.val]
  · intro k₁ k₂ h
    unfold bivVec at h
    have h10' : (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by simp)
    by_cases h10 : k₁ = ⟨0, by omega⟩ <;> by_cases h11 : k₁ = ⟨1, by omega⟩ <;>
      by_cases h20 : k₂ = ⟨0, by omega⟩ <;> by_cases h21 : k₂ = ⟨1, by omega⟩
    all_goals simp only [h10, h11, h20, h21, h10', ↓reduceIte] at h
    all_goals first
      | (rw [h10, h20])
      | (rw [h11, h21])
      | (exact absurd h huv)
      | (exact absurd h.symm huv)
      | (exfalso; linarith [Nat.cast_nonneg (α := ℝ) k₁.val, Nat.cast_nonneg (α := ℝ) k₂.val])
      | (exact Fin.ext (Nat.cast_injective (by linarith : (k₁.val : ℝ) = (k₂.val : ℝ))))

/-- Exact bivariate symmetry of EVERY Hüsler–Reiss exponent `V_Γ` (strict OR singular!):
`lim_{M → ∞} V_Γ(bivVec hd u v M)` exists and equals `lim_{M → ∞} V_Γ(bivVec hd v u M)`! -/
lemma huslerReissExponent_biv_tendsto {d : ℕ} (hd : 2 ≤ d)
    {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : IsVariogramMatrix Γ)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Tendsto (fun M : ℝ => huslerReissExponent Γ hΓ (bivVec hd u v M)) atTop
      (𝓝 ((1 / u) * (stdNormal.map (fun z => Real.sqrt (Γ ⟨0, by omega⟩ ⟨1, by omega⟩) * z)
            (measurable_const_mul_real _ measurable_id)).prob (Set.Iic (rlog (v / u) +
              Γ ⟨0, by omega⟩ ⟨1, by omega⟩ / 2)) +
          (1 / v) * (stdNormal.map (fun z => Real.sqrt (Γ ⟨0, by omega⟩ ⟨1, by omega⟩) * z)
            (measurable_const_mul_real _ measurable_id)).prob (Set.Iic (rlog (u / v) +
              Γ ⟨0, by omega⟩ ⟨1, by omega⟩ / 2)))) := by
  let k₀ : Fin d := ⟨0, by omega⟩
  let k₁ : Fin d := ⟨1, by omega⟩
  have hk01 : k₀ ≠ k₁ := Fin.ne_of_val_ne (by simp [k₀, k₁])
  have hsym01 : Γ k₁ k₀ = Γ k₀ k₁ := congrFun (congrFun hΓ.1 k₀) k₁
  let L0 := (1 / u) * (stdNormal.map (fun z => Real.sqrt (Γ k₀ k₁) * z)
    (measurable_const_mul_real _ measurable_id)).prob (Set.Iic (rlog (v / u) + Γ k₀ k₁ / 2))
  let L1 := (1 / v) * (stdNormal.map (fun z => Real.sqrt (Γ k₀ k₁) * z)
    (measurable_const_mul_real _ measurable_id)).prob (Set.Iic (rlog (u / v) + Γ k₀ k₁ / 2))
  have hsum_lim : Tendsto (fun M : ℝ => huslerReissExponent Γ hΓ (bivVec hd u v M)) atTop
      (𝓝 (∑ m : Fin d, if m = k₀ then L0 else if m = k₁ then L1 else 0)) := by
    unfold huslerReissExponent
    refine tendsto_finsetSum Finset.univ fun m _ => ?_
    by_cases hm0 : m = k₀
    · subst hm0
      rw [ite_eq_left rfl]
      have h1 : ∀ M, 1 / bivVec hd u v M k₀ = 1 / u := fun M => by simp [bivVec, k₀]
      simp_rw [h1]
      let i₁ : Fin (d - 1) := ⟨0, by omega⟩
      have hdel_i₁ : deleteIdx k₀ i₁ = k₁ := by
        unfold deleteIdx; simp [k₀, i₁, k₁]
      have hcov_diag : hrCovMatrix Γ k₀ i₁ i₁ = Γ k₀ k₁ := by
        simp only [hrCovMatrix, hdel_i₁, hΓ.2.1 k₁, hsym01]; ring
      have harg0 : ∀ M,
        rlog (bivVec hd u v M (deleteIdx k₀ i₁) / bivVec hd u v M k₀) + Γ (deleteIdx k₀ i₁) k₀ / 2 =
          rlog (v / u) + Γ k₀ k₁ / 2 := fun M => by
        rw [hdel_i₁, hsym01]
        have hb0 : bivVec hd u v M k₀ = u := by simp [bivVec, k₀]
        have hb1 : bivVec hd u v M k₁ = v := by simp [bivVec, hk01.symm, k₀, k₁]
        rw [hb0, hb1]
      have htop : ∀ i : Fin (d - 1), i ≠ i₁ →
          Tendsto (fun M : ℝ =>
            rlog (bivVec hd u v M (deleteIdx k₀ i) / bivVec hd u v M k₀) +
            Γ (deleteIdx k₀ i) k₀ / 2)
            atTop atTop := fun i hi => by
        have hne0 : deleteIdx k₀ i ≠ k₀ := deleteIdx_ne k₀ i
        have hne1 : deleteIdx k₀ i ≠ k₁ :=
          fun h => hi (deleteIdx_injective k₀ (h.trans hdel_i₁.symm))
        have hcongr :
          (fun M : ℝ =>
          rlog (bivVec hd u v M (deleteIdx k₀ i) / bivVec hd u v M k₀) +
          Γ (deleteIdx k₀ i) k₀ / 2) =
            fun M => rlog ((M + ((deleteIdx k₀ i).val : ℝ)) / u) + Γ (deleteIdx k₀ i) k₀ / 2 := by
          ext M; simp [bivVec, hne0, hne1, k₀, k₁]
        rw [hcongr]
        exact (rlog_tendsto_atTop.comp
          ((tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hu)).atTop_add
          tendsto_const_nhds
      have hlim := tendsto_gaussianCDF_single_coord (hrCovMatrix_posSemidef hΓ k₀) i₁
        (rlog (v / u) + Γ k₀ k₁ / 2) harg0 htop
      rw [hcov_diag] at hlim
      exact hlim.const_mul (1 / u)
    · by_cases hm1 : m = k₁
      · subst hm1
        rw [ite_eq_right hm0, ite_eq_left rfl]
        have h1 : ∀ M, 1 / bivVec hd u v M k₁ = 1 / v :=
          fun M => by simp [bivVec, hk01.symm, k₀, k₁]
        simp_rw [h1]
        let i₀ : Fin (d - 1) := ⟨0, by omega⟩
        have hdel_i₀ : deleteIdx k₁ i₀ = k₀ := by
          unfold deleteIdx; simp [k₁, i₀, k₀]
        have hcov_diag : hrCovMatrix Γ k₁ i₀ i₀ = Γ k₀ k₁ := by
          simp only [hrCovMatrix, hdel_i₀, hΓ.2.1 k₀]; ring
        have harg0 : ∀ M,
          rlog (bivVec hd u v M (deleteIdx k₁ i₀) / bivVec hd u v M k₁) +
          Γ (deleteIdx k₁ i₀) k₁ / 2 =
            rlog (u / v) + Γ k₀ k₁ / 2 := fun M => by
          rw [hdel_i₀]
          have hb0 : bivVec hd u v M k₀ = u := by simp [bivVec, k₀]
          have hb1 : bivVec hd u v M k₁ = v := by simp [bivVec, hk01.symm, k₀, k₁]
          rw [hb0, hb1]
        have htop : ∀ i : Fin (d - 1), i ≠ i₀ →
            Tendsto (fun M : ℝ =>
              rlog (bivVec hd u v M (deleteIdx k₁ i) / bivVec hd u v M k₁) +
              Γ (deleteIdx k₁ i) k₁ / 2)
              atTop atTop := fun i hi => by
          have hne1 : deleteIdx k₁ i ≠ k₁ := deleteIdx_ne k₁ i
          have hne0 : deleteIdx k₁ i ≠ k₀ :=
            fun h => hi (deleteIdx_injective k₁ (h.trans hdel_i₀.symm))
          have hcongr :
            (fun M : ℝ =>
            rlog (bivVec hd u v M (deleteIdx k₁ i) / bivVec hd u v M k₁) +
            Γ (deleteIdx k₁ i) k₁ / 2) =
              fun M => rlog ((M + ((deleteIdx k₁ i).val : ℝ)) / v) + Γ (deleteIdx k₁ i) k₁ / 2 := by
            ext M; simp [bivVec, hne0, hne1, hk01.symm, k₀, k₁]
          rw [hcongr]
          exact (rlog_tendsto_atTop.comp
            ((tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hv)).atTop_add
            tendsto_const_nhds
        have hlim := tendsto_gaussianCDF_single_coord (hrCovMatrix_posSemidef hΓ k₁) i₀
          (rlog (u / v) + Γ k₀ k₁ / 2) harg0 htop
        rw [hcov_diag] at hlim
        exact hlim.const_mul (1 / v)
      · rw [ite_eq_right hm0, ite_eq_right hm1]
        have hm0' : m ≠ ⟨0, by omega⟩ := hm0
        have hm1' : m ≠ ⟨1, by omega⟩ := hm1
        have h0 : Tendsto (fun M : ℝ => 1 / (M + (m.val : ℝ))) atTop (𝓝 0) :=
          (tendsto_inv_atTop_zero.comp
            (tendsto_id.atTop_add (tendsto_const_nhds (x := (m.val : ℝ))))).congr
            fun M => (one_div (M + (m.val : ℝ))).symm
        refine squeeze_zero' ?_ ?_ h0
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
          have hpos : 0 < bivVec hd u v M m := by
            simp only [bivVec, ite_eq_right hm0', ite_eq_right hm1'];
              linarith [Nat.cast_nonneg (α := ℝ) m.val]
          exact mul_nonneg (div_nonneg zero_le_one hpos.le) ((centeredGaussian _ _).prob_nonneg _)
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
          have heq : bivVec hd u v M m = M + (m.val : ℝ) := by simp [bivVec, hm0', hm1']
          rw [heq]
          have hpos : 0 < M + (m.val : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m.val]
          have hA_m :
            MeasurableSet {w : Fin (d - 1) →
            ℝ | ∀ i,
            w i ≤ rlog (bivVec hd u v M (deleteIdx m i) / (M + (m.val : ℝ))) +
            Γ (deleteIdx m i) m / 2} := by
            have : {w : Fin (d - 1) →
              ℝ | ∀ i,
              w i ≤ rlog (bivVec hd u v M (deleteIdx m i) / (M + (m.val : ℝ))) +
              Γ (deleteIdx m i) m / 2} =
                ⋂ i, (fun w : Fin (d - 1) → ℝ =>
                  w i) ⁻¹' Set.Iic (rlog (bivVec hd u v M (deleteIdx m i) / (M + (m.val : ℝ))) +
                  Γ (deleteIdx m i) m / 2) := by ext w; simp
            rw [this]; exact MeasurableSet.iInter fun i =>
              (measurable_pi_apply i) (measurableSet_Iic_real _)
          have hle1 : gaussianCDF (hrCovMatrix Γ m) (hrCovMatrix_posSemidef hΓ m) _ ≤ 1 :=
            (centeredGaussian _ _).prob_le_one hA_m
          calc 1 / (M + (m.val : ℝ)) * gaussianCDF _ _ _ ≤ 1 / (M + (m.val : ℝ)) * 1 :=
                mul_le_mul_of_nonneg_left hle1 (div_nonneg zero_le_one hpos.le)
            _ = 1 / (M + (m.val : ℝ)) := mul_one _
  have hsum_val : (∑ m : Fin d, if m = k₀ then L0 else if m = k₁ then L1 else 0) = L0 + L1 := by
    have hsplit : ∀ m : Fin d, (if m = k₀ then L0 else if m = k₁ then L1 else 0) =
        (if m = k₀ then L0 else 0) + (if m = k₁ then L1 else 0) := fun m => by
      by_cases h0 : m = k₀
      · subst h0; simp [hk01]
      · by_cases h1 : m = k₁
        · subst h1; simp [hk01.symm]
        · simp [h0, h1]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  rwa [hsum_val] at hsum_lim

lemma huslerReissExponent_biv_symm {d : ℕ} (hd : 2 ≤ d)
    {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : IsVariogramMatrix Γ)
    {u v L₁ L₂ : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h1 : Tendsto (fun M : ℝ => huslerReissExponent Γ hΓ (bivVec hd u v M)) atTop (𝓝 L₁))
    (h2 : Tendsto (fun M : ℝ => huslerReissExponent Γ hΓ (bivVec hd v u M)) atTop (𝓝 L₂)) :
    L₁ = L₂ := by
  have ht1 := huslerReissExponent_biv_tendsto hd hΓ hu hv
  have ht2 := huslerReissExponent_biv_tendsto hd hΓ hv hu
  rw [tendsto_nhds_unique h1 ht1, tendsto_nhds_unique h2 ht2, add_comm]

lemma pow_sub_pow_le_mul {A p : ℝ} (hA0 : 0 ≤ A) (hAp : A ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    p ^ n - A ^ n ≤ (n : ℝ) * (p - A) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp0 : 0 ≤ p := le_trans hA0 hAp
    have hA1 : A ≤ 1 := le_trans hAp hp1
    have hAn1 : A ^ n ≤ 1 := pow_le_one₀ hA0 hA1
    have h1 : p ^ (n + 1) - A ^ (n + 1) = p * (p ^ n - A ^ n) + (p - A) * A ^ n := by ring
    have h2 : p * (p ^ n - A ^ n) ≤ 1 * ((n : ℝ) * (p - A)) :=
      mul_le_mul hp1 ih (sub_nonneg.mpr (pow_le_pow_left₀ hA0 hAp n)) zero_le_one
    have h3 : (p - A) * A ^ n ≤ (p - A) * 1 :=
      mul_le_mul_of_nonneg_left hAn1 (sub_nonneg.mpr hAp)
    push_cast; linarith


end HuslerReissDefinitions
end SolveAll.HuslerReissDomainGoodnessOfFit

end

end Papers.hr_gof
