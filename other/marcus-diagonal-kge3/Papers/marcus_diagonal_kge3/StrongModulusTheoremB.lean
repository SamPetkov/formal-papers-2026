module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Strong Modulus Marcus Block-Permanent Inequality for All Block Counts with
Diagonal Blocks of Size at Least Three, and an All-Rank Generalization of Chollet's Conjecture",
Hexagon 2612.01991v1 (2026), https://hexagonmath.org/2612.01991v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/marcus-diagonal-kge3-lean/tree/b23dd4302dca7913a5a98f9a54d991d943fde064
-/

public import Papers.marcus_diagonal_kge3.StrongModulusPart1

/-!
# Strong Modulus Marcus Inequality: Theorem 1.1 (k >= 3) and Equality Criterion
-/

namespace Papers.marcus_diagonal_kge3

@[expose] public section

open scoped Matrix BigOperators ComplexOrder
open Real Set Filter Topology

namespace MarcusDiagonal

/-! ### Section 4: Block Gaussian Lower Bound & Theorem B (`k ≥ 3`, Strong Modulus + Equality) -/

private lemma exists_pos_of_sum_pos {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (h : 0 < ∑ i ∈ s, f i) : ∃ i ∈ s, 0 < f i := by
  by_contra hall
  push Not at hall
  linarith [Finset.sum_nonpos hall]

/-- **Block Gaussian Lower Bound (Zhang Lemma 3.1 + Pillar 1 + Pillar 2 + Hölder):**
    For any `k ≥ 2`, complex PSD `A ∈ ℙ_{mk}` with `A_{aa} = I_k`, positive `per(A)`, and
    positive balance parameters `r_a` solving `r_a u(r_a) = ∑_{b ≠ a} |per(A_{ab})| u(r_b)`,
    `log per(A) ≥ ∑_a k * h(u(r_a) + γ_k^* r_a u(r_a); u(r_a))`. -/
theorem block_gaussian_lower_bound (hGauss : GaussianSubharmonicBound)
    {m k : ℕ} (hk : 2 ≤ k) {A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ}
    (hA : A.PosSemidef) (hdiag : ∀ a : Fin m, blockMatrix A a a = 1)
    (hA_perm : 0 < A.permanent.re)
    {r : Fin m → ℝ} (hr_pos : ∀ a, 0 < r a)
    (hbal : ∀ a : Fin m, r a * uOfR (r a) =
      ∑ b ∈ Finset.univ.erase a, modulusBlockPermMatrix A a b * uOfR (r b)) :
    ∑ a : Fin m, (k : ℝ) * hFn (uOfR (r a) + gammaStar k * r a * uOfR (r a)) (uOfR (r a)) ≤
      Real.log A.permanent.re := by
  have hunit : ∀ i : Fin (m * k), A i i = 1 := by
    intro i
    let p := finProdFinEquiv.symm i
    have h1 := congr_fun (congr_fun (hdiag p.1) p.2) p.2
    simp only [blockMatrix, Matrix.one_apply_eq] at h1
    rwa [show (p.1, p.2) = p from Prod.mk.eta, Equiv.apply_symm_apply] at h1
  let w : Fin (m * k) → ℝ := fun idx => uOfR (r (finProdFinEquiv.symm idx).1)
  have hw_pos : ∀ i, 0 < w i := fun i => uOfR_pos (hr_pos _)
  have hg := hGauss A hA hunit hA_perm w hw_pos
  -- Rewrite LHS of `hg` in block coordinates `(a, l)`
  let s : Fin m → Fin k → ℝ := fun a l =>
    ∑ b ∈ Finset.univ.erase a, rowNormSq (blockMatrix A a b) l * uOfR (r b)
  have hrew_sum : ∑ i : Fin (m * k), hFn (∑ j : Fin (m * k), ‖A i j‖ ^ 2 * w j) (w i) =
      ∑ a : Fin m, ∑ l : Fin k, hFn (uOfR (r a) + s a l) (uOfR (r a)) := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
    have hwi : w (finProdFinEquiv (a, l)) = uOfR (r a) := by
      simp only [w, Equiv.symm_apply_apply]
    rw [hwi]
    congr 1
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have hterm : ∀ b : Fin m, (∑ v : Fin k, ‖A (finProdFinEquiv (a, l)) (finProdFinEquiv (b,
      v))‖ ^ 2 *
        w (finProdFinEquiv (b, v))) = rowNormSq (blockMatrix A a b) l * uOfR (r b) := by
      intro b
      simp only [w, Equiv.symm_apply_apply, ← Finset.sum_mul, rowNormSq, blockMatrix]
    simp_rw [hterm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    congr 1
    have hdiag_norm : rowNormSq (blockMatrix A a a) l = 1 := by
      rw [hdiag a]; unfold rowNormSq
      have h1 : ∀ v : Fin k, ‖(1 : Matrix (Fin k) (Fin k) ℂ) l v‖ ^ 2 = if l = v then 1 else 0 := by
        intro v; by_cases h : l = v <;> simp [Matrix.one_apply, h]
      simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hdiag_norm, one_mul]
  rw [hrew_sum] at hg
  refine le_trans ?_ hg
  refine Finset.sum_le_sum fun a _ => ?_
  have hu0 : 0 < uOfR (r a) := uOfR_pos (hr_pos a)
  have hu1 : uOfR (r a) < 1 := uOfR_lt_one (le_of_lt (hr_pos a))
  -- Verify `s a l > 0` for all `l` (since `∑_{b ≠ a} |per(A_{ab})| u(r_b) = r_a u(r_a) > 0`)
  have hs_pos : ∀ l : Fin k, 0 < s a l := by
    intro l
    have hsum_pos : 0 < ∑ b ∈ Finset.univ.erase a, modulusBlockPermMatrix A a b * uOfR (r b) := by
      rw [← hbal a]; exact mul_pos (hr_pos a) hu0
    obtain ⟨b₀, hb₀, hterm_pos⟩ := exists_pos_of_sum_pos hsum_pos
    have hperm_ne : (blockMatrix A a b₀).permanent ≠ 0 := by
      intro h0
      simp [modulusBlockPermMatrix, h0] at hterm_pos
    have hrn_pos : 0 < rowNormSq (blockMatrix A a b₀) l := rowNormSq_pos_of_perm_ne_zero hperm_ne l
    have hsingle : rowNormSq (blockMatrix A a b₀) l * uOfR (r b₀) ≤ s a l :=
      Finset.single_le_sum (fun b _ =>
        mul_nonneg (rowNormSq_nonneg _ l) (le_of_lt (uOfR_pos (hr_pos b)))) hb₀
    exact lt_of_lt_of_le (mul_pos hrn_pos (uOfR_pos (hr_pos b₀))) hsingle
  -- Step 1: Pillar 1 geometric-mean Jensen
  have hjensen := pillar1_jensen_geomMean (by omega : 1 ≤ k) hu0 hu1 (s a) hs_pos
  -- Step 2: Hölder + Pillar 2 gives `(∏_l s a l)^{1/k} ≥ γ_k^* r_a u(r_a)`
  have hholder := holder_geomMean_sum (by omega : 1 ≤ k) (Finset.univ.erase a)
    (fun b l => rowNormSq (blockMatrix A a b) l * uOfR (r b))
    (fun b _ l => mul_nonneg (rowNormSq_nonneg _ l) (le_of_lt (uOfR_pos (hr_pos b))))
  have hgeom_ge : gammaStar k * r a * uOfR (r a) ≤ (∏ l : Fin k, s a l) ^ (1 / (k : ℝ)) := by
    calc gammaStar k * r a * uOfR (r a)
        = gammaStar k * (r a * uOfR (r a)) := by ring
      _ = gammaStar k * ∑ b ∈ Finset.univ.erase a, modulusBlockPermMatrix A a b * uOfR (r b) := by
            rw [hbal a]
      _ = ∑ b ∈ Finset.univ.erase a, (gammaStar k * ‖(blockMatrix A a b).permanent‖) * uOfR (r b) :=
        by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ =>
              by unfold modulusBlockPermMatrix; ring
      _ ≤ ∑ b ∈ Finset.univ.erase a, (∏ l : Fin k,
        rowNormSq (blockMatrix A a b) l) ^ (1 / (k : ℝ)) * uOfR (r b) := by
            refine Finset.sum_le_sum fun b _ => ?_
            exact mul_le_mul_of_nonneg_right
              (pillar2_unified_bound hk (isContraction_of_posSemidef_diag_one hA hdiag a b))
              (le_of_lt (uOfR_pos (hr_pos b)))
      _ = ∑ b ∈ Finset.univ.erase a, (∏ l : Fin k, (rowNormSq (blockMatrix A a b) l *
        uOfR (r b))) ^ (1 / (k : ℝ)) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            have h1 : 0 ≤ ∏ l : Fin k, rowNormSq (blockMatrix A a b) l :=
              Finset.prod_nonneg fun l _ => rowNormSq_nonneg _ l
            have h2 : 0 ≤ uOfR (r b) := le_of_lt (uOfR_pos (hr_pos b))
            have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
            rw [Real.mul_rpow h1 (pow_nonneg h2 k), ← Real.rpow_natCast (uOfR (r b)) k,
              ← Real.rpow_mul h2, mul_one_div_cancel hk_pos.ne', Real.rpow_one]
      _ ≤ (∏ l : Fin k, s a l) ^ (1 / (k : ℝ)) := hholder
  -- Step 3: Pillar 1 monotonicity
  have ht1 : 0 < gammaStar k * r a * uOfR (r a) :=
    mul_pos (mul_pos (gammaStar_pos hk) (hr_pos a)) hu0
  have hmono := pillar1_mono_add hu0 hu1 ht1 hgeom_ge
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  exact le_trans (mul_le_mul_of_nonneg_left hmono hk_nn) hjensen

/-- Helper: deleting an isolated row/column `a` (where `C a b = 0` and `C b a = 0` for `b ≠ a`,
    `C a a = 1`) preserves the permanent of `C`. -/
lemma perm_eq_delete_isolated {m : ℕ} {C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {a : Fin (m + 1)} (hdiag : C a a = 1) (hrow : ∀ b, b ≠ a → C a b = 0) :
    C.permanent = (C.submatrix a.succAbove a.succAbove).permanent := by
  rw [Matrix.permanent]
  have hzero : ∀ σ : Equiv.Perm (Fin (m + 1)), σ a ≠ a → ∏ i : Fin (m + 1), C (σ i) i = 0 := by
    intro σ hne
    have hcol : σ.symm a ≠ a := fun h => hne (by simpa using congrArg σ h.symm)
    refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm a)) ?_
    simp [hrow _ hcol]
  have hfilt : ∑ σ : Equiv.Perm (Fin (m + 1)), ∏ i : Fin (m + 1), C (σ i) i =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 1)) => σ a = a),
        ∏ i : Fin (m + 1), C (σ i) i := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot => ?_
    exact hzero σ (by simpa using hnot)
  rw [hfilt, Matrix.permanent]
  -- Bijection between `Equiv.Perm (Fin m)` and `{σ : Perm (Fin (m + 1)) | σ a = a}` via
  -- `a.succAbove`
  let invSucc : ∀ (x : Fin (m + 1)), x ≠ a → Fin m := fun x h =>
    Classical.choose (Fin.exists_succAbove_eq h)
  have hinv : ∀ (x : Fin (m + 1)) (h : x ≠ a), a.succAbove (invSucc x h) = x := fun x h =>
    Classical.choose_spec (Fin.exists_succAbove_eq h)
  have hinv_succ : ∀ y : Fin m, invSucc (a.succAbove y) (Fin.succAbove_ne a y) = y := fun y =>
    a.succAbove_right_injective (hinv (a.succAbove y) (Fin.succAbove_ne a y))
  let liftFun : Equiv.Perm (Fin m) → Fin (m + 1) → Fin (m + 1) := fun τ x =>
    if h : x = a then a else a.succAbove (τ (invSucc x h))
  have hlift_inv : ∀ (τ : Equiv.Perm (Fin m)) (x : Fin (m + 1)),
      liftFun τ.symm (liftFun τ x) = x := by
    intro τ x
    by_cases h : x = a
    · subst h; simp [liftFun]
    · simp only [liftFun, h, ↓reduceDIte, Fin.succAbove_ne a, hinv_succ, Equiv.symm_apply_apply,
      hinv]
  let lift : Equiv.Perm (Fin m) → Equiv.Perm (Fin (m + 1)) := fun τ =>
    { toFun := liftFun τ
      invFun := liftFun τ.symm
      left_inv := hlift_inv τ
      right_inv := fun x => by simpa using hlift_inv τ.symm x }
  symm
  refine Finset.sum_bij (fun τ _ => lift τ) ?_ ?_ ?_ ?_
  · intro τ _; simp [lift, liftFun]
  · intro τ₁ _ τ₂ _ hEq
    ext y
    have h1 := congrArg (fun g : Equiv.Perm (Fin (m + 1)) => g (a.succAbove y)) hEq
    simp only [lift, Equiv.coe_fn_mk, liftFun, Fin.succAbove_ne a, ↓reduceDIte, hinv_succ] at h1
    exact congrArg Fin.val (a.succAbove_right_injective h1)
  · intro σ hσ
    have hσa : σ a = a := (Finset.mem_filter.mp hσ).2
    have hσ_ne : ∀ y : Fin m, σ (a.succAbove y) ≠ a := fun y h =>
      Fin.succAbove_ne a y (σ.injective (h.trans hσa.symm))
    let f : Fin m → Fin m := fun y => invSucc (σ (a.succAbove y)) (hσ_ne y)
    have hfinj : Function.Injective f := fun y₁ y₂ h =>
      a.succAbove_right_injective (σ.injective (by
        have h1 := congrArg a.succAbove h
        dsimp only [f] at h1
        rw [hinv _ (hσ_ne y₁), hinv _ (hσ_ne y₂)] at h1
        exact h1))
    let τ : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    refine ⟨τ, Finset.mem_univ _, ?_⟩
    ext x
    by_cases h : x = a
    · subst h; simp [lift, liftFun, hσa]
    · simp only [lift, Equiv.coe_fn_mk, liftFun, h, ↓reduceDIte, τ, Equiv.ofBijective_apply, f,
      hinv]
  · intro τ _
    rw [Fin.prod_univ_succAbove _ a]
    have hfix : lift τ a = a := by simp [lift, liftFun]
    rw [hfix, hdiag, one_mul]
    refine Finset.prod_congr rfl fun y _ => ?_
    simp only [Matrix.submatrix_apply, lift, Equiv.coe_fn_mk, liftFun, Fin.succAbove_ne a,
      ↓reduceDIte, hinv_succ]

/-- Symmetry of `modulusBlockPermMatrix A` for Hermitian PSD `A`. -/
lemma modulusBlockPermMatrix_symm {m k : ℕ}
    {A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ} (hA : A.PosSemidef) (a b : Fin m) :
    modulusBlockPermMatrix A a b = modulusBlockPermMatrix A b a := by
  have hG := (blockPermanentMatrix_posSemidef hA).isHermitian
  have h1 := congr_fun (congr_fun hG.eq a) b
  simp only [Matrix.conjTranspose_apply, blockPermanentMatrix] at h1
  unfold modulusBlockPermMatrix
  rw [← h1, norm_star]

lemma modulusBlockPermMatrix_diag_one {m k : ℕ}
    {A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ}
    (hdiag : ∀ a : Fin m, blockMatrix A a a = 1) (a : Fin m) :
    modulusBlockPermMatrix A a a = 1 := by
  simp [modulusBlockPermMatrix, hdiag a, Matrix.permanent_one]

/-- Strict Theorem B when every row of `C = |G|` has a positive off-diagonal entry. -/
theorem theoremB_normalized_strict_of_no_isolated
    (hLieb : LiebPermanentInequality)
    (hGauss : GaussianSubharmonicBound)
    (hAR : AnariRezaeiEntropyBound)
    {m k : ℕ} (hm : 1 ≤ m) (hk : 3 ≤ k)
    {A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ}
    (hA : A.PosSemidef) (hdiag : ∀ a : Fin m, blockMatrix A a a = 1)
    (hpos_deg : ∀ a : Fin m, 0 < ∑ b ∈ Finset.univ.erase a, modulusBlockPermMatrix A a b) :
    (modulusBlockPermMatrix A).permanent < A.permanent.re := by
  let C := modulusBlockPermMatrix A
  have hC_symm : ∀ a b, C a b = C b a := modulusBlockPermMatrix_symm hA
  have hC_nn : ∀ a b, 0 ≤ C a b := fun a b => norm_nonneg _
  have hC_diag : ∀ a, C a a = 1 := modulusBlockPermMatrix_diag_one hdiag
  obtain ⟨r, hr_pos, hbal⟩ := exists_balance_params hm hC_nn hpos_deg
  have hunit : ∀ i : Fin (m * k), A i i = 1 := by
    intro i
    let p := finProdFinEquiv.symm i
    have h1 := congr_fun (congr_fun (hdiag p.1) p.2) p.2
    simp only [blockMatrix, Matrix.one_apply_eq] at h1
    rwa [show (p.1, p.2) = p from Prod.mk.eta, Equiv.apply_symm_apply] at h1
  have hA_ge1 : 1 ≤ A.permanent.re := lieb_unit_diag_ge_one hLieb A hA hunit
  have hA_pos : 0 < A.permanent.re := by linarith
  have hC_ge1 : 1 ≤ C.permanent := by
    unfold Matrix.permanent
    have h1 : (1 : ℝ) = ∏ a : Fin m, C ((1 : Equiv.Perm (Fin m)) a) a := by simp [hC_diag]
    rw [h1]
    exact Finset.single_le_sum (f := fun σ : Equiv.Perm (Fin m) => ∏ a : Fin m, C (σ a) a)
      (fun σ _ => Finset.prod_nonneg fun a _ => hC_nn _ _)
      (Finset.mem_univ (1 : Equiv.Perm (Fin m)))
  have hC_pos : 0 < C.permanent := by linarith
  have hLB := block_gaussian_lower_bound hGauss (by omega : 2 ≤ k) hA hdiag hA_pos hr_pos hbal
  have hUB := hAR C hC_symm hC_nn hC_diag hpos_deg r hr_pos hbal
  have hstrict_sum :
      ∑ a : Fin m, (1 / 2 : ℝ) * Real.log (1 + (r a) ^ 2) <
        ∑ a : Fin m, (k : ℝ) * hFn (uOfR (r a) + gammaStar k * r a * uOfR (r a)) (uOfR (r a)) := by
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      fun a _ => scalar_gap_all_kge3 hk (hr_pos a)
  have hlog_lt : Real.log C.permanent < Real.log A.permanent.re := by linarith
  rwa [Real.log_lt_log_iff hC_pos hA_pos] at hlog_lt

/-- Induction on `m` stripping isolated blocks via Lieb's inequality for normalized Theorem B. -/
theorem theoremB_normalized_induction
    (hLieb : LiebPermanentInequality)
    (hGauss : GaussianSubharmonicBound)
    (hAR : AnariRezaeiEntropyBound)
    {k : ℕ} (hk : 3 ≤ k) :
    ∀ {m : ℕ} {A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ},
      A.PosSemidef → (∀ a : Fin m, blockMatrix A a a = 1) →
      (modulusBlockPermMatrix A).permanent ≤ A.permanent.re ∧
      ((∃ a b : Fin m, a ≠ b ∧ modulusBlockPermMatrix A a b ≠ 0) →
        (modulusBlockPermMatrix A).permanent < A.permanent.re) := by
  intro m
  induction m with
  | zero =>
    intro A _ _
    refine ⟨?_, ?_⟩
    · have : IsEmpty (Fin (0 * k)) := ⟨fun i => Fin.elim0 (Fin.cast (zero_mul k) i)⟩
      have h1 : A.permanent = 1 := by
        unfold Matrix.permanent
        rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (0 * k)))]
        · simp
        · intro σ _ hne; exact (hne (Equiv.ext fun i => isEmptyElim i)).elim
        · intro h; exact (h (Finset.mem_univ 1)).elim
      have h2 : (modulusBlockPermMatrix A).permanent = 1 := by
        unfold Matrix.permanent
        rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 0))]
        · simp
        · intro σ _ hne; exact (hne (Equiv.ext fun i => Fin.elim0 i)).elim
        · intro h; exact (h (Finset.mem_univ 1)).elim
      rw [h1, h2]; simp
    · rintro ⟨a, -⟩; exact Fin.elim0 a
  | succ m ih =>
    intro A hA hdiag
    let C := modulusBlockPermMatrix A
    by_cases hall : ∀ a : Fin (m + 1), 0 < ∑ b ∈ Finset.univ.erase a, C a b
    · have hlt := theoremB_normalized_strict_of_no_isolated hLieb hGauss hAR
        (by omega : 1 ≤ m + 1) hk hA hdiag hall
      exact ⟨le_of_lt hlt, fun _ => hlt⟩
    · push Not at hall
      rcases hall with ⟨a₀, ha₀⟩
      have hC_nn : ∀ a b, 0 ≤ C a b := fun _ _ => norm_nonneg _
      have hrow0 : ∀ b : Fin (m + 1), b ≠ a₀ → C a₀ b = 0 := by
        intro b hba
        have hsum0 : ∑ x ∈ Finset.univ.erase a₀, C a₀ x = 0 :=
          le_antisymm ha₀ (Finset.sum_nonneg fun x _ => hC_nn a₀ x)
        exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hC_nn a₀ x).mp hsum0 b
          (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩)
      have hC_eq : C.permanent = (modulusBlockPermMatrix (deleteBlock A a₀)).permanent := by
        have h1 := perm_eq_delete_isolated (C := C) (a := a₀)
          (modulusBlockPermMatrix_diag_one hdiag a₀) hrow0
        rw [h1]
        congr 1
        ext x y
        simp [C, modulusBlockPermMatrix, blockMatrix_deleteBlock]
      have hdel_psd := deleteBlock_posSemidef hA a₀
      have hdel_diag : ∀ x : Fin m, blockMatrix (deleteBlock A a₀) x x = 1 := fun x => by
        rw [blockMatrix_deleteBlock]; exact hdiag (a₀.succAbove x)
      have hlieb := lieb_deleteBlock_le hLieb hA hdiag a₀
      obtain ⟨ih_le, ih_strict⟩ := ih hdel_psd hdel_diag
      refine ⟨?_, ?_⟩
      · rw [hC_eq]; exact le_trans ih_le hlieb
      · rintro ⟨a, b, hab, hne⟩
        have ha_ne : a ≠ a₀ := fun h => by subst h; exact hne (hrow0 b hab.symm)
        have hb_ne : b ≠ a₀ := fun h => by
          subst h
          have hsym := modulusBlockPermMatrix_symm hA a b
          exact hne (hsym.trans (hrow0 a hab))
        obtain ⟨x, hx⟩ := Fin.exists_succAbove_eq ha_ne
        obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hb_ne
        have hxy : x ≠ y := fun h => hab (by rw [← hx, ← hy, h])
        have hne' : modulusBlockPermMatrix (deleteBlock A a₀) x y ≠ 0 := by
          simpa [modulusBlockPermMatrix, blockMatrix_deleteBlock, hx, hy] using hne
        rw [hC_eq]
        exact lt_of_lt_of_le (ih_strict ⟨x, y, hxy, hne'⟩) hlieb

/-- Helper: permanent of a diagonal matrix equals the product of its diagonal entries. -/
lemma permanent_eq_prod_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommSemiring R] {M : Matrix ι ι R} (hdiag : ∀ i j, i ≠ j → M i j = 0) :
    M.permanent = ∏ i : ι, M i i := by
  unfold Matrix.permanent
  rw [Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp
  · intro σ _ hne
    have hex : ∃ i : ι, σ i ≠ i := by
      by_contra hall; push Not at hall
      exact hne (Equiv.ext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hdiag _ _ hi)
  · intro h; exact (h (Finset.mem_univ 1)).elim

/-- Helper: when `k ≥ 1` and `A` has diagonal diagonal-blocks and is block-diagonal,
    `per(A) = per(G)`. -/
lemma perm_eq_of_isBlockDiagonal_hasDiagonalBlocks {m k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ}
    (hdiag : HasDiagonalBlocks A) (hbd : IsBlockDiagonal A) :
    A.permanent = (blockPermanentMatrix A).permanent := by
  have hA_diag : ∀ i j : Fin (m * k), i ≠ j → A i j = 0 := by
    intro i j hij
    let pi := finProdFinEquiv.symm i
    let pj := finProdFinEquiv.symm j
    have hi : finProdFinEquiv pi = i := finProdFinEquiv.apply_symm_apply i
    have hj : finProdFinEquiv pj = j := finProdFinEquiv.apply_symm_apply j
    by_cases h1 : pi.1 = pj.1
    · have h2 : pi.2 ≠ pj.2 := fun h2 => hij (by
        rw [← hi, ← hj]; congr 1; exact Prod.ext h1 h2)
      have := hdiag pi.1 pi.2 pj.2 h2
      unfold blockMatrix at this
      rw [← hi, ← hj, show pi = (pi.1, pi.2) from (Prod.mk.eta).symm,
          show pj = (pj.1, pj.2) from (Prod.mk.eta).symm, ← h1]
      exact this
    · have := congr_fun (congr_fun (hbd pi.1 pj.1 h1) pi.2) pj.2
      unfold blockMatrix at this
      rw [← hi, ← hj, show pi = (pi.1, pi.2) from (Prod.mk.eta).symm,
          show pj = (pj.1, pj.2) from (Prod.mk.eta).symm]
      exact this
  have hG_diag : ∀ a b : Fin m, a ≠ b → blockPermanentMatrix A a b = 0 := by
    intro a b hab
    unfold blockPermanentMatrix
    rw [hbd a b hab]
    exact permanent_eq_zero_of_row_zero (i₀ := ⟨0, hk⟩) fun _ => rfl
  rw [permanent_eq_prod_diag hA_diag, permanent_eq_prod_diag hG_diag]
  rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun a _ => ?_
  unfold blockPermanentMatrix
  rw [permanent_eq_prod_diag (hdiag a)]
  rfl

/-- **THEOREM B (Strong Modulus Marcus Block-Permanent Inequality for ALL `m ≥ 1, k ≥ 3`):**
    Let `A ∈ ℙ_{mk}` be any complex Hermitian PSD matrix of arbitrary rank whose `k × k`
    diagonal blocks `A_{aa}` are diagonal. Then
      `per(A) ≥ per([|per(A_{ab})|]) ≥ |per(G)| = per(G) ≥ 0`. -/
theorem theoremB_strong_modulus_marcus
    (hLieb : LiebPermanentInequality)
    (hGauss : GaussianSubharmonicBound)
    (hAR : AnariRezaeiEntropyBound)
    {m k : ℕ} (_hm : 1 ≤ m) (hk : 3 ≤ k)
    {A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ}
    (hA : A.PosSemidef) (hdiag : HasDiagonalBlocks A) :
    A.permanent.im = 0 ∧
    (blockPermanentMatrix A).permanent.im = 0 ∧
    0 ≤ (blockPermanentMatrix A).permanent.re ∧
    ‖(blockPermanentMatrix A).permanent‖ = (blockPermanentMatrix A).permanent.re ∧
    (blockPermanentMatrix A).permanent.re ≤ (modulusBlockPermMatrix A).permanent ∧
    (modulusBlockPermMatrix A).permanent ≤ A.permanent.re := by
  have hA_real := posSemidef_perm_real_nonneg hA
  have hmod := modulus_perm_ge_abs_perm hA
  refine ⟨hA_real.1, hmod.1, hmod.2.1, hmod.2.2.1, hmod.2.2.2, ?_⟩
  by_cases hpos : ∀ i : Fin (m * k), 0 < (A i i).re
  · obtain ⟨hA'_psd, hA'_blocks, hscale_pos, hA'_re, hC'_perm, -, -, -⟩ :=
      diag_normalize_block_diag hA hdiag hpos
    have hnorm := (theoremB_normalized_induction hLieb hGauss hAR hk hA'_psd hA'_blocks).1
    rw [hC'_perm, hA'_re] at hnorm
    exact le_of_mul_le_mul_left hnorm hscale_pos
  · push Not at hpos
    rcases hpos with ⟨i₀, hi₀⟩
    have h0 : (A i₀ i₀).re = 0 := le_antisymm hi₀ (posSemidef_diag_re_nonneg hA i₀)
    obtain ⟨hAp, hCp, -⟩ := zero_diag_reduction hA h0
    rw [hAp, hCp, Complex.zero_re]

/-- **THEOREM B (Full Equality Clause):**
    Under the hypotheses of Theorem B with positive definite diagonal blocks `A_{aa} ≻ 0`,
    `per(A) = per(G)` holds if and only if `A` is block-diagonal (`A = ⨁_a A_{aa}`). -/
theorem theoremB_equality_iff
    (hLieb : LiebPermanentInequality)
    (hGauss : GaussianSubharmonicBound)
    (hAR : AnariRezaeiEntropyBound)
    {m k : ℕ} (_hm : 1 ≤ m) (hk : 3 ≤ k)
    {A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ}
    (hA : A.PosSemidef) (hdiag : HasDiagonalBlocks A) (hpd : HasPosDefDiagBlocks A) :
    A.permanent.re = (blockPermanentMatrix A).permanent.re ↔ IsBlockDiagonal A := by
  constructor
  · intro heq
    have hpos : ∀ i : Fin (m * k), 0 < (A i i).re := posDef_diag_blocks_implies_diag_re_pos hpd
    obtain ⟨hA'_psd, hA'_blocks, hscale_pos, hA'_re, hC'_perm, hG'_re, hbd_iff, -⟩ :=
      diag_normalize_block_diag hA hdiag hpos
    rw [← hbd_iff]
    set d : Fin (m * k) → ℝ := fun i => (Real.sqrt (A i i).re)⁻¹
    set A' : Matrix (Fin (m * k)) (Fin (m * k)) ℂ :=
      Matrix.of fun i j => (d i : ℂ) * A i j * (d j : ℂ)
    have hA'_eq_G' : A'.permanent.re = (blockPermanentMatrix A').permanent.re := by
      rw [hA'_re, hG'_re, heq]
    have hmod' := modulus_perm_ge_abs_perm hA'_psd
    have hnorm := theoremB_normalized_induction hLieb hGauss hAR hk hA'_psd hA'_blocks
    have hC'_eq : (modulusBlockPermMatrix A').permanent = A'.permanent.re :=
      le_antisymm hnorm.1 (hA'_eq_G' ▸ hmod'.2.2.2)
    have hoff_perm0 : ∀ a b : Fin m, a ≠ b → modulusBlockPermMatrix A' a b = 0 := by
      intro a b hab
      by_contra hne
      have hlt := hnorm.2 ⟨a, b, hab, hne⟩
      linarith
    have hG'_one : blockPermanentMatrix A' = 1 := by
      ext a b
      simp only [Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp [blockPermanentMatrix, hA'_blocks a, Matrix.permanent_one]
      · rw [ite_eq_right hab]
        exact norm_eq_zero.mp (hoff_perm0 a b hab)
    have hA'_perm_one : A'.permanent.re = 1 := by
      rw [hA'_eq_G', hG'_one, Matrix.permanent_one, Complex.one_re]
    -- If any off-diagonal entry of `A'` were nonzero, `2 × 2` Lieb gives `per(A') > 1`,
    -- contradiction!
    intro a b hab
    ext u v
    by_contra hne
    have hunit : ∀ i : Fin (m * k), A' i i = 1 := by
      intro i
      let p := finProdFinEquiv.symm i
      have h1 := congr_fun (congr_fun (hA'_blocks p.1) p.2) p.2
      simp only [blockMatrix, Matrix.one_apply_eq] at h1
      rwa [show (p.1, p.2) = p from Prod.mk.eta, Equiv.apply_symm_apply] at h1
    have hij : finProdFinEquiv (a, u) ≠ finProdFinEquiv (b, v) := fun h =>
      hab (congrArg Prod.fst (finProdFinEquiv.injective h))
    have hgt1 := lieb_2x2_strict_of_offdiag_ne_zero hLieb hA'_psd hunit hij hne
    linarith
  · intro hbd
    rw [perm_eq_of_isBlockDiagonal_hasDiagonalBlocks (by omega) hdiag hbd]


end MarcusDiagonal

end

end Papers.marcus_diagonal_kge3
