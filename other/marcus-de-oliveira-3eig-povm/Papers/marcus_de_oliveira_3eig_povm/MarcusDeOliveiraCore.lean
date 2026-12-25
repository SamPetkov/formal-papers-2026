module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "The Complete 3 x 3 Three-Outcome POVM Minor Polytope, All (r_1, r_2, r_3) x (N
- 3, 1, 1, 1)
Complex Normal Marcus-de Oliveira Conjecture, and Universal m-Way Projection-DPP Dominance",
Hexagon 2612.01995v1 (2026), https://hexagonmath.org/2612.01995v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/marcus-de-oliveira-3eig-povm-lean/tree/567b8a38ae443b364d07a65a067eb681b2d32572
Changes: ported to Lean 4 v4.37.0 and PaperLib module layout under
Papers.marcus_de_oliveira_3eig_povm,
removed set_option directives, and split large modules to satisfy the 1,500-line file limit.
-/

public import Papers.marcus_de_oliveira_3eig_povm.OrbitProofs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# General `k ≤ 3` POVM extension, support vanishing, and unitary Theorem 5B

Extends `POVM(3, 3)` to `k ≤ 3`, proves the Gram-rank support-vanishing theorem, compressed
POVM weight construction, and unitary forms of Theorem 5B
(`marcus_de_oliveira_three_eig_N_minus_3`).
-/

namespace Papers.marcus_de_oliveira_3eig_povm

@[expose] public section

open scoped Matrix BigOperators ComplexOrder

noncomputable section

namespace MarcusDeOliveira3Eig


/-! ### Section 1: General `k × k` 3-Outcome POVM Definitions & `k ≤ 3` Extension -/

/-- A `k × k` complex 3-outcome POVM: three PSD matrices summing to `I_k`. -/
def IsPOVMk3 {k : ℕ} (A : Fin 3 → Matrix (Fin k) (Fin k) ℂ) : Prop :=
  (∀ a : Fin 3, (A a).PosSemidef) ∧ A 0 + A 1 + A 2 = 1

/-- The `POVM(k, 3)` polynomial convex-hull property for a `k × k` 3-outcome POVM `A`. -/
def HasPOVMk3Weights {k : ℕ} (A : Fin 3 → Matrix (Fin k) (Fin k) ℂ) : Prop :=
  ∃ W : (Fin k → Fin 3) → ℝ,
    (∀ c, 0 ≤ W c) ∧
    (∑ c : Fin k → Fin 3, W c = 1) ∧
    ∀ (x : Fin 3 → ℂ) (β : Fin k → ℂ),
      (x 0 • A 0 + x 1 • A 1 + x 2 • A 2 + Matrix.diagonal β).det =
        ∑ c : Fin k → Fin 3, (W c : ℂ) * ∏ j : Fin k, (x (c j) + β j)

/-- Universal `POVM(k, 3)` property for dimension `k`. -/
def POVMk3Holds (k : ℕ) : Prop :=
  ∀ A : Fin 3 → Matrix (Fin k) (Fin k) ℂ, IsPOVMk3 A → HasPOVMk3Weights A

/-- **Theorem 5A repackaged:** `POVM(3, 3)` holds universally. -/
theorem povm3_holds : POVMk3Holds 3 := by
  intro A hA
  have h3 : POVM3.IsPOVM3 (A 0) (A 1) (A 2) := ⟨hA.1 0, hA.1 1, hA.1 2, hA.2⟩
  exact POVM3.povm3_poly_identity h3

/-- Helper: `det (1 + X * Y) = det (1 + Y * X)` (Weinstein–Aronszajn identity). -/
lemma det_one_add_mul_comm {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℂ) (Y : Matrix n m ℂ) :
    (1 + X * Y).det = (1 + Y * X).det := by
  have h1 : Matrix.fromBlocks (1 : Matrix m m ℂ) X 0 (1 : Matrix n n ℂ) *
      Matrix.fromBlocks (1 : Matrix m m ℂ) (-X) Y (1 : Matrix n n ℂ) =
      Matrix.fromBlocks (1 + X * Y) 0 Y 1 := by
    simp [Matrix.fromBlocks_multiply]
  have h2 : Matrix.fromBlocks (1 : Matrix m m ℂ) (-X) Y (1 : Matrix n n ℂ) *
      Matrix.fromBlocks (1 : Matrix m m ℂ) X 0 (1 : Matrix n n ℂ) =
      Matrix.fromBlocks 1 0 Y (1 + Y * X) := by
    simp [Matrix.fromBlocks_multiply, add_comm]
  have hd1 := congrArg Matrix.det h1
  have hd2 := congrArg Matrix.det h2
  simp only [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, one_mul, mul_one] at hd1 hd2
  exact hd1.symm.trans hd2

/-! ### Section 2: Critical Support-Vanishing Theorem (`r_a < k`) -/

/-- **Support-Vanishing Theorem:** If `A a = Uᴴ * U` factors through `ℂ^r` (`U : r × k`) and
nonnegative weights `W` satisfy the `POVM(k, 3)` polynomial identity, then `W c = 0` for EVERY
coloring `c : Fin k → Fin 3` assigning color `a` to strictly more than `r` positions! -/
theorem support_vanishing_of_gram_rank {k r : ℕ}
    {A : Fin 3 → Matrix (Fin k) (Fin k) ℂ}
    {W : (Fin k → Fin 3) → ℝ}
    (hW_nn : ∀ c, 0 ≤ W c)
    (hpoly : ∀ (x : Fin 3 → ℂ) (β : Fin k → ℂ),
      (x 0 • A 0 + x 1 • A 1 + x 2 • A 2 + Matrix.diagonal β).det =
        ∑ c : Fin k → Fin 3, (W c : ℂ) * ∏ j : Fin k, (x (c j) + β j))
    (a : Fin 3) (U : Matrix (Fin r) (Fin k) ℂ) (hAa : A a = Uᴴ * U)
    (c : Fin k → Fin 3) (hgt : r < (Finset.univ.filter fun j : Fin k => c j = a).card) :
    W c = 0 := by
  set J : Finset (Fin k) := Finset.univ.filter fun j : Fin k => c j = a
  set eJ := J.orderIsoOfFin rfl
  -- Linear map `L : (Fin J.card → ℂ) → (Fin r → ℂ)` given by restricting columns of `U` to `J`
  let L : (Fin J.card → ℂ) →ₗ[ℂ] (Fin r → ℂ) :=
    { toFun := fun x i => ∑ t : Fin J.card, U i (eJ t).val * x t
      map_add' := fun x y => by
        funext i; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun s x => by
        funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring }
  have hnotinj : ¬ Function.Injective L := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fin_fun] at hle
    omega
  have hex_x : ∃ x : Fin J.card → ℂ, x ≠ 0 ∧ L x = 0 := by
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨x₁, x₂, hLx, hne⟩ := hnotinj
    refine ⟨x₁ - x₂, sub_ne_zero.mpr hne, ?_⟩
    rw [map_sub, hLx, sub_self]
  obtain ⟨x, hx_ne, hLx⟩ := hex_x
  -- Lift `x` by zero-padding outside `J` to `v : Fin k → ℂ`
  let v : Fin k → ℂ := fun j => if hj : j ∈ J then x (eJ.symm ⟨j, hj⟩) else 0
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hx_ne
    funext t
    have ht := congrFun hv0 (eJ t).val
    simp only [v, (eJ t).property, ↓reduceDIte, Pi.zero_apply] at ht
    rw [Subtype.eta, OrderIso.symm_apply_apply] at ht
    exact ht
  have hUv : U.mulVec v = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hfilt : ∑ j : Fin k, U i j * v j = ∑ j ∈ J, U i j * v j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ J) fun j _ hj => ?_
      simp [v, hj]
    rw [hfilt, ← Finset.sum_coe_sort J (fun j => U i j * v j)]
    have heqv := Fintype.sum_equiv eJ.toEquiv
      (fun t : Fin J.card => U i (eJ t).val * x t)
      (fun y : J => U i y.val * v y.val)
      (fun t => by simp [v, (eJ t).property])
    rw [← heqv]
    exact congrFun hLx i
  let xvec : Fin 3 → ℂ := fun b => if b = a then 1 else 0
  let βvec : Fin k → ℂ := fun j => if j ∈ J then 0 else 1
  have hmat_eq : xvec 0 • A 0 + xvec 1 • A 1 + xvec 2 • A 2 + Matrix.diagonal βvec =
      A a + Matrix.diagonal βvec := by
    fin_cases a <;> simp [xvec]
  have hker : (A a + Matrix.diagonal βvec).mulVec v = 0 := by
    rw [Matrix.add_mulVec, hAa, ← Matrix.mulVec_mulVec, hUv, Matrix.mulVec_zero, zero_add]
    funext j
    simp only [Matrix.mulVec_diagonal, βvec, v, Pi.zero_apply]
    by_cases hj : j ∈ J <;> simp [hj]
  have hdet0 : (A a + Matrix.diagonal βvec).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hker⟩
  have hspec := hpoly xvec βvec
  rw [hmat_eq, hdet0] at hspec
  -- Every term on the RHS is a real nonnegative number; the `c`-term is `W c * 1 = W c`!
  let valR : (Fin k → Fin 3) → ℝ := fun c' =>
    ∏ j : Fin k, ((if c' j = a then (1 : ℝ) else 0) + (if j ∈ J then 0 else 1))
  have hval_cast : ∀ c' : Fin k → Fin 3,
      ∏ j : Fin k, (xvec (c' j) + βvec j) = (valR c' : ℂ) := by
    intro c'
    dsimp only [valR, xvec, βvec]
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases h1 : c' j = a <;> by_cases h2 : j ∈ J <;> simp [h1, h2]
  have hval_nn : ∀ c' : Fin k → Fin 3, 0 ≤ valR c' := fun c' =>
    Finset.prod_nonneg fun j _ => by
      by_cases h1 : c' j = a <;> by_cases h2 : j ∈ J <;> simp [h1, h2]
  have hval_c : valR c = 1 := by
    dsimp only [valR]
    refine Finset.prod_eq_one fun j _ => ?_
    by_cases h1 : c j = a
    · have hj : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩
      simp [h1, hj]
    · have hj : j ∉ J := fun h => h1 (Finset.mem_filter.mp h).2
      simp [h1, hj]
  have hsum_zero : ∑ c' : Fin k → Fin 3, W c' * valR c' = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero, Complex.ofReal_sum]
    symm
    calc (0 : ℂ) = ∑ c' : Fin k → Fin 3, (W c' : ℂ) * ∏ j : Fin k, (xvec (c' j) + βvec j) := hspec
      _ = ∑ c' : Fin k → Fin 3, ((W c' * valR c' : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun c' _ => by rw [hval_cast, Complex.ofReal_mul]
  have hterm0 : W c * valR c = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun c' _ => mul_nonneg (hW_nn c') (hval_nn c')).mp
      hsum_zero c (Finset.mem_univ c)
  simpa [hval_c] using hterm0

/-- Helper: padding a `k × k` (`k ≤ 3`) 3-outcome POVM to `3 × 3` preserves PSD. -/
private lemma padPOVM3_psd {k : ℕ} (hk : k ≤ 3) {A : Fin 3 → Matrix (Fin k) (Fin k) ℂ}
    (hA : IsPOVMk3 A) (a : Fin 3) :
    Matrix.PosSemidef (fun (i j : Fin 3) =>
      if hi : i.val < k then
        if hj : j.val < k then A a ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else if a = 0 ∧ i = j then 1 else 0 : Matrix (Fin 3) (Fin 3) ℂ) := by
  let padMat : Matrix (Fin 3) (Fin 3) ℂ := fun i j =>
    if hi : i.val < k then
      if hj : j.val < k then A a ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if a = 0 ∧ i = j then 1 else 0
  change padMat.PosSemidef
  rw [POVM3.posSemidef_iff_herm_quad_re]
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply]
    dsimp only [padMat]
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · simp only [hi, hj, ↓reduceDIte]
      have hh := congrFun (congrFun (hA.1 a).isHermitian ⟨i.val, hi⟩) ⟨j.val, hj⟩
      simpa [Matrix.conjTranspose_apply] using hh
    · simp [hi, hj, show j ≠ i from fun h => hj (h ▸ hi)]
    · simp [hi, hj, show i ≠ j from fun h => hi (h ▸ hj)]
    · by_cases hij : i = j
      · subst hij; by_cases ha0 : a = 0 <;> simp [hi, ha0]
      · simp [hi, hj, hij, Ne.symm hij]
  · let v' : Fin k → ℂ := fun t => v ⟨t.val, by omega⟩
    have hquad : star v ⬝ᵥ padMat.mulVec v =
        star v' ⬝ᵥ (A a).mulVec v' +
        (if a = 0 then ∑ i ∈ Finset.univ.filter (fun i : Fin 3 => ¬ i.val < k),
          (Complex.normSq (v i) : ℂ) else 0) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, padMat]
      have hsplit : ∀ i : Fin 3,
          star (v i) * ∑ j : Fin 3,
            (if hi : i.val < k then
              if hj : j.val < k then A a ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
            else if a = 0 ∧ i = j then 1 else 0) * v j =
          (if hi : i.val < k then
            star (v i) * ∑ t : Fin k, A a ⟨i.val, hi⟩ t * v' t
          else if a = 0 then (Complex.normSq (v i) : ℂ) else 0) := by
        intro i
        by_cases hi : i.val < k
        · simp only [hi, ↓reduceDIte]
          congr 1
          have hsum_j :
              ∑ j : Fin 3,
                (if hj : j.val < k then A a ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0) * v j =
              ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => j.val < k),
                (if hj : j.val < k then A a ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0) * v j := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
            have hj' : ¬ j.val < k := by simpa using hj
            simp [hj']
          rw [hsum_j]
          symm
          refine Finset.sum_bij (fun (t : Fin k) _ => (⟨t.val, by omega⟩ : Fin 3))
            (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩)
            (fun t₁ _ t₂ _ h => Fin.ext (congrArg (Fin.val : Fin 3 → ℕ) h))
            (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun t _ => by simp [t.isLt, v'])
        · simp only [hi, ↓reduceDIte]
          by_cases ha0 : a = 0
          · simp only [ha0, true_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
              Finset.mem_univ, ↓reduceIte]
            rw [Complex.star_def, mul_comm, Complex.mul_conj]
          · simp [ha0]
      simp_rw [hsplit]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 3 => i.val < k)]
      congr 1
      · symm
        refine Finset.sum_bij (fun (t : Fin k) _ => (⟨t.val, by omega⟩ : Fin 3))
          (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩)
          (fun t₁ _ t₂ _ h => Fin.ext (congrArg (Fin.val : Fin 3 → ℕ) h))
          (fun i hi => ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun t _ => by simp [t.isLt, v'])
      · by_cases ha0 : a = 0
        · simp only [ha0, ↓reduceIte]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' : ¬ i.val < k := (Finset.mem_filter.mp hi).2
          simp [hi']
        · simp only [ha0, ↓reduceIte]
          refine Finset.sum_eq_zero fun i hi => ?_
          have hi' : ¬ i.val < k := (Finset.mem_filter.mp hi).2
          simp [hi']
    rw [hquad, Complex.add_re]
    have h1 : 0 ≤ (star v' ⬝ᵥ (A a).mulVec v').re :=
      POVM3.posSemidef_quad_re_nonneg (hA.1 a) v'
    have h2 : 0 ≤ (if a = 0 then ∑ i ∈ Finset.univ.filter (fun i : Fin 3 => ¬ i.val < k),
          (Complex.normSq (v i) : ℂ) else 0).re := by
      by_cases ha0 : a = 0
      · simp only [ha0, ↓reduceIte, POVM3.re_sum, Complex.ofReal_re]
        exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
      · simp [ha0]
    linarith

/-- **Padding `k ≤ 3` to `3 × 3`:** `POVM(k, 3)` holds for ALL `k ≤ 3` (`k = 0, 1, 2, 3`)! -/
theorem povmk_holds_of_le_three {k : ℕ} (hk : k ≤ 3) : POVMk3Holds k := by
  intro A hA
  let padMat : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := fun a i j =>
    if hi : i.val < k then
      if hj : j.val < k then A a ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if a = 0 ∧ i = j then 1 else 0
  have hpad_psd : ∀ a : Fin 3, (padMat a).PosSemidef := fun a => padPOVM3_psd hk hA a
  have hpad_sum : padMat 0 + padMat 1 + padMat 2 = 1 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.one_apply]
    dsimp only [padMat]
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · simp only [hi, hj, ↓reduceDIte]
      have hs := congrFun (congrFun hA.2 ⟨i.val, hi⟩) ⟨j.val, hj⟩
      simp only [Matrix.add_apply, Matrix.one_apply] at hs
      have hiff : (⟨i.val, hi⟩ : Fin k) = ⟨j.val, hj⟩ ↔ i = j := by
        constructor <;> intro h <;> exact Fin.ext (by simpa using congrArg Fin.val h)
      simpa [hiff] using hs
    · simp [hi, hj, show i ≠ j from fun h => hj (h ▸ hi)]
    · simp [hi, show i ≠ j from fun h => hi (h ▸ hj)]
    · by_cases hij : i = j <;> simp [hi, hj, hij]
  obtain ⟨W3, hW3_nn, hW3_sum, hW3_poly⟩ := povm3_holds padMat ⟨hpad_psd, hpad_sum⟩
  have hW3_zero : ∀ c3 : Fin 3 → Fin 3, (∃ j : Fin 3, ¬ j.val < k ∧ c3 j ≠ 0) → W3 c3 = 0 := by
    intro c3 ⟨j₀, hj₀, hne0⟩
    let xvec : Fin 3 → ℂ := ![0, 1, 1]
    let βvec : Fin 3 → ℂ := fun j => if j = j₀ then 0 else 1
    have hrow0 : ∀ l : Fin 3, (xvec 0 • padMat 0 + xvec 1 • padMat 1 + xvec 2 • padMat 2 +
        Matrix.diagonal βvec) j₀ l = 0 := by
      intro l
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      simp only [xvec, βvec, padMat, hj₀, ↓reduceDIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add]
      by_cases hl : j₀ = l <;> simp [hl]
    have hdet0 : (xvec 0 • padMat 0 + xvec 1 • padMat 1 + xvec 2 • padMat 2 +
        Matrix.diagonal βvec).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero j₀ hrow0
    have hspec := hW3_poly xvec βvec
    rw [hdet0] at hspec
    let valR : (Fin 3 → Fin 3) → ℝ := fun c' =>
      ∏ j : Fin 3, ((if c' j = 0 then (0 : ℝ) else 1) + (if j = j₀ then 0 else 1))
    have hvc : ∀ c' : Fin 3 → Fin 3,
        ∏ j : Fin 3, (xvec (c' j) + βvec j) = (valR c' : ℂ) := by
      intro c'; dsimp only [valR, xvec, βvec]; rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      generalize c' j = b
      fin_cases b <;> by_cases hj : j = j₀ <;> simp [hj]
    have hvn : ∀ c' : Fin 3 → Fin 3, 0 ≤ valR c' := fun c' =>
      Finset.prod_nonneg fun j _ => by split_ifs <;> norm_num
    have hvpos : 0 < valR c3 :=
      Finset.prod_pos fun j _ => by
        by_cases hj : j = j₀
        · subst hj; simp [hne0]
        · split_ifs <;> norm_num
    have hsum0 : ∑ c' : Fin 3 → Fin 3, W3 c' * valR c' = 0 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_zero, Complex.ofReal_sum]
      symm
      calc (0 : ℂ)
          = ∑ c' : Fin 3 → Fin 3, (W3 c' : ℂ) * ∏ j : Fin 3, (xvec (c' j) + βvec j) := hspec
        _ = ∑ c' : Fin 3 → Fin 3, ((W3 c' * valR c' : ℝ) : ℂ) :=
            Finset.sum_congr rfl fun c' _ => by rw [hvc, Complex.ofReal_mul]
    have ht0 : W3 c3 * valR c3 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun c' _ => mul_nonneg (hW3_nn c') (hvn c')).mp
        hsum0 c3 (Finset.mem_univ c3)
    exact (mul_eq_zero.mp ht0).resolve_right (ne_of_gt hvpos)
  let extC : (Fin k → Fin 3) → (Fin 3 → Fin 3) := fun c j =>
    if hj : j.val < k then c ⟨j.val, hj⟩ else 0
  have hext_inj : Function.Injective extC := by
    intro c₁ c₂ heq
    funext t
    have h := congrFun heq ⟨t.val, by omega⟩
    simpa [extC, t.isLt] using h
  let W : (Fin k → Fin 3) → ℝ := fun c => W3 (extC c)
  have hsum_restrict : ∀ f : (Fin 3 → Fin 3) → ℂ,
      (∑ c3 : Fin 3 → Fin 3, (W3 c3 : ℂ) * f c3) =
        ∑ c : Fin k → Fin 3, (W c : ℂ) * f (extC c) := by
    intro f
    have hsupp : ∑ c3 : Fin 3 → Fin 3, (W3 c3 : ℂ) * f c3 =
        ∑ c3 ∈ Finset.univ.image extC, (W3 c3 : ℂ) * f c3 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun c3 _ hc3 => ?_
      have hbad : ∃ j : Fin 3, ¬ j.val < k ∧ c3 j ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hc3
        refine Finset.mem_image.mpr ⟨fun t => c3 ⟨t.val, by omega⟩, Finset.mem_univ _, ?_⟩
        funext j
        by_cases hj : j.val < k
        · simp [extC, hj]
        · simp [extC, hj, hall j (Nat.le_of_not_lt hj)]
      simp [hW3_zero c3 hbad]
    rw [hsupp, Finset.sum_image (fun _ _ _ _ h => hext_inj h)]
  refine ⟨W, fun c => hW3_nn _, ?_, ?_⟩
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one]
    have h1 := hsum_restrict (fun _ => 1)
    simp only [mul_one] at h1
    rw [← h1, ← Complex.ofReal_sum, hW3_sum, Complex.ofReal_one]
  · intro x β
    let β3 : Fin 3 → ℂ := fun j => if hj : j.val < k then β ⟨j.val, hj⟩ else 1 - x 0
    have hspec := hW3_poly x β3
    rw [hsum_restrict] at hspec
    have hrhs : ∀ c : Fin k → Fin 3,
        ∏ j : Fin 3, (x (extC c j) + β3 j) = ∏ t : Fin k, (x (c t) + β t) := by
      intro c
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin 3 => j.val < k)]
      have h2 :
          ∏ j ∈ Finset.univ.filter (fun j : Fin 3 => ¬ j.val < k),
            (x (extC c j) + β3 j) = 1 := by
        refine Finset.prod_eq_one fun j hj => ?_
        have hj' : ¬ j.val < k := (Finset.mem_filter.mp hj).2
        simp [extC, β3, hj']
      rw [h2, mul_one]
      symm
      refine Finset.prod_bij (fun (t : Fin k) _ => (⟨t.val, by omega⟩ : Fin 3))
        (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩)
        (fun t₁ _ t₂ _ h => Fin.ext (congrArg (Fin.val : Fin 3 → ℕ) h))
        (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun t _ => by simp [extC, β3, t.isLt])
    simp_rw [hrhs] at hspec
    let M3 : Matrix (Fin 3) (Fin 3) ℂ :=
      x 0 • padMat 0 + x 1 • padMat 1 + x 2 • padMat 2 + Matrix.diagonal β3
    let Mk : Matrix (Fin k) (Fin k) ℂ :=
      x 0 • A 0 + x 1 • A 1 + x 2 • A 2 + Matrix.diagonal β
    have hdet_eq : M3.det = Mk.det := by
      let e : Fin k ⊕ Fin (3 - k) ≃ Fin 3 :=
        (finSumFinEquiv (m := k) (n := 3 - k)).trans (finCongr (by omega))
      rw [← Matrix.det_reindex_self e.symm M3]
      have hblk : Matrix.reindex e.symm e.symm M3 = Matrix.fromBlocks Mk 0 0 1 := by
        ext p q
        cases p with
        | inl i =>
          cases q with
          | inl j =>
            have hi : (e (Sum.inl i)).val = i.val := by simp [e]
            have hj : (e (Sum.inl j)).val = j.val := by simp [e]
            have hil : (e (Sum.inl i)).val < k := by omega
            have hjl : (e (Sum.inl j)).val < k := by omega
            have hij : e (Sum.inl i) = e (Sum.inl j) ↔ i = j := by simp
            simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
              Matrix.fromBlocks_apply₁₁, M3, Mk, Matrix.add_apply, Matrix.smul_apply,
              Matrix.diagonal_apply, smul_eq_mul]
            simp only [padMat, β3, hil, hjl, ↓reduceDIte, hij]
            have hfi : (⟨(e (Sum.inl i)).val, hil⟩ : Fin k) = i := Fin.ext hi
            have hfj : (⟨(e (Sum.inl j)).val, hjl⟩ : Fin k) = j := Fin.ext hj
            simp [hfi, hfj]
          | inr j =>
            have hil : (e (Sum.inl i)).val < k := by simp [e]
            have hjl : ¬ (e (Sum.inr j)).val < k := by simp [e]
            have hne : e (Sum.inl i) ≠ e (Sum.inr j) := fun h => Sum.inl_ne_inr (e.injective h)
            simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
              Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, M3, Matrix.add_apply, Matrix.smul_apply,
              Matrix.diagonal_apply, smul_eq_mul]
            simp only [padMat, hil, hjl, ↓reduceDIte, hne, ↓reduceIte, mul_zero, add_zero]
        | inr i =>
          cases q with
          | inl j =>
            have hil : ¬ (e (Sum.inr i)).val < k := by simp [e]
            have hne : e (Sum.inr i) ≠ e (Sum.inl j) := fun h => Sum.inr_ne_inl (e.injective h)
            simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
              Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, M3, Matrix.add_apply, Matrix.smul_apply,
              Matrix.diagonal_apply, smul_eq_mul]
            simp only [padMat, hil, ↓reduceDIte, hne, and_false, ↓reduceIte, mul_zero, add_zero]
          | inr j =>
            have hil : ¬ (e (Sum.inr i)).val < k := by simp [e]
            have hij : e (Sum.inr i) = e (Sum.inr j) ↔ i = j := by simp
            simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
              Matrix.fromBlocks_apply₂₂, Matrix.one_apply, M3, Matrix.add_apply,
              Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
            simp only [padMat, β3, hil, ↓reduceDIte, hij]
            by_cases h : i = j <;> simp [h]
      rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    exact hdet_eq.symm.trans hspec

/-! ### Section 3: Compressed `k × k` POVM, Matrix Determinant Lemma, and Continuity Extension -/

/-- The `k × k` compressed 3-outcome POVM `(Eᴴ P₀ E, Eᴴ P₁ E, Eᴴ P₂ E)` extracted from
an `N × N` unitary `U`, a 3-coloring `color : Fin N → Fin 3` of rows, and `k` distinguished
columns `B_idx : Fin k ↪ Fin N`. -/
def compressedPOVM {N k : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
    (color : Fin N → Fin 3) (B_idx : Fin k ↪ Fin N) : Fin 3 → Matrix (Fin k) (Fin k) ℂ :=
  fun a j₁ j₂ =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin N => color i = a),
      star (U i (B_idx j₁)) * U i (B_idx j₂)

/-- Gram factor `U_a : Matrix (Fin r_a) (Fin k) ℂ` of `compressedPOVM U color B_idx a`. -/
def compressedGram {N k : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
    (color : Fin N → Fin 3) (B_idx : Fin k ↪ Fin N) (a : Fin 3) :
    Matrix (Fin (Finset.univ.filter (fun i : Fin N => color i = a)).card) (Fin k) ℂ :=
  let Sa := Finset.univ.filter (fun i : Fin N => color i = a)
  fun t j => U ((Sa.orderIsoOfFin rfl t).val) (B_idx j)

lemma compressedPOVM_eq_gram {N k : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
    (color : Fin N → Fin 3) (B_idx : Fin k ↪ Fin N) (a : Fin 3) :
    compressedPOVM U color B_idx a =
      (compressedGram U color B_idx a)ᴴ * compressedGram U color B_idx a := by
  ext j₁ j₂
  set Sa := Finset.univ.filter (fun i : Fin N => color i = a)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  dsimp only [compressedPOVM, compressedGram]
  rw [← Finset.sum_coe_sort Sa (fun i => star (U i (B_idx j₁)) * U i (B_idx j₂))]
  exact (Fintype.sum_equiv (Sa.orderIsoOfFin rfl).toEquiv _ _ fun _ => rfl).symm

lemma compressedPOVM_isPOVM {N k : ℕ} {U : Matrix (Fin N) (Fin N) ℂ} (hU : U * Uᴴ = 1)
    (color : Fin N → Fin 3) (B_idx : Fin k ↪ Fin N) :
    IsPOVMk3 (compressedPOVM U color B_idx) := by
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
  refine ⟨fun a => ?_, ?_⟩
  · rw [compressedPOVM_eq_gram]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  · ext j₁ j₂
    simp only [Matrix.add_apply, Matrix.one_apply, compressedPOVM]
    have hsum_all :
        (∑ i ∈ Finset.univ.filter (fun i : Fin N => color i = 0),
          star (U i (B_idx j₁)) * U i (B_idx j₂)) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin N => color i = 1),
          star (U i (B_idx j₁)) * U i (B_idx j₂)) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin N => color i = 2),
          star (U i (B_idx j₁)) * U i (B_idx j₂)) =
        ∑ i : Fin N, star (U i (B_idx j₁)) * U i (B_idx j₂) := by
      have hpart : ∀ i : Fin N,
          (if color i = 0 then star (U i (B_idx j₁)) * U i (B_idx j₂) else 0) +
          (if color i = 1 then star (U i (B_idx j₁)) * U i (B_idx j₂) else 0) +
          (if color i = 2 then star (U i (B_idx j₁)) * U i (B_idx j₂) else 0) =
          star (U i (B_idx j₁)) * U i (B_idx j₂) := fun i => by
        generalize color i = b; fin_cases b <;> simp
      simp only [Finset.sum_filter, ← Finset.sum_add_distrib, hpart]
    rw [hsum_all]
    have hentry := congrFun (congrFun hU' (B_idx j₁)) (B_idx j₂)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hentry
    have hiff : B_idx j₁ = B_idx j₂ ↔ j₁ = j₂ := B_idx.injective.eq_iff
    simpa [hiff] using hentry

/-- The full `N`-tuple of `B`-eigenvalues given bulk value `μ₀` and `k` distinguished values `μ`
placed at positions `B_idx : Fin k ↪ Fin N`. -/
def fullBSpec {N k : ℕ} (B_idx : Fin k ↪ Fin N) (μ₀ : ℂ) (μ : Fin k → ℂ) : Fin N → ℂ :=
  fun l => if h : ∃ j : Fin k, B_idx j = l then μ (Classical.choose h) else μ₀

lemma fullBSpec_apply_mem {N k : ℕ} (B_idx : Fin k ↪ Fin N) (μ₀ : ℂ) (μ : Fin k → ℂ) (j : Fin k) :
    fullBSpec B_idx μ₀ μ (B_idx j) = μ j := by
  have hex : ∃ t : Fin k, B_idx t = B_idx j := ⟨j, rfl⟩
  simp only [fullBSpec, hex, ↓reduceDIte]
  congr 1
  exact B_idx.injective (Classical.choose_spec hex)

lemma fullBSpec_apply_notMem {N k : ℕ} (B_idx : Fin k ↪ Fin N) (μ₀ : ℂ) (μ : Fin k → ℂ)
    {l : Fin N} (hl : l ∉ Finset.univ.image B_idx) :
    fullBSpec B_idx μ₀ μ l = μ₀ := by
  have hnex : ¬ ∃ j : Fin k, B_idx j = l := by
    intro ⟨j, hj⟩; exact hl (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
  simp [fullBSpec, hnex]

/-- Exact Matrix Determinant Lemma identity on the non-vanishing locus `λ_a + μ₀ ≠ 0, μ_j ≠ μ₀`. -/
lemma det_reduction_open {N k : ℕ} {U : Matrix (Fin N) (Fin N) ℂ} (hU : U * Uᴴ = 1)
    (color : Fin N → Fin 3) (B_idx : Fin k ↪ Fin N)
    (lam : Fin 3 → ℂ) (μ₀ : ℂ) (μ : Fin k → ℂ)
    (hlam : ∀ a : Fin 3, lam a + μ₀ ≠ 0) (hΔ : ∀ j : Fin k, μ j - μ₀ ≠ 0) :
    (Matrix.diagonal (fun i => lam (color i)) +
      U * Matrix.diagonal (fullBSpec B_idx μ₀ μ) * Uᴴ).det =
      (∏ a : Fin 3, (lam a + μ₀) ^ (Finset.univ.filter fun i : Fin N => color i = a).card) *
      (∏ j : Fin k, (μ j - μ₀)) *
      ((lam 0 + μ₀)⁻¹ • compressedPOVM U color B_idx 0 +
       (lam 1 + μ₀)⁻¹ • compressedPOVM U color B_idx 1 +
       (lam 2 + μ₀)⁻¹ • compressedPOVM U color B_idx 2 +
       Matrix.diagonal (fun j => (μ j - μ₀)⁻¹)).det := by
  let E : Matrix (Fin N) (Fin k) ℂ := fun i j => U i (B_idx j)
  let Δ : Fin k → ℂ := fun j => μ j - μ₀
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun i => lam (color i) + μ₀)
  let Dinv : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun i => (lam (color i) + μ₀)⁻¹)
  have hshift : Matrix.diagonal (fun i => lam (color i)) +
      U * Matrix.diagonal (fullBSpec B_idx μ₀ μ) * Uᴴ = D + E * Matrix.diagonal Δ * Eᴴ := by
    have hdiag_split : Matrix.diagonal (fullBSpec B_idx μ₀ μ) =
        μ₀ • (1 : Matrix (Fin N) (Fin N) ℂ) +
        Matrix.diagonal (fun l => fullBSpec B_idx μ₀ μ l - μ₀) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag_split, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hU]
    have hE_eq : U * Matrix.diagonal (fun l => fullBSpec B_idx μ₀ μ l - μ₀) * Uᴴ =
        E * Matrix.diagonal Δ * Eᴴ := by
      ext p q
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      dsimp only [E, Δ]
      have hsub : ∑ x : Fin N, U p x * (fullBSpec B_idx μ₀ μ x - μ₀) * star (U q x) =
          ∑ x ∈ Finset.univ.image B_idx, U p x * (fullBSpec B_idx μ₀ μ x - μ₀) * star (U q x) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
        rw [fullBSpec_apply_notMem B_idx μ₀ μ hx, sub_self, mul_zero, zero_mul]
      rw [hsub, Finset.sum_image (fun _ _ _ _ h => B_idx.injective h)]
      refine Finset.sum_congr rfl fun j _ => by rw [fullBSpec_apply_mem]
    rw [hE_eq, ← add_assoc]
    congr 1
    ext i j; by_cases hij : i = j <;> simp [D, hij]
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one
    exact mul_inv_cancel₀ (hlam (color _))
  have hfact1 : D + E * Matrix.diagonal Δ * Eᴴ = D * (1 + (Dinv * E * Matrix.diagonal Δ) * Eᴴ) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc D, ← Matrix.mul_assoc D,
        ← Matrix.mul_assoc D, hDDinv, Matrix.one_mul, Matrix.mul_assoc]
  have hDdet : D.det =
      ∏ a : Fin 3, (lam a + μ₀) ^ (Finset.univ.filter fun i : Fin N => color i = a).card := by
    rw [Matrix.det_diagonal]
    have hsplit : ∀ i : Fin N, lam (color i) + μ₀ =
        (if color i = 0 then lam 0 + μ₀ else 1) *
        (if color i = 1 then lam 1 + μ₀ else 1) *
        (if color i = 2 then lam 2 + μ₀ else 1) := fun i => by
      generalize color i = b; fin_cases b <;> simp
    simp_rw [hsplit]
    simp only [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_const, Fin.prod_univ_three]
  have hcomp_eq : Eᴴ * Dinv * E =
      (lam 0 + μ₀)⁻¹ • compressedPOVM U color B_idx 0 +
      (lam 1 + μ₀)⁻¹ • compressedPOVM U color B_idx 1 +
      (lam 2 + μ₀)⁻¹ • compressedPOVM U color B_idx 2 := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Dinv]
    simp only [E, compressedPOVM, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Finset.mul_sum]
    have hpart : ∀ i : Fin N,
        star (U i (B_idx j₁)) * (lam (color i) + μ₀)⁻¹ * U i (B_idx j₂) =
        (if color i = 0 then (lam 0 + μ₀)⁻¹ * (star (U i (B_idx j₁)) * U i (B_idx j₂)) else 0) +
        (if color i = 1 then (lam 1 + μ₀)⁻¹ * (star (U i (B_idx j₁)) * U i (B_idx j₂)) else 0) +
        (if color i = 2 then (lam 2 + μ₀)⁻¹ * (star (U i (B_idx j₁)) * U i (B_idx j₂)) else 0) :=
      fun i => by generalize color i = b; fin_cases b <;> simp <;> ring
    simp_rw [hpart, Finset.sum_add_distrib, Finset.sum_filter]
  have hfact2 : (1 + Eᴴ * (Dinv * E * Matrix.diagonal Δ)).det =
      (∏ j : Fin k, Δ j) * (Eᴴ * Dinv * E + Matrix.diagonal (fun j => (Δ j)⁻¹)).det := by
    have hΔinv : Matrix.diagonal (fun j => (Δ j)⁻¹) * Matrix.diagonal Δ = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one
      exact inv_mul_cancel₀ (hΔ _)
    have hmul : (Eᴴ * Dinv * E + Matrix.diagonal (fun j => (Δ j)⁻¹)) * Matrix.diagonal Δ =
        1 + Eᴴ * (Dinv * E * Matrix.diagonal Δ) := by
      rw [Matrix.add_mul, hΔinv, add_comm]
      simp only [Matrix.mul_assoc]
    rw [← hmul, Matrix.det_mul, Matrix.det_diagonal, mul_comm]
  rw [hshift, hfact1, Matrix.det_mul, det_one_add_mul_comm, hfact2, hDdet, hcomp_eq]
  ring

/-- Helper: color multiplicity count `#{j : Fin k | c j = a}`. -/
def colorCount {k : ℕ} (c : Fin k → Fin 3) (a : Fin 3) : ℕ :=
  (Finset.univ.filter fun j : Fin k => c j = a).card

/-- Construct an explicit permutation `σ : Equiv.Perm (Fin N)` realizing a valid coloring `c`
together with its color-preservation property `color (σ⁻¹ (B_idx j)) = c j`. -/
def permOfValidColoringPack {N k : ℕ} (color : Fin N → Fin 3) (B_idx : Fin k ↪ Fin N)
    (c : Fin k → Fin 3)
    (hvalid : ∀ a : Fin 3,
      colorCount c a ≤ (Finset.univ.filter fun i : Fin N => color i = a).card) :
    { σ : Equiv.Perm (Fin N) // ∀ j : Fin k, color (σ.symm (B_idx j)) = c j } := by
  classical
  -- Map each `j : Fin k` into the `colorCount`-th slot of `S_{c j}`
  let Ja (a : Fin 3) : Finset (Fin k) := Finset.univ.filter fun j : Fin k => c j = a
  let Sa (a : Fin 3) : Finset (Fin N) := Finset.univ.filter fun i : Fin N => color i = a
  let f : Fin k → Fin N := fun j =>
    let a := c j
    let idx : Fin (Ja a).card :=
      ((Ja a).orderIsoOfFin rfl).symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
    ((Sa a).orderIsoOfFin rfl (Fin.castLE (hvalid a) idx)).val
  have hf_color : ∀ j : Fin k, color (f j) = c j := fun j =>
    (Finset.mem_filter.mp ((Sa (c j)).orderIsoOfFin rfl _).property).2
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ heq
    have ha : c j₁ = c j₂ := by rw [← hf_color j₁, ← hf_color j₂, heq]
    have hgen : ∀ (a : Fin 3) (h1 : c j₁ = a) (h2 : c j₂ = a),
        ((Sa a).orderIsoOfFin rfl (Fin.castLE (hvalid a)
          (((Ja a).orderIsoOfFin rfl).symm
            ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, h1⟩⟩))).val =
        ((Sa a).orderIsoOfFin rfl (Fin.castLE (hvalid a)
          (((Ja a).orderIsoOfFin rfl).symm
            ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, h2⟩⟩))).val →
        j₁ = j₂ := by
      intro a h1 h2 hval
      have hcast := ((Sa a).orderIsoOfFin rfl).injective (Subtype.ext hval)
      have hidx :
          ((Ja a).orderIsoOfFin rfl).symm
            ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, h1⟩⟩ =
          ((Ja a).orderIsoOfFin rfl).symm
            ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, h2⟩⟩ :=
        Fin.ext (by simpa [Fin.castLE] using congrArg Fin.val hcast)
      exact congrArg Subtype.val (((Ja a).orderIsoOfFin rfl).symm.injective hidx)
    have hstep : ∀ (a : Fin 3) (h2 : c j₂ = a),
        ((Sa (c j₂)).orderIsoOfFin rfl (Fin.castLE (hvalid (c j₂))
          (((Ja (c j₂)).orderIsoOfFin rfl).symm
            ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, rfl⟩⟩))).val =
        ((Sa a).orderIsoOfFin rfl (Fin.castLE (hvalid a)
          (((Ja a).orderIsoOfFin rfl).symm
            ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, h2⟩⟩))).val := by
      intro a h2; subst h2; rfl
    exact hgen (c j₁) rfl ha.symm (heq.trans (hstep (c j₁) ha.symm))
  let fEmb : Fin k ↪ Fin N := ⟨f, hf_inj⟩
  let Aset : Finset (Fin N) := Finset.univ.image fEmb
  let Bset : Finset (Fin N) := Finset.univ.image B_idx
  have hcard_eq : (Finset.univ \ Aset).card = (Finset.univ \ Bset).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_image_of_injective _ fEmb.injective,
        Finset.card_image_of_injective _ B_idx.injective]
  let gComp : {x : Fin N // x ∉ Aset} ≃ {y : Fin N // y ∉ Bset} :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_subtype]
      have hA : (Finset.univ.filter fun x : Fin N => x ∉ Aset) = Finset.univ \ Aset := by
        ext x; simp
      have hB : (Finset.univ.filter fun y : Fin N => y ∉ Bset) = Finset.univ \ Bset := by
        ext y; simp
      rw [hA, hB, hcard_eq])
  let fwd : Fin N → Fin N := fun i =>
    if h : i ∈ Aset then B_idx (Classical.choose (Finset.mem_image.mp h))
    else (gComp ⟨i, h⟩).val
  let bwd : Fin N → Fin N := fun l =>
    if h : l ∈ Bset then fEmb (Classical.choose (Finset.mem_image.mp h))
    else (gComp.symm ⟨l, h⟩).val
  let σ : Equiv.Perm (Fin N) :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun i => by
        dsimp only [fwd, bwd]
        by_cases h : i ∈ Aset
        · rw [dite_eq_left h]
          set j := Classical.choose (Finset.mem_image.mp h)
          have hj : fEmb j = i := (Classical.choose_spec (Finset.mem_image.mp h)).2
          have hBmem : B_idx j ∈ Bset := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
          rw [dite_eq_left hBmem]
          have hch : Classical.choose (Finset.mem_image.mp hBmem) = j :=
            B_idx.injective (Classical.choose_spec (Finset.mem_image.mp hBmem)).2
          rw [hch, hj]
        · rw [dite_eq_right h]
          have hnotB : (gComp ⟨i, h⟩).val ∉ Bset := (gComp ⟨i, h⟩).property
          rw [dite_eq_right hnotB]
          exact congrArg Subtype.val (gComp.symm_apply_apply ⟨i, h⟩)
      right_inv := fun l => by
        dsimp only [fwd, bwd]
        by_cases h : l ∈ Bset
        · rw [dite_eq_left h]
          set j := Classical.choose (Finset.mem_image.mp h)
          have hj : B_idx j = l := (Classical.choose_spec (Finset.mem_image.mp h)).2
          have hAmem : fEmb j ∈ Aset := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
          rw [dite_eq_left hAmem]
          have hch : Classical.choose (Finset.mem_image.mp hAmem) = j :=
            fEmb.injective (Classical.choose_spec (Finset.mem_image.mp hAmem)).2
          rw [hch, hj]
        · rw [dite_eq_right h]
          have hnotA : (gComp.symm ⟨l, h⟩).val ∉ Aset := (gComp.symm ⟨l, h⟩).property
          rw [dite_eq_right hnotA]
          exact congrArg Subtype.val (gComp.apply_symm_apply ⟨l, h⟩) }
  refine ⟨σ, fun j => ?_⟩
  have hBmem : B_idx j ∈ Bset := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  have hsymm : σ.symm (B_idx j) = f j := by
    change bwd (B_idx j) = f j
    dsimp only [bwd]
    rw [dite_eq_left hBmem]
    have hj' : Classical.choose (Finset.mem_image.mp hBmem) = j :=
      B_idx.injective (Classical.choose_spec (Finset.mem_image.mp hBmem)).2
    rw [hj']; rfl
  rw [hsymm, hf_color j]

/-- Underlying permutation extracted from `permOfValidColoringPack`. -/
def permOfValidColoring {N k : ℕ} (color : Fin N → Fin 3) (B_idx : Fin k ↪ Fin N)
    (c : Fin k → Fin 3)
    (hvalid : ∀ a : Fin 3,
      colorCount c a ≤ (Finset.univ.filter fun i : Fin N => color i = a).card) :
    Equiv.Perm (Fin N) :=
  (permOfValidColoringPack color B_idx c hvalid).val

lemma prod_permOfValidColoring {N k : ℕ} (color : Fin N → Fin 3) (B_idx : Fin k ↪ Fin N)
    (c : Fin k → Fin 3)
    (hvalid : ∀ a : Fin 3,
      colorCount c a ≤ (Finset.univ.filter fun i : Fin N => color i = a).card)
    (lam : Fin 3 → ℂ) (μ₀ : ℂ) (μ : Fin k → ℂ) :
    ∏ i : Fin N,
        (lam (color i) + fullBSpec B_idx μ₀ μ (permOfValidColoring color B_idx c hvalid i)) =
      (∏ a : Fin 3, (lam a + μ₀) ^
        ((Finset.univ.filter fun i : Fin N => color i = a).card - colorCount c a)) *
      (∏ j : Fin k, (lam (c j) + μ j)) := by
  classical
  set σ := permOfValidColoring color B_idx c hvalid
  -- Split the product over `Fin N` into `σ⁻¹(range B_idx)` and its complement!
  let Bset : Finset (Fin N) := Finset.univ.image B_idx
  let Aset : Finset (Fin N) := Finset.univ.filter fun i : Fin N => σ i ∈ Bset
  have hA_bij : ∀ j : Fin k, color (σ.symm (B_idx j)) = c j :=
    (permOfValidColoringPack color B_idx c hvalid).property
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin N => σ i ∈ Bset)]
  rw [mul_comm]
  congr 1
  · -- Product over `i ∈ Finset.univ \ Aset`, where `σ i ∉ Bset` so `fullBSpec (σ i) = μ₀`
    have hnot : ∀ i ∈ Finset.univ.filter (fun i : Fin N => σ i ∉ Bset),
        lam (color i) + fullBSpec B_idx μ₀ μ (σ i) = lam (color i) + μ₀ := by
      intro i hi
      rw [fullBSpec_apply_notMem B_idx μ₀ μ (Finset.mem_filter.mp hi).2]
    rw [Finset.prod_congr rfl hnot]
    -- Count how many `i` with `σ i ∉ Bset` have `color i = a`
    have hsplit : ∀ i : Fin N, lam (color i) + μ₀ =
        (if color i = 0 then lam 0 + μ₀ else 1) *
        (if color i = 1 then lam 1 + μ₀ else 1) *
        (if color i = 2 then lam 2 + μ₀ else 1) := fun i => by
      generalize color i = b; fin_cases b <;> simp
    simp_rw [hsplit, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_const, Fin.prod_univ_three]
    have hcard_a : ∀ a : Fin 3,
        ((Finset.univ.filter fun i : Fin N => σ i ∉ Bset).filter fun i => color i = a).card =
          (Finset.univ.filter fun i : Fin N => color i = a).card - colorCount c a := by
      intro a
      set Sa := Finset.univ.filter fun i : Fin N => color i = a
      have htot := Finset.card_filter_add_card_filter_not (s := Sa) (p := fun i => σ i ∈ Bset)
      have h1 : (Finset.univ.filter fun i : Fin N => σ i ∉ Bset).filter (fun i => color i = a) =
          Sa.filter (fun i => σ i ∉ Bset) := by ext i; simp [Sa, and_comm]
      have h2 : (Sa.filter fun i => σ i ∈ Bset).card = colorCount c a := by
        dsimp only [colorCount]
        symm
        refine Finset.card_bij (fun (j : Fin k) _ => σ.symm (B_idx j)) ?_ ?_ ?_
        · intro j hj
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [hA_bij j]; exact (Finset.mem_filter.mp hj).2
          · rw [Equiv.apply_symm_apply]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
        · intro j₁ _ j₂ _ heq
          exact B_idx.injective (σ.symm.injective heq)
        · intro i hi
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hi).2
          have hi_eq : σ.symm (B_idx j) = i := by rw [hj, Equiv.symm_apply_apply]
          have hca : c j = a := by
            rw [← hA_bij j, hi_eq]
            exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hca⟩, hi_eq⟩
      rw [h1]
      omega
    rw [hcard_a 0, hcard_a 1, hcard_a 2]
  · -- Product over `i ∈ Aset` bijects via `j ↦ σ⁻¹(B_idx j)` to `∏ j, (lam (c j) + μ j)`!
    symm
    refine Finset.prod_bij (fun j _ => σ.symm (B_idx j)) ?_ ?_ ?_ ?_
    · intro j _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Equiv.apply_symm_apply]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
    · intro j₁ _ j₂ _ h
      exact B_idx.injective (σ.symm.injective h)
    · intro i hi
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hi).2
      exact ⟨j, Finset.mem_univ j, by rw [hj, Equiv.symm_apply_apply]⟩
    · intro j _
      rw [hA_bij j, Equiv.apply_symm_apply, fullBSpec_apply_mem]

/-- Coloring-level determinant identity on the open non-vanishing locus. -/
private lemma moc_color_identity_open {N k : ℕ} {U : Matrix (Fin N) (Fin N) ℂ} (hU : U * Uᴴ = 1)
    (color : Fin N → Fin 3) (B_idx : Fin k ↪ Fin N)
    {W : (Fin k → Fin 3) → ℝ} (hW_nn : ∀ c, 0 ≤ W c)
    (hW_poly : ∀ (x : Fin 3 → ℂ) (β : Fin k → ℂ),
      (x 0 • compressedPOVM U color B_idx 0 + x 1 • compressedPOVM U color B_idx 1 +
        x 2 • compressedPOVM U color B_idx 2 + Matrix.diagonal β).det =
        ∑ c : Fin k → Fin 3, (W c : ℂ) * ∏ j : Fin k, (x (c j) + β j))
    (lam' : Fin 3 → ℂ) (μ₀' : ℂ) (μ' : Fin k → ℂ)
    (hlam : ∀ a : Fin 3, lam' a + μ₀' ≠ 0) (hΔ : ∀ j : Fin k, μ' j - μ₀' ≠ 0) :
    (Matrix.diagonal (fun i => lam' (color i)) +
      U * Matrix.diagonal (fullBSpec B_idx μ₀' μ') * Uᴴ).det =
      ∑ c : Fin k → Fin 3, (W c : ℂ) *
        (∏ a : Fin 3, (lam' a + μ₀') ^
          ((Finset.univ.filter fun i : Fin N => color i = a).card - colorCount c a)) *
        (∏ j : Fin k, (lam' (c j) + μ' j)) := by
  let r : Fin 3 → ℕ := fun a => (Finset.univ.filter fun i : Fin N => color i = a).card
  have hsupp : ∀ c : Fin k → Fin 3, (¬ ∀ a : Fin 3, colorCount c a ≤ r a) → W c = 0 := by
    intro c hbad
    push Not at hbad
    obtain ⟨a, hgt⟩ := hbad
    exact support_vanishing_of_gram_rank hW_nn hW_poly a
      (compressedGram U color B_idx a) (compressedPOVM_eq_gram U color B_idx a) c hgt
  rw [det_reduction_open hU color B_idx lam' μ₀' μ' hlam hΔ]
  rw [hW_poly (fun a => (lam' a + μ₀')⁻¹) (fun j => (μ' j - μ₀')⁻¹)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hv : ∀ a : Fin 3, colorCount c a ≤ r a
  · have hprod_j :
        (∏ j : Fin k, (μ' j - μ₀')) * (∏ j : Fin k, ((lam' (c j) + μ₀')⁻¹ + (μ' j - μ₀')⁻¹)) *
          (∏ a : Fin 3, (lam' a + μ₀') ^ colorCount c a) =
        ∏ j : Fin k, (lam' (c j) + μ' j) := by
      have hpow : ∏ a : Fin 3, (lam' a + μ₀') ^ colorCount c a =
          ∏ j : Fin k, (lam' (c j) + μ₀') := by
        have hsp : ∀ j : Fin k, lam' (c j) + μ₀' =
            (if c j = 0 then lam' 0 + μ₀' else 1) *
            (if c j = 1 then lam' 1 + μ₀' else 1) *
            (if c j = 2 then lam' 2 + μ₀' else 1) := fun j => by
          generalize c j = b; fin_cases b <;> simp
        have hrw : ∏ j : Fin k, (lam' (c j) + μ₀') =
            ∏ j : Fin k, ((if c j = 0 then lam' 0 + μ₀' else 1) *
              (if c j = 1 then lam' 1 + μ₀' else 1) *
              (if c j = 2 then lam' 2 + μ₀' else 1)) :=
          Finset.prod_congr rfl fun j _ => hsp j
        rw [hrw]
        simp only [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
          Finset.prod_const, Fin.prod_univ_three, colorCount]
      rw [hpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have h1 := hlam (c j)
      have h2 := hΔ j
      field_simp [h1, h2]
      ring
    have hpow_split :
        ∏ a : Fin 3, (lam' a + μ₀') ^ r a =
          (∏ a : Fin 3, (lam' a + μ₀') ^ (r a - colorCount c a)) *
          (∏ a : Fin 3, (lam' a + μ₀') ^ colorCount c a) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [← pow_add, Nat.sub_add_cancel (hv a)]
    calc (∏ a : Fin 3, (lam' a + μ₀') ^ r a) * (∏ j : Fin k, (μ' j - μ₀')) *
          ((W c : ℂ) * ∏ j : Fin k, ((lam' (c j) + μ₀')⁻¹ + (μ' j - μ₀')⁻¹))
        = (W c : ℂ) * (∏ a : Fin 3, (lam' a + μ₀') ^ (r a - colorCount c a)) *
          ((∏ j : Fin k, (μ' j - μ₀')) *
            (∏ j : Fin k, ((lam' (c j) + μ₀')⁻¹ + (μ' j - μ₀')⁻¹)) *
            (∏ a : Fin 3, (lam' a + μ₀') ^ colorCount c a)) := by
          rw [hpow_split]; ring
      _ = (W c : ℂ) * (∏ a : Fin 3, (lam' a + μ₀') ^ (r a - colorCount c a)) *
          (∏ j : Fin k, (lam' (c j) + μ' j)) := by rw [hprod_j]
  · simp [hsupp c hv]

/-- Coloring-level determinant identity on all complex `(lam, μ₀, μ)` via 1-parameter continuity. -/
private lemma moc_color_identity_all {N k : ℕ} {U : Matrix (Fin N) (Fin N) ℂ} (hU : U * Uᴴ = 1)
    (color : Fin N → Fin 3) (B_idx : Fin k ↪ Fin N)
    {W : (Fin k → Fin 3) → ℝ} (hW_nn : ∀ c, 0 ≤ W c)
    (hW_poly : ∀ (x : Fin 3 → ℂ) (β : Fin k → ℂ),
      (x 0 • compressedPOVM U color B_idx 0 + x 1 • compressedPOVM U color B_idx 1 +
        x 2 • compressedPOVM U color B_idx 2 + Matrix.diagonal β).det =
        ∑ c : Fin k → Fin 3, (W c : ℂ) * ∏ j : Fin k, (x (c j) + β j))
    (lam : Fin 3 → ℂ) (μ₀ : ℂ) (μ : Fin k → ℂ) :
    (Matrix.diagonal (fun i => lam (color i)) +
      U * Matrix.diagonal (fullBSpec B_idx μ₀ μ) * Uᴴ).det =
      ∑ c : Fin k → Fin 3, (W c : ℂ) *
        (∏ a : Fin 3, (lam a + μ₀) ^
          ((Finset.univ.filter fun i : Fin N => color i = a).card - colorCount c a)) *
        (∏ j : Fin k, (lam (c j) + μ j)) := by
  let r : Fin 3 → ℕ := fun a => (Finset.univ.filter fun i : Fin N => color i = a).card
  have hopen := moc_color_identity_open hU color B_idx hW_nn hW_poly
  let lamT : ℝ → Fin 3 → ℂ := fun t a => lam a + (t : ℂ)
  let μT : ℝ → Fin k → ℂ := fun t j => μ j + ((2 * t : ℝ) : ℂ)
  let lhsF : ℝ → ℂ := fun t =>
    (Matrix.diagonal (fun i => lamT t (color i)) +
      U * Matrix.diagonal (fullBSpec B_idx μ₀ (μT t)) * Uᴴ).det
  let rhsF : ℝ → ℂ := fun t =>
    ∑ c : Fin k → Fin 3, (W c : ℂ) *
      (∏ a : Fin 3, (lamT t a + μ₀) ^ (r a - colorCount c a)) *
      (∏ j : Fin k, (lamT t (c j) + μT t j))
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      (∀ a : Fin 3, lamT t a + μ₀ ≠ 0) ∧ (∀ j : Fin k, μT t j - μ₀ ≠ 0) := by
    let fA : Fin 3 → ℝ := fun a => if lam a + μ₀ = 0 then 1 else ‖lam a + μ₀‖
    let fB : Fin k → ℝ := fun j => if μ j - μ₀ = 0 then 1 else ‖μ j - μ₀‖ / 2
    have hfA : ∀ a : Fin 3, 0 < fA a := fun a => by
      dsimp only [fA]; split_ifs with h
      · norm_num
      · exact norm_pos_iff.mpr h
    have hfB : ∀ j : Fin k, 0 < fB j := fun j => by
      dsimp only [fB]; split_ifs with h
      · norm_num
      · exact half_pos (norm_pos_iff.mpr h)
    let S : Finset ℝ := ({1} : Finset ℝ) ∪ (Finset.univ.image fA) ∪ (Finset.univ.image fB)
    have hSne : S.Nonempty := ⟨1, by simp [S]⟩
    refine ⟨S.min' hSne, ?_, fun t ht0 htδ => ⟨fun a => ?_, fun j => ?_⟩⟩
    · rw [Finset.lt_min'_iff]
      intro x hx
      simp only [S, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
        true_and] at hx
      rcases hx with (rfl | ⟨a, rfl⟩) | ⟨j, rfl⟩
      · norm_num
      · exact hfA a
      · exact hfB j
    · have hle : S.min' hSne ≤ fA a := Finset.min'_le S (fA a) (by simp [S])
      intro h0
      have hteq : lam a + μ₀ = -(t : ℂ) := by
        dsimp only [lamT] at h0; linear_combination h0
      by_cases hz : lam a + μ₀ = 0
      · rw [hz] at hteq
        have : (t : ℂ) = 0 := by linear_combination hteq
        exact ne_of_gt ht0 (Complex.ofReal_eq_zero.mp this)
      · have hnorm : ‖lam a + μ₀‖ = t := by
          rw [hteq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0)]
        simp only [fA, hz, ↓reduceIte] at hle
        linarith
    · have hle : S.min' hSne ≤ fB j := Finset.min'_le S (fB j) (by simp [S])
      intro h0
      have hteq : μ j - μ₀ = -((2 * t : ℝ) : ℂ) := by
        dsimp only [μT] at h0; linear_combination h0
      by_cases hz : μ j - μ₀ = 0
      · rw [hz] at hteq
        have : ((2 * t : ℝ) : ℂ) = 0 := by linear_combination hteq
        have h2t : 2 * t = 0 := Complex.ofReal_eq_zero.mp this
        linarith
      · have hnorm : ‖μ j - μ₀‖ = 2 * t := by
          rw [hteq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        simp only [fB, hz, ↓reduceIte] at hle
        linarith
  obtain ⟨δ, hδ_pos, hδ_ok⟩ := hδ
  have hcontL : Continuous lhsF := by
    have hentry : ∀ p q : Fin N,
        Continuous (fun t : ℝ => (Matrix.diagonal (fun i => lamT t (color i)) +
          U * Matrix.diagonal (fullBSpec B_idx μ₀ (μT t)) * Uᴴ) p q) := by
      intro p q
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.conjTranspose_apply]
      have h1 : Continuous (fun t : ℝ => if p = q then lamT t (color p) else 0) := by
        by_cases hpq : p = q
        · simp only [hpq, ↓reduceIte, lamT]
          exact continuous_const.add Complex.continuous_ofReal
        · simp only [hpq, ↓reduceIte]; exact continuous_const
      have h2 : Continuous (fun t : ℝ => ∑ x : Fin N,
          (∑ y : Fin N, U p y * if y = x then fullBSpec B_idx μ₀ (μT t) y else 0) *
            star (U q x)) := by
        refine continuous_finsetSum _ fun x _ => Continuous.mul ?_ continuous_const
        refine continuous_finsetSum _ fun y _ => Continuous.mul continuous_const ?_
        by_cases hyx : y = x
        · simp only [hyx, ↓reduceIte, fullBSpec]
          by_cases hex : ∃ j : Fin k, B_idx j = x
          · simp only [hex, ↓reduceDIte, μT]
            exact continuous_const.add
              (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
          · simp only [hex, ↓reduceDIte]; exact continuous_const
        · simp only [hyx, ↓reduceIte]; exact continuous_const
      exact h1.add h2
    dsimp only [lhsF]
    rw [show (fun t => (Matrix.diagonal (fun i => lamT t (color i)) +
        U * Matrix.diagonal (fullBSpec B_idx μ₀ (μT t)) * Uᴴ).det) =
        (fun t => ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℂ) *
          ∏ i : Fin N, (Matrix.diagonal (fun i => lamT t (color i)) +
            U * Matrix.diagonal (fullBSpec B_idx μ₀ (μT t)) * Uᴴ) (σ i) i) by
      funext t; rw [Matrix.det_apply]; simp [Units.smul_def, zsmul_eq_mul]]
    refine continuous_finsetSum _ fun σ _ => Continuous.mul continuous_const ?_
    exact continuous_finsetProd _ fun i _ => hentry (σ i) i
  have hcontR : Continuous rhsF := by
    dsimp only [rhsF]
    refine continuous_finsetSum _ fun c _ =>
      Continuous.mul (Continuous.mul continuous_const ?_) ?_
    · refine continuous_finsetProd _ fun a _ => Continuous.pow ?_ _
      exact (continuous_const.add Complex.continuous_ofReal).add continuous_const
    · refine continuous_finsetProd _ fun j _ => ?_
      exact (continuous_const.add Complex.continuous_ofReal).add
        (continuous_const.add
          (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
  have hseq : ∀ n : ℕ, lhsF (δ / (n + 2 : ℝ)) = rhsF (δ / (n + 2 : ℝ)) := by
    intro n
    have hpos : 0 < δ / (n + 2 : ℝ) := div_pos hδ_pos (by positivity)
    have hlt : δ / (n + 2 : ℝ) < δ := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 2)]
      nlinarith
    have ⟨hl, hd⟩ := hδ_ok _ hpos hlt
    exact hopen (lamT _) μ₀ (μT _) hl hd
  have hlim0 : Filter.Tendsto (fun n : ℕ => δ / (n + 2 : ℝ)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop h1
  have hL : Filter.Tendsto (fun n : ℕ => lhsF (δ / (n + 2 : ℝ))) Filter.atTop (nhds (lhsF 0)) :=
    (hcontL.tendsto 0).comp hlim0
  have hR : Filter.Tendsto (fun n : ℕ => rhsF (δ / (n + 2 : ℝ))) Filter.atTop (nhds (rhsF 0)) :=
    (hcontR.tendsto 0).comp hlim0
  have hLR : lhsF 0 = rhsF 0 := tendsto_nhds_unique hL (by simpa only [hseq] using hR)
  simpa [lhsF, rhsF, lamT, μT] using hLR

/-- **Exact Forward Reduction (`POVM(k, 3) → Eigenvalue-Independent MOC`):**
If a `k × k` compressed POVM admits nonnegative weights `W`, then for ALL complex `(lam, μ₀, μ)`
(including singular `A + U B Uᴴ` and coincident eigenvalues!), there exist eigenvalue-independent
permutation weights `W_perm : Equiv.Perm (Fin N) → ℝ` reproducing `det(D_λ + U D_μ Uᴴ)`! -/
theorem moc_weights_of_compressedPOVM {N k : ℕ} {U : Matrix (Fin N) (Fin N) ℂ} (hU : U * Uᴴ = 1)
    (color : Fin N → Fin 3) (B_idx : Fin k ↪ Fin N)
    (hW : HasPOVMk3Weights (compressedPOVM U color B_idx)) :
    ∃ W_perm : Equiv.Perm (Fin N) → ℝ,
      (∀ σ, 0 ≤ W_perm σ) ∧
      (∑ σ : Equiv.Perm (Fin N), W_perm σ = 1) ∧
      ∀ (lam : Fin 3 → ℂ) (μ₀ : ℂ) (μ : Fin k → ℂ),
        (Matrix.diagonal (fun i => lam (color i)) +
          U * Matrix.diagonal (fullBSpec B_idx μ₀ μ) * Uᴴ).det =
          ∑ σ : Equiv.Perm (Fin N),
            (W_perm σ : ℂ) * ∏ i : Fin N, (lam (color i) + fullBSpec B_idx μ₀ μ (σ i)) := by
  classical
  obtain ⟨W, hW_nn, hW_sum, hW_poly⟩ := hW
  let r : Fin 3 → ℕ := fun a => (Finset.univ.filter fun i : Fin N => color i = a).card
  have hsupp : ∀ c : Fin k → Fin 3, (¬ ∀ a : Fin 3, colorCount c a ≤ r a) → W c = 0 := by
    intro c hbad
    push Not at hbad
    obtain ⟨a, hgt⟩ := hbad
    exact support_vanishing_of_gram_rank hW_nn hW_poly a
      (compressedGram U color B_idx a) (compressedPOVM_eq_gram U color B_idx a) c hgt
  let permOf : (Fin k → Fin 3) → Equiv.Perm (Fin N) := fun c =>
    if hv : ∀ a : Fin 3, colorCount c a ≤ r a then permOfValidColoring color B_idx c hv else 1
  let W_perm : Equiv.Perm (Fin N) → ℝ := fun σ =>
    ∑ c ∈ Finset.univ.filter (fun c : Fin k → Fin 3 => permOf c = σ), W c
  refine ⟨W_perm, fun σ => Finset.sum_nonneg fun c _ => hW_nn c, ?_, ?_⟩
  · dsimp only [W_perm]
    rw [Finset.sum_fiberwise_of_maps_to (g := permOf) (fun _ _ => Finset.mem_univ _)]
    exact hW_sum
  · intro lam μ₀ μ
    rw [moc_color_identity_all hU color B_idx hW_nn hW_poly lam μ₀ μ]
    have hfib :
        ∑ σ : Equiv.Perm (Fin N),
          (W_perm σ : ℂ) * ∏ i : Fin N, (lam (color i) + fullBSpec B_idx μ₀ μ (σ i)) =
        ∑ c : Fin k → Fin 3,
          (W c : ℂ) * ∏ i : Fin N, (lam (color i) + fullBSpec B_idx μ₀ μ (permOf c i)) := by
      have h1 : ∀ σ : Equiv.Perm (Fin N),
          (W_perm σ : ℂ) * ∏ i : Fin N, (lam (color i) + fullBSpec B_idx μ₀ μ (σ i)) =
          ∑ c ∈ Finset.univ.filter (fun c : Fin k → Fin 3 => permOf c = σ),
            (W c : ℂ) * ∏ i : Fin N, (lam (color i) + fullBSpec B_idx μ₀ μ (permOf c i)) := by
        intro σ
        dsimp only [W_perm]
        rw [Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [(Finset.mem_filter.mp hc).2]
      simp_rw [h1]
      exact Finset.sum_fiberwise_of_maps_to (g := permOf) (fun _ _ => Finset.mem_univ _) _
    rw [hfib]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hv : ∀ a : Fin 3, colorCount c a ≤ r a
    · dsimp only [permOf]
      rw [dite_eq_left hv, prod_permOfValidColoring color B_idx c hv lam μ₀ μ]
      ring
    · simp [hsupp c hv]

/-! ### Section 4: Theorem 5B — All `(r₁, r₂, r₃) × (N - 3, 1, 1, 1)` Complex Normal MOC -/

/-- **Theorem 5B (Eigenvalue-Independent Weights Form):**
For ALL `N ≥ 3`, arbitrary 3-coloring `color : Fin N → Fin 3` (arbitrary multiplicities
`(r₁, r₂, r₃)`), any 3 distinguished columns `B_idx : Fin 3 ↪ Fin N`, and any unitary
`U ∈ U(N)`, there exist **eigenvalue-independent** nonnegative weights `W_perm` on `S_N`
summing to `1` that reproduce `det(D_λ + U D_μ Uᴴ)` for all complex
`(λ₀, λ₁, λ₂, μ₀, μ₁, μ₂, μ₃)`. -/
theorem marcus_de_oliveira_three_eig_N_minus_3_weights {N : ℕ}
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U * Uᴴ = 1)
    (color : Fin N → Fin 3) (B_idx : Fin 3 ↪ Fin N) :
    ∃ W_perm : Equiv.Perm (Fin N) → ℝ,
      (∀ σ, 0 ≤ W_perm σ) ∧
      (∑ σ : Equiv.Perm (Fin N), W_perm σ = 1) ∧
      ∀ (lam : Fin 3 → ℂ) (μ₀ : ℂ) (μ : Fin 3 → ℂ),
        (Matrix.diagonal (fun i => lam (color i)) +
          U * Matrix.diagonal (fullBSpec B_idx μ₀ μ) * Uᴴ).det =
          ∑ σ : Equiv.Perm (Fin N),
            (W_perm σ : ℂ) * ∏ i : Fin N, (lam (color i) + fullBSpec B_idx μ₀ μ (σ i)) :=
  moc_weights_of_compressedPOVM hU color B_idx
    (povm3_holds _ (compressedPOVM_isPOVM hU color B_idx))

/-- **Theorem 5B (General Finite Type, Verbatim `DeterminantalConjecture.lean` Unitary Form):**
For ANY finite index type `n` (ALL sizes `|n| : ℕ`, including `|n| < 3` and all `|n| ≥ 3`),
ANY unitary matrices `U1 U2 : unitary (Matrix n n ℂ)`, and ANY eigenvalue tuples `d1 d2 : n → ℂ`
such that `d1` takes at most 3 distinct values (arbitrary multiplicities `(r₁, r₂, r₃)`) and
`d2` has an eigenvalue `μ₀` of multiplicity at least `|n| - 3` (spectrum `(μ₀^{N-3}, μ₁, μ₂, μ₃)`
or any coarsening), `det(U1 diag(d1) U1* + U2 diag(d2) U2*)` lies in
`convexHull ℝ {∏ i, (d1 i + d2 (σ i)) | σ : Equiv.Perm n}`. -/
theorem marcus_de_oliveira_three_eig_N_minus_3
    (n : Type*) [Fintype n] [DecidableEq n]
    (d1 d2 : n → ℂ) (U1 U2 : unitary (Matrix n n ℂ))
    (h3 : (Finset.univ.image d1).card ≤ 3)
    (hB : ∃ μ₀ : ℂ, (Finset.univ.filter fun i : n => d2 i ≠ μ₀).card ≤ 3) :
    (U1 * Matrix.diagonal d1 * star U1 + U2 * Matrix.diagonal d2 * star U2).det
      ∈ convexHull ℝ { ∏ i, (d1 i + d2 (σ i)) | σ : Equiv.Perm n } := by
  classical
  -- Transport from arbitrary `n` to `Fin N` via `e : Fin N ≃ n`
  let N := Fintype.card n
  let e : Fin N ≃ n := (Fintype.equivFin n).symm
  let d1' : Fin N → ℂ := d1 ∘ e
  let d2' : Fin N → ℂ := d2 ∘ e
  let Uraw : Matrix n n ℂ := (star U1 : Matrix n n ℂ) * (U2 : Matrix n n ℂ)
  let U : Matrix (Fin N) (Fin N) ℂ := Matrix.reindex e.symm e.symm Uraw
  have hU1_mul : (U1 : Matrix n n ℂ) * (star U1 : Matrix n n ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp U1.property
  have hU1_mul' : (star U1 : Matrix n n ℂ) * (U1 : Matrix n n ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp U1.property
  have hU2_mul : (U2 : Matrix n n ℂ) * (star U2 : Matrix n n ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp U2.property
  have hUraw : Uraw * Urawᴴ = 1 := by
    change ((star U1 : Matrix n n ℂ) * (U2 : Matrix n n ℂ)) *
        ((star U1 : Matrix n n ℂ) * (U2 : Matrix n n ℂ))ᴴ = 1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U2 : Matrix n n ℂ)]
    have h2 : (U2 : Matrix n n ℂ) * (U2 : Matrix n n ℂ)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using hU2_mul
    have h1 : (star U1 : Matrix n n ℂ) * (star U1 : Matrix n n ℂ)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using hU1_mul'
    rw [h2, Matrix.one_mul, h1]
  have hU : U * Uᴴ = 1 := by
    dsimp only [U]
    rw [Matrix.conjTranspose_reindex]
    ext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply,
      Equiv.symm_symm]
    rw [Fintype.sum_equiv e (fun x => Uraw (e i) (e x) * Urawᴴ (e x) (e j))
      (fun y => Uraw (e i) y * Urawᴴ y (e j)) (fun _ => rfl)]
    have hm : ∑ y : n, Uraw (e i) y * Urawᴴ y (e j) = (Uraw * Urawᴴ) (e i) (e j) := rfl
    rw [hm, hUraw, Matrix.one_apply]
    simp [e.injective.eq_iff]
  -- Conjugating by `U1` preserves `det`
  have hdet_red :
      (U1 * Matrix.diagonal d1 * star U1 + U2 * Matrix.diagonal d2 * star U2).det =
      (Matrix.diagonal d1' + U * Matrix.diagonal d2' * Uᴴ).det := by
    have hconj : (U1 : Matrix n n ℂ) * (Matrix.diagonal d1 + Uraw * Matrix.diagonal d2 * Urawᴴ) *
        (star U1 : Matrix n n ℂ) =
        (U1 : Matrix n n ℂ) * Matrix.diagonal d1 * (star U1 : Matrix n n ℂ) +
        (U2 : Matrix n n ℂ) * Matrix.diagonal d2 * (star U2 : Matrix n n ℂ) := by
      have hUraw_h : Urawᴴ = (star U2 : Matrix n n ℂ) * (U1 : Matrix n n ℂ) := by
        dsimp only [Uraw]
        rw [Matrix.conjTranspose_mul]
        simp [Matrix.star_eq_conjTranspose]
      rw [Matrix.mul_add, Matrix.add_mul]
      congr 1
      rw [hUraw_h]
      dsimp only [Uraw]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (U1 : Matrix n n ℂ) (star U1 : Matrix n n ℂ),
        hU1_mul, Matrix.one_mul, Matrix.mul_one]
    have hdet1 : ((U1 : Matrix n n ℂ) * Matrix.diagonal d1 * (star U1 : Matrix n n ℂ) +
        (U2 : Matrix n n ℂ) * Matrix.diagonal d2 * (star U2 : Matrix n n ℂ)).det =
        (Matrix.diagonal d1 + Uraw * Matrix.diagonal d2 * Urawᴴ).det := by
      rw [← hconj, Matrix.det_mul, Matrix.det_mul, mul_comm _ (Matrix.det (star U1 : Matrix n n ℂ)),
          ← mul_assoc, ← Matrix.det_mul, hU1_mul', Matrix.det_one, one_mul]
    change ((U1 : Matrix n n ℂ) * Matrix.diagonal d1 * (star U1 : Matrix n n ℂ) +
        (U2 : Matrix n n ℂ) * Matrix.diagonal d2 * (star U2 : Matrix n n ℂ)).det = _
    rw [hdet1, ← Matrix.det_reindex_self e.symm]
    congr 1
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Matrix.add_apply, Matrix.diagonal_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      U, d1', d2', Function.comp_apply, e.injective.eq_iff]
    congr 1
    have hsum1 : ∀ x : n,
        (∑ y : n, Uraw (e i) y * if y = x then d2 y else 0) * star (Uraw (e j) x) =
        Uraw (e i) x * d2 x * star (Uraw (e j) x) := fun x => by simp
    simp_rw [hsum1]
    have hsum2 : ∀ x : Fin N,
        (∑ y : Fin N, Uraw (e i) (e y) * if y = x then d2 (e y) else 0) * star (Uraw (e j) (e x)) =
        Uraw (e i) (e x) * d2 (e x) * star (Uraw (e j) (e x)) := fun x => by simp
    simp_rw [hsum2]
    exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
  -- Build 3-coloring `color : Fin N → Fin 3` and `lam : Fin 3 → ℂ` with `d1' i = lam (color i)`
  have himg' : (Finset.univ.image d1').card ≤ 3 := by
    have heq : Finset.univ.image d1' = Finset.univ.image d1 := by
      ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, d1', Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ => ⟨e i, hi⟩, fun ⟨x, hx⟩ => ⟨e.symm x, by simpa using hx⟩⟩
    rwa [heq]
  set Simg := Finset.univ.image d1'
  let eImg : Simg ≃ Fin Simg.card :=
    (Fintype.equivFin Simg).trans (finCongr (Fintype.card_coe Simg))
  let lam : Fin 3 → ℂ := fun a =>
    if ha : a.val < Simg.card then (eImg.symm ⟨a.val, ha⟩).val else 0
  let color : Fin N → Fin 3 := fun i =>
    ⟨(eImg ⟨d1' i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩).val,
      lt_of_lt_of_le (eImg _).isLt himg'⟩
  have hd1_eq : ∀ i : Fin N, d1' i = lam (color i) := by
    intro i
    have hlt : (color i).val < Simg.card := (eImg _).isLt
    simp only [lam, hlt, ↓reduceDIte, color]
    have heta : (⟨(eImg ⟨d1' i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩).val, hlt⟩ :
        Fin Simg.card) =
        eImg ⟨d1' i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩ := Fin.ext rfl
    rw [heta]
    exact (congrArg Subtype.val
      (eImg.symm_apply_apply ⟨d1' i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)).symm
  -- Extract `μ₀` and the `k ≤ 3` distinguished indices `B_idx : Fin k ↪ Fin N`
  obtain ⟨μ₀, hBcard⟩ := hB
  set Bfilt := Finset.univ.filter fun i : Fin N => d2' i ≠ μ₀
  have hBfilt_le : Bfilt.card ≤ 3 := by
    have hcard : Bfilt.card = (Finset.univ.filter fun x : n => d2 x ≠ μ₀).card := by
      refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro _ _ _ _ h; exact e.injective h
      · intro x hx
        refine ⟨e.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        simpa [d2'] using (Finset.mem_filter.mp hx).2
    omega
  set k := Bfilt.card
  let B_idx : Fin k ↪ Fin N :=
    ⟨fun j => (Bfilt.orderIsoOfFin rfl j).val,
     Subtype.val_injective.comp (Bfilt.orderIsoOfFin rfl).injective⟩
  let μ : Fin k → ℂ := fun j => d2' (B_idx j)
  have hd2_eq : d2' = fullBSpec B_idx μ₀ μ := by
    funext l
    by_cases hl : l ∈ Bfilt
    · set j : Fin k := (Bfilt.orderIsoOfFin rfl).symm ⟨l, hl⟩
      have hlj : B_idx j = l := by
        change ((Bfilt.orderIsoOfFin rfl) ((Bfilt.orderIsoOfFin rfl).symm ⟨l, hl⟩)).val = l
        simp
      rw [← hlj, fullBSpec_apply_mem]
    · have hnot : l ∉ Finset.univ.image B_idx := by
        intro him
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp him
        exact hl (Bfilt.orderIsoOfFin rfl j).property
      rw [fullBSpec_apply_notMem B_idx μ₀ μ hnot]
      have hne : ¬ (d2' l ≠ μ₀) := fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
      exact not_not.mp hne
  -- Apply `moc_weights_of_compressedPOVM` using `povmk_holds_of_le_three`!
  obtain ⟨W_perm, hW_nn, hW_sum, hW_eq⟩ :=
    moc_weights_of_compressedPOVM hU color B_idx
      (povmk_holds_of_le_three hBfilt_le _ (compressedPOVM_isPOVM hU color B_idx))
  rw [hdet_red, show d1' = fun i => lam (color i) from funext hd1_eq, hd2_eq, hW_eq lam μ₀ μ]
  -- Express as `convexHull ℝ` of `{∏ i, (d1 i + d2 (σ i)) | σ : Equiv.Perm n}`
  rw [convexHull_eq]
  refine ⟨Equiv.Perm (Fin N), Finset.univ, W_perm,
    fun σ => ∏ i : Fin N, (lam (color i) + fullBSpec B_idx μ₀ μ (σ i)),
    fun σ _ => hW_nn σ, hW_sum, ?_, ?_⟩
  · intro σ _
    let τ : Equiv.Perm n := e.symm.trans (σ.trans e)
    refine ⟨τ, ?_⟩
    rw [← Fintype.prod_equiv e (fun i : Fin N => d1 (e i) + d2 (τ (e i)))
      (fun x : n => d1 x + d2 (τ x)) (fun _ => rfl)]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hτ : τ (e i) = e (σ i) := by simp [τ]
    rw [hτ]
    change d1' i + d2' (σ i) = lam (color i) + fullBSpec B_idx μ₀ μ (σ i)
    rw [hd1_eq i, ← hd2_eq]
  · simp only [Finset.centerMass, hW_sum, inv_one, one_smul, Complex.real_smul]

/-- **Theorem 5B (Swapped Form):** `B` has at most 3 distinct eigenvalues `(r₁, r₂, r₃)` and `A`
has spectrum `(λ₀^{N-3}, λ₁, λ₂, λ₃)` (or any coarsening). -/
theorem marcus_de_oliveira_three_eig_N_minus_3_swapped
    (n : Type*) [Fintype n] [DecidableEq n]
    (d1 d2 : n → ℂ) (U1 U2 : unitary (Matrix n n ℂ))
    (hA : ∃ lam0 : ℂ, (Finset.univ.filter fun i : n => d1 i ≠ lam0).card ≤ 3)
    (h3 : (Finset.univ.image d2).card ≤ 3) :
    (U1 * Matrix.diagonal d1 * star U1 + U2 * Matrix.diagonal d2 * star U2).det
      ∈ convexHull ℝ { ∏ i, (d1 i + d2 (σ i)) | σ : Equiv.Perm n } := by
  have hswap := marcus_de_oliveira_three_eig_N_minus_3 n d2 d1 U2 U1 h3 hA
  rw [add_comm]
  have hset : { ∏ i : n, (d2 i + d1 (σ i)) | σ : Equiv.Perm n } =
      { ∏ i : n, (d1 i + d2 (σ i)) | σ : Equiv.Perm n } := by
    ext z
    constructor
    · rintro ⟨σ, rfl⟩
      refine ⟨σ.symm, ?_⟩
      rw [← Fintype.prod_equiv σ (fun i => d1 (σ i) + d2 (σ.symm (σ i)))
        (fun j => d1 j + d2 (σ.symm j)) (fun _ => rfl)]
      refine Finset.prod_congr rfl fun i _ => by simp [add_comm]
    · rintro ⟨σ, rfl⟩
      refine ⟨σ.symm, ?_⟩
      rw [← Fintype.prod_equiv σ (fun i => d2 (σ i) + d1 (σ.symm (σ i)))
        (fun j => d2 j + d1 (σ.symm j)) (fun _ => rfl)]
      refine Finset.prod_congr rfl fun i _ => by simp [add_comm]
  rwa [hset] at hswap


end MarcusDeOliveira3Eig

end
end

end Papers.marcus_de_oliveira_3eig_povm
