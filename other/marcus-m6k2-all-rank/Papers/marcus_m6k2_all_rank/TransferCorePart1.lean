module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Complete Unconditional Resolution of Marcus's Block-Permanent Conjecture at
Order Six via a Three-Channel Multi-Bend Walled-Brauer Decomposition and Exact Rational LDL^T
Certificates",
Hexagon 2612.01617v1 (2026), https://hexagonmath.org/2612.01617v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/marcus-m6k2-all-rank-lean/tree/a6dce2be715c915219d20857f9a04a78dfa0332c
-/

public import Papers.marcus_m6k2_all_rank.Definitions


/-!
# TransferCorePart1
-/
namespace Papers.marcus_m6k2_all_rank

@[expose] public section

/-
# Core 3-Channel Transfer Weights, Double-Coset Invariance, and Coset Decompositions (Marcus m = 6,
k = 2)

This module proves unconditionally (zero `sorry`, zero `native_decide`, standard axioms only):
1. Routing matrix infrastructure for `(m = 6, k = 2)` (`IsRouting6`, `isUnsplit`, `splitInd`,
   `conjPerm`, `liftBlockPerm`, `routingOfPerm`, and all wreath/block-local equivariance lemmas).
2. Unified parametric `(S_A × S_B)^2 ⋊ ℤ_2`-invariant `orbitKey a M` separating ALL `387`
double-coset+transpose
   orbits across all three channels (`45` in `(5+1*)`, `142` in `(4+2*)`, `200` in `(3+3*)`) with
   ZERO collisions.
3. Exact 387-coefficient integer weights `1,200,000 * Q*_{5+1*}`, `1,200,000 * Q*_{4+2*}`,
`1,200,000 * Q*_{3+3*}`
   matching `anc/marcus_m6k2_q.txt`, with:
   - `q51_zero_cap`, `q42_zero_cap`, `q33_zero_cap` (all `26/26` zero-cap orbits identically `0`),
   - `q51_inv`, `q42_inv`, `q33_inv` (exact `(S_A × S_B)^2` double-coset invariance),
   - `q51_transpose`, `q42_transpose`, `q33_transpose` (exact transpose invariance),
   - Pure-kernel `decide` verification of all `387/387` orbit representatives.
4. Exact coset decompositions for `S_6 / (S_5 × S_1)` (`6` subsets), `S_6 / (S_4 × S_2)` (`15`
subsets),
   and `S_6 / (S_3 × S_3)` (`20` subsets), proving `avgS6 M = 12 * avg41 M`, `avg41_conjPerm`, and
   `avg41_transpose`.
5. Ultra-fast flat-`ℕ` kernel evaluator `avg41Flat` with exact equivalence `avg41Flat_eq_avg41`.
-/


open scoped BigOperators Matrix
open Equiv Finset Matrix

namespace Marcus62

/-! ## Section 1: `(6, 2)` Routing Matrices, Block Permutations, and `routingOfPerm` -/

/-- A `6 × 6` natural-number matrix is a `(6, 2)`-routing matrix if all row and column sums equal
    `2`. -/
def IsRouting6 (M : Matrix (Fin 6) (Fin 6) ℕ) : Prop :=
  (∀ i : Fin 6, ∑ j : Fin 6, M i j = 2) ∧ (∀ j : Fin 6, ∑ i : Fin 6, M i j = 2)

/-- A routing matrix is unsplit iff every row contains a `2` (equivalently `2 * P` for some `P ∈
    S_6`). -/
def isUnsplit (M : Matrix (Fin 6) (Fin 6) ℕ) : Prop :=
  ∀ i : Fin 6, ∃ j : Fin 6, M i j = 2

instance (M : Matrix (Fin 6) (Fin 6) ℕ) : Decidable (isUnsplit M) :=
  decidable_of_iff
    (((List.finRange 6).all fun i => (List.finRange 6).any fun j => decide (M i j = 2)) = true)
    (by simp [isUnsplit])

/-- Split indicator `1_{b(M) > 0}` as an integer (`0` if unsplit, `1` if split). -/
def splitInd (M : Matrix (Fin 6) (Fin 6) ℕ) : ℤ :=
  if isUnsplit M then 0 else 1

/-- Conjugate a `6 × 6` matrix by a permutation `π ∈ Perm (Fin 6)`. -/
def conjPerm (π : Perm (Fin 6)) (M : Matrix (Fin 6) (Fin 6) ℕ) : Matrix (Fin 6) (Fin 6) ℕ :=
  M.submatrix π π

lemma conjPerm_mul (π₁ π₂ : Perm (Fin 6)) (M : Matrix (Fin 6) (Fin 6) ℕ) :
    conjPerm π₁ (conjPerm π₂ M) = conjPerm (π₂ * π₁) M := rfl

lemma conjPerm_transpose (π : Perm (Fin 6)) (M : Matrix (Fin 6) (Fin 6) ℕ) :
    (conjPerm π M)ᵀ = conjPerm π Mᵀ := rfl

lemma isRouting6_conjPerm {π : Perm (Fin 6)} {M : Matrix (Fin 6) (Fin 6) ℕ} (hM : IsRouting6 M) :
    IsRouting6 (conjPerm π M) := by
  constructor
  · intro i
    simpa [conjPerm, submatrix_apply] using
      (Equiv.sum_comp π (fun j => M (π i) j)).trans (hM.1 (π i))
  · intro j
    simpa [conjPerm, submatrix_apply] using
      (Equiv.sum_comp π (fun i => M i (π j))).trans (hM.2 (π j))

lemma isRouting6_transpose {M : Matrix (Fin 6) (Fin 6) ℕ} (hM : IsRouting6 M) :
    IsRouting6 Mᵀ := ⟨hM.2, hM.1⟩

lemma isUnsplit_conjPerm_iff (π : Perm (Fin 6)) (M : Matrix (Fin 6) (Fin 6) ℕ) :
    isUnsplit (conjPerm π M) ↔ isUnsplit M := by
  constructor
  · intro h i
    obtain ⟨j, hj⟩ := h (π.symm i)
    exact ⟨π j, by simpa [conjPerm, submatrix_apply] using hj⟩
  · intro h i
    obtain ⟨j, hj⟩ := h (π i)
    exact ⟨π.symm j, by simpa [conjPerm, submatrix_apply] using hj⟩

lemma splitInd_conjPerm (π : Perm (Fin 6)) (M : Matrix (Fin 6) (Fin 6) ℕ) :
    splitInd (conjPerm π M) = splitInd M := by
  simp [splitInd, isUnsplit_conjPerm_iff]

lemma isUnsplit_transpose_of_isRouting6 {M : Matrix (Fin 6) (Fin 6) ℕ} (hM : IsRouting6 M)
    (hu : isUnsplit M) : isUnsplit Mᵀ := by
  choose f hf using hu
  have hfinj : Function.Injective f := by
    intro i₁ i₂ hEq
    by_contra hne
    have hcol : ∑ i : Fin 6, M i (f i₁) = 2 := hM.2 (f i₁)
    have hsub : ({i₁, i₂} : Finset (Fin 6)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset (f := fun i => M i (f i₁)) hsub
    rw [Finset.sum_pair hne, hf i₁, hEq, hf i₂] at hle
    rw [hEq] at hcol
    omega
  have hsurj := (Finite.injective_iff_surjective.mp hfinj)
  intro j
  obtain ⟨i, hi⟩ := hsurj j
  exact ⟨i, by simpa [transpose_apply, hi] using hf i⟩

lemma isUnsplit_transpose_iff {M : Matrix (Fin 6) (Fin 6) ℕ} (hM : IsRouting6 M) :
    isUnsplit Mᵀ ↔ isUnsplit M :=
  ⟨fun h => isUnsplit_transpose_of_isRouting6 (isRouting6_transpose hM) h,
   isUnsplit_transpose_of_isRouting6 hM⟩

lemma splitInd_transpose {M : Matrix (Fin 6) (Fin 6) ℕ} (hM : IsRouting6 M) :
    splitInd Mᵀ = splitInd M := by
  simp [splitInd, isUnsplit_transpose_iff hM]

/-- Lift a block permutation `π ∈ Perm (Fin 6)` to `Perm (Fin 12)` acting on the 6 blocks of size 2.
-/
def liftBlockPerm (π : Perm (Fin 6)) : Perm (Fin 12) where
  toFun i := blockIdx (π (blockIdx.symm i).1, (blockIdx.symm i).2)
  invFun i := blockIdx (π.symm (blockIdx.symm i).1, (blockIdx.symm i).2)
  left_inv i := by simp
  right_inv i := by simp

@[simp]
lemma liftBlockPerm_apply (π : Perm (Fin 6)) (a : Fin 6) (p : Fin 2) :
    liftBlockPerm π (blockIdx (a, p)) = blockIdx (π a, p) := by
  simp [liftBlockPerm]

lemma liftBlockPerm_symm (π : Perm (Fin 6)) :
    (liftBlockPerm π).symm = liftBlockPerm π.symm := rfl

lemma liftBlockPerm_mul (π₁ π₂ : Perm (Fin 6)) :
    liftBlockPerm (π₁ * π₂) = liftBlockPerm π₁ * liftBlockPerm π₂ := by
  refine Equiv.ext fun i => ?_
  obtain ⟨⟨a, p⟩, rfl⟩ := blockIdx.surjective i
  simp [Perm.mul_apply]

/-- The `6 × 6` routing matrix `M(σ)` of a permutation `σ ∈ Perm (Fin 12)`:
    `M(σ)_{a, b} = #{p ∈ Fin 2 | blk(σ(2a + p)) = b}`. -/
def routingOfPerm (σ : Perm (Fin 12)) : Matrix (Fin 6) (Fin 6) ℕ :=
  fun a b => ∑ p : Fin 2, if (blockIdx.symm (σ (blockIdx (a, p)))).1 = b then 1 else 0

lemma isRouting6_routingOfPerm (σ : Perm (Fin 12)) : IsRouting6 (routingOfPerm σ) := by
  constructor
  · intro a
    simp only [routingOfPerm]
    rw [Finset.sum_comm]
    simp
  · intro b
    simp only [routingOfPerm]
    rw [← Fintype.sum_prod_type', Equiv.sum_comp blockIdx
      (fun i : Fin 12 => if (blockIdx.symm (σ i)).1 = b then (1 : ℕ) else 0)]
    rw [Equiv.sum_comp σ (fun j : Fin 12 => if (blockIdx.symm j).1 = b then (1 : ℕ) else 0)]
    rw [← Equiv.sum_comp blockIdx (fun j : Fin 12 => if (blockIdx.symm j).1 =
      b then (1 : ℕ) else 0)]
    rw [Fintype.sum_prod_type]
    simp

lemma routingOfPerm_inv (σ : Perm (Fin 12)) :
    routingOfPerm σ⁻¹ = (routingOfPerm σ)ᵀ := by
  ext a b
  simp only [routingOfPerm, transpose_apply]
  have hL :
      (∑ p : Fin 2, if (blockIdx.symm (σ⁻¹ (blockIdx (a, p)))).1 = b then (1 : ℕ) else 0) =
      ∑ p : Fin 2, ∑ q : Fin 2, if σ⁻¹ (blockIdx (a, p)) = blockIdx (b, q) then 1 else 0 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : (blockIdx.symm (σ⁻¹ (blockIdx (a, p)))).1 = b
    · rw [ite_eq_left h]
      set q0 := (blockIdx.symm (σ⁻¹ (blockIdx (a, p)))).2
      rw [Finset.sum_eq_single q0]
      · have hEq : σ⁻¹ (blockIdx (a, p)) = blockIdx (b, q0) := by
          conv_lhs => rw [← blockIdx.apply_symm_apply (σ⁻¹ (blockIdx (a, p)))]
          exact congr_arg blockIdx (Prod.ext h rfl)
        rw [ite_eq_left hEq]
      · intro q _ hq
        rw [ite_eq_right]
        intro hEq
        have := congr_arg (fun z => (blockIdx.symm z).2) hEq
        exact hq (by simpa [q0] using this.symm)
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · rw [ite_eq_right h]
      symm
      refine Finset.sum_eq_zero fun q _ => ite_eq_right fun hEq => h ?_
      have := congr_arg (fun z => (blockIdx.symm z).1) hEq
      simpa using this
  have hR :
      (∑ q : Fin 2, if (blockIdx.symm (σ (blockIdx (b, q)))).1 = a then (1 : ℕ) else 0) =
      ∑ q : Fin 2, ∑ p : Fin 2, if σ (blockIdx (b, q)) = blockIdx (a, p) then 1 else 0 := by
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : (blockIdx.symm (σ (blockIdx (b, q)))).1 = a
    · rw [ite_eq_left h]
      set p0 := (blockIdx.symm (σ (blockIdx (b, q)))).2
      rw [Finset.sum_eq_single p0]
      · have hEq : σ (blockIdx (b, q)) = blockIdx (a, p0) := by
          conv_lhs => rw [← blockIdx.apply_symm_apply (σ (blockIdx (b, q)))]
          exact congr_arg blockIdx (Prod.ext h rfl)
        rw [ite_eq_left hEq]
      · intro p _ hp
        rw [ite_eq_right]
        intro hEq
        have := congr_arg (fun z => (blockIdx.symm z).2) hEq
        exact hp (by simpa [p0] using this.symm)
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · rw [ite_eq_right h]
      symm
      refine Finset.sum_eq_zero fun p _ => ite_eq_right fun hEq => h ?_
      have := congr_arg (fun z => (blockIdx.symm z).1) hEq
      simpa using this
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  have hiff : σ.symm (blockIdx (a, p)) = blockIdx (b, q) ↔ σ (blockIdx (b, q)) = blockIdx (a, p) :=
    ⟨fun h => by rw [← h, Equiv.apply_symm_apply], fun h => by rw [← h, Equiv.symm_apply_apply]⟩
  change (if σ.symm (blockIdx (a, p)) = blockIdx (b, q) then 1 else 0) =
    if σ (blockIdx (b, q)) = blockIdx (a, p) then 1 else 0
  simp only [hiff]

lemma routingOfPerm_blockLocalPerm_left (τ : Fin 6 → Perm (Fin 2)) (σ : Perm (Fin 12)) :
    routingOfPerm (blockLocalPerm τ * σ) = routingOfPerm σ := by
  ext a b
  simp only [routingOfPerm, Perm.mul_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hblk : (blockIdx.symm (blockLocalPerm τ (σ (blockIdx (a, p))))).1 =
      (blockIdx.symm (σ (blockIdx (a, p)))).1 := by
    obtain ⟨⟨c, q⟩, hz⟩ := blockIdx.surjective (σ (blockIdx (a, p)))
    rw [← hz]
    simp [blockLocalPerm_apply]
  simp only [hblk]

lemma routingOfPerm_blockLocalPerm_right (σ : Perm (Fin 12)) (τ : Fin 6 → Perm (Fin 2)) :
    routingOfPerm (σ * blockLocalPerm τ) = routingOfPerm σ := by
  ext a b
  simp only [routingOfPerm, Perm.mul_apply, blockLocalPerm_apply]
  exact Equiv.sum_comp (τ a) (fun p : Fin 2 => if (blockIdx.symm (σ (blockIdx (a,
    p)))).1 = b then 1 else 0)

lemma routingOfPerm_liftBlockPerm (πL πR : Perm (Fin 6)) (σ : Perm (Fin 12)) :
    routingOfPerm (liftBlockPerm πL * σ * liftBlockPerm πR) =
      (routingOfPerm σ).submatrix πR πL.symm := by
  ext a b
  simp only [routingOfPerm, submatrix_apply, Perm.mul_apply, liftBlockPerm_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hblk : (blockIdx.symm (liftBlockPerm πL (σ (blockIdx (πR a, p))))).1 =
      πL (blockIdx.symm (σ (blockIdx (πR a, p)))).1 := by
    obtain ⟨⟨c, q⟩, hz⟩ := blockIdx.surjective (σ (blockIdx (πR a, p)))
    rw [← hz]
    simp [liftBlockPerm_apply]
  have hiff : πL (blockIdx.symm (σ (blockIdx (πR a, p)))).1 = b ↔
      (blockIdx.symm (σ (blockIdx (πR a, p)))).1 = πL.symm b :=
    ⟨fun h => by rw [← h, Equiv.symm_apply_apply], fun h => by rw [h, Equiv.apply_symm_apply]⟩
  simp only [hblk, hiff]

lemma routingOfPerm_conj_block (π : Perm (Fin 6)) (σ : Perm (Fin 12)) :
    routingOfPerm ((liftBlockPerm π)⁻¹ * σ * liftBlockPerm π) =
      conjPerm π (routingOfPerm σ) := by
  have hinv : (liftBlockPerm π)⁻¹ = liftBlockPerm π.symm := rfl
  rw [hinv, routingOfPerm_liftBlockPerm]
  rfl

/-! ## Section 2: Unified Parametric `(S_A × S_B)^2 ⋊ ℤ_2`-Invariant Orbit Key & Exact 3-Channel
BSTs -/

/-- Unrolled sum over `Fin 6`. -/
@[inline] def sum6 (f : Fin 6 → ℕ) : ℕ := f 0 + f 1 + f 2 + f 3 + f 4 + f 5

lemma sum6_eq (f : Fin 6 → ℕ) : sum6 f = ∑ i : Fin 6, f i := by
  simp only [sum6, Fin.sum_univ_six]

/-- Prime modulus `2^31 - 1` used in the collision-free orbit key. -/
def keyMod : ℕ := 2147483647

/-- Split-block color weight: `1` for covariant indices `< a`, `3` for bent indices `≥ a`. -/
@[inline] def colorA (a : ℕ) (k : Fin 6) : ℕ :=
  if k.val < a then 1 else 3

/-- A permutation `π ∈ Perm (Fin 6)` preserves the `(a, 6 - a)` split iff it maps `< a` to `< a`. -/
def IsSplitPerm (a : ℕ) (π : Perm (Fin 6)) : Prop :=
  ∀ k : Fin 6, (π k).val < a ↔ k.val < a

lemma isSplitPerm_symm {a : ℕ} {π : Perm (Fin 6)} (h : IsSplitPerm a π) :
    IsSplitPerm a π.symm := fun k => by
  have := h (π.symm k)
  simpa using this.symm

lemma colorA_splitPerm {a : ℕ} {π : Perm (Fin 6)} (h : IsSplitPerm a π) (k : Fin 6) :
    colorA a (π k) = colorA a k := by
  simp only [colorA, h k]

/-- Total crossing edge weight between `{i | i < a}` and `{j | j ≥ a}` (`0` iff zero-cap!). -/
def crossCap (a : ℕ) (M : Matrix (Fin 6) (Fin 6) ℕ) : ℕ :=
  sum6 fun i => sum6 fun j => if (decide (i.val < a) != decide (j.val < a)) then M i j else 0

lemma crossCap_splitInv (a : ℕ) (M : Matrix (Fin 6) (Fin 6) ℕ)
    {πL πR : Perm (Fin 6)} (hL : IsSplitPerm a πL) (hR : IsSplitPerm a πR) :
    crossCap a (M.submatrix πL πR) = crossCap a M := by
  simp only [crossCap, sum6_eq, submatrix_apply]
  have hdec : ∀ i j : Fin 6,
      (decide (i.val < a) != decide (j.val < a)) = (decide ((πL i).val < a) != decide ((πR j).val <
        a)) := by
    intro i j
    have h1 : decide ((πL i).val < a) = decide (i.val < a) := by simp [hL i]
    have h2 : decide ((πR j).val < a) = decide (j.val < a) := by simp [hR j]
    rw [h1, h2]
  trans (∑ i : Fin 6, ∑ j : Fin 6,
      if (decide ((πL i).val < a) != decide ((πR j).val < a)) then M (πL i) (πR j) else 0)
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hdec i j]
  trans (∑ i : Fin 6, ∑ j : Fin 6,
      if (decide ((πL i).val < a) != decide (j.val < a)) then M (πL i) j else 0)
  · refine Finset.sum_congr rfl fun i _ =>
      Equiv.sum_comp πR (fun j => if (decide ((πL i).val < a) != decide (j.val <
        a)) then M (πL i) j else 0)
  exact Equiv.sum_comp πL (fun i => ∑ j : Fin 6, if (decide (i.val < a) != decide (j.val <
    a)) then M i j else 0)

lemma crossCap_transpose (a : ℕ) (M : Matrix (Fin 6) (Fin 6) ℕ) :
    crossCap a Mᵀ = crossCap a M := by
  simp only [crossCap, sum6_eq, transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [bne_comm]

/-! ### Unified `halfKey` and `orbitKey` (One Definition, One Proof for All 3 Channels!) -/

/-- Helper key evaluator for routing matrix row-vector lookup. -/
def hkV (a : ℕ) (M : Matrix (Fin 6) (Fin 6) ℕ) (i : Fin 6) : ℕ :=
  colorA a i + 5 * sum6 fun j => M i j * (colorA a j + 7 * M i j)

/-- Auxiliary def `hkW`. -/
def hkW (a : ℕ) (M : Matrix (Fin 6) (Fin 6) ℕ) (i k : Fin 6) : ℕ :=
  M i k * (colorA a i * colorA a k + 2 * M i k)

/-- Auxiliary def `hkG`. -/
def hkG (a : ℕ) (M : Matrix (Fin 6) (Fin 6) ℕ) (i j : Fin 6) : ℕ :=
  sum6 fun k => hkW a M i k * hkW a M j k

/-- Auxiliary def `hkG1`. -/
def hkG1 (a : ℕ) (M : Matrix (Fin 6) (Fin 6) ℕ) (i : Fin 6) : ℕ :=
  sum6 fun j => colorA a j * hkG a M i j

/-- Auxiliary def `hkG2`. -/
def hkG2 (a : ℕ) (M : Matrix (Fin 6) (Fin 6) ℕ) (i : Fin 6) : ℕ :=
  sum6 fun j => hkV a M j * hkG a M i j

/-- One-sided `(S_a × S_b)^2`-invariant hash `halfKey a M` (combined with `halfKey a Mᵀ` for
    transpose symmetry). -/
def halfKey (a : ℕ) (M : Matrix (Fin 6) (Fin 6) ℕ) : ℕ :=
  let f1 := (sum6 fun i => colorA a i * hkV a M i * hkV a M i) % keyMod
  let f2 := (sum6 fun i => hkG1 a M i * hkG1 a M i) % keyMod
  let f3 := (sum6 fun i => colorA a i * hkG2 a M i) % keyMod
  let f4 := (sum6 fun i => hkG2 a M i * hkG2 a M i) % keyMod
  let f5 := (sum6 fun i => sum6 fun j => hkG a M i j * hkG a M i j) % keyMod
  let f6 := (sum6 fun i => sum6 fun j => colorA a i * colorA a j * hkG a M i j *
    hkG a M i j) % keyMod
  let tr3 :=
    if a == 4 then
      (sum6 fun i => sum6 fun j => sum6 fun k => hkG a M i j * hkG a M j k * hkG a M k i) % keyMod
    else 0
  (f1 + 1000003 * f2 + 1000033 * f3 + 1000037 * f4 + 1000039 * f5 + 1000081 * f6 + 1000099 * tr3) %
  keyMod

/-- Manifestly `(S_a × S_b)^2 ⋊ ℤ_2`-invariant orbit key separating all 45 `(51)`, 142 `(42)`,
    and 200 `(33)` double-coset+transpose orbits with zero collisions. -/
def orbitKey (a : ℕ) (M : Matrix (Fin 6) (Fin 6) ℕ) : ℕ :=
  let x := halfKey a M
  let y := halfKey a Mᵀ
  ((x + y) + 1000117 * ((x * y) % keyMod)) % keyMod

lemma hk_v_splitInv (a : ℕ) (M : Matrix (Fin 6) (Fin 6) ℕ)
    {πL πR : Perm (Fin 6)} (hL : IsSplitPerm a πL) (hR : IsSplitPerm a πR) (i : Fin 6) :
    hkV a (M.submatrix πL πR) i = hkV a M (πL i) := by
  simp only [hkV, sum6_eq, submatrix_apply, ← colorA_splitPerm hL i]
  congr 2
  trans (∑ j : Fin 6, M (πL i) (πR j) * (colorA a (πR j) + 7 * M (πL i) (πR j)))
  · refine Finset.sum_congr rfl fun j _ => by rw [colorA_splitPerm hR j]
  exact Equiv.sum_comp πR (fun j => M (πL i) j * (colorA a j + 7 * M (πL i) j))

lemma hk_W_splitInv (a : ℕ) (M : Matrix (Fin 6) (Fin 6) ℕ)
    {πL πR : Perm (Fin 6)} (hL : IsSplitPerm a πL) (hR : IsSplitPerm a πR) (i k : Fin 6) :
    hkW a (M.submatrix πL πR) i k = hkW a M (πL i) (πR k) := by
  simp only [hkW, submatrix_apply, colorA_splitPerm hL i, colorA_splitPerm hR k]

lemma hk_G_splitInv (a : ℕ) (M : Matrix (Fin 6) (Fin 6) ℕ)
    {πL πR : Perm (Fin 6)} (hL : IsSplitPerm a πL) (hR : IsSplitPerm a πR) (i j : Fin 6) :
    hkG a (M.submatrix πL πR) i j = hkG a M (πL i) (πL j) := by
  simp only [hkG, sum6_eq, hk_W_splitInv a M hL hR]
  exact Equiv.sum_comp πR (fun k => hkW a M (πL i) k * hkW a M (πL j) k)

lemma hk_g1_splitInv (a : ℕ) (M : Matrix (Fin 6) (Fin 6) ℕ)
    {πL πR : Perm (Fin 6)} (hL : IsSplitPerm a πL) (hR : IsSplitPerm a πR) (i : Fin 6) :
    hkG1 a (M.submatrix πL πR) i = hkG1 a M (πL i) := by
  simp only [hkG1, sum6_eq, hk_G_splitInv a M hL hR]
  trans (∑ j : Fin 6, colorA a (πL j) * hkG a M (πL i) (πL j))
  · refine Finset.sum_congr rfl fun j _ => by rw [colorA_splitPerm hL j]
  exact Equiv.sum_comp πL (fun j => colorA a j * hkG a M (πL i) j)

lemma hk_g2_splitInv (a : ℕ) (M : Matrix (Fin 6) (Fin 6) ℕ)
    {πL πR : Perm (Fin 6)} (hL : IsSplitPerm a πL) (hR : IsSplitPerm a πR) (i : Fin 6) :
    hkG2 a (M.submatrix πL πR) i = hkG2 a M (πL i) := by
  simp only [hkG2, sum6_eq, hk_v_splitInv a M hL hR, hk_G_splitInv a M hL hR]
  exact Equiv.sum_comp πL (fun j => hkV a M j * hkG a M (πL i) j)

theorem halfKey_splitInv (a : ℕ) (M : Matrix (Fin 6) (Fin 6) ℕ)
    {πL πR : Perm (Fin 6)} (hL : IsSplitPerm a πL) (hR : IsSplitPerm a πR) :
    halfKey a (M.submatrix πL πR) = halfKey a M := by
  unfold halfKey
  have hf1 : (sum6 fun i => colorA a i * hkV a (M.submatrix πL πR) i *
    hkV a (M.submatrix πL πR) i) =
      sum6 fun i => colorA a i * hkV a M i * hkV a M i := by
    simp only [sum6_eq, hk_v_splitInv a M hL hR]
    trans (∑ i : Fin 6, colorA a (πL i) * hkV a M (πL i) * hkV a M (πL i))
    · refine Finset.sum_congr rfl fun i _ => by rw [colorA_splitPerm hL i]
    exact Equiv.sum_comp πL (fun i => colorA a i * hkV a M i * hkV a M i)
  have hf2 : (sum6 fun i => hkG1 a (M.submatrix πL πR) i * hkG1 a (M.submatrix πL πR) i) =
      sum6 fun i => hkG1 a M i * hkG1 a M i := by
    simp only [sum6_eq, hk_g1_splitInv a M hL hR]
    exact Equiv.sum_comp πL (fun i => hkG1 a M i * hkG1 a M i)
  have hf3 : (sum6 fun i => colorA a i * hkG2 a (M.submatrix πL πR) i) =
      sum6 fun i => colorA a i * hkG2 a M i := by
    simp only [sum6_eq, hk_g2_splitInv a M hL hR]
    trans (∑ i : Fin 6, colorA a (πL i) * hkG2 a M (πL i))
    · refine Finset.sum_congr rfl fun i _ => by rw [colorA_splitPerm hL i]
    exact Equiv.sum_comp πL (fun i => colorA a i * hkG2 a M i)
  have hf4 : (sum6 fun i => hkG2 a (M.submatrix πL πR) i * hkG2 a (M.submatrix πL πR) i) =
      sum6 fun i => hkG2 a M i * hkG2 a M i := by
    simp only [sum6_eq, hk_g2_splitInv a M hL hR]
    exact Equiv.sum_comp πL (fun i => hkG2 a M i * hkG2 a M i)
  have hf5 : (sum6 fun i => sum6 fun j => hkG a (M.submatrix πL πR) i j *
    hkG a (M.submatrix πL πR) i j) =
      sum6 fun i => sum6 fun j => hkG a M i j * hkG a M i j := by
    simp only [sum6_eq, hk_G_splitInv a M hL hR]
    trans (∑ i : Fin 6, ∑ j : Fin 6, hkG a M (πL i) j * hkG a M (πL i) j)
    · refine Finset.sum_congr rfl fun i _ =>
        Equiv.sum_comp πL (fun j => hkG a M (πL i) j * hkG a M (πL i) j)
    exact Equiv.sum_comp πL (fun i => ∑ j : Fin 6, hkG a M i j * hkG a M i j)
  have hf6 : (sum6 fun i => sum6 fun j => colorA a i * colorA a j *
      hkG a (M.submatrix πL πR) i j * hkG a (M.submatrix πL πR) i j) =
      sum6 fun i => sum6 fun j => colorA a i * colorA a j * hkG a M i j * hkG a M i j := by
    simp only [sum6_eq, hk_G_splitInv a M hL hR]
    trans (∑ i : Fin 6, ∑ j : Fin 6, colorA a (πL i) * colorA a (πL j) * hkG a M (πL i) (πL j) * hkG
    a M (πL i) (πL j))
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [colorA_splitPerm hL i, colorA_splitPerm hL j]
    trans (∑ i : Fin 6, ∑ j : Fin 6, colorA a (πL i) * colorA a j * hkG a M (πL i) j * hkG a M (πL
    i) j)
    · refine Finset.sum_congr rfl fun i _ =>
        Equiv.sum_comp πL (fun j => colorA a (πL i) * colorA a j * hkG a M (πL i) j *
          hkG a M (πL i) j)
    exact Equiv.sum_comp πL (fun i => ∑ j : Fin 6,
      colorA a i * colorA a j * hkG a M i j * hkG a M i j)
  have htr3 : (sum6 fun i => sum6 fun j => sum6 fun k =>
      hkG a (M.submatrix πL πR) i j * hkG a (M.submatrix πL πR) j k * hkG a (M.submatrix πL πR) k i)
      =
      sum6 fun i => sum6 fun j => sum6 fun k => hkG a M i j * hkG a M j k * hkG a M k i := by
    simp only [sum6_eq, hk_G_splitInv a M hL hR]
    trans (∑ i : Fin 6, ∑ j : Fin 6, ∑ k : Fin 6, hkG a M (πL i) (πL j) * hkG a M (πL j) k * hkG a M
    k (πL i))
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Equiv.sum_comp πL (fun k => hkG a M (πL i) (πL j) * hkG a M (πL j) k * hkG a M k (πL i))
    trans (∑ i : Fin 6, ∑ j : Fin 6, ∑ k : Fin 6, hkG a M (πL i) j * hkG a M j k * hkG a M k (πL i))
    · refine Finset.sum_congr rfl fun i _ =>
        Equiv.sum_comp πL (fun j => ∑ k : Fin 6, hkG a M (πL i) j * hkG a M j k * hkG a M k (πL i))
    exact Equiv.sum_comp πL (fun i => ∑ j : Fin 6, ∑ k : Fin 6,
      hkG a M i j * hkG a M j k * hkG a M k i)
  simp only [hf1, hf2, hf3, hf4, hf5, hf6, htr3]

theorem orbitKey_splitInv (a : ℕ) (M : Matrix (Fin 6) (Fin 6) ℕ)
    {πL πR : Perm (Fin 6)} (hL : IsSplitPerm a πL) (hR : IsSplitPerm a πR) :
    orbitKey a (M.submatrix πL πR) = orbitKey a M := by
  unfold orbitKey
  have ht : (M.submatrix πL πR)ᵀ = Mᵀ.submatrix πR πL := rfl
  rw [ht, halfKey_splitInv a M hL hR, halfKey_splitInv a Mᵀ hR hL]

theorem orbitKey_transpose (a : ℕ) (M : Matrix (Fin 6) (Fin 6) ℕ) :
    orbitKey a Mᵀ = orbitKey a M := by
  unfold orbitKey
  simp only [Matrix.transpose_transpose]
  rw [add_comm (halfKey a Mᵀ) (halfKey a M), mul_comm (halfKey a Mᵀ) (halfKey a M)]

/-! ### Balanced Signed-Integer BSTs for `1,200,000 * (Q*_{5+1*}, Q*_{4+2*}, Q*_{3+3*})` -/

/-- Binary search tree over packed routing keys to integer channel weights. -/
inductive QTree where
  | leaf : QTree
  | node : ℕ → ℤ → QTree → QTree → QTree

/-- Auxiliary def `QTree`. -/
def QTree.lookup (key : ℕ) : QTree → ℤ
  | .leaf => 0
  | .node k v l r =>
      if key < k then l.lookup key
      else if k < key then r.lookup key
      else v

/-- Exact 38-node BST for `1,200,000 * Q*_{5+1*}` (range `[-416760, +1803432]`). -/
def q51BST : QTree :=
  .node 1338602990 939120
    (.node 841408307 1195602
      (.node 472966122 1207056
        (.node 264543209 1164672
          (.node 213471713 1208520
            (.node 42248922 1188162 .leaf .leaf)
            (.leaf))
          (.node 291945361 965784 .leaf .leaf))
        (.node 738250421 951024
          (.node 624446742 607488
            (.node 599121125 917736 .leaf .leaf)
            (.leaf))
          (.node 760972352 1076664 .leaf .leaf)))
      (.node 1049595905 1052832
        (.node 952444758 1803432
          (.node 918560425 1129446
            (.node 917998595 1034808 .leaf .leaf)
            (.leaf))
          (.node 994332641 953952 .leaf .leaf))
        (.node 1191085543 1206660
          (.node 1136356924 1016268
            (.node 1122097429 1199160 .leaf .leaf)
            (.leaf))
          (.node 1226608241 1191564 .leaf .leaf))))
    (.node 1774299062 836052
      (.node 1494392073 1175136
        (.node 1459012746 1132344
          (.node 1408811183 1050954
            (.node 1369475919 1220952 .leaf .leaf)
            (.leaf))
          (.node 1478769105 958176 .leaf .leaf))
        (.node 1753765260 1213752
          (.node 1653383006 1203012
            (.node 1515513672 961854 .leaf .leaf)
            (.leaf))
          (.node 1773997993 992424 .leaf .leaf)))
      (.node 1933741568 999936
        (.node 1829290076 1196184
          (.node 1809664634 (-416760)
            (.node 1788719192 1199142 .leaf .leaf)
            (.leaf))
          (.node 1902043094 1083036 .leaf .leaf))
        (.node 2065615026 1093680
          (.node 1950030422 1104180 .leaf .leaf)
          (.node 2144304328 1095408 .leaf .leaf))))

/-- Exact 132-node BST for `1,200,000 * Q*_{4+2*}` (range `[-306240, +788790]`). -/
def q42BST : QTree :=
  .node 1251773014 (-113160)
    (.node 511834496 91920
      (.node 216034152 (-131520)
        (.node 145599726 99750
          (.node 94856169 61440
            (.node 53186674 40650
              (.node 52735434 (-1080)
                (.node 38101632 94440 .leaf .leaf)
                (.leaf))
              (.node 70625181 44490 .leaf .leaf))
            (.node 131161471 29880
              (.node 124575501 123450 .leaf .leaf)
              (.node 145365970 (-82320) .leaf .leaf)))
          (.node 190415410 (-69360)
            (.node 173133720 (-44640)
              (.node 167650860 94560 .leaf .leaf)
              (.node 181405899 140595 .leaf .leaf))
            (.node 198352948 (-20160)
              (.node 196723844 223800 .leaf .leaf)
              (.node 201688987 26040 .leaf .leaf))))
        (.node 378396063 91560
          (.node 289977091 (-60600)
            (.node 268436566 (-8880)
              (.node 245030414 23280
                (.node 230198342 (-71280) .leaf .leaf)
                (.leaf))
              (.node 289443201 (-229440) .leaf .leaf))
            (.node 334540484 44745
              (.node 300303163 168900 .leaf .leaf)
              (.node 356199284 209520 .leaf .leaf)))
          (.node 462422309 203070
            (.node 398998370 176700
              (.node 378982618 (-175560) .leaf .leaf)
              (.node 402080291 213360 .leaf .leaf))
            (.node 479593441 121320
              (.node 473286894 260160 .leaf .leaf)
              (.node 483274763 75240 .leaf .leaf)))))
      (.node 974800860 152280
        (.node 791510142 (-85800)
          (.node 676662819 (-108480)
            (.node 622413961 18840
              (.node 598356682 (-62760)
                (.node 566161359 243795 .leaf .leaf)
                (.leaf))
              (.node 637008023 185880 .leaf .leaf))
            (.node 692011738 6225
              (.node 682910890 (-26520) .leaf .leaf)
              (.node 742456708 92880 .leaf .leaf)))
          (.node 897544056 (-240)
            (.node 857930000 94440
              (.node 801798839 (-35040) .leaf .leaf)
              (.node 886123372 146430 .leaf .leaf))
            (.node 959336109 (-59280)
              (.node 920189754 (-165600) .leaf .leaf)
              (.node 966259234 (-238800) .leaf .leaf))))
        (.node 1116689776 106590
          (.node 1017380995 89520
            (.node 992709227 137880
              (.node 987657048 58440 .leaf .leaf)
              (.node 1012286316 167760 .leaf .leaf))
            (.node 1113685747 215760
              (.node 1032966823 68520 .leaf .leaf)
              (.node 1115080769 163950 .leaf .leaf)))
          (.node 1187234315 (-172680)
            (.node 1145195543 (-186720)
              (.node 1126694979 (-151080) .leaf .leaf)
              (.node 1182546827 27720 .leaf .leaf))
            (.node 1209853004 83160
              (.node 1203566432 12480 .leaf .leaf)
              (.node 1237917487 125760 .leaf .leaf))))))
    (.node 1682995778 (-56760)
      (.node 1471912547 162765
        (.node 1361306145 105240
          (.node 1329758445 162420
            (.node 1295937326 259020
              (.node 1267847514 25920
                (.node 1254357889 129900 .leaf .leaf)
                (.leaf))
              (.node 1296461120 (-9900) .leaf .leaf))
            (.node 1351707393 281490
              (.node 1344588134 73920 .leaf .leaf)
              (.node 1351887418 120690 .leaf .leaf)))
          (.node 1434342925 117960
            (.node 1394897571 153840
              (.node 1382186061 133260 .leaf .leaf)
              (.node 1401878740 36360 .leaf .leaf))
            (.node 1446001319 (-115920)
              (.node 1444211948 87360 .leaf .leaf)
              (.node 1470285628 295065 .leaf .leaf))))
        (.node 1540998551 290640
          (.node 1511339111 196440
            (.node 1481657947 85425
              (.node 1477811959 133680 .leaf .leaf)
              (.node 1491695428 37620 .leaf .leaf))
            (.node 1522984406 141300
              (.node 1516172213 (-54720) .leaf .leaf)
              (.node 1531725379 8640 .leaf .leaf)))
          (.node 1611394241 313410
            (.node 1571126723 208020
              (.node 1542077649 (-4560) .leaf .leaf)
              (.node 1572724527 (-144960) .leaf .leaf))
            (.node 1652700783 171120
              (.node 1626441710 53280 .leaf .leaf)
              (.node 1652843013 63120 .leaf .leaf)))))
      (.node 1896266277 64320
        (.node 1818198334 123075
          (.node 1780761573 (-306240)
            (.node 1754370653 (-247680)
              (.node 1753140977 (-39840)
                (.node 1715827156 (-18120) .leaf .leaf)
                (.leaf))
              (.node 1779643191 134820 .leaf .leaf))
            (.node 1793652733 36360
              (.node 1783024532 10200 .leaf .leaf)
              (.node 1814477884 (-114480) .leaf .leaf)))
          (.node 1854944369 67440
            (.node 1835080811 511170
              (.node 1834940476 10080 .leaf .leaf)
              (.node 1851885666 124710 .leaf .leaf))
            (.node 1870999923 (-10680)
              (.node 1865829228 123600 .leaf .leaf)
              (.node 1879332014 98040 .leaf .leaf))))
        (.node 1983888690 788790
          (.node 1920912275 47280
            (.node 1910270635 322500
              (.node 1909336862 26280 .leaf .leaf)
              (.node 1920661748 22800 .leaf .leaf))
            (.node 1929017503 145215
              (.node 1927762063 69900 .leaf .leaf)
              (.node 1977617998 (-6600) .leaf .leaf)))
          (.node 2072536500 52770
            (.node 2042893161 161310
              (.node 2003302724 (-32640) .leaf .leaf)
              (.node 2045120878 74520 .leaf .leaf))
            (.node 2141880491 34560
              (.node 2132738006 124830 .leaf .leaf)
              (.node 2145093108 55560 .leaf .leaf))))))

/-- Left subtree of `q33BST`. -/
def q33BSTLeft : QTree :=
  (.node 636222286 295800
    (.node 269523085 (-84240)
      (.node 152328923 543720
        (.node 81890321 74760
          (.node 35019110 202170
            (.node 28508880 136920
              (.node 683797 (-39720) .leaf .leaf)
              (.leaf))
            (.node 62238367 48600
              (.node 41417497 190560 .leaf .leaf)
              (.leaf)))
          (.node 140739391 10320
            (.node 121294808 960
              (.node 119007434 200640 .leaf .leaf)
              (.leaf))
            (.node 151129740 127320
              (.node 141786982 181080 .leaf .leaf)
              (.leaf))))
        (.node 225483389 (-16440)
          (.node 193399951 (-90960)
            (.node 173005906 14760
              (.node 157353333 (-49320) .leaf .leaf)
              (.leaf))
            (.node 216913449 (-147480)
              (.node 209642576 24720 .leaf .leaf)
              (.leaf)))
          (.node 245503101 5160
            (.node 244287608 87240
              (.node 244209208 393720 .leaf .leaf)
              (.leaf))
            (.node 258318912 132720
              (.node 252650272 135240 .leaf .leaf)
              (.leaf)))))
      (.node 518078100 168900
        (.node 401580772 16920
          (.node 355046937 135960
            (.node 299899494 118800
              (.node 299558649 320160 .leaf .leaf)
              (.leaf))
            (.node 389004797 159240
              (.node 377472053 (-61320) .leaf .leaf)
              (.leaf)))
          (.node 490029302 142920
            (.node 477580754 218520
              (.node 446953138 344280 .leaf .leaf)
              (.leaf))
            (.node 507376832 (-51600)
              (.node 498119145 285240 .leaf .leaf)
              (.leaf))))
        (.node 569011429 112440
          (.node 536655486 76920
            (.node 524379789 47640
              (.node 520791930 (-9960) .leaf .leaf)
              (.leaf))
            (.node 558213894 83640
              (.node 541055401 (-68280) .leaf .leaf)
              (.leaf)))
          (.node 581366298 (-15720)
            (.node 579627599 185760
              (.node 575637931 205320 .leaf .leaf)
              (.leaf))
            (.node 627994653 340560
              (.node 608567318 (-54480) .leaf .leaf)
              (.leaf))))))
    (.node 867124582 168480
      (.node 728923971 (-96960)
        (.node 697852308 25440
          (.node 663201243 168360
            (.node 662808106 6960
              (.node 659640297 312240 .leaf .leaf)
              (.leaf))
            (.node 696801938 (-263640)
              (.node 671901225 135120 .leaf .leaf)
              (.leaf)))
          (.node 714255471 50640
            (.node 705747733 64200
              (.node 701867615 (-60360) .leaf .leaf)
              (.leaf))
            (.node 726708571 960
              (.node 716623005 54120 .leaf .leaf)
              (.leaf))))
        (.node 812505742 149400
          (.node 768547723 188280
            (.node 752418468 (-58680)
              (.node 741785413 325440 .leaf .leaf)
              (.leaf))
            (.node 795609489 263340
              (.node 793594437 (-55320) .leaf .leaf)
              (.leaf)))
          (.node 836512264 61680
            (.node 832233476 (-114840)
              (.node 813433491 220560 .leaf .leaf)
              (.leaf))
            (.node 856339718 (-42840)
              (.node 846068103 58320 .leaf .leaf)
              (.leaf)))))
      (.node 956551934 78960
        (.node 894863702 41880
          (.node 879164618 (-63720)
            (.node 874585750 307680
              (.node 870255567 219360 .leaf .leaf)
              (.leaf))
            (.node 891112737 162480
              (.node 884614481 (-84960) .leaf .leaf)
              (.leaf)))
          (.node 937556427 181320
            (.node 926368638 371040
              (.node 897163829 124440 .leaf .leaf)
              (.leaf))
            (.node 953706617 172800
              (.node 941908028 82320 .leaf .leaf)
              (.leaf))))
        (.node 1006298598 164160
          (.node 989388401 301200
            (.node 988918545 (-44040)
              (.node 968121466 127080 .leaf .leaf)
              (.leaf))
            (.node 999707410 122280
              (.node 997051631 (-134640) .leaf .leaf)
              (.leaf)))
          (.node 1037821706 (-6360)
            (.node 1037489035 179400
              (.node 1025008689 (-126960) .leaf .leaf)
              (.leaf))
            (.node 1042133186 151440
              (.node 1041475004 (-57240) .leaf .leaf)
              (.leaf)))))))

/-- Right subtree of `q33BST`. -/
def q33BSTRight : QTree :=
  (.node 1556766604 228960
    (.node 1339129350 (-124080)
      (.node 1184200908 299400
        (.node 1140112929 (-33840)
          (.node 1095274893 194280
            (.node 1084500006 58200
              (.node 1067036999 312720 .leaf .leaf)
              (.leaf))
            (.node 1118724368 86640
              (.node 1096378914 310920 .leaf .leaf)
              (.leaf)))
          (.node 1149184123 10080
            (.node 1148468817 20160
              (.node 1140988354 130680 .leaf .leaf)
              (.leaf))
            (.node 1181640216 147840
              (.node 1163184131 241680 .leaf .leaf)
              (.leaf))))
        (.node 1262059027 286680
          (.node 1235649296 126840
            (.node 1219623308 45840
              (.node 1198103889 177240 .leaf .leaf)
              (.leaf))
            (.node 1259228399 55440
              (.node 1254798927 23400 .leaf .leaf)
              (.leaf)))
          (.node 1290499314 (-57600)
            (.node 1290379219 102000
              (.node 1271622562 61560 .leaf .leaf)
              (.leaf))
            (.node 1308972619 213480
              (.node 1303315357 220320 .leaf .leaf)
              (.leaf)))))
      (.node 1417966664 155400
        (.node 1393676136 (-11880)
          (.node 1352060523 (-11280)
            (.node 1351455233 404160
              (.node 1343733391 (-24960) .leaf .leaf)
              (.leaf))
            (.node 1368558734 (-149520)
              (.node 1362694181 442680 .leaf .leaf)
              (.leaf)))
          (.node 1405662159 93120
            (.node 1403271456 87840
              (.node 1398670326 18000 .leaf .leaf)
              (.leaf))
            (.node 1414520630 111900
              (.node 1405979010 451320 .leaf .leaf)
              (.leaf))))
        (.node 1477310191 242040
          (.node 1460818948 172320
            (.node 1439062930 32640
              (.node 1419034104 42720 .leaf .leaf)
              (.leaf))
            (.node 1468978651 11760
              (.node 1465478146 114720 .leaf .leaf)
              (.leaf)))
          (.node 1506800826 264480
            (.node 1500497284 141600
              (.node 1495293229 65400 .leaf .leaf)
              (.leaf))
            (.node 1550304964 169320
              (.node 1518609712 190680 .leaf .leaf)
              (.leaf))))))
    (.node 1807772605 (-118920)
      (.node 1695022410 116160
        (.node 1623416633 225840
          (.node 1587804772 19440
            (.node 1578644580 80640
              (.node 1565653177 (-29760) .leaf .leaf)
              (.leaf))
            (.node 1622427800 60120
              (.node 1619069925 (-33720) .leaf .leaf)
              (.leaf)))
          (.node 1674641882 150840
            (.node 1669592959 (-31440)
              (.node 1632889706 242640 .leaf .leaf)
              (.leaf))
            (.node 1693014064 (-125280)
              (.node 1692108340 102480 .leaf .leaf)
              (.leaf))))
        (.node 1730947257 104640
          (.node 1715650211 14400
            (.node 1703971748 14400
              (.node 1700121038 85520 .leaf .leaf)
              (.leaf))
            (.node 1730520786 127920
              (.node 1718833163 (-15480) .leaf .leaf)
              (.leaf)))
          (.node 1766635931 29040
            (.node 1758719722 89160
              (.node 1757744152 173640 .leaf .leaf)
              (.leaf))
            (.node 1805277219 112200
              (.node 1784218238 136200 .leaf .leaf)
              (.leaf)))))
      (.node 1950798860 83760
        (.node 1888723871 352680
          (.node 1856592138 (-75840)
            (.node 1849728347 69120
              (.node 1820649520 (-9120) .leaf .leaf)
              (.leaf))
            (.node 1872099844 (-117000)
              (.node 1868379773 46920 .leaf .leaf)
              (.leaf)))
          (.node 1934632417 205540
            (.node 1929251458 51000
              (.node 1907412838 (-48120) .leaf .leaf)
              (.leaf))
            (.node 1939667986 184440
              (.node 1934771332 34320 .leaf .leaf)
              (.leaf))))
        (.node 2031192917 216960
          (.node 2006349629 (-105000)
            (.node 1989049363 257280
              (.node 1969131957 195400 .leaf .leaf)
              (.leaf))
            (.node 2015374099 218640
              (.node 2006850496 206760 .leaf .leaf)
              (.leaf)))
          (.node 2109616866 21240
            (.node 2106199953 278160
              (.node 2067897799 308520 .leaf .leaf)
              (.leaf))
            (.node 2110818051 (-100200)
              (.node 2110571565 71160 .leaf .leaf)
              (.leaf)))))))

/-- Exact 191-node BST for `1,200,000 * Q*_{3+3*}` (range `[-263640, +543720]`). -/
def q33BST : QTree :=
  .node 1059913672 213360 q33BSTLeft q33BSTRight

/-- Exact integer weight `1,200,000 * q*_{5+1*}(M)`, manifestly `0` on all 7 zero-cap orbits. -/
def q51 (M : Matrix (Fin 6) (Fin 6) ℕ) : ℤ :=
  if crossCap 5 M = 0 then 0 else q51BST.lookup (orbitKey 5 M)

/-- Exact integer weight `1,200,000 * q*_{4+2*}(M)`, manifestly `0` on all 10 zero-cap orbits. -/
def q42 (M : Matrix (Fin 6) (Fin 6) ℕ) : ℤ :=
  if crossCap 4 M = 0 then 0 else q42BST.lookup (orbitKey 4 M)

/-- Exact integer weight `1,200,000 * q*_{3+3*}(M)`, manifestly `0` on all 9 zero-cap orbits. -/
def q33 (M : Matrix (Fin 6) (Fin 6) ℕ) : ℤ :=
  if crossCap 3 M = 0 then 0 else q33BST.lookup (orbitKey 3 M)

theorem q51_zero_cap (M : Matrix (Fin 6) (Fin 6) ℕ) (h : crossCap 5 M = 0) : q51 M = 0 := by
  simp [q51, h]

theorem q42_zero_cap (M : Matrix (Fin 6) (Fin 6) ℕ) (h : crossCap 4 M = 0) : q42 M = 0 := by
  simp [q42, h]

theorem q33_zero_cap (M : Matrix (Fin 6) (Fin 6) ℕ) (h : crossCap 3 M = 0) : q33 M = 0 := by
  simp [q33, h]

theorem q51_inv (M : Matrix (Fin 6) (Fin 6) ℕ) {πL πR : Perm (Fin 6)}
    (hL : IsSplitPerm 5 πL) (hR : IsSplitPerm 5 πR) :
    q51 (M.submatrix πL πR) = q51 M := by
  simp only [q51, crossCap_splitInv 5 M hL hR, orbitKey_splitInv 5 M hL hR]

theorem q42_inv (M : Matrix (Fin 6) (Fin 6) ℕ) {πL πR : Perm (Fin 6)}
    (hL : IsSplitPerm 4 πL) (hR : IsSplitPerm 4 πR) :
    q42 (M.submatrix πL πR) = q42 M := by
  simp only [q42, crossCap_splitInv 4 M hL hR, orbitKey_splitInv 4 M hL hR]

theorem q33_inv (M : Matrix (Fin 6) (Fin 6) ℕ) {πL πR : Perm (Fin 6)}
    (hL : IsSplitPerm 3 πL) (hR : IsSplitPerm 3 πR) :
    q33 (M.submatrix πL πR) = q33 M := by
  simp only [q33, crossCap_splitInv 3 M hL hR, orbitKey_splitInv 3 M hL hR]

theorem q51_transpose (M : Matrix (Fin 6) (Fin 6) ℕ) : q51 Mᵀ = q51 M := by
  simp only [q51, crossCap_transpose 5 M, orbitKey_transpose 5 M]

theorem q42_transpose (M : Matrix (Fin 6) (Fin 6) ℕ) : q42 Mᵀ = q42 M := by
  simp only [q42, crossCap_transpose 4 M, orbitKey_transpose 4 M]

theorem q33_transpose (M : Matrix (Fin 6) (Fin 6) ℕ) : q33 Mᵀ = q33 M := by
  simp only [q33, crossCap_transpose 3 M, orbitKey_transpose 3 M]

end Marcus62

end

end Papers.marcus_m6k2_all_rank
