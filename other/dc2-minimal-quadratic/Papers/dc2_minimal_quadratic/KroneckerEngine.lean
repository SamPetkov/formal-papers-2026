module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Minimal Quadratic-Momentum Counterexamples to the Two-Dimensional Dixmier
Conjecture, Four-Variable Jacobian Conjecture, and Poisson Conjecture with Full Lean 4 Kernel
Verification",
Hexagon 2612.01605v1 (2026), https://hexagonmath.org/2612.01605v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/dc2-minimal-quadratic-lean/tree/229390567419b8235d1faf576741d85e2b8f08cc
-/

public import Papers.dc2_minimal_quadratic.WeylA2Core

/-!
# Non-Surjectivity Core and Kronecker Verification Engine

Sections 4-5 of `CanonicalWeylA2`: localized-involution non-surjectivity criterion, `BPoly`,
`mvDeriv`, and Leibniz embedding.
-/

namespace Papers.dc2_minimal_quadratic

@[expose] public section

namespace DC2Minimal.PBW

/-! ### Section 4: Canonical `DC₂(K)` Statement & Non-Surjectivity / Skew-Field Core -/

/-- **Canonical Statement of the Second Weyl Algebra Dixmier Conjecture `DC₂(K)`:**
    Every unital `K`-algebra endomorphism of the canonical second Weyl algebra `A₂(K)`
    is surjective (equivalently, an automorphism, since `A₂(K)` is simple in char 0). -/
def DixmierConjecture2 (K : Type*) [Field K] : Prop :=
  ∀ φ : WeylA2 K →ₐ[K] WeylA2 K, Function.Surjective φ

/-- Non-surjectivity criterion via a localized involution `τ` on `A₂(K)[x⁻¹]`. -/
theorem not_surjective_of_localized_involution
    {K : Type*} [Field K] [CharZero K]
    (φ : WeylA2 K →ₐ[K] WeylA2 K)
    (τ : WeylA2InvX K →ₐ[K] WeylA2InvX K)
    (hX : τ (WeylA2Param.embedInvX (φ WeylA2Param.X)) = WeylA2Param.embedInvX (φ WeylA2Param.X))
    (hQ : τ (WeylA2Param.embedInvX (φ WeylA2Param.Q)) = WeylA2Param.embedInvX (φ WeylA2Param.Q))
    (hP : τ (WeylA2Param.embedInvX (φ WeylA2Param.P)) = WeylA2Param.embedInvX (φ WeylA2Param.P))
    (hZ : τ (WeylA2Param.embedInvX (φ WeylA2Param.Z)) = WeylA2Param.embedInvX (φ WeylA2Param.Z))
    (hflip : τ WeylA2InvXParam.X = -WeylA2InvXParam.X) :
    (∀ a : WeylA2 K, φ a ≠ WeylA2Param.X) ∧ ¬ Function.Surjective φ := by
  have hcomp : τ.comp (WeylA2Param.embedInvX.comp φ) = WeylA2Param.embedInvX.comp φ :=
    WeylA2Param.algHom_ext_gens _ _ hX hQ hP hZ
  have hnot : ∀ a : WeylA2 K, φ a ≠ WeylA2Param.X := by
    intro a ha
    have hfix : τ WeylA2InvXParam.X = WeylA2InvXParam.X := by
      have := congrArg (fun f => f a) hcomp
      simpa [AlgHom.comp_apply, ha, WeylA2Param.embedInvX_X] using this
    have h2 : (WeylA2InvXParam.X : WeylA2InvX K) + WeylA2InvXParam.X = 0 := by
      calc (WeylA2InvXParam.X : WeylA2InvX K) + WeylA2InvXParam.X
          = WeylA2InvXParam.X + (-WeylA2InvXParam.X) := by rw [← hflip, hfix]
        _ = 0 := add_neg_cancel _
    have hc := congrArg (fun u => u.coeff ⟨1, 0, 0, 0⟩) h2
    simp only [WeylA2InvXParam.coeff_add, WeylA2InvXParam.coeff_zero, WeylA2InvXParam.X,
               WeylA2InvXParam.coeff_single_self] at hc
    have htwo : (2 : K) ≠ 0 := by norm_num
    have h2eq : (2 : K) = 1 + 1 := by norm_num
    exact htwo (h2eq.trans hc)
  refine ⟨hnot, fun hsurj => ?_⟩
  rcases hsurj WeylA2Param.X with ⟨a, ha⟩
  exact hnot a ha

/-- **Skew-Field / Division-Ring Non-Birationality Theorem:**
    In ANY division ring `D` (`Frac(A₂(K))`) over `K` into which `A₂(K)[x⁻¹]` embeds via `j` with
    `j X ≠ 0` and on which `τ` extends to a `K`-algebra homomorphism `τD : D →ₐ[K] D` with
    `τD (j X) = -j X`, the fixed-point locus `RingHom.eqLocus τD.toRingHom (RingHom.id D)` is a
    division subring (closed under multiplicative inverses `⁻¹`), contains
    `j (embedInvX (range φ))`,
    and strictly excludes `j X`. -/
theorem skewField_not_surjective_of_involution
    {K : Type*} [Field K] [CharZero K]
    {D : Type*} [DivisionRing D] [Algebra K D]
    (φ : WeylA2 K →ₐ[K] WeylA2 K)
    (j : WeylA2InvX K →ₐ[K] D)
    (τD : D →ₐ[K] D)
    (hjX : j WeylA2InvXParam.X ≠ 0)
    (hflipD : τD (j WeylA2InvXParam.X) = -(j WeylA2InvXParam.X))
    (hfix_gens :
      τD (j (WeylA2Param.embedInvX (φ WeylA2Param.X))) =
        j (WeylA2Param.embedInvX (φ WeylA2Param.X)) ∧
      τD (j (WeylA2Param.embedInvX (φ WeylA2Param.Q))) =
        j (WeylA2Param.embedInvX (φ WeylA2Param.Q)) ∧
      τD (j (WeylA2Param.embedInvX (φ WeylA2Param.P))) =
        j (WeylA2Param.embedInvX (φ WeylA2Param.P)) ∧
      τD (j (WeylA2Param.embedInvX (φ WeylA2Param.Z))) =
        j (WeylA2Param.embedInvX (φ WeylA2Param.Z))) :
    (∀ u ∈ RingHom.eqLocus τD.toRingHom (RingHom.id D),
      u⁻¹ ∈ RingHom.eqLocus τD.toRingHom (RingHom.id D)) ∧
    (∀ a : WeylA2 K,
      j (WeylA2Param.embedInvX (φ a)) ∈ RingHom.eqLocus τD.toRingHom (RingHom.id D)) ∧
    j WeylA2InvXParam.X ∉ RingHom.eqLocus τD.toRingHom (RingHom.id D) := by
  have hinv : ∀ u ∈ RingHom.eqLocus τD.toRingHom (RingHom.id D),
      u⁻¹ ∈ RingHom.eqLocus τD.toRingHom (RingHom.id D) := by
    intro u hu
    change τD u⁻¹ = u⁻¹
    change τD u = u at hu
    by_cases hu0 : u = 0
    · subst hu0; simp
    · have h1 : u * τD u⁻¹ = 1 := by
        calc u * τD u⁻¹ = τD u * τD u⁻¹ := by rw [hu]
          _ = τD (u * u⁻¹) := (map_mul _ _ _).symm
          _ = 1 := by rw [mul_inv_cancel₀ hu0, map_one]
      calc τD u⁻¹ = 1 * τD u⁻¹ := (one_mul _).symm
        _ = (u⁻¹ * u) * τD u⁻¹ := by rw [inv_mul_cancel₀ hu0]
        _ = u⁻¹ * (u * τD u⁻¹) := mul_assoc _ _ _
        _ = u⁻¹ := by rw [h1, mul_one]
  have hcomp : τD.comp (j.comp (WeylA2Param.embedInvX.comp φ)) =
      j.comp (WeylA2Param.embedInvX.comp φ) :=
    WeylA2Param.algHom_ext_gens _ _ hfix_gens.1 hfix_gens.2.1 hfix_gens.2.2.1 hfix_gens.2.2.2
  have him : ∀ a : WeylA2 K,
      j (WeylA2Param.embedInvX (φ a)) ∈ RingHom.eqLocus τD.toRingHom (RingHom.id D) := by
    intro a
    change τD (j (WeylA2Param.embedInvX (φ a))) = j (WeylA2Param.embedInvX (φ a))
    exact congrArg (fun f => f a) hcomp
  have hnot : j WeylA2InvXParam.X ∉ RingHom.eqLocus τD.toRingHom (RingHom.id D) := by
    intro hfix
    change τD (j WeylA2InvXParam.X) = j WeylA2InvXParam.X at hfix
    have h2 : j WeylA2InvXParam.X + j WeylA2InvXParam.X = 0 := by
      calc j WeylA2InvXParam.X + j WeylA2InvXParam.X
          = j WeylA2InvXParam.X + -(j WeylA2InvXParam.X) := by rw [← hflipD, hfix]
        _ = 0 := add_neg_cancel _
    have htwo : (2 : D) * j WeylA2InvXParam.X = 0 := by
      rw [two_mul]; exact h2
    have htwo_ne : (2 : D) ≠ 0 := by
      have h2alg : (2 : D) = algebraMap K D 2 := (map_ofNat (algebraMap K D) 2).symm
      rw [h2alg]
      intro h0
      have h2K : (2 : K) ≠ 0 := by norm_num
      have h1 : (1 : D) = 0 := by
        calc (1 : D) = algebraMap K D ((2 : K)⁻¹ * 2) := by rw [inv_mul_cancel₀ h2K, map_one]
          _ = algebraMap K D (2 : K)⁻¹ * algebraMap K D 2 := map_mul _ _ _
          _ = 0 := by rw [h0, mul_zero]
      exact one_ne_zero h1
    exact hjX ((mul_eq_zero.mp htwo).resolve_left htwo_ne)
  exact ⟨hinv, him, hnot⟩

/-! ### Section 5: Kronecker Ring-Homomorphism Verification Engine (ZERO `native_decide`) -/

/-- Structurally recursive integer exponentiation (kernel-reducible by `rfl`). -/
def intPowNat (b : ℤ) : ℕ → ℤ
  | 0 => 1
  | n + 1 => b * intPowNat b n

lemma intPowNat_eq_pow (b : ℤ) : ∀ n : ℕ, intPowNat b n = b ^ n
  | 0 => (pow_zero b).symm
  | n + 1 => by rw [intPowNat, intPowNat_eq_pow b n, pow_succ']

/-- 1-variable Kronecker uniqueness: if `f ∈ ℤ[T]` has `2 * |f.coeff i| < B` (`B > 0`)
    and `f.eval B = 0`, then `f = 0`. -/
theorem poly_eq_zero_of_eval_eq_zero (f : Polynomial ℤ) (B : ℤ) (hB : 0 < B)
    (hcoeff : ∀ i, 2 * |f.coeff i| < B) (heval : f.eval B = 0) : f = 0 := by
  have haux : ∀ n : ℕ, ∀ p : Polynomial ℤ, p.natDegree ≤ n →
      (∀ i, 2 * |p.coeff i| < B) → p.eval B = 0 → p = 0 := by
    intro n
    induction n with
    | zero =>
      intro p hdeg _ hev
      rw [Polynomial.eq_C_of_natDegree_le_zero hdeg] at hev ⊢
      simp only [Polynomial.eval_C] at hev
      rw [hev, map_zero]
    | succ n ih =>
      intro p hdeg hc hev
      let c0 : ℤ := p.coeff 0
      let g : Polynomial ℤ := p.divX
      have hp_eq : p = Polynomial.C c0 + Polynomial.X * g := by
        simpa [c0, g, add_comm, mul_comm] using (Polynomial.X_mul_divX_add p).symm
      have hev' : c0 + B * g.eval B = 0 := by
        have := hev; rw [hp_eq] at this
        simpa [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
          using this
      have hdvd : B ∣ c0 := ⟨-g.eval B, by linarith⟩
      have hc0_zero : c0 = 0 := by
        rcases hdvd with ⟨k, hk⟩
        have hlt : 2 * |B * k| < B := by rw [← hk]; exact hc 0
        rw [abs_mul, abs_of_pos hB] at hlt
        have hk0 : |k| = 0 := by have := abs_nonneg k; nlinarith
        have : k = 0 := abs_eq_zero.mp hk0
        rw [hk, this, mul_zero]
      have hgev : g.eval B = 0 := by
        rw [hc0_zero, zero_add] at hev'
        exact (mul_eq_zero.mp hev').resolve_left (ne_of_gt hB)
      have hg_deg : g.natDegree ≤ n := by
        by_cases hg0 : g = 0
        · simp [hg0]
        · have hp_eq' : p = Polynomial.X * g := by rw [hp_eq, hc0_zero, map_zero, zero_add]
          have hnd : p.natDegree = g.natDegree + 1 := by
            rw [hp_eq', Polynomial.natDegree_X_mul hg0]
          omega
      have hg_c : ∀ i, 2 * |g.coeff i| < B := by
        intro i; rw [Polynomial.coeff_divX]; exact hc (i + 1)
      have hg0 : g = 0 := ih g hg_deg hg_c hgev
      rw [hp_eq, hc0_zero, hg0]; simp
  exact haux f.natDegree f le_rfl hcoeff heval

/-- Geometric sum upper bound: for `M ≥ 1` and `D : ℕ`,
    `2 * ∑ j ∈ Finset.range (D + 1), (M - 1) * (2 * M)^j < (2 * M)^(D + 1)`. -/
lemma geom_sum_kronecker_bound (M : ℕ) (hM : 0 < M) :
    ∀ D : ℕ, 2 * (∑ j ∈ Finset.range (D + 1), ((M : ℤ) - 1) * (2 * (M : ℤ)) ^ j) <
      (2 * (M : ℤ)) ^ (D + 1)
  | 0 => by simp
  | D + 1 => by
      rw [Finset.sum_range_succ, mul_add]
      have ih := geom_sum_kronecker_bound M hM D
      have hpow : (2 * (M : ℤ)) ^ (D + 1 + 1) = (2 * (M : ℤ)) * (2 * (M : ℤ)) ^ (D + 1) := by
        rw [pow_succ']
      rw [hpow]
      have hpos : (0 : ℤ) < (2 * (M : ℤ)) ^ (D + 1) := pow_pos (by omega) _
      nlinarith

/-- **2-Variable Kronecker Uniqueness Theorem (ZERO `native_decide`, pure Mathlib):**
    If `P ∈ ℤ[x, q]` has `deg_q P ≤ Dq`, every coefficient satisfies `|P.coeff m| < M` (`M > 0`),
    and `P((2M)^(Dq + 1), 2M) = 0`, then `P = 0`. -/
theorem mvPoly2_eq_zero_of_eval_eq_zero
    (P : MvPolynomial (Fin 2) ℤ) (Dq M : ℕ) (hM : 0 < M)
    (hdeg_q : ∀ m ∈ P.support, m 1 ≤ Dq)
    (hcoeff : ∀ m, |P.coeff m| < (M : ℤ))
    (heval : MvPolynomial.eval ![((2 * (M : ℤ)) ^ (Dq + 1)), (2 * (M : ℤ))] P = 0) :
    P = 0 := by
  let Bq : ℤ := 2 * (M : ℤ)
  let Bx : ℤ := Bq ^ (Dq + 1)
  have hBq : 0 < Bq := by dsimp [Bq]; omega
  have hBx : 0 < Bx := pow_pos hBq _
  -- Specialize q ↦ Bq to get a univariate polynomial Q ∈ ℤ[x]
  let evalQ : MvPolynomial (Fin 2) ℤ →+* Polynomial ℤ :=
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C Bq]
  let Q : Polynomial ℤ := evalQ P
  have hQ_eval : Q.eval Bx = 0 := by
    have hcomp : (Polynomial.evalRingHom Bx).comp evalQ = MvPolynomial.eval ![Bx, Bq] := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [evalQ]
      · intro i; fin_cases i <;> simp [evalQ]
    have := congrArg (fun f => f P) hcomp
    simpa [Q, Bx, Bq, heval] using this
  -- For each x-degree i, define the q-slice polynomial p_i ∈ ℤ[q]
  let slice (i : ℕ) : Polynomial ℤ :=
    ∑ j ∈ Finset.range (Dq + 1),
      Polynomial.C (P.coeff (Finsupp.single 0 i + Finsupp.single 1 j)) * Polynomial.X ^ j
  have hQ_coeff : ∀ i : ℕ, Q.coeff i = (slice i).eval Bq := by
    intro i
    have hP_eq : P = ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m) :=
      MvPolynomial.as_sum P
    have hQ_sum : Q = ∑ m ∈ P.support,
        Polynomial.C (P.coeff m * Bq ^ (m 1)) * Polynomial.X ^ (m 0) := by
      change evalQ P = _
      conv_lhs => rw [hP_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
      simp_rw [map_pow]
      have hprod : (m.prod fun k e => evalQ (MvPolynomial.X k) ^ e) =
          Polynomial.X ^ (m 0) * Polynomial.C (Bq ^ (m 1)) := by
        rw [Finsupp.prod_of_support_subset m (Finset.subset_univ m.support) _
          (fun _ _ => pow_zero _)]
        simp [Fin.prod_univ_two, evalQ, map_pow]
      have hC : evalQ (MvPolynomial.C (P.coeff m)) = Polynomial.C (P.coeff m) := by simp [evalQ]
      rw [hC, hprod, map_mul, mul_assoc, mul_comm (Polynomial.X ^ m 0), ← mul_assoc]
    rw [hQ_sum, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    simp only [slice, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
               Polynomial.eval_pow, Polynomial.eval_X]
    -- Match both sums over j ∈ range (Dq + 1)
    have hmatch :
        ∑ m ∈ P.support, (if i = m 0 then P.coeff m * Bq ^ m 1 else 0) =
        ∑ j ∈ Finset.range (Dq + 1),
          P.coeff (Finsupp.single 0 i + Finsupp.single 1 j) * Bq ^ j := by
      have h1 : ∀ j ∈ Finset.range (Dq + 1),
          P.coeff (Finsupp.single 0 i + Finsupp.single 1 j) * Bq ^ j =
          ∑ m ∈ P.support,
            if m = Finsupp.single 0 i + Finsupp.single 1 j then P.coeff m * Bq ^ m 1 else 0 := by
        intro j _
        set m₀ := Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j
        have hm0_0 : m₀ 0 = i := by simp [m₀]
        have hm0_1 : m₀ 1 = j := by simp [m₀]
        by_cases hmem : m₀ ∈ P.support
        · rw [Finset.sum_eq_single m₀]
          · simp [hm0_1]
          · intro m _ hne; simp [hne]
          · intro hnot; exact absurd hmem hnot
        · rw [Finset.sum_eq_zero]
          · have h0 : P.coeff m₀ = 0 := MvPolynomial.notMem_support_iff.mp hmem
            simp [h0]
          · intro m hm
            have hne : m ≠ m₀ := fun h => hmem (h ▸ hm)
            simp [hne]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_eq : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
        ext k; fin_cases k <;> simp
      by_cases hi : i = m 0
      · rw [ite_eq_left hi, Finset.sum_eq_single (m 1)]
        · rw [ite_eq_left (by rw [hi]; exact hm_eq)]
        · intro j _ hj
          rw [ite_eq_right]
          intro heq
          have := congrArg (fun f => f 1) heq
          simp at this
          exact hj this.symm
        · intro hnot
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (hdeg_q m hm))) hnot
      · rw [ite_eq_right hi]
        symm
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [ite_eq_right]
        intro heq
        have := congrArg (fun f => f 0) heq
        simp at this
        exact hi this.symm
    exact hmatch
  -- Bound 2 * |Q.coeff i| < Bx for every i
  have hQ_bound : ∀ i : ℕ, 2 * |Q.coeff i| < Bx := by
    intro i
    rw [hQ_coeff i]
    simp only [slice, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
               Polynomial.eval_pow, Polynomial.eval_X]
    have habs :
        |∑ j ∈ Finset.range (Dq + 1),
          P.coeff (Finsupp.single 0 i + Finsupp.single 1 j) * Bq ^ j| ≤
        ∑ j ∈ Finset.range (Dq + 1), ((M : ℤ) - 1) * Bq ^ j := by
      calc |∑ j ∈ Finset.range (Dq + 1),
              P.coeff (Finsupp.single 0 i + Finsupp.single 1 j) * Bq ^ j|
          ≤ ∑ j ∈ Finset.range (Dq + 1),
              |P.coeff (Finsupp.single 0 i + Finsupp.single 1 j) * Bq ^ j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (Dq + 1), ((M : ℤ) - 1) * Bq ^ j := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_of_pos (pow_pos hBq j)]
            have hle : |P.coeff (Finsupp.single 0 i + Finsupp.single 1 j)| ≤ (M : ℤ) - 1 := by
              have := hcoeff (Finsupp.single 0 i + Finsupp.single 1 j); omega
            exact mul_le_mul_of_nonneg_right hle (le_of_lt (pow_pos hBq j))
    have hgeom := geom_sum_kronecker_bound M hM Dq
    dsimp only [Bx, Bq] at hgeom ⊢
    linarith
  have hQ0 : Q = 0 := poly_eq_zero_of_eval_eq_zero Q Bx hBx hQ_bound hQ_eval
  -- Hence every slice(i) vanishes at Bq, so every coefficient of slice(i) vanishes!
  have hslice0 : ∀ i : ℕ, slice i = 0 := by
    intro i
    apply poly_eq_zero_of_eval_eq_zero (slice i) Bq hBq
    · intro j
      simp only [slice, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      by_cases hj : j ≤ Dq
      · rw [Finset.sum_eq_single j]
        · rw [ite_eq_left rfl]
          have := hcoeff (Finsupp.single 0 i + Finsupp.single 1 j)
          dsimp [Bq]; omega
        · intro k _ hkj; rw [ite_eq_right hkj.symm]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hnot
      · rw [Finset.sum_eq_zero]
        · simp [hBq]
        · intro k hk
          have hkj : j ≠ k := by have := Finset.mem_range.mp hk; omega
          rw [ite_eq_right hkj]
    · rw [← hQ_coeff i, hQ0, Polynomial.coeff_zero]
  ext m
  rw [AddMonoidAlgebra.coeff_zero, zero_apply]
  by_cases hm : m ∈ P.support
  · have hj : m 1 ≤ Dq := hdeg_q m hm
    have hmeq : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
      ext k; fin_cases k <;> simp
    have h0 := congrArg (fun p => p.coeff (m 1)) (hslice0 (m 0))
    simp only [slice, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
               Polynomial.coeff_zero] at h0
    rw [Finset.sum_eq_single (m 1)] at h0
    · rw [ite_eq_left rfl, ← hmeq] at h0; exact h0
    · intro k _ hk; rw [ite_eq_right hk.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hnot
  · exact MvPolynomial.notMem_support_iff.mp hm

/-! #### `l1Norm` and `degQ` Algebra on `MvPolynomial (Fin 2) ℤ` -/

/-- Definition `l1Norm` in the DC₂ minimal-quadratic construction. -/
noncomputable def l1Norm (P : MvPolynomial (Fin 2) ℤ) : ℕ :=
  ∑ m ∈ P.support, (P.coeff m).natAbs

lemma abs_coeff_le_l1Norm (P : MvPolynomial (Fin 2) ℤ) (m : Fin 2 →₀ ℕ) :
    |P.coeff m| ≤ (l1Norm P : ℤ) := by
  by_cases hm : m ∈ P.support
  · have hle : (P.coeff m).natAbs ≤ l1Norm P :=
      Finset.single_le_sum (f := fun u => (P.coeff u).natAbs) (fun _ _ => Nat.zero_le _) hm
    have : |P.coeff m| = ((P.coeff m).natAbs : ℤ) := (Int.natCast_natAbs _).symm
    rw [this]; exact_mod_cast hle
  · have h0 : P.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
    rw [h0, abs_zero]; exact Nat.cast_nonneg _

lemma l1Norm_zero : l1Norm 0 = 0 := by simp [l1Norm]

lemma l1Norm_neg (P : MvPolynomial (Fin 2) ℤ) : l1Norm (-P) = l1Norm P := by
  classical
  unfold l1Norm
  have hsupp : (-P).support = P.support := by
    ext m; simp [MvPolynomial.mem_support_iff]
  rw [hsupp]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp

lemma l1Norm_add_le (P Q : MvPolynomial (Fin 2) ℤ) : l1Norm (P + Q) ≤ l1Norm P + l1Norm Q := by
  classical
  unfold l1Norm
  have hsub : (P + Q).support ⊆ P.support ∪ Q.support := MvPolynomial.support_add
  calc ∑ m ∈ (P + Q).support, ((P + Q).coeff m).natAbs
      ≤ ∑ m ∈ P.support ∪ Q.support, ((P + Q).coeff m).natAbs :=
        Finset.sum_le_sum_of_subset hsub
    _ ≤ ∑ m ∈ P.support ∪ Q.support, ((P.coeff m).natAbs + (Q.coeff m).natAbs) := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [AddMonoidAlgebra.coeff_add, add_apply]; exact Int.natAbs_add_le _ _
    _ = (∑ m ∈ P.support ∪ Q.support, (P.coeff m).natAbs) +
        (∑ m ∈ P.support ∪ Q.support, (Q.coeff m).natAbs) := Finset.sum_add_distrib
    _ = (∑ m ∈ P.support, (P.coeff m).natAbs) + (∑ m ∈ Q.support, (Q.coeff m).natAbs) := by
        congr 1
        · exact (Finset.sum_subset Finset.subset_union_left fun m _ hm => by
            simp [MvPolynomial.notMem_support_iff.mp hm]).symm
        · exact (Finset.sum_subset Finset.subset_union_right fun m _ hm => by
            simp [MvPolynomial.notMem_support_iff.mp hm]).symm

lemma l1Norm_sub_le (P Q : MvPolynomial (Fin 2) ℤ) : l1Norm (P - Q) ≤ l1Norm P + l1Norm Q := by
  rw [sub_eq_add_neg]; simpa [l1Norm_neg] using l1Norm_add_le P (-Q)

lemma l1Norm_C (c : ℤ) : l1Norm (MvPolynomial.C c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [l1Norm]
  · unfold l1Norm
    have hs : (MvPolynomial.C c : MvPolynomial (Fin 2) ℤ).support = {0} := by
      ext m
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C, Finset.mem_singleton]
      split_ifs with hm
      · simp [hm, hc]
      · simp [hm]
    rw [hs, Finset.sum_singleton, MvPolynomial.coeff_C]; simp

lemma l1Norm_monomial (m : Fin 2 →₀ ℕ) (c : ℤ) :
    l1Norm (MvPolynomial.monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [l1Norm]
  · unfold l1Norm
    have hs : (MvPolynomial.monomial m c : MvPolynomial (Fin 2) ℤ).support = {m} := by
      ext u
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial, Finset.mem_singleton]
      split_ifs with hmu
      · simp [hmu, hc]
      · simp [hmu]
    rw [hs, Finset.sum_singleton, MvPolynomial.coeff_monomial]; simp

lemma l1Norm_C_mul (c : ℤ) (P : MvPolynomial (Fin 2) ℤ) :
    l1Norm (MvPolynomial.C c * P) = c.natAbs * l1Norm P := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [l1Norm]
  · unfold l1Norm
    have hs : (MvPolynomial.C c * P).support = P.support := by
      ext m
      rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul]
      exact mul_ne_zero_iff_left hc
    rw [hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.coeff_C_mul, Int.natAbs_mul]

lemma l1Norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℤ) :
    l1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1Norm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l1Norm_add_le _ _).trans (Nat.add_le_add_left ih _)

lemma l1Norm_mul_le (P Q : MvPolynomial (Fin 2) ℤ) : l1Norm (P * Q) ≤ l1Norm P * l1Norm Q := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum P, MvPolynomial.as_sum Q]
  rw [Finset.sum_mul]
  calc l1Norm (∑ m₁ ∈ P.support, MvPolynomial.monomial m₁ (P.coeff m₁) *
          ∑ m₂ ∈ Q.support, MvPolynomial.monomial m₂ (Q.coeff m₂))
      ≤ ∑ m₁ ∈ P.support, l1Norm (MvPolynomial.monomial m₁ (P.coeff m₁) *
          ∑ m₂ ∈ Q.support, MvPolynomial.monomial m₂ (Q.coeff m₂)) := l1Norm_sum_le _ _
    _ ≤ ∑ m₁ ∈ P.support, ∑ m₂ ∈ Q.support,
          l1Norm (MvPolynomial.monomial m₁ (P.coeff m₁) *
            MvPolynomial.monomial m₂ (Q.coeff m₂)) := by
        refine Finset.sum_le_sum fun m₁ _ => ?_
        rw [Finset.mul_sum]; exact l1Norm_sum_le _ _
    _ = ∑ m₁ ∈ P.support, ∑ m₂ ∈ Q.support, (P.coeff m₁).natAbs * (Q.coeff m₂).natAbs := by
        refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
        rw [MvPolynomial.monomial_mul_monomial, l1Norm_monomial, Int.natAbs_mul]
    _ = l1Norm P * l1Norm Q := by
        unfold l1Norm; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m₁ _ => (Finset.mul_sum _ _ _).symm

lemma degQ_add_le {P Q : MvPolynomial (Fin 2) ℤ} {D : ℕ}
    (hP : ∀ m ∈ P.support, m 1 ≤ D) (hQ : ∀ m ∈ Q.support, m 1 ≤ D) :
    ∀ m ∈ (P + Q).support, m 1 ≤ D := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hP m h
  · exact hQ m h

lemma degQ_neg_le {P : MvPolynomial (Fin 2) ℤ} {D : ℕ}
    (hP : ∀ m ∈ P.support, m 1 ≤ D) : ∀ m ∈ (-P).support, m 1 ≤ D := by
  intro m hm
  apply hP m
  simpa [MvPolynomial.mem_support_iff] using hm

lemma degQ_sub_le {P Q : MvPolynomial (Fin 2) ℤ} {D : ℕ}
    (hP : ∀ m ∈ P.support, m 1 ≤ D) (hQ : ∀ m ∈ Q.support, m 1 ≤ D) :
    ∀ m ∈ (P - Q).support, m 1 ≤ D := by
  rw [sub_eq_add_neg]; exact degQ_add_le hP (degQ_neg_le hQ)

lemma degQ_C_mul_le (c : ℤ) {P : MvPolynomial (Fin 2) ℤ} {D : ℕ}
    (hP : ∀ m ∈ P.support, m 1 ≤ D) : ∀ m ∈ (MvPolynomial.C c * P).support, m 1 ≤ D := by
  intro m hm
  apply hP m
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hm
  exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm)

lemma degQ_mul_le {P Q : MvPolynomial (Fin 2) ℤ} {D₁ D₂ : ℕ}
    (hP : ∀ m ∈ P.support, m 1 ≤ D₁) (hQ : ∀ m ∈ Q.support, m 1 ≤ D₂) :
    ∀ m ∈ (P * Q).support, m 1 ≤ D₁ + D₂ := by
  classical
  intro m hm
  have hmem := MvPolynomial.support_mul P Q hm
  rcases Finset.mem_add.mp hmem with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  exact Nat.add_le_add (hP m₁ hm₁) (hQ m₂ hm₂)

lemma degQ_C_le (c : ℤ) (D : ℕ) :
    ∀ m ∈ (MvPolynomial.C c : MvPolynomial (Fin 2) ℤ).support, m 1 ≤ D := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
  split_ifs at hm with h0
  · subst h0; simp
  · exact absurd rfl hm

/-! #### Computable Dense Bivariate Polynomials `BPoly` and Sound Bridges -/

/-- Definition `UPoly` in the DC₂ minimal-quadratic construction. -/
abbrev UPoly := List ℤ
/-- Definition `BPoly` in the DC₂ minimal-quadratic construction. -/
abbrev BPoly := List UPoly

/-- Definition `upolyEval` in the DC₂ minimal-quadratic construction. -/
def upolyEval (q : ℤ) : UPoly → ℤ
  | [] => 0
  | a :: as => a + q * upolyEval q as

/-- Definition `bpolyEval` in the DC₂ minimal-quadratic construction. -/
def bpolyEval (x q : ℤ) : BPoly → ℤ
  | [] => 0
  | row :: rows => upolyEval q row + x * bpolyEval x q rows

/-- Definition `upolyDerivAux` in the DC₂ minimal-quadratic construction. -/
def upolyDerivAux (k : ℕ) : UPoly → UPoly
  | [] => []
  | a :: as => ((k : ℤ) * a) :: upolyDerivAux (k + 1) as

/-- Definition `upolyDeriv` in the DC₂ minimal-quadratic construction. -/
def upolyDeriv : UPoly → UPoly
  | [] => []
  | _ :: as => upolyDerivAux 1 as

/-- Definition `bpolyDxAux` in the DC₂ minimal-quadratic construction. -/
def bpolyDxAux (k : ℕ) : BPoly → BPoly
  | [] => []
  | row :: rows => row.map (fun a => (k : ℤ) * a) :: bpolyDxAux (k + 1) rows

/-- Definition `bpolyDx` in the DC₂ minimal-quadratic construction. -/
def bpolyDx : BPoly → BPoly
  | [] => []
  | _ :: rows => bpolyDxAux 1 rows

/-- Definition `bpolyDq` in the DC₂ minimal-quadratic construction. -/
def bpolyDq (p : BPoly) : BPoly := p.map upolyDeriv

/-- Definition `upolyL1` in the DC₂ minimal-quadratic construction. -/
def upolyL1 : UPoly → ℕ
  | [] => 0
  | a :: as => a.natAbs + upolyL1 as

/-- Definition `bpolyL1` in the DC₂ minimal-quadratic construction. -/
def bpolyL1 : BPoly → ℕ
  | [] => 0
  | row :: rows => upolyL1 row + bpolyL1 rows

/-- Definition `bpolyMaxQDeg` in the DC₂ minimal-quadratic construction. -/
def bpolyMaxQDeg : BPoly → ℕ
  | [] => 0
  | row :: rows => max row.length (bpolyMaxQDeg rows)

/-- Definition `upolyToMv` in the DC₂ minimal-quadratic construction. -/
noncomputable def upolyToMv : UPoly → MvPolynomial (Fin 2) ℤ
  | [] => 0
  | a :: as => MvPolynomial.C a + MvPolynomial.X 1 * upolyToMv as

/-- Definition `bpolyToMv` in the DC₂ minimal-quadratic construction. -/
noncomputable def bpolyToMv : BPoly → MvPolynomial (Fin 2) ℤ
  | [] => 0
  | row :: rows => upolyToMv row + MvPolynomial.X 0 * bpolyToMv rows

lemma upolyEval_eq_eval (q : ℤ) (x : ℤ) :
    ∀ u : UPoly, upolyEval q u = MvPolynomial.eval ![x, q] (upolyToMv u)
  | [] => by simp [upolyEval, upolyToMv]
  | a :: as => by
      simp [upolyEval, upolyToMv, upolyEval_eq_eval q x as]

lemma bpolyEval_eq_eval (x q : ℤ) :
    ∀ p : BPoly, bpolyEval x q p = MvPolynomial.eval ![x, q] (bpolyToMv p)
  | [] => by simp [bpolyEval, bpolyToMv]
  | row :: rows => by
      simp [bpolyEval, bpolyToMv, upolyEval_eq_eval q x row, bpolyEval_eq_eval x q rows]

/-! #### Partial Derivatives `mvDeriv` on `MvPolynomial (Fin 2) ℤ` -/

/-- Definition `mvDeriv` in the DC₂ minimal-quadratic construction. -/
noncomputable def mvDeriv (i : Fin 2) (P : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 2) ℤ :=
  P.coeff.sum fun m c =>
    if m i = 0 then 0
    else MvPolynomial.monomial (m - Finsupp.single i 1) ((m i : ℤ) * c)

lemma mvDeriv_zero (i : Fin 2) : mvDeriv i 0 = 0 := by
  simp [mvDeriv, AddMonoidAlgebra.coeff_zero]

lemma mvDeriv_monomial (i : Fin 2) (m : Fin 2 →₀ ℕ) (c : ℤ) :
    mvDeriv i (MvPolynomial.monomial m c) =
    if m i = 0 then 0
    else MvPolynomial.monomial (m - Finsupp.single i 1) ((m i : ℤ) * c) := by
  unfold mvDeriv
  rw [MvPolynomial.sum_monomial_eq]
  split_ifs <;> simp

lemma mvDeriv_add (i : Fin 2) (P Q : MvPolynomial (Fin 2) ℤ) :
    mvDeriv i (P + Q) = mvDeriv i P + mvDeriv i Q := by
  unfold mvDeriv
  rw [AddMonoidAlgebra.coeff_add]
  refine Finsupp.sum_add_index' (fun m => by split_ifs <;> simp) (fun m a b => ?_)
  split_ifs with h
  · simp
  · rw [mul_add, map_add]

lemma mvDeriv_sum {ι : Type*} (i : Fin 2) (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℤ) :
    mvDeriv i (∑ k ∈ s, f k) = ∑ k ∈ s, mvDeriv i (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvDeriv_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, mvDeriv_add, ih]

lemma mvDeriv_C (i : Fin 2) (c : ℤ) : mvDeriv i (MvPolynomial.C c) = 0 := by
  have : (MvPolynomial.C c : MvPolynomial (Fin 2) ℤ) = MvPolynomial.monomial 0 c := rfl
  rw [this, mvDeriv_monomial]; simp

lemma mvDeriv_X_self (i : Fin 2) : mvDeriv i (MvPolynomial.X i) = 1 := by
  have : (MvPolynomial.X i : MvPolynomial (Fin 2) ℤ) =
      MvPolynomial.monomial (Finsupp.single i 1) 1 := rfl
  rw [this, mvDeriv_monomial]; simp [MvPolynomial.monomial_zero']

lemma mvDeriv_X_of_ne {i j : Fin 2} (h : j ≠ i) : mvDeriv i (MvPolynomial.X j) = 0 := by
  have : (MvPolynomial.X j : MvPolynomial (Fin 2) ℤ) =
      MvPolynomial.monomial (Finsupp.single j 1) 1 := rfl
  rw [this, mvDeriv_monomial]; simp [h]

lemma mvDeriv_mul (i : Fin 2) (P Q : MvPolynomial (Fin 2) ℤ) :
    mvDeriv i (P * Q) = mvDeriv i P * Q + P * mvDeriv i Q := by
  have hmon : ∀ (m₁ m₂ : Fin 2 →₀ ℕ) (c₁ c₂ : ℤ),
      mvDeriv i (MvPolynomial.monomial m₁ c₁ * MvPolynomial.monomial m₂ c₂) =
      mvDeriv i (MvPolynomial.monomial m₁ c₁) * MvPolynomial.monomial m₂ c₂ +
      MvPolynomial.monomial m₁ c₁ * mvDeriv i (MvPolynomial.monomial m₂ c₂) := by
    intro m₁ m₂ c₁ c₂
    rw [MvPolynomial.monomial_mul_monomial, mvDeriv_monomial, mvDeriv_monomial, mvDeriv_monomial]
    by_cases h1 : m₁ i = 0 <;> by_cases h2 : m₂ i = 0
    · simp [h1, h2]
    · have hsub : m₁ + m₂ - Finsupp.single i 1 = m₁ + (m₂ - Finsupp.single i 1) := by
        ext k; simp only [Finsupp.tsub_apply, add_apply, Finsupp.single_apply]
        split_ifs with hk
        · subst hk; omega
        · omega
      simp only [h1, h2, ↓reduceIte, zero_mul, zero_add, MvPolynomial.monomial_mul_monomial, hsub,
                 add_apply]
      congr 1; ring
    · have hsub : m₁ + m₂ - Finsupp.single i 1 = (m₁ - Finsupp.single i 1) + m₂ := by
        ext k; simp only [Finsupp.tsub_apply, add_apply, Finsupp.single_apply]
        split_ifs with hk
        · subst hk; omega
        · omega
      simp only [h1, h2, ↓reduceIte, mul_zero, add_zero, MvPolynomial.monomial_mul_monomial, hsub,
                 add_apply]
      congr 1; ring
    · have h12 : m₁ i + m₂ i ≠ 0 := by omega
      have hsub1 : m₁ + m₂ - Finsupp.single i 1 = (m₁ - Finsupp.single i 1) + m₂ := by
        ext k; simp only [Finsupp.tsub_apply, add_apply, Finsupp.single_apply]
        split_ifs with hk
        · subst hk; omega
        · omega
      have hsub2 : m₁ + m₂ - Finsupp.single i 1 = m₁ + (m₂ - Finsupp.single i 1) := by
        ext k; simp only [Finsupp.tsub_apply, add_apply, Finsupp.single_apply]
        split_ifs with hk
        · subst hk; omega
        · omega
      simp only [h1, h2, ↓reduceIte, MvPolynomial.monomial_mul_monomial, ← hsub1, ← hsub2,
        ← map_add,
                 add_apply, h12, Nat.cast_add]
      congr 1; ring
  conv_lhs => rw [MvPolynomial.as_sum P, MvPolynomial.as_sum Q]
  conv_rhs => rw [MvPolynomial.as_sum P, MvPolynomial.as_sum Q]
  rw [Finset.sum_mul, mvDeriv_sum, mvDeriv_sum, mvDeriv_sum, Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  rw [mvDeriv_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m₂ _ => hmon m₁ m₂ _ _

lemma mvDeriv_C_mul (i : Fin 2) (c : ℤ) (P : MvPolynomial (Fin 2) ℤ) :
    mvDeriv i (MvPolynomial.C c * P) = MvPolynomial.C c * mvDeriv i P := by
  rw [mvDeriv_mul, mvDeriv_C, zero_mul, zero_add]

lemma mvDeriv_sub (i : Fin 2) (P Q : MvPolynomial (Fin 2) ℤ) :
    mvDeriv i (P - Q) = mvDeriv i P - mvDeriv i Q := by
  have hneg : mvDeriv i (-Q) = -mvDeriv i Q := by
    have : -Q = MvPolynomial.C (-1 : ℤ) * Q := by simp
    rw [this, mvDeriv_C_mul]; simp
  rw [sub_eq_add_neg, mvDeriv_add, hneg, ← sub_eq_add_neg]

lemma upolyToMv_derivAux (k : ℕ) : ∀ u : UPoly,
    upolyToMv (upolyDerivAux k u) =
    MvPolynomial.C (k : ℤ) * upolyToMv u + MvPolynomial.X 1 * mvDeriv 1 (upolyToMv u)
  | [] => by simp [upolyDerivAux, upolyToMv, mvDeriv_zero]
  | a :: as => by
      simp only [upolyDerivAux, upolyToMv, mvDeriv_add, mvDeriv_mul, mvDeriv_C,
                 mvDeriv_X_self, zero_add, one_mul]
      rw [upolyToMv_derivAux (k + 1) as]
      simp only [Nat.cast_add, Nat.cast_one, map_add, map_mul, map_one]
      ring

lemma upolyToMv_deriv : ∀ u : UPoly,
    upolyToMv (upolyDeriv u) = mvDeriv 1 (upolyToMv u)
  | [] => by simp [upolyDeriv, upolyToMv, mvDeriv_zero]
  | a :: as => by
      simp only [upolyDeriv, upolyToMv, mvDeriv_add, mvDeriv_mul, mvDeriv_C,
                 mvDeriv_X_self, zero_add, one_mul]
      rw [upolyToMv_derivAux 1 as]
      simp

lemma pderiv_zero_upolyToMv : ∀ u : UPoly, mvDeriv 0 (upolyToMv u) = 0
  | [] => by simp [upolyToMv, mvDeriv_zero]
  | a :: as => by
      simp only [upolyToMv, mvDeriv_add, mvDeriv_mul, mvDeriv_C,
                 mvDeriv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), pderiv_zero_upolyToMv as,
                 zero_mul, mul_zero, add_zero]

lemma bpolyToMv_dxAux (k : ℕ) : ∀ p : BPoly,
    bpolyToMv (bpolyDxAux k p) =
    MvPolynomial.C (k : ℤ) * bpolyToMv p + MvPolynomial.X 0 * mvDeriv 0 (bpolyToMv p)
  | [] => by simp [bpolyDxAux, bpolyToMv, mvDeriv_zero]
  | row :: rows => by
      have hmap : ∀ (c : ℤ) (u : UPoly), upolyToMv (u.map (fun a => c * a)) =
          MvPolynomial.C c * upolyToMv u := by
        intro c u; induction u with
        | nil => simp [upolyToMv]
        | cons a as ih => simp [upolyToMv, ih, map_mul]; ring
      simp only [bpolyDxAux, bpolyToMv, hmap, mvDeriv_add, mvDeriv_mul, pderiv_zero_upolyToMv,
                 mvDeriv_X_self, zero_add, one_mul]
      rw [bpolyToMv_dxAux (k + 1) rows]
      simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
      ring

lemma bpolyToMv_dx : ∀ p : BPoly,
    bpolyToMv (bpolyDx p) = mvDeriv 0 (bpolyToMv p)
  | [] => by simp [bpolyDx, bpolyToMv, mvDeriv_zero]
  | row :: rows => by
      simp only [bpolyDx, bpolyToMv, mvDeriv_add, mvDeriv_mul, pderiv_zero_upolyToMv,
                 mvDeriv_X_self, zero_add, one_mul]
      rw [bpolyToMv_dxAux 1 rows]
      simp

lemma bpolyToMv_dq : ∀ p : BPoly,
    bpolyToMv (bpolyDq p) = mvDeriv 1 (bpolyToMv p)
  | [] => by simp [bpolyDq, bpolyToMv, mvDeriv_zero]
  | row :: rows => by
      simp only [bpolyDq, List.map_cons, bpolyToMv, upolyToMv_deriv, mvDeriv_add, mvDeriv_mul,
                 mvDeriv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), zero_mul, zero_add]
      change mvDeriv 1 (upolyToMv row) + MvPolynomial.X 0 * bpolyToMv (bpolyDq rows) = _
      rw [bpolyToMv_dq rows]

lemma l1Norm_X (i : Fin 2) : l1Norm (MvPolynomial.X i) = 1 := by
  have : (MvPolynomial.X i : MvPolynomial (Fin 2) ℤ) =
      MvPolynomial.monomial (Finsupp.single i 1) 1 := rfl
  rw [this, l1Norm_monomial]; rfl

lemma l1Norm_upolyToMv_le : ∀ u : UPoly, l1Norm (upolyToMv u) ≤ upolyL1 u
  | [] => by simp [upolyToMv, upolyL1, l1Norm_zero]
  | a :: as => by
      simp only [upolyToMv, upolyL1]
      calc l1Norm (MvPolynomial.C a + MvPolynomial.X 1 * upolyToMv as)
          ≤ l1Norm (MvPolynomial.C a) + l1Norm (MvPolynomial.X 1 * upolyToMv as) :=
            l1Norm_add_le _ _
        _ ≤ a.natAbs + l1Norm (MvPolynomial.X 1) * l1Norm (upolyToMv as) := by
            rw [l1Norm_C]; exact Nat.add_le_add_left (l1Norm_mul_le _ _) _
        _ ≤ a.natAbs + upolyL1 as := by
            rw [l1Norm_X, one_mul]; exact Nat.add_le_add_left (l1Norm_upolyToMv_le as) _

lemma l1Norm_bpolyToMv_le : ∀ p : BPoly, l1Norm (bpolyToMv p) ≤ bpolyL1 p
  | [] => by simp [bpolyToMv, bpolyL1, l1Norm_zero]
  | row :: rows => by
      simp only [bpolyToMv, bpolyL1]
      calc l1Norm (upolyToMv row + MvPolynomial.X 0 * bpolyToMv rows)
          ≤ l1Norm (upolyToMv row) + l1Norm (MvPolynomial.X 0 * bpolyToMv rows) := l1Norm_add_le _ _
        _ ≤ upolyL1 row + l1Norm (MvPolynomial.X 0) * l1Norm (bpolyToMv rows) :=
            Nat.add_le_add (l1Norm_upolyToMv_le row) (l1Norm_mul_le _ _)
        _ ≤ upolyL1 row + bpolyL1 rows := by
            rw [l1Norm_X, one_mul]; exact Nat.add_le_add_left (l1Norm_bpolyToMv_le rows) _

lemma degQ_upolyToMv_le : ∀ u : UPoly, ∀ m ∈ (upolyToMv u).support, m 1 ≤ u.length
  | [] => by simp [upolyToMv]
  | a :: as => by
      intro m hm
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
      · exact (degQ_C_le a _ m h1)
      · have hmul := MvPolynomial.support_mul (MvPolynomial.X 1) (upolyToMv as) h2
        rcases Finset.mem_add.mp hmul with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
        have hm1 : m₁ = Finsupp.single 1 1 := by
          have : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ).support =
              {Finsupp.single 1 1} := by
            ext u; simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X, eq_comm]
          rw [this, Finset.mem_singleton] at hm₁; exact hm₁
        rw [hm1]; simp only [add_apply, Finsupp.single_eq_same, List.length_cons]
        have := degQ_upolyToMv_le as m₂ hm₂
        omega

lemma degQ_bpolyToMv_le : ∀ p : BPoly, ∀ m ∈ (bpolyToMv p).support, m 1 ≤ bpolyMaxQDeg p
  | [] => by simp [bpolyToMv]
  | row :: rows => by
      intro m hm
      simp only [bpolyMaxQDeg]
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
      · exact (degQ_upolyToMv_le row m h1).trans (le_max_left _ _)
      · have hmul := MvPolynomial.support_mul (MvPolynomial.X 0) (bpolyToMv rows) h2
        rcases Finset.mem_add.mp hmul with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
        have hm1 : m₁ = Finsupp.single 0 1 := by
          have : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ).support =
              {Finsupp.single 0 1} := by
            ext u; simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X, eq_comm]
          rw [this, Finset.mem_singleton] at hm₁; exact hm₁
        rw [hm1]; simp only [add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte, zero_add]
        exact (degQ_bpolyToMv_le rows m₂ hm₂).trans (le_max_right _ _)

/-! #### Embedding `MvPolynomial (Fin 2) ℤ →+* WeylA2Param ℤ ħ` & Leibniz Rules -/

/-- Definition `mvToWeyl` in the DC₂ minimal-quadratic construction. -/
noncomputable def mvToWeyl (ħ : ℤ) : MvPolynomial (Fin 2) ℤ →+* WeylA2Param ℤ ħ where
  toFun P := P.coeff.sum fun m c => WeylA2Param.single ⟨m 0, m 1, 0, 0⟩ c
  map_zero' := by simp [AddMonoidAlgebra.coeff_zero]
  map_one' := by
    have : (1 : MvPolynomial (Fin 2) ℤ) = MvPolynomial.monomial 0 1 := rfl
    rw [this, MvPolynomial.sum_monomial_eq (by simp)]
    rfl
  map_add' P Q := by
    rw [AddMonoidAlgebra.coeff_add]
    refine Finsupp.sum_add_index' (fun _ => WeylA2Param.single_zero _)
      (fun m a b => WeylA2Param.single_add _ a b)
  map_mul' P Q := by
    have hmon : ∀ (m₁ m₂ : Fin 2 →₀ ℕ) (c₁ c₂ : ℤ),
        (MvPolynomial.monomial m₁ c₁ * MvPolynomial.monomial m₂ c₂).coeff.sum
          (fun m c => WeylA2Param.single (ħ := ħ) ⟨m 0, m 1, 0, 0⟩ c) =
        WeylA2Param.single ⟨m₁ 0, m₁ 1, 0, 0⟩ c₁ * WeylA2Param.single ⟨m₂ 0, m₂ 1, 0, 0⟩ c₂ := by
      intro m₁ m₂ c₁ c₂
      rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.sum_monomial_eq (by simp)]
      apply WeylA2Param.embedInvX_injective
      rw [map_mul, WeylA2Param.embedInvX_single, WeylA2Param.embedInvX_single,
          WeylA2Param.embedInvX_single, WeylA2InvXParam.single_mul_single]
      unfold WeylA2InvXParam.mulMonom WeylA2InvXParam.pbwCoeff Monom4.shift PolyMonom4.toMonom4
      simp [WeylA2InvXParam.smul_single]
    have hsum : ∀ {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℤ),
        (∑ i ∈ s, f i).coeff.sum (fun m c => WeylA2Param.single (ħ := ħ) ⟨m 0, m 1, 0, 0⟩ c) =
        ∑ i ∈ s, (f i).coeff.sum (fun m c => WeylA2Param.single (ħ := ħ) ⟨m 0, m 1, 0, 0⟩ c) := by
      intro ι s f; classical
      induction s using Finset.induction_on with
      | empty => simp [AddMonoidAlgebra.coeff_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, AddMonoidAlgebra.coeff_add]
        exact Finsupp.sum_add_index' (fun _ => WeylA2Param.single_zero _)
          (fun m u v => WeylA2Param.single_add _ u v)
    conv_lhs => rw [MvPolynomial.as_sum P, MvPolynomial.as_sum Q]
    conv_rhs => rw [MvPolynomial.as_sum P, MvPolynomial.as_sum Q]
    rw [Finset.sum_mul, hsum, hsum, hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.mul_sum, hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    rw [hmon, MvPolynomial.sum_monomial_eq (by simp), MvPolynomial.sum_monomial_eq (by simp)]

lemma mvToWeyl_C (ħ : ℤ) (c : ℤ) :
    mvToWeyl ħ (MvPolynomial.C c) = algebraMap ℤ (WeylA2Param ℤ ħ) c := by
  have : (MvPolynomial.C c : MvPolynomial (Fin 2) ℤ) = MvPolynomial.monomial 0 c := rfl
  change (MvPolynomial.monomial 0 c).coeff.sum
    (fun m r => WeylA2Param.single ⟨m 0, m 1, 0, 0⟩ r) = _
  rw [MvPolynomial.sum_monomial_eq (by simp)]; rfl

@[simp] lemma mvToWeyl_X0 (ħ : ℤ) : mvToWeyl ħ (MvPolynomial.X 0) = WeylA2Param.X := by
  have : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) =
      MvPolynomial.monomial (Finsupp.single 0 1) 1 := rfl
  change (MvPolynomial.monomial (Finsupp.single 0 1) 1).coeff.sum
    (fun m r => WeylA2Param.single ⟨m 0, m 1, 0, 0⟩ r) = _
  rw [MvPolynomial.sum_monomial_eq (by simp)]
  simp [WeylA2Param.X]

@[simp] lemma mvToWeyl_X1 (ħ : ℤ) : mvToWeyl ħ (MvPolynomial.X 1) = WeylA2Param.Q := by
  have : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ) =
      MvPolynomial.monomial (Finsupp.single 1 1) 1 := rfl
  change (MvPolynomial.monomial (Finsupp.single 1 1) 1).coeff.sum
    (fun m r => WeylA2Param.single ⟨m 0, m 1, 0, 0⟩ r) = _
  rw [MvPolynomial.sum_monomial_eq (by simp)]
  simp [WeylA2Param.Q]

lemma P_mul_mvToWeyl (ħ : ℤ) (f : MvPolynomial (Fin 2) ℤ) :
    (WeylA2Param.P : WeylA2Param ℤ ħ) * mvToWeyl ħ f =
    mvToWeyl ħ f * WeylA2Param.P +
      algebraMap ℤ (WeylA2Param ℤ ħ) ħ * mvToWeyl ħ (mvDeriv 0 f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [mvToWeyl_C, mvDeriv_C, map_zero, mul_zero, add_zero]
    exact (Algebra.commutes a _).symm
  | add p q ihp ihq =>
    simp only [map_add, mul_add, add_mul, ihp, ihq, mvDeriv_add]; abel
  | mul_X p i ihp =>
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · have hPX : (WeylA2Param.P : WeylA2Param ℤ ħ) * WeylA2Param.X =
          WeylA2Param.X * WeylA2Param.P + algebraMap ℤ (WeylA2Param ℤ ħ) ħ :=
        sub_eq_iff_eq_add'.mp (WeylA2Param.bracket_P_X (R := ℤ) (ħ := ħ))
      rw [map_mul, ← mul_assoc, ihp, add_mul, mul_assoc, mvToWeyl_X0, hPX, mul_add,
          mvDeriv_mul, mvDeriv_X_self, mul_one, map_add, map_mul, mvToWeyl_X0, mul_add,
          ← mul_assoc (mvToWeyl ħ p), mul_assoc (algebraMap ℤ _ ħ),
          Algebra.commutes ħ (mvToWeyl ħ p)]
      abel
    · rw [map_mul, ← mul_assoc, ihp, add_mul, mul_assoc, mvToWeyl_X1, WeylA2Param.comm_P_Q,
          mvDeriv_mul, mvDeriv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, add_zero,
          map_mul, mvToWeyl_X1, ← mul_assoc, ← mul_assoc]

lemma Z_mul_mvToWeyl (ħ : ℤ) (f : MvPolynomial (Fin 2) ℤ) :
    (WeylA2Param.Z : WeylA2Param ℤ ħ) * mvToWeyl ħ f =
    mvToWeyl ħ f * WeylA2Param.Z +
      algebraMap ℤ (WeylA2Param ℤ ħ) ħ * mvToWeyl ħ (mvDeriv 1 f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [mvToWeyl_C, mvDeriv_C, map_zero, mul_zero, add_zero]
    exact (Algebra.commutes a _).symm
  | add p q ihp ihq =>
    simp only [map_add, mul_add, add_mul, ihp, ihq, mvDeriv_add]; abel
  | mul_X p i ihp =>
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · rw [map_mul, ← mul_assoc, ihp, add_mul, mul_assoc, mvToWeyl_X0, WeylA2Param.comm_Z_X,
          mvDeriv_mul, mvDeriv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, add_zero,
          map_mul, mvToWeyl_X0, ← mul_assoc, ← mul_assoc]
    · have hZQ : (WeylA2Param.Z : WeylA2Param ℤ ħ) * WeylA2Param.Q =
          WeylA2Param.Q * WeylA2Param.Z + algebraMap ℤ (WeylA2Param ℤ ħ) ħ :=
        sub_eq_iff_eq_add'.mp (WeylA2Param.bracket_Z_Q (R := ℤ) (ħ := ħ))
      rw [map_mul, ← mul_assoc, ihp, add_mul, mul_assoc, mvToWeyl_X1, hZQ, mul_add,
          mvDeriv_mul, mvDeriv_X_self, mul_one, map_add, map_mul, mvToWeyl_X1, mul_add,
          ← mul_assoc (mvToWeyl ħ p), mul_assoc (algebraMap ℤ _ ħ),
          Algebra.commutes ħ (mvToWeyl ħ p)]
      abel

end DC2Minimal.PBW

end

end Papers.dc2_minimal_quadratic
