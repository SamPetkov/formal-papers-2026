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

public import Papers.dc2_minimal_quadratic.BaseChangeAndCerts

/-!
# Classical Limit `PC_2(K)` and `JC_4(K)` Refutation

Section 3 of `MainDisproofAndClassical`: Poisson bracket limit, unit Jacobian determinant, explicit
collision, and `not_jacobian_conjecture_4` / `not_poisson_conjecture_2`.
-/

namespace Papers.dc2_minimal_quadratic

@[expose] public section

namespace DC2Minimal.PBW

/-! ### Section 3: Classical Limit `PC₂(K)` & `JC₄(K)` Refutation Over Every Char-0 Field `K` -/

section ClassicalLimitPC2JC4

noncomputable section

/-- Formal partial derivative on `MvPolynomial (Fin 4) R` (`0=x, 1=q, 2=p, 3=z`). -/
def mvDeriv4 {R : Type*} [CommRing R] (i : Fin 4) (P : MvPolynomial (Fin 4) R) :
    MvPolynomial (Fin 4) R :=
  P.coeff.sum fun m c =>
    if m i = 0 then 0 else MvPolynomial.monomial (m - Finsupp.single i 1) ((m i : R) * c)

lemma mvDeriv4_zero {R : Type*} [CommRing R] (i : Fin 4) :
    mvDeriv4 i (0 : MvPolynomial (Fin 4) R) = 0 := by simp [mvDeriv4, AddMonoidAlgebra.coeff_zero]

lemma mvDeriv4_add {R : Type*} [CommRing R] (i : Fin 4) (P Q : MvPolynomial (Fin 4) R) :
    mvDeriv4 i (P + Q) = mvDeriv4 i P + mvDeriv4 i Q := by
  unfold mvDeriv4
  rw [AddMonoidAlgebra.coeff_add]
  refine Finsupp.sum_add_index' (fun _ => by simp) (fun m a b => ?_)
  split_ifs <;> simp [mul_add, map_add]

lemma mvDeriv4_sum {R : Type*} [CommRing R] {ι : Type*} (i : Fin 4) (s : Finset ι)
    (f : ι → MvPolynomial (Fin 4) R) :
    mvDeriv4 i (∑ j ∈ s, f j) = ∑ j ∈ s, mvDeriv4 i (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvDeriv4_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, mvDeriv4_add, ih]

lemma mvDeriv4_monomial {R : Type*} [CommRing R] (i : Fin 4) (m : Fin 4 →₀ ℕ) (c : R) :
    mvDeriv4 i (MvPolynomial.monomial m c) =
    if m i = 0 then 0 else MvPolynomial.monomial (m - Finsupp.single i 1) ((m i : R) * c) := by
  unfold mvDeriv4
  rw [MvPolynomial.sum_monomial_eq (by simp)]

lemma mvDeriv4_C {R : Type*} [CommRing R] (i : Fin 4) (c : R) :
    mvDeriv4 i (MvPolynomial.C c) = 0 := by
  change mvDeriv4 i (MvPolynomial.monomial 0 c) = 0
  rw [mvDeriv4_monomial]; simp

lemma mvDeriv4_C_mul {R : Type*} [CommRing R] (i : Fin 4) (c : R) (P : MvPolynomial (Fin 4) R) :
    mvDeriv4 i (MvPolynomial.C c * P) = MvPolynomial.C c * mvDeriv4 i P := by
  rw [MvPolynomial.as_sum P, Finset.mul_sum, mvDeriv4_sum, mvDeriv4_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.C_mul_monomial, mvDeriv4_monomial, mvDeriv4_monomial]
  split_ifs
  · simp
  · rw [MvPolynomial.C_mul_monomial]; congr 1; ring

lemma mvDeriv4_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (i : Fin 4)
    (P : MvPolynomial (Fin 4) R) :
    mvDeriv4 i (MvPolynomial.map f P) = MvPolynomial.map f (mvDeriv4 i P) := by
  rw [MvPolynomial.as_sum P, map_sum, mvDeriv4_sum, mvDeriv4_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.map_monomial, mvDeriv4_monomial, mvDeriv4_monomial]
  split_ifs
  · simp
  · rw [MvPolynomial.map_monomial, map_mul f, map_natCast f]

lemma mvDeriv4_X {R : Type*} [CommRing R] (i j : Fin 4) :
    mvDeriv4 i (MvPolynomial.X j : MvPolynomial (Fin 4) R) = if i = j then 1 else 0 := by
  change mvDeriv4 i (MvPolynomial.monomial (Finsupp.single j 1) (1 : R)) = _
  rw [mvDeriv4_monomial]
  by_cases hij : i = j
  · subst hij; simp
  · have : (Finsupp.single j (1 : ℕ)) i = 0 := by simp [Ne.symm hij]
    simp [this, hij]

lemma mvDeriv4_mul {R : Type*} [CommRing R] (i : Fin 4) (P Q : MvPolynomial (Fin 4) R) :
    mvDeriv4 i (P * Q) = mvDeriv4 i P * Q + P * mvDeriv4 i Q := by
  have hmon : ∀ (m₁ m₂ : Fin 4 →₀ ℕ) (c₁ c₂ : R),
      mvDeriv4 i (MvPolynomial.monomial m₁ c₁ * MvPolynomial.monomial m₂ c₂) =
      mvDeriv4 i (MvPolynomial.monomial m₁ c₁) * MvPolynomial.monomial m₂ c₂ +
      MvPolynomial.monomial m₁ c₁ * mvDeriv4 i (MvPolynomial.monomial m₂ c₂) :=
          fun m₁ m₂ c₁ c₂ => by
    rw [MvPolynomial.monomial_mul_monomial, mvDeriv4_monomial, mvDeriv4_monomial, mvDeriv4_monomial]
    by_cases h1 : m₁ i = 0 <;> by_cases h2 : m₂ i = 0
    · simp [h1, h2]
    · have hsub : m₁ + m₂ - Finsupp.single i 1 = m₁ + (m₂ - Finsupp.single i 1) := by
        ext k; by_cases hk : k = i
        · subst hk; simp only [Finsupp.tsub_apply, add_apply, Finsupp.single_eq_same, h1]; omega
        · simp only [Finsupp.tsub_apply, add_apply, Finsupp.single_apply,
                     ite_eq_right hk, tsub_zero]
      simp only [h1, h2, ↓reduceIte, zero_mul, zero_add, MvPolynomial.monomial_mul_monomial,
                 add_apply, hsub]
      congr 1; ring
    · have hsub : m₁ + m₂ - Finsupp.single i 1 = (m₁ - Finsupp.single i 1) + m₂ := by
        ext k; by_cases hk : k = i
        · subst hk; simp only [Finsupp.tsub_apply, add_apply, Finsupp.single_eq_same, h2]; omega
        · simp only [Finsupp.tsub_apply, add_apply, Finsupp.single_apply,
                     ite_eq_right hk, tsub_zero]
      simp only [h1, h2, ↓reduceIte, mul_zero, add_zero, MvPolynomial.monomial_mul_monomial,
                 add_apply, hsub]
      congr 1; ring
    · have h12 : m₁ i + m₂ i ≠ 0 := by omega
      have hsub1 : m₁ + m₂ - Finsupp.single i 1 = (m₁ - Finsupp.single i 1) + m₂ := by
        ext k; by_cases hk : k = i
        · subst hk; simp only [Finsupp.tsub_apply, add_apply, Finsupp.single_eq_same]; omega
        · simp only [Finsupp.tsub_apply, add_apply, Finsupp.single_apply,
                     ite_eq_right hk, tsub_zero]
      have hsub2 : m₁ + m₂ - Finsupp.single i 1 = m₁ + (m₂ - Finsupp.single i 1) := by
        ext k; by_cases hk : k = i
        · subst hk; simp only [Finsupp.tsub_apply, add_apply, Finsupp.single_eq_same]; omega
        · simp only [Finsupp.tsub_apply, add_apply, Finsupp.single_apply,
                     ite_eq_right hk, tsub_zero]
      simp only [add_apply, h1, h2, h12, ↓reduceIte, MvPolynomial.monomial_mul_monomial, ← hsub1,
          ← hsub2,
                 ← map_add, Nat.cast_add]
      congr 1; ring
  rw [MvPolynomial.as_sum P, MvPolynomial.as_sum Q]
  rw [Finset.sum_mul, mvDeriv4_sum, mvDeriv4_sum, mvDeriv4_sum, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  rw [Finset.mul_sum, mvDeriv4_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m₂ _ => hmon m₁ m₂ _ _

/-- Canonical 4D Poisson bracket `{F, G} = (∂_p F ∂_x G - ∂_x F ∂_p G) + (∂_z F ∂_q G - ∂_q F ∂_z
G)`
    with `{p, x} = 1` and `{z, q} = 1`. -/
def poissonBracket {R : Type*} [CommRing R] (F G : MvPolynomial (Fin 4) R) :
    MvPolynomial (Fin 4) R :=
  (mvDeriv4 2 F * mvDeriv4 0 G - mvDeriv4 0 F * mvDeriv4 2 G) +
  (mvDeriv4 3 F * mvDeriv4 1 G - mvDeriv4 1 F * mvDeriv4 3 G)

lemma poissonBracket_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (F G : MvPolynomial (Fin 4) R) :
    poissonBracket (MvPolynomial.map f F) (MvPolynomial.map f G) =
    MvPolynomial.map f (poissonBracket F G) := by
  simp only [poissonBracket, mvDeriv4_map, map_add, map_sub, map_mul]

lemma poissonBracket_self {R : Type*} [CommRing R] (F : MvPolynomial (Fin 4) R) :
    poissonBracket F F = 0 := by
  unfold poissonBracket; ring

lemma poissonBracket_antisymm {R : Type*} [CommRing R] (F G : MvPolynomial (Fin 4) R) :
    poissonBracket F G = -poissonBracket G F := by
  unfold poissonBracket; ring

/-- 4-variable monomial exponent associated to a `PolyMonom4`. -/
def polyMonom4ToExp (m : PolyMonom4) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 m.ax + Finsupp.single 1 m.bq + Finsupp.single 2 m.cp + Finsupp.single 3 m.dz

lemma polyMonom4ToExp_apply (m : PolyMonom4) :
    polyMonom4ToExp m 0 = m.ax ∧ polyMonom4ToExp m 1 = m.bq ∧
    polyMonom4ToExp m 2 = m.cp ∧ polyMonom4ToExp m 3 = m.dz := by
  unfold polyMonom4ToExp
  refine ⟨by simp, by simp, by simp, by simp⟩

lemma polyMonom4ToExp_add (m₁ m₂ : PolyMonom4) :
    polyMonom4ToExp (PolyMonom4.shift m₁ m₂ 0 0) = polyMonom4ToExp m₁ + polyMonom4ToExp m₂ := by
  ext i; fin_cases i <;> simp [PolyMonom4.shift, polyMonom4ToExp]

/-- Extract the `ħ^k` coefficient of a formal-`ħ` operator as a classical polynomial in `ℚ[x, q, p,
z]`. -/
def weylFormalCoeffAt (k : ℕ) (A : WeylA2Formal ℚ) : MvPolynomial (Fin 4) ℚ :=
  A.toFinsupp.sum fun m p => MvPolynomial.monomial (polyMonom4ToExp m) (p.coeff k)

lemma weylFormalCoeffAt_zero (k : ℕ) : weylFormalCoeffAt k 0 = 0 := by
  simp [weylFormalCoeffAt]

lemma weylFormalCoeffAt_add (k : ℕ) (A B : WeylA2Formal ℚ) :
    weylFormalCoeffAt k (A + B) = weylFormalCoeffAt k A + weylFormalCoeffAt k B := by
  unfold weylFormalCoeffAt
  change (A.toFinsupp + B.toFinsupp).sum _ = _
  refine Finsupp.sum_add_index' (fun _ => by simp) (fun m p q => ?_)
  rw [Polynomial.coeff_add, map_add]

lemma weylFormalCoeffAt_sub (k : ℕ) (A B : WeylA2Formal ℚ) :
    weylFormalCoeffAt k (A - B) = weylFormalCoeffAt k A - weylFormalCoeffAt k B := by
  have h := weylFormalCoeffAt_add k (A - B) B
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma weylFormalCoeffAt_sum {ι : Type*} (k : ℕ) (s : Finset ι) (f : ι → WeylA2Formal ℚ) :
    weylFormalCoeffAt k (∑ i ∈ s, f i) = ∑ i ∈ s, weylFormalCoeffAt k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weylFormalCoeffAt_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, weylFormalCoeffAt_add, ih]

lemma weylFormalCoeffAt_single (k : ℕ) (m : PolyMonom4) (p : Polynomial ℚ) :
    weylFormalCoeffAt k (WeylA2Param.single m p) =
    MvPolynomial.monomial (polyMonom4ToExp m) (p.coeff k) := by
  unfold weylFormalCoeffAt
  rw [WeylA2Param.toFinsupp_single, Finsupp.sum_single_index (by simp)]

private lemma poly_coeff_mul_zero (p q : Polynomial ℚ) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, show Finset.antidiagonal 0 = {(0, 0)} from by decide]
  simp

private lemma poly_coeff_mul_one (p q : Polynomial ℚ) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} from by decide]
  simp

/-- **Exact Semiclassical Limit Theorem:**
    For ANY `A, B ∈ A₂(ℚ[ħ])`, the `ħ¹`-coefficient of `[A, B]` equals the canonical
    Poisson bracket `{A₀, B₀}` of their `ħ = 0` classical limits! -/
theorem coeff1_comm_eq_poissonBracket (A B : WeylA2Formal ℚ) :
    weylFormalCoeffAt 1 (A * B - B * A) =
    poissonBracket (weylFormalCoeffAt 0 A) (weylFormalCoeffAt 0 B) := by
  -- Helper for a single-monomial product `single m₁ p₁ * single m₂ p₂`
  have hsingle_prod : ∀ (m₁ m₂ : PolyMonom4) (p₁ p₂ : Polynomial ℚ),
      weylFormalCoeffAt 1 (WeylA2Param.single (ħ :=
          Polynomial.X) m₁ p₁ * WeylA2Param.single m₂ p₂) =
      MvPolynomial.monomial (polyMonom4ToExp m₁ + polyMonom4ToExp m₂)
        (p₁.coeff 0 * p₂.coeff 1 + p₁.coeff 1 * p₂.coeff 0) +
      mvDeriv4 2 (MvPolynomial.monomial (polyMonom4ToExp m₁) (p₁.coeff 0)) *
        mvDeriv4 0 (MvPolynomial.monomial (polyMonom4ToExp m₂) (p₂.coeff 0)) +
      mvDeriv4 3 (MvPolynomial.monomial (polyMonom4ToExp m₁) (p₁.coeff 0)) *
        mvDeriv4 1 (MvPolynomial.monomial (polyMonom4ToExp m₂) (p₂.coeff 0)) :=
            fun m₁ m₂ p₁ p₂ => by
    have hmul : WeylA2Param.single (ħ := Polynomial.X) m₁ p₁ * WeylA2Param.single m₂ p₂ =
        (p₁ * p₂) • WeylA2Param.mulMonom Polynomial.X m₁ m₂ := by
      apply WeylA2Param.embedInvX_injective
      rw [map_mul, map_smul, WeylA2Param.embedInvX_single, WeylA2Param.embedInvX_single,
          WeylA2InvXParam.single_mul_single]
      congr 1
      unfold WeylA2Param.mulMonom WeylA2InvXParam.mulMonom
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hle : j ≤ m₂.ax ∧ l ≤ m₂.bq
      · rw [WeylA2Param.embedInvX_single]; congr 1
        unfold PolyMonom4.toMonom4 PolyMonom4.shift Monom4.shift
        simp only [Monom4.mk.injEq, and_true]; omega
      · push Not at hle
        have hz : WeylA2InvXParam.pbwCoeff m₁.toMonom4 m₂.toMonom4 j l = 0 := by
          unfold WeylA2InvXParam.pbwCoeff PolyMonom4.toMonom4
          by_cases hj : j ≤ m₂.ax
          · rw [fallingFact_nat_eq_zero_of_lt m₂.bq l (hle hj)]; simp
          · rw [fallingFact_nat_eq_zero_of_lt m₂.ax j (by omega)]; simp
        have hz' : WeylA2Param.pbwCoeff m₁ m₂ j l = 0 := hz
        simp [hz, hz']
    rw [hmul]
    unfold WeylA2Param.mulMonom
    rw [Finset.smul_sum, weylFormalCoeffAt_sum]
    have hinner : ∀ j ∈ Finset.range (m₁.cp + 1),
        weylFormalCoeffAt 1 ((p₁ * p₂) • ∑ l ∈ Finset.range (m₁.dz + 1),
          WeylA2Param.single (PolyMonom4.shift m₁ m₂ j l)
            ((WeylA2Param.pbwCoeff m₁ m₂ j l : Polynomial ℚ) * Polynomial.X ^ (j + l))) =
        ∑ l ∈ Finset.range (m₁.dz + 1),
          MvPolynomial.monomial (polyMonom4ToExp (PolyMonom4.shift m₁ m₂ j l))
            (((p₁ * p₂) * ((WeylA2Param.pbwCoeff m₁ m₂ j l : Polynomial ℚ) *
              Polynomial.X ^ (j + l))).coeff 1) := fun j _ => by
      rw [Finset.smul_sum, weylFormalCoeffAt_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [WeylA2Param.smul_single, weylFormalCoeffAt_single]
    rw [Finset.sum_congr rfl hinner]
    -- Collapse the double sum over `j, l`: only `(0,0)`, `(1,0)`, `(0,1)` can have `j + l ≤ 1`!
    have hcoeff_high : ∀ j l : ℕ, 1 < j + l →
        ((p₁ * p₂) * ((WeylA2Param.pbwCoeff m₁ m₂ j l : Polynomial ℚ) *
          Polynomial.X ^ (j + l))).coeff 1 = 0 := fun j l hgt => by
      rw [mul_comm ((WeylA2Param.pbwCoeff m₁ m₂ j l : Polynomial ℚ)), ← mul_assoc,
          Polynomial.coeff_mul_intCast, Polynomial.coeff_mul_X_pow']
      rw [ite_eq_right (by omega), zero_mul]
    have hcoeff_00 : ((p₁ * p₂) * ((WeylA2Param.pbwCoeff m₁ m₂ 0 0 : Polynomial ℚ) *
        Polynomial.X ^ (0 + 0))).coeff 1 = p₁.coeff 0 * p₂.coeff 1 + p₁.coeff 1 * p₂.coeff 0 := by
      simp only [WeylA2Param.pbwCoeff, Nat.choose_zero_right, fallingFact, Nat.cast_one,
                 mul_one, Int.cast_one, add_zero, pow_zero, poly_coeff_mul_one]
    have hterm_0 : (∑ l ∈ Finset.range (m₁.dz + 1),
        MvPolynomial.monomial (polyMonom4ToExp (PolyMonom4.shift m₁ m₂ 0 l))
          (((p₁ * p₂) * ((WeylA2Param.pbwCoeff m₁ m₂ 0 l : Polynomial ℚ) *
            Polynomial.X ^ (0 + l))).coeff 1)) =
        MvPolynomial.monomial (polyMonom4ToExp m₁ + polyMonom4ToExp m₂)
          (p₁.coeff 0 * p₂.coeff 1 + p₁.coeff 1 * p₂.coeff 0) +
        mvDeriv4 3 (MvPolynomial.monomial (polyMonom4ToExp m₁) (p₁.coeff 0)) *
          mvDeriv4 1 (MvPolynomial.monomial (polyMonom4ToExp m₂) (p₂.coeff 0)) := by
      rw [Finset.sum_range_succ']
      rw [hcoeff_00, polyMonom4ToExp_add, add_comm]
      apply congrArg (_ + ·)
      cases hdz : m₁.dz with
      | zero =>
        simp [mvDeriv4_monomial, (polyMonom4ToExp_apply m₁).2.2.2, hdz]
      | succ d' =>
        rw [Finset.sum_range_succ']
        have hrest : ∑ x ∈ Finset.range d',
            MvPolynomial.monomial (polyMonom4ToExp (PolyMonom4.shift m₁ m₂ 0 (x + 1 + 1)))
              (((p₁ * p₂) * ((WeylA2Param.pbwCoeff m₁ m₂ 0 (x + 1 + 1) : Polynomial ℚ) *
                Polynomial.X ^ (0 + (x + 1 + 1)))).coeff 1) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          rw [hcoeff_high 0 (x + 1 + 1) (by omega), map_zero]
        rw [hrest, zero_add, mvDeriv4_monomial, mvDeriv4_monomial]
        simp only [(polyMonom4ToExp_apply m₁).2.2.2, (polyMonom4ToExp_apply m₂).2.1, hdz,
                   Nat.succ_ne_zero, ↓reduceIte]
        by_cases hbq : m₂.bq = 0
        · simp [hbq, WeylA2Param.pbwCoeff, fallingFact, hdz]
        · rw [ite_eq_right hbq, MvPolynomial.monomial_mul_monomial, show (0 : ℕ) + 1 = 1 from rfl]
          have hexp : polyMonom4ToExp (PolyMonom4.shift m₁ m₂ 0 1) =
              (polyMonom4ToExp m₁ - Finsupp.single 3 1) +
                  (polyMonom4ToExp m₂ - Finsupp.single 1 1) := by
            ext i; fin_cases i <;>
              simp [PolyMonom4.shift, polyMonom4ToExp, hdz]
          rw [hexp]; congr 1
          rw [pow_one,
              mul_comm ((WeylA2Param.pbwCoeff m₁ m₂ 0 1 : Polynomial ℚ)), ← mul_assoc,
              Polynomial.coeff_mul_intCast, Polynomial.coeff_mul_X, poly_coeff_mul_zero]
          simp only [WeylA2Param.pbwCoeff, Nat.choose_zero_right, Nat.choose_one_right,
                     fallingFact, hdz, Nat.cast_one, mul_one, one_mul, Int.cast_mul,
                     Int.cast_natCast]
          push_cast
          ring
    have hterm_1 : (∑ j ∈ Finset.range m₁.cp, ∑ l ∈ Finset.range (m₁.dz + 1),
        MvPolynomial.monomial (polyMonom4ToExp (PolyMonom4.shift m₁ m₂ (j + 1) l))
          (((p₁ * p₂) * ((WeylA2Param.pbwCoeff m₁ m₂ (j + 1) l : Polynomial ℚ) *
            Polynomial.X ^ (j + 1 + l))).coeff 1)) =
        mvDeriv4 2 (MvPolynomial.monomial (polyMonom4ToExp m₁) (p₁.coeff 0)) *
          mvDeriv4 0 (MvPolynomial.monomial (polyMonom4ToExp m₂) (p₂.coeff 0)) := by
      cases hcp : m₁.cp with
      | zero =>
        simp [mvDeriv4_monomial, (polyMonom4ToExp_apply m₁).2.2.1, hcp]
      | succ c' =>
        rw [Finset.sum_range_succ']
        have hrest : ∑ x ∈ Finset.range c', ∑ l ∈ Finset.range (m₁.dz + 1),
            MvPolynomial.monomial (polyMonom4ToExp (PolyMonom4.shift m₁ m₂ (x + 1 + 1) l))
              (((p₁ * p₂) * ((WeylA2Param.pbwCoeff m₁ m₂ (x + 1 + 1) l : Polynomial ℚ) *
                Polynomial.X ^ (x + 1 + 1 + l))).coeff 1) = 0 := by
          refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun l _ => ?_
          rw [hcoeff_high (x + 1 + 1) l (by omega), map_zero]
        rw [hrest, zero_add, Finset.sum_range_succ']
        have hrest_l : ∑ x ∈ Finset.range m₁.dz,
            MvPolynomial.monomial (polyMonom4ToExp (PolyMonom4.shift m₁ m₂ 1 (x + 1)))
              (((p₁ * p₂) * ((WeylA2Param.pbwCoeff m₁ m₂ 1 (x + 1) : Polynomial ℚ) *
                Polynomial.X ^ (1 + (x + 1)))).coeff 1) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          rw [hcoeff_high 1 (x + 1) (by omega), map_zero]
        rw [hrest_l, zero_add, mvDeriv4_monomial, mvDeriv4_monomial]
        simp only [(polyMonom4ToExp_apply m₁).2.2.1, (polyMonom4ToExp_apply m₂).1, hcp,
                   Nat.succ_ne_zero, ↓reduceIte]
        by_cases hax : m₂.ax = 0
        · simp [hax, WeylA2Param.pbwCoeff, fallingFact, hcp]
        · rw [ite_eq_right hax, MvPolynomial.monomial_mul_monomial, show (0 : ℕ) + 1 = 1 from rfl]
          have hexp : polyMonom4ToExp (PolyMonom4.shift m₁ m₂ 1 0) =
              (polyMonom4ToExp m₁ - Finsupp.single 2 1) +
                  (polyMonom4ToExp m₂ - Finsupp.single 0 1) := by
            ext i; fin_cases i <;>
              simp [PolyMonom4.shift, polyMonom4ToExp, hcp]
          rw [hexp]; congr 1
          rw [pow_one,
              mul_comm ((WeylA2Param.pbwCoeff m₁ m₂ 1 0 : Polynomial ℚ)), ← mul_assoc,
              Polynomial.coeff_mul_intCast, Polynomial.coeff_mul_X, poly_coeff_mul_zero]
          simp only [WeylA2Param.pbwCoeff, Nat.choose_zero_right, Nat.choose_one_right,
                     fallingFact, hcp, Nat.cast_one, mul_one, Int.cast_mul,
                     Int.cast_natCast]
          push_cast
          ring
    rw [Finset.sum_range_succ', hterm_0, hterm_1]
    ring
  -- Extend from single monomials to arbitrary `A, B` by bilinearity!
  rw [WeylA2Param.eq_sum_single A, WeylA2Param.eq_sum_single B]
  unfold Finsupp.sum
  rw [weylFormalCoeffAt_sub, Finset.sum_mul, Finset.sum_mul,
      weylFormalCoeffAt_sum, weylFormalCoeffAt_sum]
  have hL : ∀ m₁ ∈ A.toFinsupp.support,
      weylFormalCoeffAt 1 (WeylA2Param.single m₁ (A.toFinsupp m₁) *
        ∑ m₂ ∈ B.toFinsupp.support, WeylA2Param.single m₂ (B.toFinsupp m₂)) =
      ∑ m₂ ∈ B.toFinsupp.support,
        weylFormalCoeffAt 1 (WeylA2Param.single m₁ (A.toFinsupp m₁) *
          WeylA2Param.single m₂ (B.toFinsupp m₂)) := fun m₁ _ => by
    rw [Finset.mul_sum, weylFormalCoeffAt_sum]
  have hR : ∀ m₂ ∈ B.toFinsupp.support,
      weylFormalCoeffAt 1 (WeylA2Param.single m₂ (B.toFinsupp m₂) *
        ∑ m₁ ∈ A.toFinsupp.support, WeylA2Param.single m₁ (A.toFinsupp m₁)) =
      ∑ m₁ ∈ A.toFinsupp.support,
        weylFormalCoeffAt 1 (WeylA2Param.single m₂ (B.toFinsupp m₂) *
          WeylA2Param.single m₁ (A.toFinsupp m₁)) := fun m₂ _ => by
    rw [Finset.mul_sum, weylFormalCoeffAt_sum]
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_comm (s := B.toFinsupp.support),
      ← Finset.sum_sub_distrib]
  have hA0 : weylFormalCoeffAt 0 (∑ m₁ ∈ A.toFinsupp.support,
      WeylA2Param.single m₁ (A.toFinsupp m₁)) =
      ∑ m₁ ∈ A.toFinsupp.support,
          MvPolynomial.monomial (polyMonom4ToExp m₁) ((A.toFinsupp m₁).coeff 0) := by
    rw [weylFormalCoeffAt_sum]
    exact Finset.sum_congr rfl fun m₁ _ => weylFormalCoeffAt_single 0 m₁ _
  have hB0 : weylFormalCoeffAt 0 (∑ m₂ ∈ B.toFinsupp.support,
      WeylA2Param.single m₂ (B.toFinsupp m₂)) =
      ∑ m₂ ∈ B.toFinsupp.support,
          MvPolynomial.monomial (polyMonom4ToExp m₂) ((B.toFinsupp m₂).coeff 0) := by
    rw [weylFormalCoeffAt_sum]
    exact Finset.sum_congr rfl fun m₂ _ => weylFormalCoeffAt_single 0 m₂ _
  rw [hA0, hB0]
  unfold poissonBracket
  simp only [mvDeriv4_sum]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  refine Finset.sum_congr rfl fun m₂ _ => ?_
  rw [hsingle_prod m₁ m₂, hsingle_prod m₂ m₁, add_comm (polyMonom4ToExp m₂) (polyMonom4ToExp m₁)]
  have hsym : (A.toFinsupp m₁).coeff 0 * (B.toFinsupp m₂).coeff 1 +
      (A.toFinsupp m₁).coeff 1 * (B.toFinsupp m₂).coeff 0 =
      (B.toFinsupp m₂).coeff 0 * (A.toFinsupp m₁).coeff 1 +
      (B.toFinsupp m₂).coeff 1 * (A.toFinsupp m₁).coeff 0 := by ring
  rw [hsym]; ring

/-- The classical limit polynomial map `Φ_cl : Fin 4 → MvPolynomial (Fin 4) K` over any char-0
field `K`. -/
def xclQ : MvPolynomial (Fin 4) ℚ := weylFormalCoeffAt 0 xhatHbar
/-- Definition `qclQ` in the DC₂ minimal-quadratic construction. -/
def qclQ : MvPolynomial (Fin 4) ℚ := weylFormalCoeffAt 0 qhatHbar
/-- Definition `pclQ` in the DC₂ minimal-quadratic construction. -/
def pclQ : MvPolynomial (Fin 4) ℚ := weylFormalCoeffAt 0 phatHbar
/-- Definition `zclQ` in the DC₂ minimal-quadratic construction. -/
def zclQ : MvPolynomial (Fin 4) ℚ := weylFormalCoeffAt 0 zhatHbar

/-- Definition `classicalMapQ` in the DC₂ minimal-quadratic construction. -/
def classicalMapQ : Fin 4 → MvPolynomial (Fin 4) ℚ := ![xclQ, qclQ, pclQ, zclQ]

/-- Definition `classicalMap` in the DC₂ minimal-quadratic construction. -/
def classicalMap (K : Type*) [Field K] [CharZero K] : Fin 4 → MvPolynomial (Fin 4) K :=
  fun i => MvPolynomial.map (Rat.castHom K) (classicalMapQ i)

/-- **All 6 Canonical Classical Poisson Brackets over `ℚ`** (immediate from `WeylA2Formal ℚ`!). -/
theorem classical_poisson_brackets_Q :
    poissonBracket pclQ xclQ = 1 ∧
    poissonBracket zclQ qclQ = 1 ∧
    poissonBracket xclQ qclQ = 0 ∧
    poissonBracket pclQ zclQ = 0 ∧
    poissonBracket pclQ qclQ = 0 ∧
    poissonBracket zclQ xclQ = 0 := by
  have hX1 : weylFormalCoeffAt 1 (algebraMap (Polynomial ℚ) (WeylA2Formal ℚ) Polynomial.X) = 1 := by
    change weylFormalCoeffAt 1 (WeylA2Param.single PolyMonom4.one Polynomial.X) = 1
    rw [weylFormalCoeffAt_single]
    have h0 : polyMonom4ToExp PolyMonom4.one = 0 := by
      ext i; fin_cases i <;> simp [polyMonom4ToExp, PolyMonom4.one]
    simp [h0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pclQ, xclQ, ← coeff1_comm_eq_poissonBracket, bracket_Phat_Xhat_hbar, hX1]
  · rw [zclQ, qclQ, ← coeff1_comm_eq_poissonBracket, bracket_Zhat_Qhat_hbar, hX1]
  · rw [xclQ, qclQ, ← coeff1_comm_eq_poissonBracket, comm_Xhat_Qhat_hbar, sub_self,
      weylFormalCoeffAt_zero]
  · rw [pclQ, zclQ, ← coeff1_comm_eq_poissonBracket, comm_Phat_Zhat_hbar, sub_self,
      weylFormalCoeffAt_zero]
  · rw [pclQ, qclQ, ← coeff1_comm_eq_poissonBracket, comm_Phat_Qhat_hbar, sub_self,
      weylFormalCoeffAt_zero]
  · rw [zclQ, xclQ, ← coeff1_comm_eq_poissonBracket, comm_Zhat_Xhat_hbar, sub_self,
      weylFormalCoeffAt_zero]

/-- **All 6 Canonical Classical Poisson Brackets over Every Char-0 Field `K`.** -/
theorem classical_poisson_brackets (K : Type*) [Field K] [CharZero K] :
    poissonBracket (classicalMap K 2) (classicalMap K 0) = 1 ∧
    poissonBracket (classicalMap K 3) (classicalMap K 1) = 1 ∧
    poissonBracket (classicalMap K 0) (classicalMap K 1) = 0 ∧
    poissonBracket (classicalMap K 2) (classicalMap K 3) = 0 ∧
    poissonBracket (classicalMap K 2) (classicalMap K 1) = 0 ∧
    poissonBracket (classicalMap K 3) (classicalMap K 0) = 0 := by
  rcases classical_poisson_brackets_Q with ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [classicalMap, classicalMapQ, Matrix.cons_val_zero, Matrix.cons_val_one,
               Matrix.cons_val, poissonBracket_map]
  · rw [h1, map_one]
  · rw [h2, map_one]
  · rw [h3, map_zero]
  · rw [h4, map_zero]
  · rw [h5, map_zero]
  · rw [h6, map_zero]

/-- 4×4 Jacobian matrix of a polynomial map `F : Fin 4 → MvPolynomial (Fin 4) R`. -/
def jacMatrix {R : Type*} [CommRing R] (F : Fin 4 → MvPolynomial (Fin 4) R) :
    Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) R) :=
  Matrix.of fun i j => mvDeriv4 j (F i)

/-- Standard 4×4 symplectic matrix `Ω` with `Ω_{0,2} = -1, Ω_{2,0} = 1, Ω_{1,3} = -1, Ω_{3,1} = 1`.
-/
def sympOmega (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 2 then -1
    else if i = 1 ∧ j = 3 then -1
    else if i = 2 ∧ j = 0 then 1
    else if i = 3 ∧ j = 1 then 1
    else 0

/-- Explicit 3×3 and 4×4 determinant formulas over any commutative ring `R`. -/
def det3 {R : Type*} [CommRing R] (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) : R :=
  a00 * (a11 * a22 - a12 * a21) -
  a01 * (a10 * a22 - a12 * a20) +
  a02 * (a10 * a21 - a11 * a20)

/-- Definition `det4` in the DC₂ minimal-quadratic construction. -/
def det4 {R : Type*} [CommRing R] (M : Fin 4 → Fin 4 → R) : R :=
  M 0 0 * det3 (M 1 1) (M 1 2) (M 1 3) (M 2 1) (M 2 2) (M 2 3) (M 3 1) (M 3 2) (M 3 3) -
  M 0 1 * det3 (M 1 0) (M 1 2) (M 1 3) (M 2 0) (M 2 2) (M 2 3) (M 3 0) (M 3 2) (M 3 3) +
  M 0 2 * det3 (M 1 0) (M 1 1) (M 1 3) (M 2 0) (M 2 1) (M 2 3) (M 3 0) (M 3 1) (M 3 3) -
  M 0 3 * det3 (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2) (M 3 0) (M 3 1) (M 3 2)

lemma det_matrix_of_fin4 {R : Type*} [CommRing R] (M : Fin 4 → Fin 4 → R) :
    (Matrix.of M).det = det4 M := by
  have h00 : Fin.succAbove (0 : Fin 4) 0 = 1 := by decide
  have h01 : Fin.succAbove (0 : Fin 4) 1 = 2 := by decide
  have h02 : Fin.succAbove (0 : Fin 4) 2 = 3 := by decide
  have h10 : Fin.succAbove (1 : Fin 4) 0 = 0 := by decide
  have h11 : Fin.succAbove (1 : Fin 4) 1 = 2 := by decide
  have h12 : Fin.succAbove (1 : Fin 4) 2 = 3 := by decide
  have h20 : Fin.succAbove (2 : Fin 4) 0 = 0 := by decide
  have h21 : Fin.succAbove (2 : Fin 4) 1 = 1 := by decide
  have h22 : Fin.succAbove (2 : Fin 4) 2 = 3 := by decide
  have h30 : Fin.succAbove (3 : Fin 4) 0 = 0 := by decide
  have h31 : Fin.succAbove (3 : Fin 4) 1 = 1 := by decide
  have h32 : Fin.succAbove (3 : Fin 4) 2 = 2 := by decide
  have hs0 : Fin.succ (0 : Fin 3) = 1 := by decide
  have hs1 : Fin.succ (1 : Fin 3) = 2 := by decide
  have hs2 : Fin.succ (2 : Fin 3) = 3 := by decide
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.submatrix_apply, Matrix.det_fin_three,
             hs0, hs1, hs2, h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32,
             Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
             pow_zero, pow_one, det4, det3]
  have hp2 : (-1 : R) ^ (2 : ℕ) = 1 := by ring
  have hp3 : (-1 : R) ^ (3 : ℕ) = -1 := by ring
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := by decide
  rw [hv3, hp2, hp3]
  ring

lemma det_sympOmega (R : Type*) [CommRing R] : (sympOmega R).det = 1 := by
  rw [show sympOmega R = Matrix.of (fun i j => sympOmega R i j) from rfl, det_matrix_of_fin4]
  simp [det4, det3, sympOmega]

lemma jacMatrix_mul_sympOmega_mul_transpose {R : Type*} [CommRing R]
    (F : Fin 4 → MvPolynomial (Fin 4) R) (i j : Fin 4) :
    (jacMatrix F * sympOmega (MvPolynomial (Fin 4) R) * (jacMatrix F).transpose) i j =
    poissonBracket (F i) (F j) := by
  simp [Matrix.mul_apply, Fin.sum_univ_four, jacMatrix, sympOmega, poissonBracket]
  ring

lemma jacMatrix_det_sq_eq_one (K : Type*) [Field K] [CharZero K] :
    (jacMatrix (classicalMap K)).det ^ 2 = 1 := by
  have hsymp : jacMatrix (classicalMap K) * sympOmega (MvPolynomial (Fin 4) K) *
      (jacMatrix (classicalMap K)).transpose = sympOmega (MvPolynomial (Fin 4) K) := by
    refine Matrix.ext fun i j => ?_
    rw [jacMatrix_mul_sympOmega_mul_transpose]
    rcases classical_poisson_brackets K with ⟨hPX, hZQ, hXQ, hPZ, hPQ, hZX⟩
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
    · simp [sympOmega, poissonBracket_self]
    · simp [sympOmega, hXQ]
    · rw [poissonBracket_antisymm, hPX]; simp [sympOmega]
    · rw [poissonBracket_antisymm, hZX, neg_zero]; simp [sympOmega]
    · rw [poissonBracket_antisymm, hXQ, neg_zero]; simp [sympOmega]
    · simp [sympOmega, poissonBracket_self]
    · rw [poissonBracket_antisymm, hPQ, neg_zero]; simp [sympOmega]
    · rw [poissonBracket_antisymm, hZQ]; simp [sympOmega]
    · simp [sympOmega, hPX]
    · simp [sympOmega, hPQ]
    · simp [sympOmega, poissonBracket_self]
    · simp [sympOmega, hPZ]
    · simp [sympOmega, hZX]
    · simp [sympOmega, hZQ]
    · rw [poissonBracket_antisymm, hPZ, neg_zero]; simp [sympOmega]
    · simp [sympOmega, poissonBracket_self]
  have hdet := congrArg Matrix.det hsymp
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_sympOmega, mul_one] at hdet
  simpa [sq] using hdet

/-- Universal naturality of `MvPolynomial.eval` under base-ring homomorphisms `f : R →+* S`. -/
private lemma mvEval_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (pt : Fin n → R) (P : MvPolynomial (Fin n) R) :
    MvPolynomial.eval (fun j => f (pt j)) (MvPolynomial.map f P) = f (MvPolynomial.eval pt P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p i ih => simp [ih]

/-- Explicit closed form of `weylFormalCoeffAt 0 (op.toWeylFormalQ D)` in `MvPolynomial (Fin 4)
ℚ`. -/
def mv2ToMv4Q (P : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 4) ℚ :=
  MvPolynomial.rename (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1)
    (MvPolynomial.map (Int.castRingHom ℚ) P)

lemma eval_mv2ToMv4_Q (pt : Fin 4 → ℚ) (P : MvPolynomial (Fin 2) ℤ) :
    MvPolynomial.eval pt (mv2ToMv4Q P) =
    MvPolynomial.eval ![pt 0, pt 1] (MvPolynomial.map (Int.castRingHom ℚ) P) := by
  unfold mv2ToMv4Q
  rw [MvPolynomial.eval_rename]
  refine congrArg (fun v => MvPolynomial.eval v _) ?_
  funext i; fin_cases i <;> simp

lemma eval_bpoly_mv2ToMv4_Q (x q : ℤ) (p z : ℚ) (bp : BPoly) :
    MvPolynomial.eval ![(x : ℚ), (q : ℚ), p, z] (mv2ToMv4Q (bpolyToMv bp)) =
    ((bpolyEval x q bp : ℤ) : ℚ) := by
  rw [eval_mv2ToMv4_Q]
  have hvec : ![![(x : ℚ), (q : ℚ), p, z] 0, ![(x : ℚ), (q : ℚ), p, z] 1] =
      fun j : Fin 2 => Int.castRingHom ℚ (![x, q] j) := by
    funext i; fin_cases i <;> rfl
  rw [hvec, mvEval_map, ← bpolyEval_eq_eval]; rfl

lemma mvDeriv4_mv2ToMv4_Q_0 (P : MvPolynomial (Fin 2) ℤ) :
    mvDeriv4 0 (mv2ToMv4Q P) = mv2ToMv4Q (mvDeriv 0 P) := by
  rw [MvPolynomial.as_sum P]
  unfold mv2ToMv4Q
  simp only [map_sum, mvDeriv4_sum, mvDeriv_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.map_monomial, MvPolynomial.rename_monomial, mvDeriv4_monomial, mvDeriv_monomial]
  have hinj : Function.Injective (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
  have hf0 : (Finsupp.mapDomain (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1) m) 0 = m 0 :=
    Finsupp.mapDomain_apply_of_injective hinj m 0
  rw [hf0]
  split_ifs with h0
  · simp
  · rw [MvPolynomial.map_monomial, MvPolynomial.rename_monomial,
        map_mul (Int.castRingHom ℚ), map_natCast (Int.castRingHom ℚ)]
    refine congrArg (fun e => MvPolynomial.monomial e _) ?_
    ext k
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl | rfl
    · simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      have h0b : Finsupp.mapDomain (fun i : Fin 2 => if i =
          0 then (0 : Fin 4) else 1) (m - Finsupp.single (0 : Fin 2) (1 : ℕ)) 0 =
          (m - Finsupp.single (0 : Fin 2) (1 : ℕ)) 0 :=
              Finsupp.mapDomain_apply_of_injective hinj (m - Finsupp.single 0 1) 0
      rw [hf0, h0b]; simp
    · simp only [Finsupp.tsub_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte, tsub_zero]
      have h1a : Finsupp.mapDomain (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1) m 1 = m 1 :=
        Finsupp.mapDomain_apply_of_injective hinj m 1
      have h1b : Finsupp.mapDomain (fun i : Fin 2 => if i =
          0 then (0 : Fin 4) else 1) (m - Finsupp.single (0 : Fin 2) (1 : ℕ)) 1 =
          (m - Finsupp.single (0 : Fin 2) (1 : ℕ)) 1 :=
              Finsupp.mapDomain_apply_of_injective hinj (m - Finsupp.single 0 1) 1
      rw [h1a, h1b]; simp
    · have h2a : Finsupp.mapDomain (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1) m 2 = 0 :=
        Finsupp.mapDomain_of_notMem_range m 2 (by rintro ⟨i, hi⟩; fin_cases i <;> simp at hi)
      have h2b : Finsupp.mapDomain (fun i : Fin 2 => if i =
          0 then (0 : Fin 4) else 1) (m - Finsupp.single 0 1) 2 = 0 :=
        Finsupp.mapDomain_of_notMem_range _ 2 (by rintro ⟨i, hi⟩; fin_cases i <;> simp at hi)
      simp [h2a, h2b]
    · have h3a : Finsupp.mapDomain (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1) m 3 = 0 :=
        Finsupp.mapDomain_of_notMem_range m 3 (by rintro ⟨i, hi⟩; fin_cases i <;> simp at hi)
      have h3b : Finsupp.mapDomain (fun i : Fin 2 => if i =
          0 then (0 : Fin 4) else 1) (m - Finsupp.single 0 1) 3 = 0 :=
        Finsupp.mapDomain_of_notMem_range _ 3 (by rintro ⟨i, hi⟩; fin_cases i <;> simp at hi)
      simp [h3a, h3b]

lemma mvDeriv4_mv2ToMv4_Q_1 (P : MvPolynomial (Fin 2) ℤ) :
    mvDeriv4 1 (mv2ToMv4Q P) = mv2ToMv4Q (mvDeriv 1 P) := by
  rw [MvPolynomial.as_sum P]
  unfold mv2ToMv4Q
  simp only [map_sum, mvDeriv4_sum, mvDeriv_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.map_monomial, MvPolynomial.rename_monomial, mvDeriv4_monomial, mvDeriv_monomial]
  have hinj : Function.Injective (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
  have hf1 : (Finsupp.mapDomain (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1) m) 1 = m 1 :=
    Finsupp.mapDomain_apply_of_injective hinj m 1
  rw [hf1]
  split_ifs with h1
  · simp
  · rw [MvPolynomial.map_monomial, MvPolynomial.rename_monomial,
        map_mul (Int.castRingHom ℚ), map_natCast (Int.castRingHom ℚ)]
    refine congrArg (fun e => MvPolynomial.monomial e _) ?_
    ext k
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl | rfl
    · simp only [Finsupp.tsub_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte, tsub_zero]
      have h0a : Finsupp.mapDomain (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1) m 0 = m 0 :=
        Finsupp.mapDomain_apply_of_injective hinj m 0
      have h0b : Finsupp.mapDomain (fun i : Fin 2 => if i =
          0 then (0 : Fin 4) else 1) (m - Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 =
          (m - Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 :=
              Finsupp.mapDomain_apply_of_injective hinj (m - Finsupp.single 1 1) 0
      rw [h0a, h0b]; simp
    · simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      have h1b : Finsupp.mapDomain (fun i : Fin 2 => if i =
          0 then (0 : Fin 4) else 1) (m - Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 =
          (m - Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 :=
              Finsupp.mapDomain_apply_of_injective hinj (m - Finsupp.single 1 1) 1
      rw [hf1, h1b]; simp
    · have h2a : Finsupp.mapDomain (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1) m 2 = 0 :=
        Finsupp.mapDomain_of_notMem_range m 2 (by rintro ⟨i, hi⟩; fin_cases i <;> simp at hi)
      have h2b : Finsupp.mapDomain (fun i : Fin 2 => if i =
          0 then (0 : Fin 4) else 1) (m - Finsupp.single 1 1) 2 = 0 :=
        Finsupp.mapDomain_of_notMem_range _ 2 (by rintro ⟨i, hi⟩; fin_cases i <;> simp at hi)
      simp [h2a, h2b]
    · have h3a : Finsupp.mapDomain (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1) m 3 = 0 :=
        Finsupp.mapDomain_of_notMem_range m 3 (by rintro ⟨i, hi⟩; fin_cases i <;> simp at hi)
      have h3b : Finsupp.mapDomain (fun i : Fin 2 => if i =
          0 then (0 : Fin 4) else 1) (m - Finsupp.single 1 1) 3 = 0 :=
        Finsupp.mapDomain_of_notMem_range _ 3 (by rintro ⟨i, hi⟩; fin_cases i <;> simp at hi)
      simp [h3a, h3b]

lemma mvDeriv4_mv2ToMv4_Q_2 (P : MvPolynomial (Fin 2) ℤ) : mvDeriv4 2 (mv2ToMv4Q P) = 0 := by
  rw [MvPolynomial.as_sum P]; unfold mv2ToMv4Q; simp only [map_sum, mvDeriv4_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [MvPolynomial.map_monomial, MvPolynomial.rename_monomial, mvDeriv4_monomial]
  have h2 : Finsupp.mapDomain (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1) m 2 = 0 :=
    Finsupp.mapDomain_of_notMem_range m 2 (by rintro ⟨i, hi⟩; fin_cases i <;> simp at hi)
  simp [h2]

lemma mvDeriv4_mv2ToMv4_Q_3 (P : MvPolynomial (Fin 2) ℤ) : mvDeriv4 3 (mv2ToMv4Q P) = 0 := by
  rw [MvPolynomial.as_sum P]; unfold mv2ToMv4Q; simp only [map_sum, mvDeriv4_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [MvPolynomial.map_monomial, MvPolynomial.rename_monomial, mvDeriv4_monomial]
  have h3 : Finsupp.mapDomain (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1) m 3 = 0 :=
    Finsupp.mapDomain_of_notMem_range m 3 (by rintro ⟨i, hi⟩; fin_cases i <;> simp at hi)
  simp [h3]

lemma weylFormalCoeffAt_0_mul (A B : WeylA2Formal ℚ) :
    weylFormalCoeffAt 0 (A * B) = weylFormalCoeffAt 0 A * weylFormalCoeffAt 0 B := by
  have hsingle : ∀ (m₁ m₂ : PolyMonom4) (p₁ p₂ : Polynomial ℚ),
      weylFormalCoeffAt 0 (WeylA2Param.single (ħ :=
          Polynomial.X) m₁ p₁ * WeylA2Param.single m₂ p₂) =
      MvPolynomial.monomial (polyMonom4ToExp m₁) (p₁.coeff 0) *
      MvPolynomial.monomial (polyMonom4ToExp m₂) (p₂.coeff 0) := fun m₁ m₂ p₁ p₂ => by
    have hmul : WeylA2Param.single (ħ := Polynomial.X) m₁ p₁ * WeylA2Param.single m₂ p₂ =
        (p₁ * p₂) • WeylA2Param.mulMonom Polynomial.X m₁ m₂ := by
      apply WeylA2Param.embedInvX_injective
      rw [map_mul, map_smul, WeylA2Param.embedInvX_single, WeylA2Param.embedInvX_single,
          WeylA2InvXParam.single_mul_single]
      congr 1
      unfold WeylA2Param.mulMonom WeylA2InvXParam.mulMonom
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum]; refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hle : j ≤ m₂.ax ∧ l ≤ m₂.bq
      · rw [WeylA2Param.embedInvX_single]; congr 1
        unfold PolyMonom4.toMonom4 PolyMonom4.shift Monom4.shift
        simp only [Monom4.mk.injEq, and_true]; omega
      · push Not at hle
        have hz : WeylA2InvXParam.pbwCoeff m₁.toMonom4 m₂.toMonom4 j l = 0 := by
          unfold WeylA2InvXParam.pbwCoeff PolyMonom4.toMonom4
          by_cases hj : j ≤ m₂.ax
          · rw [fallingFact_nat_eq_zero_of_lt m₂.bq l (hle hj)]; simp
          · rw [fallingFact_nat_eq_zero_of_lt m₂.ax j (by omega)]; simp
        have hz' : WeylA2Param.pbwCoeff m₁ m₂ j l = 0 := hz
        simp [hz, hz']
    rw [hmul]; unfold WeylA2Param.mulMonom
    rw [Finset.smul_sum, weylFormalCoeffAt_sum]
    rw [Finset.sum_range_succ']
    have hrest : ∑ x ∈ Finset.range m₁.cp,
        weylFormalCoeffAt 0 ((p₁ * p₂) • ∑ l ∈ Finset.range (m₁.dz + 1),
          WeylA2Param.single (PolyMonom4.shift m₁ m₂ (x + 1) l)
            ((WeylA2Param.pbwCoeff m₁ m₂ (x + 1) l : Polynomial ℚ) * Polynomial.X ^ (x + 1 +
                l))) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [Finset.smul_sum, weylFormalCoeffAt_sum]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [WeylA2Param.smul_single, weylFormalCoeffAt_single,
          mul_comm ((WeylA2Param.pbwCoeff m₁ m₂ (x + 1) l : Polynomial ℚ)), ← mul_assoc,
          Polynomial.coeff_mul_intCast, Polynomial.coeff_mul_X_pow', ite_eq_right (by omega),
              zero_mul,
          map_zero]
    rw [hrest, zero_add, Finset.smul_sum, weylFormalCoeffAt_sum, Finset.sum_range_succ']
    have hrest_l : ∑ x ∈ Finset.range m₁.dz,
        weylFormalCoeffAt 0 ((p₁ * p₂) • WeylA2Param.single (PolyMonom4.shift m₁ m₂ 0 (x + 1))
          ((WeylA2Param.pbwCoeff m₁ m₂ 0 (x + 1) : Polynomial ℚ) * Polynomial.X ^ (0 + (x +
              1)))) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [WeylA2Param.smul_single, weylFormalCoeffAt_single,
          mul_comm ((WeylA2Param.pbwCoeff m₁ m₂ 0 (x + 1) : Polynomial ℚ)), ← mul_assoc,
          Polynomial.coeff_mul_intCast, Polynomial.coeff_mul_X_pow', ite_eq_right (by omega),
              zero_mul,
          map_zero]
    rw [hrest_l, zero_add, WeylA2Param.smul_single, weylFormalCoeffAt_single, polyMonom4ToExp_add,
        MvPolynomial.monomial_mul_monomial]
    simp [WeylA2Param.pbwCoeff, fallingFact]
  rw [WeylA2Param.eq_sum_single A, WeylA2Param.eq_sum_single B]
  unfold Finsupp.sum
  rw [Finset.sum_mul, weylFormalCoeffAt_sum, weylFormalCoeffAt_sum, weylFormalCoeffAt_sum,
      Finset.sum_mul]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  rw [Finset.mul_sum, weylFormalCoeffAt_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₂ _ => ?_
  rw [hsingle, weylFormalCoeffAt_single, weylFormalCoeffAt_single]

/-- Exact explicit formula for `weylFormalCoeffAt 0 (op.toWeylFormalQ D)`. -/
lemma weylFormalCoeffAt_0_FormalQuadOp (D : ℤ) (op : FormalQuadOp) :
    weylFormalCoeffAt 0 (op.toWeylFormalQ D) =
    MvPolynomial.C ((1 : ℚ) / (D : ℚ)) * (
      mv2ToMv4Q (bpolyToMv op.c20) * (MvPolynomial.X 2 * MvPolynomial.X 2) +
      mv2ToMv4Q (bpolyToMv op.c11) * (MvPolynomial.X 2 * MvPolynomial.X 3) +
      mv2ToMv4Q (bpolyToMv op.c02) * (MvPolynomial.X 3 * MvPolynomial.X 3) +
      mv2ToMv4Q (bpolyToMv op.c10h0) * MvPolynomial.X 2 +
      mv2ToMv4Q (bpolyToMv op.c01h0) * MvPolynomial.X 3 +
      mv2ToMv4Q (bpolyToMv op.c00h0)) := by
  have hC : ∀ c : ℚ,
      weylFormalCoeffAt 0 (algebraMap (Polynomial ℚ) (WeylA2Formal ℚ) (Polynomial.C c)) =
      MvPolynomial.C c := fun c => by
    change weylFormalCoeffAt 0 (WeylA2Param.single PolyMonom4.one (Polynomial.C c)) = _
    rw [weylFormalCoeffAt_single]
    have h0 : polyMonom4ToExp PolyMonom4.one = 0 := by
      ext i; fin_cases i <;> simp [polyMonom4ToExp, PolyMonom4.one]
    rw [h0, Polynomial.coeff_C_zero]; rfl
  have hX : weylFormalCoeffAt 0 (algebraMap (Polynomial ℚ) (WeylA2Formal ℚ) Polynomial.X) = 0 := by
    change weylFormalCoeffAt 0 (WeylA2Param.single PolyMonom4.one Polynomial.X) = 0
    rw [weylFormalCoeffAt_single]; simp
  have hX2 : weylFormalCoeffAt 0 (algebraMap (Polynomial ℚ) (WeylA2Formal ℚ) (Polynomial.X ^ 2))
      = 0 := by
    change weylFormalCoeffAt 0 (WeylA2Param.single PolyMonom4.one (Polynomial.X ^ 2)) = 0
    rw [weylFormalCoeffAt_single]; simp
  have hP : weylFormalCoeffAt 0 (WeylA2Param.P : WeylA2Formal ℚ) = MvPolynomial.X 2 := by
    change weylFormalCoeffAt 0 (WeylA2Param.single ⟨0, 0, 1, 0⟩ 1) = _
    rw [weylFormalCoeffAt_single]
    have he : polyMonom4ToExp ⟨0, 0, 1, 0⟩ = Finsupp.single 2 1 := by
      ext i; fin_cases i <;> simp [polyMonom4ToExp]
    simp [he, MvPolynomial.X]
  have hZ : weylFormalCoeffAt 0 (WeylA2Param.Z : WeylA2Formal ℚ) = MvPolynomial.X 3 := by
    change weylFormalCoeffAt 0 (WeylA2Param.single ⟨0, 0, 0, 1⟩ 1) = _
    rw [weylFormalCoeffAt_single]
    have he : polyMonom4ToExp ⟨0, 0, 0, 1⟩ = Finsupp.single 3 1 := by
      ext i; fin_cases i <;> simp [polyMonom4ToExp]
    simp [he, MvPolynomial.X]
  have hmv : ∀ P : MvPolynomial (Fin 2) ℤ, weylFormalCoeffAt 0 (mvToWeylFormalQ P) =
      mv2ToMv4Q P := fun P => by
    change weylFormalCoeffAt 0 (P.coeff.sum fun m c => WeylA2Param.single ⟨m 0, m 1, 0,
        0⟩ (Polynomial.C (c : ℚ))) = _
    unfold Finsupp.sum
    rw [weylFormalCoeffAt_sum]
    conv_rhs => rw [MvPolynomial.as_sum P]
    unfold mv2ToMv4Q; simp only [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [weylFormalCoeffAt_single, MvPolynomial.map_monomial, MvPolynomial.rename_monomial]
    simp only [Polynomial.coeff_C_zero, eq_intCast]
    refine congrArg (fun e => MvPolynomial.monomial e _) ?_
    ext k
    have hinj : Function.Injective (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1) := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
    fin_cases k
    · have := Finsupp.mapDomain_apply_of_injective hinj m 0; simpa [polyMonom4ToExp] using this.symm
    · have := Finsupp.mapDomain_apply_of_injective hinj m 1; simpa [polyMonom4ToExp] using this.symm
    · have h2 : Finsupp.mapDomain (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1) m 2 = 0 :=
        Finsupp.mapDomain_of_notMem_range m 2 (by rintro ⟨i, hi⟩; fin_cases i <;> simp at hi)
      simp [polyMonom4ToExp, h2]
    · have h3 : Finsupp.mapDomain (fun i : Fin 2 => if i = 0 then (0 : Fin 4) else 1) m 3 = 0 :=
        Finsupp.mapDomain_of_notMem_range m 3 (by rintro ⟨i, hi⟩; fin_cases i <;> simp at hi)
      simp [polyMonom4ToExp, h3]
  unfold FormalQuadOp.toWeylFormalQ
  simp only [weylFormalCoeffAt_0_mul, weylFormalCoeffAt_add, hC, hX, hX2, hP, hZ, hmv,
             zero_mul, add_zero]

/-- Cleared integer Jacobian entries at `P1 = (1, 1, 0, 0)` for a `FormalQuadOp`. -/
def jacRowAt11 (op : FormalQuadOp) : Fin 4 → ℤ :=
  ![bpolyEval 1 1 (bpolyDx op.c00h0),
    bpolyEval 1 1 (bpolyDq op.c00h0),
    bpolyEval 1 1 op.c10h0,
    bpolyEval 1 1 op.c01h0]

lemma eval_deriv_FormalQuadOp_at_11 (D : ℤ) (op : FormalQuadOp) (j : Fin 4) :
    MvPolynomial.eval ![(1 : ℚ), 1, 0, 0] (mvDeriv4 j (weylFormalCoeffAt 0 (op.toWeylFormalQ D))) =
    ((1 : ℚ) / (D : ℚ)) * ((jacRowAt11 op j : ℤ) : ℚ) := by
  rw [weylFormalCoeffAt_0_FormalQuadOp, mvDeriv4_C_mul]
  simp only [map_mul, MvPolynomial.eval_C]
  apply congrArg (((1 : ℚ) / (D : ℚ)) * ·)
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  have h32 : (3 : Fin 4) ≠ 2 := by decide
  have hpt2 : ![(1 : ℚ), 1, 0, 0] 2 = 0 := rfl
  have hpt3 : ![(1 : ℚ), 1, 0, 0] 3 = 0 := rfl
  have h11 : ![(1 : ℚ), 1, 0, 0] = ![((1 : ℤ) : ℚ), ((1 : ℤ) : ℚ), 0, 0] := by simp
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
  rcases hj with rfl | rfl | rfl | rfl
  · simp only [mvDeriv4_add, mvDeriv4_mul, mvDeriv4_X, mvDeriv4_mv2ToMv4_Q_0,
               h02, h03, ↓reduceIte, map_add, map_mul, MvPolynomial.eval_X,
               hpt2, hpt3, mul_zero, zero_mul, add_zero, zero_add]
    rw [← bpolyToMv_dx, h11, eval_bpoly_mv2ToMv4_Q]; rfl
  · simp only [mvDeriv4_add, mvDeriv4_mul, mvDeriv4_X, mvDeriv4_mv2ToMv4_Q_1,
               h12, h13, ↓reduceIte, map_add, map_mul, MvPolynomial.eval_X,
               hpt2, hpt3, mul_zero, zero_mul, add_zero, zero_add]
    rw [← bpolyToMv_dq, h11, eval_bpoly_mv2ToMv4_Q]; rfl
  · simp only [mvDeriv4_add, mvDeriv4_mul, mvDeriv4_X, mvDeriv4_mv2ToMv4_Q_2,
               h23, ↓reduceIte, map_add, map_mul, map_one, MvPolynomial.eval_X,
               hpt2, hpt3, mul_zero, zero_mul, mul_one, add_zero, zero_add]
    rw [h11, eval_bpoly_mv2ToMv4_Q]; rfl
  · simp only [mvDeriv4_add, mvDeriv4_mul, mvDeriv4_X, mvDeriv4_mv2ToMv4_Q_3,
               h32, ↓reduceIte, map_add, map_mul, map_one, MvPolynomial.eval_X,
               hpt2, hpt3, mul_zero, zero_mul, mul_one, add_zero, zero_add]
    rw [h11, eval_bpoly_mv2ToMv4_Q]; rfl

/-- Definition `jacAt11Int` in the DC₂ minimal-quadratic construction. -/
def jacAt11Int : Fin 4 → Fin 4 → ℤ :=
  ![jacRowAt11 xhatFop, jacRowAt11 qhatFop, jacRowAt11 phatFop, jacRowAt11 zhatFop]

private lemma det_jacAt11Int_eq : det4 jacAt11Int = denomX * denomQ * denomP * denomZ := by rfl

/-- **Exact Jacobian Determinant Theorem over Every Char-0 Field `K`:**
    `(jacMatrix (classicalMap K)).det = 1` IDENTICALLY in `MvPolynomial (Fin 4) K`! -/
theorem classicalMap_jacDet_eq_one (K : Type*) [Field K] [CharZero K] :
    (jacMatrix (classicalMap K)).det = 1 := by
  have hdet_Q : (jacMatrix classicalMapQ).det = 1 := by
    have hsq := jacMatrix_det_sq_eq_one ℚ
    have hmap_id : classicalMap ℚ = classicalMapQ := by
      funext i; simp [classicalMap, MvPolynomial.map_id]
    rw [hmap_id] at hsq
    have hfac : ((jacMatrix classicalMapQ).det - 1) * ((jacMatrix classicalMapQ).det + 1) =
        0 := by
      have : ((jacMatrix classicalMapQ).det - 1) * ((jacMatrix classicalMapQ).det + 1) =
          (jacMatrix classicalMapQ).det ^ 2 - 1 := by ring
      rw [this, hsq, sub_self]
    rcases mul_eq_zero.mp hfac with hpos | hneg
    · exact sub_eq_zero.mp hpos
    · exfalso
      have hdet_neg : (jacMatrix classicalMapQ).det = -1 := eq_neg_of_add_eq_zero_left hneg
      -- Evaluate `det` at `P1 = ![1, 1, 0, 0]` to show `eval P1 det = 1 ≠ -1`!
      set pt : Fin 4 → ℚ := ![1, 1, 0, 0]
      have hev_neg : MvPolynomial.eval pt (jacMatrix classicalMapQ).det = -1 := by
        rw [hdet_neg, map_neg, map_one]
      have hmat : (MvPolynomial.eval pt).mapMatrix (jacMatrix classicalMapQ) =
          Matrix.diagonal ![(1 : ℚ) / (denomX : ℚ), (1 : ℚ) / (denomQ : ℚ),
                            (1 : ℚ) / (denomP : ℚ), (1 : ℚ) / (denomZ : ℚ)] *
          (Int.castRingHom ℚ).mapMatrix (Matrix.of jacAt11Int) := by
        refine Matrix.ext fun i j => ?_
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_mul,
                   jacMatrix, Matrix.of_apply]
        fin_cases i
        · simpa [classicalMapQ, xclQ, xhatHbar, jacAt11Int] using
            eval_deriv_FormalQuadOp_at_11 denomX xhatFop j
        · simpa [classicalMapQ, qclQ, qhatHbar, jacAt11Int] using
            eval_deriv_FormalQuadOp_at_11 denomQ qhatFop j
        · simpa [classicalMapQ, pclQ, phatHbar, jacAt11Int] using
            eval_deriv_FormalQuadOp_at_11 denomP phatFop j
        · simpa [classicalMapQ, zclQ, zhatHbar, jacAt11Int] using
            eval_deriv_FormalQuadOp_at_11 denomZ zhatFop j
      have hev_pos : MvPolynomial.eval pt (jacMatrix classicalMapQ).det = 1 := by
        rw [RingHom.map_det, hmat, Matrix.det_mul, Matrix.det_diagonal,
            ← RingHom.map_det, det_matrix_of_fin4, det_jacAt11Int_eq]
        simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
                   Matrix.cons_val_two, Matrix.cons_val_three, eq_intCast, Int.cast_mul]
        have hX := D_X_ne_zero'; have hQ := D_Q_ne_zero'
        have hP := D_P_ne_zero'; have hZ := D_Z_ne_zero'
        calc ((1 : ℚ) / denomX * (1 / denomQ) * (1 / denomP) * (1 / denomZ)) *
              (denomX * denomQ * denomP * denomZ)
            = ((1 / denomX) * denomX) * ((1 / denomQ) * denomQ) *
                ((1 / denomP) * denomP) * ((1 / denomZ) * denomZ) := by
              ring
          _ = 1 := by rw [one_div_mul_cancel hX, one_div_mul_cancel hQ,
                          one_div_mul_cancel hP, one_div_mul_cancel hZ]; ring
      rw [hev_pos] at hev_neg
      norm_num at hev_neg
  have hjac_map : jacMatrix (classicalMap K) =
      (MvPolynomial.map (Rat.castHom K)).mapMatrix (jacMatrix classicalMapQ) := by
    refine Matrix.ext fun i j => ?_
    simp [jacMatrix, classicalMap, mvDeriv4_map]
  rw [hjac_map, ← RingHom.map_det, hdet_Q, map_one]

/-- Exact `ℚ⁴` collision point `P1 = (1, 1, 0, 0)` and `P2 = (-1, 3, p2Num/p2Den, z2Num/z2Den)`
    from `anc/dc2_counterexample_pure_Q.json`. -/
def p2Num : ℤ := 88103813040386692024781802881064492402223797
/-- Definition `p2Den` in the DC₂ minimal-quadratic construction. -/
def p2Den : ℤ := 14229446019923788538199890140197482878720
/-- Definition `z2Num` in the DC₂ minimal-quadratic construction. -/
def z2Num : ℤ := 22813050813599171462000081327006866389
/-- Definition `z2Den` in the DC₂ minimal-quadratic construction. -/
def z2Den : ℤ := 4464849947450987540450417272175008

/-- Definition `collisionP1` in the DC₂ minimal-quadratic construction. -/
def collisionP1 (K : Type*) [Field K] : Fin 4 → K := ![1, 1, 0, 0]
/-- Definition `collisionP2` in the DC₂ minimal-quadratic construction. -/
def collisionP2 (K : Type*) [Field K] : Fin 4 → K :=
  ![-1, 3, (p2Num : K) / (p2Den : K), (z2Num : K) / (z2Den : K)]

/-- Cleared integer collision test for a `FormalQuadOp`: checks
    `op_cl(1, 1, 0, 0) =
        op_cl(-1, 3, p2Num/p2Den, z2Num/z2Den)` after multiplying by `D * p2Den^2 *
            z2Den^2`. -/
def checkCollisionOp (op : FormalQuadOp) : Bool :=
  let v1 := bpolyEval 1 1 op.c00h0 * (p2Den * p2Den) * (z2Den * z2Den)
  let c20 := bpolyEval (-1) 3 op.c20
  let c11 := bpolyEval (-1) 3 op.c11
  let c02 := bpolyEval (-1) 3 op.c02
  let c10 := bpolyEval (-1) 3 op.c10h0
  let c01 := bpolyEval (-1) 3 op.c01h0
  let c00 := bpolyEval (-1) 3 op.c00h0
  let v2 := c20 * (p2Num * p2Num) * (z2Den * z2Den) +
            c11 * (p2Num * p2Den) * (z2Num * z2Den) +
            c02 * (p2Den * p2Den) * (z2Num * z2Num) +
            c10 * (p2Num * p2Den) * (z2Den * z2Den) +
            c01 * (p2Den * p2Den) * (z2Num * z2Den) +
            c00 * (p2Den * p2Den) * (z2Den * z2Den)
  v1 == v2

private lemma checkCollision_X_ok : checkCollisionOp xhatFop = true := by rfl
private lemma checkCollision_Q_ok : checkCollisionOp qhatFop = true := by rfl
private lemma checkCollision_P_ok : checkCollisionOp phatFop = true := by rfl
private lemma checkCollision_Z_ok : checkCollisionOp zhatFop = true := by rfl

private lemma p2_den_ne_zero : (p2Den : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by decide)
private lemma z2_den_ne_zero : (z2Den : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by decide)

private lemma eval_collision_of_check {D : ℤ} {op : FormalQuadOp}
    (h : checkCollisionOp op = true) :
    MvPolynomial.eval (collisionP1 ℚ) (weylFormalCoeffAt 0 (op.toWeylFormalQ D)) =
    MvPolynomial.eval (collisionP2 ℚ) (weylFormalCoeffAt 0 (op.toWeylFormalQ D)) := by
  unfold checkCollisionOp at h
  rw [beq_iff_eq] at h
  have hQ : ((bpolyEval 1 1 op.c00h0 * (p2Den * p2Den) * (z2Den * z2Den) : ℤ) : ℚ) =
      ((bpolyEval (-1) 3 op.c20 * (p2Num * p2Num) * (z2Den * z2Den) +
        bpolyEval (-1) 3 op.c11 * (p2Num * p2Den) * (z2Num * z2Den) +
        bpolyEval (-1) 3 op.c02 * (p2Den * p2Den) * (z2Num * z2Num) +
        bpolyEval (-1) 3 op.c10h0 * (p2Num * p2Den) * (z2Den * z2Den) +
        bpolyEval (-1) 3 op.c01h0 * (p2Den * p2Den) * (z2Num * z2Den) +
        bpolyEval (-1) 3 op.c00h0 * (p2Den * p2Den) * (z2Den * z2Den) : ℤ) : ℚ) :=
    congrArg (Int.cast : ℤ → ℚ) h
  rw [weylFormalCoeffAt_0_FormalQuadOp]
  have hp1_2 : collisionP1 ℚ 2 = 0 := rfl
  have hp1_3 : collisionP1 ℚ 3 = 0 := rfl
  have hp2_2 : collisionP2 ℚ 2 = (p2Num : ℚ) / p2Den := rfl
  have hp2_3 : collisionP2 ℚ 3 = (z2Num : ℚ) / z2Den := rfl
  simp only [map_mul, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X,
             hp1_2, hp1_3, hp2_2, hp2_3, mul_zero, zero_add]
  apply congrArg (((1 : ℚ) / (D : ℚ)) * ·)
  have h1 : MvPolynomial.eval (collisionP1 ℚ) (mv2ToMv4Q (bpolyToMv op.c00h0)) =
      ((bpolyEval 1 1 op.c00h0 : ℤ) : ℚ) := by
    have hp1 : collisionP1 ℚ = ![((1 : ℤ) : ℚ), ((1 : ℤ) : ℚ), 0, 0] := by
      funext i; fin_cases i <;> simp [collisionP1]
    rw [hp1]; exact eval_bpoly_mv2ToMv4_Q 1 1 0 0 op.c00h0
  have hm1_eq : collisionP2 ℚ =
      ![((-1 : ℤ) : ℚ), ((3 : ℤ) : ℚ), (p2Num : ℚ) / p2Den, (z2Num : ℚ) / z2Den] := by
    funext i; fin_cases i <;> simp [collisionP2]
  rw [h1, hm1_eq, eval_bpoly_mv2ToMv4_Q, eval_bpoly_mv2ToMv4_Q, eval_bpoly_mv2ToMv4_Q,
      eval_bpoly_mv2ToMv4_Q, eval_bpoly_mv2ToMv4_Q, eval_bpoly_mv2ToMv4_Q]
  have hp := p2_den_ne_zero
  have hz := z2_den_ne_zero
  have hden : ((p2Den : ℚ) * p2Den) * ((z2Den : ℚ) * z2Den) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hp hp) (mul_ne_zero hz hz)
  apply mul_right_cancel₀ hden
  push_cast at hQ
  calc ((bpolyEval 1 1 op.c00h0 : ℤ) : ℚ) * (((p2Den : ℚ) * p2Den) * ((z2Den : ℚ) * z2Den))
      = ((bpolyEval 1 1 op.c00h0 : ℤ) : ℚ) * ((p2Den : ℚ) * p2Den) * ((z2Den : ℚ) * z2Den) :=
          by ring
    _ = _ := by
        rw [hQ]
        have hpd : ((p2Num : ℚ) / p2Den) * p2Den = p2Num := div_mul_cancel₀ _ hp
        have hzd : ((z2Num : ℚ) / z2Den) * z2Den = z2Num := div_mul_cancel₀ _ hz
        have h1' : (((p2Num : ℚ) / p2Den) * ((p2Num : ℚ) / p2Den)) * ((p2Den : ℚ) * p2Den) =
            (p2Num : ℚ) * p2Num := by
          calc _ = (((p2Num : ℚ) / p2Den) * p2Den) * (((p2Num : ℚ) / p2Den) * p2Den) := by
                ring
            _ = _ := by rw [hpd]
        have h2' : (((z2Num : ℚ) / z2Den) * ((z2Num : ℚ) / z2Den)) * ((z2Den : ℚ) * z2Den) =
            (z2Num : ℚ) * z2Num := by
          calc _ = (((z2Num : ℚ) / z2Den) * z2Den) * (((z2Num : ℚ) / z2Den) * z2Den) := by
                ring
            _ = _ := by rw [hzd]
        have h3' : ((p2Num : ℚ) / p2Den) * ((p2Den : ℚ) * p2Den) = (p2Num : ℚ) * p2Den := by
          calc _ = (((p2Num : ℚ) / p2Den) * p2Den) * p2Den := by ring
            _ = _ := by rw [hpd]
        have h4' : ((z2Num : ℚ) / z2Den) * ((z2Den : ℚ) * z2Den) = (z2Num : ℚ) * z2Den := by
          calc _ = (((z2Num : ℚ) / z2Den) * z2Den) * z2Den := by ring
            _ = _ := by rw [hzd]
        calc _ = ((bpolyEval (-1) 3 op.c20 : ℤ) : ℚ) *
                  ((((p2Num : ℚ) / p2Den) * ((p2Num : ℚ) / p2Den)) * ((p2Den : ℚ) * p2Den)) *
                  ((z2Den : ℚ) * z2Den) +
                ((bpolyEval (-1) 3 op.c11 : ℤ) : ℚ) *
                  (((p2Num : ℚ) / p2Den) * ((p2Den : ℚ) * p2Den)) *
                  (((z2Num : ℚ) / z2Den) * ((z2Den : ℚ) * z2Den)) +
                ((bpolyEval (-1) 3 op.c02 : ℤ) : ℚ) *
                  ((p2Den : ℚ) * p2Den) *
                  ((((z2Num : ℚ) / z2Den) * ((z2Num : ℚ) / z2Den)) * ((z2Den : ℚ) * z2Den)) +
                ((bpolyEval (-1) 3 op.c10h0 : ℤ) : ℚ) *
                  (((p2Num : ℚ) / p2Den) * ((p2Den : ℚ) * p2Den)) *
                  ((z2Den : ℚ) * z2Den) +
                ((bpolyEval (-1) 3 op.c01h0 : ℤ) : ℚ) *
                  ((p2Den : ℚ) * p2Den) *
                  (((z2Num : ℚ) / z2Den) * ((z2Den : ℚ) * z2Den)) +
                ((bpolyEval (-1) 3 op.c00h0 : ℤ) : ℚ) *
                  ((p2Den : ℚ) * p2Den) * ((z2Den : ℚ) * z2Den) := by
                rw [h1', h2', h3', h4']
          _ = _ := by ring

/-- **Exact Collision in `K⁴` over Every Char-0 Field `K`:**
    `collisionP1 K ≠ collisionP2 K`,
        yet `classicalMap K` sends both points to the exact same image! -/
theorem classicalMap_collision (K : Type*) [Field K] [CharZero K] :
    collisionP1 K ≠ collisionP2 K ∧
    ∀ i : Fin 4, MvPolynomial.eval (collisionP1 K) (classicalMap K i) =
                 MvPolynomial.eval (collisionP2 K) (classicalMap K i) := by
  refine ⟨?_, ?_⟩
  · intro heq
    have h0 := congrFun heq 0
    simp only [collisionP1, collisionP2, Matrix.cons_val_zero] at h0
    have h2 : (2 : K) = 0 := by
      calc (2 : K) = 1 + 1 := by norm_num
        _ = 1 + (-1) := by rw [← h0]
        _ = 0 := add_neg_cancel _
    exact (by norm_num : (2 : K) ≠ 0) h2
  · intro i
    have hP1 : collisionP1 K = fun j => Rat.castHom K (collisionP1 ℚ j) := by
      ext j; fin_cases j <;> simp [collisionP1]
    have hP2 : collisionP2 K = fun j => Rat.castHom K (collisionP2 ℚ j) := by
      ext j; fin_cases j <;> simp [collisionP2]
    have hev_map : ∀ (pt : Fin 4 → ℚ) (P : MvPolynomial (Fin 4) ℚ),
        MvPolynomial.eval (fun j => Rat.castHom K (pt j)) (MvPolynomial.map (Rat.castHom K) P) =
        Rat.castHom K (MvPolynomial.eval pt P) := fun pt P => mvEval_map (Rat.castHom K) pt P
    rw [classicalMap, hP1, hP2, hev_map, hev_map]
    apply congrArg (Rat.castHom K)
    fin_cases i
    · exact eval_collision_of_check checkCollision_X_ok
    · exact eval_collision_of_check checkCollision_Q_ok
    · exact eval_collision_of_check checkCollision_P_ok
    · exact eval_collision_of_check checkCollision_Z_ok

/-- **Canonical Statement of the 4-Variable Jacobian Conjecture `JC₄(K)`:**
    Every polynomial map `F : K⁴ → K⁴` with `det(DF) = 1` admits a polynomial left-inverse `G`
    (under polynomial composition `MvPolynomial.aeval F (G i) = MvPolynomial.X i`). -/
def JacobianConjecture4 (K : Type*) [Field K] : Prop :=
  ∀ F : Fin 4 → MvPolynomial (Fin 4) K, (jacMatrix F).det = 1 →
    ∃ G : Fin 4 → MvPolynomial (Fin 4) K,
      ∀ i : Fin 4, MvPolynomial.aeval F (G i) = MvPolynomial.X i

/-- **Canonical Statement of the 2-Degree-of-Freedom Poisson Conjecture `PC₂(K)`:**
    Every Poisson endomorphism of `K[x, q, p,
        z]` preserving all 6 canonical brackets is invertible. -/
def PoissonConjecture2 (K : Type*) [Field K] : Prop :=
  ∀ F : Fin 4 → MvPolynomial (Fin 4) K,
    (poissonBracket (F 2) (F 0) = 1 ∧ poissonBracket (F 3) (F 1) = 1 ∧
     poissonBracket (F 0) (F 1) = 0 ∧ poissonBracket (F 2) (F 3) = 0 ∧
     poissonBracket (F 2) (F 1) = 0 ∧ poissonBracket (F 3) (F 0) = 0) →
    ∃ G : Fin 4 → MvPolynomial (Fin 4) K,
      ∀ i : Fin 4, MvPolynomial.aeval F (G i) = MvPolynomial.X i

private lemma mvEval_aeval {n : ℕ} {K : Type*} [CommRing K]
    (pt : Fin n → K) (F : Fin n → MvPolynomial (Fin n) K) (P : MvPolynomial (Fin n) K) :
    MvPolynomial.eval pt (MvPolynomial.aeval F P) =
    MvPolynomial.eval (fun j => MvPolynomial.eval pt (F j)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p i ih => simp [ih]

/-- No polynomial map `G` can be a left-inverse of `classicalMap K` (immediate from collision!). -/
theorem classicalMap_no_polynomial_inverse (K : Type*) [Field K] [CharZero K] :
    ¬ ∃ G : Fin 4 → MvPolynomial (Fin 4) K,
        ∀ i : Fin 4, MvPolynomial.aeval (classicalMap K) (G i) = MvPolynomial.X i := by
  rintro ⟨G, hG⟩
  rcases classicalMap_collision K with ⟨hne, hcoll⟩
  apply hne
  ext i
  have h1 := congrArg (MvPolynomial.eval (collisionP1 K)) (hG i)
  have h2 := congrArg (MvPolynomial.eval (collisionP2 K)) (hG i)
  rw [mvEval_aeval, MvPolynomial.eval_X] at h1 h2
  have hfun : (fun j => MvPolynomial.eval (collisionP1 K) (classicalMap K j)) =
      (fun j => MvPolynomial.eval (collisionP2 K) (classicalMap K j)) := funext hcoll
  rw [← h1, hfun, h2]

/-- **UNCONDITIONAL DISPROOF OF `JC₄(K)` OVER EVERY CHARACTERISTIC-ZERO FIELD `K`.** -/
theorem not_jacobian_conjecture_4 (K : Type*) [Field K] [CharZero K] :
    ¬ JacobianConjecture4 K := fun hjc4 =>
  classicalMap_no_polynomial_inverse K (hjc4 (classicalMap K) (classicalMap_jacDet_eq_one K))

/-- **UNCONDITIONAL DISPROOF OF `PC₂(K)` OVER EVERY CHARACTERISTIC-ZERO FIELD `K`.** -/
theorem not_poisson_conjecture_2 (K : Type*) [Field K] [CharZero K] :
    ¬ PoissonConjecture2 K := fun hpc2 =>
  classicalMap_no_polynomial_inverse K (hpc2 (classicalMap K) (classical_poisson_brackets K))

end

end ClassicalLimitPC2JC4

end DC2Minimal.PBW

end

end Papers.dc2_minimal_quadratic
