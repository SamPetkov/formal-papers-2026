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

public import Papers.dc2_minimal_quadratic.ClassicalLimitPC2JC4

/-!
# Sharp Minimal Nonlinear Momentum-Degree Contrast

Section 4 of `MainDisproofAndClassical`: proof that momentum degree `<= 1` reduces to `JC_2`.
-/

namespace Papers.dc2_minimal_quadratic

@[expose] public section

namespace DC2Minimal.PBW

/-! ### Section 4: Sharp Minimal Nonlinear Momentum-Degree Contrast (`deg_{p,z} ≤ 1` vs
`(2,2,2,2)`) -/

section MomentumDegreeMinimality

noncomputable section

/-- Momentum-degree predicate `deg_{p,z}(A) ≤ d` on `WeylA2 K`. -/
def momDegLe {K : Type*} [CommRing K] (d : ℕ) (A : WeylA2 K) : Prop :=
  ∀ m ∈ A.toFinsupp.support, m.momDeg ≤ d

/-- Extract the `(cp, dz)`-slot of `A : WeylA2 K` as a polynomial in `K[x, q]`. -/
def slotPolyXQ {K : Type*} [CommRing K] (c d : ℕ) (A : WeylA2 K) : MvPolynomial (Fin 2) K :=
  A.toFinsupp.sum fun m r =>
    if m.cp = c ∧ m.dz = d then
      MvPolynomial.monomial (Finsupp.single 0 m.ax + Finsupp.single 1 m.bq) r
    else 0

/-- Formal partial derivative on `MvPolynomial (Fin 2) K` (`0 = x`, `1 = q`) over any `CommRing K`.
-/
def mvDeriv2 {K : Type*} [CommRing K] (i : Fin 2) (P : MvPolynomial (Fin 2) K) :
    MvPolynomial (Fin 2) K :=
  P.coeff.sum fun m c =>
    if m i = 0 then 0 else MvPolynomial.monomial (m - Finsupp.single i 1) ((m i : K) * c)

lemma mvDeriv2_zero {K : Type*} [CommRing K] (i : Fin 2) :
    mvDeriv2 i (0 : MvPolynomial (Fin 2) K) = 0 := by simp [mvDeriv2, AddMonoidAlgebra.coeff_zero]

lemma mvDeriv2_monomial {K : Type*} [CommRing K] (i : Fin 2) (m : Fin 2 →₀ ℕ) (c : K) :
    mvDeriv2 i (MvPolynomial.monomial m c) =
    if m i = 0 then 0 else MvPolynomial.monomial (m - Finsupp.single i 1) ((m i : K) * c) := by
  unfold mvDeriv2
  rw [MvPolynomial.sum_monomial_eq (by simp)]

lemma mvDeriv2_add {K : Type*} [CommRing K] (i : Fin 2) (P Q : MvPolynomial (Fin 2) K) :
    mvDeriv2 i (P + Q) = mvDeriv2 i P + mvDeriv2 i Q := by
  unfold mvDeriv2
  rw [AddMonoidAlgebra.coeff_add]
  refine Finsupp.sum_add_index' (fun _ => by simp) (fun m a b => ?_)
  split_ifs <;> simp [mul_add, map_add]

lemma mvDeriv2_sum {K : Type*} [CommRing K] {ι : Type*} (i : Fin 2) (s : Finset ι)
    (f : ι → MvPolynomial (Fin 2) K) :
    mvDeriv2 i (∑ j ∈ s, f j) = ∑ j ∈ s, mvDeriv2 i (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvDeriv2_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, mvDeriv2_add, ih]

lemma mvDeriv2_C {K : Type*} [CommRing K] (i : Fin 2) (c : K) :
    mvDeriv2 i (MvPolynomial.C c) = 0 := by
  change mvDeriv2 i (MvPolynomial.monomial 0 c) = 0
  rw [mvDeriv2_monomial]; simp

lemma mvDeriv2_X {K : Type*} [CommRing K] (i j : Fin 2) :
    mvDeriv2 i (MvPolynomial.X j : MvPolynomial (Fin 2) K) = if i = j then 1 else 0 := by
  change mvDeriv2 i (MvPolynomial.monomial (Finsupp.single j 1) (1 : K)) = _
  rw [mvDeriv2_monomial]
  by_cases hij : i = j
  · subst hij; simp
  · have : (Finsupp.single j (1 : ℕ)) i = 0 := by simp [Ne.symm hij]
    simp [this, hij]

lemma mvDeriv2_mul {K : Type*} [CommRing K] (i : Fin 2) (P Q : MvPolynomial (Fin 2) K) :
    mvDeriv2 i (P * Q) = mvDeriv2 i P * Q + P * mvDeriv2 i Q := by
  have hmon : ∀ (m₁ m₂ : Fin 2 →₀ ℕ) (c₁ c₂ : K),
      mvDeriv2 i (MvPolynomial.monomial m₁ c₁ * MvPolynomial.monomial m₂ c₂) =
      mvDeriv2 i (MvPolynomial.monomial m₁ c₁) * MvPolynomial.monomial m₂ c₂ +
      MvPolynomial.monomial m₁ c₁ * mvDeriv2 i (MvPolynomial.monomial m₂ c₂) :=
          fun m₁ m₂ c₁ c₂ => by
    rw [MvPolynomial.monomial_mul_monomial, mvDeriv2_monomial, mvDeriv2_monomial, mvDeriv2_monomial]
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
  rw [Finset.sum_mul, mvDeriv2_sum, mvDeriv2_sum, mvDeriv2_sum, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  rw [Finset.mul_sum, mvDeriv2_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m₂ _ => hmon m₁ m₂ _ _

/-- Embed `K[x, q]` into `WeylA2 K` (`(a, b) ↦ x^a q^b`) over any commutative ring `K`. -/
def mvXQToWeyl {K : Type*} [CommRing K] : MvPolynomial (Fin 2) K →+* WeylA2 K where
  toFun P := P.coeff.sum fun m c => WeylA2Param.single ⟨m 0, m 1, 0, 0⟩ c
  map_zero' := by simp [AddMonoidAlgebra.coeff_zero]
  map_one' := by
    have : (1 : MvPolynomial (Fin 2) K) = MvPolynomial.monomial 0 1 := rfl
    rw [this, MvPolynomial.sum_monomial_eq (by simp)]
    rfl
  map_add' P Q := by
    rw [AddMonoidAlgebra.coeff_add]
    refine Finsupp.sum_add_index' (fun _ => WeylA2Param.single_zero _)
      (fun m a b => WeylA2Param.single_add _ a b)
  map_mul' P Q := by
    have hmon : ∀ (m₁ m₂ : Fin 2 →₀ ℕ) (c₁ c₂ : K),
        (MvPolynomial.monomial m₁ c₁ * MvPolynomial.monomial m₂ c₂).coeff.sum
          (fun m c => WeylA2Param.single (ħ := (1 : K)) ⟨m 0, m 1, 0, 0⟩ c) =
        WeylA2Param.single ⟨m₁ 0, m₁ 1, 0, 0⟩ c₁ * WeylA2Param.single ⟨m₂ 0, m₂ 1, 0, 0⟩ c₂ := by
      intro m₁ m₂ c₁ c₂
      rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.sum_monomial_eq (by simp)]
      apply WeylA2Param.embedInvX_injective
      rw [map_mul, WeylA2Param.embedInvX_single, WeylA2Param.embedInvX_single,
          WeylA2Param.embedInvX_single, WeylA2InvXParam.single_mul_single]
      unfold WeylA2InvXParam.mulMonom WeylA2InvXParam.pbwCoeff Monom4.shift PolyMonom4.toMonom4
      simp [WeylA2InvXParam.smul_single]
    have hsum : ∀ {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) K),
        (∑ i ∈ s, f i).coeff.sum (fun m c => WeylA2Param.single (ħ := (1 : K)) ⟨m 0, m 1, 0, 0⟩ c) =
        ∑ i ∈ s, (f i).coeff.sum (fun m c => WeylA2Param.single (ħ :=
            (1 : K)) ⟨m 0, m 1, 0, 0⟩ c) := by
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

private lemma mvXQToWeyl_C {K : Type*} [CommRing K] (c : K) :
    mvXQToWeyl (MvPolynomial.C c) = algebraMap K (WeylA2 K) c := by
  have : (MvPolynomial.C c : MvPolynomial (Fin 2) K) = MvPolynomial.monomial 0 c := rfl
  change (MvPolynomial.monomial 0 c).coeff.sum (fun m r => WeylA2Param.single ⟨m 0, m 1, 0,
      0⟩ r) = _
  rw [MvPolynomial.sum_monomial_eq (by simp)]; rfl

private lemma mvXQToWeyl_X0 {K : Type*} [CommRing K] :
    mvXQToWeyl (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) = WeylA2Param.X := by
  have : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) =
      MvPolynomial.monomial (Finsupp.single 0 1) 1 := rfl
  change (MvPolynomial.monomial (Finsupp.single 0 1) 1).coeff.sum
    (fun m r => WeylA2Param.single ⟨m 0, m 1, 0, 0⟩ r) = _
  rw [MvPolynomial.sum_monomial_eq (by simp)]
  simp [WeylA2Param.X]

private lemma mvXQToWeyl_X1 {K : Type*} [CommRing K] :
    mvXQToWeyl (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) = WeylA2Param.Q := by
  have : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) =
      MvPolynomial.monomial (Finsupp.single 1 1) 1 := rfl
  change (MvPolynomial.monomial (Finsupp.single 1 1) 1).coeff.sum
    (fun m r => WeylA2Param.single ⟨m 0, m 1, 0, 0⟩ r) = _
  rw [MvPolynomial.sum_monomial_eq (by simp)]
  simp [WeylA2Param.Q]

private lemma P_mul_mvXQToWeyl {K : Type*} [CommRing K] (f : MvPolynomial (Fin 2) K) :
    (WeylA2Param.P : WeylA2 K) * mvXQToWeyl f =
    mvXQToWeyl f * WeylA2Param.P + mvXQToWeyl (mvDeriv2 0 f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [mvXQToWeyl_C, mvDeriv2_C, map_zero, add_zero]
    exact (Algebra.commutes a _).symm
  | add p q ihp ihq =>
    simp only [map_add, mul_add, add_mul, ihp, ihq, mvDeriv2_add]; abel
  | mul_X p i ihp =>
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · have hPX : (WeylA2Param.P : WeylA2 K) * WeylA2Param.X =
        WeylA2Param.X * WeylA2Param.P + 1 := by
        simpa using sub_eq_iff_eq_add'.mp (WeylA2Param.bracket_P_X (R := K) (ħ := (1 : K)))
      rw [map_mul, ← mul_assoc, ihp, add_mul, mul_assoc, mvXQToWeyl_X0, hPX, mul_add, mul_one,
          mvDeriv2_mul, mvDeriv2_X, ite_eq_left rfl, mul_one, map_add, map_mul, mvXQToWeyl_X0,
          ← mul_assoc]
      abel
    · rw [map_mul, ← mul_assoc, ihp, add_mul, mul_assoc, mvXQToWeyl_X1, WeylA2Param.comm_P_Q,
          mvDeriv2_mul, mvDeriv2_X, ite_eq_right (by decide : (0 : Fin 2) ≠ 1), mul_zero, add_zero,
          map_mul, mvXQToWeyl_X1, ← mul_assoc]

private lemma Z_mul_mvXQToWeyl {K : Type*} [CommRing K] (f : MvPolynomial (Fin 2) K) :
    (WeylA2Param.Z : WeylA2 K) * mvXQToWeyl f =
    mvXQToWeyl f * WeylA2Param.Z + mvXQToWeyl (mvDeriv2 1 f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [mvXQToWeyl_C, mvDeriv2_C, map_zero, add_zero]
    exact (Algebra.commutes a _).symm
  | add p q ihp ihq =>
    simp only [map_add, mul_add, add_mul, ihp, ihq, mvDeriv2_add]; abel
  | mul_X p i ihp =>
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · rw [map_mul, ← mul_assoc, ihp, add_mul, mul_assoc, mvXQToWeyl_X0, WeylA2Param.comm_Z_X,
          mvDeriv2_mul, mvDeriv2_X, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), mul_zero, add_zero,
          map_mul, mvXQToWeyl_X0, ← mul_assoc]
    · have hZQ : (WeylA2Param.Z : WeylA2 K) * WeylA2Param.Q =
        WeylA2Param.Q * WeylA2Param.Z + 1 := by
        simpa using sub_eq_iff_eq_add'.mp (WeylA2Param.bracket_Z_Q (R := K) (ħ := (1 : K)))
      rw [map_mul, ← mul_assoc, ihp, add_mul, mul_assoc, mvXQToWeyl_X1, hZQ, mul_add, mul_one,
          mvDeriv2_mul, mvDeriv2_X, ite_eq_left rfl, mul_one, map_add, map_mul, mvXQToWeyl_X1,
          ← mul_assoc]
      abel

private lemma slotPolyXQ_eq_self_of_momDegLe_0 {K : Type*} [CommRing K] (A : WeylA2 K)
    (hA : momDegLe 0 A) : A = mvXQToWeyl (slotPolyXQ 0 0 A) := by
  conv_lhs => rw [WeylA2Param.eq_sum_single A]
  unfold slotPolyXQ Finsupp.sum
  rw [map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd0 := hA m hm
  unfold PolyMonom4.momDeg at hd0
  have hcp0 : m.cp = 0 := by omega
  have hdz0 : m.dz = 0 := by omega
  dsimp only
  rw [ite_eq_left ⟨hcp0, hdz0⟩]
  set e : Fin 2 →₀ ℕ := Finsupp.single 0 m.ax + Finsupp.single 1 m.bq
  change _ = (MvPolynomial.monomial e (A.toFinsupp m)).coeff.sum _
  rw [MvPolynomial.sum_monomial_eq (by simp)]
  have hm_eq : (⟨e 0, e 1, 0, 0⟩ : PolyMonom4) = m := by
    ext <;> simp [e, hcp0, hdz0]
  rw [hm_eq]

private lemma eq_affine_of_momDegLe_1 {K : Type*} [CommRing K] (A : WeylA2 K)
    (hA : momDegLe 1 A) :
    A = mvXQToWeyl (slotPolyXQ 1 0 A) * WeylA2Param.P +
        mvXQToWeyl (slotPolyXQ 0 1 A) * WeylA2Param.Z +
        mvXQToWeyl (slotPolyXQ 0 0 A) := by
  have hsingleP : ∀ (a b : ℕ) (r : K),
      mvXQToWeyl (MvPolynomial.monomial (Finsupp.single 0 a +
          Finsupp.single 1 b) r) * WeylA2Param.P =
      WeylA2Param.single ⟨a, b, 1, 0⟩ r := fun a b r => by
    change (MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) r).coeff.sum _ * _ = _
    rw [MvPolynomial.sum_monomial_eq (by simp)]
    apply WeylA2Param.embedInvX_injective
    rw [map_mul, WeylA2Param.embedInvX_single, WeylA2Param.embedInvX_P,
        WeylA2Param.embedInvX_single,
        WeylA2InvXParam.P, WeylA2InvXParam.single_mul_single]
    unfold WeylA2InvXParam.mulMonom
    simp [PolyMonom4.toMonom4, WeylA2InvXParam.pbwCoeff, Monom4.shift, fallingFact,
          WeylA2InvXParam.smul_single]
  have hsingleZ : ∀ (a b : ℕ) (r : K),
      mvXQToWeyl (MvPolynomial.monomial (Finsupp.single 0 a +
          Finsupp.single 1 b) r) * WeylA2Param.Z =
      WeylA2Param.single ⟨a, b, 0, 1⟩ r := fun a b r => by
    change (MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) r).coeff.sum _ * _ = _
    rw [MvPolynomial.sum_monomial_eq (by simp)]
    apply WeylA2Param.embedInvX_injective
    rw [map_mul, WeylA2Param.embedInvX_single, WeylA2Param.embedInvX_Z,
        WeylA2Param.embedInvX_single,
        WeylA2InvXParam.Z, WeylA2InvXParam.single_mul_single]
    unfold WeylA2InvXParam.mulMonom
    simp [PolyMonom4.toMonom4, WeylA2InvXParam.pbwCoeff, Monom4.shift, fallingFact,
          WeylA2InvXParam.smul_single]
  have hsingle0 : ∀ (a b : ℕ) (r : K),
      mvXQToWeyl (MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) r) =
      WeylA2Param.single ⟨a, b, 0, 0⟩ r := fun a b r => by
    change (MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) r).coeff.sum _ = _
    rw [MvPolynomial.sum_monomial_eq (by simp)]
    simp
  conv_lhs => rw [WeylA2Param.eq_sum_single A]
  unfold slotPolyXQ Finsupp.sum
  simp only [map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd1 := hA m hm
  rcases m with ⟨a, b, c, d⟩
  dsimp only [PolyMonom4.momDeg] at hd1
  have hcases : (c = 1 ∧ d = 0) ∨ (c = 0 ∧ d = 1) ∨ (c = 0 ∧ d = 0) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [hsingleP]
  · simp [hsingleZ]
  · simp [hsingle0]

private lemma mvXQToWeyl_injective {K : Type*} [CommRing K] :
    Function.Injective (mvXQToWeyl (K := K)) := by
  intro f g hfg
  ext u
  have hc : (mvXQToWeyl f).coeff ⟨u 0, u 1, 0, 0⟩ = (mvXQToWeyl g).coeff ⟨u 0, u 1, 0, 0⟩ :=
    congrArg (fun A : WeylA2 K => A.coeff ⟨u 0, u 1, 0, 0⟩) hfg
  have hval : ∀ P : MvPolynomial (Fin 2) K,
      (mvXQToWeyl P).coeff ⟨u 0, u 1, 0, 0⟩ = P.coeff u := fun P => by
    conv_lhs => rw [MvPolynomial.as_sum P]
    rw [map_sum, WeylA2Param.coeff_sum]
    have hsingle : ∀ v ∈ P.support,
        (mvXQToWeyl (MvPolynomial.monomial v (P.coeff v))).coeff ⟨u 0, u 1, 0, 0⟩ =
        if (⟨v 0, v 1, 0, 0⟩ : PolyMonom4) = ⟨u 0, u 1, 0, 0⟩ then P.coeff v else 0 := fun v _ => by
      change ((MvPolynomial.monomial v (P.coeff v)).coeff.sum fun w r => WeylA2Param.single ⟨w 0,
          w 1, 0, 0⟩ r).coeff _ = _
      rw [MvPolynomial.sum_monomial_eq (by simp), WeylA2Param.coeff_single]
    rw [Finset.sum_congr rfl hsingle]
    by_cases hu : u ∈ P.support
    · rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hne; rw [ite_eq_right]
        intro heq; apply hne; simp only [PolyMonom4.mk.injEq] at heq
        ext i; fin_cases i <;> simp [heq.1, heq.2.1]
      · intro h; exact absurd hu h
    · rw [MvPolynomial.notMem_support_iff.mp hu]
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [ite_eq_right]
      intro heq; apply hu
      have hvu : v = u := by
        simp only [PolyMonom4.mk.injEq] at heq
        ext i; fin_cases i <;> simp [heq.1, heq.2.1]
      rwa [← hvu]
  rwa [hval, hval] at hc

private lemma bracket_affine_base {K : Type*} [CommRing K]
    (a b c f : MvPolynomial (Fin 2) K) :
    (mvXQToWeyl a * WeylA2Param.P + mvXQToWeyl b * WeylA2Param.Z + mvXQToWeyl c) * mvXQToWeyl f -
    mvXQToWeyl f * (mvXQToWeyl a * WeylA2Param.P + mvXQToWeyl b * WeylA2Param.Z + mvXQToWeyl c) =
    mvXQToWeyl (a * mvDeriv2 0 f + b * mvDeriv2 1 f) := by
  have hP := P_mul_mvXQToWeyl f
  have hZ := Z_mul_mvXQToWeyl f
  have hcomm : ∀ u v : MvPolynomial (Fin 2) K, mvXQToWeyl u * mvXQToWeyl v =
      mvXQToWeyl v * mvXQToWeyl u :=
    fun u v => by rw [← map_mul, ← map_mul, mul_comm]
  calc (mvXQToWeyl a * WeylA2Param.P + mvXQToWeyl b * WeylA2Param.Z + mvXQToWeyl c) * mvXQToWeyl f -
        mvXQToWeyl f * (mvXQToWeyl a * WeylA2Param.P + mvXQToWeyl b * WeylA2Param.Z + mvXQToWeyl c)
      = (mvXQToWeyl a * (WeylA2Param.P * mvXQToWeyl f) +
          mvXQToWeyl b * (WeylA2Param.Z * mvXQToWeyl f) +
          mvXQToWeyl c * mvXQToWeyl f) -
        ((mvXQToWeyl f * mvXQToWeyl a) * WeylA2Param.P +
            (mvXQToWeyl f * mvXQToWeyl b) * WeylA2Param.Z +
          mvXQToWeyl f * mvXQToWeyl c) := by simp only [add_mul, mul_add, mul_assoc]
    _ = mvXQToWeyl a * mvXQToWeyl (mvDeriv2 0 f) + mvXQToWeyl b * mvXQToWeyl (mvDeriv2 1 f) := by
        rw [hP, hZ, hcomm f a, hcomm f b, hcomm f c]
        simp only [mul_add, mul_assoc]
        set t1 := mvXQToWeyl a * (mvXQToWeyl f * WeylA2Param.P)
        set t2 := mvXQToWeyl a * mvXQToWeyl (mvDeriv2 0 f)
        set t3 := mvXQToWeyl b * (mvXQToWeyl f * WeylA2Param.Z)
        set t4 := mvXQToWeyl b * mvXQToWeyl (mvDeriv2 1 f)
        set t5 := mvXQToWeyl c * mvXQToWeyl f
        abel
    _ = mvXQToWeyl (a * mvDeriv2 0 f + b * mvDeriv2 1 f) := by simp only [map_add, map_mul]

/-- **Momentum-Degree Minimality Theorem (`deg_{p,z} ≤ 1` Reduces to `JC₂(K)`):**
    If `φ : WeylA2 K →ₐ[K] WeylA2 K` has `deg_{p,z}(φ X) = deg_{p,z}(φ Q) = 0` and
    `deg_{p,z}(φ P), deg_{p,z}(φ Z) ≤ 1`, then its base coordinate map `(f, g) ∈ K[x, q]²`
    is a 2D Keller map: its Jacobian determinant `∂_x f ∂_q g -
        ∂_q f ∂_x g` is a **unit** in `K[x, q]`!
    Hence no `(0, 0, 1, 1)` counterexample can exist without first disproving `JC₂(K)` — whereas our
    `dc2CounterexampleEnd K` attains the sharp minimal nonlinear momentum degree `(2, 2, 2, 2)`. -/
theorem linear_momentum_reduces_to_JC2 {K : Type*} [Field K]
    (φ : WeylA2 K →ₐ[K] WeylA2 K)
    (hX : momDegLe 0 (φ WeylA2Param.X))
    (hQ : momDegLe 0 (φ WeylA2Param.Q))
    (hP : momDegLe 1 (φ WeylA2Param.P))
    (hZ : momDegLe 1 (φ WeylA2Param.Z)) :
    let f := slotPolyXQ 0 0 (φ WeylA2Param.X)
    let g := slotPolyXQ 0 0 (φ WeylA2Param.Q)
    IsUnit (mvDeriv2 0 f * mvDeriv2 1 g - mvDeriv2 1 f * mvDeriv2 0 g) := by
  dsimp only
  set f := slotPolyXQ 0 0 (φ WeylA2Param.X)
  set g := slotPolyXQ 0 0 (φ WeylA2Param.Q)
  set aP := slotPolyXQ 1 0 (φ WeylA2Param.P)
  set bP := slotPolyXQ 0 1 (φ WeylA2Param.P)
  set cP := slotPolyXQ 0 0 (φ WeylA2Param.P)
  set aZ := slotPolyXQ 1 0 (φ WeylA2Param.Z)
  set bZ := slotPolyXQ 0 1 (φ WeylA2Param.Z)
  set cZ := slotPolyXQ 0 0 (φ WeylA2Param.Z)
  have hfX : φ WeylA2Param.X = mvXQToWeyl f := slotPolyXQ_eq_self_of_momDegLe_0 _ hX
  have hgQ : φ WeylA2Param.Q = mvXQToWeyl g := slotPolyXQ_eq_self_of_momDegLe_0 _ hQ
  have hPeq : φ WeylA2Param.P =
      mvXQToWeyl aP * WeylA2Param.P + mvXQToWeyl bP * WeylA2Param.Z + mvXQToWeyl cP :=
    eq_affine_of_momDegLe_1 _ hP
  have hZeq : φ WeylA2Param.Z =
      mvXQToWeyl aZ * WeylA2Param.P + mvXQToWeyl bZ * WeylA2Param.Z + mvXQToWeyl cZ :=
    eq_affine_of_momDegLe_1 _ hZ
  have hPX : aP * mvDeriv2 0 f + bP * mvDeriv2 1 f = 1 := by
    apply mvXQToWeyl_injective
    rw [← bracket_affine_base aP bP cP f, ← hPeq, ← hfX, ← map_mul, ← map_mul, ← map_sub,
        WeylA2Param.bracket_P_X, map_one, map_one, map_one]
  have hPQ : aP * mvDeriv2 0 g + bP * mvDeriv2 1 g = 0 := by
    apply mvXQToWeyl_injective
    rw [← bracket_affine_base aP bP cP g, ← hPeq, ← hgQ, ← map_mul, ← map_mul, ← map_sub,
        WeylA2Param.comm_P_Q, sub_self, map_zero, map_zero]
  have hZX : aZ * mvDeriv2 0 f + bZ * mvDeriv2 1 f = 0 := by
    apply mvXQToWeyl_injective
    rw [← bracket_affine_base aZ bZ cZ f, ← hZeq, ← hfX, ← map_mul, ← map_mul, ← map_sub,
        WeylA2Param.comm_Z_X, sub_self, map_zero, map_zero]
  have hZQ : aZ * mvDeriv2 0 g + bZ * mvDeriv2 1 g = 1 := by
    apply mvXQToWeyl_injective
    rw [← bracket_affine_base aZ bZ cZ g, ← hZeq, ← hgQ, ← map_mul, ← map_mul, ← map_sub,
        WeylA2Param.bracket_Z_Q, map_one, map_one, map_one]
  refine IsUnit.of_mul_eq_one (aP * bZ - bP * aZ) ?_
  calc (mvDeriv2 0 f * mvDeriv2 1 g - mvDeriv2 1 f * mvDeriv2 0 g) * (aP * bZ - bP * aZ)
      = (aP * mvDeriv2 0 f + bP * mvDeriv2 1 f) * (aZ * mvDeriv2 0 g + bZ * mvDeriv2 1 g) -
        (aP * mvDeriv2 0 g + bP * mvDeriv2 1 g) * (aZ * mvDeriv2 0 f + bZ * mvDeriv2 1 f) := by ring
    _ = 1 := by rw [hPX, hZQ, hPQ, hZX]; ring

end

end MomentumDegreeMinimality

end DC2Minimal.PBW

end

end Papers.dc2_minimal_quadratic
