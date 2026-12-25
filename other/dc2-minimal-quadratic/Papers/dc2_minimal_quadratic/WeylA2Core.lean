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

public import Papers.dc2_minimal_quadratic.WeylInvXUniv

/-!
# Canonical Polynomial Second Weyl Algebra (`WeylA2Param`)

Section 3 of `CanonicalWeylA2`: PBW ring structure, universal lift, simplicity, and injectivity
for `A_2(R; hbar)`.
-/

namespace Papers.dc2_minimal_quadratic

@[expose] public section

namespace DC2Minimal.PBW

/-! ### Section 3: Canonical Polynomial Second Weyl Algebra `WeylA2 K` and `WeylA2Formal K` -/

/-- PBW basis monomial `x^a q^b p^c z^d` in the polynomial second Weyl algebra `A₂(R; ħ)`
    with strictly nonnegative exponents `a, b, c, d ∈ ℕ`. -/
@[ext]
structure PolyMonom4 where
  /-- Definition `ax` in the DC₂ minimal-quadratic construction. -/
  ax : ℕ
  /-- Definition `bq` in the DC₂ minimal-quadratic construction. -/
  bq : ℕ
  /-- Definition `cp` in the DC₂ minimal-quadratic construction. -/
  cp : ℕ
  /-- Definition `dz` in the DC₂ minimal-quadratic construction. -/
  dz : ℕ
  deriving DecidableEq, Repr

namespace PolyMonom4

/-- Definition `one` in the DC₂ minimal-quadratic construction. -/
def one : PolyMonom4 := ⟨0, 0, 0, 0⟩

/-- Definition `toMonom4` in the DC₂ minimal-quadratic construction. -/
def toMonom4 (m : PolyMonom4) : Monom4 := ⟨(m.ax : ℤ), m.bq, m.cp, m.dz⟩

lemma toMonom4_injective : Function.Injective toMonom4 := by
  intro m₁ m₂ h
  simp only [toMonom4, Monom4.mk.injEq, Int.ofNat_inj] at h
  exact PolyMonom4.ext h.1 h.2.1 h.2.2.1 h.2.2.2

/-- Definition `shift` in the DC₂ minimal-quadratic construction. -/
def shift (m₁ m₂ : PolyMonom4) (k l : ℕ) : PolyMonom4 :=
  { ax := m₁.ax + (m₂.ax - k)
    bq := m₁.bq + (m₂.bq - l)
    cp := m₁.cp - k + m₂.cp
    dz := m₁.dz - l + m₂.dz }

/-- Definition `momDeg` in the DC₂ minimal-quadratic construction. -/
def momDeg (m : PolyMonom4) : ℕ := m.cp + m.dz
/-- Definition `totalDeg` in the DC₂ minimal-quadratic construction. -/
def totalDeg (m : PolyMonom4) : ℕ := m.ax + m.bq + m.cp + m.dz

end PolyMonom4

/-- Parameterized polynomial second Weyl algebra `A₂(R; ħ)` with PBW basis `PolyMonom4` (`ℕ⁴`). -/
structure WeylA2Param (R : Type*) [CommRing R] (ħ : R) where
  /-- Definition `toFinsupp` in the DC₂ minimal-quadratic construction. -/
  toFinsupp : PolyMonom4 →₀ R

/-- The **canonical** polynomial second Weyl algebra `A₂(K)` over a commutative ring `K`
    with PBW basis `{x^a q^b p^c z^d : a, b, c, d ∈ ℕ}` and `[P, X] = 1`, `[Z, Q] = 1`. -/
abbrev WeylA2 (K : Type*) [CommRing K] := WeylA2Param K (1 : K)

/-- The formal-`ħ` polynomial deformation `A₂(K[ħ])` with `[P, X] = ħ`, `[Z, Q] = ħ`. -/
abbrev WeylA2Formal (K : Type*) [CommRing K] :=
  WeylA2Param (Polynomial K) (Polynomial.X : Polynomial K)

/-- The canonical single-variable Ore localization `A₂(K)[x⁻¹]` at `ħ = 1`. -/
abbrev WeylA2InvX (K : Type*) [CommRing K] := WeylA2InvXParam K (1 : K)

namespace WeylA2Param

noncomputable section

section RingStructure

variable {R : Type*} [CommRing R] {ħ : R}

@[ext]
theorem ext {A B : WeylA2Param R ħ} (h : ∀ m, A.toFinsupp m = B.toFinsupp m) : A = B := by
  cases A; cases B; congr 1; ext m; exact h m

/-- Definition `coeff` in the DC₂ minimal-quadratic construction. -/
def coeff (A : WeylA2Param R ħ) (m : PolyMonom4) : R := A.toFinsupp m

/-- Definition `single` in the DC₂ minimal-quadratic construction. -/
def single (m : PolyMonom4) (r : R) : WeylA2Param R ħ := ⟨Finsupp.single m r⟩

@[simp] lemma toFinsupp_single (m : PolyMonom4) (r : R) :
    (single (ħ := ħ) m r).toFinsupp = Finsupp.single m r := rfl

@[simp] lemma coeff_single (m m' : PolyMonom4) (r : R) :
    (single (ħ := ħ) m r).coeff m' = if m = m' then r else 0 := by
  unfold coeff single; simp [Finsupp.single_apply, eq_comm]

lemma coeff_single_self (m : PolyMonom4) (r : R) :
    (single (ħ := ħ) m r).coeff m = r := by simp [coeff_single]

instance : Zero (WeylA2Param R ħ) := ⟨⟨0⟩⟩
instance : Add (WeylA2Param R ħ) := ⟨fun A B => ⟨A.toFinsupp + B.toFinsupp⟩⟩
instance : Neg (WeylA2Param R ħ) := ⟨fun A => ⟨-A.toFinsupp⟩⟩
instance : Sub (WeylA2Param R ħ) := ⟨fun A B => ⟨A.toFinsupp - B.toFinsupp⟩⟩

instance : AddCommGroup (WeylA2Param R ħ) where
  add := (· + ·)
  zero := 0
  neg := Neg.neg
  sub := (· - ·)
  add_assoc a b c := by ext m; exact add_assoc _ _ _
  zero_add a := by ext m; exact zero_add _
  add_zero a := by ext m; exact add_zero _
  neg_add_cancel a := by ext m; exact neg_add_cancel _
  add_comm a b := by ext m; exact add_comm _ _
  sub_eq_add_neg a b := by ext m; exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module R (WeylA2Param R ħ) where
  smul r A := ⟨r • A.toFinsupp⟩
  one_smul a := by ext m; change ((1 : R) • a.toFinsupp) m = a.toFinsupp m; simp
  mul_smul r s a := by
    ext m; change ((r * s) • a.toFinsupp) m = (r • (s • a.toFinsupp)) m; simp [mul_smul]
  smul_zero r := by ext m; change (r • (0 : PolyMonom4 →₀ R)) m = (0 : PolyMonom4 →₀ R) m; simp
  smul_add r a b := by
    ext m; change (r • (a.toFinsupp + b.toFinsupp)) m = (r • a.toFinsupp + r • b.toFinsupp) m
    simp [smul_add]
  add_smul r s a := by
    ext m; change ((r + s) • a.toFinsupp) m = (r • a.toFinsupp + s • a.toFinsupp) m
    simp [add_smul]
  zero_smul a := by ext m; change ((0 : R) • a.toFinsupp) m = (0 : PolyMonom4 →₀ R) m; simp

@[simp] lemma toFinsupp_zero : (0 : WeylA2Param R ħ).toFinsupp = 0 := rfl
@[simp] lemma toFinsupp_add (A B : WeylA2Param R ħ) :
    (A + B).toFinsupp = A.toFinsupp + B.toFinsupp := rfl
@[simp] lemma toFinsupp_neg (A : WeylA2Param R ħ) : (-A).toFinsupp = -A.toFinsupp := rfl
@[simp] lemma toFinsupp_sub (A B : WeylA2Param R ħ) :
    (A - B).toFinsupp = A.toFinsupp - B.toFinsupp := rfl
@[simp] lemma toFinsupp_smul (r : R) (A : WeylA2Param R ħ) :
    (r • A).toFinsupp = r • A.toFinsupp := rfl

@[simp] lemma toFinsupp_sum {ι : Type*} (s : Finset ι) (f : ι → WeylA2Param R ħ) :
    (∑ i ∈ s, f i).toFinsupp = ∑ i ∈ s, (f i).toFinsupp := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp] lemma coeff_zero (m : PolyMonom4) : (0 : WeylA2Param R ħ).coeff m = 0 := rfl
@[simp] lemma coeff_add (A B : WeylA2Param R ħ) (m : PolyMonom4) :
    (A + B).coeff m = A.coeff m + B.coeff m := rfl
@[simp] lemma coeff_sub (A B : WeylA2Param R ħ) (m : PolyMonom4) :
    (A - B).coeff m = A.coeff m - B.coeff m := rfl
@[simp] lemma coeff_smul (r : R) (A : WeylA2Param R ħ) (m : PolyMonom4) :
    (r • A).coeff m = r * A.coeff m := by unfold coeff; simp
@[simp] lemma coeff_sum {ι : Type*} (s : Finset ι) (f : ι → WeylA2Param R ħ) (m : PolyMonom4) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  unfold coeff; rw [toFinsupp_sum, sum_apply]

@[simp] lemma single_zero (m : PolyMonom4) : single (ħ := ħ) m (0 : R) = 0 := by
  ext m'; simp [single]

lemma single_add (m : PolyMonom4) (r s : R) :
    single (ħ := ħ) m (r + s) = single m r + single m s := by
  ext m'; simp [single, Finsupp.single_add]

lemma smul_single (r s : R) (m : PolyMonom4) :
    r • single (ħ := ħ) m s = single m (r * s) := by
  ext m'; simp [single, Finsupp.smul_single]

lemma eq_sum_single (A : WeylA2Param R ħ) :
    A = A.toFinsupp.sum fun m r => single m r := by
  ext m
  unfold Finsupp.sum
  rw [toFinsupp_sum, sum_apply]
  change A.toFinsupp m = ∑ x ∈ A.toFinsupp.support, (Finsupp.single x (A.toFinsupp x)) m
  rw [← sum_apply]
  exact congrArg (fun f => f m) (Finsupp.sum_single A.toFinsupp).symm

/-- Definition `pbwCoeff` in the DC₂ minimal-quadratic construction. -/
def pbwCoeff (m₁ m₂ : PolyMonom4) (k l : ℕ) : ℤ :=
  (Nat.choose m₁.cp k : ℤ) * fallingFact (m₂.ax : ℤ) k *
  ((Nat.choose m₁.dz l : ℤ) * fallingFact (m₂.bq : ℤ) l)

/-- Definition `mulMonom` in the DC₂ minimal-quadratic construction. -/
def mulMonom (ħ : R) (m₁ m₂ : PolyMonom4) : WeylA2Param R ħ :=
  ∑ k ∈ Finset.range (m₁.cp + 1), ∑ l ∈ Finset.range (m₁.dz + 1),
    single (PolyMonom4.shift m₁ m₂ k l) ((pbwCoeff m₁ m₂ k l : R) * ħ ^ (k + l))

/-- Definition `weylMul` in the DC₂ minimal-quadratic construction. -/
def weylMul (A B : WeylA2Param R ħ) : WeylA2Param R ħ :=
  A.toFinsupp.sum fun m₁ r₁ => B.toFinsupp.sum fun m₂ r₂ => (r₁ * r₂) • mulMonom ħ m₁ m₂

/-- Definition `weylOne` in the DC₂ minimal-quadratic construction. -/
def weylOne (ħ : R) : WeylA2Param R ħ := single PolyMonom4.one 1

/-- Canonical embedding `A₂(R; ħ) ↪ A₂(R; ħ)[x⁻¹]`. -/
def embedInvXFun (A : WeylA2Param R ħ) : WeylA2InvXParam R ħ :=
  ⟨A.toFinsupp.mapDomain PolyMonom4.toMonom4⟩

lemma embedInvXFun_injective : Function.Injective (embedInvXFun (R := R) (ħ := ħ)) := by
  intro A B h
  have h1 : A.toFinsupp.mapDomain PolyMonom4.toMonom4 = B.toFinsupp.mapDomain PolyMonom4.toMonom4 :=
    congrArg WeylA2InvXParam.toFinsupp h
  have h2 := Finsupp.mapDomain_injective PolyMonom4.toMonom4_injective h1
  ext m; exact congrArg (fun f => f m) h2

@[simp] lemma embedInvXFun_single (m : PolyMonom4) (r : R) :
    embedInvXFun (single (ħ := ħ) m r) = WeylA2InvXParam.single m.toMonom4 r := by
  ext u; simp [embedInvXFun, single, WeylA2InvXParam.single, Finsupp.mapDomain_single]

lemma embedInvXFun_zero : embedInvXFun (0 : WeylA2Param R ħ) = 0 := by
  ext u; simp [embedInvXFun]

lemma embedInvXFun_add (A B : WeylA2Param R ħ) :
    embedInvXFun (A + B) = embedInvXFun A + embedInvXFun B := by
  ext u; simp [embedInvXFun, Finsupp.mapDomain_add]

lemma embedInvXFun_smul (r : R) (A : WeylA2Param R ħ) :
    embedInvXFun (r • A) = r • embedInvXFun A := by
  ext u; simp [embedInvXFun, Finsupp.mapDomain_smul]

lemma embedInvXFun_sum {ι : Type*} (s : Finset ι) (g : ι → WeylA2Param R ħ) :
    embedInvXFun (∑ i ∈ s, g i) = ∑ i ∈ s, embedInvXFun (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [embedInvXFun_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, embedInvXFun_add, ih]

lemma embedInvXFun_mulMonom (m₁ m₂ : PolyMonom4) :
    embedInvXFun (mulMonom ħ m₁ m₂) =
    WeylA2InvXParam.mulMonom ħ m₁.toMonom4 m₂.toMonom4 := by
  unfold mulMonom WeylA2InvXParam.mulMonom
  rw [embedInvXFun_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [embedInvXFun_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [embedInvXFun_single]
  by_cases hak : m₂.ax < k
  · have h0 : fallingFact (m₂.ax : ℤ) k = 0 := fallingFact_nat_eq_zero_of_lt m₂.ax k hak
    simp [pbwCoeff, WeylA2InvXParam.pbwCoeff, PolyMonom4.toMonom4, h0]
  · have hka : k ≤ m₂.ax := Nat.le_of_not_lt hak
    have hshift : (PolyMonom4.shift m₁ m₂ k l).toMonom4 =
        Monom4.shift m₁.toMonom4 m₂.toMonom4 k l := by
      unfold PolyMonom4.shift PolyMonom4.toMonom4 Monom4.shift
      simp only [Monom4.mk.injEq, and_true]
      rw [Nat.cast_add, Nat.cast_sub hka]; ring
    rw [hshift]
    rfl

lemma embedInvXFun_weylMul (A B : WeylA2Param R ħ) :
    embedInvXFun (weylMul A B) = embedInvXFun A * embedInvXFun B := by
  unfold weylMul
  change embedInvXFun (∑ m₁ ∈ A.toFinsupp.support, ∑ m₂ ∈ B.toFinsupp.support,
      (A.toFinsupp m₁ * B.toFinsupp m₂) • mulMonom ħ m₁ m₂) = _
  rw [embedInvXFun_sum]
  conv_rhs => rw [eq_sum_single A, eq_sum_single B]
  unfold Finsupp.sum
  rw [embedInvXFun_sum, embedInvXFun_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  rw [embedInvXFun_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₂ _ => ?_
  rw [embedInvXFun_smul, embedInvXFun_mulMonom, embedInvXFun_single, embedInvXFun_single,
      WeylA2InvXParam.single_mul_single]

instance instRing : Ring (WeylA2Param R ħ) where
  mul := weylMul
  one := weylOne ħ
  mul_assoc a b c := embedInvXFun_injective (by
    change embedInvXFun (weylMul (weylMul a b) c) = embedInvXFun (weylMul a (weylMul b c))
    simp only [embedInvXFun_weylMul, mul_assoc])
  one_mul a := embedInvXFun_injective (by
    change embedInvXFun (weylMul (weylOne ħ) a) = embedInvXFun a
    rw [embedInvXFun_weylMul, weylOne, embedInvXFun_single]; exact one_mul _)
  mul_one a := embedInvXFun_injective (by
    change embedInvXFun (weylMul a (weylOne ħ)) = embedInvXFun a
    rw [embedInvXFun_weylMul, weylOne, embedInvXFun_single]; exact mul_one _)
  left_distrib a b c := embedInvXFun_injective (by
    change embedInvXFun (weylMul a (b + c)) = embedInvXFun (weylMul a b + weylMul a c)
    simp only [embedInvXFun_weylMul, embedInvXFun_add, mul_add])
  right_distrib a b c := embedInvXFun_injective (by
    change embedInvXFun (weylMul (a + b) c) = embedInvXFun (weylMul a c + weylMul b c)
    simp only [embedInvXFun_weylMul, embedInvXFun_add, add_mul])
  zero_mul a := embedInvXFun_injective (by
    change embedInvXFun (weylMul 0 a) = embedInvXFun 0
    simp only [embedInvXFun_weylMul, embedInvXFun_zero, zero_mul])
  mul_zero a := embedInvXFun_injective (by
    change embedInvXFun (weylMul a 0) = embedInvXFun 0
    simp only [embedInvXFun_weylMul, embedInvXFun_zero, mul_zero])

lemma one_def : (1 : WeylA2Param R ħ) = single PolyMonom4.one 1 := rfl
lemma embedInvXFun_mul (A B : WeylA2Param R ħ) :
    embedInvXFun (A * B) = embedInvXFun A * embedInvXFun B := embedInvXFun_weylMul A B

instance instAlgebra : Algebra R (WeylA2Param R ħ) where
  algebraMap :=
    { toFun := fun r => single PolyMonom4.one r
      map_one' := rfl
      map_mul' := fun r s => embedInvXFun_injective (by
        rw [embedInvXFun_mul, embedInvXFun_single, embedInvXFun_single, embedInvXFun_single]
        exact map_mul (algebraMap R (WeylA2InvXParam R ħ)) r s)
      map_zero' := single_zero _
      map_add' := fun r s => single_add _ r s }
  commutes' := fun r A => embedInvXFun_injective (by
    change embedInvXFun (single PolyMonom4.one r * A) = embedInvXFun (A * single PolyMonom4.one r)
    rw [embedInvXFun_mul, embedInvXFun_mul, embedInvXFun_single]
    exact Algebra.commutes r (embedInvXFun A))
  smul_def' := fun r A => embedInvXFun_injective (by
    change embedInvXFun (r • A) = embedInvXFun (single PolyMonom4.one r * A)
    rw [embedInvXFun_smul, embedInvXFun_mul, embedInvXFun_single]
    exact Algebra.smul_def r (embedInvXFun A))

/-- Canonical injective `R`-algebra embedding `A₂(R; ħ) ↪ A₂(R; ħ)[x⁻¹]`. -/
def embedInvX : WeylA2Param R ħ →ₐ[R] WeylA2InvXParam R ħ where
  toFun := embedInvXFun
  map_one' := by
    simp [one_def, WeylA2InvXParam.one_def, PolyMonom4.toMonom4, PolyMonom4.one, Monom4.one]
  map_mul' := embedInvXFun_mul
  map_zero' := embedInvXFun_zero
  map_add' := embedInvXFun_add
  commutes' := fun r => by
    change embedInvXFun (single PolyMonom4.one r) = WeylA2InvXParam.single Monom4.one r
    simp [PolyMonom4.toMonom4, PolyMonom4.one, Monom4.one]

@[simp] lemma embedInvX_single (m : PolyMonom4) (r : R) :
    embedInvX (single (ħ := ħ) m r) = WeylA2InvXParam.single m.toMonom4 r :=
  embedInvXFun_single m r

lemma embedInvX_injective : Function.Injective (embedInvX (R := R) (ħ := ħ)) :=
  embedInvXFun_injective

/-- Functorial base-change `WeylA2Param R ħ₁ →+* WeylA2Param S ħ₂`. -/
def mapBaseHom {S : Type*} [CommRing S] {ħ₁ : R} {ħ₂ : S} (f : R →+* S) (hf : f ħ₁ = ħ₂) :
    WeylA2Param R ħ₁ →+* WeylA2Param S ħ₂ where
  toFun A := ⟨A.toFinsupp.mapRange f f.map_zero⟩
  map_one' := by ext m; simp [one_def, single, Finsupp.mapRange_single]
  map_zero' := by ext m; simp
  map_add' A B := by ext m; simp
  map_mul' A B := by
    apply embedInvX_injective
    have hcomm : ∀ C : WeylA2Param R ħ₁,
        embedInvX ⟨C.toFinsupp.mapRange f f.map_zero⟩ =
        WeylA2InvXParam.mapBaseInvXHom f hf (embedInvX C) := by
      intro C
      conv_lhs => rw [eq_sum_single C]
      conv_rhs => rw [eq_sum_single C]
      unfold Finsupp.sum
      have hmr :
          (∑ m ∈ C.toFinsupp.support, single (ħ := ħ₁) m (C.toFinsupp m)).toFinsupp.mapRange
            f f.map_zero =
          ∑ m ∈ C.toFinsupp.support, (single (ħ := ħ₂) m (f (C.toFinsupp m))).toFinsupp := by
        ext u
        simp only [toFinsupp_sum, Finsupp.mapRange_apply, sum_apply,
                   toFinsupp_single, Finsupp.single_apply]
        rw [map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs <;> simp
      change embedInvXFun ⟨(∑ m ∈ C.toFinsupp.support,
        single (ħ := ħ₁) m (C.toFinsupp m)).toFinsupp.mapRange f f.map_zero⟩ = _
      rw [hmr, ← toFinsupp_sum, embedInvXFun_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      change embedInvXFun (single m (f (C.toFinsupp m))) =
        WeylA2InvXParam.mapBaseInvXHom f hf (embedInvXFun (single m (C.toFinsupp m)))
      simp [WeylA2InvXParam.mapBaseInvXHom_single]
    rw [hcomm, map_mul, map_mul, map_mul, hcomm, hcomm]

@[simp] lemma mapBaseHom_single {S : Type*} [CommRing S] {ħ₁ : R} {ħ₂ : S}
    (f : R →+* S) (hf : f ħ₁ = ħ₂) (m : PolyMonom4) (r : R) :
    mapBaseHom f hf (single m r) = single m (f r) := by
  ext m'; simp [mapBaseHom, single, Finsupp.mapRange_single]

lemma embedInvX_mapBaseHom {S : Type*} [CommRing S] {ħ₁ : R} {ħ₂ : S}
    (f : R →+* S) (hf : f ħ₁ = ħ₂) (A : WeylA2Param R ħ₁) :
    embedInvX (mapBaseHom f hf A) = WeylA2InvXParam.mapBaseInvXHom f hf (embedInvX A) := by
  conv_lhs => rw [eq_sum_single A]
  conv_rhs => rw [eq_sum_single A]
  unfold Finsupp.sum
  rw [map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mapBaseHom_single]
  change embedInvXFun (single m (f (A.toFinsupp m))) =
    WeylA2InvXParam.mapBaseInvXHom f hf (embedInvXFun (single m (A.toFinsupp m)))
  simp

end RingStructure

section GeneratorsAndLift

variable {R : Type*} [CommRing R] {ħ : R}

/-- Definition `X` in the DC₂ minimal-quadratic construction. -/
def X : WeylA2Param R ħ := single ⟨1, 0, 0, 0⟩ 1
/-- Definition `Q` in the DC₂ minimal-quadratic construction. -/
def Q : WeylA2Param R ħ := single ⟨0, 1, 0, 0⟩ 1
/-- Definition `P` in the DC₂ minimal-quadratic construction. -/
def P : WeylA2Param R ħ := single ⟨0, 0, 1, 0⟩ 1
/-- Definition `Z` in the DC₂ minimal-quadratic construction. -/
def Z : WeylA2Param R ħ := single ⟨0, 0, 0, 1⟩ 1

@[simp] lemma embedInvX_X : embedInvX (X : WeylA2Param R ħ) = WeylA2InvXParam.X :=
  embedInvXFun_single _ _
@[simp] lemma embedInvX_Q : embedInvX (Q : WeylA2Param R ħ) = WeylA2InvXParam.Q :=
  embedInvXFun_single _ _
@[simp] lemma embedInvX_P : embedInvX (P : WeylA2Param R ħ) = WeylA2InvXParam.P :=
  embedInvXFun_single _ _
@[simp] lemma embedInvX_Z : embedInvX (Z : WeylA2Param R ħ) = WeylA2InvXParam.Z :=
  embedInvXFun_single _ _

lemma bracket_P_X : (P : WeylA2Param R ħ) * X - X * P = algebraMap R _ ħ :=
  embedInvX_injective (by simp [WeylA2InvXParam.bracket_P_X])
lemma bracket_Z_Q : (Z : WeylA2Param R ħ) * Q - Q * Z = algebraMap R _ ħ :=
  embedInvX_injective (by simp [WeylA2InvXParam.bracket_Z_Q])
lemma comm_X_Q : (X : WeylA2Param R ħ) * Q = Q * X :=
  embedInvX_injective (by simp [WeylA2InvXParam.comm_X_Q])
lemma comm_P_Z : (P : WeylA2Param R ħ) * Z = Z * P :=
  embedInvX_injective (by simp [WeylA2InvXParam.comm_P_Z])
lemma comm_P_Q : (P : WeylA2Param R ħ) * Q = Q * P :=
  embedInvX_injective (by simp [WeylA2InvXParam.comm_P_Q])
lemma comm_Z_X : (Z : WeylA2Param R ħ) * X = X * Z :=
  embedInvX_injective (by simp [WeylA2InvXParam.comm_Z_X])

lemma single_eq_gen_prod (m : PolyMonom4) (r : R) :
    single (ħ := ħ) m r = algebraMap R _ r * X ^ m.ax * Q ^ m.bq * P ^ m.cp * Z ^ m.dz := by
  apply embedInvX_injective
  simp only [map_mul, map_pow, AlgHom.commutes, embedInvX_single, embedInvX_X, embedInvX_Q,
             embedInvX_P, embedInvX_Z]
  exact WeylA2InvXParam.single_eq_gen_prod (ħ := ħ) m.toMonom4 r

/-- Universal property of `WeylA2Param R ħ = A₂(R; ħ)`: any four elements `(X', Q', P', Z')`
    satisfying the six Weyl relations induce a unique `R`-algebra homomorphism. -/
noncomputable def liftWeylA2Param {A : Type*} [Ring A] [Algebra R A]
    (X' Q' P' Z' : A) (hrel : WeylA2InvXParam.WeylRelationsParam ħ X' Q' P' Z') :
    WeylA2Param R ħ →ₐ[R] A := by
  let evalM : PolyMonom4 → A := fun m => X' ^ m.ax * Q' ^ m.bq * P' ^ m.cp * Z' ^ m.dz
  let f : WeylA2Param R ħ → A := fun F =>
    F.toFinsupp.sum fun m r => algebraMap R A r * evalM m
  have hf_zero : f 0 = 0 := by simp [f, Finsupp.sum]
  have hf_add : ∀ F G, f (F + G) = f F + f G := by
    intro F G; simp only [f, toFinsupp_add]
    refine Finsupp.sum_add_index' (fun _ => by simp) (fun m r₁ r₂ => ?_)
    rw [map_add, add_mul]
  have hf_smul : ∀ r F, f (r • F) = algebraMap R A r * f F := by
    intro r F; simp only [f, toFinsupp_smul]
    rw [Finsupp.sum_smul_index' (fun _ => by simp)]
    unfold Finsupp.sum; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only; rw [smul_eq_mul, map_mul, mul_assoc]
  have hf_single : ∀ m r, f (single m r) = algebraMap R A r * evalM m := by
    intro m r; simp [f, Finsupp.sum_single_index]
  have hf_sum : ∀ {ι : Type} (s : Finset ι) (g : ι → WeylA2Param R ħ),
      f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := by
    intro ι s g; classical
    induction s using Finset.induction_on with
    | empty => simp [hf_zero]
    | insert a s ha ih => simp [Finset.sum_insert ha, hf_add, ih]
  have hcomm_pow : ∀ {u v : A} (_ : u * v = v * u) (n : ℕ), u * v ^ n = v ^ n * u := by
    intro u v hc n
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hc, ← mul_assoc]
  have hcomm_pows : ∀ {u v : A} (_ : u * v = v * u) (m n : ℕ), u ^ m * v ^ n = v ^ n * u ^ m := by
    intro u v hc m n
    induction m with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, hcomm_pow hc n, ← mul_assoc, ih, mul_assoc]
  have heval_mul : ∀ m₁ m₂ : PolyMonom4, f (mulMonom ħ m₁ m₂) = evalM m₁ * evalM m₂ := by
    intro m₁ m₂
    have hreord :
        evalM m₁ * evalM m₂ =
        X' ^ m₁.ax * Q' ^ m₁.bq * (P' ^ m₁.cp * X' ^ m₂.ax) *
          (Z' ^ m₁.dz * Q' ^ m₂.bq) * P' ^ m₂.cp * Z' ^ m₂.dz := by
      simp only [evalM]
      have hZX := hcomm_pows hrel.comm_Z_X m₁.dz m₂.ax
      calc X' ^ m₁.ax * Q' ^ m₁.bq * P' ^ m₁.cp * Z' ^ m₁.dz *
            (X' ^ m₂.ax * Q' ^ m₂.bq * P' ^ m₂.cp * Z' ^ m₂.dz)
          = X' ^ m₁.ax * Q' ^ m₁.bq * P' ^ m₁.cp * (Z' ^ m₁.dz * X' ^ m₂.ax) *
            Q' ^ m₂.bq * P' ^ m₂.cp * Z' ^ m₂.dz := by simp only [mul_assoc]
        _ = X' ^ m₁.ax * Q' ^ m₁.bq * P' ^ m₁.cp * (X' ^ m₂.ax * Z' ^ m₁.dz) *
            Q' ^ m₂.bq * P' ^ m₂.cp * Z' ^ m₂.dz := by rw [hZX]
        _ = _ := by simp only [mul_assoc]
    rw [hreord, WeylA2InvXParam.pow_Z_mul_pow_Q hrel.bracket_P_X,
        WeylA2InvXParam.pow_Z_mul_pow_Q hrel.bracket_Z_Q]
    unfold mulMonom
    rw [hf_sum]
    simp_rw [hf_sum, hf_single]
    conv_rhs =>
      rw [Finset.mul_sum (s := Finset.range (m₁.cp + 1)), Finset.sum_mul, Finset.sum_mul,
          Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_rhs =>
      rw [Finset.mul_sum (s := Finset.range (m₁.dz + 1)), Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [evalM, PolyMonom4.shift, pbwCoeff]
    set ck : R := ((Nat.choose m₁.cp k : ℤ) * fallingFact (m₂.ax : ℤ) k : ℤ) * ħ ^ k
    set cl : R := ((Nat.choose m₁.dz l : ℤ) * fallingFact (m₂.bq : ℤ) l : ℤ) * ħ ^ l
    have hcoeff :
        algebraMap R A ((((Nat.choose m₁.cp k : ℤ) * fallingFact (m₂.ax : ℤ) k *
          ((Nat.choose m₁.dz l : ℤ) * fallingFact (m₂.bq : ℤ) l) : ℤ) : R) * ħ ^ (k + l)) =
        algebraMap R A ck * algebraMap R A cl := by
      rw [← map_mul]; congr 1; simp only [ck, cl, pow_add]; push_cast; ring
    rw [hcoeff, pow_add, pow_add, pow_add, pow_add]
    have hQ_X := hcomm_pows hrel.comm_X_Q.symm m₁.bq (m₂.ax - k)
    have hP_Q' := hcomm_pows hrel.comm_P_Q (m₁.cp - k) (m₂.bq - l)
    have hZ_P' := hcomm_pows hrel.comm_P_Z.symm (m₁.dz - l) m₂.cp
    symm
    calc X' ^ m₁.ax * Q' ^ m₁.bq *
          (algebraMap R A ck * X' ^ (m₂.ax - k) * P' ^ (m₁.cp - k)) *
          (algebraMap R A cl * Q' ^ (m₂.bq - l) * Z' ^ (m₁.dz - l)) * P' ^ m₂.cp * Z' ^ m₂.dz
        = algebraMap R A ck * algebraMap R A cl *
          (X' ^ m₁.ax * (Q' ^ m₁.bq * X' ^ (m₂.ax - k)) *
            (P' ^ (m₁.cp - k) * Q' ^ (m₂.bq - l)) *
              (Z' ^ (m₁.dz - l) * P' ^ m₂.cp) * Z' ^ m₂.dz) := by
          have hc1 : ∀ t : A, t * algebraMap R A ck = algebraMap R A ck * t :=
            fun t => (Algebra.commutes _ _).symm
          have hc2 : ∀ t : A, t * algebraMap R A cl = algebraMap R A cl * t :=
            fun t => (Algebra.commutes _ _).symm
          have hpull : ∀ u v : A, u * (algebraMap R A cl * v) = algebraMap R A cl * (u * v) := by
            intro u v; rw [← mul_assoc, hc2 u, mul_assoc]
          simp only [← mul_assoc]
          rw [hc1 (X' ^ m₁.ax * Q' ^ m₁.bq)]
          simp only [mul_assoc, hpull]
      _ = algebraMap R A ck * algebraMap R A cl *
          (X' ^ m₁.ax * (X' ^ (m₂.ax - k) * Q' ^ m₁.bq) *
            (Q' ^ (m₂.bq - l) * P' ^ (m₁.cp - k)) *
              (P' ^ m₂.cp * Z' ^ (m₁.dz - l)) * Z' ^ m₂.dz) := by
          rw [hQ_X, hP_Q', hZ_P']
      _ = _ := by simp only [mul_assoc]
  exact
    { toFun := f
      map_one' := by simp [one_def, hf_single, evalM, PolyMonom4.one]
      map_zero' := hf_zero
      map_add' := hf_add
      map_mul' := fun F G => by
        conv_lhs => rw [eq_sum_single F, eq_sum_single G]
        conv_rhs => rw [eq_sum_single F, eq_sum_single G]
        unfold Finsupp.sum
        dsimp only
        rw [Finset.sum_mul, hf_sum, hf_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Finset.mul_sum, hf_sum, hf_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₂ _ => ?_
        have hsm : single (ħ := ħ) m₁ (F.toFinsupp m₁) * single m₂ (G.toFinsupp m₂) =
            (F.toFinsupp m₁ * G.toFinsupp m₂) • mulMonom ħ m₁ m₂ := by
          apply embedInvX_injective
          rw [map_mul, embedInvX_single, embedInvX_single, WeylA2InvXParam.single_mul_single,
              map_smul]
          exact congrArg ((F.toFinsupp m₁ * G.toFinsupp m₂) • ·)
            (embedInvXFun_mulMonom m₁ m₂).symm
        rw [hsm, hf_smul, heval_mul, hf_single, hf_single, map_mul]
        have hc : evalM m₁ * algebraMap R A (G.toFinsupp m₂) =
            algebraMap R A (G.toFinsupp m₂) * evalM m₁ := (Algebra.commutes _ _).symm
        calc algebraMap R A (F.toFinsupp m₁) * algebraMap R A (G.toFinsupp m₂) *
              (evalM m₁ * evalM m₂)
            = algebraMap R A (F.toFinsupp m₁) * (algebraMap R A (G.toFinsupp m₂) * evalM m₁) *
              evalM m₂ := by simp only [mul_assoc]
          _ = algebraMap R A (F.toFinsupp m₁) * (evalM m₁ * algebraMap R A (G.toFinsupp m₂)) *
              evalM m₂ := by rw [hc]
          _ = _ := by simp only [mul_assoc]
      commutes' := fun r => by
        change f (single PolyMonom4.one r) = algebraMap R A r
        simp [hf_single, evalM, PolyMonom4.one] }

@[simp] lemma liftWeylA2Param_X {A : Type*} [Ring A] [Algebra R A]
    (X' Q' P' Z' : A) (hrel) :
    liftWeylA2Param (ħ := ħ) X' Q' P' Z' hrel X = X' := by
  simp [liftWeylA2Param, X, Finsupp.sum_single_index]

@[simp] lemma liftWeylA2Param_Q {A : Type*} [Ring A] [Algebra R A]
    (X' Q' P' Z' : A) (hrel) :
    liftWeylA2Param (ħ := ħ) X' Q' P' Z' hrel Q = Q' := by
  simp [liftWeylA2Param, Q, Finsupp.sum_single_index]

@[simp] lemma liftWeylA2Param_P {A : Type*} [Ring A] [Algebra R A]
    (X' Q' P' Z' : A) (hrel) :
    liftWeylA2Param (ħ := ħ) X' Q' P' Z' hrel P = P' := by
  simp [liftWeylA2Param, P, Finsupp.sum_single_index]

@[simp] lemma liftWeylA2Param_Z {A : Type*} [Ring A] [Algebra R A]
    (X' Q' P' Z' : A) (hrel) :
    liftWeylA2Param (ħ := ħ) X' Q' P' Z' hrel Z = Z' := by
  simp [liftWeylA2Param, Z, Finsupp.sum_single_index]

/-- Two `R`-algebra homomorphisms from `WeylA2Param R ħ` agreeing on `X, Q, P, Z` are equal. -/
theorem algHom_ext_gens {A : Type*} [Ring A] [Algebra R A]
    (f g : WeylA2Param R ħ →ₐ[R] A)
    (hX : f X = g X) (hQ : f Q = g Q) (hP : f P = g P) (hZ : f Z = g Z) : f = g := by
  ext F
  conv_lhs => rw [eq_sum_single F]
  conv_rhs => rw [eq_sum_single F]
  unfold Finsupp.sum
  dsimp only
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [single_eq_gen_prod]
  simp only [map_mul, map_pow, AlgHom.commutes, hX, hQ, hP, hZ]

end GeneratorsAndLift

section SimplicityAndInjectivity

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
lemma bracket_single_X (m : PolyMonom4) (r : K) :
    single (ħ := (1 : K)) m r * X - X * single m r =
    if m.cp = 0 then 0 else single ⟨m.ax, m.bq, m.cp - 1, m.dz⟩ ((m.cp : K) * r) := by
  apply embedInvX_injective
  simp only [map_sub, map_mul, embedInvX_X, embedInvX_single]
  rw [WeylA2InvXParam.X_mul_single]
  have hL : WeylA2InvXParam.single (ħ := (1 : K)) m.toMonom4 r * WeylA2InvXParam.X =
      WeylA2InvXParam.single ⟨(m.ax : ℤ) + 1, m.bq, m.cp, m.dz⟩ r +
      if m.cp = 0 then 0
      else WeylA2InvXParam.single ⟨(m.ax : ℤ), m.bq, m.cp - 1, m.dz⟩ ((m.cp : K) * r) := by
    rw [WeylA2InvXParam.X, WeylA2InvXParam.single_mul_single, mul_one]
    unfold WeylA2InvXParam.mulMonom
    have hinner : ∀ k ∈ Finset.range (m.toMonom4.cp + 1),
        ∑ l ∈ Finset.range (m.toMonom4.dz + 1),
          WeylA2InvXParam.single (ħ := (1 : K)) (Monom4.shift m.toMonom4 ⟨1, 0, 0, 0⟩ k l)
            ((WeylA2InvXParam.pbwCoeff m.toMonom4 ⟨1, 0, 0, 0⟩ k l : K) * (1 : K) ^ (k + l)) =
        WeylA2InvXParam.single (Monom4.shift m.toMonom4 ⟨1, 0, 0, 0⟩ k 0)
          ((Nat.choose m.cp k : K) * (fallingFact 1 k : K)) := by
      intro k _
      rw [Finset.sum_eq_single 0]
      · unfold WeylA2InvXParam.pbwCoeff PolyMonom4.toMonom4; simp
      · intro l _ hl
        unfold WeylA2InvXParam.pbwCoeff
        simp [fallingFact_zero_base l (Nat.pos_of_ne_zero hl)]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
    rw [Finset.sum_congr rfl hinner]
    change r • ∑ k ∈ Finset.range (m.cp + 1), _ = _
    cases hcp : m.cp with
    | zero =>
      simp [Monom4.shift, PolyMonom4.toMonom4, hcp, fallingFact, WeylA2InvXParam.smul_single]
    | succ c =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hrest : ∀ k ∈ Finset.range c,
          WeylA2InvXParam.single (ħ := (1 : K))
            (Monom4.shift m.toMonom4 ⟨1, 0, 0, 0⟩ (k + 1 + 1) 0)
            ((Nat.choose (c + 1) (k + 1 + 1) : K) * (fallingFact 1 (k + 1 + 1) : K)) = 0 := by
        intro k _
        have hf0 : fallingFact (1 : ℤ) (k + 1 + 1) = 0 :=
          fallingFact_nat_eq_zero_of_lt 1 (k + 1 + 1) (by omega)
        simp [hf0]
      rw [Finset.sum_eq_zero hrest, zero_add]
      simp only [Nat.choose_zero_right, fallingFact, Nat.cast_one,
                 Int.cast_one, mul_one, Monom4.shift, PolyMonom4.toMonom4, hcp,
                 Nat.sub_zero, Nat.add_zero, Nat.add_sub_cancel,
                 smul_add, WeylA2InvXParam.smul_single]
      rw [add_comm]
      congr 1
      congr 1
      · simp
      · rw [Nat.zero_add, Nat.choose_one_right]
        simp [mul_comm]
  rw [hL]
  split_ifs with h0
  · simp [PolyMonom4.toMonom4]
  · simp [PolyMonom4.toMonom4]

omit [CharZero K] in
lemma bracket_single_Q (m : PolyMonom4) (r : K) :
    single (ħ := (1 : K)) m r * Q - Q * single m r =
    if m.dz = 0 then 0 else single ⟨m.ax, m.bq, m.cp, m.dz - 1⟩ ((m.dz : K) * r) := by
  apply embedInvX_injective
  simp only [map_sub, map_mul, embedInvX_Q, embedInvX_single]
  rw [WeylA2InvXParam.Q_mul_single]
  have hL : WeylA2InvXParam.single (ħ := (1 : K)) m.toMonom4 r * WeylA2InvXParam.Q =
      WeylA2InvXParam.single ⟨(m.ax : ℤ), m.bq + 1, m.cp, m.dz⟩ r +
      if m.dz = 0 then 0
      else WeylA2InvXParam.single ⟨(m.ax : ℤ), m.bq, m.cp, m.dz - 1⟩ ((m.dz : K) * r) := by
    rw [WeylA2InvXParam.Q, WeylA2InvXParam.single_mul_single, mul_one]
    unfold WeylA2InvXParam.mulMonom
    rw [Finset.sum_eq_single 0]
    · change r • ∑ l ∈ Finset.range (m.dz + 1), _ = _
      cases hdz : m.dz with
      | zero =>
        simp [Monom4.shift, WeylA2InvXParam.pbwCoeff, PolyMonom4.toMonom4, hdz, fallingFact,
              WeylA2InvXParam.smul_single]
      | succ d =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hrest : ∀ l ∈ Finset.range d,
            WeylA2InvXParam.single (ħ := (1 : K))
              (Monom4.shift m.toMonom4 ⟨0, 1, 0, 0⟩ 0 (l + 1 + 1))
              ((WeylA2InvXParam.pbwCoeff m.toMonom4 ⟨0, 1, 0, 0⟩ 0 (l + 1 + 1) : K) *
                (1 : K) ^ (0 + (l + 1 + 1))) = 0 := by
          intro l _
          have hf0 : fallingFact (1 : ℤ) (l + 1 + 1) = 0 :=
            fallingFact_nat_eq_zero_of_lt 1 (l + 1 + 1) (by omega)
          simp [WeylA2InvXParam.pbwCoeff, hf0]
        rw [Finset.sum_eq_zero hrest, zero_add]
        simp only [WeylA2InvXParam.pbwCoeff, Monom4.shift, PolyMonom4.toMonom4, hdz,
                   Nat.choose_zero_right, fallingFact, Nat.cast_one,
                   Int.cast_one, mul_one, one_mul, one_pow, Nat.sub_zero,
                   Nat.sub_self, Nat.add_sub_cancel, add_zero,
                   smul_add, WeylA2InvXParam.smul_single, add_comm]
        simp [mul_comm]
    · intro k _ hk
      refine Finset.sum_eq_zero fun l _ => ?_
      unfold WeylA2InvXParam.pbwCoeff
      simp [fallingFact_zero_base k (Nat.pos_of_ne_zero hk)]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
  rw [hL]
  split_ifs with h0
  · simp [PolyMonom4.toMonom4]
  · simp [PolyMonom4.toMonom4]

omit [CharZero K] in
lemma bracket_P_single (m : PolyMonom4) (r : K) :
    (P : WeylA2 K) * single m r - single m r * P =
    if m.ax = 0 then 0 else single ⟨m.ax - 1, m.bq, m.cp, m.dz⟩ ((m.ax : K) * r) := by
  apply embedInvX_injective
  simp only [map_sub, map_mul, embedInvX_P, embedInvX_single]
  rw [WeylA2InvXParam.single_mul_P, WeylA2InvXParam.P, WeylA2InvXParam.single_mul_single, one_mul]
  unfold WeylA2InvXParam.mulMonom
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
             WeylA2InvXParam.pbwCoeff, Monom4.shift, PolyMonom4.toMonom4, fallingFact,
             Nat.choose_zero_right, Nat.choose_self, Nat.cast_zero, Nat.cast_one, Int.cast_one,
             mul_one, one_mul, one_pow, Nat.sub_zero, Nat.sub_self, sub_zero,
             smul_add, WeylA2InvXParam.smul_single, Nat.add_comm 1 m.cp]
  split_ifs with hax
  · simp only [hax, Nat.cast_zero, Int.cast_zero, mul_zero, WeylA2InvXParam.single_zero,
               add_zero, sub_self, map_zero]
  · have hsub : ((m.ax - 1 : ℕ) : ℤ) = (m.ax : ℤ) - 1 := Nat.cast_sub (Nat.pos_of_ne_zero hax)
    simp only [hsub, Int.cast_natCast, embedInvX_single, PolyMonom4.toMonom4]
    rw [mul_comm r (m.ax : K)]
    abel

omit [CharZero K] in
lemma bracket_Z_single (m : PolyMonom4) (r : K) :
    (Z : WeylA2 K) * single m r - single m r * Z =
    if m.bq = 0 then 0 else single ⟨m.ax, m.bq - 1, m.cp, m.dz⟩ ((m.bq : K) * r) := by
  apply embedInvX_injective
  simp only [map_sub, map_mul, embedInvX_Z, embedInvX_single]
  rw [WeylA2InvXParam.single_mul_Z, WeylA2InvXParam.Z, WeylA2InvXParam.single_mul_single, one_mul]
  unfold WeylA2InvXParam.mulMonom
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
             WeylA2InvXParam.pbwCoeff, Monom4.shift, PolyMonom4.toMonom4, fallingFact,
             Nat.choose_zero_right, Nat.choose_self, Nat.cast_zero, Nat.cast_one, Int.cast_one,
             mul_one, one_mul, one_pow, Nat.sub_zero, Nat.sub_self, sub_zero,
             smul_add, WeylA2InvXParam.smul_single, Nat.add_comm 1 m.dz]
  split_ifs with hbq
  · simp only [hbq, Nat.cast_zero, Int.cast_zero, mul_zero, WeylA2InvXParam.single_zero,
               add_zero, sub_self, map_zero]
  · simp only [Int.cast_natCast, embedInvX_single, PolyMonom4.toMonom4]
    rw [mul_comm r (m.bq : K)]
    abel

/-- Definition `diffP` in the DC₂ minimal-quadratic construction. -/
def diffP (A : WeylA2 K) : WeylA2 K :=
  A.toFinsupp.sum fun m r =>
    if m.cp = 0 then 0 else single ⟨m.ax, m.bq, m.cp - 1, m.dz⟩ ((m.cp : K) * r)

/-- Definition `diffZ` in the DC₂ minimal-quadratic construction. -/
def diffZ (A : WeylA2 K) : WeylA2 K :=
  A.toFinsupp.sum fun m r =>
    if m.dz = 0 then 0 else single ⟨m.ax, m.bq, m.cp, m.dz - 1⟩ ((m.dz : K) * r)

/-- Definition `diffX` in the DC₂ minimal-quadratic construction. -/
def diffX (A : WeylA2 K) : WeylA2 K :=
  A.toFinsupp.sum fun m r =>
    if m.ax = 0 then 0 else single ⟨m.ax - 1, m.bq, m.cp, m.dz⟩ ((m.ax : K) * r)

/-- Definition `diffQ` in the DC₂ minimal-quadratic construction. -/
def diffQ (A : WeylA2 K) : WeylA2 K :=
  A.toFinsupp.sum fun m r =>
    if m.bq = 0 then 0 else single ⟨m.ax, m.bq - 1, m.cp, m.dz⟩ ((m.bq : K) * r)

omit [CharZero K] in
lemma diffP_eq_bracket (A : WeylA2 K) : diffP A = A * X - X * A := by
  conv_rhs => rw [eq_sum_single A]
  unfold diffP Finsupp.sum
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => (bracket_single_X m _).symm

omit [CharZero K] in
lemma diffZ_eq_bracket (A : WeylA2 K) : diffZ A = A * Q - Q * A := by
  conv_rhs => rw [eq_sum_single A]
  unfold diffZ Finsupp.sum
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => (bracket_single_Q m _).symm

omit [CharZero K] in
lemma diffX_eq_bracket (A : WeylA2 K) : diffX A = P * A - A * P := by
  conv_rhs => rw [eq_sum_single A]
  unfold diffX Finsupp.sum
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => (bracket_P_single m _).symm

omit [CharZero K] in
lemma diffQ_eq_bracket (A : WeylA2 K) : diffQ A = Z * A - A * Z := by
  conv_rhs => rw [eq_sum_single A]
  unfold diffQ Finsupp.sum
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => (bracket_Z_single m _).symm

omit [CharZero K] in
private lemma mem_support_sum_poly {ι : Type*} (s : Finset ι) (f : ι → WeylA2 K)
    {u : PolyMonom4} (hu : u ∈ (∑ i ∈ s, f i).toFinsupp.support) :
    ∃ i ∈ s, u ∈ (f i).toFinsupp.support := by
  by_contra hall
  push Not at hall
  have hzero : (∑ i ∈ s, f i).toFinsupp u = 0 := by
    rw [toFinsupp_sum, sum_apply]
    refine Finset.sum_eq_zero fun i hi => Finsupp.notMem_support_iff.mp (hall i hi)
  exact Finsupp.mem_support_iff.mp hu hzero

/-- **Simplicity / Automatic Injectivity Theorem for Canonical `A₂(K)`:**
    Over any field `K` of characteristic `0`, EVERY `K`-algebra homomorphism
    `φ : WeylA2 K →ₐ[K] B` into any nontrivial `K`-algebra `B` is **injective**! -/
theorem weylA2_hom_injective {B : Type*} [Ring B] [Nontrivial B] [Algebra K B]
    (φ : WeylA2 K →ₐ[K] B) : Function.Injective φ := by
  have hker : ∀ N : ℕ, ∀ A : WeylA2 K,
      (∀ m ∈ A.toFinsupp.support, m.totalDeg ≤ N) → φ A = 0 → A = 0 := by
    intro N
    induction N with
    | zero =>
      intro A hdeg hφA
      have hA_eq : A = algebraMap K (WeylA2 K) (A.coeff PolyMonom4.one) := by
        ext m
        by_cases hm : m = PolyMonom4.one
        · subst hm
          change A.toFinsupp PolyMonom4.one =
            (Finsupp.single PolyMonom4.one (A.coeff PolyMonom4.one)) PolyMonom4.one
          simp [coeff]
        · have hnot : m ∉ A.toFinsupp.support := by
            intro hmem
            have hd0 := Nat.le_zero.mp (hdeg m hmem)
            unfold PolyMonom4.totalDeg at hd0
            exact hm (PolyMonom4.ext (by change m.ax = 0; omega) (by change m.bq = 0; omega)
              (by change m.cp = 0; omega) (by change m.dz = 0; omega))
          have h0 : A.toFinsupp m = 0 := Finsupp.notMem_support_iff.mp hnot
          change A.toFinsupp m = (Finsupp.single PolyMonom4.one (A.coeff PolyMonom4.one)) m
          rw [h0, Finsupp.single_eq_of_ne hm]
      rw [hA_eq, AlgHom.commutes] at hφA
      have hc0 : A.coeff PolyMonom4.one = 0 := by
        by_contra hne
        have h1 : (1 : B) = 0 := by
          calc (1 : B) = algebraMap K B ((A.coeff PolyMonom4.one)⁻¹ * A.coeff PolyMonom4.one) := by
                rw [inv_mul_cancel₀ hne, map_one]
            _ = algebraMap K B (A.coeff PolyMonom4.one)⁻¹ *
                  algebraMap K B (A.coeff PolyMonom4.one) :=
                map_mul _ _ _
            _ = 0 := by rw [hφA, mul_zero]
        exact one_ne_zero h1
      rw [hA_eq, hc0, map_zero]
    | succ N ih =>
      intro A hdeg hφA
      have hdP0 : diffP A = 0 := by
        apply ih (diffP A)
        · intro u hu
          obtain ⟨m, hm, hum⟩ := mem_support_sum_poly _ _ hu
          dsimp only at hum
          split_ifs at hum with h0
          · simp at hum
          · rw [toFinsupp_single, Finsupp.mem_support_iff] at hum
            have hu_eq : u = ⟨m.ax, m.bq, m.cp - 1, m.dz⟩ := by
              by_contra hne; exact hum (Finsupp.single_eq_of_ne hne)
            have := hdeg m hm; rw [hu_eq]; unfold PolyMonom4.totalDeg at this ⊢; dsimp only; omega
        · rw [diffP_eq_bracket, map_sub, map_mul, map_mul, hφA, zero_mul, mul_zero, sub_self]
      have hdZ0 : diffZ A = 0 := by
        apply ih (diffZ A)
        · intro u hu
          obtain ⟨m, hm, hum⟩ := mem_support_sum_poly _ _ hu
          dsimp only at hum
          split_ifs at hum with h0
          · simp at hum
          · rw [toFinsupp_single, Finsupp.mem_support_iff] at hum
            have hu_eq : u = ⟨m.ax, m.bq, m.cp, m.dz - 1⟩ := by
              by_contra hne; exact hum (Finsupp.single_eq_of_ne hne)
            have := hdeg m hm; rw [hu_eq]; unfold PolyMonom4.totalDeg at this ⊢; dsimp only; omega
        · rw [diffZ_eq_bracket, map_sub, map_mul, map_mul, hφA, zero_mul, mul_zero, sub_self]
      have hdX0 : diffX A = 0 := by
        apply ih (diffX A)
        · intro u hu
          obtain ⟨m, hm, hum⟩ := mem_support_sum_poly _ _ hu
          dsimp only at hum
          split_ifs at hum with h0
          · simp at hum
          · rw [toFinsupp_single, Finsupp.mem_support_iff] at hum
            have hu_eq : u = ⟨m.ax - 1, m.bq, m.cp, m.dz⟩ := by
              by_contra hne; exact hum (Finsupp.single_eq_of_ne hne)
            have := hdeg m hm; rw [hu_eq]; unfold PolyMonom4.totalDeg at this ⊢; dsimp only; omega
        · rw [diffX_eq_bracket, map_sub, map_mul, map_mul, hφA, zero_mul, mul_zero, sub_self]
      have hdQ0 : diffQ A = 0 := by
        apply ih (diffQ A)
        · intro u hu
          obtain ⟨m, hm, hum⟩ := mem_support_sum_poly _ _ hu
          dsimp only at hum
          split_ifs at hum with h0
          · simp at hum
          · rw [toFinsupp_single, Finsupp.mem_support_iff] at hum
            have hu_eq : u = ⟨m.ax, m.bq - 1, m.cp, m.dz⟩ := by
              by_contra hne; exact hum (Finsupp.single_eq_of_ne hne)
            have := hdeg m hm; rw [hu_eq]; unfold PolyMonom4.totalDeg at this ⊢; dsimp only; omega
        · rw [diffQ_eq_bracket, map_sub, map_mul, map_mul, hφA, zero_mul, mul_zero, sub_self]
      apply ih A _ hφA
      intro m hm
      have hcp0 : m.cp = 0 := by
        by_contra hne
        have hzero : (diffP A).coeff ⟨m.ax, m.bq, m.cp - 1, m.dz⟩ = 0 := by rw [hdP0, coeff_zero]
        unfold diffP Finsupp.sum at hzero
        rw [coeff_sum, Finset.sum_eq_single m] at hzero
        · dsimp only at hzero
          rw [ite_eq_right hne, coeff_single_self] at hzero
          exact Finsupp.mem_support_iff.mp hm
            ((mul_eq_zero.mp hzero).resolve_left (Nat.cast_ne_zero.mpr hne))
        · intro x _ hxm; dsimp only; split_ifs with hx0
          · simp
          · rw [coeff_single, ite_eq_right]
            intro heq; apply hxm; simp only [PolyMonom4.mk.injEq] at heq
            exact PolyMonom4.ext heq.1 heq.2.1 (by omega) heq.2.2.2
        · intro hnot; exact absurd hm hnot
      have hdz0 : m.dz = 0 := by
        by_contra hne
        have hzero : (diffZ A).coeff ⟨m.ax, m.bq, m.cp, m.dz - 1⟩ = 0 := by rw [hdZ0, coeff_zero]
        unfold diffZ Finsupp.sum at hzero
        rw [coeff_sum, Finset.sum_eq_single m] at hzero
        · dsimp only at hzero
          rw [ite_eq_right hne, coeff_single_self] at hzero
          exact Finsupp.mem_support_iff.mp hm
            ((mul_eq_zero.mp hzero).resolve_left (Nat.cast_ne_zero.mpr hne))
        · intro x _ hxm; dsimp only; split_ifs with hx0
          · simp
          · rw [coeff_single, ite_eq_right]
            intro heq; apply hxm; simp only [PolyMonom4.mk.injEq] at heq
            exact PolyMonom4.ext heq.1 heq.2.1 heq.2.2.1 (by omega)
        · intro hnot; exact absurd hm hnot
      have hax0 : m.ax = 0 := by
        by_contra hne
        have hzero : (diffX A).coeff ⟨m.ax - 1, m.bq, m.cp, m.dz⟩ = 0 := by rw [hdX0, coeff_zero]
        unfold diffX Finsupp.sum at hzero
        rw [coeff_sum, Finset.sum_eq_single m] at hzero
        · dsimp only at hzero
          rw [ite_eq_right hne, coeff_single_self] at hzero
          exact Finsupp.mem_support_iff.mp hm
            ((mul_eq_zero.mp hzero).resolve_left (Nat.cast_ne_zero.mpr hne))
        · intro x _ hxm; dsimp only; split_ifs with hx0
          · simp
          · rw [coeff_single, ite_eq_right]
            intro heq; apply hxm; simp only [PolyMonom4.mk.injEq] at heq
            exact PolyMonom4.ext (by omega) heq.2.1 heq.2.2.1 heq.2.2.2
        · intro hnot; exact absurd hm hnot
      have hbq0 : m.bq = 0 := by
        by_contra hne
        have hzero : (diffQ A).coeff ⟨m.ax, m.bq - 1, m.cp, m.dz⟩ = 0 := by rw [hdQ0, coeff_zero]
        unfold diffQ Finsupp.sum at hzero
        rw [coeff_sum, Finset.sum_eq_single m] at hzero
        · dsimp only at hzero
          rw [ite_eq_right hne, coeff_single_self] at hzero
          exact Finsupp.mem_support_iff.mp hm
            ((mul_eq_zero.mp hzero).resolve_left (Nat.cast_ne_zero.mpr hne))
        · intro x _ hxm; dsimp only; split_ifs with hx0
          · simp
          · rw [coeff_single, ite_eq_right]
            intro heq; apply hxm; simp only [PolyMonom4.mk.injEq] at heq
            exact PolyMonom4.ext heq.1 (by omega) heq.2.2.1 heq.2.2.2
        · intro hnot; exact absurd hm hnot
      unfold PolyMonom4.totalDeg; simp [hax0, hbq0, hcp0, hdz0]
  intro A B hAB
  have hsub : φ (A - B) = 0 := by rw [map_sub, hAB, sub_self]
  exact sub_eq_zero.mp (hker ((A - B).toFinsupp.support.sup PolyMonom4.totalDeg) (A - B)
    (fun m hm => Finset.le_sup (f := PolyMonom4.totalDeg) hm) hsub)

instance instNontrivial : Nontrivial (WeylA2 K) :=
  ⟨⟨1, 0, fun h => by
    have h1 := congrArg (fun A => A.coeff PolyMonom4.one) h
    simp [one_def] at h1⟩⟩

end SimplicityAndInjectivity

end

end WeylA2Param

end DC2Minimal.PBW

end

end Papers.dc2_minimal_quadratic
