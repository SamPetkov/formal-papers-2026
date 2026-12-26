module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "A Full-Sequence Quantitative Gap Between the Chromatic and
Cochromatic Numbers of a Random Graph", Hexagon 2611.00562v1 (2026),
https://hexagonmath.org/2611.00562v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/Erdos625-formalization
(commit e9035271c5ccffa3ee351412b0864ed7017e1904).
-/

public import Papers.erdos_625.Section8EndpointLocalSquaredTransport
public import Papers.erdos_625.Section8RealizedTableDeficitSum
public import Papers.erdos_625.Section8EndpointGlobalTransport
public import Papers.erdos_625.Section8RowAssignmentExpansion
public import Papers.erdos_625.PartialDiagonalDecayReindexing
public import Papers.erdos_625.WeightedCauchyTools
public import Papers.erdos_625.Section8FusedWeightedEndpointRowSumAux

/-!
# Section VIII: fused weighted endpoint row-sum bound (part 2)

Continuation of `Section8FusedWeightedEndpointRowSumAux`, proving the main
weighted endpoint row-sum bound `sum_fourEndpointRealized_W_mul_threeQuarterProduct_le_fusedRowMax`.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open scoped BigOperators ENNReal
open Section8FusedWeightedEndpointRowSumAux

noncomputable section

private lemma e625_Q_diag (n alpha : Nat) (hAlpha : 5 < alpha) (i : Fin 4) :
    fourEndpointQ n alpha hAlpha i i = 1 := by
  have hd : fourEndpointDistance i i = 0 := by simp [fourEndpointDistance, Nat.dist_self]
  unfold fourEndpointQ
  rw [hd]
  norm_num

private lemma e625_one_le_rowMax (n alpha : Nat) (hAlpha : 5 < alpha) :
    1 ≤ fourEndpointFusedRowMax n alpha hAlpha := by
  have h1 : (1 : ENNReal) ≤ fourEndpointFusedKernel n alpha hAlpha 0 0 := by
    unfold fourEndpointFusedKernel fourEndpointThreeQuarterDeficitFactor
    rw [e625_Q_diag]
    simp
  have h2 : fourEndpointFusedKernel n alpha hAlpha 0 0 ≤
      fourEndpointFusedRowSum n alpha hAlpha 0 := by
    unfold fourEndpointFusedRowSum
    exact Finset.single_le_sum (f := fun j => fourEndpointFusedKernel n alpha hAlpha 0 j)
      (fun _ _ => zero_le) (Finset.mem_univ 0)
  have h3 : fourEndpointFusedRowSum n alpha hAlpha 0 ≤ fourEndpointFusedRowMax n alpha hAlpha :=
    Finset.le_sup (f := fun i : Fin 4 => fourEndpointFusedRowSum n alpha hAlpha i)
      (Finset.mem_univ 0)
  exact h1.trans (h2.trans h3)

private lemma e625_D_top_of_lt (n alpha : Nat) (hAlpha : 5 < alpha)
    (k : ColoringProfile (alpha + 1))
    (hkn : ¬ fourEndpointMarginMass alpha hAlpha
      (fourEndpointMultiplicity alpha hAlpha k) ≤ n) :
    fourEndpointD n alpha hAlpha k (fourEndpointMultiplicity alpha hAlpha k) = ⊤ := by
  set kk := fourEndpointMultiplicity alpha hAlpha k with hkk
  have hdesc : n.descFactorial (fourEndpointMarginMass alpha hAlpha kk) = 0 :=
    Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
  have hsel : fourEndpointMarginSelectionProduct alpha hAlpha k kk ≠ 0 := by
    unfold fourEndpointMarginSelectionProduct
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [← hkk, Nat.descFactorial_self]
    exact Nat.factorial_ne_zero _
  have hG : fourEndpointDiagonalLocalProduct alpha hAlpha kk ≠ 0 := by
    unfold fourEndpointDiagonalLocalProduct fourEndpointDiagonalLocalFactor
    rw [Finset.prod_ne_zero_iff]
    intro i _
    refine pow_ne_zero _ (mul_ne_zero ?_ ?_)
    · exact_mod_cast Nat.factorial_ne_zero _
    · have : localSignRewardNat (fourEndpointSize alpha hAlpha i) ≠ 0 := by
        unfold localSignRewardNat
        split <;> positivity
      exact_mod_cast this
  unfold fourEndpointD
  rw [hdesc]
  rw [Nat.cast_zero, ENNReal.div_zero hG, ENNReal.mul_top]
  refine ENNReal.div_ne_zero.mpr ⟨?_, ?_⟩
  · exact pow_ne_zero _ (by exact_mod_cast hsel)
  · exact ENNReal.natCast_ne_top _


/-! ### Box decomposition and kernel row bounds -/

private lemma e625_box_split (kk : Fin 4 → ℕ) (f : (Fin 4 → ℕ) → ENNReal) :
    ∑ r ∈ partialSubprofileBox kk, f r
      = ∑ a ∈ Finset.range (kk 0 + 1), ∑ b ∈ Finset.range (kk 1 + 1),
          ∑ c ∈ Finset.range (kk 2 + 1), ∑ t ∈ Finset.range (kk 3 + 1),
            f ![a, b, c, t] := by
  rw [partialSubprofileBox, ← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
  refine Finset.sum_nbij' (i := fun r => (((r 0, r 1), r 2), r 3))
    (j := fun x => ![x.1.1.1, x.1.1.2, x.1.2, x.2]) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    rw [Fintype.mem_piFinset] at ha
    simpa only [Finset.mem_product] using ⟨⟨⟨ha 0, ha 1⟩, ha 2⟩, ha 3⟩
  · intro b hb
    rw [Fintype.mem_piFinset]
    simp only [Finset.mem_product] at hb
    intro i; fin_cases i
    · exact hb.1.1.1
    · exact hb.1.1.2
    · exact hb.1.2
    · exact hb.2
  · intro a _
    funext i; fin_cases i <;> rfl
  · intro b _
    rfl
  · intro a _
    congr 1
    funext i; fin_cases i <;> rfl

private lemma e625_charge_diag (alpha : Nat) (hAlpha : 5 < alpha) (i : Fin 4) :
    e625Charge alpha hAlpha i i = 1 := by
  unfold e625Charge
  rw [ite_eq_right]
  rintro ⟨h1, h2⟩
  omega

private lemma e625_charge_le_two (alpha : Nat) (hAlpha : 5 < alpha) (i j : Fin 4) :
    e625Charge alpha hAlpha i j ≤ 2 := by
  unfold e625Charge
  split_ifs <;> norm_num

private lemma e625_charge_one_of_two_le (alpha : Nat) (hAlpha : 5 < alpha) (i j : Fin 4)
    (hu : 2 ≤ fourEndpointSize alpha hAlpha i) :
    e625Charge alpha hAlpha i j = 1 := by
  unfold e625Charge
  rw [ite_eq_right]
  rintro ⟨h1, h2⟩
  omega

private lemma e625_one_le_kernel_diag (n alpha : Nat) (hAlpha : 5 < alpha) (i : Fin 4) :
    (1 : ENNReal) ≤ fourEndpointFusedKernel n alpha hAlpha i i := by
  unfold fourEndpointFusedKernel fourEndpointThreeQuarterDeficitFactor
  rw [e625_Q_diag]
  simp

private lemma e625_rowSum_le_rowMax (n alpha : Nat) (hAlpha : 5 < alpha) (i : Fin 4) :
    fourEndpointFusedRowSum n alpha hAlpha i ≤ fourEndpointFusedRowMax n alpha hAlpha :=
  Finset.le_sup (f := fun i : Fin 4 => fourEndpointFusedRowSum n alpha hAlpha i)
    (Finset.mem_univ i)

private lemma e625_A_le_rowMax (n alpha : Nat) (hAlpha : 5 < alpha) (i : Fin 4)
    (hu : 2 ≤ fourEndpointSize alpha hAlpha i) :
    e625A n alpha hAlpha i ≤ fourEndpointFusedRowMax n alpha hAlpha := by
  have hA : e625A n alpha hAlpha i = fourEndpointFusedRowSum n alpha hAlpha i := by
    unfold e625A e625Kern fourEndpointFusedRowSum
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [e625_charge_one_of_two_le alpha hAlpha i j hu]
    simp
  rw [hA]
  exact e625_rowSum_le_rowMax n alpha hAlpha i

private lemma e625_one_add_A_le (n alpha : Nat) (hAlpha : 5 < alpha) (i : Fin 4) :
    1 + e625A n alpha hAlpha i ≤ 2 * fourEndpointFusedRowMax n alpha hAlpha := by
  have hd : (1 : ENNReal) ≤ fourEndpointFusedKernel n alpha hAlpha i i :=
    e625_one_le_kernel_diag n alpha hAlpha i
  have hsum : ∑ j : Fin 4, (if j = i then fourEndpointFusedKernel n alpha hAlpha i j else 0)
      = fourEndpointFusedKernel n alpha hAlpha i i := by
    simp
  have hkey : e625A n alpha hAlpha i + fourEndpointFusedKernel n alpha hAlpha i i
      ≤ 2 * fourEndpointFusedRowSum n alpha hAlpha i := by
    have hstep : e625A n alpha hAlpha i + fourEndpointFusedKernel n alpha hAlpha i i
        = ∑ j : Fin 4, (e625Kern n alpha hAlpha i j +
            (if j = i then fourEndpointFusedKernel n alpha hAlpha i j else 0)) := by
      rw [Finset.sum_add_distrib, hsum, e625A]
    rw [hstep, fourEndpointFusedRowSum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j = i
    · subst hj
      rw [ite_eq_left rfl, e625Kern, e625_charge_diag]
      simp [two_mul]
    · rw [ite_eq_right hj, add_zero, e625Kern]
      have : ((e625Charge alpha hAlpha i j : ℕ) : ENNReal) ≤ 2 := by
        exact_mod_cast e625_charge_le_two alpha hAlpha i j
      exact mul_le_mul_left this _
  calc 1 + e625A n alpha hAlpha i
      ≤ fourEndpointFusedKernel n alpha hAlpha i i + e625A n alpha hAlpha i := by
        gcongr
    _ = e625A n alpha hAlpha i + fourEndpointFusedKernel n alpha hAlpha i i := by ring
    _ ≤ 2 * fourEndpointFusedRowSum n alpha hAlpha i := hkey
    _ ≤ 2 * fourEndpointFusedRowMax n alpha hAlpha := by
        exact mul_le_mul_right (e625_rowSum_le_rowMax n alpha hAlpha i) 2


/-! ### Arithmetic and Chebyshev ingredients -/

private lemma e625_desc_mono_base (a b c : ℕ) (h : a ≤ b) :
    a.descFactorial c ≤ b.descFactorial c := by
  induction c with
  | zero => simp
  | succ c ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
      exact Nat.mul_le_mul (by omega) ih

private lemma e625_desc_shift (nn m N t s : ℕ) (hts : t ≤ s) (hsN : s ≤ N)
    (hmn : m + N ≤ nn) :
    N.descFactorial s * nn.descFactorial (m + t)
      ≤ N.descFactorial t * nn.descFactorial (m + s) := by
  have h1 : (N - t).descFactorial (s - t) * N.descFactorial t = N.descFactorial s :=
    Nat.descFactorial_mul_descFactorial hts
  have hst : (m + s) - (m + t) = s - t := by omega
  have h2 : (nn - (m + t)).descFactorial (s - t) * nn.descFactorial (m + t)
      = nn.descFactorial (m + s) := by
    have := Nat.descFactorial_mul_descFactorial (n := nn) (k := m + t) (m := m + s)
      (by omega)
    rwa [hst] at this
  have hbase : N - t ≤ nn - (m + t) := by omega
  calc N.descFactorial s * nn.descFactorial (m + t)
      = ((N - t).descFactorial (s - t) * N.descFactorial t) * nn.descFactorial (m + t) := by
        rw [h1]
    _ ≤ ((nn - (m + t)).descFactorial (s - t) * N.descFactorial t) * nn.descFactorial (m + t) := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (e625_desc_mono_base _ _ _ hbase))
    _ = N.descFactorial t *
          ((nn - (m + t)).descFactorial (s - t) * nn.descFactorial (m + t)) := by ring
    _ = N.descFactorial t * nn.descFactorial (m + s) := by rw [h2]

private lemma e625_cross_nat (P G F Ct Cs ft fs ds dt X Y : ℕ)
    (hds : ds = fs * Cs) (hdt : dt = ft * Ct) (hbase : ds * X ≤ dt * Y) :
    Ct * ((P * ds) ^ 2 * G) * (F * ft * X) ≤ Cs * ((P * dt) ^ 2 * G) * (F * fs * Y) := by
  calc Ct * ((P * ds) ^ 2 * G) * (F * ft * X)
      = (P ^ 2 * G * F * Ct * Cs * ft * fs) * (ds * X) := by subst hds; ring
    _ ≤ (P ^ 2 * G * F * Ct * Cs * ft * fs) * (dt * Y) := Nat.mul_le_mul_left _ hbase
    _ = Cs * ((P * dt) ^ 2 * G) * (F * fs * Y) := by subst hdt; ring

private lemma e625_rearr (p q x y : ENNReal) (hpq : p ≤ q) (hxy : x ≤ y) :
    p * y + q * x ≤ p * x + q * y := by
  obtain ⟨u, rfl⟩ := le_iff_exists_add.mp hpq
  obtain ⟨v, rfl⟩ := le_iff_exists_add.mp hxy
  have h : p * (x + v) + (p + u) * x + u * v = p * x + (p + u) * (x + v) := by ring
  rw [← h]
  exact self_le_add_right _ _

private lemma e625_sum_choose_cast (N : ℕ) :
    ∑ t ∈ Finset.range (N + 1), ((N.choose t : ℕ) : ENNReal) = 2 ^ N := by
  rw [← Nat.cast_sum, Nat.sum_range_choose]
  push_cast
  ring

private lemma e625_sum_choose_pow (N : ℕ) (A : ENNReal) :
    ∑ t ∈ Finset.range (N + 1), ((N.choose t : ℕ) : ENNReal) * A ^ t = (1 + A) ^ N := by
  have h : (1 + A) ^ N = (A + 1) ^ N := by rw [add_comm]
  rw [h, add_pow]
  exact Finset.sum_congr rfl fun t _ => by rw [one_pow]; ring

private lemma e625_cheb (N : ℕ) (C e : ℕ → ENNReal) (A : ENNReal) (hA : 1 ≤ A)
    (hmono : ∀ t s, t ≤ s → s ≤ N → C t * e s ≤ C s * e t) :
    (∑ t ∈ Finset.range (N + 1), C t) * (∑ s ∈ Finset.range (N + 1), e s * A ^ s)
      ≤ (∑ t ∈ Finset.range (N + 1), C t * A ^ t) *
        (∑ s ∈ Finset.range (N + 1), e s) := by
  classical
  set rg := Finset.range (N + 1) with hrg
  have hmemle : ∀ t ∈ rg, t ≤ N := by
    intro t ht
    have := Finset.mem_range.mp ht
    omega
  have key : ∀ t ∈ rg, ∀ s ∈ rg,
      C t * e s * A ^ s + C s * e t * A ^ t ≤ C t * A ^ t * e s + C s * A ^ s * e t := by
    intro t ht s hs
    have hswap : C t * A ^ t * e s + C s * A ^ s * e t
        = (C t * e s) * A ^ t + (C s * e t) * A ^ s := by ring
    have hswap' : C t * e s * A ^ s + C s * e t * A ^ t
        = (C t * e s) * A ^ s + (C s * e t) * A ^ t := by ring
    rw [hswap, hswap']
    rcases le_total t s with h | h
    · have hp := hmono t s h (hmemle s hs)
      have hx : A ^ t ≤ A ^ s := pow_le_pow_right₀ hA h
      exact e625_rearr (C t * e s) (C s * e t) (A ^ t) (A ^ s) hp hx
    · have hp := hmono s t h (hmemle t ht)
      have hx : A ^ s ≤ A ^ t := pow_le_pow_right₀ hA h
      have := e625_rearr (C s * e t) (C t * e s) (A ^ s) (A ^ t) hp hx
      calc (C t * e s) * A ^ s + (C s * e t) * A ^ t
          = (C s * e t) * A ^ t + (C t * e s) * A ^ s := by ring
        _ ≤ (C s * e t) * A ^ s + (C t * e s) * A ^ t := this
        _ = (C t * e s) * A ^ t + (C s * e t) * A ^ s := by ring
  have hL : ∑ t ∈ rg, ∑ s ∈ rg, (C t * e s * A ^ s + C s * e t * A ^ t)
      = 2 * ((∑ t ∈ rg, C t) * (∑ s ∈ rg, e s * A ^ s)) := by
    have e1 : ∑ t ∈ rg, ∑ s ∈ rg, C t * e s * A ^ s
        = (∑ t ∈ rg, C t) * (∑ s ∈ rg, e s * A ^ s) := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by ring
    have e2 : ∑ t ∈ rg, ∑ s ∈ rg, C s * e t * A ^ t
        = (∑ t ∈ rg, C t) * (∑ s ∈ rg, e s * A ^ s) := by
      rw [Finset.sum_comm, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by ring
    simp only [Finset.sum_add_distrib]
    rw [e1, e2, two_mul]
  have hR : ∑ t ∈ rg, ∑ s ∈ rg, (C t * A ^ t * e s + C s * A ^ s * e t)
      = 2 * ((∑ t ∈ rg, C t * A ^ t) * (∑ s ∈ rg, e s)) := by
    have e1 : ∑ t ∈ rg, ∑ s ∈ rg, C t * A ^ t * e s
        = (∑ t ∈ rg, C t * A ^ t) * (∑ s ∈ rg, e s) := by
      rw [Finset.sum_mul_sum]
    have e2 : ∑ t ∈ rg, ∑ s ∈ rg, C s * A ^ s * e t
        = (∑ t ∈ rg, C t * A ^ t) * (∑ s ∈ rg, e s) := by
      rw [Finset.sum_comm, Finset.sum_mul_sum]
    simp only [Finset.sum_add_distrib]
    rw [e1, e2, two_mul]
  have h2 : 2 * ((∑ t ∈ rg, C t) * (∑ s ∈ rg, e s * A ^ s))
      ≤ 2 * ((∑ t ∈ rg, C t * A ^ t) * (∑ s ∈ rg, e s)) := by
    rw [← hL, ← hR]
    exact Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun s hs => key t ht s hs
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h2


/-! ### One-coordinate slices of the subprofile weight -/

private lemma e625Dnum_slice (alpha : Nat) (hAlpha : 5 < alpha)
    (k : ColoringProfile (alpha + 1)) (a b c t : ℕ) :
    e625Dnum alpha hAlpha k ![a, b, c, t]
      = ((fourEndpointMultiplicity alpha hAlpha k 0).descFactorial a *
          (fourEndpointMultiplicity alpha hAlpha k 1).descFactorial b *
          (fourEndpointMultiplicity alpha hAlpha k 2).descFactorial c *
          (fourEndpointMultiplicity alpha hAlpha k 3).descFactorial t) ^ 2 *
        (e625Gnat alpha hAlpha 0 ^ a * e625Gnat alpha hAlpha 1 ^ b *
          e625Gnat alpha hAlpha 2 ^ c * e625Gnat alpha hAlpha 3 ^ t) := by
  unfold e625Dnum fourEndpointMarginSelectionProduct e625Gprod
  rw [Fin.prod_univ_four, Fin.prod_univ_four]
  rfl

private lemma e625Dden_slice (n alpha : Nat) (hAlpha : 5 < alpha) (a b c t : ℕ) :
    e625Dden n alpha hAlpha ![a, b, c, t]
      = a.factorial * b.factorial * c.factorial * t.factorial *
        n.descFactorial (fourEndpointSize alpha hAlpha 0 * a +
          fourEndpointSize alpha hAlpha 1 * b + fourEndpointSize alpha hAlpha 2 * c +
          fourEndpointSize alpha hAlpha 3 * t) := by
  unfold e625Dden fourEndpointMarginFactorialProduct fourEndpointMarginMass
  rw [Fin.prod_univ_four, Fin.sum_univ_four]
  rfl

private lemma e625_Gnat_three_eq_one (alpha : Nat) (hAlpha : 5 < alpha)
    (hu3 : fourEndpointSize alpha hAlpha 3 = 1) :
    e625Gnat alpha hAlpha 3 = 1 := by
  unfold e625Gnat e625Gt
  rw [hu3]
  simp [localSignRewardNat]

private lemma e625_slice_mono (n alpha : Nat) (hAlpha : 5 < alpha)
    (k : ColoringProfile (alpha + 1)) (hu3 : fourEndpointSize alpha hAlpha 3 = 1)
    (a b c : ℕ)
    (hmn : fourEndpointSize alpha hAlpha 0 * a + fourEndpointSize alpha hAlpha 1 * b +
      fourEndpointSize alpha hAlpha 2 * c + fourEndpointMultiplicity alpha hAlpha k 3 ≤ n)
    (t s : ℕ) (hts : t ≤ s) (hsN : s ≤ fourEndpointMultiplicity alpha hAlpha k 3) :
    (((fourEndpointMultiplicity alpha hAlpha k 3).choose t : ℕ) : ENNReal) *
        fourEndpointD n alpha hAlpha k ![a, b, c, s]
      ≤ (((fourEndpointMultiplicity alpha hAlpha k 3).choose s : ℕ) : ENNReal) *
        fourEndpointD n alpha hAlpha k ![a, b, c, t] := by
  set N := fourEndpointMultiplicity alpha hAlpha k 3 with hN
  set m := fourEndpointSize alpha hAlpha 0 * a + fourEndpointSize alpha hAlpha 1 * b +
    fourEndpointSize alpha hAlpha 2 * c with hm
  have hG3 : e625Gnat alpha hAlpha 3 = 1 := e625_Gnat_three_eq_one alpha hAlpha hu3
  have hdenpos : ∀ x, x ≤ N → e625Dden n alpha hAlpha ![a, b, c, x] ≠ 0 := by
    intro x hx
    rw [e625Dden_slice, hu3, one_mul, ← hm]
    have hdesc : n.descFactorial (m + x) ≠ 0 := by
      have : ¬ n < m + x := by omega
      simp only [ne_eq, Nat.descFactorial_eq_zero_iff_lt]
      exact this
    exact Nat.mul_ne_zero (by positivity) hdesc
  rw [e625_D_eq n alpha hAlpha k ![a, b, c, s], e625_D_eq n alpha hAlpha k ![a, b, c, t],
    ← mul_div_assoc, ← mul_div_assoc,
    e625_div_le_div_iff _ _ _ _ (hdenpos s hsN) (hdenpos t (le_trans hts hsN))]
  have hbase : N.descFactorial s * n.descFactorial (m + t)
      ≤ N.descFactorial t * n.descFactorial (m + s) :=
    e625_desc_shift n m N t s hts hsN (by omega)
  have hnat : N.choose t * e625Dnum alpha hAlpha k ![a, b, c, s] *
        e625Dden n alpha hAlpha ![a, b, c, t]
      ≤ N.choose s * e625Dnum alpha hAlpha k ![a, b, c, t] *
        e625Dden n alpha hAlpha ![a, b, c, s] := by
    rw [e625Dnum_slice, e625Dnum_slice, e625Dden_slice, e625Dden_slice]
    simp only [hG3, hu3, one_pow, mul_one, one_mul, ← hm, ← hN]
    exact e625_cross_nat _ _ _ _ _ _ _ _ _ _ _
      (Nat.descFactorial_eq_factorial_mul_choose N s)
      (Nat.descFactorial_eq_factorial_mul_choose N t) hbase
  exact_mod_cast hnat


/-! ### The one-coordinate descent and the box bound -/

private lemma e625_inner_bound (n alpha : Nat) (hAlpha : 5 < alpha)
    (k : ColoringProfile (alpha + 1)) (hu3 : fourEndpointSize alpha hAlpha 3 = 1)
    (a b c : ℕ)
    (hmn : fourEndpointSize alpha hAlpha 0 * a + fourEndpointSize alpha hAlpha 1 * b +
      fourEndpointSize alpha hAlpha 2 * c + fourEndpointMultiplicity alpha hAlpha k 3 ≤ n) :
    ∑ t ∈ Finset.range (fourEndpointMultiplicity alpha hAlpha k 3 + 1),
        fourEndpointD n alpha hAlpha k ![a, b, c, t] * e625A n alpha hAlpha 3 ^ t
      ≤ fourEndpointFusedRowMax n alpha hAlpha ^
          (fourEndpointMultiplicity alpha hAlpha k 3) *
        ∑ t ∈ Finset.range (fourEndpointMultiplicity alpha hAlpha k 3 + 1),
          fourEndpointD n alpha hAlpha k ![a, b, c, t] := by
  classical
  set N := fourEndpointMultiplicity alpha hAlpha k 3 with hN
  set R := fourEndpointFusedRowMax n alpha hAlpha with hRdef
  set A := e625A n alpha hAlpha 3 with hAdef
  have hR1 : (1 : ENNReal) ≤ R := e625_one_le_rowMax n alpha hAlpha
  have hRN : (1 : ENNReal) ≤ R ^ N := one_le_pow₀ hR1
  by_cases hA : A ≤ 1
  · calc ∑ t ∈ Finset.range (N + 1), fourEndpointD n alpha hAlpha k ![a, b, c, t] * A ^ t
        ≤ ∑ t ∈ Finset.range (N + 1), fourEndpointD n alpha hAlpha k ![a, b, c, t] := by
          refine Finset.sum_le_sum fun t _ => ?_
          calc fourEndpointD n alpha hAlpha k ![a, b, c, t] * A ^ t
              ≤ fourEndpointD n alpha hAlpha k ![a, b, c, t] * 1 :=
                mul_le_mul_right (pow_le_one₀ zero_le hA) _
            _ = fourEndpointD n alpha hAlpha k ![a, b, c, t] := mul_one _
      _ = 1 * ∑ t ∈ Finset.range (N + 1), fourEndpointD n alpha hAlpha k ![a, b, c, t] :=
          (one_mul _).symm
      _ ≤ R ^ N * ∑ t ∈ Finset.range (N + 1),
            fourEndpointD n alpha hAlpha k ![a, b, c, t] := mul_le_mul_left hRN _
  · push Not at hA
    have hA1 : (1 : ENNReal) ≤ A := le_of_lt hA
    have hmono : ∀ t s, t ≤ s → s ≤ N →
        (((N.choose t : ℕ) : ENNReal)) * fourEndpointD n alpha hAlpha k ![a, b, c, s]
          ≤ (((N.choose s : ℕ) : ENNReal)) * fourEndpointD n alpha hAlpha k ![a, b, c, t] :=
      fun t s hts hsN => e625_slice_mono n alpha hAlpha k hu3 a b c hmn t s hts hsN
    have hcheb := e625_cheb N (fun t => (((N.choose t : ℕ) : ENNReal)))
      (fun t => fourEndpointD n alpha hAlpha k ![a, b, c, t]) A hA1 hmono
    rw [e625_sum_choose_cast, e625_sum_choose_pow] at hcheb
    have hstep : (1 + A) ^ N ≤ (2 * R) ^ N := by
      have := e625_one_add_A_le n alpha hAlpha 3
      exact pow_le_pow_left this N
    have h2 : (2 : ENNReal) ^ N *
          ∑ t ∈ Finset.range (N + 1), fourEndpointD n alpha hAlpha k ![a, b, c, t] * A ^ t
        ≤ (2 : ENNReal) ^ N * (R ^ N *
          ∑ t ∈ Finset.range (N + 1), fourEndpointD n alpha hAlpha k ![a, b, c, t]) := by
      calc (2 : ENNReal) ^ N *
            ∑ t ∈ Finset.range (N + 1), fourEndpointD n alpha hAlpha k ![a, b, c, t] * A ^ t
          ≤ (1 + A) ^ N *
            ∑ t ∈ Finset.range (N + 1), fourEndpointD n alpha hAlpha k ![a, b, c, t] := hcheb
        _ ≤ (2 * R) ^ N *
            ∑ t ∈ Finset.range (N + 1), fourEndpointD n alpha hAlpha k ![a, b, c, t] :=
              mul_le_mul_left hstep _
        _ = (2 : ENNReal) ^ N * (R ^ N *
            ∑ t ∈ Finset.range (N + 1), fourEndpointD n alpha hAlpha k ![a, b, c, t]) := by
              rw [mul_pow, mul_assoc]
    exact (ENNReal.mul_le_mul_iff_right (by positivity)
      (by exact ENNReal.pow_ne_top (by norm_num))).mp h2

private lemma e625_size_two_le (alpha : Nat) (hAlpha : 5 < alpha) (i : Fin 4)
    (hi : i.val ≤ 2) : 2 ≤ fourEndpointSize alpha hAlpha i := by
  rw [e625_size_eq]
  omega


private lemma e625_box_bound (n alpha : Nat) (hAlpha : 5 < alpha)
    (k : ColoringProfile (alpha + 1))
    (hkn : fourEndpointMarginMass alpha hAlpha
      (fourEndpointMultiplicity alpha hAlpha k) ≤ n) :
    (∑ r ∈ partialSubprofileBox (fourEndpointMultiplicity alpha hAlpha k),
        fourEndpointD n alpha hAlpha k r * ∏ i : Fin 4, (e625A n alpha hAlpha i) ^ r i)
      ≤ (fourEndpointFusedRowMax n alpha hAlpha) ^
          (∑ i : Fin 4, fourEndpointMultiplicity alpha hAlpha k i) *
        ∑ r ∈ partialSubprofileBox (fourEndpointMultiplicity alpha hAlpha k),
          fourEndpointD n alpha hAlpha k r := by
  classical
  have hR1 : (1 : ENNReal) ≤ fourEndpointFusedRowMax n alpha hAlpha :=
    e625_one_le_rowMax n alpha hAlpha
  by_cases hu3 : 2 ≤ fourEndpointSize alpha hAlpha 3
  · -- every charged row sum is already dominated by the row maximum
    have hAle : ∀ i : Fin 4, e625A n alpha hAlpha i ≤ fourEndpointFusedRowMax n alpha hAlpha := by
      intro i
      refine e625_A_le_rowMax n alpha hAlpha i ?_
      rcases Nat.lt_or_ge i.val 3 with h | h
      · exact e625_size_two_le alpha hAlpha i (by omega)
      · have hi3 : i = 3 := Fin.ext (by omega)
        rw [hi3]
        exact hu3
    calc (∑ r ∈ partialSubprofileBox (fourEndpointMultiplicity alpha hAlpha k),
          fourEndpointD n alpha hAlpha k r * ∏ i : Fin 4, (e625A n alpha hAlpha i) ^ r i)
        ≤ ∑ r ∈ partialSubprofileBox (fourEndpointMultiplicity alpha hAlpha k),
            (fourEndpointFusedRowMax n alpha hAlpha) ^
              (∑ i : Fin 4, fourEndpointMultiplicity alpha hAlpha k i) *
            fourEndpointD n alpha hAlpha k r := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hrle : ∀ i, r i ≤ fourEndpointMultiplicity alpha hAlpha k i :=
            mem_partialSubprofileBox.mp hr
          have hprod : ∏ i : Fin 4, (e625A n alpha hAlpha i) ^ r i
              ≤ (fourEndpointFusedRowMax n alpha hAlpha) ^
                (∑ i : Fin 4, fourEndpointMultiplicity alpha hAlpha k i) := by
            calc ∏ i : Fin 4, (e625A n alpha hAlpha i) ^ r i
                ≤ ∏ i : Fin 4, (fourEndpointFusedRowMax n alpha hAlpha) ^ r i :=
                  Finset.prod_le_prod fun i _ => pow_le_pow_left (hAle i) _
              _ = (fourEndpointFusedRowMax n alpha hAlpha) ^ (∑ i : Fin 4, r i) :=
                  Finset.prod_pow_eq_pow_sum _ _ _
              _ ≤ (fourEndpointFusedRowMax n alpha hAlpha) ^
                    (∑ i : Fin 4, fourEndpointMultiplicity alpha hAlpha k i) :=
                  pow_le_pow_right₀ hR1 (Finset.sum_le_sum fun i _ => hrle i)
          rw [mul_comm (fourEndpointD n alpha hAlpha k r)]
          exact mul_le_mul_left hprod _
      _ = (fourEndpointFusedRowMax n alpha hAlpha) ^
            (∑ i : Fin 4, fourEndpointMultiplicity alpha hAlpha k i) *
          ∑ r ∈ partialSubprofileBox (fourEndpointMultiplicity alpha hAlpha k),
            fourEndpointD n alpha hAlpha k r := (Finset.mul_sum _ _ _).symm
  · -- the unit-size endpoint type carries a genuine transport charge
    have hu3' : fourEndpointSize alpha hAlpha 3 = 1 := by
      have h3 := e625_size_eq alpha hAlpha 3
      have hv : ((3 : Fin 4) : ℕ) = 3 := rfl
      rw [hv] at h3
      omega
    have hmass : fourEndpointMarginMass alpha hAlpha
        (fourEndpointMultiplicity alpha hAlpha k)
        = fourEndpointSize alpha hAlpha 0 * fourEndpointMultiplicity alpha hAlpha k 0 +
          fourEndpointSize alpha hAlpha 1 * fourEndpointMultiplicity alpha hAlpha k 1 +
          fourEndpointSize alpha hAlpha 2 * fourEndpointMultiplicity alpha hAlpha k 2 +
          fourEndpointMultiplicity alpha hAlpha k 3 := by
      unfold fourEndpointMarginMass
      rw [Fin.sum_univ_four, hu3', one_mul]
    rw [e625_box_split (fourEndpointMultiplicity alpha hAlpha k)
        (fun r => fourEndpointD n alpha hAlpha k r *
          ∏ i : Fin 4, (e625A n alpha hAlpha i) ^ r i),
      e625_box_split (fourEndpointMultiplicity alpha hAlpha k)
        (fun r => fourEndpointD n alpha hAlpha k r)]
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
      Finset.sum_le_sum fun c hc => ?_
    rw [← Finset.mul_sum]
    have ha' : a ≤ fourEndpointMultiplicity alpha hAlpha k 0 := by
      have := Finset.mem_range.mp ha; omega
    have hb' : b ≤ fourEndpointMultiplicity alpha hAlpha k 1 := by
      have := Finset.mem_range.mp hb; omega
    have hc' : c ≤ fourEndpointMultiplicity alpha hAlpha k 2 := by
      have := Finset.mem_range.mp hc; omega
    have hmn : fourEndpointSize alpha hAlpha 0 * a + fourEndpointSize alpha hAlpha 1 * b +
        fourEndpointSize alpha hAlpha 2 * c + fourEndpointMultiplicity alpha hAlpha k 3 ≤ n := by
      refine le_trans ?_ (hmass ▸ hkn)
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_left _ ha') (Nat.mul_le_mul_left _ hb'))
        (Nat.mul_le_mul_left _ hc')) (le_refl _)
    have hprodeq : ∀ t : ℕ, ∏ i : Fin 4, (e625A n alpha hAlpha i) ^ (![a, b, c, t] i)
        = (e625A n alpha hAlpha 0 ^ a * e625A n alpha hAlpha 1 ^ b *
            e625A n alpha hAlpha 2 ^ c) * e625A n alpha hAlpha 3 ^ t := by
      intro t
      rw [Fin.prod_univ_four]
      rfl
    have hsumK : a + b + c + fourEndpointMultiplicity alpha hAlpha k 3
        ≤ ∑ i : Fin 4, fourEndpointMultiplicity alpha hAlpha k i := by
      rw [Fin.sum_univ_four]
      omega
    calc ∑ t ∈ Finset.range (fourEndpointMultiplicity alpha hAlpha k 3 + 1),
          fourEndpointD n alpha hAlpha k ![a, b, c, t] *
            ∏ i : Fin 4, (e625A n alpha hAlpha i) ^ (![a, b, c, t] i)
        = (e625A n alpha hAlpha 0 ^ a * e625A n alpha hAlpha 1 ^ b *
            e625A n alpha hAlpha 2 ^ c) *
          ∑ t ∈ Finset.range (fourEndpointMultiplicity alpha hAlpha k 3 + 1),
            fourEndpointD n alpha hAlpha k ![a, b, c, t] * e625A n alpha hAlpha 3 ^ t := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [hprodeq t]
          ring
      _ ≤ (e625A n alpha hAlpha 0 ^ a * e625A n alpha hAlpha 1 ^ b *
            e625A n alpha hAlpha 2 ^ c) *
          ((fourEndpointFusedRowMax n alpha hAlpha) ^
              (fourEndpointMultiplicity alpha hAlpha k 3) *
            ∑ t ∈ Finset.range (fourEndpointMultiplicity alpha hAlpha k 3 + 1),
              fourEndpointD n alpha hAlpha k ![a, b, c, t]) :=
          mul_le_mul_right (e625_inner_bound n alpha hAlpha k hu3' a b c hmn) _
      _ ≤ ((fourEndpointFusedRowMax n alpha hAlpha) ^ a *
            (fourEndpointFusedRowMax n alpha hAlpha) ^ b *
            (fourEndpointFusedRowMax n alpha hAlpha) ^ c) *
          ((fourEndpointFusedRowMax n alpha hAlpha) ^
              (fourEndpointMultiplicity alpha hAlpha k 3) *
            ∑ t ∈ Finset.range (fourEndpointMultiplicity alpha hAlpha k 3 + 1),
              fourEndpointD n alpha hAlpha k ![a, b, c, t]) := by
          have h0 := e625_A_le_rowMax n alpha hAlpha 0
            (e625_size_two_le alpha hAlpha 0 (by norm_num))
          have h1 := e625_A_le_rowMax n alpha hAlpha 1
            (e625_size_two_le alpha hAlpha 1 (by norm_num))
          have h2 := e625_A_le_rowMax n alpha hAlpha 2
            (e625_size_two_le alpha hAlpha 2 (by norm_num))
          exact mul_le_mul_left (mul_le_mul' (mul_le_mul'
            (pow_le_pow_left h0 a) (pow_le_pow_left h1 b)) (pow_le_pow_left h2 c)) _
      _ = (fourEndpointFusedRowMax n alpha hAlpha) ^
            (a + b + c + fourEndpointMultiplicity alpha hAlpha k 3) *
          ∑ t ∈ Finset.range (fourEndpointMultiplicity alpha hAlpha k 3 + 1),
            fourEndpointD n alpha hAlpha k ![a, b, c, t] := by
          rw [pow_add, pow_add, pow_add]
          ring
      _ ≤ (fourEndpointFusedRowMax n alpha hAlpha) ^
            (∑ i : Fin 4, fourEndpointMultiplicity alpha hAlpha k i) *
          ∑ t ∈ Finset.range (fourEndpointMultiplicity alpha hAlpha k 3 + 1),
            fourEndpointD n alpha hAlpha k ![a, b, c, t] :=
          mul_le_mul_left (pow_le_pow_right₀ hR1 hsumK) _

private lemma e625_sum_X_le (n alpha : Nat) (hAlpha : 5 < alpha)
    (k : ColoringProfile (alpha + 1))
    (hkn : fourEndpointMarginMass alpha hAlpha
      (fourEndpointMultiplicity alpha hAlpha k) ≤ n)
    (S : Finset FourEndpointFullTable) :
    ∑ L ∈ S, e625X n alpha hAlpha k L ≤
      (fourEndpointFusedRowMax n alpha hAlpha) ^
          (∑ i : Fin 4, fourEndpointMultiplicity alpha hAlpha k i) *
        ∑ r ∈ partialSubprofileBox (fourEndpointMultiplicity alpha hAlpha k),
          fourEndpointD n alpha hAlpha k r := by
  classical
  set box := partialSubprofileBox (fourEndpointMultiplicity alpha hAlpha k) with hbox
  set g : FourEndpointFullTable → (Fin 4 → ℕ) :=
    fun L => (fun i => fourEndpointRowMargin L i) with hg
  have hfilter : ∑ L ∈ S with g L ∈ box, e625X n alpha hAlpha k L
      = ∑ L ∈ S, e625X n alpha hAlpha k L := by
    refine Finset.sum_filter_of_ne ?_
    intro L _ hne
    by_contra hnb
    refine hne ?_
    have : fourEndpointD n alpha hAlpha k (g L) = 0 := by
      refine e625_D_zero_of_not_box n alpha hAlpha k _ ?_
      intro hcon
      exact hnb (by rw [hbox, mem_partialSubprofileBox]; exact hcon)
    unfold e625X
    rw [hg] at this
    rw [this, zero_mul, zero_mul]
  rw [← hfilter]
  have hmaps : ∀ L ∈ S.filter (fun L => g L ∈ box), g L ∈ box := by
    intro L hL
    exact (Finset.mem_filter.mp hL).2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun L => e625X n alpha hAlpha k L)]
  refine le_trans (Finset.sum_le_sum (fun r _ => ?_)) (e625_box_bound n alpha hAlpha k hkn)
  have hcongr : ∀ L ∈ (S.filter (fun L => g L ∈ box)).filter (fun L => g L = r),
      e625X n alpha hAlpha k L
        = fourEndpointD n alpha hAlpha k r * ((e625Mult L : ENNReal) *
            ∏ i : Fin 4, ∏ j : Fin 4, (e625Kern n alpha hAlpha i j) ^ L.toFun i j) := by
    intro L hL
    have hgr : (fun i => fourEndpointRowMargin L i) = r := (Finset.mem_filter.mp hL).2
    unfold e625X
    rw [hgr, mul_assoc]
  rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
  refine mul_le_mul_right (e625_rowgroup n alpha hAlpha r _ ?_) _
  intro L hL i
  have hgr : (fun i => fourEndpointRowMargin L i) = r := (Finset.mem_filter.mp hL).2
  exact congrFun hgr i

/-- The general finite-set form of the target statement. -/
private lemma e625_main (n alpha : Nat) (hAlpha : 5 < alpha)
    (k : ColoringProfile (alpha + 1)) (T : Finset FourEndpointFullTable) :
    (∑ L ∈ T, fourEndpointW n alpha hAlpha k L *
        ∏ i : Fin 4, ∏ j : Fin 4,
          (fourEndpointThreeQuarterDeficitFactor n alpha hAlpha i j) ^ L.toFun i j) ≤
      (fourEndpointFusedRowMax n alpha hAlpha) ^
          (∑ i : Fin 4, fourEndpointMultiplicity alpha hAlpha k i) *
        ∑ r ∈ partialSubprofileBox (fourEndpointMultiplicity alpha hAlpha k),
          fourEndpointD n alpha hAlpha k r := by
  classical
  by_cases hkn : fourEndpointMarginMass alpha hAlpha
      (fourEndpointMultiplicity alpha hAlpha k) ≤ n
  · -- finite branch
    have hstep : ∀ L ∈ T, 2 * (fourEndpointW n alpha hAlpha k L *
        ∏ i : Fin 4, ∏ j : Fin 4,
          (fourEndpointThreeQuarterDeficitFactor n alpha hAlpha i j) ^ L.toFun i j)
      ≤ e625X n alpha hAlpha k L + e625X n alpha hAlpha k (e625Tr L) :=
      fun L _ => e625_table_amgm n alpha hAlpha k hkn L
    have htr : ∑ L ∈ T, e625X n alpha hAlpha k (e625Tr L)
        = ∑ L ∈ T.image e625Tr, e625X n alpha hAlpha k L := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      have : a.toFun = b.toFun := by
        funext i j
        have := congrArg (fun M => M.toFun j i) hab
        simpa [e625Tr] using this
      exact FourEndpointFullTable.ext this
    have hsum : 2 * (∑ L ∈ T, fourEndpointW n alpha hAlpha k L *
        ∏ i : Fin 4, ∏ j : Fin 4,
          (fourEndpointThreeQuarterDeficitFactor n alpha hAlpha i j) ^ L.toFun i j)
        ≤ 2 * ((fourEndpointFusedRowMax n alpha hAlpha) ^
          (∑ i : Fin 4, fourEndpointMultiplicity alpha hAlpha k i) *
        ∑ r ∈ partialSubprofileBox (fourEndpointMultiplicity alpha hAlpha k),
          fourEndpointD n alpha hAlpha k r) := by
      calc 2 * (∑ L ∈ T, fourEndpointW n alpha hAlpha k L *
            ∏ i : Fin 4, ∏ j : Fin 4,
              (fourEndpointThreeQuarterDeficitFactor n alpha hAlpha i j) ^ L.toFun i j)
          = ∑ L ∈ T, 2 * (fourEndpointW n alpha hAlpha k L *
            ∏ i : Fin 4, ∏ j : Fin 4,
              (fourEndpointThreeQuarterDeficitFactor n alpha hAlpha i j) ^ L.toFun i j) := by
            rw [Finset.mul_sum]
        _ ≤ ∑ L ∈ T, (e625X n alpha hAlpha k L + e625X n alpha hAlpha k (e625Tr L)) :=
            Finset.sum_le_sum hstep
        _ = (∑ L ∈ T, e625X n alpha hAlpha k L) +
              ∑ L ∈ T.image e625Tr, e625X n alpha hAlpha k L := by
            rw [Finset.sum_add_distrib, htr]
        _ ≤ ((fourEndpointFusedRowMax n alpha hAlpha) ^
              (∑ i : Fin 4, fourEndpointMultiplicity alpha hAlpha k i) *
            ∑ r ∈ partialSubprofileBox (fourEndpointMultiplicity alpha hAlpha k),
              fourEndpointD n alpha hAlpha k r) +
            ((fourEndpointFusedRowMax n alpha hAlpha) ^
              (∑ i : Fin 4, fourEndpointMultiplicity alpha hAlpha k i) *
            ∑ r ∈ partialSubprofileBox (fourEndpointMultiplicity alpha hAlpha k),
              fourEndpointD n alpha hAlpha k r) :=
            add_le_add (e625_sum_X_le n alpha hAlpha k hkn T)
              (e625_sum_X_le n alpha hAlpha k hkn _)
        _ = 2 * ((fourEndpointFusedRowMax n alpha hAlpha) ^
              (∑ i : Fin 4, fourEndpointMultiplicity alpha hAlpha k i) *
            ∑ r ∈ partialSubprofileBox (fourEndpointMultiplicity alpha hAlpha k),
              fourEndpointD n alpha hAlpha k r) := by ring
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp hsum
  · -- infinite branch
    have hmem : fourEndpointMultiplicity alpha hAlpha k ∈
        partialSubprofileBox (fourEndpointMultiplicity alpha hAlpha k) := by
      simp [mem_partialSubprofileBox, IsPartialSubprofile]
    have hle : fourEndpointD n alpha hAlpha k (fourEndpointMultiplicity alpha hAlpha k) ≤
        ∑ r ∈ partialSubprofileBox (fourEndpointMultiplicity alpha hAlpha k),
          fourEndpointD n alpha hAlpha k r :=
      Finset.single_le_sum (f := fun r => fourEndpointD n alpha hAlpha k r)
        (fun _ _ => zero_le) hmem
    have htop : ∑ r ∈ partialSubprofileBox (fourEndpointMultiplicity alpha hAlpha k),
        fourEndpointD n alpha hAlpha k r = ⊤ := by
      rw [← top_le_iff]
      exact (e625_D_top_of_lt n alpha hAlpha k hkn) ▸ hle
    rw [htop]
    have hR : (fourEndpointFusedRowMax n alpha hAlpha) ^
        (∑ i : Fin 4, fourEndpointMultiplicity alpha hAlpha k i) ≠ 0 := by
      have := e625_one_le_rowMax n alpha hAlpha
      exact pow_ne_zero _ (by rintro h; rw [h] at this; simp at this)
    rw [ENNReal.mul_top hR]
    exact le_top

/-- The realized-table deficit product is absorbed directly into the endpoint
transport kernel, leaving only a finite fused row maximum and the existing
one-sided diagonal-margin sum. -/
theorem sum_fourEndpointRealized_W_mul_threeQuarterProduct_le_fusedRowMax
    (n alpha : Nat) (hAlpha : 5 < alpha)
    (k : ColoringProfile (alpha + 1)) :
    (∑ L : ↥(fourEndpointRealizedFullTables alpha hAlpha k),
      fourEndpointW n alpha hAlpha k L.val *
        ∏ i : Fin 4, ∏ j : Fin 4,
          (fourEndpointThreeQuarterDeficitFactor n alpha hAlpha i j) ^
            L.val.toFun i j) ≤
      (fourEndpointFusedRowMax n alpha hAlpha) ^
          (∑ i : Fin 4, fourEndpointMultiplicity alpha hAlpha k i) *
        ∑ r ∈ partialSubprofileBox
            (fourEndpointMultiplicity alpha hAlpha k),
          fourEndpointD n alpha hAlpha k r := by
  rw [Finset.sum_coe_sort (fourEndpointRealizedFullTables alpha hAlpha k)
    (fun L => fourEndpointW n alpha hAlpha k L *
      ∏ i : Fin 4, ∏ j : Fin 4,
        (fourEndpointThreeQuarterDeficitFactor n alpha hAlpha i j) ^ L.toFun i j)]
  exact e625_main n alpha hAlpha k (fourEndpointRealizedFullTables alpha hAlpha k)

end

end Erdos625

end

end Papers.erdos_625
