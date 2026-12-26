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

/-!
# Fused weighted endpoint row sum

This module defines the exact fused endpoint row sum.  The final asymptotic
estimate for its maximum is proved downstream.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open scoped BigOperators ENNReal

noncomputable section


/-- Type-preserving geometric deficit factor for one endpoint cell. -/
def fourEndpointThreeQuarterDeficitFactor
    (n alpha : Nat) (hAlpha : 5 < alpha) (i j : Fin 4) : ENNReal :=
  1 + 2 * threeQuarterHighCellBase n
    (fourEndpointOverlapSize alpha hAlpha i j)

/-- Product of the type-preserving deficit factor and endpoint transport
kernel for one cell. -/
def fourEndpointFusedKernel
    (n alpha : Nat) (hAlpha : 5 < alpha) (i j : Fin 4) : ENNReal :=
  fourEndpointThreeQuarterDeficitFactor n alpha hAlpha i j *
    ENNReal.ofReal (fourEndpointQ n alpha hAlpha i j)

/-- One row sum of the fused four-by-four endpoint kernel. -/
def fourEndpointFusedRowSum
    (n alpha : Nat) (hAlpha : 5 < alpha) (i : Fin 4) : ENNReal :=
  ∑ j : Fin 4, fourEndpointFusedKernel n alpha hAlpha i j

/-- Maximum of the four fused endpoint-kernel row sums. -/
def fourEndpointFusedRowMax
    (n alpha : Nat) (hAlpha : 5 < alpha) : ENNReal :=
  Finset.univ.sup fun i : Fin 4 =>
    fourEndpointFusedRowSum n alpha hAlpha i

namespace Section8FusedWeightedEndpointRowSumAux

/-- Indicator that an endpoint size is degenerate (at most one). -/
def e625Ind (x : ℕ) : ℕ := if x ≤ 1 then 1 else 0

lemma e625_size_eq (alpha : Nat) (hAlpha : 5 < alpha) (i : Fin 4) :
    fourEndpointSize alpha hAlpha i = alpha - 2 - i.val := by
  unfold fourEndpointSize fourEndpointCoordinate fourDeficitCoordinate
  simp [fourDeficit]
  omega

lemma e625_signReward_pow (x : ℕ) :
    2 * (localSignRewardNat x * 2 ^ e625Ind x) = 2 ^ (x.choose 2 + 2 * e625Ind x) := by
  rcases Nat.lt_or_ge x 3 with hx | hx
  · interval_cases x <;> norm_num [localSignRewardNat, e625Ind]
  · have h1 : 1 ≤ x.choose 2 := by
      have h := Nat.choose_le_choose 2 hx
      norm_num at h
      omega
    have hind : e625Ind x = 0 := by
      simp only [e625Ind, ite_eq_right (by omega : ¬ x ≤ 1)]
    simp only [localSignRewardNat, ite_eq_left hx, hind, mul_zero, pow_zero, mul_one, add_zero]
    rw [← pow_succ']
    congr 1
    omega

lemma e625_choose_two_add (u d : ℕ) :
    (u + d).choose 2 = u.choose 2 + d * u + d.choose 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [Nat.add_succ, Nat.choose_succ_succ]
      simp only [Nat.choose_one_right]
      rw [ih]
      have hd : (d + 1).choose 2 = d + d.choose 2 := by
        rw [Nat.choose_succ_succ]
        simp
      rw [hd]
      simp only [Nat.add_mul, one_mul]
      omega

/-- Corrected diagonal-factor transport, valid for all sizes (no `8 < alpha`). -/
lemma e625_diag_ratio (u v : ℕ) (h : u ≤ v) :
    (v.factorial * localSignRewardNat v) * 2 ^ e625Ind u
      = (u.factorial * localSignRewardNat u) * v.descFactorial (v - u)
          * 2 ^ ((v - u) * u + (v - u).choose 2) * 2 ^ e625Ind v := by
  obtain ⟨d, rfl⟩ : ∃ d, v = u + d := ⟨v - u, by omega⟩
  have hd : u + d - u = d := by omega
  rw [hd]
  have hfac : u.factorial * (u + d).descFactorial d = (u + d).factorial := by
    simpa using Nat.factorial_mul_descFactorial (show d ≤ u + d by omega)
  have hch := e625_choose_two_add u d
  -- reduce to the sign-reward exponent identity
  have key : localSignRewardNat (u + d) * 2 ^ e625Ind u
      = localSignRewardNat u * 2 ^ (d * u + d.choose 2) * 2 ^ e625Ind (u + d) := by
    have h1 := e625_signReward_pow (u + d)
    have h2 := e625_signReward_pow u
    have hmul : (2 * 2 ^ e625Ind u * 2 ^ e625Ind (u+d)) *
          (localSignRewardNat (u + d) * 2 ^ e625Ind u)
        = (2 * 2 ^ e625Ind u * 2 ^ e625Ind (u+d)) *
          (localSignRewardNat u * 2 ^ (d * u + d.choose 2) * 2 ^ e625Ind (u + d)) := by
      calc (2 * 2 ^ e625Ind u * 2 ^ e625Ind (u+d)) *
            (localSignRewardNat (u + d) * 2 ^ e625Ind u)
          = (2 * (localSignRewardNat (u+d) * 2 ^ e625Ind (u+d))) *
              (2 ^ e625Ind u * 2 ^ e625Ind u) := by ring
        _ = 2 ^ ((u+d).choose 2 + 2 * e625Ind (u+d)) * (2 ^ e625Ind u * 2 ^ e625Ind u) := by
              rw [h1]
        _ = 2 ^ ((u+d).choose 2 + 2 * e625Ind (u+d) + (e625Ind u + e625Ind u)) := by
              rw [← pow_add, ← pow_add]
        _ = 2 ^ (u.choose 2 + 2 * e625Ind u + (d * u + d.choose 2) +
              (e625Ind (u+d) + e625Ind (u+d))) := by
              congr 1
              omega
        _ = (2 * (localSignRewardNat u * 2 ^ e625Ind u)) *
              (2 ^ (d * u + d.choose 2) * (2 ^ e625Ind (u+d) * 2 ^ e625Ind (u+d))) := by
              rw [h2, ← pow_add, ← pow_add, ← pow_add]
              congr 1
              omega
        _ = (2 * 2 ^ e625Ind u * 2 ^ e625Ind (u+d)) *
              (localSignRewardNat u * 2 ^ (d * u + d.choose 2) * 2 ^ e625Ind (u + d)) := by
              ring
    have hposl : 0 < 2 * 2 ^ e625Ind u * 2 ^ e625Ind (u+d) := by positivity
    exact Nat.eq_of_mul_eq_mul_left hposl hmul
  calc (u + d).factorial * localSignRewardNat (u + d) * 2 ^ e625Ind u
      = ((u.factorial * (u+d).descFactorial d)) * (localSignRewardNat (u+d) * 2 ^ e625Ind u) := by
        rw [hfac]; ring
    _ = (u.factorial * (u+d).descFactorial d) *
          (localSignRewardNat u * 2 ^ (d * u + d.choose 2) * 2 ^ e625Ind (u + d)) := by rw [key]
    _ = u.factorial * localSignRewardNat u * (u+d).descFactorial d *
          2 ^ (d * u + d.choose 2) * 2 ^ e625Ind (u + d) := by ring

/-- Auxiliary definition `e625Gt` (e625 gt). -/
def e625Gt (x : ℕ) : ℕ := x.factorial * localSignRewardNat x

lemma e625_Q_nonneg (n alpha : Nat) (hAlpha : 5 < alpha) (i j : Fin 4) :
    0 ≤ fourEndpointQ n alpha hAlpha i j := by
  unfold fourEndpointQ
  have h1 : (0:ℝ) ≤ Real.rpow ((n + 1 : Nat) : Real) ((fourEndpointDistance i j : Real) / 2) :=
    Real.rpow_nonneg (by positivity) _
  have h2 : (0:ℝ) ≤ Real.sqrt ((fourEndpointUpperSize alpha hAlpha i j).descFactorial
      (fourEndpointDistance i j) : Real) := Real.sqrt_nonneg _
  have h3 : (0:ℝ) ≤ Real.rpow 2
      (-((fourEndpointDistance i j * fourEndpointLowerSize alpha hAlpha i j +
        (fourEndpointDistance i j).choose 2 : Nat) : Real) / 2) := Real.rpow_nonneg (by norm_num) _
  positivity

lemma e625_rpow_sq (x c : ℝ) (hx : 0 < x) :
    (Real.rpow x c) ^ 2 = Real.rpow x (2 * c) := by
  have h := Real.rpow_add hx c c
  rw [pow_two, show (2:ℝ) * c = c + c by ring]
  exact h.symm

lemma e625_Q_sq_real (n alpha : Nat) (hAlpha : 5 < alpha) (i j : Fin 4) :
    (fourEndpointQ n alpha hAlpha i j) ^ 2 *
        ((((fourEndpointDistance i j).factorial ^ 2 *
            2 ^ (fourEndpointDistance i j * fourEndpointLowerSize alpha hAlpha i j +
              (fourEndpointDistance i j).choose 2) : ℕ) : Real))
      = (((n + 1) ^ (fourEndpointDistance i j) *
          (fourEndpointUpperSize alpha hAlpha i j).descFactorial
            (fourEndpointDistance i j) : ℕ) : Real) := by
  set d := fourEndpointDistance i j with hd
  set e := d * fourEndpointLowerSize alpha hAlpha i j + d.choose 2 with he
  set U := (fourEndpointUpperSize alpha hAlpha i j).descFactorial d with hU
  set A := Real.rpow ((n + 1 : Nat) : Real) ((d : Real) / 2) with hA0
  set B := Real.sqrt ((U : Nat) : Real) with hB0
  set C := ((d.factorial : Nat) : Real) with hC0
  set D := Real.rpow 2 (-((e : Nat) : Real) / 2) with hD0
  have hnpos : (0:ℝ) < ((n + 1 : Nat) : Real) := by positivity
  have hA : A ^ 2 = ((n + 1 : Nat) : Real) ^ d := by
    rw [hA0, e625_rpow_sq _ _ hnpos, show (2 : Real) * ((d : Real) / 2) = (d : Real) by ring]
    exact Real.rpow_natCast _ d
  have hB : B ^ 2 = (U : Real) := Real.sq_sqrt (by positivity)
  have hD : D ^ 2 * ((2:Real) ^ e) = 1 := by
    rw [hD0, e625_rpow_sq _ _ (by norm_num : (0:ℝ) < 2),
      show (2 : Real) * (-((e : Nat) : Real) / 2) = -((e : Nat) : Real) by ring,
      show Real.rpow 2 (-((e : Nat) : Real)) = (Real.rpow 2 ((e : Nat) : Real))⁻¹ from
        Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2) _,
      show Real.rpow 2 ((e : Nat) : Real) = (2:Real) ^ e from Real.rpow_natCast _ e]
    field_simp
  have hCne : C ≠ 0 := by
    rw [hC0]
    exact_mod_cast Nat.factorial_ne_zero d
  have hQ : fourEndpointQ n alpha hAlpha i j = A * B / C * D := rfl
  rw [hQ]
  have hcast : ((((d.factorial) ^ 2 * 2 ^ e : ℕ)) : Real) = C ^ 2 * (2:Real) ^ e := by
    rw [hC0]; push_cast; ring
  have hcast2 : (((n + 1) ^ d * U : ℕ) : Real) = ((n+1 : Nat) : Real) ^ d * (U : Real) := by
    push_cast; ring
  rw [hcast, hcast2]
  have expand : (A * B / C * D) ^ 2 * (C ^ 2 * (2:Real) ^ e)
      = (A ^ 2 * B ^ 2) * (D ^ 2 * (2:Real) ^ e) := by
    field_simp
  rw [expand, hA, hB, hD, mul_one]


lemma e625_dist_eq (alpha : Nat) (hAlpha : 5 < alpha) (i j : Fin 4) :
    fourEndpointUpperSize alpha hAlpha i j - fourEndpointLowerSize alpha hAlpha i j
      = fourEndpointDistance i j := by
  have hsize := e625_size_eq alpha hAlpha
  unfold fourEndpointUpperSize fourEndpointLowerSize fourEndpointDistance
  rw [hsize, hsize, Nat.dist_eq_max_sub_min]
  by_cases hij : i.val ≤ j.val
  · have hs : alpha - 2 - j.val ≤ alpha - 2 - i.val := by omega
    rw [max_eq_left hs, min_eq_right hs, max_eq_right hij, min_eq_left hij]
    omega
  · have hji : j.val ≤ i.val := by omega
    have hs : alpha - 2 - i.val ≤ alpha - 2 - j.val := by omega
    rw [max_eq_right hs, min_eq_left hs, max_eq_left hji, min_eq_right hji]
    omega

lemma e625_low_le_up (alpha : Nat) (hAlpha : 5 < alpha) (i j : Fin 4) :
    fourEndpointLowerSize alpha hAlpha i j ≤ fourEndpointUpperSize alpha hAlpha i j := by
  unfold fourEndpointLowerSize fourEndpointUpperSize
  exact min_le_max

/-- The per-cell transport defect: the charge assigned to the row endpoint. -/
def e625Charge (alpha : Nat) (hAlpha : 5 < alpha) (i j : Fin 4) : ℕ :=
  if fourEndpointSize alpha hAlpha i ≤ 1 ∧ 2 ≤ fourEndpointSize alpha hAlpha j then 2 else 1

/-- The total per-cell transport defect. -/
def e625Lam (alpha : Nat) (hAlpha : 5 < alpha) (i j : Fin 4) : ℕ :=
  e625Charge alpha hAlpha i j * e625Charge alpha hAlpha j i

lemma e625_lam_ind (alpha : Nat) (hAlpha : 5 < alpha) (i j : Fin 4) :
    e625Lam alpha hAlpha i j * 2 ^ e625Ind (fourEndpointUpperSize alpha hAlpha i j)
      = 2 ^ e625Ind (fourEndpointLowerSize alpha hAlpha i j) := by
  unfold e625Lam e625Charge e625Ind fourEndpointUpperSize fourEndpointLowerSize
  rcases le_total (fourEndpointSize alpha hAlpha i) (fourEndpointSize alpha hAlpha j) with h | h
  · rw [min_eq_left h, max_eq_right h]; split_ifs <;> simp_all <;> omega
  · rw [min_eq_right h, max_eq_left h]; split_ifs <;> simp_all <;> omega

lemma e625_nat_cell (u v : ℕ) (h : u ≤ v) :
    (e625Gt u * v.choose (v - u)) ^ 2 *
        ((v - u).factorial ^ 2 * 2 ^ ((v - u) * u + (v - u).choose 2)) * 2 ^ e625Ind v
      = e625Gt u * e625Gt v * v.descFactorial (v - u) * 2 ^ e625Ind u := by
  set d := v - u with hd
  have hdesc : v.descFactorial d = d.factorial * v.choose d :=
    Nat.descFactorial_eq_factorial_mul_choose v d
  have hratio := e625_diag_ratio u v h
  rw [← hd] at hratio
  calc (e625Gt u * v.choose d) ^ 2 * (d.factorial ^ 2 * 2 ^ (d * u + d.choose 2)) * 2 ^ e625Ind v
      = (e625Gt u * v.descFactorial d) *
          (e625Gt u * v.descFactorial d * 2 ^ (d * u + d.choose 2) * 2 ^ e625Ind v) := by
        rw [hdesc]; ring
    _ = (e625Gt u * v.descFactorial d) * (e625Gt v * 2 ^ e625Ind u) := by
        have hkey : e625Gt u * v.descFactorial d * 2 ^ (d * u + d.choose 2) * 2 ^ e625Ind v
            = e625Gt v * 2 ^ e625Ind u := by
          unfold e625Gt
          rw [hratio]
        rw [hkey]
    _ = e625Gt u * e625Gt v * v.descFactorial d * 2 ^ e625Ind u := by ring



/-! ### Global architecture -/

/-- Transpose of a full-cell table. -/
def e625Tr (L : FourEndpointFullTable) : FourEndpointFullTable :=
  ⟨fun i j => L.toFun j i⟩

/-- Product over rows of the row multinomial coefficients. -/
def e625Mult (L : FourEndpointFullTable) : ℕ :=
  ∏ i : Fin 4, Nat.multinomial Finset.univ (fun j => L.toFun i j)

/-- The charged fused kernel. -/
def e625Kern (n alpha : Nat) (hAlpha : 5 < alpha) (i j : Fin 4) : ENNReal :=
  (e625Charge alpha hAlpha i j : ENNReal) * fourEndpointFusedKernel n alpha hAlpha i j

/-- The charged row sum. -/
def e625A (n alpha : Nat) (hAlpha : 5 < alpha) (i : Fin 4) : ENNReal :=
  ∑ j : Fin 4, e625Kern n alpha hAlpha i j

/-- The row half of the transported per-table majorant. -/
def e625X (n alpha : Nat) (hAlpha : 5 < alpha) (k : ColoringProfile (alpha + 1))
    (L : FourEndpointFullTable) : ENNReal :=
  fourEndpointD n alpha hAlpha k (fun i => fourEndpointRowMargin L i) *
    (e625Mult L : ENNReal) *
    ∏ i : Fin 4, ∏ j : Fin 4, (e625Kern n alpha hAlpha i j) ^ L.toFun i j

lemma e625_Q_sq_ennreal (n alpha : Nat) (hAlpha : 5 < alpha) (i j : Fin 4) :
    (ENNReal.ofReal (fourEndpointQ n alpha hAlpha i j)) ^ 2 *
        ((((fourEndpointDistance i j).factorial ^ 2 *
            2 ^ (fourEndpointDistance i j * fourEndpointLowerSize alpha hAlpha i j +
              (fourEndpointDistance i j).choose 2) : ℕ) : ENNReal))
      = (((n + 1) ^ (fourEndpointDistance i j) *
          (fourEndpointUpperSize alpha hAlpha i j).descFactorial
            (fourEndpointDistance i j) : ℕ) : ENNReal) := by
  have hQ := e625_Q_sq_real n alpha hAlpha i j
  have hnn := e625_Q_nonneg n alpha hAlpha i j
  have h := congrArg ENNReal.ofReal hQ
  rwa [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hnn,
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast] at h

lemma e625_cell_identity (n alpha : Nat) (hAlpha : 5 < alpha) (i j : Fin 4) :
    (fourEndpointLocalCellFactor alpha hAlpha i j) ^ 2 *
        (((n + 1) ^ (fourEndpointDistance i j) : ℕ) : ENNReal)
      = (e625Lam alpha hAlpha i j : ENNReal) *
          fourEndpointDiagonalLocalFactor alpha hAlpha i *
          fourEndpointDiagonalLocalFactor alpha hAlpha j *
          (ENNReal.ofReal (fourEndpointQ n alpha hAlpha i j)) ^ 2 := by
  have hlu : fourEndpointLowerSize alpha hAlpha i j ≤ fourEndpointUpperSize alpha hAlpha i j :=
    e625_low_le_up alpha hAlpha i j
  have hdist : fourEndpointUpperSize alpha hAlpha i j -
      fourEndpointLowerSize alpha hAlpha i j = fourEndpointDistance i j :=
    e625_dist_eq alpha hAlpha i j
  set d := fourEndpointDistance i j with hdd
  set low := fourEndpointLowerSize alpha hAlpha i j with hlow
  set up := fourEndpointUpperSize alpha hAlpha i j with hup
  have hg : fourEndpointLocalCellFactor alpha hAlpha i j
      = ((e625Gt low * up.choose d : ℕ) : ENNReal) := by
    rw [fourEndpointLocalCellFactor_eq_lowerDiagonal_mul_choose]
    unfold fourEndpointSizeDiagonalFactor e625Gt
    push_cast
    ring
  have hGij : fourEndpointDiagonalLocalFactor alpha hAlpha i *
      fourEndpointDiagonalLocalFactor alpha hAlpha j
      = ((e625Gt low * e625Gt up : ℕ) : ENNReal) := by
    have hnat : e625Gt (fourEndpointSize alpha hAlpha i) *
        e625Gt (fourEndpointSize alpha hAlpha j) = e625Gt low * e625Gt up := by
      rw [hlow, hup]
      unfold fourEndpointLowerSize fourEndpointUpperSize
      rcases le_total (fourEndpointSize alpha hAlpha i) (fourEndpointSize alpha hAlpha j)
        with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h]; ring
    rw [← hnat]
    unfold fourEndpointDiagonalLocalFactor e625Gt
    push_cast
    ring
  have hnatcell := e625_nat_cell low up hlu
  rw [hdist] at hnatcell
  have hlam := e625_lam_ind alpha hAlpha i j
  rw [← hlow, ← hup] at hlam
  have hnat : (e625Gt low * up.choose d) ^ 2 * (n + 1) ^ d *
        (d.factorial ^ 2 * 2 ^ (d * low + d.choose 2) * 2 ^ e625Ind up)
      = e625Lam alpha hAlpha i j * (e625Gt low * e625Gt up) *
          ((n + 1) ^ d * up.descFactorial d) * 2 ^ e625Ind up := by
    calc (e625Gt low * up.choose d) ^ 2 * (n + 1) ^ d *
          (d.factorial ^ 2 * 2 ^ (d * low + d.choose 2) * 2 ^ e625Ind up)
        = ((e625Gt low * up.choose d) ^ 2 *
            (d.factorial ^ 2 * 2 ^ (d * low + d.choose 2)) * 2 ^ e625Ind up) *
              (n + 1) ^ d := by ring
      _ = (e625Gt low * e625Gt up * up.descFactorial d * 2 ^ e625Ind low) * (n + 1) ^ d := by
            rw [hnatcell]
      _ = (e625Gt low * e625Gt up) * ((n + 1) ^ d * up.descFactorial d) *
            (e625Lam alpha hAlpha i j * 2 ^ e625Ind up) := by
            rw [hlam]; ring
      _ = e625Lam alpha hAlpha i j * (e625Gt low * e625Gt up) *
            ((n + 1) ^ d * up.descFactorial d) * 2 ^ e625Ind up := by ring
  set c : ENNReal :=
    ((d.factorial ^ 2 * 2 ^ (d * low + d.choose 2) * 2 ^ e625Ind up : ℕ) : ENNReal) with hc
  have hc0 : c ≠ 0 := by
    rw [hc]
    have : d.factorial ^ 2 * 2 ^ (d * low + d.choose 2) * 2 ^ e625Ind up ≠ 0 := by
      have := Nat.factorial_ne_zero d
      positivity
    exact_mod_cast this
  have hct : c ≠ ⊤ := ENNReal.natCast_ne_top _
  refine (ENNReal.mul_left_inj hc0 hct).mp ?_
  have hQsq := e625_Q_sq_ennreal n alpha hAlpha i j
  rw [← hdd, ← hlow, ← hup] at hQsq
  calc fourEndpointLocalCellFactor alpha hAlpha i j ^ 2 * (((n + 1) ^ d : ℕ) : ENNReal) * c
      = (((e625Gt low * up.choose d) ^ 2 * (n + 1) ^ d *
          (d.factorial ^ 2 * 2 ^ (d * low + d.choose 2) * 2 ^ e625Ind up) : ℕ) : ENNReal) := by
        rw [hg, hc]; push_cast; ring
    _ = ((e625Lam alpha hAlpha i j * (e625Gt low * e625Gt up) *
          ((n + 1) ^ d * up.descFactorial d) * 2 ^ e625Ind up : ℕ) : ENNReal) := by
        rw [hnat]
    _ = (e625Lam alpha hAlpha i j : ENNReal) * ((e625Gt low * e625Gt up : ℕ) : ENNReal) *
          ((((n + 1) ^ d * up.descFactorial d : ℕ)) : ENNReal) *
          ((2 ^ e625Ind up : ℕ) : ENNReal) := by push_cast; ring
    _ = (e625Lam alpha hAlpha i j : ENNReal) * ((e625Gt low * e625Gt up : ℕ) : ENNReal) *
          ((ENNReal.ofReal (fourEndpointQ n alpha hAlpha i j)) ^ 2 *
            ((d.factorial ^ 2 * 2 ^ (d * low + d.choose 2) : ℕ) : ENNReal)) *
          ((2 ^ e625Ind up : ℕ) : ENNReal) := by rw [hQsq]
    _ = (e625Lam alpha hAlpha i j : ENNReal) *
          fourEndpointDiagonalLocalFactor alpha hAlpha i *
          fourEndpointDiagonalLocalFactor alpha hAlpha j *
          (ENNReal.ofReal (fourEndpointQ n alpha hAlpha i j)) ^ 2 * c := by
        have hgg : (e625Lam alpha hAlpha i j : ENNReal) *
            fourEndpointDiagonalLocalFactor alpha hAlpha i *
            fourEndpointDiagonalLocalFactor alpha hAlpha j
            = (e625Lam alpha hAlpha i j : ENNReal) *
              ((e625Gt low * e625Gt up : ℕ) : ENNReal) := by
          rw [mul_assoc, hGij]
        rw [hgg, hc]
        push_cast
        ring

/-! ### ENNReal division helpers -/

lemma e625_div_div (a : ENNReal) (b c : ℕ) :
    a / (b : ENNReal) / (c : ENNReal) = a / ((b * c : ℕ) : ENNReal) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top c)) (Or.inl (ENNReal.natCast_ne_top b)),
    mul_assoc]

lemma e625_div_mul_div (a c : ENNReal) (b d : ℕ) :
    (a / (b : ENNReal)) * (c / (d : ENNReal)) = (a * c) / ((b * d : ℕ) : ENNReal) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top d)) (Or.inl (ENNReal.natCast_ne_top b))]
  ring

lemma e625_div_le_div_iff (a c : ENNReal) (b d : ℕ) (hb : b ≠ 0) (hd : d ≠ 0) :
    a / (b : ENNReal) ≤ c / (d : ENNReal) ↔ a * (d : ENNReal) ≤ c * (b : ENNReal) := by
  have hb0 : (b : ENNReal) ≠ 0 := by exact_mod_cast hb
  have hd0 : (d : ENNReal) ≠ 0 := by exact_mod_cast hd
  rw [ENNReal.div_le_iff hb0 (ENNReal.natCast_ne_top b),
    show c / (d : ENNReal) * (b : ENNReal) = c * (b : ENNReal) / (d : ENNReal) by
      rw [div_eq_mul_inv, div_eq_mul_inv]; ring,
    ENNReal.le_div_iff_mul_le (Or.inl hd0) (Or.inl (ENNReal.natCast_ne_top d))]

lemma e625_two_mul_le_sq (x y : ENNReal) : 2 * (x * y) ≤ x ^ 2 + y ^ 2 := by
  rcases le_total x y with h | h
  · obtain ⟨t, rfl⟩ := le_iff_exists_add.mp h
    have hx : x ^ 2 + (x + t) ^ 2 = 2 * (x * (x + t)) + t ^ 2 := by ring
    rw [hx]
    exact self_le_add_right _ _
  · obtain ⟨t, rfl⟩ := le_iff_exists_add.mp h
    have hx : (y + t) ^ 2 + y ^ 2 = 2 * ((y + t) * y) + t ^ 2 := by ring
    rw [hx]
    exact self_le_add_right _ _

lemma e625_amgm (a x y : ENNReal) (h : a ^ 2 ≤ x * y) : 2 * a ≤ x + y := by
  by_contra hc
  push Not at hc
  have h1 : (x + y) ^ 2 < (2 * a) ^ 2 := ENNReal.pow_lt_pow_left (by norm_num) hc
  have h3 : (2 * a) ^ 2 ≤ 4 * (x * y) := by
    calc (2 * a) ^ 2 = 4 * a ^ 2 := by ring
      _ ≤ 4 * (x * y) := by gcongr
  have h4 : 4 * (x * y) ≤ (x + y) ^ 2 := by
    have h5 := e625_two_mul_le_sq x y
    calc (4 : ENNReal) * (x * y) = 2 * (x * y) + 2 * (x * y) := by ring
      _ ≤ (x ^ 2 + y ^ 2) + 2 * (x * y) := by gcongr
      _ = (x + y) ^ 2 := by ring
  exact absurd (h1.trans_le (h3.trans h4)) (lt_irrefl _)

/-! ### Normal forms -/

/-- Auxiliary definition `e625Gnat` (e625 gnat). -/
def e625Gnat (alpha : Nat) (hAlpha : 5 < alpha) (i : Fin 4) : ℕ :=
  e625Gt (fourEndpointSize alpha hAlpha i)

/-- Auxiliary definition `e625Gprod` (e625 gprod). -/
def e625Gprod (alpha : Nat) (hAlpha : 5 < alpha) (r : Fin 4 → ℕ) : ℕ :=
  ∏ i : Fin 4, (e625Gnat alpha hAlpha i) ^ (r i)

/-- Auxiliary definition `e625Dnum` (e625 dnum). -/
def e625Dnum (alpha : Nat) (hAlpha : 5 < alpha)
    (k : ColoringProfile (alpha + 1)) (r : Fin 4 → ℕ) : ℕ :=
  (fourEndpointMarginSelectionProduct alpha hAlpha k r) ^ 2 * e625Gprod alpha hAlpha r

/-- Auxiliary definition `e625Dden` (e625 dden). -/
def e625Dden (n alpha : Nat) (hAlpha : 5 < alpha) (r : Fin 4 → ℕ) : ℕ :=
  fourEndpointMarginFactorialProduct r *
    n.descFactorial (fourEndpointMarginMass alpha hAlpha r)

lemma e625_Gprod_cast (alpha : Nat) (hAlpha : 5 < alpha) (r : Fin 4 → ℕ) :
    fourEndpointDiagonalLocalProduct alpha hAlpha r
      = ((e625Gprod alpha hAlpha r : ℕ) : ENNReal) := by
  unfold fourEndpointDiagonalLocalProduct e625Gprod e625Gnat e625Gt
    fourEndpointDiagonalLocalFactor
  push_cast
  rfl

lemma e625_D_eq (n alpha : Nat) (hAlpha : 5 < alpha)
    (k : ColoringProfile (alpha + 1)) (r : Fin 4 → ℕ) :
    fourEndpointD n alpha hAlpha k r
      = ((e625Dnum alpha hAlpha k r : ℕ) : ENNReal) /
          ((e625Dden n alpha hAlpha r : ℕ) : ENNReal) := by
  unfold fourEndpointD e625Dnum e625Dden
  rw [e625_Gprod_cast, e625_div_mul_div]
  push_cast
  ring_nf

lemma e625_W_eq (n alpha : Nat) (hAlpha : 5 < alpha)
    (k : ColoringProfile (alpha + 1)) (L : FourEndpointFullTable) :
    fourEndpointW n alpha hAlpha k L
      = (((fourEndpointRowSelectionProduct alpha hAlpha k L *
            fourEndpointColumnSelectionProduct alpha hAlpha k L : ℕ)) : ENNReal) /
          ((fourEndpointCellFactorialProduct L *
            n.descFactorial (fourEndpointJ alpha hAlpha L) : ℕ) : ENNReal) *
          fourEndpointLocalProduct alpha hAlpha L := by
  unfold fourEndpointW
  rw [← e625_div_div]
  push_cast
  ring_nf

/-! ### Elementary table facts -/

lemma e625_overlap_symm (alpha : Nat) (hAlpha : 5 < alpha) (i j : Fin 4) :
    fourEndpointOverlapSize alpha hAlpha i j = fourEndpointOverlapSize alpha hAlpha j i := by
  unfold fourEndpointOverlapSize; exact min_comm _ _

lemma e625_Q_symm (n alpha : Nat) (hAlpha : 5 < alpha) (i j : Fin 4) :
    fourEndpointQ n alpha hAlpha i j = fourEndpointQ n alpha hAlpha j i := by
  unfold fourEndpointQ fourEndpointDistance fourEndpointUpperSize fourEndpointLowerSize
  rw [Nat.dist_comm, max_comm, min_comm]

lemma e625_F_symm (n alpha : Nat) (hAlpha : 5 < alpha) (i j : Fin 4) :
    fourEndpointThreeQuarterDeficitFactor n alpha hAlpha i j
      = fourEndpointThreeQuarterDeficitFactor n alpha hAlpha j i := by
  unfold fourEndpointThreeQuarterDeficitFactor
  rw [e625_overlap_symm alpha hAlpha i j]

lemma e625_kernel_symm (n alpha : Nat) (hAlpha : 5 < alpha) (i j : Fin 4) :
    fourEndpointFusedKernel n alpha hAlpha i j = fourEndpointFusedKernel n alpha hAlpha j i := by
  unfold fourEndpointFusedKernel fourEndpointThreeQuarterDeficitFactor
  rw [e625_overlap_symm alpha hAlpha i j, e625_Q_symm n alpha hAlpha i j]

lemma e625_Tr_rowMargin (L : FourEndpointFullTable) (j : Fin 4) :
    fourEndpointRowMargin (e625Tr L) j = fourEndpointColumnMargin L j := rfl

lemma e625_Tr_cellFact (L : FourEndpointFullTable) :
    fourEndpointCellFactorialProduct (e625Tr L) = fourEndpointCellFactorialProduct L := by
  unfold fourEndpointCellFactorialProduct e625Tr
  exact Finset.prod_comm

lemma e625_mult_cellFact (L : FourEndpointFullTable) :
    e625Mult L * fourEndpointCellFactorialProduct L
      = ∏ i : Fin 4, (fourEndpointRowMargin L i).factorial := by
  unfold e625Mult fourEndpointCellFactorialProduct fourEndpointRowMargin
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by
    rw [mul_comm]
    exact Nat.multinomial_spec Finset.univ (fun j => L.toFun i j)

lemma e625_pow_disp (n : Nat) (L : FourEndpointFullTable) :
    (n + 1) ^ fourEndpointDisplacement L
      = ∏ i : Fin 4, ∏ j : Fin 4,
          ((n + 1) ^ (fourEndpointDistance i j)) ^ L.toFun i j := by
  unfold fourEndpointDisplacement fourEndpointDistance
  simp_rw [← pow_mul]
  rw [Finset.prod_comm]
  simp_rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  exact Finset.sum_comm

lemma e625_Gprod_row_col (alpha : Nat) (hAlpha : 5 < alpha)
    (L : FourEndpointFullTable) :
    e625Gprod alpha hAlpha (fun i => fourEndpointRowMargin L i) *
        e625Gprod alpha hAlpha (fun j => fourEndpointColumnMargin L j)
      = ∏ i : Fin 4, ∏ j : Fin 4,
          (e625Gnat alpha hAlpha i * e625Gnat alpha hAlpha j) ^ L.toFun i j := by
  unfold e625Gprod fourEndpointRowMargin fourEndpointColumnMargin
  have h1 : ∏ i : Fin 4, e625Gnat alpha hAlpha i ^ (∑ j : Fin 4, L.toFun i j)
      = ∏ i : Fin 4, ∏ j : Fin 4, e625Gnat alpha hAlpha i ^ L.toFun i j := by
    exact Finset.prod_congr rfl fun i _ => (Finset.prod_pow_eq_pow_sum _ _ _).symm
  have h2 : ∏ j : Fin 4, e625Gnat alpha hAlpha j ^ (∑ i : Fin 4, L.toFun i j)
      = ∏ i : Fin 4, ∏ j : Fin 4, e625Gnat alpha hAlpha j ^ L.toFun i j := by
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun j _ => (Finset.prod_pow_eq_pow_sum _ _ _).symm
  rw [h1, h2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => (mul_pow _ _ _).symm

lemma e625_cell_identity_kern (n alpha : Nat) (hAlpha : 5 < alpha) (i j : Fin 4) :
    (fourEndpointLocalCellFactor alpha hAlpha i j *
        fourEndpointThreeQuarterDeficitFactor n alpha hAlpha i j) ^ 2 *
        (((n + 1) ^ (fourEndpointDistance i j) : ℕ) : ENNReal)
      = ((e625Gnat alpha hAlpha i * e625Gnat alpha hAlpha j : ℕ) : ENNReal) *
          (e625Kern n alpha hAlpha i j * e625Kern n alpha hAlpha j i) := by
  have hcell := e625_cell_identity n alpha hAlpha i j
  have hG : ((e625Gnat alpha hAlpha i * e625Gnat alpha hAlpha j : ℕ) : ENNReal)
      = fourEndpointDiagonalLocalFactor alpha hAlpha i *
        fourEndpointDiagonalLocalFactor alpha hAlpha j := by
    unfold e625Gnat e625Gt fourEndpointDiagonalLocalFactor
    push_cast
    ring
  have hlam : ((e625Lam alpha hAlpha i j : ℕ) : ENNReal)
      = ((e625Charge alpha hAlpha i j : ℕ) : ENNReal) *
        ((e625Charge alpha hAlpha j i : ℕ) : ENNReal) := by
    unfold e625Lam
    push_cast
    ring
  have hkern : e625Kern n alpha hAlpha i j * e625Kern n alpha hAlpha j i
      = (((e625Charge alpha hAlpha i j : ℕ) : ENNReal) *
          ((e625Charge alpha hAlpha j i : ℕ) : ENNReal)) *
        (fourEndpointThreeQuarterDeficitFactor n alpha hAlpha i j ^ 2 *
          (ENNReal.ofReal (fourEndpointQ n alpha hAlpha i j)) ^ 2) := by
    unfold e625Kern fourEndpointFusedKernel
    rw [e625_F_symm n alpha hAlpha j i, e625_Q_symm n alpha hAlpha j i]
    ring
  rw [hG, hkern, ← hlam]
  calc (fourEndpointLocalCellFactor alpha hAlpha i j *
        fourEndpointThreeQuarterDeficitFactor n alpha hAlpha i j) ^ 2 *
        (((n + 1) ^ (fourEndpointDistance i j) : ℕ) : ENNReal)
      = (fourEndpointLocalCellFactor alpha hAlpha i j ^ 2 *
          (((n + 1) ^ (fourEndpointDistance i j) : ℕ) : ENNReal)) *
          fourEndpointThreeQuarterDeficitFactor n alpha hAlpha i j ^ 2 := by ring
    _ = ((e625Lam alpha hAlpha i j : ENNReal) *
          fourEndpointDiagonalLocalFactor alpha hAlpha i *
          fourEndpointDiagonalLocalFactor alpha hAlpha j *
          (ENNReal.ofReal (fourEndpointQ n alpha hAlpha i j)) ^ 2) *
          fourEndpointThreeQuarterDeficitFactor n alpha hAlpha i j ^ 2 := by rw [hcell]
    _ = fourEndpointDiagonalLocalFactor alpha hAlpha i *
          fourEndpointDiagonalLocalFactor alpha hAlpha j *
          ((e625Lam alpha hAlpha i j : ENNReal) *
            (fourEndpointThreeQuarterDeficitFactor n alpha hAlpha i j ^ 2 *
              (ENNReal.ofReal (fourEndpointQ n alpha hAlpha i j)) ^ 2)) := by ring

lemma e625_prod_cell_identity (n alpha : Nat) (hAlpha : 5 < alpha)
    (L : FourEndpointFullTable) :
    (∏ i : Fin 4, ∏ j : Fin 4,
        (fourEndpointLocalCellFactor alpha hAlpha i j *
          fourEndpointThreeQuarterDeficitFactor n alpha hAlpha i j) ^ L.toFun i j) ^ 2 *
        (((n + 1) ^ fourEndpointDisplacement L : ℕ) : ENNReal)
      = ((e625Gprod alpha hAlpha (fun i => fourEndpointRowMargin L i) *
          e625Gprod alpha hAlpha (fun j => fourEndpointColumnMargin L j) : ℕ) : ENNReal) *
        ((∏ i : Fin 4, ∏ j : Fin 4, (e625Kern n alpha hAlpha i j) ^ L.toFun i j) *
         (∏ i : Fin 4, ∏ j : Fin 4, (e625Kern n alpha hAlpha j i) ^ L.toFun i j)) := by
  have hdisp : (((n + 1) ^ fourEndpointDisplacement L : ℕ) : ENNReal)
      = ∏ i : Fin 4, ∏ j : Fin 4,
          ((((n + 1) ^ (fourEndpointDistance i j) : ℕ) : ENNReal)) ^ L.toFun i j := by
    rw [e625_pow_disp n L]
    push_cast
    rfl
  have hGp : ((e625Gprod alpha hAlpha (fun i => fourEndpointRowMargin L i) *
        e625Gprod alpha hAlpha (fun j => fourEndpointColumnMargin L j) : ℕ) : ENNReal)
      = ∏ i : Fin 4, ∏ j : Fin 4,
          (((e625Gnat alpha hAlpha i * e625Gnat alpha hAlpha j : ℕ) : ENNReal)) ^ L.toFun i j := by
    rw [e625_Gprod_row_col alpha hAlpha L]
    push_cast
    rfl
  rw [hdisp, hGp]
  rw [← Finset.prod_pow]
  simp_rw [← Finset.prod_pow]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← pow_mul, mul_comm (L.toFun i j) 2, pow_mul, ← mul_pow,
    e625_cell_identity_kern n alpha hAlpha i j, mul_pow, mul_pow]

lemma e625_marginMass_mono (alpha : Nat) (hAlpha : 5 < alpha)
    {r s : Fin 4 → ℕ} (h : ∀ i, r i ≤ s i) :
    fourEndpointMarginMass alpha hAlpha r ≤ fourEndpointMarginMass alpha hAlpha s := by
  unfold fourEndpointMarginMass
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (h i)

lemma e625_J_le_rowMass (alpha : Nat) (hAlpha : 5 < alpha)
    (L : FourEndpointFullTable) :
    fourEndpointJ alpha hAlpha L ≤ fourEndpointRowMass alpha hAlpha L := by
  unfold fourEndpointJ fourEndpointRowMass fourEndpointMarginMass
    fourEndpointRowMargin fourEndpointOverlapSize
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right (L.toFun i j) (min_le_left _ _)

lemma e625_J_le_colMass (alpha : Nat) (hAlpha : 5 < alpha)
    (L : FourEndpointFullTable) :
    fourEndpointJ alpha hAlpha L ≤ fourEndpointColumnMass alpha hAlpha L := by
  unfold fourEndpointJ fourEndpointColumnMass fourEndpointMarginMass
    fourEndpointColumnMargin fourEndpointOverlapSize
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun j _ =>
    Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right (L.toFun i j) (min_le_right _ _)

lemma e625_localProduct_mul_deficit (n alpha : Nat) (hAlpha : 5 < alpha)
    (L : FourEndpointFullTable) :
    fourEndpointLocalProduct alpha hAlpha L *
        (∏ i : Fin 4, ∏ j : Fin 4,
          (fourEndpointThreeQuarterDeficitFactor n alpha hAlpha i j) ^ L.toFun i j)
      = ∏ i : Fin 4, ∏ j : Fin 4,
          (fourEndpointLocalCellFactor alpha hAlpha i j *
            fourEndpointThreeQuarterDeficitFactor n alpha hAlpha i j) ^ L.toFun i j := by
  unfold fourEndpointLocalProduct
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => (mul_pow _ _ _).symm

lemma e625_Tr_kernProd (n alpha : Nat) (hAlpha : 5 < alpha)
    (L : FourEndpointFullTable) :
    (∏ i : Fin 4, ∏ j : Fin 4, (e625Kern n alpha hAlpha i j) ^ (e625Tr L).toFun i j)
      = ∏ i : Fin 4, ∏ j : Fin 4, (e625Kern n alpha hAlpha j i) ^ L.toFun i j := by
  unfold e625Tr
  exact Finset.prod_comm

lemma e625_W_zero_of_row (n alpha : Nat) (hAlpha : 5 < alpha)
    (k : ColoringProfile (alpha + 1)) (L : FourEndpointFullTable)
    (h : fourEndpointRowSelectionProduct alpha hAlpha k L *
      fourEndpointColumnSelectionProduct alpha hAlpha k L = 0) :
    fourEndpointW n alpha hAlpha k L = 0 := by
  rw [e625_W_eq, h]
  simp

lemma e625_div_pow (a : ENNReal) (b m : ℕ) :
    (a / (b : ENNReal)) ^ m = a ^ m / ((b ^ m : ℕ) : ENNReal) := by
  rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, div_eq_mul_inv]
  push_cast
  ring

private lemma e625_table_amgm_nat (n alpha : Nat) (hAlpha : 5 < alpha)
    (k : ColoringProfile (alpha + 1)) (L : FourEndpointFullTable) :
    (fourEndpointRowSelectionProduct alpha hAlpha k L *
        fourEndpointColumnSelectionProduct alpha hAlpha k L) ^ 2 *
        (e625Gprod alpha hAlpha (fun i => fourEndpointRowMargin L i) *
          e625Gprod alpha hAlpha (fun j => fourEndpointColumnMargin L j)) *
        (e625Dden n alpha hAlpha (fun i => fourEndpointRowMargin L i) *
          e625Dden n alpha hAlpha (fun j => fourEndpointColumnMargin L j))
      ≤ (e625Dnum alpha hAlpha k (fun i => fourEndpointRowMargin L i) * e625Mult L) *
          (e625Dnum alpha hAlpha k (fun j => fourEndpointColumnMargin L j) *
            e625Mult (e625Tr L)) *
          ((n + 1) ^ fourEndpointDisplacement L) *
          (fourEndpointCellFactorialProduct L *
            n.descFactorial (fourEndpointJ alpha hAlpha L)) ^ 2 := by
  have hmL := e625_mult_cellFact L
  have hmT := e625_mult_cellFact (e625Tr L)
  rw [e625_Tr_cellFact] at hmT
  simp only [e625_Tr_rowMargin] at hmT
  have htrans := fourEndpoint_global_transport n alpha hAlpha L
  unfold e625Dnum e625Dden fourEndpointRowSelectionProduct
    fourEndpointColumnSelectionProduct fourEndpointMarginFactorialProduct at *
  unfold fourEndpointRowMass fourEndpointColumnMass at htrans
  calc (fourEndpointMarginSelectionProduct alpha hAlpha k
            (fun i => fourEndpointRowMargin L i) *
          fourEndpointMarginSelectionProduct alpha hAlpha k
            (fun j => fourEndpointColumnMargin L j)) ^ 2 *
        (e625Gprod alpha hAlpha (fun i => fourEndpointRowMargin L i) *
          e625Gprod alpha hAlpha (fun j => fourEndpointColumnMargin L j)) *
        ((∏ i : Fin 4, (fourEndpointRowMargin L i).factorial) *
            n.descFactorial (fourEndpointMarginMass alpha hAlpha
              fun i => fourEndpointRowMargin L i) *
          ((∏ j : Fin 4, (fourEndpointColumnMargin L j).factorial) *
            n.descFactorial (fourEndpointMarginMass alpha hAlpha
              fun j => fourEndpointColumnMargin L j)))
      = ((fourEndpointMarginSelectionProduct alpha hAlpha k
            (fun i => fourEndpointRowMargin L i)) ^ 2 *
          (fourEndpointMarginSelectionProduct alpha hAlpha k
            (fun j => fourEndpointColumnMargin L j)) ^ 2 *
          (e625Gprod alpha hAlpha (fun i => fourEndpointRowMargin L i) *
            e625Gprod alpha hAlpha (fun j => fourEndpointColumnMargin L j)) *
          ((∏ i : Fin 4, (fourEndpointRowMargin L i).factorial) *
            (∏ j : Fin 4, (fourEndpointColumnMargin L j).factorial))) *
          (n.descFactorial (fourEndpointMarginMass alpha hAlpha
              fun i => fourEndpointRowMargin L i) *
            n.descFactorial (fourEndpointMarginMass alpha hAlpha
              fun j => fourEndpointColumnMargin L j)) := by ring
    _ ≤ ((fourEndpointMarginSelectionProduct alpha hAlpha k
            (fun i => fourEndpointRowMargin L i)) ^ 2 *
          (fourEndpointMarginSelectionProduct alpha hAlpha k
            (fun j => fourEndpointColumnMargin L j)) ^ 2 *
          (e625Gprod alpha hAlpha (fun i => fourEndpointRowMargin L i) *
            e625Gprod alpha hAlpha (fun j => fourEndpointColumnMargin L j)) *
          ((∏ i : Fin 4, (fourEndpointRowMargin L i).factorial) *
            (∏ j : Fin 4, (fourEndpointColumnMargin L j).factorial))) *
          ((n.descFactorial (fourEndpointJ alpha hAlpha L)) ^ 2 *
            (n + 1) ^ fourEndpointDisplacement L) := Nat.mul_le_mul_left _ htrans
    _ = (fourEndpointMarginSelectionProduct alpha hAlpha k
            (fun i => fourEndpointRowMargin L i) ^ 2 *
          e625Gprod alpha hAlpha (fun i => fourEndpointRowMargin L i) * e625Mult L) *
        (fourEndpointMarginSelectionProduct alpha hAlpha k
            (fun j => fourEndpointColumnMargin L j) ^ 2 *
          e625Gprod alpha hAlpha (fun j => fourEndpointColumnMargin L j) *
          e625Mult (e625Tr L)) *
        ((n + 1) ^ fourEndpointDisplacement L) *
        (fourEndpointCellFactorialProduct L *
          n.descFactorial (fourEndpointJ alpha hAlpha L)) ^ 2 := by
          rw [← hmL, ← hmT]
          ring

lemma e625_table_amgm (n alpha : Nat) (hAlpha : 5 < alpha)
    (k : ColoringProfile (alpha + 1))
    (hkn : fourEndpointMarginMass alpha hAlpha
      (fourEndpointMultiplicity alpha hAlpha k) ≤ n)
    (L : FourEndpointFullTable) :
    2 * (fourEndpointW n alpha hAlpha k L *
        ∏ i : Fin 4, ∏ j : Fin 4,
          (fourEndpointThreeQuarterDeficitFactor n alpha hAlpha i j) ^ L.toFun i j)
      ≤ e625X n alpha hAlpha k L + e625X n alpha hAlpha k (e625Tr L) := by
  classical
  by_cases hz : fourEndpointRowSelectionProduct alpha hAlpha k L *
      fourEndpointColumnSelectionProduct alpha hAlpha k L = 0
  · rw [e625_W_zero_of_row n alpha hAlpha k L hz]
    simp
  -- non-degenerate case
  have hrow : ∀ i, fourEndpointRowMargin L i ≤ fourEndpointMultiplicity alpha hAlpha k i := by
    intro i
    by_contra hcon
    refine hz ?_
    have h0 : (fourEndpointMultiplicity alpha hAlpha k i).descFactorial
        (fourEndpointRowMargin L i) = 0 :=
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    have h1 : fourEndpointRowSelectionProduct alpha hAlpha k L = 0 := by
      unfold fourEndpointRowSelectionProduct fourEndpointMarginSelectionProduct
      exact Finset.prod_eq_zero (Finset.mem_univ i) h0
    rw [h1, zero_mul]
  have hcol : ∀ j, fourEndpointColumnMargin L j ≤ fourEndpointMultiplicity alpha hAlpha k j := by
    intro j
    by_contra hcon
    refine hz ?_
    have h0 : (fourEndpointMultiplicity alpha hAlpha k j).descFactorial
        (fourEndpointColumnMargin L j) = 0 :=
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    have h1 : fourEndpointColumnSelectionProduct alpha hAlpha k L = 0 := by
      unfold fourEndpointColumnSelectionProduct fourEndpointMarginSelectionProduct
      exact Finset.prod_eq_zero (Finset.mem_univ j) h0
    rw [h1, mul_zero]
  have hMr : fourEndpointMarginMass alpha hAlpha (fun i => fourEndpointRowMargin L i) ≤ n :=
    le_trans (e625_marginMass_mono alpha hAlpha hrow) hkn
  have hMc : fourEndpointMarginMass alpha hAlpha (fun j => fourEndpointColumnMargin L j) ≤ n :=
    le_trans (e625_marginMass_mono alpha hAlpha hcol) hkn
  have hJn : fourEndpointJ alpha hAlpha L ≤ n :=
    le_trans (e625_J_le_rowMass alpha hAlpha L) hMr
  -- normal forms
  have hA : fourEndpointW n alpha hAlpha k L *
      (∏ i : Fin 4, ∏ j : Fin 4,
        (fourEndpointThreeQuarterDeficitFactor n alpha hAlpha i j) ^ L.toFun i j)
      = (((fourEndpointRowSelectionProduct alpha hAlpha k L *
            fourEndpointColumnSelectionProduct alpha hAlpha k L : ℕ)) : ENNReal) /
          ((fourEndpointCellFactorialProduct L *
            n.descFactorial (fourEndpointJ alpha hAlpha L) : ℕ) : ENNReal) *
          (∏ i : Fin 4, ∏ j : Fin 4,
            (fourEndpointLocalCellFactor alpha hAlpha i j *
              fourEndpointThreeQuarterDeficitFactor n alpha hAlpha i j) ^ L.toFun i j) := by
    rw [e625_W_eq, mul_assoc, e625_localProduct_mul_deficit]
  have hX : e625X n alpha hAlpha k L
      = ((e625Dnum alpha hAlpha k (fun i => fourEndpointRowMargin L i) *
            e625Mult L : ℕ) : ENNReal) /
          ((e625Dden n alpha hAlpha (fun i => fourEndpointRowMargin L i) : ℕ) : ENNReal) *
          (∏ i : Fin 4, ∏ j : Fin 4, (e625Kern n alpha hAlpha i j) ^ L.toFun i j) := by
    unfold e625X
    rw [e625_D_eq]
    push_cast
    simp only [div_eq_mul_inv]
    ring
  have hY : e625X n alpha hAlpha k (e625Tr L)
      = ((e625Dnum alpha hAlpha k (fun j => fourEndpointColumnMargin L j) *
            e625Mult (e625Tr L) : ℕ) : ENNReal) /
          ((e625Dden n alpha hAlpha (fun j => fourEndpointColumnMargin L j) : ℕ) : ENNReal) *
          (∏ i : Fin 4, ∏ j : Fin 4, (e625Kern n alpha hAlpha j i) ^ L.toFun i j) := by
    unfold e625X
    rw [e625_D_eq, e625_Tr_kernProd]
    simp only [e625_Tr_rowMargin]
    push_cast
    simp only [div_eq_mul_inv]
    ring
  rw [hA, hX, hY]
  refine e625_amgm _ _ _ ?_
  -- the squared comparison
  set PX := ∏ i : Fin 4, ∏ j : Fin 4, (e625Kern n alpha hAlpha i j) ^ L.toFun i j with hPXdef
  set PY := ∏ i : Fin 4, ∏ j : Fin 4, (e625Kern n alpha hAlpha j i) ^ L.toFun i j with hPYdef
  have hP0 : (((n + 1) ^ fourEndpointDisplacement L : ℕ) : ENNReal) ≠ 0 := by
    have : ((n + 1) ^ fourEndpointDisplacement L : ℕ) ≠ 0 := by positivity
    exact_mod_cast this
  have hPt : (((n + 1) ^ fourEndpointDisplacement L : ℕ) : ENNReal) ≠ ⊤ :=
    ENNReal.natCast_ne_top _
  refine (ENNReal.mul_le_mul_iff_right hP0 hPt).mp ?_
  rw [mul_comm (((n + 1) ^ fourEndpointDisplacement L : ℕ) : ENNReal),
    mul_comm (((n + 1) ^ fourEndpointDisplacement L : ℕ) : ENNReal)]
  -- nat comparison
  have hden1 : e625Dden n alpha hAlpha (fun i => fourEndpointRowMargin L i) *
      e625Dden n alpha hAlpha (fun j => fourEndpointColumnMargin L j) ≠ 0 := by
    unfold e625Dden fourEndpointMarginFactorialProduct
    refine Nat.mul_ne_zero (Nat.mul_ne_zero ?_ ?_) (Nat.mul_ne_zero ?_ ?_)
    · exact Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero _
    · exact fun h => absurd (Nat.descFactorial_eq_zero_iff_lt.mp h) (by omega)
    · exact Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero _
    · exact fun h => absurd (Nat.descFactorial_eq_zero_iff_lt.mp h) (by omega)
  have hden2 : (fourEndpointCellFactorialProduct L *
      n.descFactorial (fourEndpointJ alpha hAlpha L)) ^ 2 ≠ 0 := by
    refine pow_ne_zero _ (Nat.mul_ne_zero ?_ ?_)
    · unfold fourEndpointCellFactorialProduct
      exact Finset.prod_ne_zero_iff.mpr fun i _ =>
        Finset.prod_ne_zero_iff.mpr fun j _ => Nat.factorial_ne_zero _
    · exact fun h => absurd (Nat.descFactorial_eq_zero_iff_lt.mp h) (by omega)
  have hnat := e625_table_amgm_nat n alpha hAlpha k L
  -- assemble
  calc ((((fourEndpointRowSelectionProduct alpha hAlpha k L *
          fourEndpointColumnSelectionProduct alpha hAlpha k L : ℕ)) : ENNReal) /
          ((fourEndpointCellFactorialProduct L *
            n.descFactorial (fourEndpointJ alpha hAlpha L) : ℕ) : ENNReal) *
          (∏ i : Fin 4, ∏ j : Fin 4,
            (fourEndpointLocalCellFactor alpha hAlpha i j *
              fourEndpointThreeQuarterDeficitFactor n alpha hAlpha i j) ^ L.toFun i j)) ^ 2 *
        (((n + 1) ^ fourEndpointDisplacement L : ℕ) : ENNReal)
      = (((fourEndpointRowSelectionProduct alpha hAlpha k L *
            fourEndpointColumnSelectionProduct alpha hAlpha k L : ℕ) : ENNReal) ^ 2 /
          (((fourEndpointCellFactorialProduct L *
            n.descFactorial (fourEndpointJ alpha hAlpha L)) ^ 2 : ℕ) : ENNReal)) *
          ((∏ i : Fin 4, ∏ j : Fin 4,
            (fourEndpointLocalCellFactor alpha hAlpha i j *
              fourEndpointThreeQuarterDeficitFactor n alpha hAlpha i j) ^ L.toFun i j) ^ 2 *
            (((n + 1) ^ fourEndpointDisplacement L : ℕ) : ENNReal)) := by
        rw [mul_pow, e625_div_pow]
        ring
    _ = (((fourEndpointRowSelectionProduct alpha hAlpha k L *
            fourEndpointColumnSelectionProduct alpha hAlpha k L : ℕ) : ENNReal) ^ 2 /
          (((fourEndpointCellFactorialProduct L *
            n.descFactorial (fourEndpointJ alpha hAlpha L)) ^ 2 : ℕ) : ENNReal)) *
          (((e625Gprod alpha hAlpha (fun i => fourEndpointRowMargin L i) *
            e625Gprod alpha hAlpha (fun j => fourEndpointColumnMargin L j) : ℕ) : ENNReal) *
            (PX * PY)) := by
        rw [e625_prod_cell_identity n alpha hAlpha L]
    _ = ((((fourEndpointRowSelectionProduct alpha hAlpha k L *
            fourEndpointColumnSelectionProduct alpha hAlpha k L) ^ 2 *
            (e625Gprod alpha hAlpha (fun i => fourEndpointRowMargin L i) *
              e625Gprod alpha hAlpha (fun j => fourEndpointColumnMargin L j)) : ℕ) : ENNReal) /
          (((fourEndpointCellFactorialProduct L *
            n.descFactorial (fourEndpointJ alpha hAlpha L)) ^ 2 : ℕ) : ENNReal)) *
          (PX * PY) := by
        push_cast
        simp only [div_eq_mul_inv]
        ring
    _ ≤ ((((e625Dnum alpha hAlpha k (fun i => fourEndpointRowMargin L i) * e625Mult L) *
            (e625Dnum alpha hAlpha k (fun j => fourEndpointColumnMargin L j) *
              e625Mult (e625Tr L)) *
            ((n + 1) ^ fourEndpointDisplacement L) : ℕ) : ENNReal) /
          ((e625Dden n alpha hAlpha (fun i => fourEndpointRowMargin L i) *
            e625Dden n alpha hAlpha (fun j => fourEndpointColumnMargin L j) : ℕ) : ENNReal)) *
          (PX * PY) := by
        refine mul_le_mul_left ?_ _
        rw [e625_div_le_div_iff _ _ _ _ hden2 hden1]
        exact_mod_cast hnat
    _ = (((e625Dnum alpha hAlpha k (fun i => fourEndpointRowMargin L i) *
            e625Mult L : ℕ) : ENNReal) /
          ((e625Dden n alpha hAlpha (fun i => fourEndpointRowMargin L i) : ℕ) : ENNReal) * PX) *
          (((e625Dnum alpha hAlpha k (fun j => fourEndpointColumnMargin L j) *
            e625Mult (e625Tr L) : ℕ) : ENNReal) /
          ((e625Dden n alpha hAlpha (fun j => fourEndpointColumnMargin L j) : ℕ) : ENNReal) * PY) *
          (((n + 1) ^ fourEndpointDisplacement L : ℕ) : ENNReal) := by
        rw [show (((e625Dnum alpha hAlpha k (fun i => fourEndpointRowMargin L i) *
              e625Mult L : ℕ) : ENNReal) /
            ((e625Dden n alpha hAlpha (fun i => fourEndpointRowMargin L i) : ℕ) : ENNReal) * PX) *
            (((e625Dnum alpha hAlpha k (fun j => fourEndpointColumnMargin L j) *
              e625Mult (e625Tr L) : ℕ) : ENNReal) /
            ((e625Dden n alpha hAlpha (fun j => fourEndpointColumnMargin L j) : ℕ) : ENNReal) * PY)
            = ((((e625Dnum alpha hAlpha k (fun i => fourEndpointRowMargin L i) *
                e625Mult L : ℕ) : ENNReal) /
              ((e625Dden n alpha hAlpha (fun i => fourEndpointRowMargin L i) : ℕ) : ENNReal)) *
              (((e625Dnum alpha hAlpha k (fun j => fourEndpointColumnMargin L j) *
                e625Mult (e625Tr L) : ℕ) : ENNReal) /
              ((e625Dden n alpha hAlpha (fun j => fourEndpointColumnMargin L j) : ℕ) : ENNReal))) *
              (PX * PY) from by ring, e625_div_mul_div]
        push_cast
        simp only [div_eq_mul_inv]
        ring

lemma e625_D_zero_of_not_box (n alpha : Nat) (hAlpha : 5 < alpha)
    (k : ColoringProfile (alpha + 1)) (r : Fin 4 → ℕ)
    (h : ¬ (∀ i, r i ≤ fourEndpointMultiplicity alpha hAlpha k i)) :
    fourEndpointD n alpha hAlpha k r = 0 := by
  push Not at h
  obtain ⟨i, hi⟩ := h
  have h0 : (fourEndpointMultiplicity alpha hAlpha k i).descFactorial (r i) = 0 :=
    Nat.descFactorial_eq_zero_iff_lt.mpr hi
  have h1 : fourEndpointMarginSelectionProduct alpha hAlpha k r = 0 := by
    unfold fourEndpointMarginSelectionProduct
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0
  rw [e625_D_eq]
  unfold e625Dnum
  rw [h1]
  simp

lemma e625_rowgroup (n alpha : Nat) (hAlpha : 5 < alpha) (r : Fin 4 → ℕ)
    (S : Finset FourEndpointFullTable)
    (hS : ∀ L ∈ S, ∀ i, fourEndpointRowMargin L i = r i) :
    (∑ L ∈ S, (e625Mult L : ENNReal) *
        ∏ i : Fin 4, ∏ j : Fin 4, (e625Kern n alpha hAlpha i j) ^ L.toFun i j)
      ≤ ∏ i : Fin 4, (e625A n alpha hAlpha i) ^ r i := by
  classical
  set t : Fin 4 → Finset (Fin 4 → ℕ) :=
    fun i => Finset.piAntidiag (Finset.univ : Finset (Fin 4)) (r i) with ht
  set F : (Fin 4 → Fin 4 → ℕ) → ENNReal := fun x =>
    ∏ i : Fin 4, (((Nat.multinomial Finset.univ (x i) : ℕ) : ENNReal) *
      ∏ j : Fin 4, (e625Kern n alpha hAlpha i j) ^ (x i j)) with hF
  have hexpand : ∏ i : Fin 4, (e625A n alpha hAlpha i) ^ r i
      = ∑ x ∈ Fintype.piFinset t, F x := by
    simp only [hF]
    rw [← Finset.prod_univ_sum t (fun (i : Fin 4) (v : Fin 4 → ℕ) =>
      ((Nat.multinomial Finset.univ v : ℕ) : ENNReal) *
        ∏ j : Fin 4, (e625Kern n alpha hAlpha i j) ^ (v j))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [e625A, ht]
    exact Finset.sum_pow_eq_sum_piAntidiag _ _ _
  have hval : ∀ L : FourEndpointFullTable, F L.toFun
      = (e625Mult L : ENNReal) *
        ∏ i : Fin 4, ∏ j : Fin 4, (e625Kern n alpha hAlpha i j) ^ L.toFun i j := by
    intro L
    simp only [hF, e625Mult]
    push_cast
    rw [← Finset.prod_mul_distrib]
  have hinj : Set.InjOn (fun L : FourEndpointFullTable => L.toFun) ↑S := by
    intro a _ b _ hab
    exact FourEndpointFullTable.ext hab
  have hsub : S.image (fun L : FourEndpointFullTable => L.toFun) ⊆ Fintype.piFinset t := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨L, hL, rfl⟩ := hx
    rw [Fintype.mem_piFinset]
    intro i
    rw [ht]
    rw [Finset.mem_piAntidiag]
    exact ⟨hS L hL i, fun j _ => Finset.mem_univ j⟩
  calc (∑ L ∈ S, (e625Mult L : ENNReal) *
        ∏ i : Fin 4, ∏ j : Fin 4, (e625Kern n alpha hAlpha i j) ^ L.toFun i j)
      = ∑ x ∈ S.image (fun L : FourEndpointFullTable => L.toFun), F x := by
        rw [Finset.sum_image hinj]
        exact (Finset.sum_congr rfl fun L _ => hval L).symm
    _ ≤ ∑ x ∈ Fintype.piFinset t, F x := Finset.sum_le_sum_of_subset hsub
    _ = ∏ i : Fin 4, (e625A n alpha hAlpha i) ^ r i := hexpand.symm


end Section8FusedWeightedEndpointRowSumAux

end

end Erdos625

end

end Papers.erdos_625
