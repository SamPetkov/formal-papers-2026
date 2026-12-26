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

public import Papers.erdos_625.MidpointProfileRoundingIntDisplacement
public import Papers.erdos_625.MuVertexScaling
public import Papers.erdos_625.FullCornerFixedDeficitMoment
public import Papers.erdos_625.FullCornerVertexRatioAsymptotic
public import Mathlib.Tactic

/-!
# Uniform midpoint full-corner `mu` activity

This module isolates the analytic activity estimate consumed by the finite
full-corner aggregate.  It deliberately proves no partial-diagonal sum
estimate, no eventual full-corner smallness, and no empty or central range.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open Filter
open scoped BigOperators Topology

noncomputable section


private theorem midpointMultiplicity_le_n
    (n K : Nat) (hround : MidpointRoundingAdmissible n (phaseNat n) K) :
    ∀ i : Fin 4, midpointMultiplicity n (phaseNat n) K i ≤ n := by
  have hcd := midpointMultiplicity_count_deficit_intDisplacement n (phaseNat n) K hround
  have hcount := hcd.1
  have hmom := hcd.2.1
  have hAlpha : 5 < phaseNat n := hround.1
  have hnK : n ≤ phaseNat n * K := hround.2.2.1
  have hDeficitLeFive : ∀ i : Fin 4, fourDeficit i ≤ 5 := by
    intro i
    have hi := i.isLt
    simp only [fourDeficit]
    omega
  have hDeficitLe : ∀ i : Fin 4, fourDeficit i ≤ phaseNat n :=
    fun i => (hDeficitLeFive i).trans hAlpha.le
  have hsplit :
      (∑ i : Fin 4,
          midpointPartialDiagonalSize (phaseNat n) i *
            midpointMultiplicity n (phaseNat n) K i) +
        (∑ i : Fin 4,
          tangentDeficitNat i *
            midpointMultiplicity n (phaseNat n) K i) =
          phaseNat n * K := by
    have hstep :
        (∑ i : Fin 4,
            midpointPartialDiagonalSize (phaseNat n) i *
              midpointMultiplicity n (phaseNat n) K i) +
          (∑ i : Fin 4,
            tangentDeficitNat i *
              midpointMultiplicity n (phaseNat n) K i) =
            ∑ i : Fin 4,
              phaseNat n * midpointMultiplicity n (phaseNat n) K i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have ht : tangentDeficitNat i = fourDeficit i := rfl
      simp only [midpointPartialDiagonalSize, ht, ← Nat.add_mul]
      rw [Nat.sub_add_cancel (hDeficitLe i)]
    rw [hstep, ← Finset.mul_sum, hcount]
  have hmass :
      selectedVertexMass
          (midpointPartialDiagonalSize (phaseNat n))
          (midpointMultiplicity n (phaseNat n) K) = n := by
    rw [midpointDeficit] at hmom
    unfold selectedVertexMass
    obtain ⟨P, hP⟩ : ∃ P, phaseNat n * K = P := ⟨_, rfl⟩
    rw [hP] at hsplit hmom hnK
    omega
  have hSizePos : ∀ i : Fin 4, 0 < midpointPartialDiagonalSize (phaseNat n) i := by
    intro i
    have hd5 := hDeficitLeFive i
    simp only [midpointPartialDiagonalSize]
    omega
  have hKle : K ≤ n := by
    calc
      K = ∑ i : Fin 4, midpointMultiplicity n (phaseNat n) K i := hcount.symm
      _ ≤ ∑ i : Fin 4,
          midpointPartialDiagonalSize (phaseNat n) i *
            midpointMultiplicity n (phaseNat n) K i :=
        Finset.sum_le_sum fun i _ => Nat.le_mul_of_pos_left _ (hSizePos i)
      _ = n := hmass
  intro i
  have hle :
      midpointMultiplicity n (phaseNat n) K i ≤
        ∑ j : Fin 4, midpointMultiplicity n (phaseNat n) K j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [hcount] at hle
  exact hle.trans hKle

private theorem fullCorner_mu_le_inv_cube
    {n : Nat} {i : Fin 4}
    (hAlpha : 5 < phaseNat n) (hTwo : 2 * phaseNat n ≤ n)
    (hFix : Real.log (mu n (phaseNat n - fourDeficit i)) / logOrder n -
        (phaseDelta n + (fourDeficit i : Real)) < (1 / 4 : Real))
    (hVert :
      ((midpointPartialDiagonalSize (phaseNat n) i : Real) *
          Real.log
            (((n / 32 + midpointPartialDiagonalSize (phaseNat n) i : Nat) : Real) /
              (n : Real))) /
          logOrder n < (-19 / 2 : Real)) :
    mu (n / 32 + midpointPartialDiagonalSize (phaseNat n) i)
      (midpointPartialDiagonalSize (phaseNat n) i) ≤ ((n : Real) ^ 3)⁻¹ := by
  let s : Nat := midpointPartialDiagonalSize (phaseNat n) i
  let v : Nat := n / 32 + s
  have hd5 : fourDeficit i ≤ 5 := by
    have hi := i.isLt
    simp only [fourDeficit]
    omega
  have hsPos : 0 < s := by
    simp only [s, midpointPartialDiagonalSize]
    omega
  have hsPhase : s ≤ phaseNat n := Nat.sub_le _ _
  have hsv : s ≤ v := by dsimp [v]; omega
  have hvPos : 0 < v := lt_of_lt_of_le hsPos hsv
  have hnPos : 0 < n := by omega
  have hnOne : 1 < n := by omega
  have hnRPos : (0 : Real) < (n : Real) := by exact_mod_cast hnPos
  have hLogPos : 0 < logOrder n := by
    rw [logOrder]
    exact Real.log_pos (by exact_mod_cast hnOne)
  have hQuotTwo : 2 * (n / 32) ≤ n :=
    (show 2 * (n / 32) ≤ (n / 32) * 32 by omega).trans (Nat.div_mul_le_self n 32)
  have hvn : v ≤ n := by dsimp [v]; omega
  have hsn : s ≤ n := hsv.trans hvn
  have hScale : mu v s ≤ mu n s * ((v : Real) / (n : Real)) ^ s :=
    mu_le_mu_mul_vertex_ratio_pow (n := n) (v := v) (s := s) hnPos hsv hvn
  have hdR : (fourDeficit i : Real) ≤ 5 := by exact_mod_cast hd5
  have hFix' :
      Real.log (mu n s) / logOrder n -
        (phaseDelta n + (fourDeficit i : Real)) < (1 / 4 : Real) := hFix
  have hVert' :
      ((s : Real) * Real.log ((v : Real) / (n : Real))) / logOrder n < (-19 / 2 : Real) := hVert
  have hNorm' :
      (Real.log (mu n s) + (s : Real) * Real.log ((v : Real) / (n : Real))) /
        logOrder n ≤ (-3 : Real) := by
    rw [add_div]
    linarith [hFix', hVert', hdR, phaseDelta_nonneg n, phaseDelta_lt_one n]
  have hLogSum :
      Real.log (mu n s) + (s : Real) * Real.log ((v : Real) / (n : Real)) ≤
        (-3 : Real) * logOrder n :=
    (div_le_iff₀ hLogPos).mp hNorm'
  have hMuPos : 0 < mu n s := mu_pos hsn
  have hvRPos : (0 : Real) < (v : Real) := by exact_mod_cast hvPos
  have hPowPos : 0 < ((v : Real) / (n : Real)) ^ s := pow_pos (div_pos hvRPos hnRPos) s
  have hLogProd :
      Real.log (mu n s * ((v : Real) / (n : Real)) ^ s) ≤ (-3 : Real) * logOrder n := by
    rw [Real.log_mul hMuPos.ne' hPowPos.ne', Real.log_pow]
    exact hLogSum
  have hExp : Real.exp ((-3 : Real) * logOrder n) = ((n : Real) ^ 3)⁻¹ := by
    rw [logOrder]
    have hpowlog : (-3 : Real) * Real.log (n : Real) = -Real.log ((n : Real) ^ 3) := by
      rw [Real.log_pow]; ring
    rw [hpowlog, Real.exp_neg, Real.exp_log (pow_pos hnRPos 3)]
  have hDecay : mu n s * ((v : Real) / (n : Real)) ^ s ≤ ((n : Real) ^ 3)⁻¹ :=
    ((Real.log_le_iff_le_exp (mul_pos hMuPos hPowPos)).mp hLogProd).trans_eq hExp
  exact hScale.trans hDecay

/-- Uniformly over every admissible midpoint rounding, the sum of the four
canonical full-corner `mu` activities tends to zero. -/
theorem eventually_sum_midpointPartialDiagonal_fullCorner_mu_activity_le
    (epsilon : Real) (hepsilon : 0 < epsilon) :
    ∀ᶠ n : Nat in atTop,
      ∀ K : Nat,
        MidpointRoundingAdmissible n (phaseNat n) K →
          (∑ i : Fin 4,
            2 * (midpointMultiplicity n (phaseNat n) K i : Real) *
              mu (n / 32 + midpointPartialDiagonalSize (phaseNat n) i)
                 (midpointPartialDiagonalSize (phaseNat n) i)) ≤ epsilon := by
  have hFixed :
      ∀ᶠ n : Nat in atTop, ∀ i : Fin 4,
        Real.log (mu n (phaseNat n - fourDeficit i)) / logOrder n -
            (phaseDelta n + (fourDeficit i : Real)) < (1 / 4 : Real) :=
    Filter.eventually_all.mpr fun i =>
      (log_mu_phaseNat_sub_fourDeficit_div_logOrder_sub_phaseDelta_add_tendsto_zero
        i).eventually_lt_const (by norm_num : (0 : Real) < 1 / 4)
  have hVertex :
      ∀ᶠ n : Nat in atTop, ∀ i : Fin 4,
        ((midpointPartialDiagonalSize (phaseNat n) i : Real) *
            Real.log
              (((n / 32 + midpointPartialDiagonalSize (phaseNat n) i : Nat) : Real) /
                (n : Real))) /
            logOrder n < (-19 / 2 : Real) :=
    Filter.eventually_all.mpr fun i =>
      (midpointFullCornerVertexRatio_logExponent_tendsto_neg_ten
        i).eventually_lt_const (by norm_num : (-10 : Real) < (-19 / 2 : Real))
  have hEpsilon : ∀ᶠ n : Nat in atTop, (8 : Real) / (n : Real) < epsilon :=
    (tendsto_const_div_atTop_nhds_zero_nat (8 : Real)).eventually_lt_const hepsilon
  filter_upwards
    [hFixed, hVertex, eventually_two_mul_phaseNat_le, hEpsilon]
      with n hFixedN hVertexN hTwo hEpsilonN
  intro K hround
  have hAlpha : 5 < phaseNat n := hround.1
  have hCoordLe := midpointMultiplicity_le_n n K hround
  have hnPos : 0 < n := by omega
  have hnRPos : (0 : Real) < (n : Real) := by exact_mod_cast hnPos
  have hActivity :
      ∀ i : Fin 4,
        2 * (midpointMultiplicity n (phaseNat n) K i : Real) *
            mu (n / 32 + midpointPartialDiagonalSize (phaseNat n) i)
              (midpointPartialDiagonalSize (phaseNat n) i) ≤
          2 / (n : Real) ^ 2 := by
    intro i
    have hMuV := fullCorner_mu_le_inv_cube hAlpha hTwo (hFixedN i) (hVertexN i)
    have hmR : (midpointMultiplicity n (phaseNat n) K i : Real) ≤ (n : Real) := by
      exact_mod_cast hCoordLe i
    calc
      2 * (midpointMultiplicity n (phaseNat n) K i : Real) *
            mu (n / 32 + midpointPartialDiagonalSize (phaseNat n) i)
              (midpointPartialDiagonalSize (phaseNat n) i)
          ≤ 2 * (n : Real) *
              mu (n / 32 + midpointPartialDiagonalSize (phaseNat n) i)
                (midpointPartialDiagonalSize (phaseNat n) i) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmR (by norm_num))
          (mu_nonneg _ _)
      _ ≤ 2 * (n : Real) * ((n : Real) ^ 3)⁻¹ :=
        mul_le_mul_of_nonneg_left hMuV (by positivity)
      _ = 2 / (n : Real) ^ 2 := by field_simp [hnRPos.ne']
  calc
    (∑ i : Fin 4,
      2 * (midpointMultiplicity n (phaseNat n) K i : Real) *
        mu (n / 32 + midpointPartialDiagonalSize (phaseNat n) i)
          (midpointPartialDiagonalSize (phaseNat n) i))
      ≤ ∑ _i : Fin 4, 2 / (n : Real) ^ 2 := Finset.sum_le_sum fun i _ => hActivity i
    _ = 8 / (n : Real) ^ 2 := by rw [Fin.sum_univ_four]; ring
    _ ≤ 8 / (n : Real) := by
      rw [div_le_div_iff₀ (pow_pos hnRPos 2) hnRPos]
      have hnROne : (1 : Real) ≤ (n : Real) := by
        exact_mod_cast (show 1 ≤ n by omega)
      nlinarith [mul_nonneg hnRPos.le (sub_nonneg.mpr hnROne)]
    _ ≤ epsilon := le_of_lt hEpsilonN

end

end Erdos625

end

end Papers.erdos_625
