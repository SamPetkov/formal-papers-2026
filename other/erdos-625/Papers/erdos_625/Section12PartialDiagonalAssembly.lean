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

public import Papers.erdos_625.Section12ConcreteSignedFirstMoment
public import Papers.erdos_625.PartialDiagonalEmptyRangeAsymptotic
public import Papers.erdos_625.PartialDiagonalFourDeficitRateBridge
public import Papers.erdos_625.PartialDiagonalMidpointRhoIdentity
public import Papers.erdos_625.FullCornerMidpointAggregate
public import Mathlib.Tactic
public import Papers.erdos_625.Section12PartialDiagonalAssemblyAux

/-!
# Section XII: partial diagonal assembly (part 2, continuing `Section12PartialDiagonalAssemblyAux`)
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open Filter Set
open scoped BigOperators Topology
open MidpointPartialDiagonalAux

noncomputable section

/-! ### Pointwise central decay -/

private theorem phaseMidpointCentral_rho_rate_le
    (n : Nat)
    (hAlphaLarge : (384 : Real) ≤ (phaseNat n : Real))
    (hAlphaLog : logOrder n ≤ (phaseNat n : Real))
    (hLogLogPos : 0 < logLogOrder n)
    (hTargetUpper :
      fourSizeTarget n (phaseNat n)
        (phaseCochromaticMidpointIndex n : Real) ≤ 4)
    (hadm : MidpointRoundingAdmissible n (phaseNat n)
      (phaseCochromaticMidpointIndex n))
    (ell : Fin 4 → Nat)
    (hell : IsPartialSubprofile
      (midpointMultiplicity n (phaseNat n)
        (phaseCochromaticMidpointIndex n)) ell)
    (hNotEmpty : ¬ midpointPartialDiagonalEmptyRange n ell)
    (hNotFull : ¬ (n - selectedVertexMass
      (midpointPartialDiagonalSize (phaseNat n)) ell ≤ n / 32)) :
    (n : Real) * midpointPartialDiagonalRho n (phaseNat n) ell *
          Real.log (midpointPartialDiagonalRho n (phaseNat n) ell) +
        (phaseCochromaticMidpointIndex n : Real) *
          (q / 2 * (phaseNat n : Real) *
            (phaseMidpointResidualDeficit n ell -
              fourSizeTarget n (phaseNat n)
                  (phaseCochromaticMidpointIndex n : Real) *
                phaseMidpointResidualFraction n ell)) ≤
      -(1 / 5000 : Real) *
          (phaseCochromaticMidpointIndex n : Real) *
          (phaseNat n : Real) * phaseMidpointSelectedFraction n ell +
        384 * (phaseCochromaticMidpointIndex n : Real) *
          phaseMidpointSelectedFraction n ell +
        4 * (phaseCochromaticMidpointIndex n : Real) := by
  let K : Nat := phaseCochromaticMidpointIndex n
  let a : Real := (phaseNat n : Real)
  let p : Fin 4 → Real := midpointPartialDiagonalP n (phaseNat n) K
  let y : Fin 4 → Real := midpointPartialDiagonalY K ell
  let T : Real := fourSizeTarget n (phaseNat n) (K : Real)
  let R : Real := ∑ i : Fin 4, (p i - y i)
  let Y : Real := ∑ i : Fin 4, y i
  let Ir : Real := ∑ i : Fin 4, (fourDeficit i : Real) * (p i - y i)
  let rho : Real := midpointPartialDiagonalRho n (phaseNat n) ell
  have hKnat : 0 < K := hadm.2.1
  have hK : 0 < (K : Real) := by exact_mod_cast hKnat
  have ha : 0 < a := by dsimp [a]; linarith
  have hpFacts := midpointPartialDiagonalP_facts n (phaseNat n) K hadm
  have hpSum : ∑ i : Fin 4, p i = 1 := by simpa only [p] using hpFacts.2.2.1
  have hpMean : ∑ i : Fin 4, (fourDeficit i : Real) * p i = T := by
    simpa only [p, T] using hpFacts.2.2.2
  have hyNonneg : ∀ i, 0 ≤ y i := by
    intro i
    dsimp [y, midpointPartialDiagonalY]
    positivity
  have hyLe : ∀ i, y i ≤ p i := by
    intro i
    dsimp [y, p, midpointPartialDiagonalY, midpointPartialDiagonalP]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hell i) (Nat.cast_nonneg K)
  have hYNonneg : 0 ≤ Y := Finset.sum_nonneg fun i _ ↦ hyNonneg i
  have hR : R = 1 - Y := by
    dsimp [R]
    rw [Finset.sum_sub_distrib, hpSum]
  have hScale := phaseMidpointCentral_scale_facts n hAlphaLarge hAlphaLog
    hLogLogPos hTargetUpper hadm ell hell hNotEmpty hNotFull
  have hRlow : (1 : Real) / 64 ≤ R := by
    simpa only [R, p, y, K, phaseMidpointResidualFraction] using hScale.1
  have hRone : R ≤ 1 := by
    simpa only [R, p, y, K, phaseMidpointResidualFraction] using hScale.2.1
  have hRnonneg : 0 ≤ R := (by norm_num : (0 : Real) ≤ 1 / 64).trans hRlow
  have hRhoLow : (1 : Real) / 64 ≤ rho := by
    simpa only [rho] using hScale.2.2.1
  have hRhoOne : rho ≤ 1 := by
    simpa only [rho] using hScale.2.2.2.1
  have hDiff : |rho - R| ≤ 6 * Y / a := by
    simpa only [rho, R, Y, p, y, K, a,
      phaseMidpointResidualFraction, phaseMidpointSelectedFraction] using
        hScale.2.2.2.2.1
  have hTupper : T ≤ 4 := by simpa only [T, K] using hTargetUpper
  have hTpos : 0 < T := by
    have := hadm.2.2.2.1.1
    simpa only [T, K] using (lt_trans (by norm_num : (0 : Real) < 2) this)
  have hRate : partialDiagonalRate T R Ir ≤ -Y / 5000 := by
    have h := partialDiagonalRate_uniform_negative_fourDeficit T p y hTupper
      hyNonneg hyLe hpSum hpMean hRlow
    change partialDiagonalRate T R Ir ≤ -(1 - R) / 5000 at h
    calc
      partialDiagonalRate T R Ir = partialDiagonalRate T (1 - Y) Ir := by rw [hR]
      _ ≤ -(1 - (1 - Y)) / 5000 := by simpa only [hR] using h
      _ = -Y / 5000 := by ring
  have hMass : (n : Real) = (K : Real) * (a - T) := by
    dsimp [a, T, fourSizeTarget]
    field_simp [hK.ne']
    ring
  have hnNonneg : (0 : Real) ≤ n := Nat.cast_nonneg n
  have hnLe : (n : Real) ≤ (K : Real) * a := by
    rw [hMass]
    nlinarith [hK.le, hTpos.le]
  have hRhoLip := mul_log_le_mul_log_add_sixtyFour_abs_sub
    hRhoLow hRlow hRhoOne hRone
  have hRhoTerm :
      (n : Real) * rho * Real.log rho ≤
        (n : Real) * (R * Real.log R) + 384 * (K : Real) * Y := by
    have hLipScaled := mul_le_mul_of_nonneg_left hRhoLip hnNonneg
    have hErrNonneg : 0 ≤ 6 * Y / a := div_nonneg
      (mul_nonneg (by norm_num) hYNonneg) ha.le
    have hErr :
        (n : Real) * 64 * |rho - R| ≤ 384 * (K : Real) * Y := by
      calc
        (n : Real) * 64 * |rho - R| ≤
            (n : Real) * 64 * (6 * Y / a) :=
          mul_le_mul_of_nonneg_left hDiff
            (mul_nonneg hnNonneg (by norm_num))
        _ ≤ ((K : Real) * a) * 64 * (6 * Y / a) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hnLe (by norm_num)) hErrNonneg
        _ = 384 * (K : Real) * Y := by field_simp [ha.ne']; ring
    linarith
  have hNegRLog : -(R * Real.log R) ≤ 1 := by
    have hrel := ProfileEntropyS4.neg_mul_log_add_mul_log_le_sub
      hRnonneg (by norm_num : (0 : Real) < 1)
    norm_num at hrel
    linarith
  have hNegRLogNonneg : 0 ≤ -(R * Real.log R) := by
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hRnonneg
      (Real.log_nonpos hRnonneg hRone))
  have hTError : -(T * (R * Real.log R)) ≤ 4 := by
    have hmul := mul_le_mul hTupper hNegRLog hNegRLogNonneg
      (by norm_num : (0 : Real) ≤ 4)
    calc
      -(T * (R * Real.log R)) = T * (-(R * Real.log R)) := by ring
      _ ≤ 4 * 1 := hmul
      _ = 4 := by ring
  have hRateScaled := mul_le_mul_of_nonneg_left hRate
    (mul_nonneg hK.le ha.le)
  have hTScaled := mul_le_mul_of_nonneg_left hTError hK.le
  have hIdentity :
      (n : Real) * (R * Real.log R) +
          (K : Real) * (q / 2 * a * (Ir - T * R)) =
        (K : Real) * a * partialDiagonalRate T R Ir -
          (K : Real) * T * (R * Real.log R) := by
    rw [hMass]
    unfold partialDiagonalRate
    ring
  change (n : Real) * rho * Real.log rho +
      (K : Real) * (q / 2 * a * (Ir - T * R)) ≤
    -(1 / 5000 : Real) * (K : Real) * a * Y +
      384 * (K : Real) * Y + 4 * (K : Real)
  calc
    (n : Real) * rho * Real.log rho +
          (K : Real) * (q / 2 * a * (Ir - T * R)) ≤
        ((n : Real) * (R * Real.log R) + 384 * (K : Real) * Y) +
          (K : Real) * (q / 2 * a * (Ir - T * R)) :=
      add_le_add hRhoTerm le_rfl
    _ = ((n : Real) * (R * Real.log R) +
          (K : Real) * (q / 2 * a * (Ir - T * R))) +
        384 * (K : Real) * Y := by ring
    _ = ((K : Real) * a * partialDiagonalRate T R Ir -
          (K : Real) * T * (R * Real.log R)) +
        384 * (K : Real) * Y := by rw [hIdentity]
    _ = ((K : Real) * a * partialDiagonalRate T R Ir +
          (K : Real) * (-(T * (R * Real.log R)))) +
        384 * (K : Real) * Y := by ring
    _ ≤ ((K : Real) * a * (-Y / 5000) + (K : Real) * 4) +
        384 * (K : Real) * Y :=
      add_le_add (add_le_add hRateScaled hTScaled) le_rfl
    _ = -(1 / 5000 : Real) * (K : Real) * a * Y +
        384 * (K : Real) * Y + 4 * (K : Real) := by ring

private theorem phaseMidpointCentral_log_weight_le
    (n : Nat) (C : Real)
    (hAlphaLarge : (384 : Real) ≤ (phaseNat n : Real))
    (hAlphaLog : logOrder n ≤ (phaseNat n : Real))
    (hLogLogPos : 0 < logLogOrder n)
    (hTargetUpper :
      fourSizeTarget n (phaseNat n)
        (phaseCochromaticMidpointIndex n : Real) ≤ 4)
    (hadm : MidpointRoundingAdmissible n (phaseNat n)
      (phaseCochromaticMidpointIndex n))
    (hEavg :
      ∑ i : Fin 4,
          midpointPartialDiagonalP n (phaseNat n)
              (phaseCochromaticMidpointIndex n) i *
            midpointPartialDiagonalE n (phaseNat n)
              (phaseCochromaticMidpointIndex n) i ≤ 4)
    (hcenter : ∀ i : Fin 4,
      |midpointPartialDiagonalE n (phaseNat n)
            (phaseCochromaticMidpointIndex n) i -
          midpointPartialDiagonalE n (phaseNat n)
            (phaseCochromaticMidpointIndex n) (0 : Fin 4) +
          q / 2 * (phaseNat n : Real) *
            ((fourDeficit i : Real) - 2)| ≤
        (1 / 40000 : Real) * (phaseNat n : Real))
    (ell : Fin 4 → Nat)
    (hell : IsPartialSubprofile
      (midpointMultiplicity n (phaseNat n)
        (phaseCochromaticMidpointIndex n)) ell)
    (hNotEmpty : ¬ midpointPartialDiagonalEmptyRange n ell)
    (hNotFull : ¬ (n - selectedVertexMass
      (midpointPartialDiagonalSize (phaseNat n)) ell ≤ n / 32))
    (hEnvelope :
      Real.log
          (partialDiagonalWeight n
            (midpointPartialDiagonalSize (phaseNat n))
            (midpointMultiplicity n (phaseNat n)
              (phaseCochromaticMidpointIndex n)) ell) ≤
        (n : Real) * midpointPartialDiagonalRho n (phaseNat n) ell *
            Real.log (midpointPartialDiagonalRho n (phaseNat n) ell) +
          (phaseCochromaticMidpointIndex n : Real) *
            ∑ i : Fin 4,
              (2 * midpointPartialDiagonalP n (phaseNat n)
                    (phaseCochromaticMidpointIndex n) i *
                    Real.log (midpointPartialDiagonalP n (phaseNat n)
                      (phaseCochromaticMidpointIndex n) i) -
                2 * midpointPartialDiagonalZ n (phaseNat n)
                    (phaseCochromaticMidpointIndex n) ell i *
                    Real.log (midpointPartialDiagonalZ n (phaseNat n)
                      (phaseCochromaticMidpointIndex n) ell i) -
                midpointPartialDiagonalY (phaseCochromaticMidpointIndex n) ell i *
                    Real.log (midpointPartialDiagonalY
                      (phaseCochromaticMidpointIndex n) ell i) -
                midpointPartialDiagonalY (phaseCochromaticMidpointIndex n) ell i +
                midpointPartialDiagonalY (phaseCochromaticMidpointIndex n) ell i *
                    midpointPartialDiagonalE n (phaseNat n)
                      (phaseCochromaticMidpointIndex n) i) +
          C * logOrder n) :
    Real.log
        (partialDiagonalWeight n
          (midpointPartialDiagonalSize (phaseNat n))
          (midpointMultiplicity n (phaseNat n)
            (phaseCochromaticMidpointIndex n)) ell) ≤
      -(3 / 20000 : Real) *
          (phaseCochromaticMidpointIndex n : Real) *
          (phaseNat n : Real) * phaseMidpointSelectedFraction n ell +
        388 * (phaseCochromaticMidpointIndex n : Real) *
          phaseMidpointSelectedFraction n ell +
        8 * (phaseCochromaticMidpointIndex n : Real) + C * logOrder n := by
  let K : Nat := phaseCochromaticMidpointIndex n
  let a : Real := (phaseNat n : Real)
  let p : Fin 4 → Real := midpointPartialDiagonalP n (phaseNat n) K
  let y : Fin 4 → Real := midpointPartialDiagonalY K ell
  let E : Fin 4 → Real := midpointPartialDiagonalE n (phaseNat n) K
  let T : Real := fourSizeTarget n (phaseNat n) (K : Real)
  let R : Real := ∑ i : Fin 4, (p i - y i)
  let Y : Real := ∑ i : Fin 4, y i
  let Ir : Real := ∑ i : Fin 4, (fourDeficit i : Real) * (p i - y i)
  let rho : Real := midpointPartialDiagonalRho n (phaseNat n) ell
  have hKnat : 0 < K := hadm.2.1
  have hK : 0 < (K : Real) := by exact_mod_cast hKnat
  have hpFacts := midpointPartialDiagonalP_facts n (phaseNat n) K hadm
  have hpPos : ∀ i, 0 < p i := by simpa only [p] using hpFacts.1
  have hpOne : ∀ i, p i ≤ 1 := by simpa only [p] using hpFacts.2.1
  have hpSum : ∑ i : Fin 4, p i = 1 := by simpa only [p] using hpFacts.2.2.1
  have hpMean : ∑ i : Fin 4, (fourDeficit i : Real) * p i = T := by
    simpa only [p, T] using hpFacts.2.2.2
  have hyNonneg : ∀ i, 0 ≤ y i := by
    intro i
    dsimp [y, midpointPartialDiagonalY]
    positivity
  have hyLe : ∀ i, y i ≤ p i := by
    intro i
    dsimp [y, p, midpointPartialDiagonalY, midpointPartialDiagonalP]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hell i) (Nat.cast_nonneg K)
  have hYNonneg : 0 ≤ Y := Finset.sum_nonneg fun i _ ↦ hyNonneg i
  have hR : R = 1 - Y := by
    dsimp [R]
    rw [Finset.sum_sub_distrib, hpSum]
  have hEntropy :
      (∑ i : Fin 4,
        (2 * p i * Real.log (p i) -
          2 * (p i - y i) * Real.log (p i - y i) -
          y i * Real.log (y i) - y i)) ≤ 4 :=
    partialDiagonal_sum_coordinateEntropy_le_four p y hpPos hpOne hyNonneg hyLe
  have hCorrection :
      T * Y - ∑ i : Fin 4, (fourDeficit i : Real) * y i = Ir - T * R := by
    have hIr : Ir = T - ∑ i : Fin 4, (fourDeficit i : Real) * y i := by
      dsimp [Ir]
      calc
        _ = (∑ i : Fin 4, (fourDeficit i : Real) * p i) -
            ∑ i : Fin 4, (fourDeficit i : Real) * y i := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by rw [hpMean]
    rw [hIr, hR]
    ring
  have hYEraw := midpointPartialDiagonal_sum_y_mul_E_le
    n (phaseNat n) K ell (1 / 40000 : Real) (by norm_num) hadm hell
    (by simpa only [E, K] using hcenter)
  have hYEraw' :
      (∑ i : Fin 4, y i * E i) ≤
        Y * (∑ i : Fin 4, p i * E i) +
          q / 2 * a *
            ((∑ i : Fin 4, (fourDeficit i : Real) * p i) * Y -
              ∑ i : Fin 4, (fourDeficit i : Real) * y i) +
          2 * (1 / 40000 : Real) * a * Y := by
    simpa only [p, y, E, Y, a] using hYEraw
  have hYE :
      (∑ i : Fin 4, y i * E i) ≤
        4 * Y + q / 2 * a * (Ir - T * R) +
          (1 / 20000 : Real) * a * Y := by
    have hScaledE := mul_le_mul_of_nonneg_left hEavg hYNonneg
    rw [hpMean, hCorrection] at hYEraw'
    linarith
  have hBase :
      (n : Real) * rho * Real.log rho +
          (K : Real) * (q / 2 * a * (Ir - T * R)) ≤
        -(1 / 5000 : Real) * (K : Real) * a * Y +
          384 * (K : Real) * Y + 4 * (K : Real) := by
    simpa only [rho, K, a, T, R, Y, Ir, p, y,
      phaseMidpointResidualFraction, phaseMidpointSelectedFraction,
      phaseMidpointResidualDeficit] using
        phaseMidpointCentral_rho_rate_le n hAlphaLarge hAlphaLog hLogLogPos
          hTargetUpper hadm ell hell hNotEmpty hNotFull
  have hSplit :
      (∑ i : Fin 4,
        (2 * p i * Real.log (p i) -
          2 * (p i - y i) * Real.log (p i - y i) -
          y i * Real.log (y i) - y i + y i * E i)) =
        (∑ i : Fin 4,
          (2 * p i * Real.log (p i) -
            2 * (p i - y i) * Real.log (p i - y i) -
            y i * Real.log (y i) - y i)) +
          ∑ i : Fin 4, y i * E i := by
    rw [← Finset.sum_add_distrib]
  change Real.log
      (partialDiagonalWeight n (midpointPartialDiagonalSize (phaseNat n))
        (midpointMultiplicity n (phaseNat n) K) ell) ≤
    (n : Real) * rho * Real.log rho +
      (K : Real) *
        ∑ i : Fin 4,
          (2 * p i * Real.log (p i) -
            2 * (p i - y i) * Real.log (p i - y i) -
            y i * Real.log (y i) - y i + y i * E i) +
      C * logOrder n at hEnvelope
  rw [hSplit] at hEnvelope
  change Real.log
      (partialDiagonalWeight n (midpointPartialDiagonalSize (phaseNat n))
        (midpointMultiplicity n (phaseNat n) K) ell) ≤
    -(3 / 20000 : Real) * (K : Real) * a * Y +
      388 * (K : Real) * Y + 8 * (K : Real) + C * logOrder n
  nlinarith [mul_le_mul_of_nonneg_left hEntropy hK.le,
    mul_le_mul_of_nonneg_left hYE hK.le]

private theorem phaseMidpointCentral_log_weight_strong
    (n : Nat) (C : Real)
    (hC : 0 ≤ C)
    (hAlphaHuge : (3880000 : Real) ≤ (phaseNat n : Real))
    (hAlphaLog : logOrder n ≤ (phaseNat n : Real))
    (hLogLogHuge :
      2000000 * (8 + C) ≤ logLogOrder n)
    (hEight : 8 * logOrder n ≤
      (phaseCochromaticMidpointIndex n : Real))
    (hTargetUpper :
      fourSizeTarget n (phaseNat n)
        (phaseCochromaticMidpointIndex n : Real) ≤ 4)
    (hadm : MidpointRoundingAdmissible n (phaseNat n)
      (phaseCochromaticMidpointIndex n))
    (hEavg :
      ∑ i : Fin 4,
          midpointPartialDiagonalP n (phaseNat n)
              (phaseCochromaticMidpointIndex n) i *
            midpointPartialDiagonalE n (phaseNat n)
              (phaseCochromaticMidpointIndex n) i ≤ 4)
    (hcenter : ∀ i : Fin 4,
      |midpointPartialDiagonalE n (phaseNat n)
            (phaseCochromaticMidpointIndex n) i -
          midpointPartialDiagonalE n (phaseNat n)
            (phaseCochromaticMidpointIndex n) (0 : Fin 4) +
          q / 2 * (phaseNat n : Real) *
            ((fourDeficit i : Real) - 2)| ≤
        (1 / 40000 : Real) * (phaseNat n : Real))
    (ell : Fin 4 → Nat)
    (hell : IsPartialSubprofile
      (midpointMultiplicity n (phaseNat n)
        (phaseCochromaticMidpointIndex n)) ell)
    (hNotEmpty : ¬ midpointPartialDiagonalEmptyRange n ell)
    (hNotFull : ¬ (n - selectedVertexMass
      (midpointPartialDiagonalSize (phaseNat n)) ell ≤ n / 32))
    (hEnvelope :
      Real.log
          (partialDiagonalWeight n
            (midpointPartialDiagonalSize (phaseNat n))
            (midpointMultiplicity n (phaseNat n)
              (phaseCochromaticMidpointIndex n)) ell) ≤
        (n : Real) * midpointPartialDiagonalRho n (phaseNat n) ell *
            Real.log (midpointPartialDiagonalRho n (phaseNat n) ell) +
          (phaseCochromaticMidpointIndex n : Real) *
            ∑ i : Fin 4,
              (2 * midpointPartialDiagonalP n (phaseNat n)
                    (phaseCochromaticMidpointIndex n) i *
                    Real.log (midpointPartialDiagonalP n (phaseNat n)
                      (phaseCochromaticMidpointIndex n) i) -
                2 * midpointPartialDiagonalZ n (phaseNat n)
                    (phaseCochromaticMidpointIndex n) ell i *
                    Real.log (midpointPartialDiagonalZ n (phaseNat n)
                      (phaseCochromaticMidpointIndex n) ell i) -
                midpointPartialDiagonalY (phaseCochromaticMidpointIndex n) ell i *
                    Real.log (midpointPartialDiagonalY
                      (phaseCochromaticMidpointIndex n) ell i) -
                midpointPartialDiagonalY (phaseCochromaticMidpointIndex n) ell i +
                midpointPartialDiagonalY (phaseCochromaticMidpointIndex n) ell i *
                    midpointPartialDiagonalE n (phaseNat n)
                      (phaseCochromaticMidpointIndex n) i) +
          C * logOrder n) :
    Real.log
        (partialDiagonalWeight n
          (midpointPartialDiagonalSize (phaseNat n))
          (midpointMultiplicity n (phaseNat n)
            (phaseCochromaticMidpointIndex n)) ell) ≤
      -(phaseCochromaticMidpointIndex n : Real) * logLogOrder n /
        10000000 := by
  let K : Real := phaseCochromaticMidpointIndex n
  let a : Real := phaseNat n
  let Y : Real := phaseMidpointSelectedFraction n ell
  have hK : 0 < K := by
    dsimp [K]
    exact_mod_cast hadm.2.1
  have hY : 0 ≤ Y := by
    dsimp [Y, phaseMidpointSelectedFraction, midpointPartialDiagonalY]
    positivity
  have hLogLogPos : 0 < logLogOrder n := by
    nlinarith [hC, hLogLogHuge]
  have hWeak := phaseMidpointCentral_log_weight_le n C
    (hAlphaHuge.trans' (by norm_num)) hAlphaLog hLogLogPos hTargetUpper
    hadm hEavg hcenter ell hell hNotEmpty hNotFull hEnvelope
  have hScale := phaseMidpointCentral_scale_facts n
    (hAlphaHuge.trans' (by norm_num)) hAlphaLog hLogLogPos hTargetUpper
    hadm ell hell hNotEmpty hNotFull
  have hSelected : logLogOrder n / 64 ≤ a * Y := by
    simpa only [a, Y] using hScale.2.2.2.2.2
  have hAbsorbY : 388 * K * Y ≤ (1 / 10000 : Real) * K * a * Y := by
    have hmul := mul_le_mul_of_nonneg_left hAlphaHuge
      (mul_nonneg hK.le hY)
    dsimp [K, a, Y] at hmul ⊢
    nlinarith
  have hCL : C * logOrder n ≤ C * K / 8 := by
    have hmul := mul_le_mul_of_nonneg_left hEight hC
    dsimp [K] at hmul ⊢
    nlinarith
  have hConstant : 8 * K + C * logOrder n ≤ (8 + C) * K := by
    have hCK : 0 ≤ C * K := mul_nonneg hC hK.le
    nlinarith
  have hLogAbsorb : (8 + C) * K ≤ K * logLogOrder n / 2000000 := by
    have hmul := mul_le_mul_of_nonneg_right hLogLogHuge hK.le
    nlinarith
  have hSelectedScaled : K * logLogOrder n / 64 ≤ K * a * Y := by
    have hmul := mul_le_mul_of_nonneg_left hSelected hK.le
    nlinarith
  dsimp [K, a, Y] at hAbsorbY hConstant hLogAbsorb hSelectedScaled
  nlinarith

/-! ### Central aggregate -/

private noncomputable def phaseMidpointCentralSum (n : Nat) : Real := by
  classical
  exact
    ∑ ell ∈
        (partialSubprofileBox
          (midpointMultiplicity n (phaseNat n)
            (phaseCochromaticMidpointIndex n))).filter
          (fun ell =>
            ¬ midpointPartialDiagonalEmptyRange n ell ∧
            ¬ (n - selectedVertexMass
              (midpointPartialDiagonalSize (phaseNat n)) ell ≤ n / 32)),
      partialDiagonalWeight n
        (midpointPartialDiagonalSize (phaseNat n))
        (midpointMultiplicity n (phaseNat n)
          (phaseCochromaticMidpointIndex n)) ell

private theorem phaseMidpointCentralSum_nonneg (n : Nat) :
    0 ≤ phaseMidpointCentralSum n := by
  classical
  unfold phaseMidpointCentralSum
  apply Finset.sum_nonneg
  intro ell hell
  have hbox := (Finset.mem_filter.mp hell).1
  exact (partialDiagonalWeight_pos n
    (midpointPartialDiagonalSize (phaseNat n))
    (midpointMultiplicity n (phaseNat n)
      (phaseCochromaticMidpointIndex n)) ell
    (mem_partialSubprofileBox.mp hbox)).le

private theorem tendsto_phaseMidpointCentralSum_zero :
    Tendsto phaseMidpointCentralSum atTop (nhds 0) := by
  classical
  obtain ⟨C, hC, N₀, hEnvelope⟩ :=
    partialDiagonal_log_upper_envelope_midpoint_fourDeficit
  have hAlphaHuge : ∀ᶠ n : Nat in atTop,
      (3880000 : Real) ≤ (phaseNat n : Real) := by
    filter_upwards
      [tendsto_logOrder_atTop.eventually_ge_atTop 3880000,
        eventually_logOrder_le_phaseNat_and_phaseNat_le_four_logOrder] with
        n hL hphase
    exact hL.trans hphase.1
  have hLogLogHuge : ∀ᶠ n : Nat in atTop,
      2000000 * (8 + C) ≤ logLogOrder n :=
    tendsto_logLogOrder_atTop.eventually_ge_atTop (2000000 * (8 + C))
  have hUpper : ∀ᶠ n : Nat in atTop,
      phaseMidpointCentralSum n ≤ Real.exp (-4 * logOrder n) := by
    filter_upwards
      [eventually_ge_atTop N₀,
        eventually_ge_atTop 3,
        hAlphaHuge,
        eventually_logOrder_le_phaseNat_and_phaseNat_le_four_logOrder,
        hLogLogHuge,
        eventually_eight_logOrder_le_phaseMidpointIndex,
        eventually_phaseMidpoint_fourSizeTarget_le_four,
        eventually_phaseCochromaticMidpointIndex_rounding_admissible,
        eventually_midpointPartialDiagonalE_average_le_four,
        eventually_abs_phaseCenteredEError_le (1 / 40000 : Real) (by norm_num),
        tendsto_logOrder_atTop.eventually_gt_atTop 0] with
      n hN₀ hn hAlpha hPhase hLogLog hEight hTarget hadm hEavg hcenter hLpos
    let K : Nat := phaseCochromaticMidpointIndex n
    let k : Fin 4 → Nat := midpointMultiplicity n (phaseNat n) K
    let box : Finset (Fin 4 → Nat) := partialSubprofileBox k
    let central : Finset (Fin 4 → Nat) := box.filter
      (fun ell =>
        ¬ midpointPartialDiagonalEmptyRange n ell ∧
        ¬ (n - selectedVertexMass
          (midpointPartialDiagonalSize (phaseNat n)) ell ≤ n / 32))
    let w : (Fin 4 → Nat) → Real := fun ell =>
      partialDiagonalWeight n
        (midpointPartialDiagonalSize (phaseNat n)) k ell
    have hPoint : ∀ ell ∈ central,
        w ell ≤ Real.exp (-(K : Real) * logLogOrder n / 10000000) := by
      intro ell hellCentral
      have hmem := Finset.mem_filter.mp hellCentral
      have hell : IsPartialSubprofile k ell :=
        mem_partialSubprofileBox.mp (by simpa only [box] using hmem.1)
      have henv := hEnvelope n (phaseNat n) K hN₀ hadm ell (by simpa only [k] using hell)
      have hlog := phaseMidpointCentral_log_weight_strong n C hC hAlpha
        hPhase.1 hLogLog hEight hTarget hadm hEavg
        (by simpa only [phaseCenteredEError, K] using hcenter)
        ell (by simpa only [k] using hell) hmem.2.1 hmem.2.2 henv
      have hwpos : 0 < w ell := by
        dsimp [w]
        exact partialDiagonalWeight_pos n
          (midpointPartialDiagonalSize (phaseNat n)) k ell hell
      rw [← Real.exp_log hwpos]
      exact Real.exp_le_exp.mpr (by simpa only [K, k, w] using hlog)
    have hSumPoint :
        phaseMidpointCentralSum n ≤
          (central.card : Real) *
            Real.exp (-(K : Real) * logLogOrder n / 10000000) := by
      have hLocal : (∑ ell ∈ central, w ell) ≤
          (central.card : Real) *
            Real.exp (-(K : Real) * logLogOrder n / 10000000) := by
        calc
          (∑ ell ∈ central, w ell) ≤
              ∑ _ell ∈ central,
                Real.exp (-(K : Real) * logLogOrder n / 10000000) := by
            exact Finset.sum_le_sum fun ell hell ↦ hPoint ell hell
          _ = (central.card : Real) *
              Real.exp (-(K : Real) * logLogOrder n / 10000000) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      simpa only [phaseMidpointCentralSum, central, box, w, k, K] using hLocal
    have hCount :=
      (midpointMultiplicity_count_deficit_intDisplacement
        n (phaseNat n) K hadm).1
    have hkLeK : ∀ i : Fin 4, k i ≤ K := by
      intro i
      have hi := Finset.single_le_sum
        (s := (Finset.univ : Finset (Fin 4)))
        (f := k) (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      simpa only [k, hCount] using hi
    have hMass := midpointMultiplicity_vertexMass n (phaseNat n) K hadm
    have hKleN : K ≤ n := by
      calc
        K = ∑ i : Fin 4, k i := by simpa only [k] using hCount.symm
        _ ≤ ∑ i : Fin 4,
            (phaseNat n - fourDeficit i) * k i := by
          apply Finset.sum_le_sum
          intro i _
          have hsize : 1 ≤ phaseNat n - fourDeficit i := by
            have hi := i.isLt
            have halpha := hadm.1
            simp only [fourDeficit]
            omega
          exact Nat.le_mul_of_pos_left _ hsize
        _ = n := by simpa only [k] using hMass
    have hkLeN : ∀ i : Fin 4, k i ≤ n :=
      fun i ↦ (hkLeK i).trans hKleN
    have hCardNat : central.card ≤ (n + 1) ^ 4 := by
      calc
        central.card ≤ box.card := Finset.card_filter_le _ _
        _ = ∏ i : Fin 4, (k i + 1) := by
          simpa only [box] using card_partialSubprofileBox k
        _ ≤ ∏ _i : Fin 4, (n + 1) := by
          exact Finset.prod_le_prod fun i _ ↦ Nat.add_le_add_right (hkLeN i) 1
        _ = (n + 1) ^ 4 := by norm_num [Fin.prod_univ_four]
    have hnR : (0 : Real) < (n : Real) := by exact_mod_cast (show 0 < n by omega)
    have hnTwo : 2 ≤ n := by omega
    have hSucc : ((n + 1 : Nat) : Real) ≤ (n : Real) ^ 2 := by
      exact_mod_cast (show n + 1 ≤ n ^ 2 by nlinarith)
    have hCardExp : (central.card : Real) ≤ Real.exp (8 * logOrder n) := by
      calc
        (central.card : Real) ≤ (((n + 1) ^ 4 : Nat) : Real) := by
          exact_mod_cast hCardNat
        _ = (((n + 1 : Nat) : Real) ^ 4) := by norm_cast
        _ ≤ (((n : Real) ^ 2) ^ 4) :=
          pow_le_pow_left₀ (by positivity) hSucc 4
        _ = (n : Real) ^ 8 := by ring
        _ = Real.exp (8 * logOrder n) := by
          rw [← Real.exp_log (pow_pos hnR 8), Real.log_pow]
          simp only [logOrder]
          ring
    have hW : (15000000 : Real) ≤ logLogOrder n := by
      nlinarith [hC, hLogLog]
    have hKnonneg : 0 ≤ (K : Real) := by positivity
    have hWnonneg : 0 ≤ logLogOrder n := by linarith
    have hProdLower :
        12 * logOrder n ≤ (K : Real) * logLogOrder n / 10000000 := by
      have hKW := mul_le_mul hEight hW
        (by norm_num : (0 : Real) ≤ 15000000) hKnonneg
      nlinarith
    calc
      phaseMidpointCentralSum n ≤
          (central.card : Real) *
            Real.exp (-(K : Real) * logLogOrder n / 10000000) := hSumPoint
      _ ≤ Real.exp (8 * logOrder n) *
            Real.exp (-(K : Real) * logLogOrder n / 10000000) :=
        mul_le_mul_of_nonneg_right hCardExp (Real.exp_pos _).le
      _ = Real.exp
          (8 * logOrder n - (K : Real) * logLogOrder n / 10000000) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp (-4 * logOrder n) :=
        Real.exp_le_exp.mpr (by linarith)
  have hDecay : Tendsto (fun n : Nat ↦ Real.exp (-4 * logOrder n))
      atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_logOrder_atTop.const_mul_atTop_of_neg (by norm_num))
  exact squeeze_zero'
    (Filter.Eventually.of_forall phaseMidpointCentralSum_nonneg)
    hUpper hDecay

/-! ### Three-range assembly -/

private noncomputable def phaseMidpointEmptySum (n : Nat) : Real := by
  classical
  exact
    ∑ ell ∈
        (partialSubprofileBox
          (midpointMultiplicity n (phaseNat n)
            (phaseCochromaticMidpointIndex n))).filter
          (fun ell => midpointPartialDiagonalEmptyRange n ell),
      partialDiagonalWeight n
        (midpointPartialDiagonalSize (phaseNat n))
        (midpointMultiplicity n (phaseNat n)
          (phaseCochromaticMidpointIndex n)) ell

private theorem tendsto_phaseMidpointEmptySum_one :
    Tendsto phaseMidpointEmptySum atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro epsilon hepsilon
  have hRange := eventually_sum_midpointPartialDiagonal_empty_mem_Icc
    (epsilon / 2) (half_pos hepsilon)
  have hEventually : ∀ᶠ n : Nat in atTop,
      dist (phaseMidpointEmptySum n) 1 < epsilon := by
    filter_upwards [hRange,
      eventually_phaseCochromaticMidpointIndex_rounding_admissible] with
        n hRangeN hadm
    have h := hRangeN (phaseCochromaticMidpointIndex n) hadm
    have h' : phaseMidpointEmptySum n ∈
        Set.Icc (1 : Real) (1 + epsilon / 2) := by
      simpa only [phaseMidpointEmptySum] using h
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [h'.1, h'.2]
  rw [Filter.eventually_atTop] at hEventually
  exact hEventually

private noncomputable def phaseMidpointRestrictedFullSum (n : Nat) : Real := by
  classical
  exact
    ∑ ell ∈
        (partialSubprofileBox
          (midpointMultiplicity n (phaseNat n)
            (phaseCochromaticMidpointIndex n))).filter
          (fun ell =>
            ¬ midpointPartialDiagonalEmptyRange n ell ∧
            n - selectedVertexMass
              (midpointPartialDiagonalSize (phaseNat n)) ell ≤ n / 32),
      partialDiagonalWeight n
        (midpointPartialDiagonalSize (phaseNat n))
        (midpointMultiplicity n (phaseNat n)
          (phaseCochromaticMidpointIndex n)) ell

private theorem phaseMidpointRestrictedFullSum_nonneg (n : Nat) :
    0 ≤ phaseMidpointRestrictedFullSum n := by
  classical
  unfold phaseMidpointRestrictedFullSum
  apply Finset.sum_nonneg
  intro ell hell
  have hbox := (Finset.mem_filter.mp hell).1
  exact (partialDiagonalWeight_pos n
    (midpointPartialDiagonalSize (phaseNat n))
    (midpointMultiplicity n (phaseNat n)
      (phaseCochromaticMidpointIndex n)) ell
    (mem_partialSubprofileBox.mp hbox)).le

private theorem phaseMidpointRestrictedFullSum_le (n : Nat) :
    phaseMidpointRestrictedFullSum n ≤ phaseMidpointFullCornerSum n := by
  classical
  unfold phaseMidpointRestrictedFullSum phaseMidpointFullCornerSum
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro ell hell
    have hmem := Finset.mem_filter.mp hell
    exact Finset.mem_filter.mpr ⟨hmem.1, hmem.2.2⟩
  · intro ell hell _
    have hbox := (Finset.mem_filter.mp hell).1
    exact (partialDiagonalWeight_pos n
      (midpointPartialDiagonalSize (phaseNat n))
      (midpointMultiplicity n (phaseNat n)
        (phaseCochromaticMidpointIndex n)) ell
      (mem_partialSubprofileBox.mp hbox)).le

private theorem tendsto_phaseMidpointRestrictedFullSum_zero :
    Tendsto phaseMidpointRestrictedFullSum atTop (nhds 0) :=
  squeeze_zero'
    (Filter.Eventually.of_forall phaseMidpointRestrictedFullSum_nonneg)
    (Filter.Eventually.of_forall phaseMidpointRestrictedFullSum_le)
    tendsto_phaseMidpointFullCornerSum_zero

private theorem phaseMidpoint_three_range_partition (n : Nat) :
    (∑ ell ∈ partialSubprofileBox
          (midpointMultiplicity n (phaseNat n)
            (phaseCochromaticMidpointIndex n)),
        partialDiagonalWeight n
          (midpointPartialDiagonalSize (phaseNat n))
          (midpointMultiplicity n (phaseNat n)
            (phaseCochromaticMidpointIndex n)) ell) =
      phaseMidpointEmptySum n + phaseMidpointCentralSum n +
        phaseMidpointRestrictedFullSum n := by
  classical
  let K : Nat := phaseCochromaticMidpointIndex n
  let k : Fin 4 → Nat := midpointMultiplicity n (phaseNat n) K
  let box : Finset (Fin 4 → Nat) := partialSubprofileBox k
  let empty : (Fin 4 → Nat) → Prop := fun ell =>
    midpointPartialDiagonalEmptyRange n ell
  let full : (Fin 4 → Nat) → Prop := fun ell =>
    n - selectedVertexMass
      (midpointPartialDiagonalSize (phaseNat n)) ell ≤ n / 32
  let w : (Fin 4 → Nat) → Real := fun ell =>
    partialDiagonalWeight n
      (midpointPartialDiagonalSize (phaseNat n)) k ell
  have hFirst := Finset.sum_filter_add_sum_filter_not box empty w
  have hSecond := Finset.sum_filter_add_sum_filter_not
    (box.filter fun ell => ¬ empty ell) (fun ell => ¬ full ell) w
  have hRest :
      (∑ ell ∈ box.filter (fun ell => ¬ empty ell), w ell) =
        (∑ ell ∈ box.filter
            (fun ell => ¬ empty ell ∧ ¬ full ell), w ell) +
          ∑ ell ∈ box.filter
            (fun ell => ¬ empty ell ∧ full ell), w ell := by
    rw [← hSecond]
    simp only [Finset.filter_filter, not_not]
  have hLocal :
      (∑ ell ∈ box, w ell) =
        (∑ ell ∈ box.filter empty, w ell) +
          (∑ ell ∈ box.filter
              (fun ell => ¬ empty ell ∧ ¬ full ell), w ell) +
          ∑ ell ∈ box.filter
              (fun ell => ¬ empty ell ∧ full ell), w ell := by
    calc
      (∑ ell ∈ box, w ell) =
          (∑ ell ∈ box.filter empty, w ell) +
            ∑ ell ∈ box.filter (fun ell => ¬ empty ell), w ell :=
        hFirst.symm
      _ = _ := by rw [hRest]; ring
  simpa only [K, k, box, empty, full, w, phaseMidpointEmptySum,
    phaseMidpointCentralSum, phaseMidpointRestrictedFullSum] using hLocal

/-- The canonical midpoint partial-diagonal multiplier has asymptotic mass
one.  The proof is the literal disjoint decomposition into the empty range,
the central range, and the restricted full-corner range. -/
theorem tendsto_sum_midpointPartialDiagonalWeight :
    Tendsto
      (fun n =>
        ∑ ell ∈ partialSubprofileBox
            (midpointMultiplicity n (phaseNat n)
              (phaseCochromaticMidpointIndex n)),
          partialDiagonalWeight n
            (midpointPartialDiagonalSize (phaseNat n))
            (midpointMultiplicity n (phaseNat n)
              (phaseCochromaticMidpointIndex n)) ell)
      atTop (nhds 1) := by
  have hSum := tendsto_phaseMidpointEmptySum_one.add
    (tendsto_phaseMidpointCentralSum_zero.add
      tendsto_phaseMidpointRestrictedFullSum_zero)
  norm_num at hSum
  exact hSum.congr' (Filter.Eventually.of_forall fun n => by
    simpa only [add_assoc] using (phaseMidpoint_three_range_partition n).symm)


end

end Erdos625

end

end Papers.erdos_625
