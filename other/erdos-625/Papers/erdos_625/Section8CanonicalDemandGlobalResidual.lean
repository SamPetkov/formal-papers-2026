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

public import Papers.erdos_625.UniformPMF
public import Papers.erdos_625.Section8CanonicalEventCardinality
public import Papers.erdos_625.Section8CanonicalDemandPartition
public import Papers.erdos_625.ConfigurationModelProbability
public import Papers.erdos_625.UniformEquivTransport
public import Papers.erdos_625.UniformSigmaTransport

/-!
# Section VIII: global canonical-demand/residual disintegration

The literal canonical-demand map decomposes every configuration matching into
its attained canonical demand, the unique labelled witness for that demand,
and the corresponding residual cap/no-return configuration.  The residual
type depends on the attained demand (and its witness), so the result is a
dependent finite sigma decomposition.  This is structural only: it neither
asserts a common residual law across demands nor proves a quantitative
high-skeleton estimate.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open scoped BigOperators ENNReal

noncomputable section

/-! Keep finite-event instances local, as in the fixed-fibre law modules. -/
/-- Auxiliary declaration `instFintypeCanonicalResidualCellEventGlobalResidual`. -/
local instance instFintypeCanonicalResidualCellEventGlobalResidual
    {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {demand : A -> B -> Nat} {row : A -> Nat} {col : B -> Nat}
    (witness : PrescribedDemandWitness demand row col) (U : Nat) :
    Fintype (canonicalResidualCellEvent witness U) :=
  Fintype.ofFinite _

/-- Auxiliary declaration `instFintypeCanonicalDemandEventGlobalResidual`. -/
local instance instFintypeCanonicalDemandEventGlobalResidual
    {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (demand : A -> B -> Nat) (row : A -> Nat) (col : B -> Nat) (U : Nat) :
    Fintype (canonicalDemandEvent demand row col U) :=
  Fintype.ofFinite _

/-- A nonzero entry retained by the literal canonical-demand map is strictly
above the half-cutoff. -/
theorem canonicalDemandOfMatching_high_of_ne_zero
    {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {row : A -> Nat} {col : B -> Nat}
    (matching : ConfigurationMatching row col) (U : Nat) (a : A) (b : B)
    (h : canonicalDemandOfMatching matching U a b ≠ 0) :
    U / 2 < canonicalDemandOfMatching matching U a b := by
  by_cases hhigh : U / 2 < configurationCellCount matching a b
  · simp [canonicalDemandOfMatching, canonicalHighDemand, hhigh]
  · simp [canonicalDemandOfMatching, canonicalHighDemand, hhigh] at h

/-- Every demand table in the finite image has a literal matching in its
canonical-demand fibre.  No total-balance or probability hypothesis is used. -/
theorem nonempty_canonicalDemandEvent_of_canonicalDemandImage
    {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (row : A -> Nat) (col : B -> Nat) (U : Nat)
    (demand : canonicalDemandImage row col U) :
    Nonempty (canonicalDemandEvent demand.val row col U) := by
  classical
  obtain ⟨matching, -, hmatching⟩ := Finset.mem_image.mp demand.property
  exact ⟨⟨matching, hmatching⟩⟩

/-- The strict high-demand premise for the fixed-fibre residual equivalence
is automatic for any demand table actually attained by a matching. -/
theorem canonicalDemandImage_high
    {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (row : A -> Nat) (col : B -> Nat) (U : Nat)
    (demand : canonicalDemandImage row col U)
    (a : A) (b : B) (h : demand.val a b ≠ 0) :
    U / 2 < demand.val a b := by
  classical
  obtain ⟨matching, -, hmatching⟩ := Finset.mem_image.mp demand.property
  have hnonzero : canonicalDemandOfMatching matching U a b ≠ 0 := by
    intro hzero
    apply h
    rw [← hmatching]
    exact hzero
  rw [← hmatching]
  exact canonicalDemandOfMatching_high_of_ne_zero matching U a b hnonzero

/-- Exact finite decomposition of every configuration matching into its
attained canonical demand, its labelled witness, and its residual canonical
event configuration.  The equivalence remains valid if the ambient matching
type is empty. -/
noncomputable def configurationMatchingEquivSigmaCanonicalDemandResidual
    {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (row : A -> Nat) (col : B -> Nat) (U : Nat) :
    ConfigurationMatching row col ≃
      Σ demand : canonicalDemandImage row col U,
        Σ witness : PrescribedDemandWitness demand.val row col,
          canonicalResidualCellEvent witness U :=
  (configurationMatchingEquivSigmaCanonicalDemandEvent row col U).trans
    (Equiv.sigmaCongrRight fun demand =>
      canonicalDemandEventEquivSigmaResidual demand.val row col U
        (canonicalDemandImage_high row col U demand))

/-- The uniform finite PMF on the global dependent canonical-demand/witness/
residual sigma space.  The equal-total hypothesis supplies its nonemptiness
through the matching equivalence; no individual demand fibre is assumed
nonempty separately. -/
noncomputable def uniformSigmaCanonicalDemandResidual
    {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (row : A -> Nat) (col : B -> Nat) (U : Nat)
    (htotal : ∑ a, row a = ∑ b, col b) :
    PMF
      (Σ demand : canonicalDemandImage row col U,
        Σ witness : PrescribedDemandWitness demand.val row col,
          canonicalResidualCellEvent witness U) := by
  letI : Nonempty (ConfigurationMatching row col) :=
    ⟨configurationMatchingEquiv row col htotal⟩
  let equivalence :=
    configurationMatchingEquivSigmaCanonicalDemandResidual row col U
  letI : Nonempty
      (Σ demand : canonicalDemandImage row col U,
        Σ witness : PrescribedDemandWitness demand.val row col,
          canonicalResidualCellEvent witness U) :=
    ⟨equivalence (Classical.choice inferInstance)⟩
  exact uniformPMF _

/-- With equal ambient stub totals, the uniform matching law transports
exactly to the uniform law on the full dependent canonical-demand/witness/
residual sigma space.  This is a finite-equivalence statement only. -/
theorem uniformConfigurationMatching_map_sigmaCanonicalDemandResidual
    {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (row : A -> Nat) (col : B -> Nat) (U : Nat)
    (htotal : ∑ a, row a = ∑ b, col b) :
    (uniformConfigurationMatching row col htotal).map
        (configurationMatchingEquivSigmaCanonicalDemandResidual row col U) =
      uniformSigmaCanonicalDemandResidual row col U htotal := by
  let : Nonempty (ConfigurationMatching row col) :=
    ⟨configurationMatchingEquiv row col htotal⟩
  let equivalence :=
    configurationMatchingEquivSigmaCanonicalDemandResidual row col U
  let : Nonempty
      (Σ demand : canonicalDemandImage row col U,
        Σ witness : PrescribedDemandWitness demand.val row col,
          canonicalResidualCellEvent witness U) :=
    ⟨equivalence (Classical.choice inferInstance)⟩
  change (uniformPMF (ConfigurationMatching row col)).map equivalence = _
  simpa only [uniformSigmaCanonicalDemandResidual] using
    (uniformOfFintype_map_equiv equivalence)

/-- The canonical-demand marginal of the ambient uniform matching law is
exactly proportional to the cardinality of its dependent witness/residual
fibre.  Thus the attained demand tables are not treated as uniformly likely;
their finite fibre sizes are the exact mixture weights. -/
theorem uniformConfigurationMatching_map_canonicalDemand_apply
    {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (row : A -> Nat) (col : B -> Nat) (U : Nat)
    (htotal : ∑ a, row a = ∑ b, col b)
    (demand : canonicalDemandImage row col U) :
    ((uniformConfigurationMatching row col htotal).map
        (fun matching =>
          (configurationMatchingEquivSigmaCanonicalDemandResidual row col U
            matching).1)) demand =
      (Fintype.card
        (Σ witness : PrescribedDemandWitness demand.val row col,
          canonicalResidualCellEvent witness U) : ENNReal) /
        (Fintype.card (ConfigurationMatching row col) : ENNReal) := by
  let : Nonempty (ConfigurationMatching row col) :=
    ⟨configurationMatchingEquiv row col htotal⟩
  let equivalence :=
    configurationMatchingEquivSigmaCanonicalDemandResidual row col U
  let : Nonempty
      (Σ demand : canonicalDemandImage row col U,
        Σ witness : PrescribedDemandWitness demand.val row col,
          canonicalResidualCellEvent witness U) :=
    ⟨equivalence (Classical.choice inferInstance)⟩
  change ((uniformConfigurationMatching row col htotal).map
      (fun matching => (equivalence matching).1)) demand = _
  calc
    ((uniformConfigurationMatching row col htotal).map
        (fun matching => (equivalence matching).1)) demand =
        ((uniformConfigurationMatching row col htotal).map equivalence).map
          (fun z : Σ demand : canonicalDemandImage row col U,
            Σ witness : PrescribedDemandWitness demand.val row col,
              canonicalResidualCellEvent witness U => z.1) demand := by
      exact congrArg
        (fun p : PMF (canonicalDemandImage row col U) => p demand)
        (by
          simpa only [Function.comp_def] using
            (PMF.map_comp (p := uniformConfigurationMatching row col htotal)
              (f := equivalence)
              (fun z : Σ demand : canonicalDemandImage row col U,
                Σ witness : PrescribedDemandWitness demand.val row col,
                  canonicalResidualCellEvent witness U => z.1)).symm)
    _ = (uniformSigmaCanonicalDemandResidual row col U htotal).map
          (fun z : Σ demand : canonicalDemandImage row col U,
            Σ witness : PrescribedDemandWitness demand.val row col,
              canonicalResidualCellEvent witness U => z.1) demand := by
      rw [uniformConfigurationMatching_map_sigmaCanonicalDemandResidual]
    _ =
        (Fintype.card
          (Σ witness : PrescribedDemandWitness demand.val row col,
            canonicalResidualCellEvent witness U) : ENNReal) /
          (Fintype.card
            (Σ demand : canonicalDemandImage row col U,
              Σ witness : PrescribedDemandWitness demand.val row col,
                canonicalResidualCellEvent witness U) : ENNReal) := by
      change ((uniformPMF
        (Σ demand : canonicalDemandImage row col U,
          Σ witness : PrescribedDemandWitness demand.val row col,
            canonicalResidualCellEvent witness U)).map
          (fun z : Σ demand : canonicalDemandImage row col U,
            Σ witness : PrescribedDemandWitness demand.val row col,
              canonicalResidualCellEvent witness U => z.1)) demand = _
      exact uniformOfFintype_sigma_map_fst_apply demand
    _ = _ := by
      rw [← Fintype.card_congr equivalence]

/-- Each global demand fibre factors exactly into its labelled-witness count
and one standardized residual-event count.  The reference witness remains an
explicit parameter: the residual event varies with the attained demand. -/
theorem card_sigmaCanonicalDemandResidual_fiber_eq_witness_mul_residual
    {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (row : A -> Nat) (col : B -> Nat) (U : Nat)
    (demand : canonicalDemandImage row col U)
    (witness0 : PrescribedDemandWitness demand.val row col) :
    Fintype.card
      (Σ witness : PrescribedDemandWitness demand.val row col,
        canonicalResidualCellEvent witness U) =
      Fintype.card (PrescribedDemandWitness demand.val row col) *
        Fintype.card (canonicalResidualCellEvent witness0 U) := by
  calc
    Fintype.card
        (Σ witness : PrescribedDemandWitness demand.val row col,
          canonicalResidualCellEvent witness U) =
        Fintype.card (canonicalDemandEvent demand.val row col U) := by
      exact Fintype.card_congr
        (canonicalDemandEventEquivSigmaResidual demand.val row col U
          (canonicalDemandImage_high row col U demand)).symm
    _ = Fintype.card (PrescribedDemandWitness demand.val row col) *
          Fintype.card (canonicalResidualCellEvent witness0 U) := by
      exact card_canonicalDemandEvent_eq_witness_mul_residual demand.val row col U
        (canonicalDemandImage_high row col U demand) witness0

/-- The exact global canonical-demand mass is the labelled-witness count
times one demand-specific standardized residual-event count, divided by the
ambient matching cardinality.  The reference witness is explicit, so this
does not identify residual spaces across different attained demands. -/
theorem uniformConfigurationMatching_map_canonicalDemand_apply_eq_witness_mul_residual_card
    {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (row : A -> Nat) (col : B -> Nat) (U : Nat)
    (htotal : ∑ a, row a = ∑ b, col b)
    (demand : canonicalDemandImage row col U)
    (witness0 : PrescribedDemandWitness demand.val row col) :
    ((uniformConfigurationMatching row col htotal).map
        (fun matching =>
          (configurationMatchingEquivSigmaCanonicalDemandResidual row col U
            matching).1)) demand =
      ((Fintype.card (PrescribedDemandWitness demand.val row col) : ENNReal) *
        (Fintype.card (canonicalResidualCellEvent witness0 U) : ENNReal)) /
        (Fintype.card (ConfigurationMatching row col) : ENNReal) := by
  rw [uniformConfigurationMatching_map_canonicalDemand_apply]
  rw [card_sigmaCanonicalDemandResidual_fiber_eq_witness_mul_residual
    row col U demand witness0]
  simp only [Nat.cast_mul]


end

end Erdos625

end

end Papers.erdos_625
