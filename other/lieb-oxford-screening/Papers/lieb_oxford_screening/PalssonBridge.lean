module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Local Charge Fluctuations and a Screening Bound for the Lieb-Oxford Constant",
Hexagon 2612.03324v1 (2026), https://hexagonmath.org/2612.03324v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/lieb-oxford-screening/tree/98e163b25435f85fc38aae70f351b424f0ceaa53
-/

public import Papers.lieb_oxford_screening.ExactBinCerts9AndAssembly
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Support

/-!
# Exact Bridge to Pálsson's Lean-4-Verified Archive (`scatterer/lieb-oxford-lean-archive`)

Author: Samuil Petkov

This module aligns verbatim with G. K. Pálsson's Lean 4 archive
(`github.com/scatterer/lieb-oxford-lean-archive`, `arXiv:2612.12980v1`):
- `LO1486_Statement.lean` (`R3`, `DirectCoulomb`, `NBodyState`, `IndirectCoulomb`,
  `LiebOxfordUpperBound`),
- `LO1486_BallMass.lean` (`ballMass`), `LO1486_Coulomb.lean` (`CoulombIntegrable`,
  `unitSphereMeasure`), `LO1486_CoulombPot.lean` (`coulombPot`),
  `LO1486_S_Green.lean` (`testLaplacian`), `LO1486_Defs.lean` (`flux`, `dipole`, `primF`,
  `bulkLaw`, `sitePot`),
- `LO_C0_Defs.lean` & `LO_C0_Statement.lean` (`c`, `Units`, `PositiveDensity`, `L4Statement`,
  `L6Statement`, `L16Statement`, `DensityIntegrabilityStatement`),
- `LO_T2_Defs.lean` & `LO_T2_Statement.lean` (`Config`, `RawState`, `TrialDensity`, `SmoothLaw`,
  `SmoothRawNBodyBound`, `T2L0Statement`, `T2L1Statement`, `T2L5Statement`,
  `trialDensity_of_rawState`).

It bundles Pálsson's Lean-4-verified theorems verbatim in `PalssonInputs`, couples them with our
two-case 10-bin layer-cake & non-separable ODE reserve (`LayerCakeReserveBound`) and our
kernel-verified bin & Machin `π` certificates (`ExactBinCertificates.lean`), and proves the exact
implication:

  `PalssonInputs → LayerCakeReserveBound → LiebOxfordUpperBound upperCert`

where `upperCert = 1.450792756325144650505193072407 < pr301894Upper`.
-/

namespace Papers.lieb_oxford_screening

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators NNReal ENNReal Topology Gradient

namespace LiebOxford.Palsson

noncomputable section

/-! ### 1. Verbatim Core Definitions from `LO1486_*`, `LO_C0_Defs`, and `LO_T2_Defs` -/

/-- Three-dimensional Euclidean space `ℝ³` equipped with the standard inner product and norm
(`LO1486_Statement.lean`). -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- Direct (Hartree) Coulomb self-energy `(1/2) ∬ ρ(x) ρ(y) |x - y|⁻¹ dx dy`
(`LO1486_Statement.lean`). -/
def DirectCoulomb (ρ : R3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x : R3, ∫ y : R3, ρ x * ρ y * ‖x - y‖⁻¹

/-- Admissible `N`-particle probability distribution `P` on `(ℝ³)^N` with one-body density `ρ`
(`LO1486_Statement.lean`). -/
structure NBodyState (N : ℕ) (P : Measure (Fin N → R3)) (ρ : R3 → ℝ) : Prop where
  /-- Field `prob`. -/
  prob : IsProbabilityMeasure P
  /-- Field `rho_nonneg`. -/
  rho_nonneg : ∀ x, 0 ≤ ρ x
  /-- Field `rho_integrable`. -/
  rho_integrable : Integrable ρ volume
  /-- Field `rho_l43_integrable`. -/
  rho_l43_integrable : Integrable (fun x => ρ x ^ (4 / 3 : ℝ)) volume
  /-- Field `pair_ne_ae`. -/
  pair_ne_ae : ∀ i j : Fin N, i ≠ j → ∀ᵐ X ∂P, X i ≠ X j
  /-- Field `coulomb_integrable`. -/
  coulomb_integrable :
    Integrable (fun X : Fin N → R3 => ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, ‖X i - X j‖⁻¹) P
  /-- Field `marginal_sum`. -/
  marginal_sum : ∀ f : R3 → ℝ, Integrable (fun x => ρ x * f x) volume →
    (∫ X, (∑ i : Fin N, f (X i)) ∂P) = ∫ x, ρ x * f x

/-- Indirect (exchange-correlation) Coulomb energy of an `N`-body state `(P, ρ)`
(`LO1486_Statement.lean`). -/
def IndirectCoulomb {N : ℕ} (P : Measure (Fin N → R3)) (ρ : R3 → ℝ) : ℝ :=
  (∫ X : Fin N → R3, (∑ i : Fin N, ∑ j ∈ Finset.Ioi i, ‖X i - X j‖⁻¹) ∂P) - DirectCoulomb ρ

/-- Upper bound `C` on the three-dimensional Lieb–Oxford constant (`LO1486_Statement.lean`):
for every `N`-body state `(P, ρ)`, `-C ∫ ρ(x)^{4/3} dx ≤ IndirectCoulomb P ρ`. -/
def LiebOxfordUpperBound (C : ℝ) : Prop :=
  ∀ (N : ℕ) (ρ : R3 → ℝ) (P : Measure (Fin N → R3)),
    NBodyState N P ρ → -C * (∫ x : R3, ρ x ^ (4 / 3 : ℝ)) ≤ IndirectCoulomb P ρ

/-- Enclosed ball mass `∫_{B(x, r)} g` (`LO1486_BallMass.lean`). -/
def ballMass (g : R3 → ℝ) (x : R3) (r : ℝ) : ℝ :=
  ∫ y in Metric.ball x r, g y

/-- Integrability class for functions `f ∈ L¹(ℝ³)` with finite Coulomb self-energy
(`LO1486_Coulomb.lean`). -/
def CoulombIntegrable (f : R3 → ℝ) : Prop :=
  Integrable f volume ∧
  Integrable (fun p : R3 × R3 => f p.1 * f p.2 * ‖p.1 - p.2‖⁻¹) (volume.prod volume)

/-- Normalized uniform probability measure on the unit sphere `S² ⊂ ℝ³` (`LO1486_Coulomb.lean`). -/
def unitSphereMeasure : Measure (Metric.sphere (0 : R3) 1) :=
  ENNReal.ofReal (4 * Real.pi)⁻¹ • (volume : Measure R3).toSphere

/-- Coulomb potential `V_f(y) = ∫ z, f z * ‖y - z‖⁻¹` (`LO1486_CoulombPot.lean`). -/
def coulombPot (f : R3 → ℝ) (y : R3) : ℝ :=
  ∫ z : R3, f z * ‖y - z‖⁻¹

/-- Directional Fréchet derivative along `v`. -/
def derivAlong (q : R3 → ℝ) (v : R3) : R3 → ℝ := fun z => fderiv ℝ q z v

/-- Standard Cartesian orthonormal basis of `ℝ³`. -/
abbrev cartBasis : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ

/-- Trace of the iterated Fréchet derivative in the Cartesian orthonormal basis
(`LO1486_S_Green.lean`). -/
def testLaplacian (q : R3 → ℝ) (z : R3) : ℝ :=
  ∑ i : Fin 3, derivAlong (derivAlong q (cartBasis i)) (cartBasis i) z

/-- Sphere flux `P(y,t) = 4π t² ⨍_{S²} h(y + tω)` (`LO1486_Defs.lean`). -/
def flux (h : R3 → ℝ) (y : R3) (t : ℝ) : ℝ :=
  4 * Real.pi * t ^ 2 *
    ∫ ω : Metric.sphere (0 : R3) 1, h (y + t • (ω : R3)) ∂unitSphereMeasure

/-- Sphere dipole `V(y,t) = 4π t² ⨍_{S²} ω h(y + tω)` (`LO1486_Defs.lean`). -/
def dipole (h : R3 → ℝ) (y : R3) (t : ℝ) : R3 :=
  (4 * Real.pi * t ^ 2) •
    ∫ ω : Metric.sphere (0 : R3) 1, h (y + t • (ω : R3)) • (ω : R3) ∂unitSphereMeasure

/-- Charge primitive `F(u) = ∫_0^u f` (`LO1486_Defs.lean`). -/
def primF (f : ℝ → ℝ) (u : ℝ) : ℝ := ∫ s in (0 : ℝ)..u, f s

/-- Compact bulk law `f₀(u) = (u^{-2/3} - 1)/2` on `(0, 1)` (`LO1486_Defs.lean`). -/
def bulkLaw (u : ℝ) : ℝ :=
  if 0 < u ∧ u < 1 then (u ^ (-(2 / 3 : ℝ)) - 1) / 2 else 0

/-- Site trial potential `w_x(y) = F(M(y, |x-y|)) / |x-y|` (`LO1486_Defs.lean`). -/
def sitePot (h : R3 → ℝ) (f : ℝ → ℝ) (x y : R3) : ℝ :=
  primF f (ballMass h y ‖x - y‖) / ‖x - y‖

/-- Physical radius of a Euclidean ball of unit volume: `c = (3 / (4 π))^(1/3)` (`LO_C0_Defs.lean`).
-/
def c : ℝ := (3 / (4 * Real.pi)) ^ (1 / 3 : ℝ)

/-- Physical and raw coordinate charts (`LO_C0_Defs.lean`). -/
inductive Units where
  | phys
  | raw
  deriving DecidableEq

/-- Coordinate measure used for spatial integrals (`LO_C0_Defs.lean`). -/
def Units.space : Units → Measure R3
  | .phys => volume
  | .raw => ENNReal.ofReal (c ^ 3) • volume

/-- Lebesgue density on the same coordinate space (`LO_C0_Defs.lean`). -/
def Units.dxDensity (k : Units) (h : R3 → ℝ) : R3 → ℝ :=
  match k with
  | .phys => h
  | .raw => fun y => c ^ 3 * h y

/-- Dirichlet normalization in `B₁, B₂` (`LO_C0_Defs.lean`). -/
def Units.fieldFactor : Units → ℝ
  | .phys => c ^ 3
  | .raw => 1

/-- Strictly positive `C⁴` decaying density class (`LO_C0_Defs.lean`). -/
structure PositiveDensity (h : R3 → ℝ) (cap decay : ℝ) : Prop where
  /-- Field `cap_pos`. -/
  cap_pos : 0 < cap
  /-- Field `decay_pos`. -/
  decay_pos : 0 < decay
  /-- Field `smooth`. -/
  smooth : ContDiff ℝ 4 h
  /-- Field `pos`. -/
  pos : ∀ y, 0 < h y
  /-- Field `bounded`. -/
  bounded : ∀ y, h y ≤ cap
  /-- Field `decay_bound`. -/
  decay_bound : ∀ j : ℕ, j ≤ 4 → ∀ y, ‖iteratedFDeriv ℝ j h y‖ ≤ decay / (1 + ‖y‖) ^ 8

/-- Auxiliary def `Units`. -/
def Units.mass (k : Units) (h : R3 → ℝ) : ℝ := ∫ y, h y ∂k.space
/-- Auxiliary def `Units`. -/
def Units.power (k : Units) (h : R3 → ℝ) : ℝ := ∫ y, h y ^ (4 / 3 : ℝ) ∂k.space
/-- Auxiliary def `Units`. -/
def Units.M (k : Units) (h : R3 → ℝ) := ballMass (k.dxDensity h)

/-- Auxiliary def `sphereMean`. -/
def sphereMean (h : R3 → ℝ) (y : R3) (t : ℝ) : ℝ :=
  ∫ ω : Metric.sphere (0 : R3) 1, h (y + t • (ω : R3)) ∂unitSphereMeasure

/-- Auxiliary def `sphereMoment`. -/
def sphereMoment (h : R3 → ℝ) (y : R3) (t : ℝ) : R3 :=
  ∫ ω : Metric.sphere (0 : R3) 1, h (y + t • (ω : R3)) • (ω : R3) ∂unitSphereMeasure

/-- Auxiliary def `Units`. -/
def Units.P (k : Units) (h : R3 → ℝ) := flux (k.dxDensity h)
/-- Auxiliary def `Units`. -/
def Units.V (k : Units) (h : R3 → ℝ) := dipole (k.dxDensity h)

/-- Auxiliary def `Units`. -/
def Units.r (k : Units) (h : R3 → ℝ) (u : ℝ) (y : R3) : ℝ :=
  if u ∈ Ioo 0 (k.mass h) then sInf {t : ℝ | 0 < t ∧ k.M h y t = u} else 0

/-- Auxiliary def `Units`. -/
def Units.q (k : Units) (h : R3 → ℝ) (u : ℝ) (y : R3) : ℝ :=
  if u ∈ Ioo 0 (k.mass h) then (k.r h u y)⁻¹ else 0

/-- Auxiliary def `Units`. -/
def Units.sigma (k : Units) (h : R3 → ℝ) (u : ℝ) (y : R3) : ℝ :=
  1 - ‖∇ (k.r h u) y‖ ^ 2

/-- Auxiliary def `Units`. -/
def Units.S (k : Units) (h : R3 → ℝ) (u : ℝ) (y : R3) : ℝ :=
  if u = 0 then h y else if u ∈ Ioo 0 (k.mass h) then
    sphereMean h y (k.r h u y) * k.sigma h u y else 0

/-- Auxiliary def `Units`. -/
def Units.U (k : Units) (h : R3 → ℝ) (u : ℝ) (y : R3) : ℝ :=
  if 0 < u then ∫ t in Ioi (0 : ℝ), min (k.M h y t) u / t ^ 2 else 0

/-- Auxiliary def `Units`. -/
def Units.psi (k : Units) (h : R3 → ℝ) (u : ℝ) (y : R3) : ℝ := (2 / 3) * k.U h u y

/-- Auxiliary def `Units`. -/
def Units.pool (k : Units) (h : R3 → ℝ) (y : R3) : ℝ :=
  ∫ u in Ioo (0 : ℝ) 1, bulkLaw u * k.S h u y

/-- Auxiliary abbrev `Units`. -/
abbrev Units.Field (k : Units) := Lp R3 2 k.space

/-- Auxiliary def `Units`. -/
def Units.field (k : Units) (g : R3 → R3) : k.Field := by
  classical
  exact if hg : MemLp g 2 k.space then hg.toLp g else 0

/-- Auxiliary def `Units`. -/
def Units.Z (k : Units) (h : R3 → ℝ) (u : ℝ) : k.Field := k.field (∇ (k.psi h u))

/-- Auxiliary def `Units`. -/
def Units.cylinder (k : Units) := k.space.prod (volume.restrict (Ioi (0 : ℝ)))

/-- Auxiliary def `Units`. -/
def Units.bKernel (k : Units) (h : R3 → ℝ) (u : ℝ) (p : R3 × ℝ) : ℝ :=
  let m := k.M h p.1 p.2
  (m ^ 2 - max (m - u) 0 ^ 2) / p.2 ^ 5

/-- Auxiliary def `Units`. -/
def Units.B (k : Units) (h : R3 → ℝ) (u : ℝ) : ℝ :=
  if 0 < u then (4 / 9) * k.fieldFactor * ∫ p, k.bKernel h u p ∂k.cylinder else 0

/-- Auxiliary def `Units`. -/
def Units.hKernel (k : Units) (h : R3 → ℝ) (u : ℝ) (y : R3) : ℝ :=
  let t := k.r h u y
  t ^ 2 * sphereMean h y t ^ 2 * k.sigma h u y

/-- Auxiliary def `Units`. -/
def Units.H (k : Units) (h : R3 → ℝ) (u : ℝ) : ℝ :=
  if u ∈ Ioo 0 (k.mass h) then (∫ y, k.hKernel h u y ∂k.space) / k.fieldFactor else 0

/-- Auxiliary def `d2`. -/
def d2 (b : ℝ → ℝ) := deriv (deriv b)

/-- Auxiliary def `Units`. -/
def Units.vStar (k : Units) (h : R3 → ℝ) (u : ℝ) : ℝ :=
  -2 * d2 (k.B h) u - (deriv (k.B h) u) ^ 2 / k.B h u

/-- Auxiliary def `Units`. -/
def Units.v (k : Units) (h : R3 → ℝ) (u : ℝ) : ℝ :=
  if u ∈ Ioc 0 1 then k.vStar h u else 0

/-- Auxiliary def `W`. -/
def W (t : ℝ) : ℝ :=
  let z := t ^ (1 / 3 : ℝ)
  (6 / 5) * z - (9 / 4) * z ^ 2 + (3 / 2) * z ^ 4 - (9 / 20) * z ^ 6

/-- Auxiliary def `chargeMeasure`. -/
def chargeMeasure : Measure ℝ := volume.withDensity (fun u => ENNReal.ofReal (bulkLaw u))

/-- Auxiliary def `variance`. -/
def variance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : ℝ → E) : ℝ :=
  (∫ u, ‖z u‖ ^ 2 ∂chargeMeasure) - ‖∫ u, z u ∂chargeMeasure‖ ^ 2

/-- Auxiliary def `Units`. -/
def Units.pot (k : Units) (h : R3 → ℝ) := coulombPot (k.dxDensity h)
/-- Auxiliary def `Units`. -/
def Units.energy (k : Units) (h : R3 → ℝ) := DirectCoulomb (k.dxDensity h)

/-- Auxiliary def `Units`. -/
def Units.Q (k : Units) (h : R3 → ℝ) (y : R3) : ℝ :=
  ∫ x, h x * (‖x - y‖⁻¹ - sitePot (k.dxDensity h) bulkLaw x y) ∂k.space

open _root_.Papers.lieb_oxford_screening.LiebOxford.Palsson.Units (raw phys)
local notation "ν" => Units.raw.space
local notation "du" => (volume.restrict (Ioo (0 : ℝ) 1))

/-- Auxiliary def `Integrates`. -/
def Integrates {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) (f : X → E) (value : E) : Prop :=
  Integrable f μ ∧ (∫ x, f x ∂μ) = value

/-- Auxiliary def `CoulombFinite`. -/
def CoulombFinite (k : Units) (g : R3 → ℝ) : Prop :=
  let dx := k.dxDensity g
  CoulombIntegrable dx ∧
  (∀ x, Integrable (fun y => dx x * dx y * ‖x - y‖⁻¹) volume) ∧
  Integrable (fun x => ∫ y, dx x * dx y * ‖x - y‖⁻¹) volume ∧
  (∀ x, Integrable (fun y => g y * ‖x - y‖⁻¹) k.space) ∧
  Integrable (fun p : R3 × R3 => g p.1 * g p.2 * ‖p.1 - p.2‖⁻¹) (k.space.prod k.space)

/-- Auxiliary def `qBound`. -/
def qBound (C a R : ℝ) : ℝ := max 4 ((1 + 2 * R) * (C / a) ^ (1 / 3 : ℝ))

/-- Auxiliary def `FieldDecay`. -/
def FieldDecay (U : R3 → ℝ) (a b : ℝ) : Prop :=
  ∀ y, |U y| ≤ a / (1 + ‖y‖) ∧ ‖∇ U y‖ ≤ b / (1 + ‖y‖) ^ 2

/-- Auxiliary def `WeakPair`. -/
def WeakPair (U k w : R3 → ℝ) : Prop :=
  Integrable (k * w) ν ∧ Integrates ν (fun y => inner ℝ (∇ U y) (∇ w y)) (3 * ∫ y, k y * w y ∂ν)

/-- Auxiliary def `greenBound`. -/
def greenBound (m A : ℝ) (j : ℕ) : ℝ := 3 ^ j * (m + 3 * A / (3 - (j : ℝ)))

/-- Auxiliary def `bulkTerm`. -/
def bulkTerm (h : R3 → ℝ) (u : ℝ) : ℝ := (bulkLaw u + bulkLaw u ^ 2) * raw.B h u

/-- Auxiliary abbrev `Config`. -/
abbrev Config (N : ℕ) := Fin N → R3

/-- Auxiliary abbrev `RawState`. -/
abbrev RawState {N : ℕ} (P : Measure (Config N)) (h : R3 → ℝ) :=
  NBodyState N P (raw.dxDensity h)

/-- Auxiliary structure `TrialDensity`. -/
structure TrialDensity (h : R3 → ℝ) (cap decay : ℝ) : Prop where
  /-- Field `positive`. -/
  positive : PositiveDensity h cap decay
  /-- Field `mass_integrable`. -/
  mass_integrable : Integrable h ν
  /-- Field `power_integrable`. -/
  power_integrable : Integrable (fun x => h x ^ (4 / 3 : ℝ)) ν
  /-- Field `mass_ge_one`. -/
  mass_ge_one : 1 ≤ raw.mass h

/-- Auxiliary def `SmoothLaw`. -/
def SmoothLaw {N : ℕ} (P : Measure (Config N)) : Prop :=
  ∃ p : Config N → ℝ, ContDiff ℝ ⊤ p ∧ (∀ X, 0 ≤ p X) ∧
    Integrable p (Measure.pi (fun _ : Fin N => (volume : Measure R3))) ∧
    P = (Measure.pi (fun _ : Fin N => (volume : Measure R3))).withDensity
      (fun X => ENNReal.ofReal (p X))

/-- Auxiliary def `SmoothRawNBodyBound`. -/
def SmoothRawNBodyBound (a : ℝ) : Prop :=
  ∀ (N : ℕ) (h : R3 → ℝ) (P : Measure (Config N)),
    0 < N → SmoothLaw P → (∃ cap decay, PositiveDensity h cap decay) →
    RawState P h → -(a * raw.power h) ≤ IndirectCoulomb P (raw.dxDensity h)

/-- Auxiliary def `coulombKernel`. -/
def coulombKernel (x y : R3) : ℝ := ‖x - y‖⁻¹

/-- Auxiliary def `coulombGradient`. -/
def coulombGradient (x y : R3) : R3 :=
  if y = x then 0 else (-(‖y - x‖ ^ 3)⁻¹) • (y - x)

/-- Auxiliary def `pairSum`. -/
def pairSum {N : ℕ} (X : Config N) : ℝ :=
  ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, coulombKernel (X i) (X j)

/-- Auxiliary def `pairEnergy`. -/
def pairEnergy {N : ℕ} (P : Measure (Config N)) : ℝ := ∫ X, pairSum X ∂P

/-- Auxiliary def `siteTrial`. -/
def siteTrial (h : R3 → ℝ) (x y : R3) : ℝ :=
  if y = x then (3 / 2) * h x ^ (1 / 3 : ℝ) else sitePot (raw.dxDensity h) bulkLaw x y

/-- Auxiliary def `siteResidual`. -/
def siteResidual (h : R3 → ℝ) (x y : R3) : ℝ :=
  if y = x then 0 else coulombKernel x y - siteTrial h x y

/-- Auxiliary def `siteResidualGradient`. -/
def siteResidualGradient (h : R3 → ℝ) (x y : R3) : R3 :=
  if y = x then 0 else coulombGradient x y - ∇ (siteTrial h x) y

/-- Auxiliary def `bulkSelfEnergy`. -/
def bulkSelfEnergy (h : R3 → ℝ) : ℝ :=
  (1 / 6) * ∫ p : R3 × R3, h p.1 * ‖∇ (siteTrial h p.1) p.2‖ ^ 2 ∂(Measure.prod ν ν)

/-- Auxiliary def `twoSidedCost`. -/
def twoSidedCost (h : R3 → ℝ) : ℝ :=
  raw.energy (h - raw.pool h) + bulkSelfEnergy h +
    ∫ y, raw.pool h y * raw.Q h y ∂ν

/-- Auxiliary def `winnerCell`. -/
def winnerCell {N : ℕ} (h : R3 → ℝ) (X : Config N) (i : Fin N) : Set R3 :=
  {y | y = X i ∨ ((∀ j, y ≠ X j) ∧
    (∀ j, siteResidual h (X j) y ≤ siteResidual h (X i) y) ∧
    (∀ j, j < i → siteResidual h (X j) y < siteResidual h (X i) y))}

/-- Auxiliary def `losingDensity`. -/
def losingDensity {N : ℕ} (h : R3 → ℝ) (X : Config N) (i : Fin N) (y : R3) : ℝ :=
  raw.pool h y * siteResidual h (X i) y + (1 / 6) * ‖siteResidualGradient h (X i) y‖ ^ 2

/-- Auxiliary def `remainderField`. -/
def remainderField {N : ℕ} (h : R3 → ℝ) (X : Config N) (y : R3) : R3 :=
  ∑ i : Fin N, (winnerCell h X i).indicator (fun z =>
    (∑ j ∈ Finset.univ.erase i, coulombGradient (X j) z) +
      ∇ (siteTrial h (X i)) z - ∇ (raw.pot (raw.pool h)) z) y

/-- Auxiliary def `overlapLoss`. -/
def overlapLoss {N : ℕ} (h : R3 → ℝ) (X : Config N) : ℝ :=
  if Function.Injective X then
    ∑ i : Fin N, ∫ y in (winnerCell h X i)ᶜ, losingDensity h X i y ∂ν else 0

/-- Auxiliary def `overlapRemainder`. -/
def overlapRemainder {N : ℕ} (h : R3 → ℝ) (X : Config N) : ℝ :=
  if Function.Injective X then (1 / 6) * ∫ y, ‖remainderField h X y‖ ^ 2 ∂ν else 0

/-- Auxiliary def `meanOverlap`. -/
def meanOverlap {N : ℕ} (h : R3 → ℝ) (P : Measure (Config N)) : ℝ :=
  ∫ X, overlapLoss h X ∂P

/-- Auxiliary def `fieldEnergy`. -/
def fieldEnergy {N : ℕ} (h : R3 → ℝ) (X : Config N) : ℝ :=
  pairSum X - (∑ i : Fin N, raw.pot (raw.pool h) (X i)) + raw.energy (raw.pool h)

/-- Auxiliary def `siteCost`. -/
def siteCost (h : R3 → ℝ) (x : R3) : ℝ :=
  (1 / 6) * (∫ y, ‖∇ (siteTrial h x) y‖ ^ 2 ∂ν) +
    ∫ y, raw.pool h y * siteResidual h x y ∂ν

/-! ### 2. Verbatim Theorem Statements from `LO_C0_Statement.lean` and `LO_T2_Statement.lean` -/

/-- Physical closure from smooth raw `N`-body laws to `LiebOxfordUpperBound (a / c)`
(`LO_T2_Statement.lean:138`, `T2L0Statement`). -/
def T2L0Statement : Prop :=
  ∀ {a : ℝ}, SmoothRawNBodyBound a → LiebOxfordUpperBound (a / c)

/-- Density-class hand-off: positivity of total raw mass and `L^{4/3}` power
(`LO_C0_Statement.lean:40`, `DensityIntegrabilityStatement`). -/
def DensityIntegrabilityStatement : Prop :=
  ∀ {h : R3 → ℝ} {C A : ℝ}, PositiveDensity h C A →
    Integrable h ν ∧ Integrable (fun y => h y ^ (4 / 3 : ℝ)) ν ∧
    0 < raw.mass h ∧ 0 < raw.power h ∧ raw.power h ≤ C ^ (1 / 3 : ℝ) * raw.mass h

/-- Stopped-radius inverse, strict slope, endpoint conventions, and spatial estimates
(`LO_C0_Statement.lean:114`, `L4Statement`). -/
def L4Statement : Prop :=
  ∀ {h : R3 → ℝ} {C A : ℝ}, PositiveDensity h C A →
    let m := raw.mass h
    (∀ y, StrictMonoOn (raw.M h y) (Ioi 0) ∧ BijOn (raw.M h y) (Ioi 0) (Ioo 0 m) ∧
      Tendsto (raw.r h · y) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧ Tendsto (raw.r h · y) (𝓝[<] m) atTop) ∧
    ContDiffOn ℝ 4 (fun p : ℝ × R3 => raw.r h p.1 p.2) {p | p.1 ∈ Ioo 0 m} ∧
    (∀ u ∈ Ioo 0 m, ∀ y,
      let r := raw.r h u y
      let roots := {t : ℝ | 0 < t ∧ raw.M h y t = u}
      roots = {r} ∧ roots.Nonempty ∧ BddBelow roots ∧ 0 < r ∧ raw.M h y r = u ∧ 0 < raw.P h y r ∧
      HasDerivAt (fun s => raw.r h s y) (raw.P h y r)⁻¹ u ∧
      HasGradientAt (raw.r h u) (-(raw.P h y r)⁻¹ • raw.V h y r) y ∧
      (u / C) ^ (1 / 3 : ℝ) ≤ r ∧ ‖∇ (raw.r h u) y‖ < 1 ∧ raw.sigma h u y ∈ Ioc 0 1) ∧
    (∀ u ∈ Ioo 0 m, ContDiff ℝ 4 (raw.q h u)) ∧
    (∀ y, raw.q h 0 y = 0 ∧ raw.S h 0 y = h y) ∧
    (∀ s, m ≤ s → ∀ y, raw.q h s y = 0 ∧ raw.S h s y = 0) ∧
    Measurable (fun p : ℝ × R3 => raw.q h p.1 p.2) ∧
      Measurable (fun p : ℝ × R3 => raw.S h p.1 p.2) ∧
    (∀ u y, raw.S h u y ∈ Icc 0 C) ∧
    (∀ a ∈ Ioo 0 m, ∀ R : ℝ, 1 ≤ R → 3 * A / (5 * R ^ 5) < a → ∀ s, a ≤ s → ∀ y,
      raw.q h s y ≤ qBound C a R / (1 + ‖y‖) ∧ ‖∇ (raw.q h s) y‖ ≤ raw.q h s y ^ 2) ∧
    (∀ a b R : ℝ, 0 < a → a ≤ b → b < m → 1 ≤ R → 3 * A / (5 * R ^ 5) < min a (m - b) →
      ∀ s ∈ Icc a b, ∀ y, |raw.r h s y - ‖y‖| ≤ R)

/-- Stopped Poisson equation, source mass, charge representation, and uniform spatial bounds
(`LO_C0_Statement.lean:188`, `L6Statement`). -/
def L6Statement : Prop :=
  ∀ {h : R3 → ℝ} {C A : ℝ}, PositiveDensity h C A →
    let m := raw.mass h
    Measurable (fun p : ℝ × R3 => raw.psi h p.1 p.2) ∧
    Measurable (fun p : ℝ × R3 => ∇ (raw.psi h p.1) p.2) ∧
    ∀ u : ℝ, 0 ≤ u → ContDiff ℝ 2 (raw.U h u) ∧
      Integrates ν (raw.S h u) (max (m - u) 0) ∧
      CoulombFinite raw (h - raw.S h u) ∧ raw.U h u = raw.pot (h - raw.S h u) ∧
      FieldDecay (raw.U h u) (greenBound m A 1) (greenBound m A 2) ∧
      ∀ y, IntegrableOn (fun t => min (raw.M h y t) u / t ^ 2) (Ioi 0) ∧
        -testLaplacian (raw.psi h u) y = 2 * (h y - raw.S h u y) ∧
        IntegrableOn (fun s => raw.q h s y) (Ioo 0 (min u m)) ∧
        raw.psi h u y = (2 / 3) * (∫ s in Ioo 0 (min u m), raw.q h s y) ∧
        raw.psi h u y ∈ Icc 0 (C ^ (1 / 3 : ℝ) * u ^ (2 / 3 : ℝ)) ∧
        (u ∈ Ioo 0 m → HasDerivAt (fun s => raw.psi h s y) ((2 / 3) * raw.q h u y) u ∧
          IntegrableOn (sphereMoment h y) (Ioo 0 (raw.r h u y)) ∧
          ∇ (raw.psi h u) y = (2 : ℝ) • ∫ t in Ioo 0 (raw.r h u y), sphereMoment h y t) ∧
        (m ≤ u → raw.psi h u y = (2 / 3) * raw.pot h y ∧ IntegrableOn (sphereMoment h y) (Ioi 0) ∧
          ∇ (raw.psi h u) y = (2 : ℝ) • ∫ t in Ioi (0 : ℝ), sphereMoment h y t)

/-- Bulk site trial bound (`LO_T2_Statement.lean:145`, `T2L1Statement`). -/
def T2L1Statement : Prop :=
  ∀ {h : R3 → ℝ} {cap decay : ℝ}, TrialDensity h cap decay →
    let b₀ := raw.pool h
    let Q := raw.Q h
    let m := raw.mass h
    twoSidedCost h ≤ (3 / 2) * (∫ u, bulkTerm h u ∂du) + (3 / 8) * variance (raw.Z h) ∧
    (∀ x : R3, ContDiff ℝ 1 (siteTrial h x) ∧
      (∀ y, siteTrial h x y ∈ Icc 0 ((3 / 2) * cap ^ (1 / 3 : ℝ))) ∧
      (∀ y, y ≠ x → siteTrial h x y ≤ coulombKernel x y ∧ 0 ≤ siteResidual h x y) ∧
      HasGradientAt (siteTrial h x) (((1 / 2) * h x ^ (-(2 / 3 : ℝ))) • ∇ h x) x ∧
      MemLp (∇ (siteTrial h x)) 2 ν ∧ Integrable (fun y => ‖∇ (siteTrial h x) y‖ ^ 2) ν ∧
      ∃ κ : ℝ, IsLeast (h '' Metric.closedBall x 2) κ ∧ 0 < κ ∧
        ∀ y : R3, 2 ≤ ‖y - x‖ →
          κ ≤ raw.M h y ‖y - x‖ ∧
          ‖∇ (siteTrial h x) y‖ ≤
            (1 + decay * (1 + ‖x‖) ^ 8 * κ ^ (-(2 / 3 : ℝ)) / 140) / ‖y - x‖ ^ 2) ∧
    Measurable (fun p : R3 × R3 => ∇ (siteTrial h p.1) p.2) ∧
    Measurable (fun p : R3 × R3 => siteResidual h p.1 p.2) ∧
    Measurable (fun p : R3 × R3 => siteResidualGradient h p.1 p.2) ∧
    ContDiff ℝ 1 (raw.pot h) ∧ FieldDecay (raw.pot h) (greenBound m decay 1) (greenBound m decay 2)
    ∧
    ContDiff ℝ 1 (raw.pot b₀) ∧
    FieldDecay (raw.pot b₀) (2 * greenBound m decay 1) (2 * greenBound m decay 2) ∧
    raw.pot b₀ = raw.pot h - Q ∧
    CoulombFinite raw b₀ ∧
    MemLp (∇ (raw.pot b₀)) 2 ν ∧ Integrable (fun y => ‖∇ (raw.pot b₀) y‖ ^ 2) ν ∧
    raw.energy b₀ = (1 / 6) * ∫ y, ‖∇ (raw.pot b₀) y‖ ^ 2 ∂ν ∧
    (∀ w : R3 → ℝ, ContDiff ℝ 1 w → HasCompactSupport w → WeakPair (raw.pot b₀) b₀ w) ∧
    Integrable (fun p : R3 × R3 => h p.1 * ‖∇ (siteTrial h p.1) p.2‖ ^ 2) (Measure.prod ν ν) ∧
    Integrable (fun u => bulkLaw u ^ 2 * raw.H h u) du ∧
    bulkSelfEnergy h = (3 / 2) * ∫ u, bulkLaw u ^ 2 * raw.H h u ∂du ∧
    Integrable (bulkTerm h) du ∧
    Integrable (raw.Z h) chargeMeasure ∧ Integrable (fun u => ‖raw.Z h u‖ ^ 2) chargeMeasure ∧
    Integrable (fun y => b₀ y * Q y) ν

/-- Euler deficit and exact polynomial credit `W` (`LO_C0_Statement.lean:444`, `L16Statement`). -/
def L16Statement : Prop :=
  ∀ {h : R3 → ℝ} {C A : ℝ}, PositiveDensity h C A →
    let I := raw.power h
    let v := raw.v h
    (3 / 2) * (∫ u, bulkTerm h u ∂du) ≤ (9 / 10) * I - (3 / 8) * (∫ t, W t * v t ∂du) ∧
    Integrable (bulkTerm h) du ∧ Integrable (fun t => W t * v t) du ∧
    (∀ u : ℝ, 0 < u →
      let e := fun t : ℝ => t ^ (1 / 3 : ℝ) * (1 - t / u) * v t
      IntegrableOn e (Ioo 0 u) ∧ u ^ (2 / 3 : ℝ) / 2 * (∫ t in Ioo 0 u, e t) ≤ I * u ^ (2 / 3 : ℝ) -
      raw.B h u) ∧
    Integrable (fun t => t ^ (1 / 3 : ℝ) * v t) du ∧ (∫ t, t ^ (1 / 3 : ℝ) * v t ∂du) ≤ 4 * I ∧
    ContinuousOn W (Icc 0 1) ∧ W 0 = 0 ∧
    (∀ t ∈ Icc (0 : ℝ) 1, W t ∈ Icc 0 ((6 / 5) * t ^ (1 / 3 : ℝ))) ∧
    (∀ t ∈ Ioc (0 : ℝ) 1,
      let e := fun u : ℝ => (bulkLaw u + bulkLaw u ^ 2) * u ^ (2 / 3 : ℝ) * (1 - t / u)
      IntegrableOn e (Ioo t 1) ∧ W t = 2 * t ^ (1 / 3 : ℝ) * (∫ u in Ioo t 1, e u))

/-- Law-level many-body overlap identity (`LO_T2_Statement.lean:300`, `T2L5Statement`). -/
def T2L5Statement : Prop :=
  ∀ {N : ℕ} {h : R3 → ℝ} {P : Measure (Config N)} {cap decay : ℝ},
    0 < N → PositiveDensity h cap decay → RawState P h →
    raw.energy h - pairEnergy P =
      twoSidedCost h - meanOverlap h P - ∫ X, overlapRemainder h X ∂P ∧
    0 ≤ ∫ X, overlapRemainder h X ∂P ∧
    0 ≤ meanOverlap h P ∧
    Measurable (fun X : Config N => overlapLoss h X) ∧
    Measurable (fun X : Config N => overlapRemainder h X) ∧
    Integrable (overlapLoss h) P ∧ Integrable (overlapRemainder h) P ∧
    Integrable (fieldEnergy h) P ∧
    Integrates P (fun X => ∑ i : Fin N, siteCost h (X i))
      (bulkSelfEnergy h + ∫ y, raw.pool h y * raw.Q h y ∂ν)

/-- Bundled interface matching Pálsson's Lean-4-verified archive
    (`scatterer/lieb-oxford-lean-archive`)
verbatim: `T2L0Statement`, `L4Statement`, `L6Statement`, `T2L5Statement`, together with the
auxiliary screening hand-offs `DensityIntegrabilityStatement`, `T2L1Statement`, and `L16Statement`.
-/
structure PalssonInputs : Prop where
  /-- Field `t2L0`. -/
  t2L0 : T2L0Statement
  /-- Field `densityInt`. -/
  densityInt : DensityIntegrabilityStatement
  /-- Field `l4`. -/
  l4 : L4Statement
  /-- Field `l6`. -/
  l6 : L6Statement
  /-- Field `t2L1`. -/
  t2L1 : T2L1Statement
  /-- Field `l16`. -/
  l16 : L16Statement
  /-- Field `t2L5`. -/
  t2L5 : T2L5Statement

/-! ### 3. Elementary Properties and Pálsson Screening Reduction -/

theorem c_pos : 0 < c := by
  unfold c
  exact Real.rpow_pos_of_pos (div_pos (by norm_num) (mul_pos (by norm_num) Real.pi_pos)) _

theorem c_cubed : c ^ 3 = 3 / (4 * Real.pi) := by
  unfold c
  have hpos : (0 : ℝ) ≤ 3 / (4 * Real.pi) :=
    le_of_lt (div_pos (by norm_num) (mul_pos (by norm_num) Real.pi_pos))
  rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hpos]
  norm_num

theorem c_inv_eq_rpow : c⁻¹ = (4 * Real.pi / 3) ^ ((1 : ℝ) / 3) := by
  unfold c
  have hpos : (0 : ℝ) ≤ 3 / (4 * Real.pi) :=
    le_of_lt (div_pos (by norm_num) (mul_pos (by norm_num) Real.pi_pos))
  rw [← Real.inv_rpow hpos, inv_div]

theorem indirectCoulomb_raw_eq {N : ℕ} (P : Measure (Config N)) (h : R3 → ℝ) :
    IndirectCoulomb P (raw.dxDensity h) = pairEnergy P - raw.energy h :=
  rfl

/-- Every positive-particle raw many-body state with a `PositiveDensity` marginal belongs to
`TrialDensity` (`LO_T2_Statement.lean:316`). -/
theorem trialDensity_of_rawState {N : ℕ} {P : Measure (Config N)} {h : R3 → ℝ}
    {cap decay : ℝ} (hN : 0 < N) (hh : PositiveDensity h cap decay) (hState : RawState P h) :
    TrialDensity h cap decay := by
  have : IsProbabilityMeasure P := hState.prob
  have hc3 : 0 < c ^ 3 := pow_pos c_pos 3
  have hc3_ne : c ^ 3 ≠ 0 := hc3.ne'
  have h_int_vol : Integrable h volume := by
    have h1 := hState.rho_integrable.const_mul (c ^ 3)⁻¹
    refine h1.congr (ae_of_all _ fun x => ?_)
    change (c ^ 3)⁻¹ * (c ^ 3 * h x) = h x
    exact inv_mul_cancel_left₀ hc3_ne (h x)
  have h_int_nu : Integrable h ν :=
    h_int_vol.smul_measure ENNReal.ofReal_ne_top
  have h_pow_vol : Integrable (fun x => h x ^ (4 / 3 : ℝ)) volume := by
    have hfac : 0 < (c ^ 3) ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hc3 _
    have h1 := hState.rho_l43_integrable.const_mul ((c ^ 3) ^ (4 / 3 : ℝ))⁻¹
    refine h1.congr (ae_of_all _ fun x => ?_)
    change ((c ^ 3) ^ (4 / 3 : ℝ))⁻¹ * (c ^ 3 * h x) ^ (4 / 3 : ℝ) = h x ^ (4 / 3 : ℝ)
    rw [Real.mul_rpow hc3.le (hh.pos x).le]
    exact inv_mul_cancel_left₀ hfac.ne' (h x ^ (4 / 3 : ℝ))
  have h_pow_nu : Integrable (fun x => h x ^ (4 / 3 : ℝ)) ν :=
    h_pow_vol.smul_measure ENNReal.ofReal_ne_top
  have h_mass : raw.mass h = (N : ℝ) := by
    have h1 : Integrable (fun x => raw.dxDensity h x * (1 : ℝ)) volume := by
      simpa only [mul_one] using hState.rho_integrable
    have hm := hState.marginal_sum (fun _ => (1 : ℝ)) h1
    have hlhs : (∫ X : Config N, (∑ _i : Fin N, (1 : ℝ)) ∂P) = (N : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hrhs : (∫ x : R3, raw.dxDensity h x * (1 : ℝ)) = raw.mass h := by
      change (∫ x : R3, c ^ 3 * h x * 1) =
        ∫ x : R3, h x ∂(ENNReal.ofReal (c ^ 3) • volume)
      rw [integral_smul_measure, ENNReal.toReal_ofReal hc3.le, smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => by ring)
    rw [hlhs, hrhs] at hm
    exact hm.symm
  refine ⟨hh, h_int_nu, h_pow_nu, ?_⟩
  rw [h_mass]
  exact_mod_cast hN

/-- Monotonicity of `LiebOxfordUpperBound` in the constant `C`. -/
theorem liebOxfordUpperBound_mono {C₁ C₂ : ℝ} (hC : C₁ ≤ C₂)
    (h1 : LiebOxfordUpperBound C₁) : LiebOxfordUpperBound C₂ := by
  intro N ρ P hState
  have hI_nn : 0 ≤ ∫ x : R3, ρ x ^ (4 / 3 : ℝ) :=
    MeasureTheory.integral_nonneg fun x => Real.rpow_nonneg (hState.rho_nonneg x) _
  have hmul : -C₂ * (∫ x : R3, ρ x ^ (4 / 3 : ℝ)) ≤ -C₁ * (∫ x : R3, ρ x ^ (4 / 3 : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) hI_nn
  exact le_trans hmul (h1 N ρ P hState)

/-- **Pálsson Screening Reduction:**
From `PalssonInputs`, every positive-particle raw many-body state with a `PositiveDensity`
marginal satisfies `raw.power h > 0`, `meanOverlap h P ≥ 0`, and
`raw.energy h - pairEnergy P ≤ (9/10) raw.power h - ((3/8) ∫ W v - (3/8) Var(Z) + ⟨L⟩)`. -/
theorem palsson_screening_reduction (hP : PalssonInputs)
    {N : ℕ} {h : R3 → ℝ} {P : Measure (Config N)} {cap decay : ℝ}
    (hN : 0 < N) (hh : PositiveDensity h cap decay) (hState : RawState P h) :
    0 < raw.power h ∧ 0 ≤ meanOverlap h P ∧
      raw.energy h - pairEnergy P ≤
        (9 / 10 : ℝ) * raw.power h -
          (((3 / 8 : ℝ) * (∫ t, W t * raw.v h t ∂du) - (3 / 8 : ℝ) * variance (raw.Z h)) +
            meanOverlap h P) := by
  have htrial := trialDensity_of_rawState hN hh hState
  have hI_pos : 0 < raw.power h := (hP.densityInt hh).2.2.2.1
  have hL1 : twoSidedCost h ≤ (3 / 2 : ℝ) * (∫ u, bulkTerm h u ∂du) +
      (3 / 8 : ℝ) * variance (raw.Z h) := (hP.t2L1 htrial).1
  have hL16 : (3 / 2 : ℝ) * (∫ u, bulkTerm h u ∂du) ≤
      (9 / 10 : ℝ) * raw.power h - (3 / 8 : ℝ) * (∫ t, W t * raw.v h t ∂du) := (hP.l16 hh).1
  have hL5 := hP.t2L5 hN hh hState
  have hL5_eq : raw.energy h - pairEnergy P =
      twoSidedCost h - meanOverlap h P - ∫ X, overlapRemainder h X ∂P := hL5.1
  have hrem_nn : 0 ≤ ∫ X, overlapRemainder h X ∂P := hL5.2.1
  have hL_nn : 0 ≤ meanOverlap h P := hL5.2.2.1
  refine ⟨hI_pos, hL_nn, ?_⟩
  linarith

/-! ### 4. Coupled 10-Bin Layer-Cake Bridge to `C_LO ≤ 1.450792756325144650505193072407` -/

/-- **Two-Case Layer-Cake & Coupled Variance ODE Reserve Interface:**
States that for every smooth positive-particle raw many-body state `(P, h)`, there exist the
moment functional `T` and 10 layer-cake bin variables `(Vm, Lbin)` satisfying:
1. Case 1 coupled 1D ODE reserve: `(1/2000) T ≤ J - (3/8) Var(Z)`.
2. Case 2 (`3 T / (4 I) < eps0Cert`): the 10 per-bin packing inequalities using the kernel-verified
   wall constants `(layerBin m).cILo`, `.Hv`, `.HTHi`, `.cLHi` (`ExactBinCertificates.lean`),
   the Tonelli overlap budget `∑ w_m Lbin_m ≤ ⟨L⟩`, and the Case 2 coupled 1D ODE reserve for
   `(layerBin m).exactPhiV` and `.exactCT`. -/
def LayerCakeReserveBound : Prop :=
  ∀ (N : ℕ) (h : R3 → ℝ) (P : Measure (Config N)) (cap decay : ℝ),
    0 < N → SmoothLaw P → PositiveDensity h cap decay → RawState P h →
    let I := raw.power h
    let J := (3 / 8 : ℝ) * ∫ t, W t * raw.v h t ∂du
    let Var := variance (raw.Z h)
    let L := meanOverlap h P
    ∃ (T : ℝ) (Vm Lbin : ℕ → ℝ),
      ((1 : ℝ) / 2000) * T ≤ J - (3 / 8 : ℝ) * Var ∧
      (3 * T / (4 * I) < eps0Cert →
        (∀ m ∈ Finset.range 10,
          (layerBin m).cILo * (layerBin m).W0 * I ≤
            (layerBin m).Hv * (layerBin m).W2 * Vm m +
            (layerBin m).HTHi * (layerBin m).W0 * T +
            (layerBin m).cLHi * Lbin m) ∧
        (∑ m ∈ Finset.range 10, (layerBin m).wm * Lbin m ≤ L) ∧
        ((∑ m ∈ Finset.range 10, (layerBin m).exactPhiV * Vm m) +
          (∑ m ∈ Finset.range 10, (layerBin m).exactCT) * T ≤ J - (3 / 8 : ℝ) * Var))

/-- **Master Bridge Theorem (`PalssonInputs → LayerCakeReserveBound → C_LO ≤ upperCert`):**
Combines Pálsson's Lean-4-verified screening/closure framework (`PalssonInputs`), our two-case
10-bin layer-cake & coupled ODE reserve (`LayerCakeReserveBound`), our kernel-verified bin wall
certificates (`ExactBinCertificates.lean`), and our kernel-verified 35-decimal Machin `π` bracket
to establish `LiebOxfordUpperBound upperCert` (`C_LO ≤ 1.450792756325144650505193072407`). -/
theorem palsson_bridge_upper_bound (hP : PalssonInputs) (hLC : LayerCakeReserveBound) :
    LiebOxfordUpperBound upperCert := by
  set δ : ℝ :=
    min ((4 / 3 : ℝ) * eps0Cert * ((1 : ℝ) / 2000))
      (∑ m ∈ Finset.range 10, (layerBin m).exactDelta)
  have hsmooth : SmoothRawNBodyBound ((9 / 10 : ℝ) - δ) := by
    intro N h P hN hLaw hPosEx hState
    obtain ⟨cap, decay, hh⟩ := hPosEx
    obtain ⟨hI_pos, hL_nn, hred⟩ := palsson_screening_reduction hP hN hh hState
    obtain ⟨T, Vm, Lbin, hcase1, hcase2_raw⟩ := hLC N h P cap decay hN hLaw hh hState
    have hcase2 : 3 * T / (4 * raw.power h) < eps0Cert →
        (∑ m ∈ Finset.range 10, (layerBin m).exactDelta) * raw.power h ≤
          ((3 / 8 : ℝ) * (∫ t, W t * raw.v h t ∂du) - (3 / 8 : ℝ) * variance (raw.Z h)) +
            meanOverlap h P := by
      intro hlt
      obtain ⟨hpack, htonelli, hode⟩ := hcase2_raw hlt
      exact exact_layer_cake_case2_closure Vm Lbin (raw.power h) T
        ((3 / 8 : ℝ) * ∫ t, W t * raw.v h t ∂du) (variance (raw.Z h)) (meanOverlap h P)
        hpack htonelli hode
    have htwo : δ * raw.power h ≤
        ((3 / 8 : ℝ) * (∫ t, W t * raw.v h t ∂du) - (3 / 8 : ℝ) * variance (raw.Z h)) +
          meanOverlap h P :=
      two_case_closure hI_pos (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2000) hL_nn hcase1 hcase2
    rw [indirectCoulomb_raw_eq, sub_mul]
    linarith
  have hraw_ub : LiebOxfordUpperBound (((9 / 10 : ℝ) - δ) / c) := hP.t2L0 hsmooth
  have hδ_le : δ ≤ (9 : ℝ) / 10 := by
    have h1 : δ ≤ (4 / 3 : ℝ) * eps0Cert * ((1 : ℝ) / 2000) := min_le_left _ _
    have h2 : (4 / 3 : ℝ) * eps0Cert * ((1 : ℝ) / 2000) ≤ (9 : ℝ) / 10 := by
      unfold eps0Cert; norm_num
    exact le_trans h1 h2
  have hconv : ((9 / 10 : ℝ) - δ) / c =
      ((9 : ℝ) / 10 - δ) * ((4 * Real.pi / 3) ^ ((1 : ℝ) / 3)) := by
    rw [div_eq_mul_inv, c_inv_eq_rpow]
  have hconst_le : ((9 / 10 : ℝ) - δ) / c ≤ upperCert :=
    exact_certified_upper_closure hδ_le le_rfl (le_of_eq hconv)
  exact liebOxfordUpperBound_mono hconst_le hraw_ub

/-- **Strict Frontier Improvement over PR #301894:**
Under `PalssonInputs` and `LayerCakeReserveBound`, there exists a certified Lieb–Oxford constant
strictly below PR #301894 (`1.450792758431319697673174357680`). -/
theorem palsson_bridge_beats_pr301894 (hP : PalssonInputs) (hLC : LayerCakeReserveBound) :
    ∃ C : ℝ, C < pr301894Upper ∧ LiebOxfordUpperBound C :=
  ⟨upperCert, certified_beats_pr301894, palsson_bridge_upper_bound hP hLC⟩

end

end LiebOxford.Palsson

end

end Papers.lieb_oxford_screening
