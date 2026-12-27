module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Counterexamples, Spectral Obstructions, and Deletion Stability
for WOW-284", Hexagon 2611.00564v1 (2026), https://hexagonmath.org/2611.00564v1,
CC BY 4.0.
Adapted from https://github.com/SamPetkov/wow284
(commit 17413ac60ecc).
-/

public import Papers.wow284.Basic
public import Papers.wow284.Coordinate
public import Papers.wow284.DiagonalizationData
public import Papers.wow284.MooreThreshold
public import Papers.wow284.DiameterThreeScalar
public import Papers.wow284.MooreSecondThreshold
public import Papers.wow284.PuncturedMooreThreshold
public import Papers.wow284.DiameterThreeMatrix
public import Papers.wow284.LPCeiling
public import Papers.wow284.Induced38.Gap
public import Papers.wow284.Induced38.Counterexample
public import Papers.wow284.Induced39.Counterexample
public import Papers.wow284.Induced40.Counterexample
public import Papers.wow284.Induced40X.Counterexample
public import Papers.wow284.Induced40Y.Counterexample
public import Papers.wow284.Induced40Z.Counterexample
public import Papers.wow284.Induced42.Counterexample
public import Papers.wow284.Section9.FourSteps
public import Papers.wow284.Section9.NeighborhoodTests
public import Papers.wow284.Section9.OrderElimination

/-!
# Counterexamples, Spectral Obstructions, and Deletion Stability for WOW-284

Root aggregation module importing all verified components of the WOW-284
formalization:
- The 50-vertex Hoffman-Singleton coordinate graph, exact rational distance
  diagonalization `{91^1, (-4)^28, 1^21}`, and Moore scalar thresholds;
- The all-degree two-sided nonbacktracking LP exact optimum and rigidity;
- Graph-level diameter-three distance matrix identities;
- Finite spectral counterexample certificates for orders 38, 39, 40 (regular
  and three irregular Hoffman-Singleton subgraphs), and 42;
- Section 9 minimum-order four-step and Rayleigh neighborhood arithmetic.
-/

namespace Papers.wow284

@[expose] public section

end

end Papers.wow284
