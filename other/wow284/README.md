# Counterexamples, Spectral Obstructions, and Deletion Stability for WOW-284

This package formalizes **Samuil Petkov**, *"Counterexamples, Spectral Obstructions, and Deletion Stability for WOW-284"*, [Hexagon `2611.00564v1`](https://hexagonmath.org/2611.00564v1) (2026; see [`formalization.yaml`](formalization.yaml)).

## Source & Attribution

- **Source work:** Samuil Petkov, *"Counterexamples, Spectral Obstructions, and Deletion Stability for WOW-284"*, Hexagon `2611.00564v1` (2026), <https://hexagonmath.org/2611.00564v1>, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** Adapted from [`SamPetkov/wow284`](https://github.com/SamPetkov/wow284/tree/17413ac60ecc) (`17413ac60ecc`, Lean `v4.31.0`, CC BY 4.0) and ported to Lean `v4.37.0` and `PaperLib v4.37.0` under the [Apache License, Version 2.0](LICENSE).

## Main Results

All declarations live under `namespace Papers.wow284` and are aggregated in [`Papers/wow284/Main.lean`](Papers/wow284/Main.lean):

- **50-vertex Hoffman–Singleton counterexample:** `Wow284.degree_seven`, `Wow284.common_neighbor_certificate`, `Wow284.diameter_two_certificate`, `Wow284.no_triangle`, `Wow284.no_four_cycle`, `Wow284.adjacency_square`, `Wow284.distance_formula`, `Wow284.distance_diagonalization`, `Wow284.distance_diagonal_counts` (`{91^1, (-4)^28, 1^21}`), and `Wow284.moore_wow_bound_fails_of_three_lt`.
- **Analytic all-degree two-sided nonbacktracking LP optimum & rigidity:** `Wow284.LP.twoSidedLP_optimal_and_rigid` and `Wow284.LP.twoSidedLP_exact_optimum_and_coefficient_rigidity` in [`Papers/wow284/LPCeiling.lean`](Papers/wow284/LPCeiling.lean), proving $B_k = (k+2)(k^2+3)/6$, explicit optimizer attainment, and coefficientwise uniqueness for all $k \ge 4$.
- **Graph-level diameter-three distance matrix identities:** `Wow284.DiameterThreeMatrix.distMatrix_eq`, `distMatrix_add_smul_one_eq`, `distMatrix_mulVec_of_adj_eigen`, `abs_add_one_lt_of_posDef`, and the irregular forms `distMatrix_eq_of_diam_le_three` and `posDef_shift_iff_of_diam_le_three` in [`Papers/wow284/DiameterThreeMatrix.lean`](Papers/wow284/DiameterThreeMatrix.lean).
- **Order-40 exact diagonalization (`(6,5)`-cage):** `Wow284.Induced40.exact_counterexample_certificate` (`{-5^18, 0^16, 3^5, 75^1}`, dual degree `6`, strict gap `1`).
- **Six exact rational positive-definiteness spectral certificates:** `Wow284.Induced38.counterexample_endpoint` (`3D + 17I > 0`, $\delta^* = 17/3$), `Wow284.Induced39.counterexample_endpoint` (`6D + 35I > 0`, $\delta^* = 35/6$), `Wow284.Induced40X.counterexample_endpoint` (`3D + 17I > 0`, $\delta^* = 17/3$), `Wow284.Induced40Y.counterexample_endpoint` (`7D + 39I > 0`, $\delta^* = 39/7$), `Wow284.Induced40Z.counterexample_endpoint` (`7D + 39I > 0`, $\delta^* = 39/7$), and `Wow284.Induced42.counterexample_endpoint` (`D + 6I > 0`, $\delta^* = 6$).
- **Section 9 minimum-order arithmetic & four-step contradiction:** `FourSteps.order23Contradiction`, `NeighborhoodTests`, and `OrderElimination` under `Papers/wow284/Section9/`.

## Porting & Proof-Engineering Notes

- The 32,017-line concatenated single-file bundle `Wow284Standalone.lean`, the unused `True`-stub `PuncturedMooreSkeleton.lean`, and interactive `#print axioms` audit scripts from the companion repository are excluded; axiom and kernel auditing are run via `PaperLib` (`period_ci.py audit`) and `leanchecker`.
- All 3,011 modular `set_option maxRecDepth` overrides in the source repository were eliminated via [`Papers/wow284/FastEval.lean`](Papers/wow284/FastEval.lean):
  - Structurally recursive fuel-bounded balanced-tree quantifiers and sums (`allRange`, `sumRangeInt`, `sumRangeNat`) plus compact balanced binary decision trees (`BTree`);
  - $O(1)$ bitwise-AND graph reflection for common neighbors and bounded-length paths;
  - Exact fraction-free Bareiss `LDLᵀ` verification (reducing global 915-digit LCM matrices to $\le 46$-digit leading minors and lower-triangular factors, and proving unit lower-triangular invertibility algebraically via `Matrix.det_of_isLowerTriangular`).
- **Scope boundaries:** Consistent with the companion repository, the all-degree LP theorem is graph-independent (the graph trace bridge and integral optimal-slack excess theorems remain conventional proofs in the manuscript), and for the non-50 constructions the separate finite structural lemmas (`degree_profile`, `no_triangle`, `no_four_cycle`, `diameter_at_most_three`, `semantic_distance_eq_Dcert`) are proved alongside the spectral endpoints rather than bundled with `SimpleGraph.dist` into a single combined theorem.
- All declarations depend strictly on `[propext, Classical.choice, Quot.sound]` with zero `sorry`, `admit`, `native_decide`, or `set_option` overrides.

## Verification

```bash
lake exe cache get
lake build
python3 .lake/packages/PaperLib/scripts/period_ci.py check-static --paper-dir .
python3 .lake/packages/PaperLib/scripts/period_ci.py audit --paper-dir .
```
