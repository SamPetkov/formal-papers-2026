# Formalization of `wide-partition-half-bounded`

> This formalization is of the specific version of the work recorded in [`formalization.yaml`](formalization.yaml) (`hexagon:2612.01620v1`). The author(s) may have revised or updated the work since then or published a newer version elsewhere. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Source paper:** Samuil Petkov, *A Purely Analytic All-q Resolution of the Wide Partition and Latin Tableau Conjectures Under the Half-Bounded Aspect Condition lambda_1 <= 2 lambda_ell*, Hexagon `2612.01620v1` (2026), <https://hexagonmath.org/2612.01620v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** <https://github.com/SamPetkov/wide-partition-all-q-half-bounded-lean/tree/c14a02711b030abaffffe286fa503c0ce4554f2d> (Apache-2.0).
- **Port status:** Verified on Lean 4 `v4.37.0` (`lake build`, `leanchecker`, `period_ci.py check-static`, `period_ci.py audit`, and `#print axioms`).

## Main Results

| Paper result | Lean declaration | File |
| --- | --- | --- |
| Main Theorem (Latin filling under `lambda_1 <= 2 lambda_ell`) | `Papers.wide_partition_half_bounded.WidePartitionHalfBounded.half_bounded_isLatin` | [Main.lean](Papers/wide_partition_half_bounded/Main.lean) |
| Equivalence `Dominates <-> IsWide <-> IsLatin` | `Papers.wide_partition_half_bounded.WidePartitionHalfBounded.half_bounded_equiv` | [Main.lean](Papers/wide_partition_half_bounded/Main.lean) |
| CDS-colorability of Young diagram rook graph | `Papers.wide_partition_half_bounded.WidePartitionHalfBounded.half_bounded_CDSColorable` | [Main.lean](Papers/wide_partition_half_bounded/Main.lean) |
| Factor-of-2 sharpness family `((2k+1)^k, k^(k+1))` | `Papers.wide_partition_half_bounded.WidePartitionHalfBounded.sharpness_factor_of_2` | [Main.lean](Papers/wide_partition_half_bounded/Main.lean) |
| Quadratic closed-form wideness equivalence | `Papers.wide_partition_half_bounded.WidePartitionHalfBounded.wideness_quadratic_closed_form_equiv` | [Main.lean](Papers/wide_partition_half_bounded/Main.lean) |

## Formalization Notes

- `BipartiteColoringEngines.lean` was split into `BipartiteMaxFlowKonig.lean` and `DeWerraGalvin.lean`, and `HalfBoundedWidePartition.lean` into `HalfBoundedCore.lean`, `HalfBoundedMainHelpers.lean`, and `HalfBoundedMain.lean`, to satisfy the 1,500-line file limit.
- `VerifyLatinTableauCompat.lean` adapts the Apache-2.0 rook-graph definitions from `google-deepmind/formal-conjectures`.
