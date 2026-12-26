# Formalization of `borsuk-d6-d8`

> This formalization is of the specific version of the work recorded in [`formalization.yaml`](formalization.yaml) (`hexagon:2612.02355v1`). The author(s) may have revised or updated the work since then or published a newer version elsewhere. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Source paper:** Samuil Petkov, *Quantitative Borsuk Partitions in Dimensions Six and Eight via Contact-Point Covariance*, Hexagon `2612.02355v1` (2026), <https://hexagonmath.org/2612.02355v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** <https://github.com/SamPetkov/borsuk-d6-d8-lean/tree/ba2728ae552a4087ca613e52076ebb5a2dbf3526>.
- **Port status:** Verified on Lean 4 `v4.37.0` with PaperLib `v4.37.0` (`lake build`, `period_ci.py check-static`, `period_ci.py audit`, `leanchecker` replay on 21/21 modules, and `#print axioms` audit passed; originated on `v4.33.1`).

## Main Results

| Paper result | Lean declaration | File |
| --- | --- | --- |
| Dimension-6 Borsuk partition (`<= 27` parts, `diam <= sqrt(9999/10000) D`, unconditional) | `Papers.borsuk_d6_d8.BorsukCov.borsuk_six_partition` | [BorsukPartitions.lean](Papers/borsuk_d6_d8/BorsukPartitions.lean) |
| Dimension-8 Borsuk partition (`<= 79` parts, `diam <= sqrt(9999/10000) D`, unconditional) | `Papers.borsuk_d6_d8.BorsukCov.borsuk_eight_partition` | [BorsukPartitions.lean](Papers/borsuk_d6_d8/BorsukPartitions.lean) |
| Unconditional coordinate covers in `R^6` and `R^8` | `Papers.borsuk_d6_d8.BorsukCov.borsuk_six`, `borsuk_eight` | [JungContact.lean](Papers/borsuk_d6_d8/JungContact.lean) |
| Disjoint nonempty metric partition from finite cover | `Papers.borsuk_d6_d8.BorsukCov.metric_partition_of_cover` | [PartitionMetric.lean](Papers/borsuk_d6_d8/PartitionMetric.lean) |
| Section 7 angular-tolerance reduction (`d = 5..9`, parameterized on cover) | `SectionSeven.lean`, `SphereTargets.lean` | [SectionSeven.lean](Papers/borsuk_d6_d8/SectionSeven.lean) |

## Formalization Notes

- Trailing `#print axioms` audit lines in `MainTheorems.lean` and `JungContact.lean` were removed for PaperLib static policy compliance (`lake exe axioms` runs automatically in CI).
- Umbrella modules `BorsukCov.lean` and `Numbers.lean` were expanded to explicit submodule imports.
