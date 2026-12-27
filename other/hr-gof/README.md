# Formalization of `hr-gof`

> This formalization is of the specific version of the work recorded in [`formalization.yaml`](formalization.yaml) (`hexagon:2612.00918v1`). The author(s) may have revised or updated the work since then or published a newer version elsewhere. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Source paper:** Samuil Petkov, *Unconditional Impossibility of Consistent and Everywhere-Nontrivial Goodness-of-Fit Testing for the Hüsler–Reiss Domain of Attraction*, Hexagon `2612.00918v1` (1 December 2026), <https://hexagonmath.org/2612.00918v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** <https://github.com/SamPetkov/hr-gof-lean/tree/db7115ccf2bdbad16c307770f93df95fb476e4e5>.
- **Changes made in this port:** Converted to Lean 4 `v4.37.0` and the `PaperLib` module layout under `Papers.hr_gof`, split `Proof.lean` into `<= 1,500`-line modules (`Part01.lean`–`Part12.lean` and `Main.lean`), wrapped lines to `<= 100` characters, adapted proofs for Mathlib `v4.37.0` and `mathlibStandardSet`, and excluded raw manuscripts and auxiliary Python scripts from Git.

## Main Results

All declaration names below are relative to `Papers.hr_gof`.

| Paper result | Lean declaration | File |
| --- | --- | --- |
| Unconditional impossibility of consistent and everywhere-nontrivial goodness-of-fit testing for the Hüsler–Reiss domain of attraction (Theorem 1.4) | `SolveAll.HuslerReissDomainGoodnessOfFit` | [Main.lean](Papers/hr_gof/Main.lean) |

## Formalization Notes

- Builds self-contained elementary foundations (real exponential and logarithm, Riemann integration, Borel σ-algebra on `ℝ`, σ-additive sub-probability measures, dyadic layer-cake expectation, i.i.d. product measures, Carathéodory extension from a continuous CDF, and Gaussian vectors) instead of importing Mathlib's `MeasureTheory`.
- Section 7 numerical illustrations and Python scripts are not formalized.
