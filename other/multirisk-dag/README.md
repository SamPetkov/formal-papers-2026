# Formalization of `multirisk-dag`

> This formalization is of the specific version of the work recorded in [`formalization.yaml`](formalization.yaml) (`hexagon:2612.01051v1`). The author(s) may have revised or updated the work since then or published a newer version elsewhere. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Source paper:** Samuil Petkov, *Graph-Structured Multiple Risk Control via Iterative Score Thresholding*, Hexagon `2612.01051v1` (30 November 2026), <https://hexagonmath.org/2612.01051v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** <https://github.com/SamPetkov/multirisk-dag-lean/tree/057c9e5bc11d43a2172bc567cdeacb096b2f16a1>.
- **Changes made in this port:** Converted to Lean 4 `v4.37.0` and the `PaperLib` module layout under `Papers.multirisk_dag`, split `Proof.lean` into `<= 1,500`-line modules (`Part01.lean`–`Part09.lean` and `Main.lean`), wrapped lines to `<= 100` characters, adapted proofs for Mathlib `v4.37.0` and `mathlibStandardSet`, and excluded raw manuscripts and auxiliary Python scripts from Git.

## Main Results

All declaration names below are relative to `Papers.multirisk_dag`.

| Paper result | Lean declaration | File |
| --- | --- | --- |
| 11-conjunct master theorem (Theorems 3.3(ii), 3.6(ii), 3.7, 4.4, 4.5, 4.8(ii), 5.1, 5.3, 5.5; Propositions 6.3, 6.7) | `SolveAll.GraphStructuredMultipleRiskControl` | [Main.lean](Papers/multirisk_dag/Main.lean) |
| Depth-1 constant source weight control (Theorem 3.8) | `SolveAll.GraphStructuredMultipleRiskControl.onePass_depth1_const_source_weight` | [Part04.lean](Papers/multirisk_dag/Part04.lean) |

## Formalization Notes

- Builds an axiomatic expectation functional `ProbSpace` (with `IsExchangeable` and `IsIID`) and custom real `exp`/`log`/powers rather than importing Mathlib's `MeasureTheory`.
- Bridges from `ProbSpace` to standard probability measures, Remark 3.4, threshold-count statements, passage from arbitrary Boolean formulas to bimonotone activations, and the expected-risk reading of Theorem 3.7 are not formalized.
