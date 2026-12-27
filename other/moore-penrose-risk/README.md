# Formalization of `moore-penrose-risk`

> This formalization is of the specific version of the work recorded in [`formalization.yaml`](formalization.yaml) (`hexagon:2612.01043v1`). The author(s) may have revised or updated the work since then or published a newer version elsewhere. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Source paper:** Samuil Petkov, *Counterexamples to Uniform Frobenius Risk Dominance for Transformed Moore–Penrose Precision Estimators*, Hexagon `2612.01043v1` (29 November 2026), <https://hexagonmath.org/2612.01043v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** <https://github.com/SamPetkov/moore-penrose-risk-lean/tree/727f8fcbe16e44420c6b38fd366ce337e7b43aed>.
- **Changes made in this port:** Converted to Lean 4 `v4.37.0` and the `PaperLib` module layout under `Papers.moore_penrose_risk`, split `Proof.lean` into `<= 1,500`-line modules (`Part01.lean`–`Part03.lean` and `Main.lean`), wrapped lines to `<= 100` characters, adapted proofs for Mathlib `v4.37.0` and `mathlibStandardSet`, and excluded raw manuscripts and auxiliary Python scripts from Git.

## Main Results

All declaration names below are relative to `Papers.moore_penrose_risk`.

| Paper result | Lean declaration | File |
| --- | --- | --- |
| Four-setting refutation of uniform Frobenius risk dominance (Corollary 1.3) | `SolveAll.MoorePenroseUniformRiskDominance.main_disproof` | [Main.lean](Papers/moore_penrose_risk/Main.lean) |
| Non-asymptotic Le Cam / Bhattacharyya elliptical lower bound (Theorem 1.1) | `SolveAll.MoorePenroseUniformRiskDominance.elliptical_nonasymptotic_lower_bound` | [Part03.lean](Papers/moore_penrose_risk/Part03.lean) |
| Non-asymptotic Assouad i.i.d.-entry lower bound (Theorem 1.2) | `SolveAll.MoorePenroseUniformRiskDominance.iid_entry_nonasymptotic_assouad_bound` | [Main.lean](Papers/moore_penrose_risk/Main.lean) |

## Formalization Notes

- Both noise models (`ellipticalNoiseModel`, `iidEntryNoiseModel`) are explicit finite triangular arrays whose law depends on `n`; other noise laws, the unscaled ridge family `(S + λ I)⁻¹`, and linear shrinkage under independent entries (Remark 1.4) are not covered.
- Defines custom positive-(semi)definiteness predicates, unique positive-definite square root, unique Moore–Penrose pseudoinverse, and finite probability spaces on top of Mathlib's linear algebra instead of Mathlib's `MeasureTheory`.
- Borel-measurability statements, extensions to benchmark classes containing constant estimators, Section 1.2, Remark 1.4, and Python scripts are not formalized.
