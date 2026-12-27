# Formalization of `qmc-ci-bounds`

> This formalization is of the specific version of the work recorded in [`formalization.yaml`](formalization.yaml) (`hexagon:2612.01053v1`). The author(s) may have revised or updated the work since then or published a newer version elsewhere. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Source paper:** Samuil Petkov, *Impossibility of Finite-Sample Valid Randomized Quasi-Monte Carlo Confidence Intervals from Replicate Means Without Integrand Bounds*, Hexagon `2612.01053v1` (30 November 2026), <https://hexagonmath.org/2612.01053v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** <https://github.com/SamPetkov/qmc-ci-bounds-lean/tree/035607762c6c9f3eec9af3a4f07bebdf4cd79d29>.
- **Changes made in this port:** Converted to Lean 4 `v4.37.0` and the `PaperLib` module layout under `Papers.qmc_ci_bounds`, split `Proof.lean` into `<= 1,500`-line modules (`Part01.lean`–`Part08.lean` and `Main.lean`), wrapped lines to `<= 100` characters, adapted proofs for Mathlib `v4.37.0` and `mathlibStandardSet`, and excluded raw manuscripts and auxiliary Python scripts from Git.

## Main Results

All declaration names below are relative to `Papers.qmc_ci_bounds`.

| Paper result | Lean declaration | File |
| --- | --- | --- |
| Impossibility of finite-sample valid RQMC confidence sets without integrand bounds (Theorem 1.4) | `SolveAll.QMCConfidenceIntervalsNoEnvelope` | [Main.lean](Papers/qmc_ci_bounds/Main.lean) |
| No finite-width confidence interval corollary (Corollary 1.5) | `SolveAll.QMCConfidenceIntervalsNoEnvelope.no_finite_width_confidence_interval` | [Main.lean](Papers/qmc_ci_bounds/Main.lean) |
| No fast QMC confidence interval corollary (Corollary 1.6) | `SolveAll.QMCConfidenceIntervalsNoEnvelope.no_fast_qmc_confidence_interval` | [Main.lean](Papers/qmc_ci_bounds/Main.lean) |

## Formalization Notes

- Builds its own elementary probability and integration foundations (Borel σ-algebra, dyadic layer-cake expectation, finite and Carathéodory infinite Cantor product measures, uniform laws, Lebesgue unit-cube integral, and random linear scrambling) instead of importing Mathlib's `MeasureTheory`.
- Remark 1.3 (comparing `PanSmoothClass s` with Pan's smoothness classes), Section 1 discussion remarks, and Section 5.3 numerics are not formalized.
