# Formalization of `small-snr-monotonicity`

> This formalization is of the specific version of the work recorded in [`formalization.yaml`](formalization.yaml) (`hexagon:2612.01055v1`). The author(s) may have revised or updated the work since then or published a newer version elsewhere. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Source paper:** Samuil Petkov, *Noise-Induced Spectral Outliers and Non-Monotonicity in SNR for High-Dimensional Mixture Models*, Hexagon `2612.01055v1` (30 November 2026), <https://hexagonmath.org/2612.01055v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** <https://github.com/SamPetkov/small-snr-monotonicity-lean/tree/e3628960cc343105228fad220a247d0ea617bd0f>.
- **Changes made in this port:** Converted to Lean 4 `v4.37.0` and the `PaperLib` module layout under `Papers.small_snr_monotonicity`, split `Proof.lean` into `<= 1,500`-line modules (`Part01.lean`–`Part16.lean` and `Main.lean`), wrapped lines to `<= 100` characters, adapted proofs for Mathlib `v4.37.0` and `mathlibStandardSet`, and excluded raw manuscripts and auxiliary Python scripts from Git.

## Main Results

All declaration names below are relative to `Papers.small_snr_monotonicity`.

| Paper result | Lean declaration | File |
| --- | --- | --- |
| Existence and uniqueness of effective bulk law (Theorem 1.1) | `SolveAll.SmallSNRMonotonicity.existsUnique_effectiveBulkLaw` | [Part13.lean](Papers/small_snr_monotonicity/Part13.lean) |
| Existential counterexample for both M = H and M = I (Theorem 1.2) | `SolveAll.SmallSNRMonotonicity.disproof_all_four` | [Part16.lean](Papers/small_snr_monotonicity/Part16.lean) |
| Positive-definite counterexample for M = I with nonzero class mean (Theorem 1.3) | `SolveAll.SmallSNRMonotonicity.disproof_O_I_posDef` | [Main.lean](Papers/small_snr_monotonicity/Main.lean) |

## Formalization Notes

- `disproof_all_four` and `disproof_O_I_posDef` are stated in existential form (the explicit witness `G_A` with `C = 4, k = 1, φ = 25` and the non-explicit `ε > 0` witness `G_B(ε)` appear in the proofs).
- Both counterexamples lie outside the equal-weight, orthonormal-mean, one-component-per-class setting of Ben Arous, Gheissari, Huang, and Jagannath (arXiv:2502.15655); the question under those restricted assumptions remains open.
- Foundations (`Cx`, `rexp`, Riemann/improper integrals, `gaussExpect`, CDF-based `ProbLaw`) are built directly rather than via Mathlib's `Complex`, `Real.exp`, and `MeasureTheory`.
- Remark 1.4, Section 6 (analytic arguments and numerics), and Python scripts are not formalized.
