# Formalization of `adaptive-minimax-testing`

> This formalization is of the specific version of the work recorded in [`formalization.yaml`](formalization.yaml) (`hexagon:2612.01046v1`). The author(s) may have revised or updated the work since then or published a newer version elsewhere. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Source paper:** Samuil Petkov, *Two-Sided Non-Asymptotic Kraft Duality and Adaptive Minimax Testing over Noncompact and Anisotropic Sobolev Classes*, Hexagon `2612.01046v1` (2 December 2026), <https://hexagonmath.org/2612.01046v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** <https://github.com/SamPetkov/adaptive-minimax-testing-lean/tree/fb61616fd1f7e02d471cc3955397adea2d097ef3>.
- **Changes made in this port:** Converted to Lean 4 `v4.37.0` and the `PaperLib` module layout under `Papers.adaptive_minimax_testing`, split `Proof.lean` into `<= 1,500`-line modules (`Part01.lean`–`Part18.lean` and `Main.lean`), wrapped lines to `<= 100` characters, adapted proofs for Mathlib `v4.37.0` and `mathlibStandardSet`, and excluded raw manuscripts and auxiliary Python scripts from Git.

## Main Results

All declaration names below are relative to `Papers.adaptive_minimax_testing`.

| Paper result | Lean declaration | File |
| --- | --- | --- |
| 18-conjunct master theorem for two-sided Kraft duality and adaptive minimax testing (Theorems 1.4–1.8) | `SolveAll.AdaptiveMinimaxNonparametricTesting` | [Main.lean](Papers/adaptive_minimax_testing/Main.lean) |

## Formalization Notes

- Builds self-contained elementary foundations (power-series `rexp`/`rlog`/`rpow`, Riemann integration, Borel σ-algebra, σ-additive probability measures, dyadic layer-cake integral, coin-flip measure, and infinite Gaussian product measure) rather than importing Mathlib's `MeasureTheory`.
- Conventions `rlog y = 0` for `y ≤ 0` and `rpow a s = 0` for `a ≤ 0` differ from Mathlib's.
- Not formalized: white-noise-to-sequence reduction (Section 1.1), Section 1.3 prose consequences (including non-existence of a pointwise-minimal penalty), Lemmas 3.1–3.4 and 5.1 as stated in the paper, and numerical Remarks 2.1 and 5.2.
