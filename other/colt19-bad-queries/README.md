# Formalization of `colt19-bad-queries`

> This formalization is of the specific version of the work recorded in [`formalization.yaml`](formalization.yaml) (`hexagon:2612.01041v1`). The author(s) may have revised or updated the work since then or published a newer version elsewhere. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Source paper:** Samuil Petkov, *Anytime Query Sub-Optimality of Non-Adaptive First-Order Algorithms in Stochastic Least Squares*, Hexagon `2612.01041v1` (3 December 2026), <https://hexagonmath.org/2612.01041v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** <https://github.com/SamPetkov/colt19-bad-queries-lean/tree/6737e036469fe5648da26345795f108d07ab140e>.
- **Changes made in this port:** Converted to Lean 4 `v4.37.0` and the `PaperLib` module layout under `Papers.colt19_bad_queries`, split `Proof.lean` into `<= 1,500`-line modules (`Part01.lean`–`Part08.lean` and `Main.lean`), wrapped lines to `<= 100` characters, adapted proofs for Mathlib `v4.37.0` and `mathlibStandardSet`, and excluded raw manuscripts and auxiliary Python scripts from Git.

## Main Results

All declaration names below are relative to `Papers.colt19_bad_queries`.

| Paper result | Lean declaration | File |
| --- | --- | --- |
| Anytime query sub-optimality dichotomy for non-adaptive affine-matrix algorithms in additive-noise least squares (Theorem 1.2) | `SolveAll.NonAdaptiveAlgorithmsQueryBadPoints` | [Main.lean](Papers/colt19_bad_queries/Main.lean) |

## Formalization Notes

- Covers additive-noise stochastic least squares with finite-support noise laws (`InLSClass d μ L D σ`) and non-adaptive affine-matrix algorithms only.
- The streaming (multiplicative-noise) least-squares oracle, constrained case, non-smooth and gradient-norm cases, Section 1.1, and Remark 1.3 (extension beyond finite-support noise and `Ω(log κ / (d log log κ))` inversion) are not formalized.
- Builds lightweight custom complex numbers (`C2`), exponential/logarithm, and a discrete Hadamard three-lines theorem instead of importing Mathlib's complex analysis.
