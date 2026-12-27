# Formalization of `subagging-optimal-k`

> This formalization is of the specific version of the work recorded in [`formalization.yaml`](formalization.yaml) (`hexagon:2612.01042v1`). The author(s) may have revised or updated the work since then or published a newer version elsewhere. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Source paper:** Samuil Petkov, *Underparameterized Optimal Subsample Sizes in Infinite-Ensemble M-Estimator Subagging*, Hexagon `2612.01042v1` (9 December 2026), <https://hexagonmath.org/2612.01042v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** <https://github.com/SamPetkov/subagging-optimal-k-lean/tree/fbb1cfba74831159484aba0ef6ad7c68fb8976ab>.
- **Changes made in this port:** Converted to Lean 4 `v4.37.0` and the `PaperLib` module layout under `Papers.subagging_optimal_k`, split `Proof.lean` into `<= 1,500`-line modules (`Part01.lean`–`Part13.lean` and `Main.lean`), wrapped lines to `<= 100` characters, adapted proofs for Mathlib `v4.37.0` and `mathlibStandardSet`, and excluded raw manuscripts and auxiliary Python scripts from Git.

## Main Results

All declaration names below are relative to `Papers.subagging_optimal_k`.

| Paper result | Lean declaration | File |
| --- | --- | --- |
| Underparameterized optimal subsample size counterexample limsup k*(p)/min(n(p),p) ≥ 101/100 (Theorem 1.1) | `SolveAll.SubaggingOptimalSubsampleSize` | [Main.lean](Papers/subagging_optimal_k/Main.lean) |

## Formalization Notes

- Builds self-contained elementary foundations (power-series exponential, midpoint Riemann and improper Riemann integrals, iterated Gaussian and Gaussian-mixture expectations, Givens-rotation orthogonal invariance) instead of Mathlib's `MeasureTheory`.
- Expected prediction risk is formalized as an iterated improper Riemann integral; agreement with Lebesgue expectation is standard and not formalized.
- The theorem states existence of the threshold `P1` (the explicit value `10^27` from the paper appears inside the proof only).
- Not formalized: full support and smooth density of the noise law, Assumptions A–D of Koriyama et al. (Assumption D(3) is unverified), excess-vs-full prediction risk equivalence, data-conditional random risk, and Python numerics.
