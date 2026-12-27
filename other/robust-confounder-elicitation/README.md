# Formalization of `robust-confounder-elicitation`

> This formalization is of the specific version of the work recorded in [`formalization.yaml`](formalization.yaml) (`hexagon:2612.01047v1`). The author(s) may have revised or updated the work since then or published a newer version elsewhere. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Source paper:** Samuil Petkov, *Robust Confounder Selection Under Imperfect Primary-Set Elicitation: Sharp Thresholds and Adaptive Query Complexity*, Hexagon `2612.01047v1` (30 November 2026), <https://hexagonmath.org/2612.01047v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** <https://github.com/SamPetkov/robust-confounder-elicitation-lean/tree/3bfe0a146ccdf52894b899235501ee806be6f5c8>.
- **Changes made in this port:** Converted to Lean 4 `v4.37.0` and the `PaperLib` module layout under `Papers.robust_confounder_elicitation`, split `Proof.lean` into `<= 1,500`-line modules (`Part01.lean`–`Part09.lean` and `Main.lean`), wrapped lines to `<= 100` characters, adapted proofs for Mathlib `v4.37.0` and `mathlibStandardSet`, and excluded raw manuscripts and auxiliary Python scripts from Git.

## Main Results

All declaration names below are relative to `Papers.robust_confounder_elicitation`.

| Paper result | Lean declaration | File |
| --- | --- | --- |
| Nine-clause master theorem on robust confounder selection and adaptive query complexity (Theorem 1.2) | `SolveAll.RobustConfounderSelectionElicitation` | [Main.lean](Papers/robust_confounder_elicitation/Main.lean) |

## Formalization Notes

- Valid adjustment sets are defined by the graphical generalized adjustment criterion; equivalence with the distributional adjustment formula is cited from the literature and not formalized.
- Correctness is formalized as the paper's soundness-and-completeness event rather than the literal biconditional.
- For Propositions 6.4–6.6 only the graph-level facts are formalized; consequences for Guo and Zhao's Algorithm 1, literal-criterion remarks in Theorems 4.2 and 4.4, and Remarks 1.1, 1.3, and 6.7 are not formalized.
- Uses custom real exponential and logarithm (`rexp`, `rlog`) instead of Mathlib's analysis library; one originally auto-bound implicit variable `n` in the companion repo was made explicit to satisfy `autoImplicit = false`.
