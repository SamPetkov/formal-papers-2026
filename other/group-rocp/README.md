# Formalization of `group-rocp`

> This formalization is of the specific version of the work recorded in [`formalization.yaml`](formalization.yaml) (`hexagon:2612.01048v1`). The author(s) may have revised or updated the work since then or published a newer version elsewhere. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Source paper:** Samuil Petkov, *Decision-Optimal Conformal Prediction Sets under Group-, Label-, and Localized-Conditional Guarantees*, Hexagon `2612.01048v1` (30 November 2026), <https://hexagonmath.org/2612.01048v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** <https://github.com/SamPetkov/group-rocp-lean/tree/79d1c9dd4ef29f8d925ca70cd71126a58a00d10d>.
- **Changes made in this port:** Converted to Lean 4 `v4.37.0` and the `PaperLib` module layout under `Papers.group_rocp`, split `Proof.lean` into `<= 1,500`-line modules (`Part01.lean`–`Part05.lean` and `Main.lean`), wrapped lines to `<= 100` characters, adapted proofs for Mathlib `v4.37.0` and `mathlibStandardSet`, and excluded raw manuscripts and auxiliary Python scripts from Git.

## Main Results

All declaration names below are relative to `Papers.group_rocp`.

| Paper result | Lean declaration | File |
| --- | --- | --- |
| Five-way master theorem for group-, label-, and localized-conditional ROCP (Theorems 2.3(2), 2.5, 4.4, 5.3(2); Corollary 3.3; Propositions 2.1, 5.1–5.2, 6.1–6.5) | `SolveAll.GroupLabelConditionalROCP` | [Main.lean](Papers/group_rocp/Main.lean) |

## Formalization Notes

- All results are stated for finite feature, outcome, action, and randomization spaces.
- Theorem 5.3(2)'s sublevel-set conclusion takes a tie-broken dual selector as an explicit hypothesis; existence of LP-cal dual optima and of a tie-broken selector is not formalized.
- Proposition 6.1 formalizes the two strict inequalities (not global uniqueness), and Proposition 6.4 formalizes the lower-bound implication (not attainment).
- Computational-complexity statements (Remark 4.5 and the evaluation count in Theorem 5.3(2)), Remark 4.6 (general measurable feature space), and Python scripts are not formalized.
