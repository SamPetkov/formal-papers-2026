# Formalization of `scrambling-rank`

> This formalization is of the specific version of the work recorded in [`formalization.yaml`](formalization.yaml) (`hexagon:2612.01050v1`). The author(s) may have revised or updated the work since then or published a newer version elsewhere. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Source paper:** Samuil Petkov, *A Sharp Dimension Dichotomy for Rank-Deficiency Bounds under Random Linear Scrambling*, Hexagon `2612.01050v1` (29 November 2026), <https://hexagonmath.org/2612.01050v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** <https://github.com/SamPetkov/scrambling-rank-lean/tree/8fa88acc21e33ab0ff116648288bb11fc07ecd5a>.
- **Changes made in this port:** Converted to Lean 4 `v4.37.0` and the `PaperLib` module layout under `Papers.scrambling_rank`, split `Proof.lean` into `<= 1,500`-line modules (`Part01.lean`–`Part03.lean` and `Main.lean`), wrapped lines to `<= 100` characters, adapted proofs for Mathlib `v4.37.0` and `mathlibStandardSet`, and excluded raw manuscripts and auxiliary Python scripts from Git.

## Main Results

All declaration names below are relative to `Papers.scrambling_rank`.

| Paper result | Lean declaration | File |
| --- | --- | --- |
| Sharp dimension dichotomy for nonsingular generating matrices (Theorem 1.2 (a)⇔(c)) | `SolveAll.LinearScramblingRankDeficiency.sharp_dichotomy` | [Main.lean](Papers/scrambling_rank/Main.lean) |
| Sharp dimension dichotomy for arbitrary generating matrices (Theorem 1.2 (b)⇔(c)) | `SolveAll.LinearScramblingRankDeficiency.sharp_dichotomy_arbitrary` | [Main.lean](Papers/scrambling_rank/Main.lean) |
| Refutation of uniform linear-in-r bound across dimensions | `SolveAll.LinearScramblingRankDeficiency.not_exists_uniform_linear_bound` | [Main.lean](Papers/scrambling_rank/Main.lean) |

## Formalization Notes

- Covers square generating matrices `G_j ∈ F_2^{m×m}` and infinite precision (`E = ∞` via finite projective levels) only, using a custom base-2 logarithm `log2`.
- Remarks 1.1 and 1.5, the parenthetical parameter specifications in Corollary 1.4 (`r = (s-1)m`, `m = 2^k - 1`, `r = Θ(log m)`), the identification of `(I_m, J_m)` as a `(0,m,2)`-net, and the Python scripts are not formalized.
