# Formalization of `bhunia-good-slopes`

> This formalization is of the specific version of the work recorded in [`formalization.yaml`](formalization.yaml) (`hexagon:2612.01054v1`). The author(s) may have revised or updated the work since then or published a newer version elsewhere. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Source paper:** Samuil Petkov, *Extremal Permutations and Good-Slope Gap Bounds over Residue Rings: Fibre-Join Classifications and Infinite Families for n = 3pq (q ≥ 2p − 3) and n = 25q*, Hexagon `2612.01054v1` (9 December 2026), <https://hexagonmath.org/2612.01054v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** <https://github.com/SamPetkov/bhunia-good-slopes-lean/tree/2da45f83e8fbb7cee53b56520a127a8d45643c07>.
- **Changes made in this port:** Converted to Lean 4 `v4.37.0` and the `PaperLib` module layout under `Papers.bhunia_good_slopes`, split `Proof.lean` into `<= 1,500`-line modules (`Part01.lean`–`Part11.lean` and `Main.lean`), wrapped lines to `<= 100` characters, adapted proofs for Mathlib `v4.37.0` and `mathlibStandardSet`, and excluded raw manuscripts and auxiliary Python scripts from Git.

## Main Results

All declaration names below are relative to `Papers.bhunia_good_slopes`.

| Paper result | Lean declaration | File |
| --- | --- | --- |
| Six-part resolution of extremal permutations and good-slope gap bounds (Theorem 1.2, Parts I–VI) | `BhuniaGoodSlopes.MainResolution` | [Main.lean](Papers/bhunia_good_slopes/Main.lean) |

## Formalization Notes

- Two intermediate lemmas are weaker in Lean than in the paper: Lemma 3.4 proves existence without uniqueness, and Lemma 6.5 covers finite directions of non-collinear sets only.
- Settled gap families cover `n = 3pq` (`3 < p < q`, `q ≥ 2p - 3`) and `n = 25q` (`q ≥ 7`); Bhunia's general Questions 11.1 and 11.2 and the modulus `n = 135` remain open.
- Remark 7.3 and the Python computational diagnostics are not formalized.
