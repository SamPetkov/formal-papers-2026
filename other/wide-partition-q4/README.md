# Formalization of `wide-partition-q4`

> This formalization is of the specific version of the work recorded in [`formalization.yaml`](formalization.yaml) (`hexagon:2612.01997v1`). The author(s) may have revised or updated the work since then or published a newer version elsewhere. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Source paper:** Samuil Petkov, *An Independent Universal 0-1 Dual Collapse Proof and Unconditional Lean 4 Formalization of the Wide Partition Conjecture and Wide Latin Tableau Colorability for Four Distinct Part Sizes*, Hexagon `2612.01997v1` (2026), <https://hexagonmath.org/2612.01997v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** <https://github.com/SamPetkov/wide-partition-q4-lean/tree/e7c3c63b73c285a745910ef339e43a94694eda03>.
- **Port status:** Verified on Lean 4 `v4.37.0` + PaperLib `v4.37.0` (`period_ci.py check-static` exit 0, `period_ci.py audit` exit 0 across 50/50 modules and 2,373 declarations with standard axioms only, and `lake env leanchecker --verbose` exit 0 on all 50 modules; ported from `v4.27.0`).

## Main Results

| Paper result | Lean declaration | File |
| --- | --- | --- |
| Wide Partition Conjecture for `q <= 4` (suffix-wide) | `Papers.wide_partition_q4.WidePartitionQ4.wide_partition_conjecture_q_le_4` | [MainTheoremQ4.lean](Papers/wide_partition_q4/MainTheoremQ4.lean) |
| Wide Partition Conjecture for `q <= 4` (wide) | `Papers.wide_partition_q4.WidePartitionQ4.wide_partition_conjecture_wide_q_le_4` | [MainTheoremQ4.lean](Papers/wide_partition_q4/MainTheoremQ4.lean) |
| Latin Tableau Conjecture (`CDSColorable`) for `q <= 4` | `Papers.wide_partition_q4.WidePartitionQ4.latin_tableau_conjecture_q_le_4`, `latin_tableau_conjecture_col_q_le_4` | [MainTheoremQ4.lean](Papers/wide_partition_q4/MainTheoremQ4.lean) |
| Purely analytic Wide Partition proof for `q <= 3` | `Papers.wide_partition_q4.WidePartitionQ4.wide_partition_conjecture_q_le_3_analytic` | [MainTheoremQ4.lean](Papers/wide_partition_q4/MainTheoremQ4.lean) |

## Formalization Notes

- `DualCollapseAndQ3.lean` was split into `DualCollapse1.lean` and `DualCollapse2.lean`, and `CertSoundness.lean` into `CertSoundness1.lean` and `CertSoundness2.lean`, so every file stays below the 1,500-line limit.
- Optional `FormalConjecturesCompat/` comparison files were omitted to keep the package self-contained under `Papers.wide_partition_q4`.
