# Formalization of `rota-2sum-rank5`

> This formalization is of the specific version of the work recorded in [`formalization.yaml`](formalization.yaml) (`hexagon:2612.01721v1`). The author(s) may have revised or updated the work since then or published a newer version elsewhere. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Source paper:** Samuil Petkov, *Rota's Basis Conjecture for Two-Sums of Rank at Most Four Matroids and All Rank-Five Matroids Without Three-Connected Simplification*, Hexagon `2612.01721v1` (2026), <https://hexagonmath.org/2612.01721v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** <https://github.com/SamPetkov/rota-2sum-rank5-lean/tree/7da42aa3642cb3119ff633caa0c3a49606685cbc> (Apache-2.0).
- **Port status:** Verified on Lean 4 `v4.37.0` (`period_ci.py check-static`, `period_ci.py audit` across all 10 modules / 1,309 declarations with standard axioms only, and `lake env leanchecker --verbose` on every module all exit 0).

## Main Results

| Paper result | Lean declaration | File |
| --- | --- | --- |
| Theorem B1 (General-rank 2-sum gluing, unconditional) | `Papers.rota_2sum_rank5.Rota2Sum.twoSum_satisfiesRota` | [Matroid2SumTheoremB1.lean](Papers/rota_2sum_rank5/Matroid2SumTheoremB1.lean) |
| Theorem B2 (Rank <= 3 pinned cyclic bands, unconditional) | `Papers.rota_2sum_rank5.Rota2Sum.rank3_pinned_cyclic_band` | [Rank3PinnedBands.lean](Papers/rota_2sum_rank5/Rank3PinnedBands.lean) |
| Corollaries B2a-B2b (Rank <= 3 2-sums & direct sums, unconditional) | `Papers.rota_2sum_rank5.Rota2Sum.corollary_B2a_twoSum_rank_le_three_rota`, `corollary_B2b_sigma_rank_le_three_rota` | [CorollariesB2.lean](Papers/rota_2sum_rank5/CorollariesB2.lean) |
| Corollary B3a (Rank <= 4 2-sums, modulo `Rank4LratBundle`) | `Papers.rota_2sum_rank5.Rota2Sum.corollary_B3a_twoSum_rank_le_four_rota` | [Rank5Main.lean](Papers/rota_2sum_rank5/Rank5Main.lean) |
| Corollary B3b (Non-3-connected rank 5, modulo `Rank4LratBundle` & `OxleyThm831Finite`) | `Papers.rota_2sum_rank5.Rota2Sum.corollary_B3b_rank5_non3connected_rota` | [Rank5Main.lean](Papers/rota_2sum_rank5/Rank5Main.lean) |

## Formalization Notes

- `Matroid2SumCore.lean`, `Rank2And3PinnedBands.lean`, and `Rank4PinnedAndRank5.lean` were split along section boundaries (including separating `Rank3HallBridge.lean` from `Rank3PinnedBands.lean`) to satisfy the 1,500-line file limit and style checks.
- Zero custom axioms are declared. The rank-4 and rank-5 theorems take `Rank4LratBundle` (and `OxleyThm831Finite` for Corollary B3b) as explicit `Prop` arguments; all rank <= 3 theorems are unconditional.
