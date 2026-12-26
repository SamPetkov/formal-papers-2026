# Marcus's Block-Permanent Conjecture at $(m = 6, k = 2)$

Lean 4 formalization of the three-channel multi-bend walled-Brauer decomposition, exact rational $LDL^T$ certificates across all 858 highest-weight blocks, exhaustive 202,410-matrix routing transfer, Pieri/Weyl dimension identities, and conditional main permanent comparison and equality theorems for Marcus's conjecture at $(m = 6, k = 2)$.

## Source & Attribution

- **Source paper:** Samuil Petkov, *Complete Unconditional Resolution of Marcus's Block-Permanent Conjecture at Order Six via a Three-Channel Multi-Bend Walled-Brauer Decomposition and Exact Rational $LDL^T$ Certificates*, Hexagon `2612.01617v1` (2026), <https://hexagonmath.org/2612.01617v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** <https://github.com/SamPetkov/marcus-m6k2-all-rank-lean/tree/a6dce2be715c915219d20857f9a04a78dfa0332c> (Apache-2.0).
- **Port status:** Verified on Lean 4 `v4.37.0` (`lake build`, `period_ci.py check-static`, `period_ci.py audit`, `leanchecker`, and standard axioms only).

## Main Results

| Paper result | Lean declaration | File |
| --- | --- | --- |
| All 858 exact rational `LDL^T` block certificates (unconditional) | `Papers.marcus_m6k2_all_rank.Marcus62.hwBlocks858_grand_summary` | [LDLtCertificates.lean](Papers/marcus_m6k2_all_rank/LDLtCertificates.lean) |
| Exhaustive 202,410-matrix routing transfer (unconditional) | `Papers.marcus_m6k2_all_rank.Marcus62.avgS6_eq_864M_splitInd` | [CoverAll202410Part2.lean](Papers/marcus_m6k2_all_rank/TransferBatches/CoverAll202410Part2.lean) |
| Pieri plethysm row bounds & Weyl dimension match (unconditional) | `Papers.marcus_m6k2_all_rank.Marcus62.pieri_dim_matches_all3` | [PieriAndEquality.lean](Papers/marcus_m6k2_all_rank/PieriAndEquality.lean) |
| Main `(m = 6, k = 2)` permanent inequality (conditional on `SchurWeyl3ChannelHWBridge`) | `Papers.marcus_m6k2_all_rank.Marcus62.marcus_m6k2_all_rank_ineq` | [PieriAndEquality.lean](Papers/marcus_m6k2_all_rank/PieriAndEquality.lean) |
| Equality characterizations (conditional on `SchurWeyl3ChannelHWBridge`) | `Papers.marcus_m6k2_all_rank.Marcus62.marcus_m6k2_equality_no_zero_row`, `marcus_m6k2_equality_diagBlocksPosDef` | [PieriAndEquality.lean](Papers/marcus_m6k2_all_rank/PieriAndEquality.lean) |

## Formalization Notes & Trust Boundary

- `TransferCore.lean`, `TransferBatches/WitnessBST.lean`, and `TransferBatches/CoverAll202410.lean` were split into smaller modules below the 1,500-line file limit.
- **Conditional Schur–Weyl transport:** All 858 exact rational $LDL^T$ certificates, the exhaustive 202,410-matrix routing transfer, Pieri row-length/Weyl dimension identities, and the bent-contraction equality reduction are proved unconditionally in Lean with zero custom axioms. The final permanent inequality and equality theorems (`marcus_m6k2_all_rank_ineq`, `marcus_m6k2_equality_no_zero_row`, `marcus_m6k2_equality_diagBlocksPosDef`) take `bridge : SchurWeyl3ChannelHWBridge` as an explicit hypothesis packaging the representation-theoretic transport step.
