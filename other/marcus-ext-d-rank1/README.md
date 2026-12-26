# Strong Modulus Marcus Inequality for Rank-One Diagonal Block Matrices

Lean 4 formalization of the strong modulus Marcus permanent inequality and sub-Pate permanental domination for complex Hermitian positive semidefinite matrices with rank-at-most-one diagonal blocks across all $m \ge 1, k \ge 2$.

## Source & Attribution

- **Source paper:** Samuil Petkov, *Strong Modulus Marcus Inequality and Sub-Pate Permanental Domination for Rank-One Diagonal Block Matrices Across All $m \ge 1, k \ge 3$*, Hexagon `2612.01706v1` (2026), <https://hexagonmath.org/2612.01706v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** <https://github.com/SamPetkov/marcus-ext-d-rank1-lean/tree/f59da80a598ec68b4962a5c892969840927b6f9f> (Apache-2.0).
- **Port status:** Verified on Lean 4 `v4.37.0` (`lake build`, `period_ci.py check-static`, `period_ci.py audit`, `leanchecker`, and standard axioms only).

## Main Results

| Paper result | Lean declaration | File |
| --- | --- | --- |
| Master scalar gap across all `k >= 2` (31/31 certificates, unconditional) | `Papers.marcus_ext_d_rank1.ExtensionD.scalar_gap_all_kge2` | [BernsteinRayBridges.lean](Papers/marcus_ext_d_rank1/BernsteinRayBridges.lean) |
| Rank-one diagonal-block factorization (unconditional) | `Papers.marcus_ext_d_rank1.ExtensionD.rankOneDiagBlocks_factorization` | [RankOneFactorization.lean](Papers/marcus_ext_d_rank1/RankOneFactorization.lean) |
| Extension D strong modulus Marcus inequality (`k >= 3`, conditional) | `Papers.marcus_ext_d_rank1.ExtensionD.extensionD_rank1_kge3_strong_modulus` | [RankOneDiagonalMarcus.lean](Papers/marcus_ext_d_rank1/RankOneDiagonalMarcus.lean) |
| Unified strong modulus Marcus inequality (`k >= 2`, conditional) | `Papers.marcus_ext_d_rank1.ExtensionD.extensionD_rank1_all_kge2_strong_modulus` | [RankOneDiagonalMarcus.lean](Papers/marcus_ext_d_rank1/RankOneDiagonalMarcus.lean) |
| Equality characterization (conditional + nonzero diagonal) | `Papers.marcus_ext_d_rank1.ExtensionD.extensionD_rank1_equality_iff` | [RankOneDiagonalMarcus.lean](Papers/marcus_ext_d_rank1/RankOneDiagonalMarcus.lean) |

## Formalization Notes & Trust Boundary

- `BernsteinRayCertificates.lean` was split into `BernsteinRayCore.lean`, `BernsteinRayCertsA.lean`, `BernsteinRayCertsB.lean`, `BernsteinRayCertsC.lean`, `BernsteinRayCertsD.lean`, and `BernsteinRayBridges.lean`, and `RankOneDiagonalMarcus.lean` was split into `RankOneFactorization.lean` and `RankOneDiagonalMarcus.lean` to comply with the 1,500-line file limit.
- **Conditional main comparison:** While all Pade/transcendental estimates, all 31 rational Bernstein/shifted-ray certificates, `scalar_gap_all_kge2`, and the rank-one factorization/balancing infrastructure are proved unconditionally in Lean, the main permanent comparison theorems (`extensionD_rank1_kge3_strong_modulus`, `extensionD_rank1_all_kge2_strong_modulus`, `extensionD_rank1_equality_iff`) take `GaussianSubharmonicBoundRankOne` and `AnariRezaeiEntropyBound` as explicit theorem hypotheses (and the equality characterization includes a nonzero-diagonal hypothesis). Zero custom axioms are declared.
