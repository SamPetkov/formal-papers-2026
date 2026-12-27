# Strong Modulus Marcus Block-Permanent Inequality for Matrices with Diagonal Blocks

Lean 4 formalization of the strong modulus Marcus block-permanent inequality for complex Hermitian positive semidefinite matrices whose diagonal blocks are diagonal (Theorem 1.1 for $k \ge 3$ and Theorem 1.3 for $k = 2$ with real nonnegative block permanents).

## Source & Attribution

- **Source paper:** Samuil Petkov, *Strong Modulus Marcus Block-Permanent Inequality for All Block Counts with Diagonal Blocks of Size at Least Three, and an All-Rank Generalization of Chollet's Conjecture*, Hexagon `2612.01991v1` (2026), <https://hexagonmath.org/2612.01991v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** <https://github.com/SamPetkov/marcus-diagonal-kge3-lean/tree/b23dd4302dca7913a5a98f9a54d991d943fde064>.
- **Port status:** Verified on Lean 4 `v4.37.0` (`lake build`, `period_ci.py check-static`, `period_ci.py audit`, `leanchecker`, and standard axioms only).

## Main Results

| Paper result | Lean declaration | File |
| --- | --- | --- |
| Pillar 1: strict convexity of logarithmic increment (unconditional) | `Papers.marcus_diagonal_kge3.MarcusDiagonal.pillar1_strictConvexOn` | [Pillar1EntropyLogConvexity.lean](Papers/marcus_diagonal_kge3/Pillar1EntropyLogConvexity.lean) |
| Pillar 2: unified contraction-permanent bound (unconditional) | `Papers.marcus_diagonal_kge3.MarcusDiagonal.pillar2_unified_bound` | [Pillar2ContractionPart2.lean](Papers/marcus_diagonal_kge3/Pillar2ContractionPart2.lean) |
| Master scalar gap across all `k >= 3` (23/23 certificates, unconditional) | `Papers.marcus_diagonal_kge3.MarcusDiagonal.scalar_gap_all_kge3` | [BernsteinCertsPart4.lean](Papers/marcus_diagonal_kge3/BernsteinCertsPart4.lean) |
| Theorem 1.1 (`k >= 3` strong modulus Marcus & equality, conditional) | `Papers.marcus_diagonal_kge3.MarcusDiagonal.theoremB_strong_modulus_marcus`, `theoremB_equality_iff` | [StrongModulusTheoremB.lean](Papers/marcus_diagonal_kge3/StrongModulusTheoremB.lean) |
| Theorem 1.3 (`k = 2` nonnegative block permanents & equality, conditional) | `Papers.marcus_diagonal_kge3.MarcusDiagonal.theoremC_k2_nonneg_blockperm`, `theoremC_equality_iff` | [StrongModulusTheoremC.lean](Papers/marcus_diagonal_kge3/StrongModulusTheoremC.lean) |

## Formalization Notes & Trust Boundary

- `Pillar2_ContractionPermanent.lean`, `BernsteinCertificates.lean`, and `StrongModulusMarcus.lean` were split into smaller modules below the 1,500-line file limit.
- **Conditional main matrix theorems:** While Pillar 1, Pillar 2, all 23 Bernstein/shifted-ray certificates, `scalar_gap_all_kge3`, diagonal normalization, balancing, and Zhang Lemma A.1 are proved unconditionally in Lean with zero custom axioms, Theorem 1.1 (`theoremB_*`) takes `LiebPermanentInequality`, `GaussianSubharmonicBound`, and `AnariRezaeiEntropyBound` as explicit theorem hypotheses, and Theorem 1.3 (`theoremC_*`) takes `LiebPermanentInequality`, `GaussianSubharmonicBound`, `ZhangWickMarginalBound`, and `ZhangLemma15EntropyStrict` as explicit theorem hypotheses.
