# The Herzog–Schönheim Conjecture for Compositional Towers and Group Extensions

Lean 4 formalization of the five compositional lifting/dichotomy/monoid engines, the exact $A_5$ multiplicative-closure reciprocal sum $\Sigma_\infty(A_5) = 5611/5852 < 1$, pure-algebra pair bans on $A_5, A_6, S_6$, kernel-checked exact rational certificates, and conditional master assembly theorems for Erdős Problem \#274.

## Source & Attribution

- **Source paper:** Samuil Petkov, *The Herzog–Schönheim Conjecture (Erdős Problem \#274) for Arbitrary-Length Compositional Towers, Affine Classical Matrix Groups, Minimal-Normal-Abelian Extensions, O'Nan–Scott Socle-$S^2$ / Wreath Products, and Three-Fold Quasisimple Central Products*, Hexagon `2612.01630v1` (2026), <https://hexagonmath.org/2612.01630v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** <https://github.com/SamPetkov/hs-towers-and-extensions-lean/tree/67b4284d4c25f3f5fc6ed291734a1332bcbe57bd> (Apache-2.0).
- **Port status:** Verified on Lean 4 `v4.37.0` (`lake build`, `period_ci.py check-static`, `period_ci.py audit`, `leanchecker`, and standard axioms only).

## Main Results

| Paper result | Lean declaration | File |
| --- | --- | --- |
| Exact `A_5` monoid sum `5611/5852 < 1` & `A_5`-tower HS | `Papers.hs_towers_and_extensions.Wave4HS.a5_sigma_infty_tsum`, `a5_tower_HS` | [CompositionalMonoidPart1.lean](Papers/hs_towers_and_extensions/CompositionalMonoidPart1.lean) |
| Pure-algebra `(5,6)`-ban on `A_5` & `(6,10)`-bans on `A_6`, `S_6` | `Papers.hs_towers_and_extensions.Wave4HS.a5_five_six_ban`, `a6_six_ten_ban`, `s6_six_ten_ban` | [CompositionalMonoidPart1.lean](Papers/hs_towers_and_extensions/CompositionalMonoidPart1.lean), [CompositionalBansPart2.lean](Papers/hs_towers_and_extensions/CompositionalBansPart2.lean) |
| Theorem I (minimal-normal-abelian quotient criterion, unconditional) | `Papers.hs_towers_and_extensions.Wave4HS.minimal_normal_abelian_HS` | [Wave4CoreEnginesPart1.lean](Papers/hs_towers_and_extensions/Wave4CoreEnginesPart1.lean) |
| Theorem II (affine classical matrix groups, conditional) | `Papers.hs_towers_and_extensions.Wave4HS.theorem_II_affine_classical_HS` | [CompositionalCertsAndMaster.lean](Papers/hs_towers_and_extensions/CompositionalCertsAndMaster.lean) |
| Theorems III.1–III.3 (compositional & exceptional towers, conditional) | `Papers.hs_towers_and_extensions.Wave4HS.theorem_III_1_homogeneous_composition_HS`, `theorem_III_3_exceptional_tower_extensions_HS` | [CompositionalCertsAndMaster.lean](Papers/hs_towers_and_extensions/CompositionalCertsAndMaster.lean) |
| Theorems IV.1–IV.2 & V (wreath & 3-fold central products, conditional) | `Papers.hs_towers_and_extensions.Wave4HS.theorem_IV_1_socle_S2_HS`, `theorem_IV_2_wreath_products_HS`, `theorem_V_three_fold_quasisimple_central_product_HS` | [CompositionalCertsAndMaster.lean](Papers/hs_towers_and_extensions/CompositionalCertsAndMaster.lean) |

## Formalization Notes & Trust Boundary

- `Wave4CoreEngines.lean` was split into `Wave4CoreEnginesPart1.lean` and `Wave4CoreEnginesPart2.lean`, and `CompositionalMonoidAndBans.lean` was split into `CompositionalMonoidPart1.lean`, `CompositionalBansPart2.lean`, and `CompositionalCertsAndMaster.lean` to comply with the 1,500-line file limit.
- **Conditional extension theorems:** While the five core engines (including `minimal_normal_abelian_HS` whenever `properIndexSum (G ⧸ V) ≤ (p - 1) / p`), `a5_sigma_infty_tsum`, `a5_tower_HS`, the pure-algebra `A_5`/`A_6`/`S_6` bans, and all exact rational certificates are proved unconditionally in Lean with zero custom axioms, the master extension assembly theorems (`Theorems II–V`) require explicit CFSG structural, quotient, or index-set hypotheses, and critical-case CFSG quotients for Theorem I outside `properIndexSum (G ⧸ V) ≤ (p - 1) / p` rely on the separate pair-ban and rational certificates.
