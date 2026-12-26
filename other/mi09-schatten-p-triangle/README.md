# Non-Frobenius Schatten-$p$ Triangle Constants for the Arithmetic Symmetric Modulus

Lean 4 formalization of universal upper bounds (conditional on named operator-inequality interfaces), unconditional fixed-dimension all-$p$ lower bounds, strict parity monotonicity, and the dimension-three rank-one pitchfork bifurcation for the arithmetic symmetric modulus $S(A) = \frac{1}{2}(|A| + |A^*|)$.

## Source & Attribution

- **Source paper:** Samuil Petkov, *Non-Frobenius Schatten-$p$ Triangle Constants for the Arithmetic Symmetric Modulus: Universal Upper Bounds, Fixed-Dimension All-$p$ Lower Bounds, Parity Monotonicity, and a Rank-One Pitchfork Bifurcation at Dimension Three*, Hexagon `2612.01739v1` (2026), <https://hexagonmath.org/2612.01739v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** <https://github.com/SamPetkov/mi09-schatten-p-triangle-lean/tree/2ca647b91a4c42ac19665d06b14e366490ddf1fd> (Apache-2.0).
- **Port status:** Verified on Lean 4 `v4.37.0` (`lake build`, `period_ci.py check-static`, `period_ci.py audit`, `leanchecker`, and standard axioms only).

## Main Results

| Paper result | Lean declaration | File |
| --- | --- | --- |
| Theorem 3C (dim-5 beats Hernandez for all `p != 2`, unconditional) | `Papers.mi09_schatten_p_triangle.MI09.Lower.mi09_thm3C_dim5_beats_hernandez` | [LowerBoundsParity.lean](Papers/mi09_schatten_p_triangle/LowerBoundsParity.lean) |
| Theorem 3C (strict parity monotonicity, unconditional) | `Papers.mi09_schatten_p_triangle.MI09.Lower.mi09_thm3C_parity_strict_mono` | [LowerBoundsParity.lean](Papers/mi09_schatten_p_triangle/LowerBoundsParity.lean) |
| Theorem 3E (unique pitchfork threshold `p_* in (1.4154, 1.4155)`, unconditional) | `Papers.mi09_schatten_p_triangle.MI09.Lower.mi09_thm3E_pitchfork_unique_threshold` | [PitchforkWitness.lean](Papers/mi09_schatten_p_triangle/PitchforkWitness.lean) |
| Theorem 3E (dim-3 beats Hernandez for all `1 < p < p_*` & `p = 5/4` witness, unconditional) | `Papers.mi09_schatten_p_triangle.MI09.Lower.mi09_thm3E_dim3_beats_hernandez_all_lt_pstar`, `mi09_thm3E_dim3_witness_p_five_fourths` | [PitchforkWitness.lean](Papers/mi09_schatten_p_triangle/PitchforkWitness.lean) |
| Lemma 1B (`S(A+B)` contraction) & unconditional `p = 4` word inequality | `Papers.mi09_schatten_p_triangle.MI09.Upper.mi09_sqrt_contraction`, `word_ineq_p4_unconditional` | [OperatorWords.lean](Papers/mi09_schatten_p_triangle/OperatorWords.lean) |
| Theorem 2 upper bounds (`p = 3, 4, 5`, `1 < p < 2`, `p > 2`, conditional) | `Papers.mi09_schatten_p_triangle.MI09.Upper.mi09_thm2_p3`, `mi09_thm2_p4`, `mi09_thm2_p5`, `mi09_thm2_lt2_strict_beats_zhang`, `mi09_thm2_gt2_strict_beats_zhang` | [ScalarDominanceAndMaster.lean](Papers/mi09_schatten_p_triangle/ScalarDominanceAndMaster.lean) |

## Formalization Notes & Trust Boundary

- `LowerBoundsAllPAndPitchfork.lean` was split into `LowerBoundsParity.lean`, `PitchforkThreshold.lean`, and `PitchforkWitness.lean`, and `OperatorContractionAndWordExpansions.lean` was split into `OperatorWords.lean`, `RealCalculusPart1.lean`, `RealCalculusPart2.lean`, `RealCalculusPart3.lean`, and `ScalarDominanceAndMaster.lean` to comply with the 1,500-line file limit.
- **Conditional upper bounds (Theorem 2):** While all lower-bound/pitchfork theorems (Theorems 3C and 3E), Lemma 1B, word expansions, the `p = 4` word inequality, and all scalar dominance proofs are completely unconditional in Lean, the master Theorem 2 assembly theorems take explicit operator-inequality input structures (`Theorem2IntInputs`, `Theorem2Lt2Inputs`, `Theorem2Gt2Inputs`) as parameters. Zero custom axioms are declared.
