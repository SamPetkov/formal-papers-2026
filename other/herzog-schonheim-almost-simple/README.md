# The Herzog–Schönheim Conjecture for All Finite Almost Simple Groups

Lean 4 formalization of the coset-fiber and second-index-jump reductions, Theorem Q1 (supersolvable groups), Theorem Q2 (subgroups of $S_4 \times C$), the complete unconditional $A_6$ almost-simple theorem, exact rational index-sum certificates, and the conditional master almost-simple assembly theorem for Erdős Problem \#274.

## Source & Attribution

- **Source paper:** Samuil Petkov, *Complete Resolution of the Herzog–Schönheim Conjecture (Erdős Problem \#274) for All Finite Almost Simple Groups*, Hexagon `2612.01969v1` (2026), <https://hexagonmath.org/2612.01969v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** <https://github.com/SamPetkov/herzog-schonheim-almost-simple-lean/tree/7719ab671bae327a550715d7b77bfc9793b1ef05>.
- **Port status:** Verified on Lean 4 `v4.37.0` (`lake build`, `period_ci.py check-static`, `period_ci.py audit`, `leanchecker`, and standard axioms only).

## Main Results

| Paper result | Lean declaration | File |
| --- | --- | --- |
| Coset-fiber & second-index-jump criteria (unconditional) | `Papers.herzog_schonheim_almost_simple.CosetFiberHS.coset_fiber_criterion`, `second_index_jump_criterion` | [CosetFiberHS.lean](Papers/herzog_schonheim_almost_simple/CosetFiberHS.lean) |
| Theorem Q1: finite supersolvable groups (unconditional) | `Papers.herzog_schonheim_almost_simple.QuotientHS.satisfiesHS_of_isSupersolvable` | [SupersolvableHSPart2.lean](Papers/herzog_schonheim_almost_simple/SupersolvableHSPart2.lean) |
| Theorem Q2: subgroups of `S_4 x C` (unconditional) | `Papers.herzog_schonheim_almost_simple.QuotientHS.satisfiesHS_subgroup_S4_mul_cyclic` | [QuotientHSPart3.lean](Papers/herzog_schonheim_almost_simple/QuotientHSPart3.lean) |
| Unconditional `A_6` almost-simple theorem | `Papers.herzog_schonheim_almost_simple.ExactCertificates.almost_simple_A6_satisfiesHS` | [ExactCertificatesPart1.lean](Papers/herzog_schonheim_almost_simple/ExactCertificatesPart1.lean) |
| Master almost-simple theorem (conditional on `ClassicalCFSGAnalyticBounds`) | `Papers.herzog_schonheim_almost_simple.AnalyticBounds.almost_simple_satisfies_HS` | [AnalyticBounds.lean](Papers/herzog_schonheim_almost_simple/AnalyticBounds.lean) |

## Formalization Notes & Trust Boundary

- `SupersolvableHS.lean`, `QuotientHS.lean`, and `ExactCertificates.lean` were split into smaller modules below the 1,500-line file limit.
- **Conditional general almost-simple assembly:** While the coset-fiber criteria, Theorem Q1, Theorem Q2, `almost_simple_A6_satisfiesHS`, and all exact rational certificates are proved unconditionally in Lean with zero custom axioms, the general almost-simple theorem `almost_simple_satisfies_HS` takes `ClassicalCFSGAnalyticBounds` (`out_embedding` and `quantitative_bound`) as an explicit theorem hypothesis, and the family-specific `PSL2`/classical corollaries take subgroup-index restrictions as explicit parameters.
