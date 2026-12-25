# Formalization of `dc2-minimal-quadratic`

> This formalization is of the specific version of the work recorded in [`formalization.yaml`](formalization.yaml) (`hexagon:2612.01605v1`). The author(s) may have revised or updated the work since then or published a newer version elsewhere. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Source paper:** Samuil Petkov, *Minimal Quadratic-Momentum Counterexamples to the Two-Dimensional Dixmier Conjecture, Four-Variable Jacobian Conjecture, and Poisson Conjecture with Full Lean 4 Kernel Verification*, Hexagon `2612.01605v1` (2026), <https://hexagonmath.org/2612.01605v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** <https://github.com/SamPetkov/dc2-minimal-quadratic-lean/tree/229390567419b8235d1faf576741d85e2b8f08cc> (Apache-2.0).
- **Port status:** Verified on Lean 4 `v4.37.0` + `PaperLib v4.37.0` (`lake build`, `period_ci.py check-static`, `period_ci.py audit`, `leanchecker`, and `#print axioms` passing across all 22 modules with `[propext, Classical.choice, Quot.sound]` only).

## Main Results

| Paper result | Lean declaration | File |
| --- | --- | --- |
| Second Weyl algebra endomorphism non-surjectivity | `Papers.dc2_minimal_quadratic.DC2Minimal.not_dixmier_conjecture_2` | [Main.lean](Papers/dc2_minimal_quadratic/Main.lean) |
| Four-variable polynomial map non-invertibility | `Papers.dc2_minimal_quadratic.DC2Minimal.not_jacobian_conjecture_4` | [Main.lean](Papers/dc2_minimal_quadratic/Main.lean) |
| Rank-two Poisson map non-invertibility | `Papers.dc2_minimal_quadratic.DC2Minimal.not_poisson_conjecture_2` | [Main.lean](Papers/dc2_minimal_quadratic/Main.lean) |
| Linear-momentum reduction to `JC_2` | `Papers.dc2_minimal_quadratic.DC2Minimal.linear_momentum_reduces_to_JC2` | [Main.lean](Papers/dc2_minimal_quadratic/Main.lean) |
| PBW exact support and degree certificates | `Papers.dc2_minimal_quadratic.DC2Minimal.dc2CounterexampleEnd_pbw_certificates` | [Main.lean](Papers/dc2_minimal_quadratic/Main.lean) |

## Formalization Notes

- `CanonicalWeylA2.lean`, `KroneckerBridge.lean`, `PureQCounterexample.lean`, and `MainDisproofAndClassical.lean` were split along section/data boundaries (with 360-bit limb packing in `PureQData*.lean`) so every file stays below the 1,500-line limit and every line stays within the 100-character limit.
- Inspect `Spec.lean` together with `Main.lean` for exact carrier definitions and hypotheses (in particular `dc2CounterexampleEnd_not_skewField_surjective` takes an extending involution on `D` as an explicit hypothesis).
