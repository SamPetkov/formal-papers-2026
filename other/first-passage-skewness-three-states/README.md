# Formalization of `first-passage-skewness-three-states`

> This formalization is of the specific version of the work recorded in [`formalization.yaml`](formalization.yaml) (`hexagon:2611.00566v1`). The author(s) may have revised or updated the work since then or published a newer version elsewhere. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Source paper:** Samuil Petkov, *A sharp lower bound for entropy first-passage skewness in a three-state Markov ring*, Hexagon `2611.00566v1` (2026), <https://hexagonmath.org/2611.00566v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** <https://github.com/SamPetkov/first-passage-skewness-three-states/tree/010e6ca1e68bab62ab75ab7411cd29762554695e>.
- **Changes made in this port:** Converted to Lean 4 `v4.37.0` and the `PaperLib` module layout under `Papers.first_passage_skewness_three_states`, and excluded raw manuscripts and auxiliary scripts from Git.

## Main Results

All declaration names below are relative to `Papers.first_passage_skewness_three_states.FirstPassageSkewness`.

| Paper result | Lean declaration | File |
| --- | --- | --- |
| Theorem 1 (eq. 7): Universal lower bound `min{s(A), s(A/2), s(A/3)} ≤ S(Q)` | `skewness_ge_envelope` | [EndpointReduction.lean](Papers/first_passage_skewness_three_states/EndpointReduction.lean) |
| Theorem 1 (eq. 8): Exact fixed-affinity infimum `sInf (skewnessSet A) = envelope A` | `isGLB_skewnessSet`, `sInf_skewnessSet` | [Sharpness.lean](Papers/first_passage_skewness_three_states/Sharpness.lean) |
| §6: Homogeneous attainment and one-/two-stage sharpness limits | `homogeneousRates_skewness`, `oneStageRates_tendsto`, `twoStageRates_tendsto` | [Sharpness.lean](Papers/first_passage_skewness_three_states/Sharpness.lean) |
| §5: First and second endpoint reductions | `first_endpoint_reduction`, `second_endpoint_reduction` | [EndpointReduction.lean](Papers/first_passage_skewness_three_states/EndpointReduction.lean) |
| §4: Spectral outer region and unconditional `j₂ > 0` | `RingRates.mem_outerRegion`, `RingRates.cumulant2_pos` | [SpectralRegion.lean](Papers/first_passage_skewness_three_states/SpectralRegion.lean) |
| §3–4: Tilted/ladder determinants and Ilyushechkin 7-square SOS | `RingRates.det_xi_sub_entropyTiltedMatrix`, `symmetric_three_by_three_disc_nonneg` | [Determinant.lean](Papers/first_passage_skewness_three_states/Determinant.lean) |
| §2.1: Lifted entropy potential and exact threshold periodicity | `RingRates.thresholdBoundary_add_affinity` | [LiftedPotential.lean](Papers/first_passage_skewness_three_states/LiftedPotential.lean) |
| §1–3: Ring model, stationary balance, and order-3 cumulant conversion | `RingRates.stationary_balance`, `RingRates.skewness_eq_cumulant_ratio_unconditional` | [Model.lean](Papers/first_passage_skewness_three_states/Model.lean) |

## Formalization Notes

- `RingRates.skewness` is defined by the exact algebraic cumulant-ratio objective from Section 3 (eqs. (29) and (35)), with all deterministic Section 2 inputs (lifted potential, threshold periodicity, stationary flux, and order-3 implicit-cubic / inverse-CGF identities) formalized alongside the full global optimization and sharpness proofs (Theorem 1 and Sections 3–6). The continuous-time jump-process martingale / optional-stopping bridge in Section 2.2–2.4 identifying the probabilistic large-threshold limit with this algebraic cumulant ratio remains outside Lean scope.
