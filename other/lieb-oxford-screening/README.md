# Local Charge Fluctuations and a Screening Bound for the Lieb–Oxford Constant

Lean 4 formalization of the structural inequalities, transport envelopes, exact 10-bin rational layer-cake certificates, Palsson bridge, and V2 frontier levers for the Lieb–Oxford constant upper bound.

## Source & Attribution

- **Source paper:** Samuil Petkov, *Local Charge Fluctuations and a Screening Bound for the Lieb–Oxford Constant*, Hexagon `2612.03324v1` (2026), <https://hexagonmath.org/2612.03324v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** <https://github.com/SamPetkov/lieb-oxford-screening/tree/98e163b25435f85fc38aae70f351b424f0ceaa53>.
- **Port status:** Verified on Lean 4 `v4.37.0` (`lake build`, `period_ci.py check-static`, `period_ci.py audit`, `leanchecker`, and standard axioms only).

## Main Results

| Paper result | Lean declaration | File |
| --- | --- | --- |
| Cubic `c_min` certificate and `c_eff` monotonicity | `Papers.lieb_oxford_screening.LiebOxford.cMin_ge_of_cubic_cert`, `cEff_antitone` | [CubicCMin.lean](Papers/lieb_oxford_screening/CubicCMin.lean) |
| Non-separable variance identity & discrete ODE closure | `Papers.lieb_oxford_screening.LiebOxford.discrete_nonseparable_variance_identity`, `discrete_coupled_ode_closure` | [NonSeparableVariance.lean](Papers/lieb_oxford_screening/NonSeparableVariance.lean) |
| Dip lower bound and radial ladder contraction | `Papers.lieb_oxford_screening.LiebOxford.dip_lower_bound`, `radial_ladder_pointwise_ineq` | [QuantileAndDip.lean](Papers/lieb_oxford_screening/QuantileAndDip.lean) |
| Singularity-free occupancy and Young elimination | `Papers.lieb_oxford_screening.LiebOxford.E_moment_pointwise`, `occupancy_young_bound` | [SingularityFreeOccupancy.lean](Papers/lieb_oxford_screening/SingularityFreeOccupancy.lean) |
| Closed-form `A_0^new`, `A_2^new`, `C_X`, `C_E^new` & Blichfeldt/lens bounds | `Papers.lieb_oxford_screening.LiebOxford.A0_integral_eq_closed_form`, `blichfeldt_packing_ineq` | [TransportEnvelopes.lean](Papers/lieb_oxford_screening/TransportEnvelopes.lean) |
| 35-decimal Machin `pi` bracket & 10-bin V1 certificate | `Papers.lieb_oxford_screening.LiebOxford.machin_pi_bounds`, `exact_certified_upper_closure` | [ExactBinCore.lean](Papers/lieb_oxford_screening/ExactBinCore.lean), [ExactBinCerts9AndAssembly.lean](Papers/lieb_oxford_screening/ExactBinCerts9AndAssembly.lean) |
| Palsson screening interface bridge (conditional) | `Papers.lieb_oxford_screening.LiebOxford.Palsson.palsson_bridge_upper_bound` | [PalssonBridge.lean](Papers/lieb_oxford_screening/PalssonBridge.lean) |
| V2 frontier levers & certified upper endpoint closure (conditional) | `Papers.lieb_oxford_screening.LiebOxford.v2_certified_cube_ineq`, `v2_certified_upper_endpoint_closure` | [V2LeversPart1.lean](Papers/lieb_oxford_screening/V2LeversPart1.lean), [V2LeversPart2.lean](Papers/lieb_oxford_screening/V2LeversPart2.lean) |

## Formalization Notes & Trust Boundary

- `ExactBinCertificates.lean` was split into `ExactBinCore.lean`, `ExactBinCerts0to2.lean`, `ExactBinCerts3to5.lean`, and `ExactBinCerts9AndAssembly.lean`, and `V2Levers.lean` was split into `V2LeversPart1.lean` and `V2LeversPart2.lean` to comply with the 1,500-line file limit.
- **Conditional upper endpoint:** All structural lemmas, transport integrals, Machin `pi` brackets, 10-bin V1 rational certificates (`1.450792756325144650505193072407`), and V2 frontier levers are proved unconditionally in Lean with zero custom axioms. The final upper-endpoint theorems (`palsson_bridge_upper_bound` and `v2_certified_upper_endpoint_closure`) take the screening inequality / Palsson interface hypotheses, decrement bounds, and `pi` upper bound as explicit theorem parameters. The continuous analytic passage to the screening inequality, the sharper 12-bin V2 numerical decrement (`1.450792753073456318164256229312`), and the BCC floating-crystal lower bound reside outside Lean in the companion Python verifier.
