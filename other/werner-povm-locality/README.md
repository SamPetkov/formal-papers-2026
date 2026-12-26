# Bell Locality of Two-Qubit Werner States under Arbitrary General Measurements

Lean 4 formalization of the algebraic, geometric, and post-processing proofs for two-qubit Werner state locality under arbitrary finite-outcome qubit POVMs up to visibility $v = 157991/250000 = 0.631964$.

## Source & Attribution

- **Source paper:** Samuil Petkov, *Bell Locality of Two-Qubit Werner States under Arbitrary General Measurements*, Hexagon `2612.05955v1` (2026), <https://hexagonmath.org/2612.05955v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** <https://github.com/SamPetkov/werner-povm-locality/tree/3210b9574554181f20e8f144c485ac29ca266852>.
- **Port status:** Verified on Lean 4 `v4.37.0` (`lake build`, `period_ci.py check-static`, `period_ci.py audit`, `leanchecker`, and standard axioms only).

## Main Results

| Paper result | Lean declaration | File |
| --- | --- | --- |
| Exact `Q(sqrt 5)` & `Z[sqrt 5]` arithmetic and sound sign tests | `Papers.werner_povm_locality.WernerPovmLhv.Q5.isPosBool_sound`, `Z5.isPosBool_sound` | [Q5.lean](Papers/werner_povm_locality/Q5.lean), [I60Design.lean](Papers/werner_povm_locality/I60Design.lean) |
| `I_60` subset `SO(3)` and universal symbolic spherical 2-design | `Papers.werner_povm_locality.WernerPovmLhv.i60_exact_2design_all5` | [I60Design.lean](Papers/werner_povm_locality/I60Design.lean) |
| `Q_122` Euler-tight simplicial boundary and scaled inradius `31251/31250` | `Papers.werner_povm_locality.WernerPovmLhv.q122_all_240_faces_contain_scaled_ball`, `q122_closed_oriented_surface` | [PolytopeQ122.lean](Papers/werner_povm_locality/PolytopeQ122.lean) |
| Arbitrary-POVM scaled post-processing and convex lift | `Papers.werner_povm_locality.WernerPovmLhv.scaled_finite_vertex_povm_reduction`, `scaled_lhv_postprocessing_arbitrary_povm` | [PolytopeQ122.lean](Papers/werner_povm_locality/PolytopeQ122.lean) |
| 4x4 Werner Born rule and rank-1 residual absorption | `Papers.werner_povm_locality.WernerPovmLhv.coupled_lhv_reproduces_werner_born_rule`, `repaired_visibility_exact_bound` | [CoupledLhv.lean](Papers/werner_povm_locality/CoupledLhv.lean) |
| Master arbitrary-POVM locality reduction (`v <= 157991/250000`) | `Papers.werner_povm_locality.WernerPovmLhv.arbitrary_povm_werner_locality_from_extreme_orbit_lhv` | [CoupledLhv.lean](Papers/werner_povm_locality/CoupledLhv.lean) |

## Formalization Notes & Trust Boundary

- **Unconditional Tier 1 proofs in Lean:** Exact `Q(sqrt 5)` and `Z[sqrt 5]` arithmetic/sign soundness, `I_60` distinctness, `SO(3)` membership, and symbolic spherical 2-design identities, `Q_122` Euler-tight simplicial boundary closure and scaled inradius `s = 31251/31250`, arbitrary-POVM scaled finite-vertex post-processing, `4 x 4` Werner singlet Born-rule trace identity, `O(3)`-invariant Frobenius/Euclidean transport bounds, and rank-1 residual absorption with exact visibility arithmetic.
- **Explicit hypothesis for Tier 2 finite certificate:** The unscreened exact `Z[sqrt 5]` enumeration of the 922,571 extreme points (7,971 `I_h`-orbits) of `P_{Q_122}`, `I_60`/`I_h` group closure, and the 12,000-state exact `Q(sqrt 5)` certificate evaluation are verified outside Lean by the companion zero-float Python verifier (`verification/verify_werner_povm.py`) and enter `arbitrary_povm_werner_locality_from_extreme_orbit_lhv` as an explicit theorem hypothesis. Zero custom axioms are declared.
