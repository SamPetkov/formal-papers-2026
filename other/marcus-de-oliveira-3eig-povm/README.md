# Formalization of `marcus-de-oliveira-3eig-povm`

> This formalization is of the specific version of the work recorded in [`formalization.yaml`](formalization.yaml) (`hexagon:2612.01995v1`). The author(s) may have revised or updated the work since then or published a newer version elsewhere. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Source paper:** Samuil Petkov, *The Complete 3 × 3 Three-Outcome POVM Minor Polytope, All (r₁, r₂, r₃) × (N − 3, 1, 1, 1) Complex Normal Marcus–de Oliveira Conjecture, and Universal m-Way Projection-DPP Dominance*, Hexagon `2612.01995v1` (2026), <https://hexagonmath.org/2612.01995v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** <https://github.com/SamPetkov/marcus-de-oliveira-3eig-povm-lean/tree/567b8a38ae443b364d07a65a067eb681b2d32572> (author-contributed companion adapted under [Apache-2.0](LICENSE)).
- **Changes made in this port:** Converted to Lean 4 `v4.37.0` and the `PaperLib` module layout under `Papers.marcus_de_oliveira_3eig_povm`, removed all `set_option` directives, split large modules into 12 files each under the 1,500-line limit, and excluded raw manuscripts and auxiliary Python scripts from Git.

## Main Results

All declaration names below are relative to `Papers.marcus_de_oliveira_3eig_povm`.

| Paper result | Lean declaration | File |
| --- | --- | --- |
| Theorem 1: Universal `m`-way cross-intersecting projection-DPP inequality | `DPPAndSharpness.mway_cross_intersecting_projection_dpp` | [ProjectionDPP.lean](Papers/marcus_de_oliveira_3eig_povm/ProjectionDPP.lean) |
| Theorem 2: Exact 3-vs-4 distinct-eigenvalue sharpness obstruction | `DPPAndSharpness.sharpness_four_distinct_eigenvalues`, `DPPAndSharpness.U4_no_eig_indep_weights` | [SharpnessFourEig.lean](Papers/marcus_de_oliveira_3eig_povm/SharpnessFourEig.lean) |
| Theorem 3: Schur-complement PSD minor dominance and 6D `F01` facet | `DPPAndSharpness.schur_gram_identity`, `DPPAndSharpness.schur_complement_psd_minor_dominance`, `DPPAndSharpness.facet_F01_n6_222` | [DPPAndSharpness.lean](Papers/marcus_de_oliveira_3eig_povm/DPPAndSharpness.lean) |
| Theorem 4: Exact equivalence `POVM(k, 3) ↔` eigenvalue-independent MOC | `MarcusDeOliveira3Eig.povm_k_3_iff_eigenvalue_independent_moc` | [MarcusDeOliveira3Eig.lean](Papers/marcus_de_oliveira_3eig_povm/MarcusDeOliveira3Eig.lean) |
| Theorem 5A: Complete `3 × 3` 3-outcome POVM minor polytope (94 facets, 10 orbits) | `POVM3.povm3_exists_weights`, `POVM3.povm3_convex_hull`, `POVM3.povm3_poly_identity` | [OrbitProofs.lean](Papers/marcus_de_oliveira_3eig_povm/OrbitProofs.lean) |
| Theorem 5B: Complex normal Marcus–de Oliveira conjecture for `(r₁, r₂, r₃) × (N − 3, 1, 1, 1)` | `MarcusDeOliveira3Eig.marcus_de_oliveira_three_eig_N_minus_3_weights`, `MarcusDeOliveira3Eig.marcus_de_oliveira_normal_three_eig_N_minus_3` | [MarcusDeOliveiraCore.lean](Papers/marcus_de_oliveira_3eig_povm/MarcusDeOliveiraCore.lean), [MarcusDeOliveira3Eig.lean](Papers/marcus_de_oliveira_3eig_povm/MarcusDeOliveira3Eig.lean) |
| Pure-integer Fourier–Motzkin certificate & `S₃ × S₃` orbit reduction | `POVM3.FM94.exists_weights_of_facets94`, `POVM3.FM94.all94_of_10_orbits` | [FM94Certificate.lean](Papers/marcus_de_oliveira_3eig_povm/FM94Certificate.lean) |
