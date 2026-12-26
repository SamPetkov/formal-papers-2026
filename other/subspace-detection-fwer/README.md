# Formalization of `subspace-detection-fwer`

> This formalization is of the specific version of the work recorded in [`formalization.yaml`](formalization.yaml) (`hexagon:2612.01056v1`). The author(s) may have revised or updated the work since then or published a newer version elsewhere. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Source paper:** Samuil Petkov, *Finite-Sample Error-Rate Control, Exact Support Recovery, and Sharpness Obstructions under the Linear Subspace Model*, Hexagon `2612.01056v1` (30 November 2026), <https://hexagonmath.org/2612.01056v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** <https://github.com/SamPetkov/subspace-detection-fwer-lean/tree/bdd162c927c4953f0bd04006cdcbb2a1427ad6a1>.
- **Changes made in this port:** Converted to Lean 4 `v4.37.0` and the `PaperLib` module layout under `Papers.subspace_detection_fwer`, split `Proof.lean` into `<= 1,500`-line modules (`Part01.lean`–`Part13.lean` and `Main.lean`), wrapped lines to `<= 100` characters, adapted proofs for Mathlib `v4.37.0` and `mathlibStandardSet`, and excluded raw manuscripts and auxiliary Python scripts from Git.

## Main Results

All declaration names below are relative to `Papers.subspace_detection_fwer`.

| Paper result | Lean declaration | File |
| --- | --- | --- |
| Finite-sample Bonferroni FWER/power and BH FDR/mFDR/power bounds (Theorems 1.1–1.2) | `SolveAll.LinearSubspaceFiniteSampleFWERPower` | [Main.lean](Papers/subspace_detection_fwer/Main.lean) |
| Sharpness obstructions: FWER violation, BH mFDR identity, incoherence threshold, two-object bridge (Theorem 1.3) | `SolveAll.LinearSubspaceSharpnessObstructions` | [Main.lean](Papers/subspace_detection_fwer/Main.lean) |

## Formalization Notes

- Greedy peak extraction breaks ties by smallest index.
- Probability foundations (real exponential/logarithm, Borel σ-algebras, probability measures, dyadic expectation/integral, product measures, uniform law on `[0, 1]`, Lebesgue/Gaussian integrals, and Givens-rotation invariance) are built directly on top of Mathlib's real numbers, linear algebra, topology, outer measures, and measurable spaces; no lemma identifying these with Mathlib's Gaussian product measure is included.
- Corollary 1.4, Section 7, and the Python scripts are not formalized.
