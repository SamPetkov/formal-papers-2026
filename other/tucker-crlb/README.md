# Formalization of `tucker-crlb`

> This formalization is of the specific version of the work recorded in [`formalization.yaml`](formalization.yaml) (`hexagon:2612.01057v1`). The author(s) may have revised or updated the work since then or published a newer version elsewhere. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Source paper:** Samuil Petkov, *General-Rank Intrinsic Cramér–Rao Lower Bounds and Curvature Geometry on Tucker Manifolds*, Hexagon `2612.01057v1` (30 November 2026), <https://hexagonmath.org/2612.01057v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** <https://github.com/SamPetkov/tucker-crlb-lean/tree/d0de2c50a5c798576f5e88943bd70189560ae060>.
- **Changes made in this port:** Converted to Lean 4 `v4.37.0` and the `PaperLib` module layout under `Papers.tucker_crlb`, split `Proof.lean` into `<= 1,500`-line modules (`Part01.lean`–`Part12.lean` and `Main.lean`), wrapped lines to `<= 100` characters, adapted proofs for Mathlib `v4.37.0` and `mathlibStandardSet`, and excluded raw manuscripts and auxiliary Python scripts from Git.

## Main Results

All declaration names below are relative to `Papers.tucker_crlb`.

| Paper result | Lean declaration | File |
| --- | --- | --- |
| Seven-conjunct master theorem (Theorems 4.2(1)–(2), 4.4, 2.3(1)–(3), 3.2, 3.4; Lemma 2.2(3)) | `SolveAll.TuckerManifoldIntrinsicCRLB` | [Main.lean](Papers/tucker_crlb/Main.lean) |
| Positive sectional curvature witness (Proposition 3.5(1)) | `SolveAll.TuckerManifoldIntrinsicCRLB.positive_sectionalCurvature_witness` | [Main.lean](Papers/tucker_crlb/Main.lean) |
| Failure of Swijsen bound witness (Proposition 3.5(2)) | `SolveAll.TuckerManifoldIntrinsicCRLB.swijsen_bound_failure_witness` | [Main.lean](Papers/tucker_crlb/Main.lean) |
| Strict curvature-tightening witness (Proposition 4.5) | `SolveAll.TuckerManifoldIntrinsicCRLB.strict_curvature_tightening_witness` | [Main.lean](Papers/tucker_crlb/Main.lean) |

## Formalization Notes

- `sectionalCurvature` is defined as the unnormalized Gauss expression `⟨II(V,V), II(W,W)⟩ - ‖II(V,W)‖²` and bounded for unit `V, W` (matching sectional curvature for orthonormal `V, W`).
- `IsSmoothCurveIn` uses `ContDiff ℝ ⊤`, which denotes real-analytic (`C^ω`) regularity in Mathlib rather than `C^∞`.
- The three witness theorems (`positive_sectionalCurvature_witness`, `swijsen_bound_failure_witness`, `strict_curvature_tightening_witness`) are stated in existential form; the explicit tensors and constant `c(n, σ)` appear in their proofs.
- Elementary probability and integration foundations (Daniell–Lebesgue integration over half-open boxes, Maclaurin real exponential, Gaussian density) are constructed directly in the formalization rather than via Mathlib's `MeasureTheory`.
- Propositions 2.1, 3.3, 3.5(3), 4.6, the Ricci block formula in Theorem 2.3(3), and Section 5 (Theorems 5.1, 5.3; Lemmas 5.4–5.6, 5.8; Proposition 5.7; Corollary 5.9) are not formalized.
