# Erdős Problem 625: A Full-Sequence Quantitative Gap Between the Chromatic and Cochromatic Numbers of a Random Graph

This package formalizes **Samuil Petkov**, *"A Full-Sequence Quantitative Gap Between the Chromatic and Cochromatic Numbers of a Random Graph"*, [Hexagon `2611.00562v1`](https://hexagonmath.org/2611.00562v1) (2026; see [`formalization.yaml`](formalization.yaml)).

## Source & Attribution

- **Source work:** Samuil Petkov, *"A Full-Sequence Quantitative Gap Between the Chromatic and Cochromatic Numbers of a Random Graph"*, Hexagon `2611.00562v1` (2026), <https://hexagonmath.org/2611.00562v1>, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** Adapted from [`SamPetkov/Erdos625-formalization`](https://github.com/SamPetkov/Erdos625-formalization/tree/e9035271c5ccffa3ee351412b0864ed7017e1904) (`e9035271c5cc`, Lean `v4.31.0`, CC BY 4.0) and ported to Lean `v4.37.0` and `PaperLib v4.37.0` under the [Apache License, Version 2.0](LICENSE).

## Main Result

The top-level theorem in [`Papers/erdos_625/Section15FinalInstantiation.lean`](Papers/erdos_625/Section15FinalInstantiation.lean) is:

```lean
theorem Papers.erdos_625.Erdos625.erdos625 :
    Papers.erdos_625.Erdos625.Erdos625Statement
```

which states that for the finite binomial random graph $G(n, 1/2)$ (`randomGraphMeasure n halfProbability`), the probability of the gap event

```text
(chromaticNumber G : ℝ) - (cochromaticNumber G : ℝ)
  ≥ ((Real.log 2) ^ 2 / 4 * Real.log (200 / 153)) * (n : ℝ) / (Real.log n) ^ 3
```

tends to $1$ along the full sequence $n \to \infty$.

## Architecture & Module Map

The package contains `486` Lean `v4.37.0` modules under `Papers/erdos_625/` (all strictly below 1,500 lines, opting into the Lean `module` system under `namespace Papers.erdos_625` with `@[expose] public section`), organized along the manuscript's sections:

- **Foundations & random-graph model:** `Foundation.lean`, `GraphModel.lean`, `Target.lean`, `RandomGraphUniformLaw.lean`, `ProbabilityTools.lean`, `BoundedDifferences.lean`, `BlockBoundedDifferences.lean`, `IndependentSets.lean`.
- **Phase parameter & entropy optimization:** `Phase*.lean`, `ProfileEntropyS4.lean`, `ProfileOptimizer*.lean`, `ProfileValue*.lean`, `SignedFour*.lean`, `PhaseSignedFourSize*.lean`, `RootSeparation*.lean`.
- **Signed second-moment & configuration-model bounds (Sections VI–IX):** `Section6*.lean`, `Section8*.lean` (with `Section8FusedWeightedEndpointRowSum.lean` split into `Section8FusedWeightedEndpointRowSumAux.lean` + `Section8FusedWeightedEndpointRowSum.lean`), `Section9*.lean`.
- **Amplification, chromatic lower tail & partial-diagonal assembly (Sections X–XV):** `Section10*.lean`, `Section11*.lean`, `Section12*.lean` (with `Section12FixedOffsetPartialDiagonalAssembly.lean` and `Section12PartialDiagonalAssembly.lean` split via `*Aux.lean`), `Section13*.lean`, `Section14*.lean`, `Section15FinalInstantiation.lean`.

## Formalization Notes

- The benchmark stub `Challenge.lean`, the 89,538-line concatenated bundle `Erdos625SelfContained.lean`, and the interactive `#print axioms` script `AxiomAudit.lean` from the companion repository are excluded; axiom auditing is performed directly by `lake exe axioms --root Papers` and `leanchecker`.
- The three modules exceeding 1,500 lines (`Section8FusedWeightedEndpointRowSum.lean`, `Section12FixedOffsetPartialDiagonalAssembly.lean`, `Section12PartialDiagonalAssembly.lean`) were split into companion `*Aux.lean` helper modules so every file satisfies `weak.linter.style.longFile = 1500`.
- As noted in the companion repository, the manuscript's nonconstant phase-resolved refinement involving $A_4(\delta_n)$ is outside the scope of the formalized top-level theorem `erdos625`.
- All declarations depend strictly on the standard Lean axioms `[propext, Classical.choice, Quot.sound]` with zero `sorry`, `admit`, `native_decide`, or `set_option` overrides.

## Verification

```bash
lake exe cache get
lake build
python3 .lake/packages/PaperLib/scripts/period_ci.py check-static --paper-dir .
python3 .lake/packages/PaperLib/scripts/period_ci.py audit --paper-dir .
```
