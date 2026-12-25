# Formalization of `gtz-cjs`

> This formalization is of the specific version of the work recorded in [`formalization.yaml`](formalization.yaml) (`hexagon:2612.02360v1`). The author(s) may have revised or updated the work since then or published a newer version elsewhere. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Source paper:** Samuil Petkov, *Constructive Square-Root Upper Bounds for the Real Goreinov-Tyrtyshnikov-Zamarashkin Conjecture at Ranks Three through Six*, Hexagon `2612.02360v1` (2026), <https://hexagonmath.org/2612.02360v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** <https://github.com/SamPetkov/gtz-cjs-lean/tree/e8d3de7dc00eb3821d77ee71b5626c04c36ce692>.
- **Port status:** Static-checked (`period_ci.py check-static` exit 0); Cloud Lean 4 `v4.37.0` `lake build` + `leanchecker` verification pending (originated on `v4.33.1`).

## Main Results

| Paper result | Lean declaration | File |
| --- | --- | --- |
| Caratheodory frame reduction (`<= r(r+1)/2` rows) | `Papers.gtz_cjs.GtzCjs.exists_reduced_weighted_frame` | [Caratheodory.lean](Papers/gtz_cjs/Caratheodory.lean) |
| Rank-2 weighted GTZ base case | `Papers.gtz_cjs.GtzCjs.gtzWeightedAt_two` | [RankTwo.lean](Papers/gtz_cjs/RankTwo.lean) |
| CJS induction for ranks 3, 4, 5, 6 | `Papers.gtz_cjs.GtzCjs.gtzWeightedAt_three_cjs` .. `gtzWeightedAt_six_cjs` | [SchurCjs.lean](Papers/gtz_cjs/SchurCjs.lean) |
| Unweighted rank-3 GTZ bound | `Papers.gtz_cjs.GtzCjs.gtz_unweighted_three` | [SchurCjs.lean](Papers/gtz_cjs/SchurCjs.lean) |
| Unweighted corank-3 GTZ bound | `Papers.gtz_cjs.GtzCjs.gtz_unweighted_corank_three` | [Duality.lean](Papers/gtz_cjs/Duality.lean) |
