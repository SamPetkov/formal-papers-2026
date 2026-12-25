# Formalization of `planar-data-selection-all-n`

> This formalization is of the specific version of the work recorded in [`formalization.yaml`](formalization.yaml) (`hexagon:2611.00511v1`). The author(s) may have revised or updated the work since then or published a newer version elsewhere. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Source paper:** Samuil Petkov, *The planar data-selection constants F(2,n) = 2n/(2n-1), including F(2,3) = 6/5 and F(2,2) = 4/3*, Hexagon `2611.00511v1` (2026), <https://hexagonmath.org/2611.00511v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** <https://github.com/SamPetkov/planar-data-selection-all-n/tree/e7feaec15656d1e3704c0f9da50b3b687ec2eb81>.
- **Port status:** Static-checked (`period_ci.py check-static` exit 0); Cloud Lean 4 `v4.37.0` `lake build` + `leanchecker` verification pending (originated on `v4.31.0`).

## Main Results

| Paper result | Lean declaration | File |
| --- | --- | --- |
| Theorem 1 (`F(2, n) = 2n / (2n - 1)` for all `n >= 2`) | `Papers.planar_data_selection_all_n.PlanarDataSelection.theorem_all` | [Main.lean](Papers/planar_data_selection_all_n/Main.lean) |
| Theorem 2 (`F(2, 3) = 6 / 5`) | `Papers.planar_data_selection_all_n.PlanarDataSelection.theorem_main` | [Main.lean](Papers/planar_data_selection_all_n/Main.lean) |
| Theorem 3 (`F(2, 2) = 4 / 3`) | `Papers.planar_data_selection_all_n.PlanarDataSelection.theorem_two` | [Main.lean](Papers/planar_data_selection_all_n/Main.lean) |
| Lemma 1 (3-point support reduction) | `Papers.planar_data_selection_all_n.PlanarDataSelection.support_reduction` | [SupportReduction.lean](Papers/planar_data_selection_all_n/SupportReduction.lean) |
| Proposition 9 (Triangle certificate for all `n >= 2`) | `Papers.planar_data_selection_all_n.PlanarDataSelection.exists_certificate` | [TriangleCertificate.lean](Papers/planar_data_selection_all_n/TriangleCertificate.lean) |
