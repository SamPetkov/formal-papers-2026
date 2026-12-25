# Formalization of `rational-128-gon`

> This formalization is of the specific version of the work recorded in [`formalization.yaml`](formalization.yaml) (`hexagon:2612.02975v1`). The author(s) may have revised or updated the work since then or published a newer version elsewhere. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Source paper:** Samuil Petkov, *A Rational 128-Gon Near Reinhardt's Perimeter Bound*, Hexagon `2612.02975v1` (16 December 2026), <https://hexagonmath.org/2612.02975v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** <https://github.com/SamPetkov/rational-128-gon/tree/cefc7a6003db24ef96c36de44ccc2078009fed75>.
- **Changes made in this port:** Converted to Lean 4 `v4.37.0` and the `PaperLib` module layout under `Papers.rational_128_gon`, removed `set_option` directives, and excluded raw manuscripts and auxiliary CSV/Python files from Git.

## Main Results

All declaration names below are relative to `Papers.rational_128_gon.SmallPolygon`.

| Paper result | Lean declaration | File |
| --- | --- | --- |
| Explicit rational 128-gon on `ℤ / 10^76` with diameter `< 1`, strict convexity, symmetry, and gap `< 3.942892261996575e-44` | `certified_vertices`, `exists_polygon` | [Plane.lean](Papers/rational_128_gon/Plane.lean) |
| Combined integer-witness geometry and perimeter gap | `witness_gap` | [Gap.lean](Papers/rational_128_gon/Gap.lean) |
| Six-step half-angle rational upper bound on `256 sin(π / 256)` | `upper_sine` | [Sine.lean](Papers/rational_128_gon/Sine.lean) |
| Kernel-checked strict diameter, convexity, and edge-length floor | `geometry`, `length_floor` | [Witness.lean](Papers/rational_128_gon/Witness.lean) |
