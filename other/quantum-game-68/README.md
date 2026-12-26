# Formalization of `quantum-game-68`

> This formalization is of the specific version of the work recorded in [`formalization.yaml`](formalization.yaml) (`hexagon:2612.05293v1`). The author(s) may have revised or updated the work since then or published a newer version elsewhere. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Source paper:** Samuil Petkov, *Perfect Play with 68 Copies of a Bound-Entangled Two-Qutrit State*, Hexagon `2612.05293v1` (21 December 2026), <https://hexagonmath.org/2612.05293v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** <https://github.com/SamPetkov/quantum-game-68/tree/425d08dff9da6a3aaff4cac7e9e78503d89e564a> (MIT-licensed Lean companion; adapted into this [Apache-2.0](LICENSE) Formal Papers package).
- **Upstream framework attribution:** `BoundGame`, `PPTCore`, `UPB444`, `IcoGame100`, and `IcoGame` adapt Lucas Huff's MIT-licensed `BoundGame`/`PPTGame` framework from *Quantum Pseudo-Telepathy with Bound Entanglement* (`hexagon:2612.02235v1`, <https://github.com/lucashuff/dscdl-quantum/releases/tag/PPTGame-v1.0.1>).
- **Changes made in this port:** Converted to Lean 4 `v4.37.0` and the `PaperLib` module layout under `Papers.quantum_game_68`, removed all `set_option` directives, split `IcoGame` into `IcoGame100` and `IcoGame` to satisfy the 1,500-line file limit, and kept all raw manuscripts outside Git.
- **Port status:** Verified on Lean 4 `v4.37.0` (`lake build` with `style.header` enabled, `leanchecker --verbose` on all 6 modules, `period_ci.py check-static`, and `period_ci.py audit` covering 963 declarations).

## Main Results & Section Map

All declaration names below are relative to `Papers.quantum_game_68`.

| Paper section / result | Formalized declarations | Module |
| --- | --- | --- |
| §2, Weighted PPT ensembles, local filtering, classical & rectangular bounds | `BoundGame.WState`, `BoundGame.PT.filter`, `BoundGame.blocked.filter`, `BoundGame.classical_bound_rect` | [BoundGame](Papers/quantum_game_68/BoundGame.lean) |
| §2, Complex quantum strategies, PPT distillation obstruction, generalized polarization & weighted telescoping POVMs | `PPTCore.GameOn`, `PPTCore.shared_bound_rect`, `PPTCore.separable_bound_rect`, `PPTCore.reciprocal_bound_gen`, `PPTCore.report_sum_weighted` | [PPTCore](Papers/quantum_game_68/PPTCore.lean) |
| §3–4, 444-copy rational 5-cycle UPB construction (`r = 14/11`) | `UPB444.sUpb`, `UPB444.formula_perfect_444`, `UPB444.selection_bound_entanglement_444`, `UPB444.exact_classical_444`, `UPB444.deletion_444` | [UPB444](Papers/quantum_game_68/UPB444.lean) |
| §3–5, Filtered icosahedral state `sIco`, hemi-icosahedron conservation law, and 100-copy symmetric selection game | `IcoGame.sIco`, `IcoGame.pt_ico`, `IcoGame.zeros6`, `IcoGame.conservation_law`, `IcoGame.formula_perfect_100`, `IcoGame.selection_bound_entanglement_100` | [IcoGame100](Papers/quantum_game_68/IcoGame100.lean) |
| §1 & §5, Theorem 1 (part 1): 68-copy weighted selection game (`1,377` answers, `d_loc = 3^68`) | `IcoGame.block_pareto_gain`, `IcoGame.formula_perfect_68`, `IcoGame.selection_bound_entanglement_68` | [IcoGame](Papers/quantum_game_68/IcoGame.lean) |
| §1 & §5, Theorem 1 (part 2): 68-copy quantitative support game (`2^22032` questions, classical loss `≥ 2^-44064`) | `IcoGame.supportQ68_card`, `IcoGame.supp_cones`, `IcoGame.support_bound_entanglement_68` | [IcoGame](Papers/quantum_game_68/IcoGame.lean) |
| §6, Real-parameter five-vector Kantorovich optimality floor | `UPBSharpness.weighted_gram_kantorovich`, `UPBSharpness.five_cycle_overlap_sum_ge`, `UPBSharpness.upb_3x3_weighted_gram_floor`, `UPBSharpness.upb_3x3_integer_thresholds` | [UPBSharpness](Papers/quantum_game_68/UPBSharpness.lean) |

## Formalization Notes

- **Theorem numbering:** Theorem 1 in the paper has two parts (selection and support games). The formalized declarations retain the companion repository's internal names `selection_bound_entanglement_68` / `formula_perfect_68` and `support_bound_entanglement_68` (together with `PPTCore.GameOn`), as well as the intermediate 444-copy and 100-copy constructions (`UPB444` and `IcoGame100`).
- **State representation:** Section 3 of the paper describes the state via a rank-4 orthogonal projector followed by a rational local filter and normalization. The Lean formalization represents the state via four weighted rational matrices (`BoundGame.WState`) and the corresponding normalized density operator; neither headline Lean theorem separately asserts the matrix rank.
- **Five-vector calculation scope:** `UPBSharpness` proves the weighted Gram Kantorovich inequality, 5-cycle overlap floor, and conditional integer threshold implication across the real 2-parameter family `(x, y) ∈ (0, ∞)²`. It does not formalize the reduction of arbitrary complex orthogonal 3×3 product bases to this real family and sits outside the import chain of the 68-copy existence theorems. Neither the paper nor the Lean theorems claim that 68 copies are necessary.
