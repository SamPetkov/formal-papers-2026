# Formalization of `mpemba-four-state`

> This formalization is of the specific version of the work recorded in [`formalization.yaml`](formalization.yaml) (`hexagon:2611.00660v1`). The author(s) may have revised or updated the work since then or published a newer version elsewhere. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Source paper:** Samuil Petkov, *A four-state Markovian Mpemba effect in which every triplet test fails*, Hexagon `2611.00660v1` (2026), <https://hexagonmath.org/2611.00660v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** <https://github.com/SamPetkov/mpemba-four-state/tree/4638978a16eae23d28af9d8b85bddec8dd6d419d>.
- **Changes made in this port:** Converted to Lean 4 `v4.37.0` and the `PaperLib` module layout under `Papers.mpemba_four_state`, updated Mathlib `v4.37.0` API names and linter compliance, and excluded raw manuscripts and auxiliary scripts from Git.

## Main Results

| Paper result | Lean declaration | File |
| --- | --- | --- |
| Theorem 1 (parameter family, all 4 triplets fail, `|b(beta_h)| < |b(beta_c)|`) | `Papers.mpemba_four_state.MpembaFourState.theorem1_main` | [Theorem1.lean](Papers/mpemba_four_state/Theorem1.lean) |
| Remark 2 (non-monotonicity of slow left eigenvector, no strong Mpemba) | `Papers.mpemba_four_state.MpembaFourState.remark2_sign_and_nonmonotone` | [Theorem1.lean](Papers/mpemba_four_state/Theorem1.lean) |
| Theorem 3 (robust four-state witness + diagnostics) | `Papers.mpemba_four_state.MpembaFourState.theorem3_robust`, `theorem3_diagnostics` | [Theorem3.lean](Papers/mpemba_four_state/Theorem3.lean) |
| Proposition 4 (exact rational witness for all `U > 0`) | `Papers.mpemba_four_state.MpembaFourState.proposition4_rational` | [Proposition4.lean](Papers/mpemba_four_state/Proposition4.lean) |
| Lemma 5 (general `N`-level monotone no-Mpemba theorem) | `Papers.mpemba_four_state.MpembaFourState.lemma5_monotone_no_mpemba` | [Mechanism.lean](Papers/mpemba_four_state/Mechanism.lean) |
| Lemma 6 (general `N`-level elimination identity & detailed balance) | `Papers.mpemba_four_state.MpembaFourState.lemma6_elimination_identity`, `lemma6_elimination_detailed_balance` | [Mechanism.lean](Papers/mpemba_four_state/Mechanism.lean) |
