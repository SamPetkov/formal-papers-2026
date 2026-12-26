# Entropy Production under Hidden-State Reduction: Exact Safety and Non-Testability

Lean 4 formalization of the algebraic kernel-pencil resolvent identity underlying hidden-state reduction.

## Source & Attribution

- **Source paper:** Samuil Petkov, *Entropy Production under Hidden-State Reduction: Exact Safety and Non-Testability*, Hexagon `2611.00657v1` (2026), <https://hexagonmath.org/2611.00657v1>.
- **Source license:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Companion repository:** <https://github.com/SamPetkov/hidden-state-reduction/tree/25f8dbec6c7ea256acb002b702a3902ace3d1cb8>.
- **Port status:** Verified on Lean 4 `v4.37.0` (`lake build`, `period_ci.py check-static`, `period_ci.py audit`, `leanchecker`, and standard axioms only).

## Main Results

| Paper result | Lean declaration | File |
| --- | --- | --- |
| Abstract noncommutative kernel-pencil identity | `Papers.hidden_state_reduction.HiddenState.kernel_rigidity_units` | [KernelRigidity.lean](Papers/hidden_state_reduction/KernelRigidity.lean) |
| Nonsingularity of factors from `det(R) != 0` (`eq:H11`) | `Papers.hidden_state_reduction.HiddenState.matrix_factors_nonsingular` | [KernelRigidity.lean](Papers/hidden_state_reduction/KernelRigidity.lean) |
| Concrete finite-matrix resolvent identity (`eq:H12`) | `Papers.hidden_state_reduction.HiddenState.kernel_rigidity_matrix` | [KernelRigidity.lean](Papers/hidden_state_reduction/KernelRigidity.lean) |
| Shifted determinant positivity for 2-hidden-state block | `Papers.hidden_state_reduction.HiddenState.twoHiddenKilledBlock_shifted_det_pos` | [KernelRigidity.lean](Papers/hidden_state_reduction/KernelRigidity.lean) |

## Formalization Notes & Scope

- This formalization covers the algebraic matrix-pencil resolvent identity $R(R + sL)^{-1}R = A(K + sI)^{-1}C$, factor invertibility derived from $\det(R) \neq 0$, and positivity of $\det(K + sI)$ for the two-hidden-state rate block with strictly positive visible exit rates and nonnegative internal rates/shift.
- Nonsingularity of $K + sI$ is an explicit hypothesis in `kernel_rigidity_matrix`. The continuous-time Markov chain representation, Laplace-transform derivation, entropy production inequalities, non-testability family, and separate Python interval certification remain outside this Lean development.
