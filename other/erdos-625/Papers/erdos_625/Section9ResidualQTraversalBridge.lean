module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "A Full-Sequence Quantitative Gap Between the Chromatic and
Cochromatic Numbers of a Random Graph", Hexagon 2611.00562v1 (2026),
https://hexagonmath.org/2611.00562v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/Erdos625-formalization
(commit e9035271c5ccffa3ee351412b0864ed7017e1904).
-/

public import Papers.erdos_625.Section9ResidualQDegreeAssembly
public import Papers.erdos_625.Section9TraversalKernel

/-!
# Section IX: residual `q` as a bipartite traversal kernel

This module composes the proved degree-cap residual-q row/column estimate
with the established generic bipartite-kernel interface.  It is a deterministic
finite kernel-norm bridge only: it neither identifies a conditioned residual
law, encodes cycles as walks, nor proves an attachment estimate.
-/

namespace Papers.erdos_625

@[expose] public section

universe u v

namespace Erdos625

open scoped BigOperators ENNReal

noncomputable section

/-- Under the same finite degree-cap hypotheses as the residual-q norm
theorem, the literal symmetric bipartite kernel has the corresponding uniform
row norm. -/
theorem existsAbsoluteResidualQBipartiteKernelRowBound_of_degreeCaps :
    ∃ κ : ℝ≥0∞, 0 < κ ∧ κ ≠ ∞ ∧
      ∀ {A : Type u} {B : Type v} [Fintype A] [Fintype B]
          [DecidableEq A] [DecidableEq B]
          (M : Finset (A × B)) (U R m : ℕ)
          (row : A → ℕ) (col : B → ℕ),
        0 < m →
        (∑ a, row a) = m →
        (∑ b, col b) = m →
        (∀ a, row a ≤ U) →
        (∀ b, col b ≤ U) →
        R = U / 2 →
        2 ^ U ≤ m ^ 3 →
        ∀ v : A ⊕ B,
          ∑ w, bipartiteCellKernel (residualQ M R row col) v w ≤
            κ * (U : ℝ≥0∞) ^ 3 / (m : ℝ≥0∞) := by
  obtain ⟨κ, hκpos, hκtop, hκ⟩ :=
    existsAbsoluteResidualQRowColumnBound_of_degreeCaps
  refine ⟨κ, hκpos, hκtop, ?_⟩
  intro A B _ _ _ _ M U R m row col hm hrowTotal hcolTotal hrowCap hcolCap
    hR hpow
  obtain ⟨hRow, hColumn⟩ :=
    hκ M U R m row col hm hrowTotal hcolTotal hrowCap hcolCap hR hpow
  exact bipartiteCellKernel_rowSum_le (residualQ M R row col)
    (κ * (U : ℝ≥0∞) ^ 3 / (m : ℝ≥0∞)) hRow hColumn


end

end Erdos625

end

end Papers.erdos_625
