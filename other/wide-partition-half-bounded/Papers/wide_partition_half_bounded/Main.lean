module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "A Purely Analytic All-q Resolution of the Wide Partition and Latin Tableau Conjectures Under the Half-Bounded Aspect Condition lambda_1 <= 2 lambda_ell",
Hexagon 2612.01620v1 (2026), https://hexagonmath.org/2612.01620v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/wide-partition-all-q-half-bounded-lean/tree/c14a02711b030abaffffe286fa503c0ce4554f2d
-/

public import Papers.wide_partition_half_bounded.HalfBoundedMain
public import Papers.wide_partition_half_bounded.VerifyLatinTableauCompat

/-! Public exports of the WidePartitionHalfBounded library. See README.md for their hypotheses. -/

namespace Papers.wide_partition_half_bounded

@[expose] public section

namespace WidePartitionHalfBounded

open HalfBoundedWPC

theorem half_bounded_isLatin (μ : YoungDiagram)
    (hdom : Dominates μ μ.transpose) (hhalf : IsHalfBounded μ) :
    IsLatin μ :=
  HalfBoundedWPC.half_bounded_isLatin μ hdom hhalf

theorem half_bounded_isWide (μ : YoungDiagram)
    (hdom : Dominates μ μ.transpose) (hhalf : IsHalfBounded μ) :
    IsWide μ :=
  HalfBoundedWPC.half_bounded_isWide μ hdom hhalf

theorem half_bounded_CDSColorable (μ : YoungDiagram)
    (hdom : Dominates μ μ.transpose) (hhalf : IsHalfBounded μ) :
    SimpleGraph.CDSColorable (YoungDiagram.toSimpleGraph μ) :=
  HalfBoundedWPC.half_bounded_CDSColorable μ hdom hhalf

theorem half_bounded_transpose_CDSColorable (μ : YoungDiagram)
    (hdom : Dominates μ.transpose μ) (hhalf : IsHalfBounded μ.transpose) :
    SimpleGraph.CDSColorable (YoungDiagram.toSimpleGraph μ) :=
  HalfBoundedWPC.half_bounded_transpose_CDSColorable μ hdom hhalf

theorem half_bounded_equiv (μ : YoungDiagram) (hhalf : IsHalfBounded μ) :
    (Dominates μ μ.transpose ↔ IsWide μ) ∧ (IsWide μ ↔ IsLatin μ) :=
  HalfBoundedWPC.half_bounded_equiv μ hhalf

theorem sharpnessDiagram_self_conjugate (k : ℕ) :
    (sharpnessDiagram k).transpose = sharpnessDiagram k :=
  HalfBoundedWPC.sharpnessDiagram_self_conjugate k

theorem sharpness_factor_of_2 (k : ℕ) (hk : 1 ≤ k) :
    (sharpnessDiagram k).rowLen 0 = 2 * k + 1 ∧
    (sharpnessDiagram k).colLen 0 = 2 * k + 1 ∧
    (sharpnessDiagram k).rowLen ((sharpnessDiagram k).colLen 0 - 1) = k ∧
    (sharpnessDiagram k).transpose = sharpnessDiagram k ∧
    Dominates (sharpnessDiagram k) (sharpnessDiagram k).transpose ∧
    ¬ IsSuffixWide (sharpnessDiagram k) ∧
    ¬ IsWide (sharpnessDiagram k) ∧
    ¬ IsLatin (sharpnessDiagram k) :=
  HalfBoundedWPC.sharpness_factor_of_2 k hk

theorem wideness_quadratic_closed_form_equiv (μ : YoungDiagram) :
    (IsWide μ ↔ IsSuffixWide μ) ∧
    (IsSuffixWide μ ↔ IsContinuousRectWide μ) ∧
    (IsContinuousRectWide μ ↔ IsQuadraticClosedFormWide μ) :=
  HalfBoundedWPC.wideness_quadratic_closed_form_equiv μ

theorem witness_q6_beyond_vlach :
    distinctRowLengths shape_q6_beyond_vlach = 6 ∧
    IsHalfBounded shape_q6_beyond_vlach ∧
    Dominates shape_q6_beyond_vlach shape_q6_beyond_vlach.transpose ∧
    IsLatin shape_q6_beyond_vlach ∧
    SimpleGraph.CDSColorable (YoungDiagram.toSimpleGraph shape_q6_beyond_vlach) :=
  HalfBoundedWPC.witness_q6_beyond_vlach

theorem witness_q7_beyond_vlach :
    distinctRowLengths shape_q7_beyond_vlach = 7 ∧
    IsHalfBounded shape_q7_beyond_vlach ∧
    Dominates shape_q7_beyond_vlach shape_q7_beyond_vlach.transpose ∧
    IsLatin shape_q7_beyond_vlach ∧
    SimpleGraph.CDSColorable (YoungDiagram.toSimpleGraph shape_q7_beyond_vlach) :=
  HalfBoundedWPC.witness_q7_beyond_vlach

end WidePartitionHalfBounded

end Papers.wide_partition_half_bounded
