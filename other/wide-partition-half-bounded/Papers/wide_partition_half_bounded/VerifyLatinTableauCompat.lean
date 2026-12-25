module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "A Purely Analytic All-q Resolution of the Wide Partition and Latin Tableau
Conjectures Under the Half-Bounded Aspect Condition lambda_1 <= 2 lambda_ell",
Hexagon 2612.01620v1 (2026), https://hexagonmath.org/2612.01620v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/wide-partition-all-q-half-bounded-lean/tree/c14a02711b030abaffffe286fa503c0ce4554f2d
Contains Apache-2.0 compatibility definitions adapted from google-deepmind/formal-conjectures.
-/

public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Set.Card
public import Papers.wide_partition_half_bounded.HalfBoundedMain

/-!
# Module 3: Verbatim Compatibility Witness Against `FormalConjectures/Paper/LatinTableau.lean`

Reproduces verbatim the four Apache-2.0 definitions from `google-deepmind/formal-conjectures`
(`FormalConjecturesForMathlib/Combinatorics/YoungDiagram.lean` and
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring.lean`, Copyright The Formal
Conjectures Authors, Apache-2.0) in the `FormalConjecturesMirror` namespace so that this
Palomar package remains self-contained on `leanprover/lean4:v4.36.0` without pulling an
incompatible Lean 4.27 dependency, and proves directly:

1. `FormalConjecturesMirror.YoungDiagram.toSimpleGraph μ =
HalfBoundedWPC.YoungDiagram.toSimpleGraph μ` (`rfl`)
2. `FormalConjecturesMirror.SimpleGraph.indepNumK G k = HalfBoundedWPC.SimpleGraph.indepNumK G k`
(`rfl`)
3. `HalfBoundedWPC.SimpleGraph.CDSColorable G ↔ FormalConjecturesMirror.SimpleGraph.CDSColorable (G
:= G)`
   (bridging `∑ i ∈ Finset.range k` and `∑ i < k` via `Nat.Iio_eq_range`)
4. `LatinTableauConjecture_half_bounded`: Exact verbatim resolution of
   `FormalConjectures/Paper/LatinTableau.lean`'s goal `μ.toSimpleGraph.CDSColorable` for EVERY
   Young diagram `μ` (arbitrary number `q ≥ 1` of distinct part sizes) with `μ ▷eq μ'` and
   `μ₁ ≤ 2 *
       μ_ℓ` (and symmetrically for `μ.transpose` in
           `LatinTableauConjecture_half_bounded_transpose`).
5. Concrete verbatim `q = 6` and `q = 7` witnesses (`LatinTableau_q6_beyond_vlach`,
   `LatinTableau_q7_beyond_vlach`) strictly beyond Wu–Peng's Dec 5, 2026 `q ≤ 5` / Vlach barrier
   (`doi:10.5281/zenodo.24833809`).
-/

namespace Papers.wide_partition_half_bounded

@[expose] public section

namespace FormalConjecturesMirror

/-- Verbatim Apache-2.0 copy of `YoungDiagram.Cell` from `FormalConjecturesForMathlib`. -/
def YoungDiagram.Cell (μ : YoungDiagram) : Type := μ.cells

instance (μ : YoungDiagram) : Fintype (YoungDiagram.Cell μ) :=
  inferInstanceAs (Fintype μ.cells)

instance (μ : YoungDiagram) : DecidableEq (YoungDiagram.Cell μ) :=
  inferInstanceAs (DecidableEq μ.cells)

/-- Verbatim Apache-2.0 copy of `YoungDiagram.toSimpleGraph` from `FormalConjecturesForMathlib`. -/
def YoungDiagram.toSimpleGraph (μ : YoungDiagram) : SimpleGraph (YoungDiagram.Cell μ) :=
  .fromRel fun a b => a.val.fst = b.val.fst ∨ a.val.snd = b.val.snd

/-- Verbatim Apache-2.0 copy of `SimpleGraph.indepNumK` from `FormalConjecturesForMathlib`. -/
noncomputable def SimpleGraph.indepNumK {V : Type*} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sSup {n | ∃ f : Fin k → Set V, (∀ i, G.IsIndepSet (f i)) ∧ (⋃ i, f i).ncard = n}

/-- Verbatim Apache-2.0 copy of `SimpleGraph.CDSColorable` from `FormalConjecturesForMathlib`. -/
def SimpleGraph.CDSColorable {α : Type*} {G : SimpleGraph α} : Prop :=
  ∃ (C : G.Coloring Nat), ∀ k : Nat,
    ∑ i < k, (C.colorClass i).ncard = SimpleGraph.indepNumK G k

end FormalConjecturesMirror

namespace FormalConjecturesCompat

theorem toSimpleGraph_defeq (μ : YoungDiagram) :
    FormalConjecturesMirror.YoungDiagram.toSimpleGraph μ =
      HalfBoundedWPC.YoungDiagram.toSimpleGraph μ := rfl

theorem indepNumK_defeq {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    FormalConjecturesMirror.SimpleGraph.indepNumK G k =
      HalfBoundedWPC.SimpleGraph.indepNumK G k := rfl

theorem CDSColorable_iff {α : Type*} (G : SimpleGraph α) :
    HalfBoundedWPC.SimpleGraph.CDSColorable G ↔
      FormalConjecturesMirror.SimpleGraph.CDSColorable (G := G) := by
  unfold HalfBoundedWPC.SimpleGraph.CDSColorable FormalConjecturesMirror.SimpleGraph.CDSColorable
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, fun k => ?_⟩
    rw [Nat.Iio_eq_range]
    exact hC k
  · rintro ⟨C, hC⟩
    refine ⟨C, fun k => ?_⟩
    have h := hC k
    rwa [Nat.Iio_eq_range] at h

/-- **Exact Verbatim Resolution of `FormalConjectures/Paper/LatinTableau.lean` for ALL `q ≥ 1`
Half-Bounded Dominant Young Diagrams (`μ ▷eq μ'` and `μ₁ ≤ 2 * μ_ℓ`):**
Inhabits the exact verbatim goal `CDSColorable` on `μ.toSimpleGraph` from `LatinTableau.lean`. -/
theorem LatinTableauConjecture_half_bounded (μ : YoungDiagram)
    (hdom : HalfBoundedWPC.Dominates μ μ.transpose)
    (hhalf : HalfBoundedWPC.IsHalfBounded μ) :
    FormalConjecturesMirror.SimpleGraph.CDSColorable
      (G := FormalConjecturesMirror.YoungDiagram.toSimpleGraph μ) :=
  (CDSColorable_iff _).mp (HalfBoundedWPC.half_bounded_CDSColorable μ hdom hhalf)

/-- **Exact Verbatim Resolution (Transpose / Column Form):**
If `μ.transpose` satisfies `μ' ▷eq μ` and `μ'₁ ≤ 2 * μ'_m`, then `μ.toSimpleGraph` is
CDS-colorable. -/
theorem LatinTableauConjecture_half_bounded_transpose (μ : YoungDiagram)
    (hdom : HalfBoundedWPC.Dominates μ.transpose μ)
    (hhalf : HalfBoundedWPC.IsHalfBounded μ.transpose) :
    FormalConjecturesMirror.SimpleGraph.CDSColorable
      (G := FormalConjecturesMirror.YoungDiagram.toSimpleGraph μ) :=
  (CDSColorable_iff _).mp (HalfBoundedWPC.half_bounded_transpose_CDSColorable μ hdom hhalf)

/-- **Concrete Verbatim `q = 6` Witness Strictly Beyond Wu–Peng (`q ≤ 5`) / Vlach Barrier:**
`(10, 9, 8, 7, 6, 5, 5)` satisfies `distinctRowLengths = 6` and `CDSColorable`. -/
theorem LatinTableau_q6_beyond_vlach :
    HalfBoundedWPC.distinctRowLengths HalfBoundedWPC.shapeQ6BeyondVlach = 6 ∧
    FormalConjecturesMirror.SimpleGraph.CDSColorable
      (G := FormalConjecturesMirror.YoungDiagram.toSimpleGraph
          HalfBoundedWPC.shapeQ6BeyondVlach) :=
  ⟨HalfBoundedWPC.witness_q6_beyond_vlach.1,
    (CDSColorable_iff _).mp HalfBoundedWPC.witness_q6_beyond_vlach.2.2.2.2⟩

/-- **Concrete Verbatim `q = 7` Witness Strictly Beyond Wu–Peng (`q ≤ 5`) / Vlach Barrier:**
`(12, 11, 10, 9, 8, 7, 6, 6, 6)` satisfies `distinctRowLengths = 7` and `CDSColorable`. -/
theorem LatinTableau_q7_beyond_vlach :
    HalfBoundedWPC.distinctRowLengths HalfBoundedWPC.shapeQ7BeyondVlach = 7 ∧
    FormalConjecturesMirror.SimpleGraph.CDSColorable
      (G := FormalConjecturesMirror.YoungDiagram.toSimpleGraph
          HalfBoundedWPC.shapeQ7BeyondVlach) :=
  ⟨HalfBoundedWPC.witness_q7_beyond_vlach.1,
    (CDSColorable_iff _).mp HalfBoundedWPC.witness_q7_beyond_vlach.2.2.2.2⟩

end FormalConjecturesCompat

end

end Papers.wide_partition_half_bounded
