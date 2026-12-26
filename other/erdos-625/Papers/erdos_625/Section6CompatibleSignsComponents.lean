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

public import Papers.erdos_625.Section9CycleSpaceCardinality
public import Mathlib.Tactic

/-!
# Compatible Boolean signs and connected components

This file isolates the exact finite component-sign count used in the signed
overlap argument.  It contains no probability or asymptotic assertion.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open SimpleGraph

noncomputable section

/-- Boolean vertex signs that agree across every graph edge. -/
@[nolint unusedArguments]
def CompatibleBoolSignAssignments
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :=
  {sigma : V -> Bool //
    forall u v : V, G.Adj u v -> sigma u = sigma v}

/-- A compatible Boolean sign assignment is exactly one Boolean choice per
connected component, including isolated vertices. -/
noncomputable def compatibleBoolSignAssignmentsEquivComponents
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    CompatibleBoolSignAssignments G ≃
      (G.ConnectedComponent -> Bool) := by
  let toFun : CompatibleBoolSignAssignments G → G.ConnectedComponent → Bool := fun sigma =>
    SimpleGraph.ConnectedComponent.lift sigma.val (by
      intro u v p hp
      induction p with
      | nil => rfl
      | cons hadj p ih =>
          have hpt : p.IsPath := by simpa using hp.tail
          exact (sigma.property _ _ hadj).trans (ih hpt))
  let invFun : (G.ConnectedComponent → Bool) → CompatibleBoolSignAssignments G := fun f =>
    ⟨fun v => f (G.connectedComponentMk v), by
      intro u v huv
      exact congrArg f
        (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj huv)⟩
  refine ⟨toFun, invFun, ?_, ?_⟩
  · intro sigma
    apply Subtype.ext
    funext v
    rfl
  · intro f
    funext c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ v => rfl

/-- Hence the number of compatible Boolean sign assignments is
`2 ^ c(G)`. -/
theorem natCard_compatibleBoolSignAssignments_eq_two_pow_components
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Nat.card (CompatibleBoolSignAssignments G) =
      2 ^ Fintype.card G.ConnectedComponent := by
  rw [Nat.card_congr (compatibleBoolSignAssignmentsEquivComponents G), Nat.card_fun,
    Nat.card_eq_fintype_card]
  norm_num [Nat.card_eq_fintype_card]


end

end Erdos625

end

end Papers.erdos_625
