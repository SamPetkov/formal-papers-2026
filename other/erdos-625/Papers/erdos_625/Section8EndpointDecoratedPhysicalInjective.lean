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

public import Papers.erdos_625.Section8EndpointDecoratedPhysicalFibre
public import Mathlib.Tactic

/-!
# Section VIII: injectivity of the decorated endpoint physical map

The existing map from a block pairing with one literal full-cell stub matching
per selected cell to the physical endpoint fibre must not identify two
different decorated witnesses.  This module proves that injectivity directly.

The proof first recovers the block-level support from the physical full pairs.
After the block pairing is fixed, each local stub matching is recovered from
the physical edges in its selected block cell.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

noncomputable section


/-- Equality of two physical images of local edges forces equality of the local
stub edges, even when the surrounding decorations differ. -/
theorem fourEndpointPhysicalEdgeOfLocalEdge_eq_imp
    (alpha : Nat) (hAlpha : 5 < alpha) (k : ColoringProfile (alpha + 1))
    (L : FourEndpointFullTable)
    (slotIndex : FourEndpointSlotIndexing alpha hAlpha k)
    (P : FourEndpointBlockPairing alpha hAlpha k L)
    (dec₁ dec₂ : ∀ e : ↥P.val.edges,
      FourEndpointSelectedCellStubMatching alpha hAlpha k L P e)
    (e : ↥P.val.edges)
    (p q : RowStub (fun _ : Unit => fourEndpointSize alpha hAlpha e.val.1.1) ×
      ColumnStub (fun _ : Unit => fourEndpointSize alpha hAlpha e.val.2.1))
    (hEq : fourEndpointPhysicalEdgeOfLocalEdge alpha hAlpha k L slotIndex
        ⟨P, dec₁⟩ e p =
      fourEndpointPhysicalEdgeOfLocalEdge alpha hAlpha k L slotIndex
        ⟨P, dec₂⟩ e q) :
    p = q := by
  apply Prod.ext
  · apply Sigma.ext (x := p.1) (y := q.1) rfl
    apply heq_of_eq
    apply Fin.ext
    simpa only [fourEndpointPhysicalEdgeOfLocalEdge] using
      congrArg (fun z => z.1.2.val) hEq
  · apply Sigma.ext (x := p.2) (y := q.2) rfl
    apply heq_of_eq
    apply Fin.ext
    simpa only [fourEndpointPhysicalEdgeOfLocalEdge] using
      congrArg (fun z => z.2.2.val) hEq

/-- The physical endpoint skeleton determines the selected block-level edge
set of a decorated witness. -/
theorem fourEndpointDecoratedPhysicalSkeleton_eq_imp_blockEdges_eq
    (alpha : Nat) (hAlpha : 5 < alpha) (k : ColoringProfile (alpha + 1))
    (L : FourEndpointFullTable)
    (slotIndex : FourEndpointSlotIndexing alpha hAlpha k)
    (D₁ D₂ : FourEndpointDecoratedBlockPairing alpha hAlpha k L)
    (hEq : fourEndpointDecoratedPhysicalSkeleton alpha hAlpha k L slotIndex D₁ =
      fourEndpointDecoratedPhysicalSkeleton alpha hAlpha k L slotIndex D₂) :
    D₁.1.val.edges = D₂.1.val.edges := by
  ext edge
  constructor
  · intro hedge
    let e₁ : ↥D₁.1.val.edges := ⟨edge, hedge⟩
    have hfull₁ :
        (fourEndpointActualBlockOfAtom alpha hAlpha k slotIndex e₁.val.1,
          fourEndpointActualBlockOfAtom alpha hAlpha k slotIndex e₁.val.2) ∈
        fourEndpointFullPairs alpha hAlpha k
          (fourEndpointDecoratedPhysicalSkeleton alpha hAlpha k L slotIndex D₁) :=
      (fourEndpointDecoratedPhysicalSkeleton_fullPairs_iff
        alpha hAlpha k L slotIndex D₁ _ _).2 ⟨e₁, rfl, rfl⟩
    have hfull₂ :
        (fourEndpointActualBlockOfAtom alpha hAlpha k slotIndex e₁.val.1,
          fourEndpointActualBlockOfAtom alpha hAlpha k slotIndex e₁.val.2) ∈
        fourEndpointFullPairs alpha hAlpha k
          (fourEndpointDecoratedPhysicalSkeleton alpha hAlpha k L slotIndex D₂) := by
      simpa only [hEq] using hfull₁
    obtain ⟨e₂, hrow, hcol⟩ :=
      (fourEndpointDecoratedPhysicalSkeleton_fullPairs_iff
        alpha hAlpha k L slotIndex D₂ _ _).1 hfull₂
    have hleft : e₁.val.1 = e₂.val.1 :=
      fourEndpointActualBlockOfAtom_injective alpha hAlpha k slotIndex hrow
    have hright : e₁.val.2 = e₂.val.2 :=
      fourEndpointActualBlockOfAtom_injective alpha hAlpha k slotIndex hcol
    have hedgeEq : edge = e₂.val := Prod.ext hleft hright
    simpa only [hedgeEq] using e₂.property
  · intro hedge
    let e₂ : ↥D₂.1.val.edges := ⟨edge, hedge⟩
    have hfull₂ :
        (fourEndpointActualBlockOfAtom alpha hAlpha k slotIndex e₂.val.1,
          fourEndpointActualBlockOfAtom alpha hAlpha k slotIndex e₂.val.2) ∈
        fourEndpointFullPairs alpha hAlpha k
          (fourEndpointDecoratedPhysicalSkeleton alpha hAlpha k L slotIndex D₂) :=
      (fourEndpointDecoratedPhysicalSkeleton_fullPairs_iff
        alpha hAlpha k L slotIndex D₂ _ _).2 ⟨e₂, rfl, rfl⟩
    have hfull₁ :
        (fourEndpointActualBlockOfAtom alpha hAlpha k slotIndex e₂.val.1,
          fourEndpointActualBlockOfAtom alpha hAlpha k slotIndex e₂.val.2) ∈
        fourEndpointFullPairs alpha hAlpha k
          (fourEndpointDecoratedPhysicalSkeleton alpha hAlpha k L slotIndex D₁) := by
      simpa only [hEq] using hfull₂
    obtain ⟨e₁, hrow, hcol⟩ :=
      (fourEndpointDecoratedPhysicalSkeleton_fullPairs_iff
        alpha hAlpha k L slotIndex D₁ _ _).1 hfull₁
    have hleft : e₂.val.1 = e₁.val.1 :=
      fourEndpointActualBlockOfAtom_injective alpha hAlpha k slotIndex hrow
    have hright : e₂.val.2 = e₁.val.2 :=
      fourEndpointActualBlockOfAtom_injective alpha hAlpha k slotIndex hcol
    have hedgeEq : edge = e₁.val := Prod.ext hleft hright
    simpa only [hedgeEq] using e₁.property

/-- The map from decorated endpoint block pairings to the literal physical
endpoint fibre is injective. -/
theorem fourEndpointDecoratedBlockPairingToPhysicalFibre_injective
    (alpha : Nat) (hAlpha : 5 < alpha) (k : ColoringProfile (alpha + 1))
    (L : FourEndpointFullTable)
    (slotIndex : FourEndpointSlotIndexing alpha hAlpha k) :
    Function.Injective
      (fourEndpointDecoratedBlockPairingToPhysicalFibre
        alpha hAlpha k L slotIndex) := by
  rintro ⟨P₁, dec₁⟩ ⟨P₂, dec₂⟩ hPhysical
  have hSkeleton :
      fourEndpointDecoratedPhysicalSkeleton alpha hAlpha k L slotIndex
          ⟨P₁, dec₁⟩ =
        fourEndpointDecoratedPhysicalSkeleton alpha hAlpha k L slotIndex
          ⟨P₂, dec₂⟩ := by
    exact congrArg (fun S : FourEndpointPhysicalFibre alpha hAlpha k L => S.val.val)
      hPhysical
  have hEdges : P₁.val.edges = P₂.val.edges :=
    fourEndpointDecoratedPhysicalSkeleton_eq_imp_blockEdges_eq
      alpha hAlpha k L slotIndex ⟨P₁, dec₁⟩ ⟨P₂, dec₂⟩ hSkeleton
  have hPskel : P₁.val = P₂.val := UnlabelledTypedSkeleton.ext hEdges
  have hP : P₁ = P₂ := Subtype.ext hPskel
  subst P₂
  have hdec : dec₁ = dec₂ := by
    funext e
    have hImage :
        (dec₁ e).val.edges.image (fun p =>
          fourEndpointPhysicalEdgeOfLocalEdge alpha hAlpha k L slotIndex
            ⟨P₁, dec₁⟩ e p) =
        (dec₂ e).val.edges.image (fun p =>
          fourEndpointPhysicalEdgeOfLocalEdge alpha hAlpha k L slotIndex
            ⟨P₁, dec₂⟩ e p) := by
      rw [← fourEndpointDecoratedPhysicalSkeleton_cellEdges_selected
        alpha hAlpha k L slotIndex ⟨P₁, dec₁⟩ e]
      rw [← fourEndpointDecoratedPhysicalSkeleton_cellEdges_selected
        alpha hAlpha k L slotIndex ⟨P₁, dec₂⟩ e]
      rw [hSkeleton]
    have hLocalEdges : (dec₁ e).val.edges = (dec₂ e).val.edges := by
      ext p
      constructor
      · intro hp
        have hpImage :
            fourEndpointPhysicalEdgeOfLocalEdge alpha hAlpha k L slotIndex
                ⟨P₁, dec₁⟩ e p ∈
              (dec₁ e).val.edges.image (fun q =>
                fourEndpointPhysicalEdgeOfLocalEdge alpha hAlpha k L slotIndex
                  ⟨P₁, dec₁⟩ e q) :=
          Finset.mem_image.mpr ⟨p, hp, rfl⟩
        rw [hImage] at hpImage
        obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hpImage
        have hpq : p = q :=
          fourEndpointPhysicalEdgeOfLocalEdge_eq_imp
            alpha hAlpha k L slotIndex P₁ dec₁ dec₂ e p q hqp.symm
        simpa only [hpq] using hq
      · intro hp
        have hpImage :
            fourEndpointPhysicalEdgeOfLocalEdge alpha hAlpha k L slotIndex
                ⟨P₁, dec₂⟩ e p ∈
              (dec₂ e).val.edges.image (fun q =>
                fourEndpointPhysicalEdgeOfLocalEdge alpha hAlpha k L slotIndex
                  ⟨P₁, dec₂⟩ e q) :=
          Finset.mem_image.mpr ⟨p, hp, rfl⟩
        rw [← hImage] at hpImage
        obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hpImage
        have hpq : p = q :=
          fourEndpointPhysicalEdgeOfLocalEdge_eq_imp
            alpha hAlpha k L slotIndex P₁ dec₂ dec₁ e p q hqp.symm
        simpa only [hpq] using hq
    exact Subtype.ext (UnlabelledTypedSkeleton.ext hLocalEdges)
  subst dec₂
  rfl


end

end Erdos625

end

end Papers.erdos_625
