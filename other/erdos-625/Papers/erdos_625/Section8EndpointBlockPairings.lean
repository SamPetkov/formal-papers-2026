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

public import Papers.erdos_625.Section8EndpointFoundation
public import Mathlib.Tactic

/-!
# Block-pairing factorial identity

This packages the selection and pairing of endpoint blocks only. It does not
choose any stubs inside a selected block pair.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625

open scoped BigOperators


/-- Abbreviation `FourEndpointBlockPairing` (four endpoint block pairing). -/
abbrev FourEndpointBlockPairing (alpha : Nat) (hAlpha : 5 < alpha)
    (k : ColoringProfile (alpha + 1)) (L : FourEndpointFullTable) :=
  {S : UnlabelledTypedSkeleton
      (fun i : Fin 4 => fourEndpointMultiplicity alpha hAlpha k i)
      (fun j : Fin 4 => fourEndpointMultiplicity alpha hAlpha k j) //
    S.typeTable = L.toFun}

theorem card_fourEndpointBlockPairing_mul_cellFactorials
    (alpha : Nat) (hAlpha : 5 < alpha)
    (k : ColoringProfile (alpha + 1)) (L : FourEndpointFullTable) :
    Fintype.card (FourEndpointBlockPairing alpha hAlpha k L) *
        fourEndpointCellFactorialProduct L =
      fourEndpointRowSelectionProduct alpha hAlpha k L *
        fourEndpointColumnSelectionProduct alpha hAlpha k L := by
  simpa [FourEndpointBlockPairing, fourEndpointCellFactorialProduct,
    fourEndpointRowSelectionProduct, fourEndpointColumnSelectionProduct,
    fourEndpointMarginSelectionProduct, fourEndpointRowMargin,
    fourEndpointColumnMargin] using
    (card_unlabelledTypedSkeleton_typeTable_mul_factorials
      L.toFun
      (fun i : Fin 4 => fourEndpointMultiplicity alpha hAlpha k i)
      (fun j : Fin 4 => fourEndpointMultiplicity alpha hAlpha k j))

end Erdos625

end

end Papers.erdos_625
