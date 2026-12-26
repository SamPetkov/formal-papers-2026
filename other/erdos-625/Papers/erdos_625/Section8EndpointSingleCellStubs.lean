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
# One full-cell stub-matching count

This is the literal single-cell factor
`(u)_x (v)_x / x!`; it makes no claim about selecting or pairing profile
blocks.
-/

namespace Papers.erdos_625

@[expose] public section

namespace Erdos625


/-- Abbreviation `SingleCellStubMatching` (single cell stub matching). -/
abbrev SingleCellStubMatching (u v x : Nat) :=
  {S : UnlabelledTypedSkeleton (fun _ : Unit => u) (fun _ : Unit => v) //
    S.typeTable () () = x}

theorem card_singleCellStubMatching_mul_factorial
    (u v x : Nat) :
    Fintype.card (SingleCellStubMatching u v x) * x.factorial =
      u.descFactorial x * v.descFactorial x := by
  let L : Unit → Unit → Nat := fun _ _ => x
  have hPred (S : UnlabelledTypedSkeleton
      (fun _ : Unit => u) (fun _ : Unit => v)) :
      S.typeTable () () = x ↔ S.typeTable = L := by
    constructor
    · intro h
      funext i j
      cases i
      cases j
      exact h
    · intro h
      exact congrFun (congrFun h ()) ()
  have hCard :
      Fintype.card (SingleCellStubMatching u v x) =
        Fintype.card
          {S : UnlabelledTypedSkeleton
              (fun _ : Unit => u) (fun _ : Unit => v) //
            S.typeTable = L} := by
    exact Fintype.card_congr
      (Equiv.subtypeEquiv (Equiv.refl _) hPred)
  rw [hCard]
  simpa [L] using
    (card_unlabelledTypedSkeleton_typeTable_mul_factorials
      L (fun _ : Unit => u) (fun _ : Unit => v))

end Erdos625

end

end Papers.erdos_625
