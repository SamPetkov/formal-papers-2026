module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "An Independent Universal 0-1 Dual Collapse Proof and Unconditional Lean 4
Formalization of the Wide Partition Conjecture and Wide Latin Tableau Colorability for Four
Distinct Part Sizes",
Hexagon 2612.01997v1 (2026), https://hexagonmath.org/2612.01997v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/wide-partition-q4-lean/tree/e7c3c63b73c285a745910ef339e43a94694eda03
-/

public import Papers.wide_partition_q4.CertCore

/-!
# Certificate Batch `Rect32Table`

Pure-kernel `rfl`-verified `q = 4` Hoffman/rectangle certificate batch for Hexagon `2612.01997v1`.
-/

namespace Papers.wide_partition_q4

@[expose] public section

namespace WidePartitionQ4.Cert

/-- Lookup table for the 32 continuous-rectangle branch forms. -/
def rect32Form : Nat → Option Form
  | 0 => some ⟨0,0,0,0,1,2,0,2,2,0,-1,1,1,-1,0,2,0,2,0,0⟩
  | 1 => some ⟨0,0,0,0,1,0,2,0,2,2,-1,1,-1,1,0,0,2,0,2,2⟩
  | 2 => some ⟨0,0,0,0,2,2,2,1,0,0,-1,1,1,-1,2,0,0,0,0,0⟩
  | 3 => some ⟨0,0,0,0,2,2,2,1,0,0,-1,1,1,-1,2,0,0,1,-1,0⟩
  | 4 => some ⟨0,0,0,0,0,0,2,1,2,2,-1,-1,1,1,0,0,2,0,2,2⟩
  | 5 => some ⟨0,0,0,0,0,0,2,1,2,2,-1,-1,1,1,0,0,2,1,1,2⟩
  | 6 => some ⟨0,0,0,0,2,2,2,0,0,1,-1,1,-1,1,2,0,0,0,0,0⟩
  | 7 => some ⟨0,0,0,0,2,2,2,0,0,1,-1,1,-1,1,2,0,0,0,0,1⟩
  | 8 => some ⟨0,0,0,0,2,2,2,0,0,1,-1,1,-1,1,2,0,0,-1,1,1⟩
  | 9 => some ⟨0,0,0,0,0,2,0,2,2,1,-1,-1,1,1,0,2,0,2,0,0⟩
  | 10 => some ⟨0,0,0,0,0,2,0,2,2,1,-1,-1,1,1,0,2,0,2,0,1⟩
  | 11 => some ⟨0,0,0,0,0,2,0,2,2,1,-1,-1,1,1,0,2,0,1,1,1⟩
  | 12 => some ⟨0,0,2,0,1,2,0,2,0,0,0,0,2,-2,1,1,-1,1,-1,-1⟩
  | 13 => some ⟨0,0,2,0,1,2,0,2,0,0,0,0,2,-2,1,1,-1,1,-1,0⟩
  | 14 => some ⟨0,0,2,0,1,2,0,2,0,0,0,0,2,-2,1,1,-1,0,0,0⟩
  | 15 => some ⟨0,0,0,2,1,0,2,0,0,2,0,0,-2,2,1,-1,1,-1,1,1⟩
  | 16 => some ⟨0,0,0,2,1,0,2,0,0,2,0,0,-2,2,1,-1,1,-1,1,2⟩
  | 17 => some ⟨0,0,0,2,1,0,2,0,0,2,0,0,-2,2,1,-1,1,-2,2,2⟩
  | 18 => some ⟨0,0,2,0,1,2,0,2,0,0,0,0,2,-2,1,1,-1,2,-2,-1⟩
  | 19 => some ⟨0,0,2,0,1,2,0,2,0,0,0,0,2,-2,1,1,-1,2,-2,0⟩
  | 20 => some ⟨0,0,0,2,1,0,2,0,0,2,0,0,-2,2,1,-1,1,0,0,1⟩
  | 21 => some ⟨0,0,0,2,1,0,2,0,0,2,0,0,-2,2,1,-1,1,0,0,2⟩
  | 22 => some ⟨0,2,0,0,2,2,0,1,0,0,0,2,0,-2,1,1,-1,1,-1,-1⟩
  | 23 => some ⟨0,2,0,0,2,2,0,1,0,0,0,2,0,-2,1,1,-1,1,-1,0⟩
  | 24 => some ⟨0,2,0,0,2,2,0,1,0,0,0,2,0,-2,1,1,-1,0,0,0⟩
  | 25 => some ⟨0,0,0,2,0,0,0,1,2,2,0,-2,0,2,-1,1,1,1,1,1⟩
  | 26 => some ⟨0,0,0,2,0,0,0,1,2,2,0,-2,0,2,-1,1,1,1,1,2⟩
  | 27 => some ⟨0,0,0,2,0,0,0,1,2,2,0,-2,0,2,-1,1,1,0,2,2⟩
  | 28 => some ⟨0,2,0,0,2,0,2,0,0,1,0,2,-2,0,1,-1,1,-1,1,1⟩
  | 29 => some ⟨0,2,0,0,2,0,2,0,0,1,0,2,-2,0,1,-1,1,0,0,1⟩
  | 30 => some ⟨0,0,2,0,0,0,0,2,2,1,0,-2,2,0,-1,1,1,1,1,1⟩
  | 31 => some ⟨0,0,2,0,0,0,0,2,2,1,0,-2,2,0,-1,1,1,2,0,1⟩
  | _ => none

/-- Metadata `(isSq2, xi, yi, zi)` for each of the 32 continuous-rectangle branches. -/
def rect32Meta : Nat → Option (Bool × Nat × Nat × Nat)
  | 0 => some (true, 2, 1, 3)
  | 1 => some (true, 3, 1, 2)
  | 2 => some (true, 1, 2, 3)
  | 3 => some (true, 1, 2, 3)
  | 4 => some (true, 3, 2, 1)
  | 5 => some (true, 3, 2, 1)
  | 6 => some (true, 1, 3, 2)
  | 7 => some (true, 1, 3, 2)
  | 8 => some (true, 1, 3, 2)
  | 9 => some (true, 2, 3, 1)
  | 10 => some (true, 2, 3, 1)
  | 11 => some (true, 2, 3, 1)
  | 12 => some (false, 2, 1, 3)
  | 13 => some (false, 2, 1, 3)
  | 14 => some (false, 2, 1, 3)
  | 15 => some (false, 3, 1, 2)
  | 16 => some (false, 3, 1, 2)
  | 17 => some (false, 3, 1, 2)
  | 18 => some (false, 2, 1, 3)
  | 19 => some (false, 2, 1, 3)
  | 20 => some (false, 3, 1, 2)
  | 21 => some (false, 3, 1, 2)
  | 22 => some (false, 1, 2, 3)
  | 23 => some (false, 1, 2, 3)
  | 24 => some (false, 1, 2, 3)
  | 25 => some (false, 3, 2, 1)
  | 26 => some (false, 3, 2, 1)
  | 27 => some (false, 3, 2, 1)
  | 28 => some (false, 1, 3, 2)
  | 29 => some (false, 1, 3, 2)
  | 30 => some (false, 2, 3, 1)
  | 31 => some (false, 2, 3, 1)
  | _ => none

end WidePartitionQ4.Cert

end

end Papers.wide_partition_q4
