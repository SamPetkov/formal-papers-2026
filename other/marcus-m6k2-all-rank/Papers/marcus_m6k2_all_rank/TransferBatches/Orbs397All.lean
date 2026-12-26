module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Complete Unconditional Resolution of Marcus's Block-Permanent Conjecture at
Order Six via a Three-Channel Multi-Bend Walled-Brauer Decomposition and Exact Rational LDL^T
Certificates",
Hexagon 2612.01617v1 (2026), https://hexagonmath.org/2612.01617v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/marcus-m6k2-all-rank-lean/tree/a6dce2be715c915219d20857f9a04a78dfa0332c
-/

public import Papers.marcus_m6k2_all_rank.TransferBatches.Orbs397Core
public import Papers.marcus_m6k2_all_rank.TransferBatches.Orbs397_0
public import Papers.marcus_m6k2_all_rank.TransferBatches.Orbs397_1
public import Papers.marcus_m6k2_all_rank.TransferBatches.Orbs397_2
public import Papers.marcus_m6k2_all_rank.TransferBatches.Orbs397_3
public import Papers.marcus_m6k2_all_rank.TransferBatches.Orbs397_4
public import Papers.marcus_m6k2_all_rank.TransferBatches.Orbs397_5
public import Papers.marcus_m6k2_all_rank.TransferBatches.Orbs397_6
public import Papers.marcus_m6k2_all_rank.TransferBatches.Orbs397_7
public import Papers.marcus_m6k2_all_rank.TransferBatches.Orbs397_8


/-!
# Orbs397All
-/
namespace Papers.marcus_m6k2_all_rank

@[expose] public section

/-
  Aggregates all 9 pure-kernel `Orbs397_{0..8}` batches + 8 pivot nodes into the balanced BST
  `pureOrbs397Tree` covering ALL `397` pure `S_6`-conjugation orbits of `M_6`.
-/


namespace Marcus62

private theorem piv397_0_ok : checkOrbRep (0, 2, 12, 18, 14, 20) = true := by decide
private theorem piv397_1_ok : checkOrbRep (1, 0, 3, 16, 5, 16) = true := by decide
private theorem piv397_2_ok : checkOrbRep (1, 2, 18, 10, 10, 18) = true := by decide
private theorem piv397_3_ok : checkOrbRep (1, 7, 18, 7, 20, 19) = true := by decide
private theorem piv397_4_ok : checkOrbRep (1, 15, 9, 10, 15, 20) = true := by decide
private theorem piv397_5_ok : checkOrbRep (6, 6, 15, 18, 20, 17) = true := by decide
private theorem piv397_6_ok : checkOrbRep (6, 11, 15, 20, 8, 20) = true := by decide
private theorem piv397_7_ok : checkOrbRep (6, 15, 13, 20, 8, 17) = true := by decide

/-- Auxiliary def `pureOrbs397Tree`. -/
def pureOrbs397Tree : OrbTree :=
  .node 179 (1, 7, 18, 7, 20, 19)
    (.node 89 (1, 0, 3, 16, 5, 16)
      (.node 44 (0, 2, 12, 18, 14, 20) orbTree0 orbTree1)
      (.node 134 (1, 2, 18, 10, 10, 18) orbTree2 orbTree3))
    (.node 269 (6, 6, 15, 18, 20, 17)
      (.node 224 (1, 15, 9, 10, 15, 20) orbTree4 orbTree5)
      (.node 314 (6, 11, 15, 20, 8, 20) orbTree6
        (.node 359 (6, 15, 13, 20, 8, 17) orbTree7 orbTree8)))

theorem pureOrbs397Tree_allOk : pureOrbs397Tree.allOk = true := by
  simp [pureOrbs397Tree, OrbTree.allOk,
    piv397_0_ok, piv397_1_ok, piv397_2_ok, piv397_3_ok,
    piv397_4_ok, piv397_5_ok, piv397_6_ok, piv397_7_ok,
    orbTree_0_ok, orbTree_1_ok, orbTree_2_ok, orbTree_3_ok,
    orbTree_4_ok, orbTree_5_ok, orbTree_6_ok, orbTree_7_ok, orbTree_8_ok]

theorem pureOrbs397Tree_size : pureOrbs397Tree.size = 397 := by
  simp [pureOrbs397Tree, OrbTree.size,
    orbTree_0_sz, orbTree_1_sz, orbTree_2_sz, orbTree_3_sz,
    orbTree_4_sz, orbTree_5_sz, orbTree_6_sz, orbTree_7_sz, orbTree_8_sz]

end Marcus62

end

end Papers.marcus_m6k2_all_rank
