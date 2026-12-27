module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Counterexamples, Spectral Obstructions, and Deletion Stability
for WOW-284", Hexagon 2611.00564v1 (2026), https://hexagonmath.org/2611.00564v1,
CC BY 4.0.
Adapted from https://github.com/SamPetkov/wow284
(commit 17413ac60ecc).
-/

public import Papers.wow284.Induced38.Basic
public import Papers.wow284.Induced38.CertificateDcertData

/-!
# Exact generated matrix data for Induced38

Exposes the exact integer BFS distance matrix `Dcert` via balanced binary-tree
lookup tables.
-/

namespace Papers.wow284

@[expose] public section

namespace Wow284.Induced38

open Matrix Wow284.FastEval

/-- Exact BFS integer distance matrix certificate. -/
def Dcert : Matrix Vertex Vertex ℤ := ofNatFun DcertTree.get2

/-- Integer shifted distance matrix `qD + pI`. -/
def shiftedCert : Matrix Vertex Vertex ℤ :=
  (3 : ℤ) • Dcert + (17 : ℤ) • (1 : Matrix Vertex Vertex ℤ)

/-- Balanced tree of certified leading principal minors. -/
def leadingPrincipalTree : BTree ℤ :=
  .node 19
  (.node 9
    (.node 4
      (.b4 0 17 280 4103 51931)
      (.node 6 (.b2 4 649880 6708349) (.node 7 (.leaf 64644398) (.b2 7 621989290 6315560108))))
    (.node 14
      (.node 11
        (.b2 9 57916010152 498374071712)
        (.node 12 (.leaf 4192412642182) (.b2 12 30363221184524 291723579255520)))
      (.node 16
        (.b2 14 2474961211275344 20049708930908608)
        (.node 17 (.leaf 160097440232774960) (.b2 17 1047594230145534232 9981220740991798544)))))
  (.node 28
    (.node 23
      (.node 21
        (.b2 19 68006622222154384264 554298079228561470032)
        (.b2 21 4717051234212470910616 41151675665758048367588))
      (.node 25
        (.b2 23 233001239773827000378736 802526134812712344636848)
        (.node 26
          (.leaf 2865577892866438844966752)
          (.b2 26 4588090995026657661354368 14783093051923840802267008))))
    (.node 33
      (.node 30
        (.b2 28 58481121415847593690285568 244490040817288272302477824)
        (.node 31
          (.leaf 677107292442530659398563840)
          (.b2 31 220227846762979185865776640 193648082445156247817732864)))
      (.node 35
        (.b2 33 272140927659248162109174784 710205234407153111554039808)
        (.node 36
          (.leaf 1804993570243155097822191616)
          (.b2 36 3431234882204094556417605632 833745980336435889631068160)))))

/-- Certified sequence of leading principal minors. -/
def leadingPrincipalExpected : Fin 38 → ℤ :=
  fun i => leadingPrincipalTree.get i.val

theorem leadingPrincipalExpected_positive (i : Fin 38) :
    0 < leadingPrincipalExpected i := by
  have hall : ∀ i : Fin 38, 0 < leadingPrincipalExpected i := by
    refine forall_fin_of_allRange
      (fun i => decide (0 < leadingPrincipalTree.get i)) _ ?_ (by decide)
    intro k hk
    exact of_decide_eq_true hk
  exact hall i

end Wow284.Induced38

end

end Papers.wow284
