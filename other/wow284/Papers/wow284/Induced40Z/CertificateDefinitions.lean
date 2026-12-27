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

public import Papers.wow284.Induced40Z.Basic
public import Papers.wow284.Induced40Z.CertificateDcertData

/-!
# Exact generated matrix data for Induced40Z

Exposes the exact integer BFS distance matrix `Dcert` via balanced binary-tree
lookup tables.
-/

namespace Papers.wow284

@[expose] public section

namespace Wow284.Induced40Z

open Matrix Wow284.FastEval

/-- Exact BFS integer distance matrix certificate. -/
def Dcert : Matrix Vertex Vertex ℤ := ofNatFun DcertTree.get2

end Wow284.Induced40Z

end

end Papers.wow284
