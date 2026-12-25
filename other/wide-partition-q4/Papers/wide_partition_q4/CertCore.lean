module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "An Independent Universal 0-1 Dual Collapse Proof and Unconditional Lean 4 Formalization of the Wide Partition Conjecture and Wide Latin Tableau Colorability for Four Distinct Part Sizes",
Hexagon 2612.01997v1 (2026), https://hexagonmath.org/2612.01997v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/wide-partition-q4-lean/tree/e7c3c63b73c285a745910ef339e43a94694eda03
-/

/-!
# Module 5A: Pure-Kernel Certificate Core (`CertCore.lean` — Zero Mathlib Imports)

Defines all computable data structures, exact `q = 4` Gale/Hoffman bound generators,
and pure-kernel scaled-integer verifiers (`checkAtoms`, `checkBranch`, `checkRect32`)
using ONLY Lean 4 core (`Init`), so that all parallel certificate batch files compile
without importing Mathlib.
-/

namespace Papers.wide_partition_q4

@[expose] public section

namespace WidePartitionQ4.Cert

/-- 4-bit subset mask on `{0, 1, 2, 3}` as a 16-constructor enum for O(1) kernel dispatch. -/
inductive M4
  | m0 | m1 | m2 | m3 | m4 | m5 | m6 | m7
  | m8 | m9 | m10 | m11 | m12 | m13 | m14 | m15
  deriving DecidableEq, Repr

open M4

def M4.fromNat : Nat → M4
  | 0 => m0 | 1 => m1 | 2 => m2 | 3 => m3
  | 4 => m4 | 5 => m5 | 6 => m6 | 7 => m7
  | 8 => m8 | 9 => m9 | 10 => m10 | 11 => m11
  | 12 => m12 | 13 => m13 | 14 => m14 | _ => m15

def b0 : M4 → Bool | m1|m3|m5|m7|m9|m11|m13|m15 => true | _ => false
def b1 : M4 → Bool | m2|m3|m6|m7|m10|m11|m14|m15 => true | _ => false
def b2 : M4 → Bool | m4|m5|m6|m7|m12|m13|m14|m15 => true | _ => false
def b3 : M4 → Bool | m8|m9|m10|m11|m12|m13|m14|m15 => true | _ => false

def n0 : M4 → Nat | m1|m3|m5|m7|m9|m11|m13|m15 => 1 | _ => 0
def n1 : M4 → Nat | m2|m3|m6|m7|m10|m11|m14|m15 => 1 | _ => 0
def n2 : M4 → Nat | m4|m5|m6|m7|m12|m13|m14|m15 => 1 | _ => 0
def n3 : M4 → Nat | m8|m9|m10|m11|m12|m13|m14|m15 => 1 | _ => 0

def sub4 (a b : M4) : Bool :=
  (!b0 a || b0 b) && (!b1 a || b1 b) && (!b2 a || b2 b) && (!b3 a || b3 b)

def lay1 (a : M4) : Bool := !b0 a
def lay2 (a : M4) : Bool := !b0 a && !b1 a
def lay3 (a : M4) : Bool := !b0 a && !b1 a && !b2 a

def rectSub (a b r0 r1 r2 r3 : M4) : Bool :=
  (!b0 a || sub4 b r0) && (!b1 a || sub4 b r1) &&
  (!b2 a || sub4 b r2) && (!b3 a || sub4 b r3)

def addMu (mu : Int) (ba bb : Bool) (acc : Int) : Int :=
  if ba then (if bb then acc + mu else acc) else (if bb then acc else acc - mu)

/-- Canonical `q = 4` quadratic-minus-linear form:
`∑_{0 ≤ u ≤ v ≤ 3} w_{uv} d_u d_v - ∑_{0 ≤ t ≤ u ≤ 3} c_{tu} m_t d_u`. -/
structure Form where
  (w00 w01 w02 w03 w11 w12 w13 w22 w23 w33 : Int)
  (c00 c01 c02 c03 c11 c12 c13 c22 c23 c33 : Int)
  deriving DecidableEq, Repr

def Form.zero : Form := ⟨0,0,0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0,0,0⟩

def Form.add (x y : Form) : Form :=
  ⟨x.w00 + y.w00, x.w01 + y.w01, x.w02 + y.w02, x.w03 + y.w03,
   x.w11 + y.w11, x.w12 + y.w12, x.w13 + y.w13,
   x.w22 + y.w22, x.w23 + y.w23, x.w33 + y.w33,
   x.c00 + y.c00, x.c01 + y.c01, x.c02 + y.c02, x.c03 + y.c03,
   x.c11 + y.c11, x.c12 + y.c12, x.c13 + y.c13,
   x.c22 + y.c22, x.c23 + y.c23, x.c33 + y.c33⟩

def Form.sub (x y : Form) : Form :=
  ⟨x.w00 - y.w00, x.w01 - y.w01, x.w02 - y.w02, x.w03 - y.w03,
   x.w11 - y.w11, x.w12 - y.w12, x.w13 - y.w13,
   x.w22 - y.w22, x.w23 - y.w23, x.w33 - y.w33,
   x.c00 - y.c00, x.c01 - y.c01, x.c02 - y.c02, x.c03 - y.c03,
   x.c11 - y.c11, x.c12 - y.c12, x.c13 - y.c13,
   x.c22 - y.c22, x.c23 - y.c23, x.c33 - y.c33⟩

def Form.scale (k : Int) (x : Form) : Form :=
  ⟨k * x.w00, k * x.w01, k * x.w02, k * x.w03,
   k * x.w11, k * x.w12, k * x.w13,
   k * x.w22, k * x.w23, k * x.w33,
   k * x.c00, k * x.c01, k * x.c02, k * x.c03,
   k * x.c11, k * x.c12, k * x.c13,
   k * x.c22, k * x.c23, k * x.c33⟩

/-! ### Exact Computation of All 256 Gale Cuts, Below-Layer Bounds, `hiMin`, `nloMin` -/

/-- `rForm u` (`u ∈ {0, 1, 2}` for blocks `{1, 2, 3}`): evaluates to `+rVal d m u`. -/
def rForm : Nat → Form
  | 0 => { Form.zero with c11 := -1 }
  | 1 => { Form.zero with c12 := -1, c22 := -1 }
  | _ => { Form.zero with c13 := -1, c23 := -1, c33 := -1 }

def TForm : Form := Form.add (Form.add (rForm 0) (rForm 1)) (rForm 2)

/-- `dProdForm u v` (`u, v ∈ {0, 1, 2}` for blocks `{1, 2, 3}`): evaluates to `d_{u+1} * d_{v+1}`. -/
def dProdForm : Nat → Nat → Form
  | 0, 0 => { Form.zero with w11 := 1 }
  | 0, 1 => { Form.zero with w12 := 1 }
  | 1, 0 => { Form.zero with w12 := 1 }
  | 0, 2 => { Form.zero with w13 := 1 }
  | 2, 0 => { Form.zero with w13 := 1 }
  | 1, 1 => { Form.zero with w22 := 1 }
  | 1, 2 => { Form.zero with w23 := 1 }
  | 2, 1 => { Form.zero with w23 := 1 }
  | _, _ => { Form.zero with w33 := 1 }

/-- `galeForm am bm` (`am, bm : M4`): evaluates identically to `galeRHS d m A B`! -/
def galeForm (am bm : M4) : Form :=
  let a0 := n0 am; let a1 := n1 am; let a2 := n2 am; let a3 := n3 am
  let b0v := n0 bm; let b1v := n1 bm; let b2v := n2 bm; let b3v := n3 bm
  { w00 := (a0 * b0v : Nat)
    w01 := (a0 * b1v + a1 * b0v : Nat)
    w02 := (a0 * b2v + a2 * b0v : Nat)
    w03 := (a0 * b3v + a3 * b0v : Nat)
    w11 := (a1 * b1v : Nat)
    w12 := (a1 * b2v + a2 * b1v : Nat)
    w13 := (a1 * b3v + a3 * b1v : Nat)
    w22 := (a2 * b2v : Nat)
    w23 := (a2 * b3v + a3 * b2v : Nat)
    w33 := (a3 * b3v : Nat)
    c00 := (a0 : Int) + (b0v : Int) - 1
    c01 := (a1 : Int) + (b1v : Int) - 1
    c02 := (a2 : Int) + (b2v : Int) - 1
    c03 := (a3 : Int) + (b3v : Int) - 1
    c11 := 0, c12 := 0, c13 := 0, c22 := 0, c23 := 0, c33 := 0 }

def allM4 : List M4 := [m0,m1,m2,m3,m4,m5,m6,m7,m8,m9,m10,m11,m12,m13,m14,m15]

/-- Restriction of `am : M4` to `{1, 2, 3}` as a list of indices in `{0, 1, 2}`. -/
def restr3 (am : M4) : List Nat :=
  (if b1 am then [0] else []) ++ (if b2 am then [1] else []) ++ (if b3 am then [2] else [])

def compl1 (s : List Nat) : Nat :=
  if !(0 ∈ s) then 0 else if !(1 ∈ s) then 1 else 2

def sumRForm : List Nat → Form
  | [] => Form.zero
  | u :: rest => Form.add (rForm u) (sumRForm rest)

/-- Exact list of all 112 constant `X₁` Gale cuts (`|A'| ∈ {0, 3}` or `|B'| ∈ {0, 3}`). -/
def constCuts : List Form :=
  allM4.flatMap fun am =>
    allM4.flatMap fun bm =>
      let ap := restr3 am
      let bp := restr3 bm
      let g := galeForm am bm
      if ap.length == 0 || bp.length == 0 then [g]
      else if ap.length == 3 then [Form.sub g (sumRForm bp)]
      else if bp.length == 3 then [Form.sub g (sumRForm ap)]
      else []

/-- Exact list of all raw upper-bound forms on `S₂(u, v)` (`u, v ∈ {0, 1, 2}`),
including `D_{uv}`, below-layer bounds, and `ab11`/`ab22` Gale cuts. -/
def belowHi (u v : Nat) : List Form :=
  match u, v with
  | 0, 1 => [{ Form.zero with c12 := -1 }]  -- m_2 d_3
  | 1, 0 => [{ Form.zero with c12 := -1 }]
  | 0, 2 => [{ Form.zero with c13 := -1 }]  -- m_2 d_4
  | 2, 0 => [{ Form.zero with c13 := -1 }]
  | _, _ => []

def belowNlo (u v : Nat) : List Form :=
  match u, v with
  | 1, 1 => [{ Form.zero with c22 := 1, c23 := -1 }]                  -- -(m_3 (d_3 - d_4))
  | 2, 2 => [{ Form.zero with c33 := 1 },                             -- -(m_4 d_4)
             { Form.zero with c33 := 1, c23 := 1, c22 := -1 }]        -- -(m_4 d_4 + m_3 (d_4 - d_3))
  | _, _ => []

def galeHi (u v : Nat) : List Form :=
  allM4.flatMap fun am =>
    allM4.flatMap fun bm =>
      let ap := restr3 am
      let bp := restr3 bm
      let g := galeForm am bm
      if ap == [u] && bp == [v] then [g]
      else if ap.length == 2 && bp.length == 2 && compl1 ap == u && compl1 bp == v then
        [Form.add (Form.add (Form.sub g TForm) (rForm u)) (rForm v)]
      else []

def galeNlo (u v : Nat) : List Form :=
  allM4.flatMap fun am =>
    allM4.flatMap fun bm =>
      let ap := restr3 am
      let bp := restr3 bm
      let g := galeForm am bm
      if ap == [u] && bp.length == 2 && compl1 bp == v then [Form.sub g (rForm u)]
      else if ap.length == 2 && bp == [v] && compl1 ap == u then [Form.sub g (rForm v)]
      else []

def rawHiAll (u v : Nat) : List Form :=
  [dProdForm u v] ++ belowHi u v ++ galeHi u v

def rawNloAll (u v : Nat) : List Form :=
  [Form.zero] ++ belowNlo u v ++ galeNlo u v

/-- Deduplicate a list preserving first occurrence. -/
def dedupForms : List Form → List Form
  | [] => []
  | x :: rest =>
    let r := dedupForms rest
    if x ∈ r then r else x :: r

def dedupKeepOrder (xs : List Form) : List Form :=
  let rec go (seen acc : List Form) : List Form → List Form
    | [] => acc.reverse
    | x :: rest => if x ∈ seen then go seen acc rest else go (x :: seen) (x :: acc) rest
  go [] [] xs

/-- Reduced active upper bounds `hiMin u v` (drops off-diagonal `ab11`/`ab22` bounds). -/
def hiMin (u v : Nat) : List Form :=
  if u == v then dedupKeepOrder (rawHiAll u v)
  else dedupKeepOrder ([dProdForm u v] ++ belowHi u v)

/-- Deduplicated active negated lower bounds `nloMin u v`. -/
def nloMin (u v : Nat) : List Form :=
  dedupKeepOrder (rawNloAll u v)

/-- All 48 off-diagonal `ab11`/`ab22` reduction differences `b - D_{uv}` (`u ≠ v`). -/
def offDiagDiffs : List Form :=
  ([0, 1, 2] : List Nat).flatMap fun u =>
    ([0, 1, 2] : List Nat).flatMap fun v =>
      if u == v then []
      else (galeHi u v).map fun b => Form.sub b (dProdForm u v)

/-! ### Exact Cartesian Branch Generators for All 24 Symmetric Hoffman Families -/

def cart2 (l1 l2 : List Form) (extra : Form) : List Form :=
  l1.flatMap fun a => l2.map fun b => Form.add (Form.add a b) extra

def cart3 (l1 l2 l3 : List Form) (extra : Form) : List Form :=
  l1.flatMap fun a => l2.flatMap fun b => l3.map fun c =>
    Form.add (Form.add (Form.add a b) c) extra

def cart4 (l1 l2 l3 l4 : List Form) (m2 m3 : Int) (extra : Form) : List Form :=
  l1.flatMap fun a => l2.flatMap fun b => l3.flatMap fun c => l4.map fun d =>
    Form.add (Form.add (Form.add (Form.add a (Form.scale m2 b)) (Form.scale m3 c)) d) extra

/-- Exact raw Cartesian branches for each of the 24 symmetric Hoffman families (indexed `0..23`):
  0..5:   box_00, box_01, box_02, box_11, box_12, box_22
  6..11:  rowU_0, rowL_0, rowU_1, rowL_1, rowU_2, rowL_2
  12..17: sq2_0, sq1_0, sq2_1, sq1_1, sq2_2, sq1_2
  18..23: off_0_1, off_1_0, off_0_2, off_2_0, off_1_2, off_2_1 -/
def famBranches : Nat → List Form
  | 0  => cart2 (hiMin 0 0) (nloMin 0 0) Form.zero
  | 1  => cart2 (hiMin 0 1) (nloMin 0 1) Form.zero
  | 2  => cart2 (hiMin 0 2) (nloMin 0 2) Form.zero
  | 3  => cart2 (hiMin 1 1) (nloMin 1 1) Form.zero
  | 4  => cart2 (hiMin 1 2) (nloMin 1 2) Form.zero
  | 5  => cart2 (hiMin 2 2) (nloMin 2 2) Form.zero
  | 6  => cart3 (hiMin 0 0) (hiMin 0 1) (hiMin 0 2) (Form.scale (-1) (rForm 0))
  | 7  => cart3 (nloMin 0 0) (nloMin 0 1) (nloMin 0 2) (rForm 0)
  | 8  => cart3 (hiMin 1 0) (hiMin 1 1) (hiMin 1 2) (Form.scale (-1) (rForm 1))
  | 9  => cart3 (nloMin 1 0) (nloMin 1 1) (nloMin 1 2) (rForm 1)
  | 10 => cart3 (hiMin 2 0) (hiMin 2 1) (hiMin 2 2) (Form.scale (-1) (rForm 2))
  | 11 => cart3 (nloMin 2 0) (nloMin 2 1) (nloMin 2 2) (rForm 2)
  | 12 => cart4 (hiMin 1 1) (hiMin 1 2) (hiMin 2 2) (nloMin 0 0) 2 1
            (Form.add (Form.sub (Form.sub Form.zero (rForm 1)) (rForm 2)) (rForm 0))
  | 13 => cart4 (hiMin 0 0) (nloMin 1 1) (nloMin 1 2) (nloMin 2 2) 1 2
            (Form.add (Form.add (Form.scale (-1) (rForm 0)) (rForm 1)) (rForm 2))
  | 14 => cart4 (hiMin 0 0) (hiMin 0 2) (hiMin 2 2) (nloMin 1 1) 2 1
            (Form.add (Form.sub (Form.sub Form.zero (rForm 0)) (rForm 2)) (rForm 1))
  | 15 => cart4 (hiMin 1 1) (nloMin 0 0) (nloMin 0 2) (nloMin 2 2) 1 2
            (Form.add (Form.add (Form.scale (-1) (rForm 1)) (rForm 0)) (rForm 2))
  | 16 => cart4 (hiMin 0 0) (hiMin 0 1) (hiMin 1 1) (nloMin 2 2) 2 1
            (Form.add (Form.sub (Form.sub Form.zero (rForm 0)) (rForm 1)) (rForm 2))
  | 17 => cart4 (hiMin 2 2) (nloMin 0 0) (nloMin 0 1) (nloMin 1 1) 1 2
            (Form.add (Form.add (Form.scale (-1) (rForm 2)) (rForm 0)) (rForm 1))
  | 18 => cart4 (hiMin 0 0) (hiMin 0 2) (nloMin 1 1) (nloMin 1 2) 1 1 (Form.sub (rForm 1) (rForm 0))
  | 19 => cart4 (hiMin 1 1) (hiMin 1 2) (nloMin 0 0) (nloMin 0 2) 1 1 (Form.sub (rForm 0) (rForm 1))
  | 20 => cart4 (hiMin 0 0) (hiMin 0 1) (nloMin 2 2) (nloMin 2 1) 1 1 (Form.sub (rForm 2) (rForm 0))
  | 21 => cart4 (hiMin 2 2) (hiMin 2 1) (nloMin 0 0) (nloMin 0 1) 1 1 (Form.sub (rForm 0) (rForm 2))
  | 22 => cart4 (hiMin 1 1) (hiMin 1 0) (nloMin 2 2) (nloMin 2 0) 1 1 (Form.sub (rForm 2) (rForm 1))
  | _  => cart4 (hiMin 2 2) (hiMin 2 0) (nloMin 1 1) (nloMin 1 0) 1 1 (Form.sub (rForm 1) (rForm 2))

/-! ### Kernel-Verified Structural Properties of `rawHiAll`, `rawNloAll`, `hiMin`, `nloMin` -/

def subsetForms (xs ys : List Form) : Bool := xs.all fun x => decide (x ∈ ys)

theorem rawHiAll_sym_ok :
    ([0,1,2] : List Nat).all (fun u => ([0,1,2] : List Nat).all (fun v =>
      subsetForms (rawHiAll u v) (rawHiAll v u))) = true := by rfl

theorem rawNloAll_sym_ok :
    ([0,1,2] : List Nat).all (fun u => ([0,1,2] : List Nat).all (fun v =>
      subsetForms (rawNloAll u v) (rawNloAll v u))) = true := by rfl

theorem nloAll_subset_nloMin_ok :
    ([0,1,2] : List Nat).all (fun u => ([0,1,2] : List Nat).all (fun v =>
      subsetForms (rawNloAll u v) (nloMin u v) &&
      subsetForms (nloMin u v) (rawNloAll u v))) = true := by rfl

theorem hiAll_subset_hiMin_or_offdiag_ok :
    ([0,1,2] : List Nat).all (fun u => ([0,1,2] : List Nat).all (fun v =>
      subsetForms (hiMin u v) (rawHiAll u v) &&
      decide (dProdForm u v ∈ hiMin u v) &&
      (rawHiAll u v).all (fun b =>
        decide (b ∈ hiMin u v) || (u != v && decide (Form.sub b (dProdForm u v) ∈ offDiagDiffs))))) = true := by rfl

theorem constCuts_len_ok : constCuts.length == 112 := by rfl
theorem offDiagDiffs_len_ok : offDiagDiffs.length == 48 := by rfl

/-! ### Pure-Kernel Scaled-by-6 Theorem-5 Atom Checker -/

/-- One Theorem-5 atom scaled by `6`: `lam`, `mu0..3 ≤ lam`, `E` as 4 row masks `r0..r3`,
and layer sub-rectangles `(a_t, b_t)` (`t = 0..3`). -/
structure Atom6 where
  (lam mu0 mu1 mu2 mu3 : Nat)
  (r0 r1 r2 r3 a0 b0 a1 b1 a2 b2 a3 b3 : M4)

def checkAtomsAcc (f : Form) :
    List Atom6 →
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    Int → Int → Int → Int → Int → Int → Int → Int → Int → Int → Bool
  | [], w00, w01, w02, w03, w11, w12, w13, w22, w23, w33,
        c00, c01, c02, c03, c11, c12, c13, c22, c23, c33 =>
    decide ((w00 : Int) ≤ 6 * f.w00) && decide ((w01 : Int) ≤ 6 * f.w01) &&
    decide ((w02 : Int) ≤ 6 * f.w02) && decide ((w03 : Int) ≤ 6 * f.w03) &&
    decide ((w11 : Int) ≤ 6 * f.w11) && decide ((w12 : Int) ≤ 6 * f.w12) &&
    decide ((w13 : Int) ≤ 6 * f.w13) && decide ((w22 : Int) ≤ 6 * f.w22) &&
    decide ((w23 : Int) ≤ 6 * f.w23) && decide ((w33 : Int) ≤ 6 * f.w33) &&
    decide (6 * f.c00 ≤ c00) && decide (6 * f.c01 ≤ c01) &&
    decide (6 * f.c02 ≤ c02) && decide (6 * f.c03 ≤ c03) &&
    decide (6 * f.c11 ≤ c11) && decide (6 * f.c12 ≤ c12) &&
    decide (6 * f.c13 ≤ c13) && decide (6 * f.c22 ≤ c22) &&
    decide (6 * f.c23 ≤ c23) && decide (6 * f.c33 ≤ c33)
  | a :: rest, w00, w01, w02, w03, w11, w12, w13, w22, w23, w33,
               c00, c01, c02, c03, c11, c12, c13, c22, c23, c33 =>
    if decide (a.mu0 ≤ a.lam) && decide (a.mu1 ≤ a.lam) &&
       decide (a.mu2 ≤ a.lam) && decide (a.mu3 ≤ a.lam) &&
       (a.mu0 == 0 || (a.a0 == m0 && a.b0 == m0) || rectSub a.a0 a.b0 a.r0 a.r1 a.r2 a.r3) &&
       (a.mu1 == 0 || (a.a1 == m0 && a.b1 == m0) || (lay1 a.a1 && lay1 a.b1 && rectSub a.a1 a.b1 a.r0 a.r1 a.r2 a.r3)) &&
       (a.mu2 == 0 || (a.a2 == m0 && a.b2 == m0) || (lay2 a.a2 && lay2 a.b2 && rectSub a.a2 a.b2 a.r0 a.r1 a.r2 a.r3)) &&
       (a.mu3 == 0 || (a.a3 == m0 && a.b3 == m0) || (lay3 a.a3 && lay3 a.b3 && rectSub a.a3 a.b3 a.r0 a.r1 a.r2 a.r3)) then
      let m0i : Int := if a.a0 == m0 && a.b0 == m0 then 0 else a.mu0
      let m1i : Int := if a.a1 == m0 && a.b1 == m0 then 0 else a.mu1
      let m2i : Int := if a.a2 == m0 && a.b2 == m0 then 0 else a.mu2
      let m3i : Int := if a.a3 == m0 && a.b3 == m0 then 0 else a.mu3
      checkAtomsAcc f rest
        (w00 + a.lam * n0 a.r0) (w01 + a.lam * (n1 a.r0 + n0 a.r1))
        (w02 + a.lam * (n2 a.r0 + n0 a.r2)) (w03 + a.lam * (n3 a.r0 + n0 a.r3))
        (w11 + a.lam * n1 a.r1) (w12 + a.lam * (n2 a.r1 + n1 a.r2))
        (w13 + a.lam * (n3 a.r1 + n1 a.r3)) (w22 + a.lam * n2 a.r2)
        (w23 + a.lam * (n3 a.r2 + n2 a.r3)) (w33 + a.lam * n3 a.r3)
        (addMu m0i (b0 a.a0) (b0 a.b0) c00) (addMu m0i (b1 a.a0) (b1 a.b0) c01)
        (addMu m0i (b2 a.a0) (b2 a.b0) c02) (addMu m0i (b3 a.a0) (b3 a.b0) c03)
        (addMu m1i (b1 a.a1) (b1 a.b1) c11) (addMu m1i (b2 a.a1) (b2 a.b1) c12)
        (addMu m1i (b3 a.a1) (b3 a.b1) c13) (addMu m2i (b2 a.a2) (b2 a.b2) c22)
        (addMu m2i (b3 a.a2) (b3 a.b2) c23) (addMu m3i (b3 a.a3) (b3 a.b3) c33)
    else false

def checkAtoms (f : Form) (as : List Atom6) : Bool :=
  checkAtomsAcc f as 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0

/-! ### Pure-Kernel 32 Continuous-Rectangle Farkas Sub-Cone Checker -/

structure Vec4 where
  (v0 v1 v2 v3 : Int)
  deriving DecidableEq, Repr

def Vec4.zero : Vec4 := ⟨0, 0, 0, 0⟩
def Vec4.add (a b : Vec4) : Vec4 := ⟨a.v0 + b.v0, a.v1 + b.v1, a.v2 + b.v2, a.v3 + b.v3⟩
def Vec4.sub (a b : Vec4) : Vec4 := ⟨a.v0 - b.v0, a.v1 - b.v1, a.v2 - b.v2, a.v3 - b.v3⟩
def Vec4.scale (k : Int) (a : Vec4) : Vec4 := ⟨k * a.v0, k * a.v1, k * a.v2, k * a.v3⟩

def eVec : Nat → Vec4
  | 0 => ⟨1, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0⟩
  | _ => ⟨0, 0, 0, 1⟩

def sVec : Nat → Vec4
  | 0 => ⟨1, 1, 1, 1⟩
  | 1 => ⟨0, 1, 1, 1⟩
  | 2 => ⟨0, 0, 1, 1⟩
  | _ => ⟨0, 0, 0, 1⟩

def formLayerVec (f : Form) : Nat → Vec4
  | 0 => ⟨f.c00, f.c01, f.c02, f.c03⟩
  | 1 => ⟨0, f.c11, f.c12, f.c13⟩
  | 2 => ⟨0, 0, f.c22, f.c23⟩
  | _ => ⟨0, 0, 0, f.c33⟩

/-- Symmetrized quadratic product `w * a(d) * b(d)` as 10-vector matching `Form.w*`. -/
def quadProd (w : Int) (a b : Vec4) : Form :=
  { Form.zero with
    w00 := w * (a.v0 * b.v0)
    w01 := w * (a.v0 * b.v1 + a.v1 * b.v0)
    w02 := w * (a.v0 * b.v2 + a.v2 * b.v0)
    w03 := w * (a.v0 * b.v3 + a.v3 * b.v0)
    w11 := w * (a.v1 * b.v1)
    w12 := w * (a.v1 * b.v2 + a.v2 * b.v1)
    w13 := w * (a.v1 * b.v3 + a.v3 * b.v1)
    w22 := w * (a.v2 * b.v2)
    w23 := w * (a.v2 * b.v3 + a.v3 * b.v2)
    w33 := w * (a.v3 * b.v3) }

/-- A continuous-rectangle specification `(weight, aVec, bVec)` with `weight > 0`. -/
structure RectTerm where
  w : Nat
  a : Vec4
  b : Vec4

/-- A linear covering cone and its exact pair of rectangles. -/
structure RectCone where
  coneIneqs : List Vec4
  r1 : RectTerm
  r2 : RectTerm

/-- Exact covering cones for Family I (`isSq2 = true`, 3 cones) and Family II (`isSq2 = false`, 2 cones),
given permutation indices `(xi, yi, zi)` of `{1, 2, 3}`. -/
def familyCones (isSq2 : Bool) (xi yi zi : Nat) : List RectCone :=
  let x := eVec xi; let y := eVec yi; let z := eVec zi
  let d1 := eVec 0; let s1 := sVec 0; let s2 := sVec 1
  if isSq2 then
    [ ⟨[Vec4.sub z y], ⟨2, x, s2⟩, ⟨1, y, y⟩⟩,
      ⟨[Vec4.sub (Vec4.add d1 z) (Vec4.add x y)], ⟨2, x, s2⟩, ⟨1, y, y⟩⟩,
      ⟨[Vec4.sub y z, Vec4.sub (Vec4.add x y) (Vec4.add d1 z)],
       ⟨1, Vec4.add x y, Vec4.add x y⟩, ⟨1, x, Vec4.add x (Vec4.scale 2 z)⟩⟩ ]
  else
    [ ⟨[Vec4.sub (Vec4.add y z) d1],
       ⟨1, Vec4.add x y, Vec4.add x y⟩, ⟨1, x, Vec4.add (Vec4.scale 2 d1) x⟩⟩,
      ⟨[Vec4.sub d1 (Vec4.add y z)], ⟨2, x, Vec4.sub s1 z⟩, ⟨1, y, y⟩⟩ ]

/-- The 5 piecewise-linear pieces of `rectG (s_t) a b` for `0 ≤ a, b`:
  0: `s_t - a - b ≥ 0 → 0`
  1..4: `L_k ≤ L_j` (`j ≠ k`) and `L_k ≥ 0` → `L_k` where `L = [s_t, a, b, a + b - s_t]`. -/
def pieceOf (st a b : Vec4) : Nat → Vec4 × List Vec4
  | 0 => (Vec4.zero, [Vec4.sub st (Vec4.add a b)])
  | 1 =>
    let l0 := st; let l1 := a; let l2 := b; let l3 := Vec4.sub (Vec4.add a b) st
    (l0, [Vec4.sub l1 l0, Vec4.sub l2 l0, Vec4.sub l3 l0, l0])
  | 2 =>
    let l0 := st; let l1 := a; let l2 := b; let l3 := Vec4.sub (Vec4.add a b) st
    (l1, [Vec4.sub l0 l1, Vec4.sub l2 l1, Vec4.sub l3 l1, l1])
  | 3 =>
    let l0 := st; let l1 := a; let l2 := b; let l3 := Vec4.sub (Vec4.add a b) st
    (l2, [Vec4.sub l0 l2, Vec4.sub l1 l2, Vec4.sub l3 l2, l2])
  | _ =>
    let l0 := st; let l1 := a; let l2 := b; let l3 := Vec4.sub (Vec4.add a b) st
    (l3, [Vec4.sub l0 l3, Vec4.sub l1 l3, Vec4.sub l2 l3, l3])

/-- Linear combination `∑ y_k * h_k` accumulating into `Vec4`. -/
def linCombVec4 : List Nat → List Vec4 → Vec4 → Vec4
  | y :: ys, h :: hs, acc =>
    linCombVec4 ys hs
      ⟨acc.v0 + (y : Int) * h.v0, acc.v1 + (y : Int) * h.v1,
       acc.v2 + (y : Int) * h.v2, acc.v3 + (y : Int) * h.v3⟩
  | _, _, acc => acc

/-- Sub-cone Farkas certificate:
  `isEmpty = false`: `∑ y_k h_k ≤ 60 * diff` componentwise (using `d_i > 0`, implies `diff · d ≥ 0`)
  `isEmpty = true`:  `∑ y_k h_k < 0` in all 4 coordinates (using `d_i > 0`, implies cone is empty!) -/
structure SubCert where
  isEmpty : Bool
  ys : List Nat

def checkSubCert (ineqs : List Vec4) (diff : Vec4) (sc : SubCert) : Bool :=
  if sc.ys.length != ineqs.length then false
  else
    let acc := linCombVec4 sc.ys ineqs Vec4.zero
    if sc.isEmpty then
      decide (acc.v0 < 0) && decide (acc.v1 < 0) && decide (acc.v2 < 0) && decide (acc.v3 < 0)
    else
      decide (acc.v0 ≤ 60 * diff.v0) && decide (acc.v1 ≤ 60 * diff.v1) &&
      decide (acc.v2 ≤ 60 * diff.v2) && decide (acc.v3 ≤ 60 * diff.v3)

/-- Check all 25 `(p1, p2) ∈ {0..4} × {0..4}` sub-cones for one `(cone, layer t)`. -/
def checkLayer25 (cone : RectCone) (t : Nat) (target : Vec4) (certs : List SubCert) : Bool :=
  let st := sVec t
  let rec go (idx : Nat) : List SubCert → Bool
    | [] => idx == 25
    | sc :: rest =>
      if idx ≥ 25 then false
      else
        let p1 := idx / 5
        let p2 := idx % 5
        let (v1, c1) := pieceOf st cone.r1.a cone.r1.b p1
        let (v2, c2) := pieceOf st cone.r2.a cone.r2.b p2
        let val := Vec4.add (Vec4.scale cone.r1.w v1) (Vec4.scale cone.r2.w v2)
        let diff := Vec4.sub val target
        let ineqs := cone.coneIneqs ++ c1 ++ c2
        if checkSubCert ineqs diff sc then go (idx + 1) rest else false
  go 0 certs

/-- Check that `r1.w * a1 * b1 + r2.w * a2 * b2` equals `f`'s quadratic part `W_sym` identically! -/
def checkConeArea (f : Form) (cone : RectCone) : Bool :=
  let q := Form.add (quadProd cone.r1.w cone.r1.a cone.r1.b) (quadProd cone.r2.w cone.r2.a cone.r2.b)
  q.w00 == f.w00 && q.w01 == f.w01 && q.w02 == f.w02 && q.w03 == f.w03 &&
  q.w11 == f.w11 && q.w12 == f.w12 && q.w13 == f.w13 &&
  q.w22 == f.w22 && q.w23 == f.w23 && q.w33 == f.w33

/-- Check one covering cone (area identity + all 4 layers × 25 sub-cones). -/
def checkRectCone (f : Form) (cone : RectCone) (layers : List (List SubCert)) : Bool :=
  if !checkConeArea f cone then false
  else
    match layers with
    | [l0, l1, l2, l3] =>
      checkLayer25 cone 0 (formLayerVec f 0) l0 &&
      checkLayer25 cone 1 (formLayerVec f 1) l1 &&
      checkLayer25 cone 2 (formLayerVec f 2) l2 &&
      checkLayer25 cone 3 (formLayerVec f 3) l3
    | _ => false

/-- Check a full continuous-rectangle branch across all cones of its family. -/
def checkRectBranch (f : Form) (isSq2 : Bool) (xi yi zi : Nat)
    (coneCerts : List (List (List SubCert))) : Bool :=
  let cones := familyCones isSq2 xi yi zi
  let rec go : List RectCone → List (List (List SubCert)) → Bool
    | [], [] => true
    | c :: cs, l :: ls => if checkRectCone f c l then go cs ls else false
    | _, _ => false
  go cones coneCerts

/-! ### Branch Certificate Sum Type and Slice Zip-Checker -/

/-- Certificate for one Hoffman branch: either a scaled-by-6 Theorem-5 atom list,
or a reference `idx : Nat` (`< 32`) into the separately certified `finals32` table. -/
inductive BranchCert
  | t5 (atoms : List Atom6)
  | rect32 (idx : Nat)

/-- Tail-recursive checker for a slice of `Form`s paired with `BranchCert`s,
given the lookup function `rect32Form : Nat → Option Form`. -/
def checkBranchZip (rect32Form : Nat → Option Form) : List Form → List BranchCert → Bool
  | [], [] => true
  | f :: fs, BranchCert.t5 atoms :: cs =>
    if checkAtoms f atoms then checkBranchZip rect32Form fs cs else false
  | f :: fs, BranchCert.rect32 idx :: cs =>
    if rect32Form idx == some f then checkBranchZip rect32Form fs cs else false
  | _, _ => false

/-- Simple slice helper `xs.drop start |>.take len`. -/
def sliceList {α : Type} (xs : List α) (start len : Nat) : List α :=
  (xs.drop start).take len

/-! ### Leaf Decomposition of `famBranches` (max leaf size ≤ 81, zero `drop`/`take`) -/

def leafC3 (l1 l2 l3 : List Form) (extra : Form) (i : Nat) : List Form :=
  match l1[i]? with
  | some a => l2.flatMap fun b => l3.map fun c => Form.add (Form.add (Form.add a b) c) extra
  | none => []

def leafC4 (l1 l2 l3 l4 : List Form) (m2 m3 : Int) (extra : Form) (i j : Nat) : List Form :=
  match l1[i]?, l2[j]? with
  | some a, some b =>
    let ab := Form.add a (Form.scale m2 b)
    l3.flatMap fun c => l4.map fun d =>
      Form.add (Form.add (Form.add ab (Form.scale m3 c)) d) extra
  | _, _ => []

def famDim1 : Nat → Nat
  | 0 | 1 | 2 | 3 | 4 | 5 => 1
  | 6  => (hiMin 0 0).length
  | 7  => (nloMin 0 0).length
  | 8  => (hiMin 1 0).length
  | 9  => (nloMin 1 0).length
  | 10 => (hiMin 2 0).length
  | 11 => (nloMin 2 0).length
  | 12 => (hiMin 1 1).length
  | 13 => (hiMin 0 0).length
  | 14 => (hiMin 0 0).length
  | 15 => (hiMin 1 1).length
  | 16 => (hiMin 0 0).length
  | 17 => (hiMin 2 2).length
  | 18 => (hiMin 0 0).length
  | 19 => (hiMin 1 1).length
  | 20 => (hiMin 0 0).length
  | 21 => (hiMin 2 2).length
  | 22 => (hiMin 1 1).length
  | 23 => (hiMin 2 2).length
  | _  => 0

def famDim2 : Nat → Nat
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => 1
  | 12 => (hiMin 1 2).length
  | 13 => (nloMin 1 1).length
  | 14 => (hiMin 0 2).length
  | 15 => (nloMin 0 0).length
  | 16 => (hiMin 0 1).length
  | 17 => (nloMin 0 0).length
  | 18 => (hiMin 0 2).length
  | 19 => (hiMin 1 2).length
  | 20 => (hiMin 0 1).length
  | 21 => (hiMin 2 1).length
  | 22 => (hiMin 1 0).length
  | 23 => (hiMin 2 0).length
  | _  => 0

def famLeaf (fam i j : Nat) : List Form :=
  match fam with
  | 0  => if i == 0 && j == 0 then famBranches 0 else []
  | 1  => if i == 0 && j == 0 then famBranches 1 else []
  | 2  => if i == 0 && j == 0 then famBranches 2 else []
  | 3  => if i == 0 && j == 0 then famBranches 3 else []
  | 4  => if i == 0 && j == 0 then famBranches 4 else []
  | 5  => if i == 0 && j == 0 then famBranches 5 else []
  | 6  => if j == 0 then leafC3 (hiMin 0 0) (hiMin 0 1) (hiMin 0 2) (Form.scale (-1) (rForm 0)) i else []
  | 7  => if j == 0 then leafC3 (nloMin 0 0) (nloMin 0 1) (nloMin 0 2) (rForm 0) i else []
  | 8  => if j == 0 then leafC3 (hiMin 1 0) (hiMin 1 1) (hiMin 1 2) (Form.scale (-1) (rForm 1)) i else []
  | 9  => if j == 0 then leafC3 (nloMin 1 0) (nloMin 1 1) (nloMin 1 2) (rForm 1) i else []
  | 10 => if j == 0 then leafC3 (hiMin 2 0) (hiMin 2 1) (hiMin 2 2) (Form.scale (-1) (rForm 2)) i else []
  | 11 => if j == 0 then leafC3 (nloMin 2 0) (nloMin 2 1) (nloMin 2 2) (rForm 2) i else []
  | 12 => leafC4 (hiMin 1 1) (hiMin 1 2) (hiMin 2 2) (nloMin 0 0) 2 1
            (Form.add (Form.sub (Form.sub Form.zero (rForm 1)) (rForm 2)) (rForm 0)) i j
  | 13 => leafC4 (hiMin 0 0) (nloMin 1 1) (nloMin 1 2) (nloMin 2 2) 1 2
            (Form.add (Form.add (Form.scale (-1) (rForm 0)) (rForm 1)) (rForm 2)) i j
  | 14 => leafC4 (hiMin 0 0) (hiMin 0 2) (hiMin 2 2) (nloMin 1 1) 2 1
            (Form.add (Form.sub (Form.sub Form.zero (rForm 0)) (rForm 2)) (rForm 1)) i j
  | 15 => leafC4 (hiMin 1 1) (nloMin 0 0) (nloMin 0 2) (nloMin 2 2) 1 2
            (Form.add (Form.add (Form.scale (-1) (rForm 1)) (rForm 0)) (rForm 2)) i j
  | 16 => leafC4 (hiMin 0 0) (hiMin 0 1) (hiMin 1 1) (nloMin 2 2) 2 1
            (Form.add (Form.sub (Form.sub Form.zero (rForm 0)) (rForm 1)) (rForm 2)) i j
  | 17 => leafC4 (hiMin 2 2) (nloMin 0 0) (nloMin 0 1) (nloMin 1 1) 1 2
            (Form.add (Form.add (Form.scale (-1) (rForm 2)) (rForm 0)) (rForm 1)) i j
  | 18 => leafC4 (hiMin 0 0) (hiMin 0 2) (nloMin 1 1) (nloMin 1 2) 1 1 (Form.sub (rForm 1) (rForm 0)) i j
  | 19 => leafC4 (hiMin 1 1) (hiMin 1 2) (nloMin 0 0) (nloMin 0 2) 1 1 (Form.sub (rForm 0) (rForm 1)) i j
  | 20 => leafC4 (hiMin 0 0) (hiMin 0 1) (nloMin 2 2) (nloMin 2 1) 1 1 (Form.sub (rForm 2) (rForm 0)) i j
  | 21 => leafC4 (hiMin 2 2) (hiMin 2 1) (nloMin 0 0) (nloMin 0 1) 1 1 (Form.sub (rForm 0) (rForm 2)) i j
  | 22 => leafC4 (hiMin 1 1) (hiMin 1 0) (nloMin 2 2) (nloMin 2 0) 1 1 (Form.sub (rForm 2) (rForm 1)) i j
  | 23 => leafC4 (hiMin 2 2) (hiMin 2 0) (nloMin 1 1) (nloMin 1 0) 1 1 (Form.sub (rForm 1) (rForm 2)) i j
  | _  => []

end WidePartitionQ4.Cert

end Papers.wide_partition_q4
