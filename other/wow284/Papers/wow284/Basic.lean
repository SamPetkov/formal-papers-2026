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

public import Mathlib
public import Papers.wow284.FastEval

/-!
# The finite graph underlying the WOW-284 counterexample

This file fixes the numerical labeling used by the paper and proves the
structural and matrix certificates by kernel-checked finite computation.
-/

namespace Papers.wow284

@[expose] public section

namespace Wow284

open Wow284.FastEval

/-- Vertex index type for the graph. -/
abbrev Vertex := Fin 50

/-- Adjacency in the coordinate graph. Labels `5*i+j` represent `P_(i,j)`;
labels `25+5*k+l` represent `Q_(k,l)`. -/
def Adjacent (u v : Vertex) : Prop :=
  if u.val < 25 then
    let i := u.val / 5
    let j := u.val % 5
    if v.val < 25 then
      let i' := v.val / 5
      let j' := v.val % 5
      i = i' ∧ ((j + 1) % 5 = j' ∨ (j' + 1) % 5 = j)
    else
      let k := (v.val - 25) / 5
      let l := (v.val - 25) % 5
      l = (i * k + j) % 5
  else
    let k := (u.val - 25) / 5
    let l := (u.val - 25) % 5
    if v.val < 25 then
      let i := v.val / 5
      let j := v.val % 5
      l = (i * k + j) % 5
    else
      let k' := (v.val - 25) / 5
      let l' := (v.val - 25) % 5
      k = k' ∧ ((l + 2) % 5 = l' ∨ (l' + 2) % 5 = l)

instance (u v : Vertex) : Decidable (Adjacent u v) := by
  unfold Adjacent
  infer_instance

/-- Pure boolean adjacency predicate matching `Adjacent` on `Fin 50`. -/
def adjacentBool (u v : ℕ) : Bool :=
  if u < 25 then
    let i := u / 5
    let j := u % 5
    if v < 25 then
      let i' := v / 5
      let j' := v % 5
      decide (i = i') && (decide ((j + 1) % 5 = j') || decide ((j' + 1) % 5 = j))
    else
      let k := (v - 25) / 5
      let l := (v - 25) % 5
      decide (l = (i * k + j) % 5)
  else
    let k := (u - 25) / 5
    let l := (u - 25) % 5
    if v < 25 then
      let i := v / 5
      let j := v % 5
      decide (l = (i * k + j) % 5)
    else
      let k' := (v - 25) / 5
      let l' := (v - 25) % 5
      decide (k = k') && (decide ((l + 2) % 5 = l') || decide ((l' + 2) % 5 = l))

lemma adjacent_iff_bool (u v : Vertex) : Adjacent u v ↔ adjacentBool u.val v.val = true := by
  unfold Adjacent adjacentBool
  split <;> split <;> simp

/-- Finset of neighbors of a vertex. -/
def neighbors (v : Vertex) : Finset Vertex :=
  Finset.univ.filter (Adjacent v)

/-- Degree of a vertex. -/
def degree (v : Vertex) : Nat := (neighbors v).card

/-- Number of common neighbors of two vertices. -/
def commonNeighborCount (u v : Vertex) : Nat :=
  (Finset.univ.filter fun w => Adjacent u w ∧ Adjacent v w).card

theorem adjacent_irrefl : ∀ v : Vertex, ¬Adjacent v v := by
  intro v
  simp only [Adjacent]
  split <;> omega

theorem adjacent_symm : ∀ u v : Vertex, Adjacent u v ↔ Adjacent v u := by
  intro u v
  simp only [Adjacent]
  split <;> split <;> omega

/-- Ten rows of five vertices, used by generated bounded matrix certificates. -/
def coordVertex (r : Fin 10) (c : Fin 5) : Vertex :=
  ⟨5 * r.val + c.val, by omega⟩

lemma coordVertex_surj (v : Vertex) :
    coordVertex ⟨v.val / 5, by omega⟩
      ⟨v.val % 5, Nat.mod_lt _ (by omega)⟩ = v := by
  apply Fin.ext
  simp [coordVertex]
  omega

private def hsAdjMaskTree : BTree ℕ :=
  .node 25
  (.node 12
    (.node 6
      (.node 3
        (.node 1 (.leaf 36319350751250) (.b2 1 72638701502469 145277403004938))
        (.node 4 (.leaf 290554806009876) (.b2 4 581109612019721 571885666435648)))
      (.node 9
        (.node 7 (.leaf 53055798116512) (.b2 7 72026735771968 142988319654528))
        (.node 10 (.leaf 285943353311520) (.b2 10 284228084320256 567391016719360))))
    (.node 18
      (.node 15
        (.node 13 (.leaf 44066498684928) (.b2 13 88099711373312 142114562253824))
        (.node 16 (.leaf 158407017955328) (.b2 16 282729174433792 565425062871040)))
      (.node 21
        (.node 19 (.leaf 40134590988288) (.b2 19 79204029071360 75058900893696))
        (.b4 21 150084483284992 299103814680576 564122768900096 37529970540544))))
  (.node 37
    (.node 31
      (.node 28
        (.node 26 (.leaf 403735585) (.b2 26 807471170 574754948))
        (.node 29 (.leaf 109322504) (.b2 29 218645008 12887138817)))
      (.node 34
        (.node 32 (.leaf 25774276642) (.b2 32 18262524996 3238037640))
        (.node 35 (.leaf 6443569424) (.b2 35 412321581313 824642146818))))
    (.node 43
      (.node 40
        (.node 38 (.leaf 584132403236) (.b2 38 103080411208 206160790672))
        (.node 41 (.leaf 13194148003969) (.b2 41 26388295976194 18691698985476)))
      (.node 46
        (.node 44 (.leaf 3298537508904) (.b2 44 6597074002000 422212482109505))
        (.b4 46 844424931713154 598134327656708 105553120527880 211106241054768))))

private lemma adjacent_iff_mask (u v : Vertex) :
    Adjacent u v ↔ (hsAdjMaskTree.get u.val).testBit v.val = true := by
  have hall : ∀ u v : Vertex, Adjacent u v ↔ (hsAdjMaskTree.get u.val).testBit v.val = true := by
    refine forall_fin2_of_allRange
      (fun u v => decide (adjacentBool u v = (hsAdjMaskTree.get u).testBit v))
      (fun u v => Adjacent u v ↔ (hsAdjMaskTree.get u.val).testBit v.val = true) ?_ (by decide)
    intro u v h
    rw [adjacent_iff_bool, of_decide_eq_true h]
  exact hall u v

private lemma degree_eq_sum (v : Vertex) :
    degree v = sumRangeNat (fun w => if (hsAdjMaskTree.get v.val).testBit w then 1 else 0) 0 50 :=
  card_filter_fin_eq_sumRangeNat (Adjacent v)
    (fun w => (hsAdjMaskTree.get v.val).testBit w) (adjacent_iff_mask v)

theorem degree_seven : ∀ v : Vertex, degree v = 7 := by
  refine forall_fin_of_allRange
    (fun v => decide (sumRangeNat
      (fun w => if (hsAdjMaskTree.get v).testBit w then 1 else 0) 0 50 = 7))
    (fun v => degree v = 7) ?_ (by decide)
  intro v hv
  rw [degree_eq_sum]
  exact of_decide_eq_true hv

private def commonCheck (u v : ℕ) : Bool :=
  let m := hsAdjMaskTree.get u &&& hsAdjMaskTree.get v
  decide (u = v) ||
  if (hsAdjMaskTree.get u).testBit v then
    decide (m = 0)
  else
    decide (m.log2 < 50 ∧ m = 2 ^ m.log2)

theorem common_neighbor_certificate :
    ∀ u v : Vertex, u ≠ v →
      commonNeighborCount u v = if Adjacent u v then 0 else 1 := by
  have hall : ∀ u v : Vertex,
      u ≠ v → commonNeighborCount u v = if Adjacent u v then 0 else 1 := by
    refine forall_fin2_of_allRange commonCheck
      (fun u v => u ≠ v → commonNeighborCount u v = if Adjacent u v then 0 else 1) ?_ (by decide)
    intro u v h hne
    have hneq : decide (u.val = v.val) = false := by
      simp [Fin.ext_iff] at hne
      simp [hne]
    simp only [commonCheck, hneq, Bool.false_or] at h
    have hp : ∀ w : Vertex, (Adjacent u w ∧ Adjacent v w) ↔
        (hsAdjMaskTree.get u.val).testBit w.val = true ∧
        (hsAdjMaskTree.get v.val).testBit w.val = true := by
      intro w
      rw [adjacent_iff_mask u w, adjacent_iff_mask v w]
    by_cases hadj : Adjacent u v
    · have hb : (hsAdjMaskTree.get u.val).testBit v.val = true :=
        (adjacent_iff_mask u v).mp hadj
      simp only [hb, ↓reduceIte, decide_eq_true_eq] at h
      simp only [hadj, ↓reduceIte, commonNeighborCount]
      exact card_filter_eq_zero_of_and_eq_zero hp h
    · have hb : (hsAdjMaskTree.get u.val).testBit v.val = false := by
        cases hc : (hsAdjMaskTree.get u.val).testBit v.val
        · rfl
        · exact False.elim (hadj ((adjacent_iff_mask u v).mpr hc))
      simp only [hb, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
      simp only [hadj, ↓reduceIte, commonNeighborCount]
      exact card_filter_eq_one_of_and_eq_two_pow h.1 hp h.2
  exact hall

theorem diameter_two_certificate :
    ∀ u v : Vertex, u ≠ v → ¬Adjacent u v →
      ∃ w : Vertex, Adjacent u w ∧ Adjacent w v := by
  intro u v huv hnot
  have hcount : commonNeighborCount u v = 1 := by
    simpa [hnot] using common_neighbor_certificate u v huv
  have hpos : 0 < (Finset.univ.filter fun w => Adjacent u w ∧ Adjacent v w).card := by
    change 0 < commonNeighborCount u v
    omega
  rcases Finset.card_pos.mp hpos with ⟨w, hw⟩
  rcases Finset.mem_filter.mp hw with ⟨_, huw, hvw⟩
  exact ⟨w, huw, (adjacent_symm w v).mpr hvw⟩

theorem no_triangle :
    ∀ a b c : Vertex,
      ¬(a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        Adjacent a b ∧ Adjacent b c ∧ Adjacent c a) := by
  intro a b c h
  rcases h with ⟨hab, hac, hbc, eab, ebc, eca⟩
  have hmem : c ∈ Finset.univ.filter fun w => Adjacent a w ∧ Adjacent b w := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ c, ?_, ?_⟩
    · exact (adjacent_symm a c).mpr eca
    · exact ebc
  have hpos : 0 < commonNeighborCount a b :=
    Finset.card_pos.mpr ⟨c, hmem⟩
  have hzero : commonNeighborCount a b = 0 := by
    simpa [eab] using common_neighbor_certificate a b hab
  omega

theorem no_four_cycle :
    ∀ a b c d : Vertex,
      ¬(a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        Adjacent a b ∧ Adjacent b c ∧ Adjacent c d ∧ Adjacent d a) := by
  intro a b c d h
  rcases h with ⟨_, hac_ne, _, _, hbd_ne, _, eab, ebc, ecd, eda⟩
  let common := Finset.univ.filter fun w => Adjacent a w ∧ Adjacent c w
  have hb_mem : b ∈ common := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, eab, ?_⟩
    exact (adjacent_symm c b).mpr ebc
  have hd_mem : d ∈ common := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ d, ?_, ecd⟩
    exact (adjacent_symm a d).mpr eda
  have hpair : ({b, d} : Finset Vertex) ⊆ common := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hb_mem
    · exact hd_mem
  have htwo : 2 ≤ common.card := by
    rw [← Finset.card_pair hbd_ne]
    exact Finset.card_le_card hpair
  have hcert := common_neighbor_certificate a c hac_ne
  have hone : common.card ≤ 1 := by
    change commonNeighborCount a c ≤ 1
    split_ifs at hcert <;> omega
  omega

theorem explicit_five_cycle :
    Adjacent (0 : Vertex) 1 ∧ Adjacent (1 : Vertex) 2 ∧
    Adjacent (2 : Vertex) 3 ∧ Adjacent (3 : Vertex) 4 ∧
    Adjacent (4 : Vertex) 0 := by
  decide

open Matrix

/-- Integer adjacency matrix of the graph. -/
def A : Matrix Vertex Vertex ℤ := fun u v => if Adjacent u v then 1 else 0

/-- The graph distance, justified by `diameter_two_certificate`. -/
def D : Matrix Vertex Vertex ℤ := fun u v =>
  if u = v then 0 else if Adjacent u v then 1 else 2

/-- All-ones integer matrix of the graph. -/
def J : Matrix Vertex Vertex ℤ := fun _ _ => 1

lemma adjacency_product_sum (u v : Vertex) :
    (∑ w, (if Adjacent u w then (1 : ℤ) else 0) *
      (if Adjacent w v then (1 : ℤ) else 0)) = commonNeighborCount u v := by
  rw [commonNeighborCount, ← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro w _
  have hwv : Adjacent w v ↔ Adjacent v w := adjacent_symm w v
  by_cases huw : Adjacent u w <;> by_cases hvw : Adjacent v w <;>
    simp [huw, hvw, hwv]

theorem adjacency_square :
    A * A = (6 : ℤ) • (1 : Matrix Vertex Vertex ℤ) - A + J := by
  ext u v
  simp only [Matrix.mul_apply, A, J, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, Matrix.sub_apply, Matrix.add_apply]
  rw [adjacency_product_sum]
  by_cases huv : u = v
  · subst v
    have hcount : commonNeighborCount u u = degree u := by
      simp [commonNeighborCount, degree, neighbors]
    rw [hcount]
    simp [degree_seven, adjacent_irrefl]
  · have hcert := common_neighbor_certificate u v huv
    by_cases hadj : Adjacent u v <;> simp [huv, hadj] at hcert ⊢ <;> omega

theorem distance_formula :
    D = (2 : ℤ) • J - (2 : ℤ) • (1 : Matrix Vertex Vertex ℤ) - A := by
  ext u v
  simp only [D, J, A, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    Matrix.sub_apply]
  by_cases huv : u = v
  · subst v
    simp [adjacent_irrefl]
  · by_cases hadj : Adjacent u v <;> simp [huv, hadj]

end Wow284

end

end Papers.wow284
