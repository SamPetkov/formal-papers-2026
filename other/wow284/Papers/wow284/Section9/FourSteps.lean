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

/-!
Four-step contradiction for the order-23 case of Section 9.
Finite incidence counts give a high vertex with two low matching endpoints
and show that the neighborhoods of each low edge meet every high edge.
The graph argument then derives the four-step return and the forbidden cycle.
-/

namespace Papers.wow284

@[expose] public section

namespace FourSteps

universe u

/-- Symmetric loopless graph with no 3-cycles or 4-cycles. -/
structure GirthAtLeastFive {Vertex : Type u} (adjacent : Vertex → Vertex → Prop) : Prop where
  symmetric : ∀ {a b}, adjacent a b → adjacent b a
  loopless : ∀ a, ¬ adjacent a a
  noTriangle : ∀ {a b c}, adjacent a b → adjacent b c → adjacent c a → False
  noSquare : ∀ {a b c d}, a ≠ c → b ≠ d →
    adjacent a b → adjacent b c → adjacent c d → adjacent d a → False

/-- Every high edge has an endpoint in the union of the neighborhoods of `x` and `y`. -/
def MeetHighEdges {Vertex : Type u} (adjacent : Vertex → Vertex → Prop)
    (high : Vertex → Prop) (x y : Vertex) : Prop :=
  ∀ {a b}, high a → high b → adjacent a b →
    (adjacent x a ∨ adjacent y a) ∨ (adjacent x b ∨ adjacent y b)

section

variable {Vertex : Type u} {adjacent : Vertex → Vertex → Prop} {high : Vertex → Prop}

theorem lowEdgeDisjoint (girth : GirthAtLeastFive adjacent) {x y z : Vertex}
    (edge : adjacent x y) (hxz : adjacent x z) (hyz : adjacent y z) : False :=
  girth.noTriangle edge hyz (girth.symmetric hxz)

theorem lowEdgeIndependent (girth : GirthAtLeastFive adjacent) {x y a b : Vertex}
    (hx : ¬ high x) (hy : ¬ high y) (edge : adjacent x y)
    (ha : high a) (hb : high b)
    (haIn : adjacent x a ∨ adjacent y a) (hbIn : adjacent x b ∨ adjacent y b)
    (hab : adjacent a b) : False := by
  rcases haIn with hxa | hya
  · rcases hbIn with hxb | hyb
    · exact girth.noTriangle hxa hab (girth.symmetric hxb)
    · have hxb : x ≠ b := fun eq => hx (eq ▸ hb)
      have hya : y ≠ a := fun eq => hy (eq ▸ ha)
      exact girth.noSquare hxb hya edge hyb (girth.symmetric hab) (girth.symmetric hxa)
  · rcases hbIn with hxb | hyb
    · have hxa : x ≠ a := fun eq => hx (eq ▸ ha)
      have hyb : y ≠ b := fun eq => hy (eq ▸ hb)
      exact girth.noSquare hxa hyb edge hya hab (girth.symmetric hxb)
    · exact girth.noTriangle hya hab (girth.symmetric hyb)

private theorem switchAfterTwo (girth : GirthAtLeastFive adjacent) {x y a b c : Vertex}
    (hx : ¬ high x) (hy : ¬ high y) (edge : adjacent x y)
    (meet : MeetHighEdges adjacent high x y)
    (ha : high a) (hb : high b) (hc : high c) (hac : a ≠ c)
    (hab : adjacent a b) (hbc : adjacent b c) (hxa : adjacent x a) : adjacent y c := by
  have hbOut : ¬ (adjacent x b ∨ adjacent y b) :=
    fun hbIn => lowEdgeIndependent girth hx hy edge ha hb (Or.inl hxa) hbIn hab
  rcases meet hb hc hbc with hbIn | hcIn
  · exact False.elim (hbOut hbIn)
  · rcases hcIn with hxc | hyc
    · have hxb : x ≠ b := fun eq => hx (eq ▸ hb)
      exact False.elim (girth.noSquare hxb hac hxa hab hbc (girth.symmetric hxc))
    · exact hyc

theorem returnAfterFour (girth : GirthAtLeastFive adjacent) {x y a b c d e : Vertex}
    (hx : ¬ high x) (hy : ¬ high y) (edge : adjacent x y)
    (meet : MeetHighEdges adjacent high x y)
    (ha : high a) (hb : high b) (hc : high c) (hd : high d) (he : high e)
    (hac : a ≠ c) (hce : c ≠ e) (hab : adjacent a b) (hbc : adjacent b c)
    (hcd : adjacent c d) (hde : adjacent d e) (hxa : adjacent x a) : adjacent x e := by
  have hyc := switchAfterTwo girth hx hy edge meet ha hb hc hac hab hbc hxa
  have reverseMeet : MeetHighEdges adjacent high y x := by
    intro p q hp hq hpq
    rcases meet hp hq hpq with hpIn | hqIn
    · exact Or.inl hpIn.symm
    · exact Or.inr hqIn.symm
  exact switchAfterTwo girth hy hx (girth.symmetric edge) reverseMeet hc hd he hce hcd hde hyc

/-- With two high neighbors at each high vertex, there is no high vertex
adjoining distinct low endpoints of two low edges that meet all high edges
through the unions of their high neighborhoods. -/
theorem contradiction (girth : GirthAtLeastFive adjacent)
    (twoHighNeighbors : ∀ {a}, high a →
      ∃ b c, high b ∧ high c ∧ adjacent a b ∧ adjacent a c ∧ b ≠ c)
    {z x y x' y' : Vertex} (hz : high z) (distinct : x ≠ x')
    (hx : ¬ high x) (hy : ¬ high y) (hx' : ¬ high x') (hy' : ¬ high y')
    (hxy : adjacent x y) (hxy' : adjacent x' y')
    (meet : MeetHighEdges adjacent high x y) (meet' : MeetHighEdges adjacent high x' y')
    (hxz : adjacent x z) (hxz' : adjacent x' z) : False := by
  have next {previous current : Vertex} (hc : high current) :
      ∃ successor, high successor ∧ adjacent current successor ∧ previous ≠ successor := by
    obtain ⟨a, b, ha, hb, hca, hcb, hab⟩ := twoHighNeighbors hc
    by_cases hpa : previous = a
    · exact ⟨b, hb, hcb, fun hpb => hab (hpa.symm.trans hpb)⟩
    · exact ⟨a, ha, hca, hpa⟩
  obtain ⟨b, _, hb, _, hzb, _, _⟩ := twoHighNeighbors hz
  obtain ⟨c, hc, hbc, hzc⟩ := next (previous := z) hb
  obtain ⟨d, hd, hcd, hbd⟩ := next (previous := b) hc
  obtain ⟨e, he, hde, hce⟩ := next (previous := c) hd
  have hze : z ≠ e := by
    intro eq
    exact girth.noSquare hzc hbd hzb hbc hcd (eq ▸ hde)
  have hxe := returnAfterFour girth hx hy hxy meet hz hb hc hd he hzc hce hzb hbc hcd hde hxz
  have hxe' := returnAfterFour girth hx' hy' hxy' meet' hz hb hc hd he hzc hce hzb hbc hcd hde hxz'
  exact girth.noSquare distinct hze hxz (girth.symmetric hxz') hxe' (girth.symmetric hxe)

end

section Counting

variable {Vertex : Type u}

/-- Count ordered incidences by summing the number of partners of each left vertex. -/
private def incidences (link : Vertex → Vertex → Bool) (left right : List Vertex) : Nat :=
  (left.map fun a => right.countP (link a)).sum

private theorem incidenceColumns (link : Vertex → Vertex → Bool) (left right : List Vertex)
    (b : Vertex) : incidences link left (b :: right) =
      incidences link left right + left.countP (fun a => link a b) := by
  induction left with
  | nil => rfl
  | cons a tail ih =>
    simp only [incidences, List.map_cons, List.sum_cons, List.countP_cons] at ih ⊢
    omega

private theorem incidenceTranspose (link : Vertex → Vertex → Bool) (left right : List Vertex) :
    incidences link left right = incidences (fun b a => link a b) right left := by
  induction right with
  | nil => induction left <;> simp_all [incidences]
  | cons b tail ih =>
    rw [incidenceColumns, ih]
    simp only [incidences, List.map_cons, List.sum_cons, Nat.add_comm]

private theorem incidenceRows {link : Vertex → Vertex → Bool} {left right : List Vertex} {n : Nat}
    (rows : ∀ a ∈ left, right.countP (link a) = n) :
    incidences link left right = n * left.length := by
  induction left with
  | nil => simp [incidences]
  | cons a tail ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at rows
    simp only [incidences, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ] at ih ⊢
    rw [rows.1, ih rows.2, Nat.add_comm]

private theorem incidenceBound {link : Vertex → Vertex → Bool} {left right : List Vertex} {n : Nat}
    (rows : ∀ a ∈ left, right.countP (link a) ≤ n) :
    incidences link left right ≤ n * left.length := by
  induction left with
  | nil => simp [incidences]
  | cons a tail ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at rows
    simp only [incidences, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ] at ih ⊢
    have tailBound := ih rows.2
    omega

private theorem incidencePartition (link : Vertex → Vertex → Bool) (left right : List Vertex)
    (p : Vertex → Bool) : incidences link left right =
      incidences link left (right.filter p) +
        incidences link left (right.filter fun b => !p b) := by
  induction left with
  | nil => rfl
  | cons a tail ih =>
    simp only [incidences, List.map_cons, List.sum_cons] at ih ⊢
    rw [List.countP_eq_countP_filter_add right (link a) p, ih]
    omega

private theorem incidenceZero {link : Vertex → Vertex → Bool} {left right : List Vertex}
    (zero : incidences link left right = 0) : ∀ a ∈ left, ∀ b ∈ right, ¬ link a b := by
  have rows := List.sum_eq_zero_iff_forall_eq_nat.mp zero
  intro a ha b hb
  exact List.countP_eq_zero.mp (rows _ (List.mem_map_of_mem ha)) b hb

private theorem countDisjoint {p q : Vertex → Bool} (vs : List Vertex)
    (disjoint : ∀ a ∈ vs, p a → q a → False) :
    vs.countP (fun a => p a || q a) = vs.countP p + vs.countP q := by
  induction vs with
  | nil => rfl
  | cons a tail ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at disjoint
    rw [List.countP_cons, List.countP_cons (p := p), List.countP_cons (p := q), ih disjoint.2]
    cases hp : p a <;> cases hq : q a
    · simp
    · simp [Nat.add_assoc]
    · simp
      omega
    · exact False.elim (disjoint.1 hp hq)

private theorem twoOfCount {p : Vertex → Bool} {vs : List Vertex} (distinct : vs.Nodup)
    (many : 1 < vs.countP p) : ∃ a b, a ∈ vs ∧ b ∈ vs ∧ p a ∧ p b ∧ a ≠ b := by
  induction vs with
  | nil => simp at many
  | cons a tail ih =>
    obtain ⟨notInTail, tailDistinct⟩ := List.nodup_cons.mp distinct
    by_cases pa : p a
    · rw [List.countP_cons_of_pos pa] at many
      obtain ⟨b, hb, pb⟩ := List.countP_pos_iff.mp (by omega : 0 < tail.countP p)
      exact ⟨a, b, List.mem_cons_self, List.mem_cons_of_mem _ hb, pa, pb,
        fun eq => notInTail (eq.symm ▸ hb)⟩
    · rw [List.countP_cons_of_neg pa] at many
      obtain ⟨b, c, hb, hc, pb, pc, different⟩ := ih tailDistinct many
      exact ⟨b, c, List.mem_cons_of_mem _ hb, List.mem_cons_of_mem _ hc, pb, pc, different⟩

/-- In the order-23 configuration the union for one low edge meets every high edge. -/
theorem lowEdgeCovers {link : Vertex → Vertex → Bool}
    (girth : GirthAtLeastFive (fun a b => link a b))
    {highs : List Vertex} (size : highs.length = 12)
    (highDegree : ∀ a ∈ highs, highs.countP (link a) = 2)
    {x y : Vertex} (hx : x ∉ highs) (hy : y ∉ highs) (xy : link x y)
    (degreeX : highs.countP (link x) = 3) (degreeY : highs.countP (link y) = 3) :
    MeetHighEdges (fun a b => link a b) (· ∈ highs) x y := by
  let inUnion := fun a => link x a || link y a
  let inside := highs.filter inUnion
  let outside := highs.filter (fun a => !inUnion a)
  have insideSize : inside.length = 6 := by
    change (highs.filter inUnion).length = 6
    rw [← List.countP_eq_length_filter]
    rw [countDisjoint highs (fun _ _ => lowEdgeDisjoint girth xy), degreeX, degreeY]
  have outsideSize : outside.length = 6 := by
    have split := List.countP_eq_countP_filter_add highs (fun _ => true) inUnion
    simp only [List.countP_true] at split
    change highs.length = inside.length + outside.length at split
    omega
  have insideDegree : ∀ a ∈ inside, outside.countP (link a) = 2 := by
    intro a ha
    obtain ⟨haHigh, haUnion⟩ := List.mem_filter.mp ha
    have within : inside.countP (link a) = 0 := by
      refine List.countP_eq_zero.mpr ?_
      intro b hb hab
      obtain ⟨hbHigh, hbUnion⟩ := List.mem_filter.mp hb
      exact lowEdgeIndependent girth hx hy xy haHigh hbHigh
        (Bool.or_eq_true_iff.mp haUnion) (Bool.or_eq_true_iff.mp hbUnion) hab
    have split := List.countP_eq_countP_filter_add highs (link a) inUnion
    change highs.countP (link a) = inside.countP (link a) + outside.countP (link a) at split
    rw [highDegree a haHigh, within] at split
    omega
  have across : incidences link inside outside = 12 := by
    rw [incidenceRows insideDegree, insideSize]
  -- The same crossing incidences in the reverse direction exhaust the degrees outside.
  let reverseLink := fun a b => link b a
  have fromOutside : incidences reverseLink outside highs = 12 := by
    have rows : ∀ a ∈ outside, highs.countP (reverseLink a) = 2 := by
      intro a ha
      rw [List.countP_congr (q := link a) (fun _ _ => ⟨girth.symmetric, girth.symmetric⟩)]
      exact highDegree a (List.mem_filter.mp ha).1
    rw [incidenceRows rows, outsideSize]
  have acrossReverse : incidences reverseLink outside inside = 12 := by
    exact (incidenceTranspose link inside outside).symm.trans across
  have split := incidencePartition reverseLink outside highs inUnion
  change incidences reverseLink outside highs =
    incidences reverseLink outside inside + incidences reverseLink outside outside at split
  have outsideZero : incidences reverseLink outside outside = 0 := by omega
  intro a b ha hb hab
  by_cases haUnion : inUnion a
  · exact Or.inl (Bool.or_eq_true_iff.mp haUnion)
  by_cases hbUnion : inUnion b
  · exact Or.inr (Bool.or_eq_true_iff.mp hbUnion)
  have haOutside : a ∈ outside := List.mem_filter.mpr ⟨ha, by simp [Bool.eq_false_iff.mpr haUnion]⟩
  have hbOutside : b ∈ outside := List.mem_filter.mpr ⟨hb, by simp [Bool.eq_false_iff.mpr hbUnion]⟩
  exact False.elim (incidenceZero outsideZero b hbOutside a haOutside hab)

/-- The 24 incidences with the matching endpoints force a shared high neighbor. -/
theorem sharedHighNeighbor {link : Vertex → Vertex → Bool} {highs lows : List Vertex}
    (highSize : highs.length = 12) (lowSize : lows.length = 8) (lowDistinct : lows.Nodup)
    (lowDegree : ∀ a ∈ lows, highs.countP (link a) = 3) :
    ∃ z ∈ highs, ∃ x ∈ lows, ∃ x' ∈ lows, x ≠ x' ∧ link x z ∧ link x' z := by
  by_cases shared : ∃ z ∈ highs, ∃ x ∈ lows, ∃ x' ∈ lows, x ≠ x' ∧ link x z ∧ link x' z
  · exact shared
  exfalso
  let reverseLink := fun a b => link b a
  have rows : ∀ z ∈ highs, lows.countP (reverseLink z) ≤ 1 := by
    intro z hz
    by_cases cap : lows.countP (reverseLink z) ≤ 1
    · exact cap
    obtain ⟨x, x', hx, hx', hxz, hxz', different⟩ := twoOfCount lowDistinct (by omega :
      1 < lows.countP (reverseLink z))
    exact False.elim (shared ⟨z, hz, x, hx, x', hx', different, hxz, hxz'⟩)
  have atMost := incidenceBound rows
  have exactCount : incidences link lows highs = 24 := by
    rw [incidenceRows lowDegree, lowSize]
  have reverseCount : incidences reverseLink highs lows = 24 :=
    (incidenceTranspose link lows highs).symm.trans exactCount
  omega

/-- The order-23 high subgraph and eight low matching endpoints are incompatible. -/
theorem order23Contradiction {link : Vertex → Vertex → Bool}
    (girth : GirthAtLeastFive (fun a b => link a b))
    {highs lows : List Vertex} (highSize : highs.length = 12) (lowSize : lows.length = 8)
    (highDistinct : highs.Nodup) (lowDistinct : lows.Nodup)
    (highDegree : ∀ a ∈ highs, highs.countP (link a) = 2)
    (lowDegree : ∀ a ∈ lows, highs.countP (link a) = 3)
    (lowOutside : ∀ a ∈ lows, a ∉ highs)
    (lowPartner : ∀ a ∈ lows, ∃ b ∈ lows, link a b) : False := by
  have twoHigh : ∀ {a}, a ∈ highs →
      ∃ b c, b ∈ highs ∧ c ∈ highs ∧ link a b ∧ link a c ∧ b ≠ c := by
    intro a ha
    apply twoOfCount highDistinct
    rw [highDegree a ha]
    decide
  obtain ⟨z, hz, x, hx, x', hx', separate, hxz, hxz'⟩ :=
    sharedHighNeighbor highSize lowSize lowDistinct lowDegree
  obtain ⟨y, hy, hxy⟩ := lowPartner x hx
  obtain ⟨y', hy', hxy'⟩ := lowPartner x' hx'
  have cover : MeetHighEdges (fun a b => link a b) (· ∈ highs) x y :=
    lowEdgeCovers girth highSize highDegree (lowOutside x hx) (lowOutside y hy)
      hxy (lowDegree x hx) (lowDegree y hy)
  have cover' : MeetHighEdges (fun a b => link a b) (· ∈ highs) x' y' :=
    lowEdgeCovers girth highSize highDegree (lowOutside x' hx') (lowOutside y' hy')
      hxy' (lowDegree x' hx') (lowDegree y' hy')
  exact contradiction girth twoHigh hz separate (lowOutside x hx) (lowOutside y hy)
    (lowOutside x' hx') (lowOutside y' hy') hxy hxy' cover cover' hxz hxz'

end Counting

end FourSteps

end

end Papers.wow284
