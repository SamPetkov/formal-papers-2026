module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "A Rational 128-Gon Near Reinhardt's Perimeter Bound",
Hexagon 2612.02975v1 (16 December 2026), https://hexagonmath.org/2612.02975v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/rational-128-gon/tree/cefc7a6003db24ef96c36de44ccc2078009fed75
-/

public import Papers.rational_128_gon.Gap

/-!
# Cartesian plane interpretation of the rational 128-gon

Interprets the integer witness in `ℝ²` on the grid `ℤ / 10⁷⁶ × ℤ / 10⁷⁶` and proves the main
theorems `exists_polygon` and `certified_vertices`: 128 distinct symmetric vertices in strict
counterclockwise convex position, diameter strictly less than `1`, and perimeter within
`3.942892261996575 × 10⁻⁴⁴` of Reinhardt's bound `256 sin (π / 256)`.
-/

namespace Papers.rational_128_gon

@[expose] public section

namespace SmallPolygon
/-- Point in the real Euclidean plane `ℝ²`. -/
abbrev Point := ℝ × ℝ

/-- Real Cartesian coordinates `(p.1 / D - 1, p.2 / D - 1)` of a shifted grid point. -/
noncomputable def coord (p : Pt) : Point :=
  ((p.1 : ℝ) / D - 1, (p.2 : ℝ) / D - 1)

/-- Signed twice-area orientation determinant of the triple `(a, b, p)`. -/
noncomputable def side (a b p : Point) : ℝ :=
  (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1)

/-- Euclidean distance between two points in `ℝ²`. -/
noncomputable def euclid (a b : Point) : ℝ :=
  Real.sqrt ((a.1 - b.1)^2 + (a.2 - b.2)^2)

/-- Cyclic list of consecutive directed edges of a real polygon. -/
def polygonEdges (v : List Point) := v.zip (v.drop 1 ++ v.take 1)

/-- Total Euclidean perimeter of a real polygon. -/
noncomputable def polygonLength (v : List Point) :=
  ((polygonEdges v).map fun e => euclid e.1 e.2).sum

private theorem scale_pos : (0 : ℝ) < D := by norm_num [D]

private theorem coord_inj : Function.Injective coord := by
  intro p q h
  have hd := scale_pos.ne'
  simp only [coord, Prod.mk.injEq, sub_left_inj, div_left_inj₀ hd, Nat.cast_inj] at h
  exact Prod.ext h.1 h.2

private theorem delta_sq (x y : ℕ) :
    (delta x y : ℝ) ^ 2 = ((x : ℝ) - y)^2 := by
  rcases le_total x y with h | h
  · rw [delta, Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]
    ring
  · rw [delta, Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]

private theorem length_eq (a b : Pt) :
    euclid (coord a) (coord b) = Real.sqrt (sq a b : ℝ) / D := by
  have hd := scale_pos
  unfold euclid coord sq
  simp only [Nat.cast_add, Nat.cast_pow, delta_sq]
  have h (x : ℝ) : Real.sqrt x / D = Real.sqrt (x / (D : ℝ)^2) := by
    rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hd.le]
  rw [h]
  congr 1
  field_simp
  ring

private theorem side_eq (a b c : Pt) :
    side (coord a) (coord b) (coord c) =
    ((pos a b c : ℝ) - pos a c b) / (D : ℝ)^2 := by
  have hd := scale_pos
  simp only [side, coord, pos, Nat.cast_add, Nat.cast_mul]
  field_simp
  ring

private theorem edges_map (v : List Pt) :
    polygonEdges (v.map coord) = (cycle v).map (Prod.map coord coord) := by
  rw [polygonEdges, cycle, ← List.map_drop, ← List.map_take, ← List.map_append, List.zip_map]

private theorem length_map (v : List Pt) :
    polygonLength (v.map coord) = perimeter v := by
  rw [polygonLength, edges_map, List.map_map, perimeter]
  generalize cycle v = es
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, Prod.map_fst,
      Prod.map_snd, length_eq, add_div] at *
    rw [ih]

private def reflects (v : List Pt) : Bool :=
  v.all fun p => v.any fun q => p.1 == q.1 && p.2 + q.2 == 2*D

private theorem reflect_pass : reflects vertices = true := by decide +kernel

private theorem reflection (v : List Pt) (h : reflects v = true) :
    ∀ a ∈ v.map coord, (a.1, -a.2) ∈ v.map coord := by
  simp only [reflects, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  intro a ha
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
  obtain ⟨q,hq,hx,hy⟩ := h p hp
  refine List.mem_map.mpr ⟨q,hq,Prod.ext ?_ ?_⟩
  · simp [coord, hx]
  · have hy' : (p.2 : ℝ) + q.2 = 2 * D := by exact_mod_cast hy
    have hd := scale_pos
    simp only [coord]
    field_simp
    linarith

/-- A symmetric list of 128 distinct points in counterclockwise order.
The supporting-line condition is strict at every other vertex. -/
theorem exists_polygon :
    ∃ v : List Point, v.length = 128 ∧ v.Nodup ∧
    (∀ a ∈ v, (a.1, -a.2) ∈ v) ∧
    (∀ a ∈ v, ∀ b ∈ v, euclid a b < 1) ∧
    (∀ e ∈ polygonEdges v, ∀ p ∈ v, p = e.1 ∨ p = e.2 ∨ 0 < side e.1 e.2 p) ∧
    256 * Real.sin (Real.pi / 256) - polygonLength v < (3942892261996575 : ℝ) / 10^59 := by
  obtain ⟨hs,hg⟩ := witness_gap
  obtain ⟨hl,hn,hd,ho⟩ := hs
  refine ⟨vertices.map coord, (List.length_map coord).trans hl, hn.map coord_inj,
    reflection _ reflect_pass, ?_, ?_, by rwa [length_map]⟩
  · intro a ha b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    rw [length_eq, div_lt_iff₀ scale_pos, one_mul, Real.sqrt_lt' scale_pos, pow_two]
    exact_mod_cast hd p hp q hq
  · rw [edges_map]
    intro e he a ha
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    rcases ho f hf p hp with h | h | h
    · exact Or.inl (congrArg coord h)
    · exact Or.inr (Or.inl (congrArg coord h))
    · right; right
      change 0 < side (coord f.1) (coord f.2) (coord p)
      rw [side_eq]
      exact div_pos (sub_pos.mpr (by exact_mod_cast h)) (pow_pos scale_pos _)

/-- The certificate refers to the displayed list itself. The first
    conjunct fixes both coordinates to the grid used in the paper. -/
theorem certified_vertices :
    let v := vertices.map coord
    (∀ p ∈ v, ∃ x y : ℤ, p = ((x : ℝ) / 10^76, (y : ℝ) / 10^76)) ∧
    v.length = 128 ∧ v.Nodup ∧
    (∀ a ∈ v, (a.1, -a.2) ∈ v) ∧
    (∀ a ∈ v, ∀ b ∈ v, euclid a b < 1) ∧
    (∀ e ∈ polygonEdges v, ∀ p ∈ v, p = e.1 ∨ p = e.2 ∨ 0 < side e.1 e.2 p) ∧
    256 * Real.sin (Real.pi / 256) - polygonLength v < (3942892261996575 : ℝ) / 10^59 := by
  dsimp only
  constructor
  · intro p hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    refine ⟨(q.1 : ℤ) - D, (q.2 : ℤ) - D, ?_⟩
    simp only [coord, D, Int.cast_sub, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
    apply Prod.ext <;> dsimp only <;> ring
  obtain ⟨hs,hg⟩ := witness_gap
  obtain ⟨hl,hn,hd,ho⟩ := hs
  refine ⟨(List.length_map coord).trans hl, hn.map coord_inj,
    reflection _ reflect_pass, ?_, ?_, by rwa [length_map]⟩
  · intro a ha b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    rw [length_eq, div_lt_iff₀ scale_pos, one_mul, Real.sqrt_lt' scale_pos, pow_two]
    exact_mod_cast hd p hp q hq
  · rw [edges_map]
    intro e he a ha
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    rcases ho f hf p hp with h | h | h
    · exact Or.inl (congrArg coord h)
    · exact Or.inr (Or.inl (congrArg coord h))
    · right; right
      change 0 < side (coord f.1) (coord f.2) (coord p)
      rw [side_eq]
      exact div_pos (sub_pos.mpr (by exact_mod_cast h)) (pow_pos scale_pos _)

end SmallPolygon

end

end Papers.rational_128_gon
