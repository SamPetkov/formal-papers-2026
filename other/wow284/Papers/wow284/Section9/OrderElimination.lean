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
Arithmetic supplement to the diameter-three argument in Section 9.
Here b = n - 1, d = maximum degree, and t = maximum degree of an
endpoint of a distance-three pair. The graph-theoretic hypotheses
and Rayleigh inequalities are derived in the manuscript.
No Mathlib, project imports, or native_decide are needed.
-/

namespace Papers.wow284

@[expose] public section

namespace OrderElimination

private def upper (d t : Nat) : Nat := min 22 (d*d - (d-t)*(d-t))

-- b > d (2 + sqrt (1+t)), after subtracting 2d and squaring.
private def clears (b d t : Nat) : Prop :=
  (1 + t)*d*d < (b-2*d)*(b-2*d)

private instance (b d t : Nat) : Decidable (clears b d t) := by
  unfold clears
  infer_instance

-- Only 21 choices with d in {4,5,6} and 0 <= t <= 6.
-- In the two surviving cases no smaller b can clear the threshold.
private theorem table :
    ∀ i : Fin 3, ∀ j : Fin 7,
      let d := i.val + 4
      let t := j.val
      let u := upper d t
      1 ≤ t → t ≤ d → clears u d t →
        ((u = 21 ∧ d = 5 ∧ t = 3) ∨ (u = 22 ∧ d = 5 ∧ t = 4)) ∧
        ¬ clears (u-1) d t := by
  decide

private theorem monotone {a b d t : Nat} (h : a ≤ b) (ha : clears a d t) :
    clears b d t := by
  have h' := Nat.sub_le_sub_right h (2*d)
  exact Nat.lt_of_lt_of_le ha (Nat.mul_le_mul h' h')

theorem orderCandidates (b d t : Nat)
    (hn : b ≤ 22) (hd : 4 ≤ d) (hd' : d ≤ 6) (ht : 1 ≤ t) (ht' : t ≤ d)
    (hl : (1+t)*d*d < (b-2*d)*(b-2*d))
    (hu : b + (d-t)*(d-t) ≤ d*d) :
    (b+1 = 22 ∧ d = 5 ∧ t = 3) ∨ (b+1 = 23 ∧ d = 5 ∧ t = 4) := by
  have hb : b ≤ upper d t := by unfold upper; omega
  have row := table ⟨d-4, by omega⟩ ⟨t, by omega⟩
  dsimp only at row
  rw [Nat.sub_add_cancel hd] at row
  obtain ⟨casesAtUpper, prev⟩ := row ht ht' (monotone hb hl)
  have impossible : ¬ b ≤ upper d t - 1 := fun h => prev (monotone h hl)
  omega

-- A degree-five center has total neighbor deficit 26 - n. Its 5 - d
-- neighbors at distance three from a vertex of degree d all have degree
-- at most t, with the stronger bound 3 when d ≤ 3.
theorem lowDegreeEqEndpointCap (n t d : Nat)
    (candidates : (n = 22 ∧ t = 3) ∨ (n = 23 ∧ t = 4))
    (endpoint : d ≤ t)
    (deficit : (5-d)*(5-(if d ≤ 3 then 3 else t)) ≤ 26-n) : d = t := by
  by_cases small : d ≤ 3
  · simp only [small, ↓reduceIte] at deficit
    rcases candidates with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · rcases candidates with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

-- The cubic high-degree subgraph forces even order m. At m = 12
-- equality in every radius-two count would give 2m = 2(22-m).
theorem order22 (m : Nat) (lo : 12 ≤ m) (edges : 2*m ≤ 3*(22-m))
    (parity : m % 2 = 0) : m = 12 ∧ 2*m ≠ 2*(22-m) := by
  omega

-- a,b,c count degree-four vertices with respectively 2,3,4 high
-- neighbors. The first and second moments come from double counting.
theorem order23 (m a b c : Nat)
    (size : m+a+b+c = 23) (edges : 2*a+3*b+4*c = 3*m)
    (moments : 4*a+9*b+16*c = m*(m-2)) (parity : m % 2 = 0) :
    m = 12 ∧ a = 0 ∧ b = 8 ∧ c = 3 := by
  have hm : m = 10 ∨ m = 12 := by omega
  rcases hm with rfl | rfl <;> omega

end OrderElimination

end

end Papers.wow284
