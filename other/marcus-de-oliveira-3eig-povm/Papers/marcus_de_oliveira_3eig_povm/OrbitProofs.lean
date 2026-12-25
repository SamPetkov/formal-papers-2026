module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "The Complete 3 x 3 Three-Outcome POVM Minor Polytope, All (r_1, r_2, r_3) x (N
- 3, 1, 1, 1)
Complex Normal Marcus-de Oliveira Conjecture, and Universal m-Way Projection-DPP Dominance",
Hexagon 2612.01995v1 (2026), https://hexagonmath.org/2612.01995v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/marcus-de-oliveira-3eig-povm-lean/tree/567b8a38ae443b364d07a65a067eb681b2d32572
Changes: ported to Lean 4 v4.37.0 and PaperLib module layout under
Papers.marcus_de_oliveira_3eig_povm,
removed set_option directives, and split large modules to satisfy the 1,500-line file limit.
-/

public import Papers.marcus_de_oliveira_3eig_povm.OrbitProof10

/-!
# 20D moment map, `S₃ × S₃` equivariance, and Theorem 5A (`POVM(3, 3)`)

Assembles all 10 facet orbits via `FM94Certificate` to prove Theorem 5A in weight, convex hull,
and complete polynomial identity forms (`povm3_exists_weights`, `povm3_convex_hull`,
`povm3_poly_identity`).
-/

namespace Papers.marcus_de_oliveira_3eig_povm

@[expose] public section

open scoped Matrix BigOperators ComplexOrder

noncomputable section

namespace POVM3

/-! ### Section 5: 20D Moment Map, `S₃ × S₃` Equivariance, and Theorem 5A (`POVM(3, 3)`) -/

section Theorem5A

/-- The exact 20-dimensional real moment vector of a `3 × 3` POVM `(A, B, I - A - B)`,
matching `FM94Certificate.B2Matrix` row-for-row. -/
def povmMoments (A B : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 20) : ℝ :=
  match i.val with
  | 0  => 1
  | 1  => (B 0 0).re
  | 2  => (A 0 0).re
  | 3  => (B 1 1).re
  | 4  => (A 1 1).re
  | 5  => (B 2 2).re
  | 6  => (A 2 2).re
  | 7  => (det2 (sub2 B 0 1)).re
  | 8  => (m2 (sub2 A 0 1) (sub2 B 0 1)).re
  | 9  => (det2 (sub2 A 0 1)).re
  | 10 => (det2 (sub2 B 0 2)).re
  | 11 => (m2 (sub2 A 0 2) (sub2 B 0 2)).re
  | 12 => (det2 (sub2 A 0 2)).re
  | 13 => (det2 (sub2 B 1 2)).re
  | 14 => (m2 (sub2 A 1 2) (sub2 B 1 2)).re
  | 15 => (det2 (sub2 A 1 2)).re
  | 16 => B.det.re
  | 17 => (m21 B A).re
  | 18 => (m21 A B).re
  | 19 => A.det.re
  | _  => 0

/-- Bundled `3 × 3` complex PSD POVM structure for `S₃ × S₃` group action. -/
structure POVM3Bundle where
  /-- First POVM element. -/
  A : Matrix (Fin 3) (Fin 3) ℂ
  /-- Second POVM element. -/
  B : Matrix (Fin 3) (Fin 3) ℂ
  /-- Third POVM element. -/
  C : Matrix (Fin 3) (Fin 3) ℂ
  /-- Proof that `(A, B, C)` is a `3 × 3` 3-outcome POVM. -/
  valid : IsPOVM3 A B C

/-- Transposition swapping indices `0` and `1` on `Fin 3`. -/
def swap01 : Fin 3 → Fin 3
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 2

/-- Transposition swapping indices `1` and `2` on `Fin 3`. -/
def swap12 : Fin 3 → Fin 3
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1

lemma submatrix_swap01_sum (A B C : Matrix (Fin 3) (Fin 3) ℂ) (h : A + B + C = 1) :
    A.submatrix swap01 swap01 + B.submatrix swap01 swap01 + C.submatrix swap01 swap01 = 1 := by
  ext i j
  have hs := congrFun (congrFun h (swap01 i)) (swap01 j)
  fin_cases i <;> fin_cases j <;> simpa [swap01, Matrix.one_apply] using hs

lemma submatrix_swap12_sum (A B C : Matrix (Fin 3) (Fin 3) ℂ) (h : A + B + C = 1) :
    A.submatrix swap12 swap12 + B.submatrix swap12 swap12 + C.submatrix swap12 swap12 = 1 := by
  ext i j
  have hs := congrFun (congrFun h (swap12 i)) (swap12 j)
  fin_cases i <;> fin_cases j <;> simpa [swap12, Matrix.one_apply] using hs

/-- Action of the 4 `S₃ × S₃` generators on `POVM3Bundle`:
`0 = swap_col01`, `1 = swap_col12`, `2 = swap_pos01`, `3 = swap_pos12`. -/
def actPOVM (g : Fin 4) (P : POVM3Bundle) : POVM3Bundle :=
  match g with
  | ⟨0, _⟩ => ⟨P.B, P.A, P.C, P.valid.2.1, P.valid.1, P.valid.2.2.1,
      by rw [add_comm P.B P.A]; exact P.valid.2.2.2⟩
  | ⟨1, _⟩ => ⟨P.A, P.C, P.B, P.valid.1, P.valid.2.2.1, P.valid.2.1,
      by rw [add_right_comm]; exact P.valid.2.2.2⟩
  | ⟨2, _⟩ => ⟨P.A.submatrix swap01 swap01, P.B.submatrix swap01 swap01,
      P.C.submatrix swap01 swap01,
      P.valid.1.submatrix swap01, P.valid.2.1.submatrix swap01, P.valid.2.2.1.submatrix swap01,
      submatrix_swap01_sum P.A P.B P.C P.valid.2.2.2⟩
  | ⟨3, _⟩ => ⟨P.A.submatrix swap12 swap12, P.B.submatrix swap12 swap12,
      P.C.submatrix swap12 swap12,
      P.valid.1.submatrix swap12, P.valid.2.1.submatrix swap12, P.valid.2.2.1.submatrix swap12,
      submatrix_swap12_sum P.A P.B P.C P.valid.2.2.2⟩

/-- Explicit `dotInt` evaluation helper for a length-20 integer vector on `povmMoments`. -/
lemma dotInt_20_eq (f : List Int) (hf : f.length = 20) (v : Fin 20 → ℝ) :
    FM94.dotInt f (FM94.padFin v) = ∑ i : Fin 20, ((f.getD i.val 0 : Int) : ℝ) * v i := by
  rw [FM94.dotInt_eq_fin_sum hf]
  refine Finset.sum_congr rfl fun i _ => by simp [FM94.padFin, i.isLt]

/-- The 10 analytic orbit formulas evaluated on `(A, B, C)`. -/
def orbitFormula (o : Fin 10) (A B C : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  match o.val with
  | 0 => A.det.re
  | 1 => (det2 (sub2 A 0 1) - A.det).re
  | 2 => (m21 A B).re
  | 3 => (Psi2 C).re
  | 4 => (det2 (sub2 B 0 2) + m2 (sub2 A 0 2) (sub2 B 0 2) - B.det - m21 B A).re
  | 5 => (m2 (sub2 B 0 2) (sub2 C 0 2) + m2 (sub2 B 1 2) (sub2 C 1 2) - m21 B C - m21 C B).re
  | 6 => (m2 (sub2 A 0 2) (sub2 B 0 2)).re
  | 7 => (m111 A B C).re
  | 8 => (Psi0 B + m2 (sub2 B 1 2) (sub2 C 1 2) - m21 C B).re
  | 9 => (Psi0 C + det2 (sub2 B 0 1) + m2 (sub2 B 0 1) (sub2 C 0 1) +
            m2 (sub2 B 1 2) (sub2 C 1 2) - B.det - 2 * m21 B C - m21 C B).re
  | _ => 0

private lemma sum_fin20_of_list {r : List Int}
    {c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 : Int}
    (hr : r = [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9,
      c10, c11, c12, c13, c14, c15, c16, c17, c18, c19])
    (v : Fin 20 → ℝ) :
    ∑ j : Fin 20, ((r.getD j.val 0 : Int) : ℝ) * v j =
      (c0 : ℝ) * v ⟨0, by decide⟩ + (c1 : ℝ) * v ⟨1, by decide⟩ + (c2 : ℝ) * v ⟨2, by decide⟩ +
      (c3 : ℝ) * v ⟨3, by decide⟩ + (c4 : ℝ) * v ⟨4, by decide⟩ + (c5 : ℝ) * v ⟨5, by decide⟩ +
      (c6 : ℝ) * v ⟨6, by decide⟩ + (c7 : ℝ) * v ⟨7, by decide⟩ + (c8 : ℝ) * v ⟨8, by decide⟩ +
      (c9 : ℝ) * v ⟨9, by decide⟩ + (c10 : ℝ) * v ⟨10, by decide⟩ + (c11 : ℝ) * v ⟨11, by decide⟩ +
      (c12 : ℝ) * v ⟨12, by decide⟩ + (c13 : ℝ) * v ⟨13, by decide⟩ +
      (c14 : ℝ) * v ⟨14, by decide⟩ + (c15 : ℝ) * v ⟨15, by decide⟩ +
      (c16 : ℝ) * v ⟨16, by decide⟩ + (c17 : ℝ) * v ⟨17, by decide⟩ +
      (c18 : ℝ) * v ⟨18, by decide⟩ + (c19 : ℝ) * v ⟨19, by decide⟩ := by
  subst hr; rw [sum_fin20]; rfl

/-- Exact match between the 10 `FM94.orbitRepVec` covectors and our 10 analytic orbit formulas! -/
lemma orbitRep_formula_eq (o : Fin 10) (A B C : Matrix (Fin 3) (Fin 3) ℂ) (hsum : A + B + C = 1) :
    FM94.dotInt (FM94.orbitRepVec o) (FM94.padFin (povmMoments A B)) = orbitFormula o A B C := by
  have hC : C = 1 - A - B := by rw [← hsum]; abel
  have hlen : (FM94.orbitRepVec o).length = 20 := by
    have h : ∀ k : Fin 10, (FM94.orbitRepVec k).length = 20 := by decide
    exact h o
  rw [dotInt_20_eq _ hlen]
  fin_cases o <;> dsimp only
  · rw [sum_fin20_of_list
      (by decide : FM94.orbitRepVec ⟨0, _⟩ = [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1])]
    simp [povmMoments, orbitFormula]
  · rw [sum_fin20_of_list
      (by decide : FM94.orbitRepVec ⟨1, _⟩ = [0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,-1])]
    simp [povmMoments, orbitFormula]; ring
  · rw [sum_fin20_of_list
      (by decide : FM94.orbitRepVec ⟨2, _⟩ = [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0])]
    simp [povmMoments, orbitFormula]
  · rw [sum_fin20_of_list
      (by decide : FM94.orbitRepVec ⟨3, _⟩ = [0,0,0,0,0,0,0,1,1,1,0,0,0,0,0,0,-1,-1,-1,-1]), hC]
    have hcomplex :
        det2 (sub2 B 0 1) + m2 (sub2 A 0 1) (sub2 B 0 1) + det2 (sub2 A 0 1) -
          B.det - m21 B A - m21 A B - A.det = Psi2 (1 - A - B) := by
      simp only [Psi2, det2, m2, sub2, m21, Matrix.det_fin_three,
        Matrix.sub_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.reduceEq, ↓reduceIte]
      ring
    have hre := congrArg Complex.re hcomplex
    simp only [povmMoments, orbitFormula, Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul,
      one_mul, neg_mul, add_zero, zero_add, Complex.add_re, Complex.sub_re] at hre ⊢
    linarith only [hre]
  · rw [sum_fin20_of_list
      (by decide : FM94.orbitRepVec ⟨4, _⟩ = [0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,-1,-1,0,0])]
    simp [povmMoments, orbitFormula]; ring
  · rw [sum_fin20_of_list
      (by decide : FM94.orbitRepVec ⟨5, _⟩ = [0,0,0,0,0,1,0,1,1,0,-1,0,0,-1,0,0,0,-1,-1,0]), hC]
    have hcomplex :
        B 2 2 + det2 (sub2 B 0 1) + m2 (sub2 A 0 1) (sub2 B 0 1) - det2 (sub2 B 0 2) -
          det2 (sub2 B 1 2) - m21 B A - m21 A B =
        m2 (sub2 B 0 2) (sub2 (1 - A - B) 0 2) + m2 (sub2 B 1 2) (sub2 (1 - A - B) 1 2) -
          m21 B (1 - A - B) - m21 (1 - A - B) B := by
      simp only [det2, m2, sub2, m21, Matrix.sub_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.reduceEq, ↓reduceIte]
      ring
    have hre := congrArg Complex.re hcomplex
    simp only [povmMoments, orbitFormula, Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul,
      one_mul, neg_mul, add_zero, zero_add, Complex.add_re, Complex.sub_re] at hre ⊢
    linarith only [hre]
  · rw [sum_fin20_of_list
      (by decide : FM94.orbitRepVec ⟨6, _⟩ = [0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0])]
    simp [povmMoments, orbitFormula]
  · rw [sum_fin20_of_list
      (by decide : FM94.orbitRepVec ⟨7, _⟩ = [0,0,0,0,0,0,0,0,1,0,0,1,0,0,1,0,0,-2,-2,0]), hC]
    have hcomplex :
        m2 (sub2 A 0 1) (sub2 B 0 1) + m2 (sub2 A 0 2) (sub2 B 0 2) + m2 (sub2 A 1 2) (sub2 B 1 2) -
          2 * m21 B A - 2 * m21 A B = m111 A B (1 - A - B) := by
      have hsum1 : A + B + (1 - A - B) = 1 := by abel
      have hAC : A + (1 - A - B) = 1 - B := by abel
      have hBC : B + (1 - A - B) = 1 - A := by abel
      simp only [m111, hsum1, hAC, hBC, Matrix.det_one, m2, sub2, m21, Matrix.det_fin_three,
        Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.reduceEq, ↓reduceIte]
      ring
    have hre := congrArg Complex.re hcomplex
    simp only [povmMoments, orbitFormula, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
      zero_mul, one_mul, neg_mul, add_zero, zero_add, Complex.add_re, Complex.sub_re,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, sub_zero] at hre ⊢
    linarith only [hre]
  · rw [sum_fin20_of_list
      (by decide : FM94.orbitRepVec ⟨8, _⟩ = [0,0,0,0,0,0,0,1,1,0,1,1,0,0,0,0,-2,-2,-1,0]), hC]
    have hcomplex :
        det2 (sub2 B 0 1) + m2 (sub2 A 0 1) (sub2 B 0 1) + det2 (sub2 B 0 2) +
          m2 (sub2 A 0 2) (sub2 B 0 2) - 2 * B.det - 2 * m21 B A - m21 A B =
        Psi0 B + m2 (sub2 B 1 2) (sub2 (1 - A - B) 1 2) - m21 (1 - A - B) B := by
      simp only [Psi0, det2, m2, sub2, m21, Matrix.det_fin_three,
        Matrix.sub_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.reduceEq, ↓reduceIte]
      ring
    have hre := congrArg Complex.re hcomplex
    simp only [povmMoments, orbitFormula, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
      zero_mul, one_mul, neg_mul, add_zero, zero_add, Complex.add_re, Complex.sub_re,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, sub_zero] at hre ⊢
    linarith only [hre]
  · rw [sum_fin20_of_list
      (by decide : FM94.orbitRepVec ⟨9, _⟩ = [0,0,0,1,0,0,0,-1,0,0,0,1,0,-1,1,1,1,-1,-2,-1]), hC]
    have hcomplex :
        B 1 1 - det2 (sub2 B 0 1) + m2 (sub2 A 0 2) (sub2 B 0 2) - det2 (sub2 B 1 2) +
          m2 (sub2 A 1 2) (sub2 B 1 2) + det2 (sub2 A 1 2) + B.det - m21 B A - 2 * m21 A B - A.det =
        Psi0 (1 - A - B) + det2 (sub2 B 0 1) + m2 (sub2 B 0 1) (sub2 (1 - A - B) 0 1) +
          m2 (sub2 B 1 2) (sub2 (1 - A - B) 1 2) - B.det -
            2 * m21 B (1 - A - B) - m21 (1 - A - B) B := by
      simp only [Psi0, det2, m2, sub2, m21, Matrix.det_fin_three,
        Matrix.sub_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.reduceEq, ↓reduceIte]
      ring
    have hre := congrArg Complex.re hcomplex
    simp only [povmMoments, orbitFormula, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
      zero_mul, one_mul, neg_mul, add_zero, zero_add, Complex.add_re, Complex.sub_re,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, sub_zero] at hre ⊢
    linarith only [hre]

/-- All 10 orbit representatives are nonnegative on EVERY `3 × 3` complex PSD POVM (including
singular and rank-deficient boundary cases via `ε → 0⁺`!). -/
theorem orbitRep_nonneg (o : Fin 10) (P : POVM3Bundle) :
    0 ≤ FM94.dotInt (FM94.orbitRepVec o) (FM94.padFin (povmMoments P.A P.B)) := by
  let F : ℝ → ℝ := fun t =>
    FM94.dotInt (FM94.orbitRepVec o)
      (FM94.padFin (povmMoments (perturbMat P.A t) (perturbMat P.B t)))
  have hF0 : F 0 = FM94.dotInt (FM94.orbitRepVec o) (FM94.padFin (povmMoments P.A P.B)) := by
    simp [F, perturbMat_zero]
  rw [← hF0]
  refine nonneg_of_strict_tendsto ?_ ?_
  · have hlen : (FM94.orbitRepVec o).length = 20 := by
      have h : ∀ k : Fin 10, (FM94.orbitRepVec k).length = 20 := by decide
      exact h o
    have hF_sum : F = fun t => ∑ i : Fin 20, (((FM94.orbitRepVec o).getD i.val 0 : Int) : ℝ) *
        povmMoments (perturbMat P.A t) (perturbMat P.B t) i := by
      funext t; exact dotInt_20_eq _ hlen _
    rw [hF_sum]
    have hmat : ∀ (M : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3),
        Continuous (fun t : ℝ => perturbMat M t i j) := by
      intro M i j
      simp only [perturbMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact Continuous.add
        (Continuous.mul (Complex.continuous_ofReal.comp
          (continuous_const.sub continuous_id)) continuous_const)
        (Continuous.mul (Complex.continuous_ofReal.comp
          (continuous_id.div_const 3)) continuous_const)
    refine continuous_finsetSum _ fun i _ => Continuous.mul continuous_const ?_
    fin_cases i <;> dsimp only <;>
      simp only [povmMoments, det2, m2, sub2, m21, Matrix.det_fin_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      fun_prop (disch := intro; exact hmat _ _ _)
  · intro t ht0 ht1
    have hst := perturbPOVM_strict P.valid ht0 ht1
    change 0 ≤ FM94.dotInt (FM94.orbitRepVec o)
      (FM94.padFin (povmMoments (perturbMat P.A t) (perturbMat P.B t)))
    rw [orbitRep_formula_eq o _ _ (perturbMat P.C t) hst.2.2.2]
    fin_cases o <;> dsimp only [orbitFormula]
    · exact orbit1_strict hst
    · exact orbit2_strict hst
    · exact orbit3_strict hst
    · exact orbit4_strict hst
    · exact orbit5_strict hst
    · exact orbit6_strict hst
    · exact orbit7_strict hst
    · exact orbit8_strict hst
    · exact orbit9_strict hst
    · exact orbit10_strict hst

private def gen0Perm : Fin 20 → Fin 20 :=
  ![0, 2, 1, 4, 3, 6, 5, 9, 8, 7, 12, 11, 10, 15, 14, 13, 19, 18, 17, 16]

private def gen2Perm : Fin 20 → Fin 20 :=
  ![0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 13, 14, 15, 10, 11, 12, 16, 17, 18, 19]

private def gen3Perm : Fin 20 → Fin 20 :=
  ![0, 1, 2, 5, 6, 3, 4, 10, 11, 12, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19]

private lemma gen0_is_perm : ∀ i j : Fin 20,
    (FM94.genMat0.getD i.val []).getD j.val 0 = if j = gen0Perm i then 1 else 0 := by decide

private lemma gen2_is_perm : ∀ i j : Fin 20,
    (FM94.genMat2.getD i.val []).getD j.val 0 = if j = gen2Perm i then 1 else 0 := by decide

private lemma gen3_is_perm : ∀ i j : Fin 20,
    (FM94.genMat3.getD i.val []).getD j.val 0 = if j = gen3Perm i then 1 else 0 := by decide

private lemma sum_perm_row (p : Fin 20 → Fin 20) (M : List (List Int))
    (h : ∀ i j : Fin 20, (M.getD i.val []).getD j.val 0 = if j = p i then 1 else 0)
    (v : Fin 20 → ℝ) (i : Fin 20) :
    ∑ j : Fin 20, (((M.getD i.val []).getD j.val 0 : Int) : ℝ) * v j = v (p i) := by
  have heq : ∀ j : Fin 20, (((M.getD i.val []).getD j.val 0 : Int) : ℝ) * v j =
      if j = p i then v j else 0 := fun j => by
    rw [h i j]; split_ifs <;> simp
  simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma povmMoments_act0 (P : POVM3Bundle) (i : Fin 20) :
    povmMoments P.B P.A i =
      ∑ j : Fin 20, (((FM94.genMat0.getD i.val []).getD j.val 0 : Int) : ℝ) *
        povmMoments P.A P.B j := by
  rw [sum_perm_row gen0Perm FM94.genMat0 gen0_is_perm]
  fin_cases i <;>
    dsimp only [gen0Perm, povmMoments, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_succ, Matrix.cons_val_fin_one] <;>
    try rfl
  all_goals
    apply congrArg Complex.re
    simp only [m2, sub2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring

private lemma povmMoments_act1 (P : POVM3Bundle) (i : Fin 20) :
    povmMoments P.A P.C i =
      ∑ j : Fin 20, (((FM94.genMat1.getD i.val []).getD j.val 0 : Int) : ℝ) *
        povmMoments P.A P.B j := by
  have hC : P.C = 1 - P.A - P.B := by rw [← P.valid.2.2.2]; abel
  fin_cases i <;> dsimp only
  · rw [sum_fin20_of_list
      (by decide : FM94.genMat1.getD 0 [] = [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])]
    simp [povmMoments]
  · rw [sum_fin20_of_list
      (by decide : FM94.genMat1.getD 1 [] = [1,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]), hC]
    simp [povmMoments]; ring
  · rw [sum_fin20_of_list
      (by decide : FM94.genMat1.getD 2 [] = [0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])]
    simp [povmMoments]
  · rw [sum_fin20_of_list
      (by decide : FM94.genMat1.getD 3 [] = [1,0,0,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]), hC]
    simp [povmMoments]; ring
  · rw [sum_fin20_of_list
      (by decide : FM94.genMat1.getD 4 [] = [0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])]
    simp [povmMoments]
  · rw [sum_fin20_of_list
      (by decide : FM94.genMat1.getD 5 [] = [1,0,0,0,0,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0]), hC]
    simp [povmMoments]; ring
  · rw [sum_fin20_of_list
      (by decide : FM94.genMat1.getD 6 [] = [0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0])]
    simp [povmMoments]
  · rw [sum_fin20_of_list
      (by decide : FM94.genMat1.getD 7 [] = [1,-1,-1,-1,-1,0,0,1,1,1,0,0,0,0,0,0,0,0,0,0]), hC]
    have hc : det2 (sub2 (1 - P.A - P.B) 0 1) =
        1 - P.B 0 0 - P.A 0 0 - P.B 1 1 - P.A 1 1 + det2 (sub2 P.B 0 1) +
          m2 (sub2 P.A 0 1) (sub2 P.B 0 1) + det2 (sub2 P.A 0 1) := by
      simp only [det2, m2, sub2, Matrix.sub_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.reduceEq, ↓reduceIte]
      ring
    have hr := congrArg Complex.re hc
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re] at hr
    simp only [povmMoments, Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, one_mul,
      neg_mul, add_zero]; linarith
  · rw [sum_fin20_of_list
      (by decide : FM94.genMat1.getD 8 [] = [0,0,1,0,1,0,0,0,-1,-2,0,0,0,0,0,0,0,0,0,0]), hC]
    have hc : m2 (sub2 P.A 0 1) (sub2 (1 - P.A - P.B) 0 1) =
        P.A 0 0 + P.A 1 1 - m2 (sub2 P.A 0 1) (sub2 P.B 0 1) - 2 * det2 (sub2 P.A 0 1) := by
      simp only [det2, m2, sub2, Matrix.sub_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.reduceEq, ↓reduceIte]
      ring
    have hr := congrArg Complex.re hc
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero] at hr
    simp only [povmMoments, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul,
      one_mul, neg_mul, add_zero, zero_add]; linarith
  · rw [sum_fin20_of_list
      (by decide : FM94.genMat1.getD 9 [] = [0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0])]
    simp [povmMoments]
  · rw [sum_fin20_of_list
      (by decide : FM94.genMat1.getD 10 [] = [1,-1,-1,0,0,-1,-1,0,0,0,1,1,1,0,0,0,0,0,0,0]), hC]
    have hc : det2 (sub2 (1 - P.A - P.B) 0 2) =
        1 - P.B 0 0 - P.A 0 0 - P.B 2 2 - P.A 2 2 + det2 (sub2 P.B 0 2) +
          m2 (sub2 P.A 0 2) (sub2 P.B 0 2) + det2 (sub2 P.A 0 2) := by
      simp only [det2, m2, sub2, Matrix.sub_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.reduceEq, ↓reduceIte]
      ring
    have hr := congrArg Complex.re hc
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re] at hr
    simp only [povmMoments, Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, one_mul,
      neg_mul, add_zero]; linarith
  · rw [sum_fin20_of_list
      (by decide : FM94.genMat1.getD 11 [] = [0,0,1,0,0,0,1,0,0,0,0,-1,-2,0,0,0,0,0,0,0]), hC]
    have hc : m2 (sub2 P.A 0 2) (sub2 (1 - P.A - P.B) 0 2) =
        P.A 0 0 + P.A 2 2 - m2 (sub2 P.A 0 2) (sub2 P.B 0 2) - 2 * det2 (sub2 P.A 0 2) := by
      simp only [det2, m2, sub2, Matrix.sub_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.reduceEq, ↓reduceIte]
      ring
    have hr := congrArg Complex.re hc
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero] at hr
    simp only [povmMoments, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul,
      one_mul, neg_mul, add_zero, zero_add]; linarith
  · rw [sum_fin20_of_list
      (by decide : FM94.genMat1.getD 12 [] = [0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0])]
    simp [povmMoments]
  · rw [sum_fin20_of_list
      (by decide : FM94.genMat1.getD 13 [] = [1,0,0,-1,-1,-1,-1,0,0,0,0,0,0,1,1,1,0,0,0,0]), hC]
    have hc : det2 (sub2 (1 - P.A - P.B) 1 2) =
        1 - P.B 1 1 - P.A 1 1 - P.B 2 2 - P.A 2 2 + det2 (sub2 P.B 1 2) +
          m2 (sub2 P.A 1 2) (sub2 P.B 1 2) + det2 (sub2 P.A 1 2) := by
      simp only [det2, m2, sub2, Matrix.sub_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.reduceEq, ↓reduceIte]
      ring
    have hr := congrArg Complex.re hc
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re] at hr
    simp only [povmMoments, Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, one_mul,
      neg_mul, add_zero]; linarith
  · rw [sum_fin20_of_list
      (by decide : FM94.genMat1.getD 14 [] = [0,0,0,0,1,0,1,0,0,0,0,0,0,0,-1,-2,0,0,0,0]), hC]
    have hc : m2 (sub2 P.A 1 2) (sub2 (1 - P.A - P.B) 1 2) =
        P.A 1 1 + P.A 2 2 - m2 (sub2 P.A 1 2) (sub2 P.B 1 2) - 2 * det2 (sub2 P.A 1 2) := by
      simp only [det2, m2, sub2, Matrix.sub_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.reduceEq, ↓reduceIte]
      ring
    have hr := congrArg Complex.re hc
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero] at hr
    simp only [povmMoments, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul,
      one_mul, neg_mul, add_zero, zero_add]; linarith
  · rw [sum_fin20_of_list
      (by decide : FM94.genMat1.getD 15 [] = [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0])]
    simp [povmMoments]
  · rw [sum_fin20_of_list
      (by decide : FM94.genMat1.getD 16 [] =
        [1,-1,-1,-1,-1,-1,-1,1,1,1,1,1,1,1,1,1,-1,-1,-1,-1]), hC]
    have hc : (1 - P.A - P.B).det =
        1 - P.B 0 0 - P.A 0 0 - P.B 1 1 - P.A 1 1 - P.B 2 2 - P.A 2 2 +
        det2 (sub2 P.B 0 1) + m2 (sub2 P.A 0 1) (sub2 P.B 0 1) + det2 (sub2 P.A 0 1) +
        det2 (sub2 P.B 0 2) + m2 (sub2 P.A 0 2) (sub2 P.B 0 2) + det2 (sub2 P.A 0 2) +
        det2 (sub2 P.B 1 2) + m2 (sub2 P.A 1 2) (sub2 P.B 1 2) + det2 (sub2 P.A 1 2) -
        P.B.det - m21 P.B P.A - m21 P.A P.B - P.A.det := by
      simp only [det2, m2, sub2, m21, Matrix.det_fin_three, Matrix.sub_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.reduceEq, ↓reduceIte]
      ring
    have hr := congrArg Complex.re hc
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re] at hr
    simp only [povmMoments, Int.cast_one, Int.cast_neg, one_mul, neg_mul]; linarith
  · rw [sum_fin20_of_list
      (by decide : FM94.genMat1.getD 17 [] = [0,0,1,0,1,0,1,0,-1,-2,0,-1,-2,0,-1,-2,0,1,2,3]), hC]
    have hc : m21 (1 - P.A - P.B) P.A =
        P.A 0 0 + P.A 1 1 + P.A 2 2 -
        m2 (sub2 P.A 0 1) (sub2 P.B 0 1) - 2 * det2 (sub2 P.A 0 1) -
        m2 (sub2 P.A 0 2) (sub2 P.B 0 2) - 2 * det2 (sub2 P.A 0 2) -
        m2 (sub2 P.A 1 2) (sub2 P.B 1 2) - 2 * det2 (sub2 P.A 1 2) +
        m21 P.B P.A + 2 * m21 P.A P.B + 3 * P.A.det := by
      simp only [det2, m2, sub2, m21, Matrix.det_fin_three, Matrix.sub_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.reduceEq, ↓reduceIte]
      ring
    have hr := congrArg Complex.re hc
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero] at hr
    simp only [povmMoments, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul,
      one_mul, neg_mul, add_zero, zero_add]; linarith
  · rw [sum_fin20_of_list
      (by decide : FM94.genMat1.getD 18 [] = [0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,1,0,0,-1,-3]), hC]
    have hc : m21 P.A (1 - P.A - P.B) =
        det2 (sub2 P.A 0 1) + det2 (sub2 P.A 0 2) + det2 (sub2 P.A 1 2) -
        m21 P.A P.B - 3 * P.A.det := by
      simp only [det2, sub2, m21, Matrix.det_fin_three, Matrix.sub_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.reduceEq, ↓reduceIte]
      ring
    have hr := congrArg Complex.re hc
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero] at hr
    simp only [povmMoments, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul,
      one_mul, neg_mul, add_zero, zero_add]; linarith
  · rw [sum_fin20_of_list
      (by decide : FM94.genMat1.getD 19 [] = [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1])]
    simp [povmMoments]

private lemma povmMoments_act2 (P : POVM3Bundle) (i : Fin 20) :
    povmMoments (P.A.submatrix swap01 swap01) (P.B.submatrix swap01 swap01) i =
      ∑ j : Fin 20, (((FM94.genMat2.getD i.val []).getD j.val 0 : Int) : ℝ) *
        povmMoments P.A P.B j := by
  rw [sum_perm_row gen2Perm FM94.genMat2 gen2_is_perm]
  fin_cases i <;>
    dsimp only [gen2Perm, povmMoments, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_succ, Matrix.cons_val_fin_one] <;>
    try rfl
  all_goals
    apply congrArg Complex.re
    simp only [det2, m2, sub2, m21, swap01, Matrix.det_fin_three, Matrix.submatrix_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

private lemma povmMoments_act3 (P : POVM3Bundle) (i : Fin 20) :
    povmMoments (P.A.submatrix swap12 swap12) (P.B.submatrix swap12 swap12) i =
      ∑ j : Fin 20, (((FM94.genMat3.getD i.val []).getD j.val 0 : Int) : ℝ) *
        povmMoments P.A P.B j := by
  rw [sum_perm_row gen3Perm FM94.genMat3 gen3_is_perm]
  fin_cases i <;>
    dsimp only [gen3Perm, povmMoments, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_succ, Matrix.cons_val_fin_one] <;>
    try rfl
  all_goals
    apply congrArg Complex.re
    simp only [det2, m2, sub2, m21, swap12, Matrix.det_fin_three, Matrix.submatrix_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

/-- Exact `S₃ × S₃` linear equivariance of `povmMoments` for all 4 generators! -/
theorem povmMoments_act (g : Fin 4) (P : POVM3Bundle) (i : Fin 20) :
    povmMoments (actPOVM g P).A (actPOVM g P).B i =
      ∑ j : Fin 20, ((((FM94.genMat g).getD i.val []).getD j.val 0 : Int) : ℝ) *
        povmMoments P.A P.B j := by
  fin_cases g <;> dsimp only [FM94.genMat, actPOVM]
  · exact povmMoments_act0 P i
  · exact povmMoments_act1 P i
  · exact povmMoments_act2 P i
  · exact povmMoments_act3 P i

/-- **Theorem 5A (Weight Form):** Every `3 × 3` complex PSD 3-outcome POVM `(A, B, C)` admits
nonnegative weights `W : Fin 27 → ℝ` summing to `1` reproducing `povmMoments A B`. -/
theorem povm3_exists_weights {A B C : Matrix (Fin 3) (Fin 3) ℂ} (h : IsPOVM3 A B C) :
    ∃ W : Fin 27 → ℝ, (∀ c, 0 ≤ W c) ∧ (∑ c : Fin 27, W c = 1) ∧
      ∀ r : Fin 20, ∑ c : Fin 27, (FM94.B2Entry r c : ℝ) * W c = povmMoments A B r := by
  let P : POVM3Bundle := ⟨A, B, C, h⟩
  have h94 : ∀ f ∈ FM94.R7, 0 ≤ FM94.dotInt f (FM94.padFin (povmMoments A B)) :=
    FM94.all94_of_10_orbits (fun Q => povmMoments Q.A Q.B) actPOVM povmMoments_act orbitRep_nonneg P
  obtain ⟨W, hW_nn, hW_eq⟩ := FM94.exists_weights_of_facets94 (povmMoments A B) h94
  refine ⟨W, hW_nn, ?_, hW_eq⟩
  have h0 := hW_eq 0
  have hb0 : ∀ c : Fin 27, FM94.B2Entry 0 c = 1 := by decide
  simpa [hb0, povmMoments] using h0

/-- **Theorem 5A (Convex Hull Form):** For every `3 × 3` complex PSD 3-outcome POVM `(A, B, C)`,
its 20D moment vector lies in `convexHull ℝ` of the 27 diagonal coloring vertices. -/
theorem povm3_convex_hull {A B C : Matrix (Fin 3) (Fin 3) ℂ} (h : IsPOVM3 A B C) :
    povmMoments A B ∈ convexHull ℝ
      { v : Fin 20 → ℝ | ∃ c : Fin 27, v = fun r => (FM94.B2Entry r c : ℝ) } := by
  obtain ⟨W, hW_nn, hW_sum, hW_eq⟩ := povm3_exists_weights h
  rw [convexHull_eq]
  refine ⟨Fin 27, Finset.univ, W, fun c r => (FM94.B2Entry r c : ℝ),
    fun c _ => hW_nn c, hW_sum, fun c _ => ⟨c, rfl⟩, ?_⟩
  funext r
  simp only [Finset.centerMass, hW_sum, inv_one, one_mul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [← hW_eq r]
  refine Finset.sum_congr rfl fun c _ => mul_comm (W c) _

/-- Canonical bijection between `Fin 27` and colorings `Fin 3 → Fin 3` (lexicographic order). -/
def idxToColor (k : Fin 27) : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨k.val / 9, by omega⟩
  | ⟨1, _⟩ => ⟨(k.val / 3) % 3, by omega⟩
  | ⟨2, _⟩ => ⟨k.val % 3, by omega⟩

/-- Lexicographic encoding of a coloring `Fin 3 → Fin 3` as an index in `Fin 27`. -/
def colorToIdx (c : Fin 3 → Fin 3) : Fin 27 :=
  ⟨9 * (c 0).val + 3 * (c 1).val + (c 2).val, by
    have h0 := (c 0).isLt; have h1 := (c 1).isLt; have h2 := (c 2).isLt; omega⟩

/-- Equivalence between colorings `Fin 3 → Fin 3` and indices `Fin 27`. -/
def colorEquiv : (Fin 3 → Fin 3) ≃ Fin 27 where
  toFun := colorToIdx
  invFun := idxToColor
  left_inv c := by
    funext i
    have h0 := (c 0).isLt; have h1 := (c 1).isLt; have h2 := (c 2).isLt
    fin_cases i <;> (apply Fin.ext; simp [idxToColor, colorToIdx]; omega)
  right_inv k := by
    apply Fin.ext; have hk := k.isLt; simp [idxToColor, colorToIdx]; omega

/-- The 20 monomials in `(x, y, β₀, β₁, β₂)` corresponding to the 20 rows of `B2Matrix`. -/
def povmMonom (x y : ℂ) (β : Fin 3 → ℂ) (i : Fin 20) : ℂ :=
  match i.val with
  | 0  => β 0 * β 1 * β 2
  | 1  => y * β 1 * β 2
  | 2  => x * β 1 * β 2
  | 3  => y * β 0 * β 2
  | 4  => x * β 0 * β 2
  | 5  => y * β 0 * β 1
  | 6  => x * β 0 * β 1
  | 7  => y ^ 2 * β 2
  | 8  => x * y * β 2
  | 9  => x ^ 2 * β 2
  | 10 => y ^ 2 * β 1
  | 11 => x * y * β 1
  | 12 => x ^ 2 * β 1
  | 13 => y ^ 2 * β 0
  | 14 => x * y * β 0
  | 15 => x ^ 2 * β 0
  | 16 => y ^ 3
  | 17 => x * y ^ 2
  | 18 => x ^ 2 * y
  | 19 => x ^ 3
  | _  => 0

lemma det_elim2_expand {A B : Matrix (Fin 3) (Fin 3) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (x y : ℂ) (β : Fin 3 → ℂ) :
    (x • A + y • B + Matrix.diagonal β).det =
      ∑ r : Fin 20, (povmMoments A B r : ℂ) * povmMonom x y β r := by
  have hsubA01 : (sub2 A 0 1).IsHermitian := by rw [sub2_eq_submatrix]; exact hA.submatrix ![0, 1]
  have hsubB01 : (sub2 B 0 1).IsHermitian := by rw [sub2_eq_submatrix]; exact hB.submatrix ![0, 1]
  have hsubA02 : (sub2 A 0 2).IsHermitian := by rw [sub2_eq_submatrix]; exact hA.submatrix ![0, 2]
  have hsubB02 : (sub2 B 0 2).IsHermitian := by rw [sub2_eq_submatrix]; exact hB.submatrix ![0, 2]
  have hsubA12 : (sub2 A 1 2).IsHermitian := by rw [sub2_eq_submatrix]; exact hA.submatrix ![1, 2]
  have hsubB12 : (sub2 B 1 2).IsHermitian := by rw [sub2_eq_submatrix]; exact hB.submatrix ![1, 2]
  rw [sum_fin20]
  dsimp only [povmMoments, povmMonom]
  simp only [Complex.ofReal_one,
    herm_diag_ofReal hA, herm_diag_ofReal hB,
    herm2_det2_ofReal hsubA01, herm2_det2_ofReal hsubB01,
    herm2_det2_ofReal hsubA02, herm2_det2_ofReal hsubB02,
    herm2_det2_ofReal hsubA12, herm2_det2_ofReal hsubB12,
    herm2_m2_ofReal hsubA01 hsubB01, herm2_m2_ofReal hsubA02 hsubB02,
    herm2_m2_ofReal hsubA12 hsubB12,
    herm3_det_ofReal hA, herm3_det_ofReal hB,
    herm3_m21_ofReal hA hB, herm3_m21_ofReal hB hA]
  simp only [Matrix.det_fin_three, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
    smul_eq_mul, det2, m2, sub2, m21, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.reduceEq, ↓reduceIte]
  ring

private def ind0 (b : Fin 3) : Int := if b = 0 then 1 else 0
private def ind1 (b : Fin 3) : Int := if b = 1 then 1 else 0

private def B2Poly (r : Fin 20) (c : Fin 3 → Fin 3) : Int :=
  match r.val with
  | 0  => 1
  | 1  => ind1 (c 0)
  | 2  => ind0 (c 0)
  | 3  => ind1 (c 1)
  | 4  => ind0 (c 1)
  | 5  => ind1 (c 2)
  | 6  => ind0 (c 2)
  | 7  => ind1 (c 0) * ind1 (c 1)
  | 8  => ind0 (c 0) * ind1 (c 1) + ind1 (c 0) * ind0 (c 1)
  | 9  => ind0 (c 0) * ind0 (c 1)
  | 10 => ind1 (c 0) * ind1 (c 2)
  | 11 => ind0 (c 0) * ind1 (c 2) + ind1 (c 0) * ind0 (c 2)
  | 12 => ind0 (c 0) * ind0 (c 2)
  | 13 => ind1 (c 1) * ind1 (c 2)
  | 14 => ind0 (c 1) * ind1 (c 2) + ind1 (c 1) * ind0 (c 2)
  | 15 => ind0 (c 1) * ind0 (c 2)
  | 16 => ind1 (c 0) * ind1 (c 1) * ind1 (c 2)
  | 17 => ind0 (c 0) * ind1 (c 1) * ind1 (c 2) + ind1 (c 0) * ind0 (c 1) * ind1 (c 2) +
          ind1 (c 0) * ind1 (c 1) * ind0 (c 2)
  | 18 => ind0 (c 0) * ind0 (c 1) * ind1 (c 2) + ind0 (c 0) * ind1 (c 1) * ind0 (c 2) +
          ind1 (c 0) * ind0 (c 1) * ind0 (c 2)
  | 19 => ind0 (c 0) * ind0 (c 1) * ind0 (c 2)
  | _  => 0

private lemma B2Entry_eq_poly : ∀ (r : Fin 20) (k : Fin 27),
    FM94.B2Entry r k = B2Poly r (idxToColor k) := by decide

lemma coloring_prod_elim2 (k : Fin 27) (x y : ℂ) (β : Fin 3 → ℂ) :
    let xvec : Fin 3 → ℂ := ![x, y, 0]
    ∏ j : Fin 3, (xvec (idxToColor k j) + β j) =
      ∑ r : Fin 20, ((FM94.B2Entry r k : Int) : ℂ) * povmMonom x y β r := by
  intro xvec
  have hx : ∀ b : Fin 3, xvec b = x * ((ind0 b : Int) : ℂ) + y * ((ind1 b : Int) : ℂ) := by
    intro b; fin_cases b <;> simp [xvec, ind0, ind1]
  simp_rw [B2Entry_eq_poly]
  rw [sum_fin20, Fin.prod_univ_three, hx, hx, hx]
  dsimp only [B2Poly, povmMonom]
  push_cast
  ring

/-- **Theorem 5A (Complete `POVM(3, 3)` Polynomial Identity Form):**
For EVERY `3 × 3` complex PSD 3-outcome POVM `(A, B, C)` (`A, B, C ≽ 0`, `A + B + C = I₃`),
there exist nonnegative probability weights `W : (Fin 3 → Fin 3) → ℝ` (`W ≥ 0`, `∑ W = 1`)
such that identically for ALL `(x₀, x₁, x₂, β₀, β₁, β₂) ∈ ℂ⁶`:
`det(x₀ A + x₁ B + x₂ C + diag(β₀, β₁, β₂)) = ∑_{c ∈ {0,1,2}³} W(c) ∏_{j=0}^2 (x_{c(j)} + β_j)`. -/
theorem povm3_poly_identity {A B C : Matrix (Fin 3) (Fin 3) ℂ} (h : IsPOVM3 A B C) :
    ∃ W : (Fin 3 → Fin 3) → ℝ, (∀ c, 0 ≤ W c) ∧ (∑ c : Fin 3 → Fin 3, W c = 1) ∧
      ∀ (x β : Fin 3 → ℂ),
        (x 0 • A + x 1 • B + x 2 • C + Matrix.diagonal β).det =
          ∑ c : Fin 3 → Fin 3, (W c : ℂ) * ∏ j : Fin 3, (x (c j) + β j) := by
  obtain ⟨Widx, hW_nn, hW_sum, hW_eq⟩ := povm3_exists_weights h
  let W : (Fin 3 → Fin 3) → ℝ := fun c => Widx (colorEquiv c)
  refine ⟨W, fun c => hW_nn _, ?_, ?_⟩
  · simpa [W] using (Equiv.sum_comp colorEquiv Widx).trans hW_sum
  · intro x β
    let x' : ℂ := x 0 - x 2
    let y' : ℂ := x 1 - x 2
    let β' : Fin 3 → ℂ := fun j => β j + x 2
    have hmat_eq : x 0 • A + x 1 • B + x 2 • C + Matrix.diagonal β =
        x' • A + y' • B + Matrix.diagonal β' := by
      have hC : C = 1 - A - B := by rw [← h.2.2.2]; abel
      rw [hC]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [x', y', β']; ring
      · simp [x', y', β', hij]; ring
    rw [hmat_eq, det_elim2_expand h.1.isHermitian h.2.1.isHermitian x' y' β']
    have hsum_eq : ∑ c : Fin 3 → Fin 3, (W c : ℂ) * ∏ j : Fin 3, (x (c j) + β j) =
        ∑ k : Fin 27, (Widx k : ℂ) * ∏ j : Fin 3, (x (idxToColor k j) + β j) := by
      rw [← Equiv.sum_comp colorEquiv.symm
        (fun c => (W c : ℂ) * ∏ j : Fin 3, (x (c j) + β j))]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [W, colorEquiv.apply_symm_apply]; rfl
    rw [hsum_eq]
    have hprod_shift : ∀ k : Fin 27,
        ∏ j : Fin 3, (x (idxToColor k j) + β j) =
          ∏ j : Fin 3, ((![x', y', 0] : Fin 3 → ℂ) (idxToColor k j) + β' j) := by
      intro k
      refine Finset.prod_congr rfl fun j _ => ?_
      generalize idxToColor k j = c
      fin_cases c
      · change x 0 + β j = (x 0 - x 2) + (β j + x 2); ring
      · change x 1 + β j = (x 1 - x 2) + (β j + x 2); ring
      · change x 2 + β j = 0 + (β j + x 2); ring
    simp_rw [hprod_shift, coloring_prod_elim2, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hr_c : ((∑ k : Fin 27, (FM94.B2Entry r k : ℝ) * Widx k : ℝ) : ℂ) =
        (povmMoments A B r : ℂ) := congrArg ((↑) : ℝ → ℂ) (hW_eq r)
    rw [← hr_c, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by push_cast; ring

end Theorem5A


end POVM3

end
end

end Papers.marcus_de_oliveira_3eig_povm
