module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "General-Rank Intrinsic Cramér–Rao Lower Bounds and Curvature Geometry on Tucker
Manifolds",
Hexagon 2612.01057v1 (30 November 2026), https://hexagonmath.org/2612.01057v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/tucker-crlb-lean/tree/d0de2c50a5c798576f5e88943bd70189560ae060
-/

public import Papers.tucker_crlb.Part07

/-!
# General-Rank Intrinsic Cramér–Rao Lower Bounds and Curvature Geometry on Tucker Manifolds (Part
8)

Part 8 of 13 of the Lean 4 formalization of Hexagon `2612.01057v1`.
-/

namespace Papers.tucker_crlb

@[expose] public section

open scoped BigOperators Matrix ENNReal
open Finset Filter Topology
namespace SolveAll.TuckerManifoldIntrinsicCRLB
section DaniellLebesgue

lemma upperInt_negStep1_diff (L : List (ℝ × Box 1)) :
    upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |evalStep L (-y) - evalStep (negStep1 L) y|) =
      0 := by
  refine le_antisymm ?_ (zero_le)
  induction L with
  | nil => simp [negStep1, evalStep, upperInt_zero]
  | cons p L ih =>
      let Bneg : Box 1 := ⟨fun _ => -p.2.hi 0, fun _ => -p.2.lo 0, fun _ => neg_le_neg (p.2.le 0)⟩
      have htri : ∀ y : Fin 1 → ℝ,
          ENNReal.ofReal |evalStep (p :: L) (-y) - evalStep (negStep1 (p :: L)) y| ≤
          ENNReal.ofReal |p.1| * ENNReal.ofReal |boxInd p.2 (-y) - boxInd Bneg y| +
          ENNReal.ofReal |evalStep L (-y) - evalStep (negStep1 L) y| := by
        intro y
        rw [← ENNReal.ofReal_mul (abs_nonneg p.1),
          ← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hEq : evalStep (p :: L) (-y) - evalStep (negStep1 (p :: L)) y =
            p.1 * (boxInd p.2 (-y) - boxInd Bneg y) +
              (evalStep L (-y) - evalStep (negStep1 L) y) := by
          simp only [negStep1, evalStep, List.map_cons, List.sum_cons, Bneg]; ring
        rw [hEq]
        calc |p.1 * (boxInd p.2 (-y) - boxInd Bneg y) + (evalStep L (-y) - evalStep (negStep1 L) y)|
            ≤ |p.1 * (boxInd p.2 (-y) - boxInd Bneg y)| +
              |evalStep L (-y) - evalStep (negStep1 L) y| :=
              abs_add_le _ _
          _ = |p.1| * |boxInd p.2 (-y) - boxInd Bneg y| +
            |evalStep L (-y) - evalStep (negStep1 L) y| := by
              rw [abs_mul]
      calc upperInt (fun y : Fin 1 → ℝ =>
        ENNReal.ofReal |evalStep (p :: L) (-y) - evalStep (negStep1 (p :: L)) y|)
          ≤ upperInt (fun y =>
            ENNReal.ofReal |p.1| * ENNReal.ofReal |boxInd p.2 (-y) - boxInd Bneg y|) +
            upperInt (fun y => ENNReal.ofReal |evalStep L (-y) - evalStep (negStep1 L) y|) :=
            le_trans (upperInt_mono htri) (upperInt_add_le _ _)
        _ ≤ ENNReal.ofReal |p.1| *
          upperInt (fun y => ENNReal.ofReal |boxInd p.2 (-y) - boxInd Bneg y|) + 0 :=
            add_le_add (upperInt_smul_le (abs_nonneg p.1) _) ih
        _ = 0 := by rw [isLebInt1_neg_box p.2, mul_zero, add_zero]

lemma isLebInt1_neg {f : ℝ → ℝ} (hf : IsLebInt1 f) : IsLebInt1 (fun x => f (-x)) := by
  intro ε hε
  obtain ⟨L, hL⟩ := hf ε hε
  refine ⟨negStep1 L, ?_⟩
  have htri : ∀ y : Fin 1 → ℝ, ENNReal.ofReal |f (-y 0) - evalStep (negStep1 L) y| ≤
      ENNReal.ofReal |f ((-y) 0) - evalStep L (-y)| +
        ENNReal.ofReal |evalStep L (-y) - evalStep (negStep1 L) y| := by
    intro y
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [Pi.neg_apply]
    calc |f (-y 0) - evalStep (negStep1 L) y|
        = |(f (-y 0) - evalStep L (-y)) + (evalStep L (-y) - evalStep (negStep1 L) y)| := by
          congr 1; ring
      _ ≤ |f (-y 0) - evalStep L (-y)| + |evalStep L (-y) - evalStep (negStep1 L) y| :=
        abs_add_le _ _
  calc upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (-y 0) - evalStep (negStep1 L) y|)
      ≤ upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f ((-y) 0) - evalStep L (-y)|) +
        upperInt (fun y : Fin 1 → ℝ =>
          ENNReal.ofReal |evalStep L (-y) - evalStep (negStep1 L) y|) :=
        le_trans (upperInt_mono htri) (upperInt_add_le _ _)
    _ = upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0) - evalStep L y|) := by
        rw [upperInt_negStep1_diff L, add_zero,
          upperInt_neg (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0) - evalStep L y|)]
    _ < ENNReal.ofReal ε := hL

lemma lebInt1_neg {f : ℝ → ℝ} (hf : IsLebInt1 f) : lebInt1 (fun x => f (-x)) = lebInt1 f := by
  refine lebInt_eq_of_approx (isLebInt1_neg hf) fun ε hε => ?_
  obtain ⟨L, hL⟩ := hf ε hε
  refine ⟨negStep1 L, ?_, ?_⟩
  · have htri : ∀ y : Fin 1 → ℝ, ENNReal.ofReal |f (-y 0) - evalStep (negStep1 L) y| ≤
        ENNReal.ofReal |f ((-y) 0) - evalStep L (-y)| +
          ENNReal.ofReal |evalStep L (-y) - evalStep (negStep1 L) y| := by
      intro y
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [Pi.neg_apply]
      calc |f (-y 0) - evalStep (negStep1 L) y|
          = |(f (-y 0) - evalStep L (-y)) + (evalStep L (-y) - evalStep (negStep1 L) y)| := by
            congr 1; ring
        _ ≤ |f (-y 0) - evalStep L (-y)| + |evalStep L (-y) - evalStep (negStep1 L) y| :=
          abs_add_le _ _
    calc upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (-y 0) - evalStep (negStep1 L) y|)
        ≤ upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f ((-y) 0) - evalStep L (-y)|) +
          upperInt (fun y : Fin 1 → ℝ =>
            ENNReal.ofReal |evalStep L (-y) - evalStep (negStep1 L) y|) :=
          le_trans (upperInt_mono htri) (upperInt_add_le _ _)
      _ = upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0) - evalStep L y|) := by
          rw [upperInt_negStep1_diff L, add_zero,
            upperInt_neg (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0) - evalStep L y|)]
      _ < ENNReal.ofReal ε := hL
  · rw [stepInt_negStep1 L]; exact lebInt_spec hf hε hL

/-- Product of step function representations `L₀ (1D)` and `L₁ (nD)`. -/
def consStep {n : ℕ} (L₀ : List (ℝ × Box 1)) (L₁ : List (ℝ × Box n)) : List (ℝ × Box (n + 1)) :=
  L₀.flatMap fun p => L₁.map fun q => (p.1 * q.1, consBox p.2 q.2)

lemma evalStep_consStep {n : ℕ} (L₀ : List (ℝ × Box 1)) (L₁ : List (ℝ × Box n)) (y : Fin (n + 1) →
  ℝ) :
    evalStep (consStep L₀ L₁) y = evalStep L₀ (fun _ => y 0) * evalStep L₁ (fun t => y t.succ) := by
  have hone : ∀ p : ℝ × Box 1,
      evalStep (L₁.map fun q => (p.1 * q.1, consBox p.2 q.2)) y =
        (p.1 * boxInd p.2 (fun _ => y 0)) * evalStep L₁ (fun t => y t.succ) := by
    intro p
    induction L₁ with
    | nil => simp [evalStep]
    | cons q L₁ ih =>
        simp only [evalStep, List.map_cons, List.sum_cons, boxInd_consBox] at ih ⊢
        rw [ih]; ring
  induction L₀ with
  | nil => simp [consStep, evalStep]
  | cons p L₀ ih =>
      simp only [consStep, List.flatMap_cons] at ih ⊢
      rw [evalStep_append, hone p, ih]
      simp only [evalStep, List.map_cons, List.sum_cons]
      ring

lemma stepInt_consStep {n : ℕ} (L₀ : List (ℝ × Box 1)) (L₁ : List (ℝ × Box n)) :
    stepInt (consStep L₀ L₁) = stepInt L₀ * stepInt L₁ := by
  have hone : ∀ p : ℝ × Box 1,
      stepInt (L₁.map fun q => (p.1 * q.1, consBox p.2 q.2)) = (p.1 * boxVol p.2) * stepInt L₁ := by
    intro p
    induction L₁ with
    | nil => simp [stepInt]
    | cons q L₁ ih =>
        simp only [stepInt, List.map_cons, List.sum_cons, boxVol_consBox] at ih ⊢
        rw [ih]; ring
  induction L₀ with
  | nil => simp [consStep, stepInt]
  | cons p L₀ ih =>
      simp only [consStep, List.flatMap_cons] at ih ⊢
      rw [stepInt_append, hone p, ih]
      simp only [stepInt, List.map_cons, List.sum_cons]
      ring

/-- Product Fubini step (1D × nD). -/
lemma isLebInt_cons_prod {n : ℕ} {f : ℝ → ℝ} {g : (Fin n → ℝ) → ℝ}
    (hf : IsLebInt1 f) (hg : IsLebInt g) :
    IsLebInt (fun y : Fin (n + 1) → ℝ => f (y 0) * g (fun t => y t.succ)) := by
  have hf_lt : upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0)|) < ⊤ :=
    isLebInt_upperInt_lt_top hf
  have hg_lt : upperInt (fun y : Fin n → ℝ => ENNReal.ofReal |g y|) < ⊤ :=
    isLebInt_upperInt_lt_top hg
  set Mf := (upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0)|)).toReal
  set Mg := (upperInt (fun y : Fin n → ℝ => ENNReal.ofReal |g y|)).toReal
  have hMf_nn : 0 ≤ Mf := ENNReal.toReal_nonneg
  have hMg_nn : 0 ≤ Mg := ENNReal.toReal_nonneg
  have hMf_eq : ENNReal.ofReal Mf = upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0)|) :=
    ENNReal.ofReal_toReal hf_lt.ne
  have hMg_eq : ENNReal.ofReal Mg = upperInt (fun y : Fin n → ℝ => ENNReal.ofReal |g y|) :=
    ENNReal.ofReal_toReal hg_lt.ne
  intro ε hε
  let δ : ℝ := min 1 (ε / (2 * (Mf + Mg + 2)))
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε (by linarith))
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_mul : δ * (Mf + Mg + 2) ≤ ε / 2 := by
    have h1 : δ ≤ ε / (2 * (Mf + Mg + 2)) := min_le_right _ _
    have hden : 0 < 2 * (Mf + Mg + 2) := by linarith
    have h2 := (le_div_iff₀ hden).mp h1
    linarith
  obtain ⟨L₀, hL₀⟩ := hf δ hδ_pos
  obtain ⟨L₁, hL₁⟩ := hg δ hδ_pos
  refine ⟨consStep L₀ L₁, ?_⟩
  have htri : ∀ y : Fin (n + 1) → ℝ,
      ENNReal.ofReal |f (y 0) * g (fun t => y t.succ) - evalStep (consStep L₀ L₁) y| ≤
        ENNReal.ofReal |f (y 0) -
          evalStep L₀ (fun _ => y 0)| * ENNReal.ofReal |g (fun t => y t.succ)| +
        ENNReal.ofReal |evalStep L₀ (fun _ => y 0)| * ENNReal.ofReal |g (fun t => y t.succ) -
          evalStep L₁ (fun t => y t.succ)| := by
    intro y
    rw [evalStep_consStep, ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (abs_nonneg _),
      ← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hEq : f (y 0) * g (fun t => y t.succ) -
      evalStep L₀ (fun _ => y 0) * evalStep L₁ (fun t => y t.succ) =
        (f (y 0) - evalStep L₀ (fun _ => y 0)) * g (fun t => y t.succ) +
        evalStep L₀ (fun _ => y 0) * (g (fun t => y t.succ) - evalStep L₁ (fun t => y t.succ)) :=
          by ring
    rw [hEq]
    calc |(f (y 0) - evalStep L₀ (fun _ => y 0)) * g (fun t => y t.succ) +
            evalStep L₀ (fun _ => y 0) * (g (fun t => y t.succ) - evalStep L₁ (fun t => y t.succ))|
        ≤ |(f (y 0) - evalStep L₀ (fun _ => y 0)) * g (fun t => y t.succ)| +
          |evalStep L₀ (fun _ => y 0) *
            (g (fun t => y t.succ) - evalStep L₁ (fun t => y t.succ))| := abs_add_le _ _
      _ = |f (y 0) - evalStep L₀ (fun _ => y 0)| * |g (fun t => y t.succ)| +
          |evalStep L₀ (fun _ => y 0)| * |g (fun t => y t.succ) -
            evalStep L₁ (fun t => y t.succ)| := by
          rw [abs_mul, abs_mul]
  have hs0_bound : upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |evalStep L₀ y|) ≤
      ENNReal.ofReal (Mf + δ) := by
    have ht : ∀ y : Fin 1 → ℝ, ENNReal.ofReal |evalStep L₀ y| ≤
        ENNReal.ofReal |f (y 0)| + ENNReal.ofReal |f (y 0) - evalStep L₀ y| := by
      intro y
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc |evalStep L₀ y| = |f (y 0) - (f (y 0) - evalStep L₀ y)| := by congr 1; ring
        _ ≤ |f (y 0)| + |f (y 0) - evalStep L₀ y| := abs_sub _ _
    calc upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |evalStep L₀ y|)
        ≤ upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0)|) +
          upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0) - evalStep L₀ y|) :=
          le_trans (upperInt_mono ht) (upperInt_add_le _ _)
      _ ≤ ENNReal.ofReal Mf + ENNReal.ofReal δ := add_le_add hMf_eq.ge hL₀.le
      _ = ENNReal.ofReal (Mf + δ) := (ENNReal.ofReal_add hMf_nn hδ_pos.le).symm
  have h1 := upperInt_cons_prod_le
    (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0) - evalStep L₀ y|)
    (fun y : Fin n → ℝ => ENNReal.ofReal |g y|)
    (lt_trans hL₀ ENNReal.ofReal_lt_top).ne hg_lt.ne
  have h2 := upperInt_cons_prod_le
    (fun y : Fin 1 → ℝ => ENNReal.ofReal |evalStep L₀ y|)
    (fun y : Fin n → ℝ => ENNReal.ofReal |g y - evalStep L₁ y|)
    (upperInt_step_lt_top L₀).ne (lt_trans hL₁ ENNReal.ofReal_lt_top).ne
  calc upperInt (fun y : Fin (n + 1) → ℝ =>
    ENNReal.ofReal |f (y 0) * g (fun t => y t.succ) - evalStep (consStep L₀ L₁) y|)
      ≤ upperInt (fun y : Fin (n + 1) → ℝ =>
        ENNReal.ofReal |f (y 0) -
        evalStep L₀ (fun _ => y 0)| * ENNReal.ofReal |g (fun t => y t.succ)|) +
        upperInt (fun y : Fin (n + 1) → ℝ =>
          ENNReal.ofReal |evalStep L₀ (fun _ => y 0)| * ENNReal.ofReal |g (fun t => y t.succ) -
          evalStep L₁ (fun t => y t.succ)|) :=
        le_trans (upperInt_mono htri) (upperInt_add_le _ _)
    _ ≤ upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0) - evalStep L₀ y|) *
      upperInt (fun y : Fin n → ℝ => ENNReal.ofReal |g y|) +
        upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |evalStep L₀ y|) *
          upperInt (fun y : Fin n → ℝ => ENNReal.ofReal |g y - evalStep L₁ y|) :=
        add_le_add h1 h2
    _ ≤ ENNReal.ofReal δ * ENNReal.ofReal Mg + ENNReal.ofReal (Mf + δ) * ENNReal.ofReal δ :=
        add_le_add (mul_le_mul' hL₀.le hMg_eq.ge) (mul_le_mul' hs0_bound hL₁.le)
    _ = ENNReal.ofReal (δ * Mg + (Mf + δ) * δ) := by
        rw [← ENNReal.ofReal_mul hδ_pos.le, ← ENNReal.ofReal_mul (by linarith),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ < ENNReal.ofReal ε := by
        refine (ENNReal.ofReal_lt_ofReal_iff hε).mpr ?_
        nlinarith

lemma lebInt_cons_prod {n : ℕ} {f : ℝ → ℝ} {g : (Fin n → ℝ) → ℝ}
    (hf : IsLebInt1 f) (hg : IsLebInt g) :
    lebInt (fun y : Fin (n + 1) → ℝ => f (y 0) * g (fun t => y t.succ)) = lebInt1 f * lebInt g := by
  have hf_lt : upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0)|) < ⊤ :=
    isLebInt_upperInt_lt_top hf
  have hg_lt : upperInt (fun y : Fin n → ℝ => ENNReal.ofReal |g y|) < ⊤ :=
    isLebInt_upperInt_lt_top hg
  set Mf := (upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0)|)).toReal
  set Mg := (upperInt (fun y : Fin n → ℝ => ENNReal.ofReal |g y|)).toReal
  have hMf_nn : 0 ≤ Mf := ENNReal.toReal_nonneg
  have hMg_nn : 0 ≤ Mg := ENNReal.toReal_nonneg
  have hMf_eq : ENNReal.ofReal Mf = upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0)|) :=
    ENNReal.ofReal_toReal hf_lt.ne
  have hMg_eq : ENNReal.ofReal Mg = upperInt (fun y : Fin n → ℝ => ENNReal.ofReal |g y|) :=
    ENNReal.ofReal_toReal hg_lt.ne
  refine lebInt_eq_of_approx (isLebInt_cons_prod hf hg) fun ε hε => ?_
  let K : ℝ := Mf + Mg + |lebInt1 f| + |lebInt g| + 2
  have hK_pos : 0 < K := by dsimp only [K]; linarith [abs_nonneg (lebInt1 f), abs_nonneg (lebInt g)]
  let δ : ℝ := min 1 (ε / (2 * K))
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε (by linarith))
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_mul : δ * K ≤ ε / 2 := by
    have h1 : δ ≤ ε / (2 * K) := min_le_right _ _
    have h2 := (le_div_iff₀ (by linarith : 0 < 2 * K)).mp h1
    linarith
  obtain ⟨L₀, hL₀⟩ := hf δ hδ_pos
  obtain ⟨L₁, hL₁⟩ := hg δ hδ_pos
  refine ⟨consStep L₀ L₁, ?_, ?_⟩
  · have htri : ∀ y : Fin (n + 1) → ℝ,
        ENNReal.ofReal |f (y 0) * g (fun t => y t.succ) - evalStep (consStep L₀ L₁) y| ≤
          ENNReal.ofReal |f (y 0) -
            evalStep L₀ (fun _ => y 0)| * ENNReal.ofReal |g (fun t => y t.succ)| +
          ENNReal.ofReal |evalStep L₀ (fun _ => y 0)| * ENNReal.ofReal |g (fun t => y t.succ) -
            evalStep L₁ (fun t => y t.succ)| := by
      intro y
      rw [evalStep_consStep, ← ENNReal.ofReal_mul (abs_nonneg _),
        ← ENNReal.ofReal_mul (abs_nonneg _),
        ← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hEq : f (y 0) * g (fun t => y t.succ) -
        evalStep L₀ (fun _ => y 0) * evalStep L₁ (fun t => y t.succ) =
          (f (y 0) - evalStep L₀ (fun _ => y 0)) * g (fun t => y t.succ) +
          evalStep L₀ (fun _ => y 0) * (g (fun t => y t.succ) - evalStep L₁ (fun t => y t.succ)) :=
            by ring
      rw [hEq]
      calc |(f (y 0) - evalStep L₀ (fun _ => y 0)) * g (fun t => y t.succ) +
              evalStep L₀ (fun _ => y 0) *
                (g (fun t => y t.succ) - evalStep L₁ (fun t => y t.succ))|
          ≤ |(f (y 0) - evalStep L₀ (fun _ => y 0)) * g (fun t => y t.succ)| +
            |evalStep L₀ (fun _ => y 0) *
              (g (fun t => y t.succ) - evalStep L₁ (fun t => y t.succ))| := abs_add_le _ _
        _ = |f (y 0) - evalStep L₀ (fun _ => y 0)| * |g (fun t => y t.succ)| +
            |evalStep L₀ (fun _ => y 0)| * |g (fun t => y t.succ) -
              evalStep L₁ (fun t => y t.succ)| := by
            rw [abs_mul, abs_mul]
    have hs0_bound : upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |evalStep L₀ y|) ≤
        ENNReal.ofReal (Mf + δ) := by
      have ht : ∀ y : Fin 1 → ℝ, ENNReal.ofReal |evalStep L₀ y| ≤
          ENNReal.ofReal |f (y 0)| + ENNReal.ofReal |f (y 0) - evalStep L₀ y| := by
        intro y
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc |evalStep L₀ y| = |f (y 0) - (f (y 0) - evalStep L₀ y)| := by congr 1; ring
          _ ≤ |f (y 0)| + |f (y 0) - evalStep L₀ y| := abs_sub _ _
      calc upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |evalStep L₀ y|)
          ≤ upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0)|) +
            upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0) - evalStep L₀ y|) :=
            le_trans (upperInt_mono ht) (upperInt_add_le _ _)
        _ ≤ ENNReal.ofReal Mf + ENNReal.ofReal δ := add_le_add hMf_eq.ge hL₀.le
        _ = ENNReal.ofReal (Mf + δ) := (ENNReal.ofReal_add hMf_nn hδ_pos.le).symm
    have h1 := upperInt_cons_prod_le
      (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0) - evalStep L₀ y|)
      (fun y : Fin n → ℝ => ENNReal.ofReal |g y|)
      (lt_trans hL₀ ENNReal.ofReal_lt_top).ne hg_lt.ne
    have h2 := upperInt_cons_prod_le
      (fun y : Fin 1 → ℝ => ENNReal.ofReal |evalStep L₀ y|)
      (fun y : Fin n → ℝ => ENNReal.ofReal |g y - evalStep L₁ y|)
      (upperInt_step_lt_top L₀).ne (lt_trans hL₁ ENNReal.ofReal_lt_top).ne
    calc upperInt (fun y : Fin (n + 1) → ℝ =>
      ENNReal.ofReal |f (y 0) * g (fun t => y t.succ) - evalStep (consStep L₀ L₁) y|)
        ≤ upperInt (fun y : Fin (n + 1) → ℝ =>
          ENNReal.ofReal |f (y 0) -
          evalStep L₀ (fun _ => y 0)| * ENNReal.ofReal |g (fun t => y t.succ)|) +
          upperInt (fun y : Fin (n + 1) → ℝ =>
            ENNReal.ofReal |evalStep L₀ (fun _ => y 0)| * ENNReal.ofReal |g (fun t => y t.succ) -
            evalStep L₁ (fun t => y t.succ)|) :=
          le_trans (upperInt_mono htri) (upperInt_add_le _ _)
      _ ≤ upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0) - evalStep L₀ y|) *
        upperInt (fun y : Fin n → ℝ => ENNReal.ofReal |g y|) +
          upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |evalStep L₀ y|) *
            upperInt (fun y : Fin n → ℝ => ENNReal.ofReal |g y - evalStep L₁ y|) :=
          add_le_add h1 h2
      _ ≤ ENNReal.ofReal δ * ENNReal.ofReal Mg + ENNReal.ofReal (Mf + δ) * ENNReal.ofReal δ :=
          add_le_add (mul_le_mul' hL₀.le hMg_eq.ge) (mul_le_mul' hs0_bound hL₁.le)
      _ = ENNReal.ofReal (δ * Mg + (Mf + δ) * δ) := by
          rw [← ENNReal.ofReal_mul hδ_pos.le, ← ENNReal.ofReal_mul (by linarith),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ < ENNReal.ofReal ε := by
          refine (ENNReal.ofReal_lt_ofReal_iff hε).mpr ?_
          dsimp only [K] at hδ_mul
          nlinarith [abs_nonneg (lebInt1 f), abs_nonneg (lebInt g)]
  · rw [stepInt_consStep]
    have h1 : |lebInt1 f - stepInt L₀| ≤ δ := lebInt_spec hf hδ_pos hL₀
    have h2 : |lebInt g - stepInt L₁| ≤ δ := lebInt_spec hg hδ_pos hL₁
    have hs0 : |stepInt L₀| ≤ |lebInt1 f| + δ := by
      have ht : |stepInt L₀| ≤ |lebInt1 f| + |lebInt1 f - stepInt L₀| := by
        calc |stepInt L₀| = |lebInt1 f - (lebInt1 f - stepInt L₀)| := by congr 1; ring
          _ ≤ |lebInt1 f| + |lebInt1 f - stepInt L₀| := abs_sub _ _
      linarith
    have hEq : lebInt1 f * lebInt g - stepInt L₀ * stepInt L₁ =
        (lebInt1 f - stepInt L₀) * lebInt g + stepInt L₀ * (lebInt g - stepInt L₁) := by ring
    rw [hEq]
    calc |(lebInt1 f - stepInt L₀) * lebInt g + stepInt L₀ * (lebInt g - stepInt L₁)|
        ≤ |(lebInt1 f - stepInt L₀) * lebInt g| + |stepInt L₀ * (lebInt g - stepInt L₁)| :=
          abs_add_le _ _
      _ = |lebInt1 f - stepInt L₀| * |lebInt g| + |stepInt L₀| * |lebInt g - stepInt L₁| := by
          rw [abs_mul, abs_mul]
      _ ≤ δ * |lebInt g| + (|lebInt1 f| + δ) * δ :=
          add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
            (mul_le_mul hs0 h2 (abs_nonneg _) (by linarith [abs_nonneg (lebInt1 f)]))
      _ ≤ ε := by
          dsimp only [K] at hδ_mul
          nlinarith [abs_nonneg (lebInt1 f), abs_nonneg (lebInt g)]

/-- Full `n`-dimensional product Fubini theorem for `IsLebInt` and `lebInt`. -/
lemma isLebInt_prod {n : ℕ} (f : Fin n → ℝ → ℝ) (hf : ∀ t, IsLebInt1 (f t)) :
    IsLebInt (fun y : Fin n → ℝ => ∏ t : Fin n, f t (y t)) := by
  induction n with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      let B0 : Box 0 := ⟨Fin.elim0, Fin.elim0, fun t => Fin.elim0 t⟩
      refine isLebInt_congr (isLebInt_step [(1, B0)]) fun y => by simp [evalStep, boxInd]
  | succ n ih =>
      have htail : IsLebInt (fun y : Fin n → ℝ => ∏ t : Fin n, f t.succ (y t)) :=
        ih (fun t => f t.succ) (fun t => hf t.succ)
      have hcons := isLebInt_cons_prod (hf 0) htail
      refine isLebInt_congr hcons fun y => ?_
      exact (Fin.prod_univ_succ (fun t : Fin (n + 1) => f t (y t))).symm

lemma lebInt_prod {n : ℕ} (f : Fin n → ℝ → ℝ) (hf : ∀ t, IsLebInt1 (f t)) :
    lebInt (fun y : Fin n → ℝ => ∏ t : Fin n, f t (y t)) = ∏ t : Fin n, lebInt1 (f t) := by
  induction n with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      let B0 : Box 0 := ⟨Fin.elim0, Fin.elim0, fun t => Fin.elim0 t⟩
      have heq : lebInt (fun _ : Fin 0 → ℝ => (1 : ℝ)) = lebInt (evalStep [(1, B0)]) :=
        lebInt_congr fun y => by simp [evalStep, boxInd]
      rw [heq, lebInt_step]; simp [stepInt, boxVol]
  | succ n ih =>
      have htail : IsLebInt (fun y : Fin n → ℝ => ∏ t : Fin n, f t.succ (y t)) :=
        isLebInt_prod (fun t => f t.succ) (fun t => hf t.succ)
      have heq : lebInt (fun y : Fin (n + 1) → ℝ => ∏ t : Fin (n + 1), f t (y t)) =
          lebInt (fun y : Fin (n + 1) → ℝ => f 0 (y 0) * ∏ t : Fin n, f t.succ (y t.succ)) :=
        lebInt_congr fun y => Fin.prod_univ_succ (fun t : Fin (n + 1) => f t (y t))
      rw [heq, lebInt_cons_prod (hf 0) htail, ih (fun t => f t.succ) (fun t => hf t.succ),
        Fin.prod_univ_succ]

/-- Every continuous function restricted to a bounded interval `[a, b)` is `IsLebInt1`. -/
lemma isLebInt1_continuous_mul_box1 {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) :
    IsLebInt1 (fun x => f x * box1 a b x) := by
  by_cases hlt : a = b
  · subst hlt
    refine isLebInt_congr isLebInt_zero fun y => ?_
    simp only [box1]
    rw [ite_eq_right (by rintro ⟨h1, h2⟩; linarith), mul_zero]
  have hab_lt : a < b := lt_of_le_of_ne hab hlt
  have huc : UniformContinuousOn f (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  intro ε hε
  let tol : ℝ := ε / (2 * (b - a))
  have htol : 0 < tol := div_pos hε (by linarith)
  obtain ⟨δ, hδ, hball⟩ := huc tol htol
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  let M : ℕ := N + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let h : ℝ := (b - a) / (M : ℝ)
  have hh_pos : 0 < h := div_pos (by linarith) hM_pos
  have hh_lt_δ : h < δ := by
    have hM_gt : (b - a) / δ < (M : ℝ) := by
      have : (N : ℝ) < (M : ℝ) := by exact_mod_cast Nat.lt_succ_self N
      linarith
    have := (div_lt_iff₀ hδ).mp hM_gt
    exact (div_lt_iff₀ hM_pos).mpr (by linarith)
  let L : List (ℝ × Box 1) := (List.range M).map fun (k : ℕ) =>
    (f (a + (k : ℝ) * h),
      ⟨fun _ => a + (k : ℝ) * h, fun _ => a + ((k : ℝ) + 1) * h, fun _ => by linarith⟩)
  have hL_eval : ∀ x : ℝ, evalStep L (fun _ => x) =
      ∑ k ∈ Finset.range M,
        f (a + (k : ℝ) * h) * box1 (a + (k : ℝ) * h) (a + ((k : ℝ) + 1) * h) x := by
    intro x
    simp only [L, evalStep, List.map_map, boxInd, Fin.prod_univ_one]
    rfl
  have hpt : ∀ x : ℝ, |f x * box1 a b x - evalStep L (fun _ => x)| ≤ tol * box1 a b x := by
    intro x
    rw [hL_eval x]
    by_cases hx : a ≤ x ∧ x < b
    · -- Find the unique subinterval k with a + k*h ≤ x < a + (k+1)*h
      have hdiv_nn : 0 ≤ (x - a) / h := div_nonneg (by linarith) hh_pos.le
      have hdiv_lt : (x - a) / h < (M : ℝ) := by
        rw [div_lt_iff₀ hh_pos]
        have hMh : (M : ℝ) * h = b - a := mul_div_cancel₀ _ hM_pos.ne'
        linarith
      let k₀ : ℕ := Nat.floor ((x - a) / h)
      have hk₀_lt : k₀ < M := (Nat.floor_lt hdiv_nn).mpr hdiv_lt
      have hk₀_le : (k₀ : ℝ) ≤ (x - a) / h := Nat.floor_le hdiv_nn
      have hk₀_gt : (x - a) / h < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hx_in : a + (k₀ : ℝ) * h ≤ x ∧ x < a + ((k₀ : ℝ) + 1) * h := by
        have h1 := (le_div_iff₀ hh_pos).mp hk₀_le
        have h2 := (div_lt_iff₀ hh_pos).mp hk₀_gt
        exact ⟨by linarith, by linarith⟩
      have hsum_single : ∑ k ∈ Finset.range M,
          f (a + (k : ℝ) * h) * box1 (a + (k : ℝ) * h) (a + ((k : ℝ) + 1) * h) x =
          f (a + (k₀ : ℝ) * h) := by
        rw [Finset.sum_eq_single k₀]
        · simp only [box1, ite_eq_left hx_in, mul_one]
        · intro k _ hkne
          simp only [box1]
          rw [ite_eq_right, mul_zero]
          rintro ⟨h1, h2⟩
          rcases lt_or_gt_of_ne hkne with hlt | hgt
          · have hle : (k : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast hlt
            nlinarith
          · have hle : (k₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
            nlinarith
        · intro hnot; exact absurd (Finset.mem_range.mpr hk₀_lt) hnot
      rw [hsum_single]
      simp only [box1, ite_eq_left hx, mul_one]
      have hx_Icc : x ∈ Set.Icc a b := ⟨hx.1, hx.2.le⟩
      have hk₀_Icc : a + (k₀ : ℝ) * h ∈ Set.Icc a b := by
        have hk_nn : (0 : ℝ) ≤ (k₀ : ℝ) := Nat.cast_nonneg k₀
        have hk_leM : (k₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk₀_lt.le
        have hMh : (M : ℝ) * h = b - a := mul_div_cancel₀ _ hM_pos.ne'
        exact ⟨by nlinarith, by nlinarith⟩
      have hdist_lt : dist x (a + (k₀ : ℝ) * h) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hx_in.1])]
        linarith [hx_in.2]
      have hf_lt := hball x hx_Icc (a + (k₀ : ℝ) * h) hk₀_Icc hdist_lt
      rw [Real.dist_eq] at hf_lt
      exact hf_lt.le
    · -- Outside [a, b), both terms are 0
      have hbox0 : box1 a b x = 0 := by simp [box1, hx]
      have hsum0 : ∑ k ∈ Finset.range M,
          f (a + (k : ℝ) * h) * box1 (a + (k : ℝ) * h) (a + ((k : ℝ) + 1) * h) x = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk_lt : k < M := Finset.mem_range.mp hk
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hk1_le : (k : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hk_lt
        have hMh : (M : ℝ) * h = b - a := mul_div_cancel₀ _ hM_pos.ne'
        simp only [box1]
        rw [ite_eq_right, mul_zero]
        rintro ⟨h1, h2⟩
        apply hx
        exact ⟨by nlinarith, by nlinarith⟩
      rw [hbox0, hsum0, mul_zero, sub_zero, abs_zero, mul_zero]
  refine ⟨L, ?_⟩
  let B : Box 1 := ⟨fun _ => a, fun _ => b, fun _ => hab⟩
  have hle :
    upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0) * box1 a b (y 0) - evalStep L y|) ≤
      ENNReal.ofReal (tol * boxVol B) := by
    refine le_trans (upperInt_mono fun y =>
      ENNReal.ofReal_le_ofReal ?_) (upperInt_boxInd_le htol.le B)
    have hy : y = fun _ => y 0 := funext fun i => by fin_cases i; rfl
    calc |f (y 0) * box1 a b (y 0) - evalStep L y|
        = |f (y 0) * box1 a b (y 0) - evalStep L (fun _ => y 0)| := by rw [← hy]
      _ ≤ tol * box1 a b (y 0) := hpt (y 0)
      _ = tol * boxInd B y := by simp [boxInd, B]
  refine lt_of_le_of_lt hle ?_
  refine (ENNReal.ofReal_lt_ofReal_iff hε).mpr ?_
  have hbv : boxVol B = b - a := by simp [boxVol, B]
  rw [hbv]; dsimp only [tol]
  have hba : (b - a) ≠ 0 := by linarith
  have hcancel : ε / (2 * (b - a)) * (b - a) = ε / 2 := by field_simp [hba]
  linarith

/-- 1D positive-side exponential tail bound on `x ≥ R`. -/
lemma upperInt1_exp_pos_tail_le {a : ℝ} (ha : 0 < a) (R : ℕ) :
    upperInt (fun y : Fin 1 → ℝ =>
      if (R : ℝ) ≤ y 0 then ENNReal.ofReal (realExp (-a * y 0)) else 0) ≤
    ENNReal.ofReal ((realExp (-a)) ^ R / (1 - realExp (-a))) := by
  have hr_pos : 0 < realExp (-a) := realExp_pos (-a)
  have hr_lt1 : realExp (-a) < 1 := by
    have hgt1 : 1 < realExp a := by linarith [realExp_ge_one_add_of_nonneg ha.le]
    rw [realExp_neg]
    exact inv_lt_one_of_one_lt₀ hgt1
  have hpow_nat : ∀ m : ℕ, realExp (-a * (m : ℝ)) = (realExp (-a)) ^ m := by
    intro m
    induction m with
    | zero => simp [realExp_zero]
    | succ m ih => rw [Nat.cast_succ, mul_add, mul_one, realExp_add, ih, pow_succ]
  let c : ℕ → ℝ := fun k => realExp (-a * ((R : ℝ) + (k : ℝ)))
  let B : ℕ → Box 1 := fun k =>
    ⟨fun _ => (R : ℝ) + (k : ℝ), fun _ => (R : ℝ) + (k : ℝ) + 1, fun _ => by linarith⟩
  have hc : ∀ k, 0 ≤ c k := fun k => (realExp_pos _).le
  have hcov : ∀ y : Fin 1 → ℝ,
      (if (R : ℝ) ≤ y 0 then ENNReal.ofReal (realExp (-a * y 0)) else 0) ≤
        ∑' k : ℕ, ENNReal.ofReal (c k * boxInd (B k) y) := by
    intro y
    split_ifs with hy
    · let j : ℕ := Nat.floor (y 0 - (R : ℝ))
      have hj1 : (j : ℝ) ≤ y 0 - (R : ℝ) := Nat.floor_le (by linarith)
      have hj2 : y 0 - (R : ℝ) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      refine le_trans ?_ (le_tsum _ j)
      have hB : boxInd (B j) y = 1 := by
        simp only [B, boxInd, Fin.prod_univ_one, box1]
        rw [ite_eq_left ⟨by linarith, by linarith⟩]
      rw [hB, mul_one]
      exact ENNReal.ofReal_le_ofReal (realExp_mono (by nlinarith))
    · exact zero_le
  have hvol_eq : (∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k))) =
      ENNReal.ofReal ((realExp (-a)) ^ R / (1 - realExp (-a))) := by
    have hterm : ∀ k : ℕ, c k * boxVol (B k) = (realExp (-a)) ^ R * (realExp (-a)) ^ k := by
      intro k
      have hbv : boxVol (B k) = 1 := by simp [boxVol, B]
      rw [hbv, mul_one]
      dsimp only [c]
      rw [mul_add, realExp_add, hpow_nat R, hpow_nat k]
    simp_rw [hterm]
    have hsumm : Summable (fun k : ℕ => (realExp (-a)) ^ R * (realExp (-a)) ^ k) :=
      (summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsumm, tsum_mul_left,
      tsum_geometric_of_lt_one hr_pos.le hr_lt1, div_eq_mul_inv]
  rw [← hvol_eq]
  exact sInf_le ⟨c, B, hc, hcov, rfl⟩

/-- 1D two-sided exponential tail bound on `|x| ≥ R`. -/
lemma upperInt1_exp_tail_le {a : ℝ} (ha : 0 < a) (R : ℕ) :
    upperInt (fun y : Fin 1 → ℝ =>
      if (R : ℝ) ≤ |y 0| then ENNReal.ofReal (realExp (-a * |y 0|)) else 0) ≤
    ENNReal.ofReal (2 * (realExp (-a)) ^ R / (1 - realExp (-a))) := by
  have hr_pos : 0 < realExp (-a) := realExp_pos (-a)
  have hr_lt1 : realExp (-a) < 1 := by
    have hgt1 : 1 < realExp a := by linarith [realExp_ge_one_add_of_nonneg ha.le]
    rw [realExp_neg]
    exact inv_lt_one_of_one_lt₀ hgt1
  have hpt : ∀ y : Fin 1 → ℝ,
      (if (R : ℝ) ≤ |y 0| then ENNReal.ofReal (realExp (-a * |y 0|)) else 0) ≤
      (if (R : ℝ) ≤ y 0 then ENNReal.ofReal (realExp (-a * y 0)) else 0) +
      (if (R : ℝ) ≤ (-y) 0 then ENNReal.ofReal (realExp (-a * (-y) 0)) else 0) := by
    intro y
    by_cases hpos : 0 ≤ y 0
    · rw [abs_of_nonneg hpos]; exact le_self_add
    · push Not at hpos
      rw [abs_of_neg hpos]; simp only [Pi.neg_apply]; exact le_add_self
  have h1 := upperInt1_exp_pos_tail_le ha R
  have h2 : upperInt (fun y : Fin 1 → ℝ =>
      if (R : ℝ) ≤ (-y) 0 then ENNReal.ofReal (realExp (-a * (-y) 0)) else 0) ≤
      ENNReal.ofReal ((realExp (-a)) ^ R / (1 - realExp (-a))) := by
    rw [upperInt_neg (fun y : Fin 1 → ℝ =>
      if (R : ℝ) ≤ y 0 then ENNReal.ofReal (realExp (-a * y 0)) else 0)]
    exact h1
  have hnn : 0 ≤ (realExp (-a)) ^ R / (1 - realExp (-a)) :=
    div_nonneg (pow_nonneg hr_pos.le R) (by linarith)
  calc upperInt (fun y : Fin 1 → ℝ =>
    if (R : ℝ) ≤ |y 0| then ENNReal.ofReal (realExp (-a * |y 0|)) else 0)
      ≤ upperInt (fun y : Fin 1 → ℝ =>
        if (R : ℝ) ≤ y 0 then ENNReal.ofReal (realExp (-a * y 0)) else 0) +
        upperInt (fun y : Fin 1 → ℝ =>
          if (R : ℝ) ≤ (-y) 0 then ENNReal.ofReal (realExp (-a * (-y) 0)) else 0) :=
        le_trans (upperInt_mono hpt) (upperInt_add_le _ _)
    _ ≤ ENNReal.ofReal ((realExp (-a)) ^ R / (1 - realExp (-a))) +
        ENNReal.ofReal ((realExp (-a)) ^ R / (1 - realExp (-a))) := add_le_add h1 h2
    _ = ENNReal.ofReal (2 * (realExp (-a)) ^ R / (1 - realExp (-a))) := by
        rw [← ENNReal.ofReal_add hnn hnn]; congr 1; ring

/-- Every continuous 1D function with exponential decay `|f x| ≤ C * exp (-a * |x|)` is
`IsLebInt1`. -/
lemma isLebInt1_of_continuous_exp_dom {f : ℝ → ℝ} (hf : Continuous f)
    {C a : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hdom : ∀ x, |f x| ≤ C * realExp (-a * |x|)) :
    IsLebInt1 f := by
  have hr_pos : 0 < realExp (-a) := realExp_pos (-a)
  have hr_lt1 : realExp (-a) < 1 := by
    have hgt1 : 1 < realExp a := by linarith [realExp_ge_one_add_of_nonneg ha.le]
    rw [realExp_neg]
    exact inv_lt_one_of_one_lt₀ hgt1
  refine isLebInt_of_approx_isLebInt fun ε hε => ?_
  have hlim :
    Tendsto (fun R : ℕ => C * (2 * (realExp (-a)) ^ R / (1 - realExp (-a)))) atTop (𝓝 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt1
    have h1 := ((h0.const_mul 2).div_const (1 - realExp (-a))).const_mul C
    simpa using h1
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨R, hR⟩ := hlim ε hε
  have hR_lt : C * (2 * (realExp (-a)) ^ R / (1 - realExp (-a))) < ε := by
    have h := hR R le_rfl
    have h1mr : 0 < 1 - realExp (-a) := by linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  let g : (Fin 1 → ℝ) → ℝ := fun y => f (y 0) * box1 (-(R : ℝ)) (R : ℝ) (y 0)
  have hg : IsLebInt g :=
    isLebInt1_continuous_mul_box1 hf (by linarith [Nat.cast_nonneg (α := ℝ) R])
  refine ⟨g, hg, ?_⟩
  have hpt : ∀ y : Fin 1 → ℝ, ENNReal.ofReal |f (y 0) - g y| ≤
      ENNReal.ofReal C * (if (R : ℝ) ≤ |y 0| then ENNReal.ofReal (realExp (-a * |y 0|)) else 0) :=
        by
    intro y
    dsimp only [g]
    by_cases hy : -(R : ℝ) ≤ y 0 ∧ y 0 < (R : ℝ)
    · simp only [box1, ite_eq_left hy, mul_one, sub_self, abs_zero, ENNReal.ofReal_zero];
        exact zero_le
    · have hge : (R : ℝ) ≤ |y 0| := by
        by_contra hlt; push Not at hlt
        exact hy ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2⟩
      simp only [box1, ite_eq_right hy, mul_zero, sub_zero, ite_eq_left hge]
      rw [← ENNReal.ofReal_mul hC]
      exact ENNReal.ofReal_le_ofReal (hdom (y 0))
  calc upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |f (y 0) - g y|)
      ≤ upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal C *
          (if (R : ℝ) ≤ |y 0| then ENNReal.ofReal (realExp (-a * |y 0|)) else 0)) :=
            upperInt_mono hpt
    _ ≤ ENNReal.ofReal C * upperInt (fun y : Fin 1 → ℝ =>
          if (R : ℝ) ≤ |y 0| then ENNReal.ofReal (realExp (-a * |y 0|)) else 0) :=
            upperInt_smul_le hC _
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (2 * (realExp (-a)) ^ R / (1 - realExp (-a))) :=
        mul_le_mul_right (upperInt1_exp_tail_le ha R) _
    _ = ENNReal.ofReal (C * (2 * (realExp (-a)) ^ R / (1 - realExp (-a)))) :=
        (ENNReal.ofReal_mul hC).symm
    _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr hR_lt

/-- Quadratic Gaussian exponent domination: for `α > 0`, `exp (-α x² + β |x|) ≤ C * exp (-|x|)`. -/
lemma realExp_quad_dom {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ∃ C > 0, ∀ x : ℝ, realExp (-α * x ^ 2 + β * |x|) ≤ C * realExp (-|x|) := by
  let M : ℝ := (β + 1) ^ 2 / (4 * α)
  refine ⟨realExp M, realExp_pos M, fun x => ?_⟩
  rw [← realExp_add]
  refine realExp_mono ?_
  have hsq : 0 ≤ α * (|x| - (β + 1) / (2 * α)) ^ 2 := mul_nonneg hα.le (sq_nonneg _)
  have hsqx : |x| ^ 2 = x ^ 2 := sq_abs x
  have halg : -α * x ^ 2 + β * |x| - (M + -|x|) = -α * (|x| - (β + 1) / (2 * α)) ^ 2 := by
    dsimp only [M]; rw [← hsqx]; field_simp [hα.ne']; ring
  linarith

/-- Polynomial-times-exponential bound: `|x|^k ≤ k! * realExp |x|`. -/
lemma abs_pow_le_factorial_mul_realExp (x : ℝ) (k : ℕ) :
    |x| ^ k ≤ (k.factorial : ℝ) * realExp |x| := by
  have hterm : |x| ^ k / (k.factorial : ℝ) ≤ realExp |x| := by
    rw [realExp]
    exact (summable_exp_term |x|).le_tsum k fun j _ =>
      div_nonneg (pow_nonneg (abs_nonneg x) j) (factorial_pos_real j).le
  have hf := factorial_pos_real k
  have := (div_le_iff₀ hf).mp hterm
  linarith

/-- Standard 1D Gaussian normalization constant `Z = ∫ exp (-x²/2) dx` (`= √(2π)`). -/
noncomputable def gaussZ : ℝ := lebInt1 (fun x => realExp (-x ^ 2 / 2))

lemma isLebInt1_stdGaussKernel : IsLebInt1 (fun x => realExp (-x ^ 2 / 2)) := by
  obtain ⟨C, hC, hdom⟩ := realExp_quad_dom (by norm_num : (0 : ℝ) < 1 / 2) 0
  refine isLebInt1_of_continuous_exp_dom ?_ hC.le one_pos fun x => ?_
  · exact realExp_continuous.comp (((continuous_id.pow 2).neg).div_const 2)
  · rw [abs_of_pos (realExp_pos _)]
    have h1 := hdom x
    have he1 : -(1 / 2 : ℝ) * x ^ 2 + 0 * |x| = -x ^ 2 / 2 := by ring
    have he2 : (-1 : ℝ) * |x| = -|x| := by ring
    rw [he1] at h1
    rwa [he2]

lemma gaussZ_pos : 0 < gaussZ := by
  have hlb : IsLebInt1 (fun x => realExp (-1 / 2) * box1 0 1 x) :=
    isLebInt1_smul _ (isLebInt1_box1 zero_le_one)
  have hle : lebInt1 (fun x => realExp (-1 / 2) * box1 0 1 x) ≤ gaussZ := by
    refine lebInt1_mono hlb isLebInt1_stdGaussKernel fun x => ?_
    simp only [box1]
    split_ifs with hx
    · rw [mul_one]
      refine realExp_mono ?_
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      linarith
    · rw [mul_zero]; exact (realExp_pos _).le
  rw [lebInt1_smul _ (isLebInt1_box1 zero_le_one), lebInt1_box1 zero_le_one] at hle
  have hpos : 0 < realExp (-1 / 2) * (1 - 0) := by linarith [realExp_pos (-1 / 2)]
  linarith

/-- Exact 1D Gaussian probability density `N(μ, σ²)`. -/
noncomputable def gaussDens (μ σ y : ℝ) : ℝ :=
  (gaussZ * σ)⁻¹ * realExp (-(y - μ) ^ 2 / (2 * σ ^ 2))

lemma gaussDens_pos (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (y : ℝ) : 0 < gaussDens μ σ y := by
  unfold gaussDens
  exact mul_pos (inv_pos.mpr (mul_pos gaussZ_pos hσ)) (realExp_pos _)

lemma gaussDens_continuous (μ σ : ℝ) : Continuous (gaussDens μ σ) := by
  unfold gaussDens
  exact continuous_const.mul (realExp_continuous.comp
    ((((continuous_id.sub continuous_const).pow 2).neg).div_const (2 * σ ^ 2)))

lemma isLebInt1_gaussDens (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) : IsLebInt1 (gaussDens μ σ) := by
  have h1 : IsLebInt1 (fun x => realExp (-((σ⁻¹ * x) ^ 2) / 2)) :=
    isLebInt1_dilate (inv_pos.mpr hσ) isLebInt1_stdGaussKernel
  have h2 := isLebInt1_translate μ h1
  have h3 := isLebInt1_smul (gaussZ * σ)⁻¹ h2
  refine isLebInt_congr h3 fun y => ?_
  dsimp only [gaussDens]
  have hexp : -(σ⁻¹ * (y 0 - μ)) ^ 2 / 2 = -(y 0 - μ) ^ 2 / (2 * σ ^ 2) := by
    field_simp [hσ.ne']
  rw [hexp]

/-- Exact normalization of 1D Gaussian density: `∫ N(μ, σ²)(y) dy = 1`. -/
lemma lebInt1_gaussDens (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) : lebInt1 (gaussDens μ σ) = 1 := by
  have h1 : IsLebInt1 (fun x => realExp (-((σ⁻¹ * x) ^ 2) / 2)) :=
    isLebInt1_dilate (inv_pos.mpr hσ) isLebInt1_stdGaussKernel
  have h2 := isLebInt1_translate μ h1
  have heq : lebInt1 (gaussDens μ σ) =
      (gaussZ * σ)⁻¹ * lebInt1 (fun x => realExp (-((σ⁻¹ * (x - μ)) ^ 2) / 2)) := by
    rw [← lebInt1_smul (gaussZ * σ)⁻¹ h2]
    refine lebInt_congr fun y => ?_
    dsimp only [gaussDens]
    have hexp : -(y 0 - μ) ^ 2 / (2 * σ ^ 2) = -(σ⁻¹ * (y 0 - μ)) ^ 2 / 2 := by
      field_simp [hσ.ne']
    rw [hexp]
  rw [heq, lebInt1_translate μ h1, lebInt1_dilate (inv_pos.mpr hσ) isLebInt1_stdGaussKernel,
    inv_inv]
  change (gaussZ * σ)⁻¹ * (σ * gaussZ) = 1
  have hne : gaussZ * σ ≠ 0 := (mul_pos gaussZ_pos hσ).ne'
  rw [mul_comm σ gaussZ, inv_mul_cancel₀ hne]

lemma isLebInt1_exp_mul_gaussDens (t μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    IsLebInt1 (fun y => realExp (t * y) * gaussDens μ σ y) := by
  have hsq : ∀ y : ℝ, realExp (t * y) * gaussDens μ σ y =
      realExp (μ * t + σ ^ 2 * t ^ 2 / 2) * gaussDens (μ + σ ^ 2 * t) σ y := by
    intro y
    unfold gaussDens
    rw [← mul_assoc, mul_comm (realExp (t * y)), mul_assoc, ← realExp_add,
      mul_left_comm, ← realExp_add]
    congr 2
    field_simp [hσ.ne']; ring
  exact isLebInt_congr (isLebInt1_smul _ (isLebInt1_gaussDens (μ + σ ^ 2 * t) hσ)) (fun y =>
    (hsq (y 0)).symm)

/-- Exact 1D Gaussian MGF: `∫ exp(t y) N(μ, σ²)(y) dy = exp(μ t + σ² t² / 2)`. -/
lemma lebInt1_gauss_mgf (t μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    lebInt1 (fun y => realExp (t * y) * gaussDens μ σ y) = realExp (μ * t + σ ^ 2 * t ^ 2 / 2) := by
  have hsq : ∀ y : ℝ, realExp (t * y) * gaussDens μ σ y =
      realExp (μ * t + σ ^ 2 * t ^ 2 / 2) * gaussDens (μ + σ ^ 2 * t) σ y := by
    intro y
    unfold gaussDens
    rw [← mul_assoc, mul_comm (realExp (t * y)), mul_assoc, ← realExp_add,
      mul_left_comm, ← realExp_add]
    congr 2
    field_simp [hσ.ne']; ring
  have heq : lebInt1 (fun y => realExp (t * y) * gaussDens μ σ y) =
      lebInt1 (fun y => realExp (μ * t + σ ^ 2 * t ^ 2 / 2) * gaussDens (μ + σ ^ 2 * t) σ y) :=
    lebInt_congr fun y => hsq (y 0)
  rw [heq, lebInt1_smul _ (isLebInt1_gaussDens (μ + σ ^ 2 * t) hσ),
    lebInt1_gaussDens (μ + σ ^ 2 * t) hσ, mul_one]

lemma isLebInt1_pow_mul_gaussDens (k : ℕ) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    IsLebInt1 (fun y => (y - μ) ^ k * gaussDens μ σ y) := by
  have h0 : IsLebInt1 (fun x => x ^ k * gaussDens 0 σ x) := by
    have hα : 0 < (2 * σ ^ 2)⁻¹ := inv_pos.mpr (by positivity)
    obtain ⟨C, hC, hdom⟩ := realExp_quad_dom hα 1
    let C' : ℝ := (gaussZ * σ)⁻¹ * (k.factorial : ℝ) * C
    have hC' : 0 ≤ C' := by dsimp only [C']; have := gaussZ_pos; positivity
    refine isLebInt1_of_continuous_exp_dom ?_ hC' one_pos fun x => ?_
    · exact (continuous_id.pow k).mul (gaussDens_continuous 0 σ)
    · rw [abs_mul, abs_pow, abs_of_pos (gaussDens_pos 0 hσ x)]
      unfold gaussDens
      have h1 := abs_pow_le_factorial_mul_realExp x k
      have h2 := hdom x
      have hexp : realExp |x| * realExp (-(x - 0) ^ 2 / (2 * σ ^ 2)) =
          realExp (-(2 * σ ^ 2)⁻¹ * x ^ 2 + 1 * |x|) := by
        rw [← realExp_add]; congr 1; ring
      have hzpos : 0 < (gaussZ * σ)⁻¹ := inv_pos.mpr (mul_pos gaussZ_pos hσ)
      calc |x| ^ k * ((gaussZ * σ)⁻¹ * realExp (-(x - 0) ^ 2 / (2 * σ ^ 2)))
          ≤ ((k.factorial : ℝ) * realExp |x|) *
            ((gaussZ * σ)⁻¹ * realExp (-(x - 0) ^ 2 / (2 * σ ^ 2))) :=
            mul_le_mul_of_nonneg_right h1 (mul_nonneg hzpos.le (realExp_pos _).le)
        _ = (gaussZ * σ)⁻¹ * (k.factorial : ℝ) *
          (realExp |x| * realExp (-(x - 0) ^ 2 / (2 * σ ^ 2))) := by ring
        _ = (gaussZ * σ)⁻¹ * (k.factorial : ℝ) * realExp (-(2 * σ ^ 2)⁻¹ * x ^ 2 + 1 * |x|) := by
          rw [hexp]
        _ ≤ (gaussZ * σ)⁻¹ * (k.factorial : ℝ) * (C * realExp (-|x|)) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg hzpos.le (factorial_pos_real k).le)
        _ = C' * realExp (-1 * |x|) := by dsimp only [C']; ring_nf
  refine isLebInt_congr (isLebInt1_translate μ h0) fun y => ?_
  unfold gaussDens; ring_nf

/-- Exact 1D Gaussian mean: `∫ (y - μ) N(μ, σ²)(y) dy = 0`. -/
lemma lebInt1_gauss_mean (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    lebInt1 (fun y => (y - μ) * gaussDens μ σ y) = 0 := by
  have h0 : IsLebInt1 (fun x => x * gaussDens 0 σ x) := by
    simpa using isLebInt1_pow_mul_gaussDens 1 0 hσ
  have htrans : lebInt1 (fun y => (y - μ) * gaussDens μ σ y) =
    lebInt1 (fun x => x * gaussDens 0 σ x) := by
    rw [← lebInt1_translate μ h0]
    refine lebInt_congr fun y => ?_
    unfold gaussDens; ring_nf
  rw [htrans]
  have hneg : lebInt1 (fun x => (-x) * gaussDens 0 σ (-x)) =
    lebInt1 (fun x => x * gaussDens 0 σ x) :=
    lebInt1_neg h0
  have heven : lebInt1 (fun x => (-x) * gaussDens 0 σ (-x)) =
    -lebInt1 (fun x => x * gaussDens 0 σ x) := by
    have h1 : lebInt1 (fun x => (-x) * gaussDens 0 σ (-x)) =
        lebInt1 (fun x => (-1) * (x * gaussDens 0 σ x)) := by
      refine lebInt_congr fun y => ?_
      unfold gaussDens; ring_nf
    rw [h1, lebInt1_smul (-1) h0]; ring
  linarith

/-- Exact 1D Gaussian variance: `∫ (y - μ)² N(μ, σ²)(y) dy = σ²`. -/
lemma lebInt1_gauss_var (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    lebInt1 (fun y => (y - μ) ^ 2 * gaussDens μ σ y) = σ ^ 2 := by
  -- First prove standard normal variance = 1 via realExp_cosh_sandwich + lebInt1_gauss_mgf!
  have hstd : lebInt1 (fun x => x ^ 2 * gaussDens 0 1 x) = 1 := by
    have hsq_int : IsLebInt1 (fun x => x ^ 2 * gaussDens 0 1 x) := by
      simpa using isLebInt1_pow_mul_gaussDens 2 0 one_pos
    have hbound : ∀ t : ℝ, 0 < t → t ≤ 1 →
        |lebInt1 (fun x => x ^ 2 * gaussDens 0 1 x) - 1| ≤
          t ^ 2 * (1 + 2 * realExp (1 / 2)) := by
      intro t ht0 ht1
      have hmid_int :
        IsLebInt1 (fun x =>
        ((realExp (t * x) + realExp (-(t * x)) - 2) / t ^ 2) * gaussDens 0 1 x) := by
        have h1 := isLebInt1_exp_mul_gaussDens t 0 one_pos
        have h2 : IsLebInt1 (fun x => realExp (-(t * x)) * gaussDens 0 1 x) := by
          convert isLebInt1_exp_mul_gaussDens (-t) 0 one_pos using 1; ext y; congr 1; ring
        have h3 := isLebInt1_smul (-2) (isLebInt1_gaussDens 0 one_pos)
        have h4 := isLebInt1_smul (t ^ 2)⁻¹ (isLebInt1_add (isLebInt1_add h1 h2) h3)
        refine isLebInt_congr h4 fun y => ?_; ring
      have hmid_val :
        lebInt1 (fun x => ((realExp (t * x) + realExp (-(t * x)) - 2) / t ^ 2) * gaussDens 0 1 x) =
          2 * (realExp (t ^ 2 / 2) - 1) / t ^ 2 := by
        have h1 := isLebInt1_exp_mul_gaussDens t 0 one_pos
        have h2 : IsLebInt1 (fun x => realExp (-(t * x)) * gaussDens 0 1 x) := by
          convert isLebInt1_exp_mul_gaussDens (-t) 0 one_pos using 1; ext y; congr 1; ring
        have h3 := isLebInt1_smul (-2) (isLebInt1_gaussDens 0 one_pos)
        have heq :
          lebInt1 (fun x =>
          ((realExp (t * x) + realExp (-(t * x)) - 2) / t ^ 2) * gaussDens 0 1 x) =
            lebInt1 (fun x => (t ^ 2)⁻¹ * ((realExp (t * x) * gaussDens 0 1 x +
              realExp (-(t * x)) * gaussDens 0 1 x) + (-2) * gaussDens 0 1 x)) :=
          lebInt_congr fun y => by ring
        rw [heq, lebInt1_smul _ (isLebInt1_add (isLebInt1_add h1 h2) h3),
          lebInt1_add (isLebInt1_add h1 h2) h3, lebInt1_add h1 h2,
          lebInt1_smul (-2) (isLebInt1_gaussDens 0 one_pos),
          lebInt1_gaussDens 0 one_pos, lebInt1_gauss_mgf t 0 one_pos]
        have hm2 : lebInt1 (fun x => realExp (-(t * x)) * gaussDens 0 1 x) = realExp (t ^ 2 / 2) :=
          by
          have h := lebInt1_gauss_mgf (-t) 0 one_pos
          have heq2 : lebInt1 (fun x => realExp (-(t * x)) * gaussDens 0 1 x) =
              lebInt1 (fun x => realExp ((-t) * x) * gaussDens 0 1 x) :=
            lebInt_congr fun y => by dsimp only; rw [neg_mul]
          rw [heq2, h]; congr 1; ring
        rw [hm2]
        have ht2 : t ^ 2 ≠ 0 := (sq_pos_of_pos ht0).ne'
        field_simp [ht2]; ring
      have hrhs_int :
        IsLebInt1 (fun x => (x ^ 2 + t ^ 2 * (realExp x + realExp (-x))) * gaussDens 0 1 x) := by
        have h1 : IsLebInt1 (fun x => realExp x * gaussDens 0 1 x) := by
          convert isLebInt1_exp_mul_gaussDens 1 0 one_pos using 1; ext y; simp
        have h2 : IsLebInt1 (fun x => realExp (-x) * gaussDens 0 1 x) := by
          convert isLebInt1_exp_mul_gaussDens (-1) 0 one_pos using 1; ext y; simp
        have h3 := isLebInt1_add hsq_int (isLebInt1_smul (t ^ 2) (isLebInt1_add h1 h2))
        refine isLebInt_congr h3 fun y => ?_; ring
      have hrhs_val :
        lebInt1 (fun x => (x ^ 2 + t ^ 2 * (realExp x + realExp (-x))) * gaussDens 0 1 x) =
          lebInt1 (fun x => x ^ 2 * gaussDens 0 1 x) + t ^ 2 * (2 * realExp (1 / 2)) := by
        have h1 : IsLebInt1 (fun x => realExp x * gaussDens 0 1 x) := by
          convert isLebInt1_exp_mul_gaussDens 1 0 one_pos using 1; ext y; simp
        have h2 : IsLebInt1 (fun x => realExp (-x) * gaussDens 0 1 x) := by
          convert isLebInt1_exp_mul_gaussDens (-1) 0 one_pos using 1; ext y; simp
        have heq :
          lebInt1 (fun x => (x ^ 2 + t ^ 2 * (realExp x + realExp (-x))) * gaussDens 0 1 x) =
            lebInt1 (fun x => x ^ 2 * gaussDens 0 1 x +
              t ^ 2 * (realExp x * gaussDens 0 1 x + realExp (-x) * gaussDens 0 1 x)) :=
          lebInt_congr fun y => by ring
        rw [heq, lebInt1_add hsq_int (isLebInt1_smul (t ^ 2) (isLebInt1_add h1 h2)),
          lebInt1_smul (t ^ 2) (isLebInt1_add h1 h2), lebInt1_add h1 h2]
        have hm1 : lebInt1 (fun x => realExp x * gaussDens 0 1 x) = realExp (1 / 2) := by
          have h := lebInt1_gauss_mgf 1 0 one_pos
          have heq1 : lebInt1 (fun x => realExp x * gaussDens 0 1 x) =
              lebInt1 (fun x => realExp (1 * x) * gaussDens 0 1 x) := lebInt_congr fun y => by simp
          rw [heq1, h]; congr 1; ring
        have hm2 : lebInt1 (fun x => realExp (-x) * gaussDens 0 1 x) = realExp (1 / 2) := by
          have h := lebInt1_gauss_mgf (-1) 0 one_pos
          have heq2 : lebInt1 (fun x => realExp (-x) * gaussDens 0 1 x) =
              lebInt1 (fun x => realExp ((-1) * x) * gaussDens 0 1 x) :=
                lebInt_congr fun y => by simp
          rw [heq2, h]; congr 1; ring
        rw [hm1, hm2]; ring
      have hle1 : lebInt1 (fun x => x ^ 2 * gaussDens 0 1 x) ≤
        2 * (realExp (t ^ 2 / 2) - 1) / t ^ 2 := by
        rw [← hmid_val]
        exact lebInt1_mono hsq_int hmid_int fun x =>
          mul_le_mul_of_nonneg_right (realExp_cosh_sandwich x ht0 ht1).1
            (gaussDens_pos 0 one_pos x).le
      have hle2 : 2 * (realExp (t ^ 2 / 2) - 1) / t ^ 2 ≤
          lebInt1 (fun x => x ^ 2 * gaussDens 0 1 x) + t ^ 2 * (2 * realExp (1 / 2)) := by
        rw [← hmid_val, ← hrhs_val]
        exact lebInt1_mono hmid_int hrhs_int fun x =>
          mul_le_mul_of_nonneg_right (realExp_cosh_sandwich x ht0 ht1).2
            (gaussDens_pos 0 one_pos x).le
      -- Bound |2 * (realExp (t^2 / 2) - 1) / t^2 - 1| ≤ t^2 via realExp_taylor1_bound
      have ht_small : |t ^ 2 / 2| ≤ 1 := by
        rw [abs_of_nonneg (by positivity)]; nlinarith
      have htaylor := realExp_taylor1_bound ht_small
      rw [abs_of_nonneg (by positivity : 0 ≤ t ^ 2 / 2)] at htaylor
      have hmid_err : |2 * (realExp (t ^ 2 / 2) - 1) / t ^ 2 - 1| ≤ t ^ 2 := by
        have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht0
        have heq_err : 2 * (realExp (t ^ 2 / 2) - 1) / t ^ 2 - 1 =
            2 * (realExp (t ^ 2 / 2) - (1 + t ^ 2 / 2)) / t ^ 2 := by
          field_simp [ht2_pos.ne']; ring
        rw [heq_err, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos ht2_pos,
          div_le_iff₀ ht2_pos]
        have hcalc : 2 * (2 * (t ^ 2 / 2) ^ 2) = t ^ 2 * t ^ 2 := by ring
        linarith
      rw [abs_le] at hmid_err ⊢
      constructor <;> linarith
    -- Send t → 0+ to conclude |lebInt1 (x^2 * gaussDens 0 1) - 1| = 0
    by_contra hne
    have hpos : 0 < |lebInt1 (fun x => x ^ 2 * gaussDens 0 1 x) - 1| :=
      abs_pos.mpr (sub_ne_zero.mpr hne)
    let C : ℝ := 1 + 2 * realExp (1 / 2)
    have hC : 0 < C := by dsimp only [C]; linarith [realExp_pos (1 / 2)]
    let t : ℝ := min 1 (Real.sqrt (|lebInt1 (fun x => x ^ 2 * gaussDens 0 1 x) - 1| / (2 * C)))
    have ht0 : 0 < t := lt_min one_pos (Real.sqrt_pos.mpr (div_pos hpos (by linarith)))
    have ht1 : t ≤ 1 := min_le_left _ _
    have ht_le : t ≤ Real.sqrt (|lebInt1 (fun x => x ^ 2 * gaussDens 0 1 x) - 1| / (2 * C)) :=
      min_le_right _ _
    have ht2_le : t ^ 2 ≤ |lebInt1 (fun x => x ^ 2 * gaussDens 0 1 x) - 1| / (2 * C) := by
      have hsq := mul_le_mul ht_le ht_le ht0.le (Real.sqrt_nonneg _)
      rw [← sq, Real.mul_self_sqrt (by positivity)] at hsq
      exact hsq
    have hmul : t ^ 2 * C ≤ |lebInt1 (fun x => x ^ 2 * gaussDens 0 1 x) - 1| / 2 := by
      have := mul_le_mul_of_nonneg_right ht2_le hC.le
      have hcancel : |lebInt1 (fun x => x ^ 2 * gaussDens 0 1 x) - 1| / (2 * C) * C =
          |lebInt1 (fun x => x ^ 2 * gaussDens 0 1 x) - 1| / 2 := by field_simp [hC.ne']
      linarith
    have hb := hbound t ht0 ht1
    linarith
  -- Reduce general (μ, σ) to (0, 1) via translation + dilation!
  have h0_int : IsLebInt1 (fun x => x ^ 2 * gaussDens 0 1 x) := by
    simpa using isLebInt1_pow_mul_gaussDens 2 0 one_pos
  have hdil_int := isLebInt1_dilate (inv_pos.mpr hσ) h0_int
  have htr_int := isLebInt1_translate μ hdil_int
  have heq : lebInt1 (fun y => (y - μ) ^ 2 * gaussDens μ σ y) =
      σ * lebInt1 (fun y => (σ⁻¹ * (y - μ)) ^ 2 * gaussDens 0 1 (σ⁻¹ * (y - μ))) := by
    rw [← lebInt1_smul σ htr_int]
    refine lebInt_congr fun y => ?_
    dsimp only [gaussDens]
    have hZne : gaussZ ≠ 0 := gaussZ_pos.ne'
    have he1 : -(y 0 - μ) ^ 2 / (2 * σ ^ 2) = -(σ⁻¹ * (y 0 - μ) - 0) ^ 2 / (2 * 1 ^ 2) := by
      field_simp [hσ.ne']; ring
    rw [he1]
    field_simp [hσ.ne', hZne]
  rw [heq, lebInt1_translate μ hdil_int, lebInt1_dilate (inv_pos.mpr hσ) h0_int, inv_inv, hstd]
  ring

end DaniellLebesgue

/-! ## Section 3B: Gaussian Tensor Completion Model, Exact `L²` Space, Likelihood-Ratio Gram
Kernel, and CRLBs -/

section ObservationModel

/-- A sample of `n` i.i.d. uniformly-observed noisy tensor entries `(ω_t, Y_t)`. -/
abbrev Sample {m : ℕ} (d : Fin m → ℕ) (n : ℕ) := Fin n → (TensorIdx d × ℝ)

/-- Joint Gaussian density of `Y = (Y_1, ..., Y_n)` given sampling locations `ω` under tensor `T`.
-/
noncomputable def obsDens {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T : Tensor d) (σ : ℝ) (ω : Fin n → TensorIdx d) (y : Fin n → ℝ) : ℝ :=
  ∏ t : Fin n, gaussDens (T (ω t)) σ (y t)

lemma obsDens_pos {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T : Tensor d) {σ : ℝ} (hσ : 0 < σ) (ω : Fin n → TensorIdx d) (y : Fin n → ℝ) :
    0 < obsDens T σ ω y :=
  Finset.prod_pos fun t _ => gaussDens_pos (T (ω t)) hσ (y t)

lemma isLebInt_obsDens {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T : Tensor d) {σ : ℝ} (hσ : 0 < σ) (ω : Fin n → TensorIdx d) :
    IsLebInt (obsDens T σ ω) :=
  isLebInt_prod (fun t => gaussDens (T (ω t)) σ) (fun t => isLebInt1_gaussDens (T (ω t)) hσ)

lemma lebInt_obsDens {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T : Tensor d) {σ : ℝ} (hσ : 0 < σ) (ω : Fin n → TensorIdx d) :
    lebInt (obsDens T σ ω) = 1 := by
  change lebInt (fun y : Fin n → ℝ => ∏ t : Fin n, gaussDens (T (ω t)) σ (y t)) = 1
  rw [lebInt_prod (fun t => gaussDens (T (ω t)) σ) (fun t => isLebInt1_gaussDens (T (ω t)) hσ)]
  exact Finset.prod_eq_one fun t _ => lebInt1_gaussDens (T (ω t)) hσ

/-- Exact expectation under uniform sampling of `n` entries with i.i.d. `N(0, σ²)` noise. -/
noncomputable def expect {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T : Tensor d) (σ : ℝ) (g : Sample d n → ℝ) : ℝ :=
  ((dStar d : ℝ) ^ n)⁻¹ * ∑ ω : Fin n → TensorIdx d,
    lebInt (fun y : Fin n → ℝ => g (fun t => (ω t, y t)) * obsDens T σ ω y)

/-- Exact `L²(P_{T₀})` membership: for every index pattern `ω`, `g(ω, ·)` is approximable
in `L²(obsDens T₀ σ ω)` by finite step functions. -/
def IsL2 {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T₀ : Tensor d) (σ : ℝ) (g : Sample d n → ℝ) : Prop :=
  ∀ (ω : Fin n → TensorIdx d), ∀ ε > 0, ∃ L : List (ℝ × Box n),
    upperInt (fun y : Fin n → ℝ =>
      ENNReal.ofReal ((g (fun t => (ω t, y t)) - evalStep L y) ^ 2 * obsDens T₀ σ ω y)) <
    ENNReal.ofReal ε

/-- Exact variance of a scalar estimator `g` under `P_{T₀}`. -/
noncomputable def var {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T₀ : Tensor d) (σ : ℝ) (g : Sample d n → ℝ) : ℝ :=
  expect T₀ σ (fun z => (g z - expect T₀ σ g) ^ 2)

/-- Exact covariance of two scalar estimators `f, h` under `P_{T₀}`. -/
noncomputable def cov {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T₀ : Tensor d) (σ : ℝ) (f h : Sample d n → ℝ) : ℝ :=
  expect T₀ σ (fun z => (f z - expect T₀ σ f) * (h z - expect T₀ σ h))

/-- Intersection of two half-open `n`-dimensional boxes. -/
def interBox {n : ℕ} (B₁ B₂ : Box n) : Box n :=
  ⟨fun t => max (B₁.lo t) (B₂.lo t),
   fun t => max (max (B₁.lo t) (B₂.lo t)) (min (B₁.hi t) (B₂.hi t)),
   fun _t => le_max_left _ _⟩

lemma boxInd_interBox {n : ℕ} (B₁ B₂ : Box n) (y : Fin n → ℝ) :
    boxInd (interBox B₁ B₂) y = boxInd B₁ y * boxInd B₂ y := by
  simp only [boxInd, interBox, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  simp only [box1]
  by_cases h1 : B₁.lo t ≤ y t ∧ y t < B₁.hi t
  · by_cases h2 : B₂.lo t ≤ y t ∧ y t < B₂.hi t
    · have hm : max (B₁.lo t) (B₂.lo t) ≤ y t ∧
        y t < max (max (B₁.lo t) (B₂.lo t)) (min (B₁.hi t) (B₂.hi t)) :=
        ⟨max_le h1.1 h2.1, lt_max_of_lt_right (lt_min h1.2 h2.2)⟩
      rw [ite_eq_left hm, ite_eq_left h1, ite_eq_left h2, mul_one]
    · have hnot : ¬(max (B₁.lo t) (B₂.lo t) ≤ y t ∧
          y t < max (max (B₁.lo t) (B₂.lo t)) (min (B₁.hi t) (B₂.hi t))) := by
        rintro ⟨ha, hb⟩
        have hy2 : B₂.lo t ≤ y t := le_trans (le_max_right _ _) ha
        have hlt_min : y t < min (B₁.hi t) (B₂.hi t) := by
          rcases lt_max_iff.mp hb with hbad | hok
          · linarith
          · exact hok
        exact h2 ⟨hy2, lt_of_lt_of_le hlt_min (min_le_right _ _)⟩
      rw [ite_eq_right hnot, ite_eq_left h1, ite_eq_right h2, mul_zero]
  · have hnot : ¬(max (B₁.lo t) (B₂.lo t) ≤ y t ∧
        y t < max (max (B₁.lo t) (B₂.lo t)) (min (B₁.hi t) (B₂.hi t))) := by
      rintro ⟨ha, hb⟩
      have hy1 : B₁.lo t ≤ y t := le_trans (le_max_left _ _) ha
      have hlt_min : y t < min (B₁.hi t) (B₂.hi t) := by
        rcases lt_max_iff.mp hb with hbad | hok
        · linarith
        · exact hok
      exact h1 ⟨hy1, lt_of_lt_of_le hlt_min (min_le_left _ _)⟩
    rw [ite_eq_right hnot, ite_eq_right h1, zero_mul]

/-- Pointwise product of two step-function representations. -/
def mulStep {n : ℕ} (L₁ L₂ : List (ℝ × Box n)) : List (ℝ × Box n) :=
  L₁.flatMap fun p => L₂.map fun q => (p.1 * q.1, interBox p.2 q.2)

lemma evalStep_mulStep {n : ℕ} (L₁ L₂ : List (ℝ × Box n)) (y : Fin n → ℝ) :
    evalStep (mulStep L₁ L₂) y = evalStep L₁ y * evalStep L₂ y := by
  have hone : ∀ p : ℝ × Box n,
      evalStep (L₂.map fun q => (p.1 * q.1, interBox p.2 q.2)) y =
        (p.1 * boxInd p.2 y) * evalStep L₂ y := by
    intro p
    induction L₂ with
    | nil => simp [evalStep]
    | cons q L₂ ih =>
        simp only [evalStep, List.map_cons, List.sum_cons, boxInd_interBox] at ih ⊢
        rw [ih]; ring
  induction L₁ with
  | nil => simp [mulStep, evalStep]
  | cons p L₁ ih =>
      simp only [mulStep, List.flatMap_cons] at ih ⊢
      rw [evalStep_append, hone p, ih]
      simp only [evalStep, List.map_cons, List.sum_cons]
      ring

lemma isLebInt_boxInd_mul_obsDens {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T₀ : Tensor d) {σ : ℝ} (_hσ : 0 < σ) (ω : Fin n → TensorIdx d) (B : Box n) :
    IsLebInt (fun y : Fin n → ℝ => boxInd B y * obsDens T₀ σ ω y) := by
  have hprod :
    IsLebInt (fun y : Fin n → ℝ =>
    ∏ t : Fin n, (gaussDens (T₀ (ω t)) σ (y t) * box1 (B.lo t) (B.hi t) (y t))) :=
    isLebInt_prod (fun t x => gaussDens (T₀ (ω t)) σ x * box1 (B.lo t) (B.hi t) x)
      fun t => isLebInt1_continuous_mul_box1 (gaussDens_continuous (T₀ (ω t)) σ) (B.le t)
  refine isLebInt_congr hprod fun y => ?_
  dsimp only [boxInd, obsDens]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun t _ => mul_comm _ _

lemma isLebInt_evalStep_mul_obsDens {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    (T₀ : Tensor d) {σ : ℝ} (hσ : 0 < σ) (ω : Fin n → TensorIdx d) (L : List (ℝ × Box n)) :
    IsLebInt (fun y : Fin n → ℝ => evalStep L y * obsDens T₀ σ ω y) := by
  induction L with
  | nil =>
      refine isLebInt_congr isLebInt_zero fun y => by simp [evalStep]
  | cons p L ih =>
      have h1 := isLebInt_smul p.1 (isLebInt_boxInd_mul_obsDens T₀ hσ ω p.2)
      refine isLebInt_congr (isLebInt_add h1 ih) fun y => ?_
      simp only [evalStep, List.map_cons, List.sum_cons]; ring

lemma isL2_upperInt_sq_lt_top {m : ℕ} {d : Fin m → ℕ} {n : ℕ}
    {T₀ : Tensor d} {σ : ℝ} (hσ : 0 < σ) {g : Sample d n → ℝ} (hg : IsL2 T₀ σ g)
    (ω : Fin n → TensorIdx d) :
    upperInt (fun y : Fin n → ℝ =>
      ENNReal.ofReal ((g (fun t => (ω t, y t))) ^ 2 * obsDens T₀ σ ω y)) < ⊤ := by
  obtain ⟨L, hL⟩ := hg ω 1 one_pos
  have hstep_sq : IsLebInt (fun y : Fin n → ℝ => (evalStep L y) ^ 2 * obsDens T₀ σ ω y) := by
    refine isLebInt_congr (isLebInt_evalStep_mul_obsDens T₀ hσ ω (mulStep L L)) fun y => ?_
    rw [evalStep_mulStep, sq]
  have hstep_lt :
    upperInt (fun y : Fin n → ℝ => ENNReal.ofReal ((evalStep L y) ^ 2 * obsDens T₀ σ ω y)) < ⊤ := by
    have h := isLebInt_upperInt_lt_top hstep_sq
    refine lt_of_le_of_lt (upperInt_mono fun y => ENNReal.ofReal_le_ofReal ?_) h
    exact le_abs_self _
  have hpt : ∀ y : Fin n → ℝ,
      ENNReal.ofReal ((g (fun t => (ω t, y t))) ^ 2 * obsDens T₀ σ ω y) ≤
        ENNReal.ofReal 2 *
          ENNReal.ofReal ((g (fun t => (ω t, y t)) - evalStep L y) ^ 2 * obsDens T₀ σ ω y) +
        ENNReal.ofReal 2 * ENNReal.ofReal ((evalStep L y) ^ 2 * obsDens T₀ σ ω y) := by
    intro y
    have hw : 0 < obsDens T₀ σ ω y := obsDens_pos T₀ hσ ω y
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq : (g (fun t => (ω t, y t))) ^ 2 ≤
      2 * (g (fun t => (ω t, y t)) - evalStep L y) ^ 2 + 2 * (evalStep L y) ^ 2 := by
      nlinarith [sq_nonneg (g (fun t => (ω t, y t)) - 2 * evalStep L y)]
    nlinarith
  have hle : upperInt (fun y => ENNReal.ofReal ((g (fun t => (ω t, y t))) ^ 2 * obsDens T₀ σ ω y)) ≤
      ENNReal.ofReal 2 *
        upperInt (fun y =>
        ENNReal.ofReal ((g (fun t => (ω t, y t)) - evalStep L y) ^ 2 * obsDens T₀ σ ω y)) +
      ENNReal.ofReal 2 *
        upperInt (fun y => ENNReal.ofReal ((evalStep L y) ^ 2 * obsDens T₀ σ ω y)) := by
    refine le_trans (upperInt_mono hpt) (le_trans (upperInt_add_le _ _) ?_)
    exact add_le_add (upperInt_smul_le (by norm_num) _) (upperInt_smul_le (by norm_num) _)
  refine lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_trans hL ENNReal.ofReal_lt_top)
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hstep_lt


end ObservationModel
end SolveAll.TuckerManifoldIntrinsicCRLB

end

end Papers.tucker_crlb
