module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Perfect Play with 68 Copies of a Bound-Entangled Two-Qutrit State",
Hexagon 2612.05293v1, https://hexagonmath.org/2612.05293v1
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
Adapted from https://github.com/SamPetkov/quantum-game-68/tree/425d08dff9da6a3aaff4cac7e9e78503d89e564a
Upstream framework adapted from Lucas Huff, "Quantum Pseudo-Telepathy with Bound Entanglement"
(Hexagon 2612.02235v1, https://github.com/lucashuff/dscdl-quantum/releases/tag/PPTGame-v1.0.1, MIT License).
Changes: ported to Lean 4 v4.37.0 and PaperLib module layout under Papers.quantum_game_68,
removed set_option directives, and split IcoGame into IcoGame100 and IcoGame to satisfy the
1,500-line file limit.
-/

public import Papers.quantum_game_68.BoundGame
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Complex quantum strategies, PPT distillation obstruction, and generalized polarization

Adapted from Lucas Huff's MIT-licensed `PPTGame.lean` (`hexagon:2612.02235v1`)
and generalized by Samuil Petkov to:
- weighted rational PPT ensembles `BoundGame.WState`,
- arbitrary rational 4-copy polarization caps (`reciprocal_bound_gen`, `split_at_gain`),
- generalized weighted telescoping POVMs (`Direct.report_sum_weighted`) supporting
  variable-gain multi-tier selection games (68-copy game) as well as uniform
  selection games (444-copy and 100-copy games),
- both symmetric and rectangular classical/separable bounds.
-/

@[expose] public section

namespace Papers.quantum_game_68


open scoped BigOperators Kronecker ComplexOrder Matrix
open Finset BoundGame

noncomputable section
namespace PPTCore

variable {I T : Type}

section Interpretation

/-- Column `t` of the unnormalized ensemble, embedded into `ℂ`. -/
def colAmp (E : WState I T) (t : T) : I × I → ℂ :=
  fun p => (E.S t p.1 p.2 : ℂ)

/-- The effect for one label. Its weight may vanish. -/
def effect (F : Frame I) (a : F.L) : Matrix I I ℂ :=
  (F.w a : ℂ) • Matrix.vecMulVec (fun i => (F.x a i : ℂ)) (star fun i => (F.x a i : ℂ))

theorem effect_entry (F : Frame I) (a : F.L) (i j : I) :
    effect F a i j = ↑(F.w a * (F.x a i * F.x a j)) := by
  simp [effect, Matrix.vecMulVec]

theorem effect_psd (F : Frame I) (a : F.L) : (effect F a).PosSemidef := by
  apply (Matrix.posSemidef_vecMulVec_self_star _).smul
  rw [← Complex.ofReal_ratCast, Complex.zero_le_real]
  exact_mod_cast F.hw a

theorem effect_sum [DecidableEq I] {F : Frame I} (h : F.gives BoundGame.diag) :
    ∑ a, effect F a = 1 := by
  ext i j
  rw [Matrix.sum_apply]
  simp only [effect_entry, ← Rat.cast_sum, h i j]
  simp only [BoundGame.diag, Matrix.one_apply]
  split <;> simp

theorem labels_nonempty [Nonempty I] [DecidableEq I] {F : Frame I}
    (h : F.gives BoundGame.diag) : Nonempty F.L := by
  obtain ⟨i⟩ := ‹Nonempty I›
  by_contra! he
  have := h i i
  simp [BoundGame.diag] at this

variable [Fintype I] [Fintype T]

/-- Normalized complex density operator of a weighted rational ensemble `E`. -/
def density (E : WState I T) : Matrix (I × I) (I × I) ℂ :=
  (E.mass : ℂ)⁻¹ • ∑ t, (E.w t : ℂ) • Matrix.vecMulVec (colAmp E t) (star (colAmp E t))

theorem density_entry (E : WState I T) (i j a b : I) :
    density E (i, j) (a, b) = ↑((∑ t, E.w t * (E.S t i j * E.S t a b)) / E.mass) := by
  simp only [density, colAmp, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, star_ratCast, smul_eq_mul, div_eq_inv_mul, Rat.cast_mul, Rat.cast_inv,
    Rat.cast_sum]

theorem density_psd {E : WState I T} (h : Alive E) : (density E).PosSemidef := by
  apply Matrix.PosSemidef.smul
  · apply Matrix.posSemidef_sum
    intro t _
    apply (Matrix.posSemidef_vecMulVec_self_star _).smul
    rw [← Complex.ofReal_ratCast, Complex.zero_le_real]
    exact_mod_cast E.hw t
  · rw [← Rat.cast_inv, ← Complex.ofReal_ratCast, Complex.zero_le_real]
    exact_mod_cast (inv_nonneg.mpr h.pos.le)

theorem density_trace {E : WState I T} (h : Alive E) : (density E).trace = 1 := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply, density_entry, ← Rat.cast_sum]
  suffices (∑ i, ∑ j, (∑ t, E.w t * (E.S t i j * E.S t i j)) / E.mass) = 1 by simp [this]
  simp only [← Finset.sum_div, ← sq]
  simp_rw [show ∀ i, (∑ j, ∑ t, E.w t * E.S t i j ^ 2) = ∑ t, ∑ j, E.w t * E.S t i j ^ 2
    from fun _ => sum_comm]
  rw [sum_comm]
  have he : (∑ t, ∑ i, ∑ j, E.w t * E.S t i j ^ 2) = E.mass := by
    unfold WState.mass
    refine sum_congr rfl fun t _ => ?_
    simp_rw [← mul_sum]
  rw [he]
  exact div_self h.pos.ne'

/-- Partial transpose on the second factor. -/
def ptB {J : Type} (R : Matrix (I × J) (I × J) ℂ) : Matrix (I × J) (I × J) ℂ :=
  Matrix.of fun p q => R (p.1, q.2) (q.1, p.2)

/-- Partial transpose on the first factor. -/
def ptA {J : Type} (R : Matrix (I × J) (I × J) ℂ) : Matrix (I × J) (I × J) ℂ :=
  Matrix.of fun p q => R (q.1, p.2) (p.1, q.2)

theorem ptB_density {E : WState I T} (h : PT E) : ptB (density E) = density E := by
  ext ⟨i, j⟩ ⟨a, b⟩
  simp only [ptB, Matrix.of_apply, density_entry, h i b a j]

theorem ptA_density {E : WState I T} (h : PT E) : ptA (density E) = density E := by
  ext ⟨i, j⟩ ⟨a, b⟩
  simp only [ptA, Matrix.of_apply, density_entry, h a j i b]
  simp only [mul_comm]

theorem born_identity (E : WState I T) (F G : Frame I) (a : F.L) (b : G.L) :
    ((effect F a ⊗ₖ effect G b) * density E).trace = ↑(prob E F G a b) := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
    effect_entry, density_entry, ← Rat.cast_mul, ← Rat.cast_sum, prob]
  congr 1
  simp only [mul_div_assoc', ← Finset.sum_div]
  congr 1
  simp only [amp, sq, sum_mul, mul_sum]
  simp_rw [show ∀ i j k, (∑ l, ∑ t, F.w a * (F.x a i * F.x a k) *
      (G.w b * (G.x b j * G.x b l)) * (E.w t * (E.S t k l * E.S t i j))) =
      ∑ t, ∑ l, F.w a * (F.x a i * F.x a k) *
      (G.w b * (G.x b j * G.x b l)) * (E.w t * (E.S t k l * E.S t i j))
      from fun _ _ _ => sum_comm]
  simp_rw [show ∀ i j, (∑ k, ∑ t, ∑ l, F.w a * (F.x a i * F.x a k) *
      (G.w b * (G.x b j * G.x b l)) * (E.w t * (E.S t k l * E.S t i j))) =
      ∑ t, ∑ k, ∑ l, F.w a * (F.x a i * F.x a k) *
      (G.w b * (G.x b j * G.x b l)) * (E.w t * (E.S t k l * E.S t i j))
      from fun _ _ => sum_comm]
  simp_rw [show ∀ i, (∑ j, ∑ t, ∑ k, ∑ l, F.w a * (F.x a i * F.x a k) *
      (G.w b * (G.x b j * G.x b l)) * (E.w t * (E.S t k l * E.S t i j))) =
      ∑ t, ∑ j, ∑ k, ∑ l, F.w a * (F.x a i * F.x a k) *
      (G.w b * (G.x b j * G.x b l)) * (E.w t * (E.S t k l * E.S t i j))
      from fun _ => sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  ring

end Interpretation

section Probabilities

variable [Fintype I]

open scoped MatrixOrder in
theorem trace_mul_nonneg {A B : Matrix I I ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  classical
  obtain ⟨D, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [Matrix.star_eq_conjTranspose, Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
  exact (hB.mul_mul_conjTranspose_same D).trace_nonneg

theorem trace_mul_real {A B : Matrix I I ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ((A * B).trace.re : ℂ) = (A * B).trace := by
  apply Complex.ext
  · rfl
  · exact (Complex.nonneg_iff.mp (trace_mul_nonneg hA hB)).2

theorem local_sum [DecidableEq I] {A : Type} [Fintype A]
    {E : A → Matrix I I ℂ} (hE : ∑ a, E a = 1) {R : Matrix I I ℂ} (tr : R.trace = 1) :
    ∑ a, (E a * R).trace.re = 1 := by
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hE, Matrix.one_mul, tr]
  rfl

/-- Real part of the Born-rule trace `Re Tr((E ⊗ H) R)`. -/
def born (R : Matrix (I × I) (I × I) ℂ) (E H : Matrix I I ℂ) : ℝ :=
  ((E ⊗ₖ H) * R).trace.re

theorem born_product {X Y E H : Matrix I I ℂ}
    (hx : X.PosSemidef) (hy : Y.PosSemidef) (he : E.PosSemidef) (hh : H.PosSemidef) :
    born (X ⊗ₖ Y) E H = (E * X).trace.re * (H * Y).trace.re := by
  rw [born, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
    ← trace_mul_real he hx, ← trace_mul_real hh hy, ← Complex.ofReal_mul, Complex.ofReal_re]
  rfl

theorem born_sum_right {B : Type} [Fintype B] (R : Matrix (I × I) (I × I) ℂ)
    (E : Matrix I I ℂ) (H : B → Matrix I I ℂ) :
    ∑ b, born R E (H b) = born R E (∑ b, H b) := by
  unfold born
  have he : (E ⊗ₖ (∑ b, H b)) = ∑ b, (E ⊗ₖ H b) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp [Matrix.sum_apply, mul_sum]
  rw [he, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]

theorem born_sum_left {A : Type} [Fintype A] (R : Matrix (I × I) (I × I) ℂ)
    (E : A → Matrix I I ℂ) (H : Matrix I I ℂ) :
    ∑ a, born R (E a) H = born R (∑ a, E a) H := by
  unfold born
  have he : ((∑ a, E a) ⊗ₖ H) = ∑ a, (E a ⊗ₖ H) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp [Matrix.sum_apply, sum_mul]
  rw [he, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]

end Probabilities

section Classical

variable {QA QB A B : Type} [Fintype QA] [Fintype QB] [Fintype A] [Fintype B]

/-- Uniform average winning score over rectangular question pairs `QA × QB`. -/
def scoreRect (V p : QA → QB → A → B → ℝ) : ℝ :=
  (∑ q, ∑ r, ∑ a, ∑ b, V q r a b * p q r a b) / ((Fintype.card QA : ℝ) * (Fintype.card QB : ℝ))

/-- Uniform average winning score over symmetric question pairs `Q × Q`. -/
def score {Q : Type} [Fintype Q] (V p : Q → Q → A → B → ℝ) : ℝ :=
  (∑ q, ∑ r, ∑ a, ∑ b, V q r a b * p q r a b) / (Fintype.card Q : ℝ) ^ 2

theorem score_eq_scoreRect {Q : Type} [Fintype Q] (V p : Q → Q → A → B → ℝ) :
    score V p = scoreRect V p := by
  simp [score, scoreRect, sq]

theorem scoreRect_one [Nonempty QA] [Nonempty QB] {V p : QA → QB → A → B → ℝ}
    (h : ∀ q r, ∑ a, ∑ b, V q r a b * p q r a b = 1) : scoreRect V p = 1 := by
  have hqa : 0 < (Fintype.card QA : ℝ) := by exact_mod_cast Fintype.card_pos
  have hqb : 0 < (Fintype.card QB : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold scoreRect
  simp_rw [h]
  simp [(mul_pos hqa hqb).ne']

theorem score_one {Q : Type} [Fintype Q] [Nonempty Q] {V p : Q → Q → A → B → ℝ}
    (h : ∀ q r, ∑ a, ∑ b, V q r a b * p q r a b = 1) : score V p = 1 := by
  rw [score_eq_scoreRect]
  exact scoreRect_one h

theorem gapRect_pos [Nonempty QA] [Nonempty QB] :
    0 < 1 / ((Fintype.card QA : ℝ) * (Fintype.card QB : ℝ)) := by
  have hqa : 0 < (Fintype.card QA : ℝ) := by exact_mod_cast Fintype.card_pos
  have hqb : 0 < (Fintype.card QB : ℝ) := by exact_mod_cast Fintype.card_pos
  exact one_div_pos.mpr (mul_pos hqa hqb)

theorem gap_pos {Q : Type} [Fintype Q] [Nonempty Q] : 0 < 1 / (Fintype.card Q : ℝ) ^ 2 := by
  have hc : 0 < (Fintype.card Q : ℝ) := by exact_mod_cast Fintype.card_pos
  exact one_div_pos.mpr (pow_pos hc _)

omit [Fintype QA] [Fintype QB] [Fintype B] in
theorem pick_max [Nonempty A] (p v : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) :
    ∃ c, ∑ a, p a * v a ≤ v c := by
  obtain ⟨c, -, hc⟩ := exists_max_image univ v univ_nonempty
  refine ⟨c, ?_⟩
  calc
    _ ≤ ∑ a, p a * v c := sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hc a ha) (hp a)
    _ = v c := by rw [← sum_mul, hs, one_mul]

variable [Nonempty QA] [Nonempty QB] [Nonempty A] [Nonempty B]

theorem product_bound_rect {V : QA → QB → A → B → ℝ}
    (det : ∀ (f : QA → A) (g : QB → B),
      ∑ q, ∑ r, V q r (f q) (g r) ≤ (Fintype.card QA : ℝ) * (Fintype.card QB : ℝ) - 1)
    (p : QA → A → ℝ) (s : QB → B → ℝ)
    (hp : ∀ q a, 0 ≤ p q a) (hs : ∀ r b, 0 ≤ s r b)
    (tp : ∀ q, ∑ a, p q a = 1) (ts : ∀ r, ∑ b, s r b = 1) :
    scoreRect V (fun q r a b => p q a * s r b) ≤
      1 - 1 / ((Fintype.card QA : ℝ) * (Fintype.card QB : ℝ)) := by
  choose f hf using fun q => pick_max (p q) (fun a => ∑ r, ∑ b, V q r a b * s r b) (hp q) (tp q)
  choose g hg using fun r => pick_max (s r) (fun b => ∑ q, V q r (f q) b) (hs r) (ts r)
  have hc : 0 < (Fintype.card QA : ℝ) * (Fintype.card QB : ℝ) :=
    mul_pos (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast Fintype.card_pos)
  unfold scoreRect
  rw [div_le_iff₀ hc, sub_mul, one_mul, div_mul_cancel₀ _ hc.ne']
  calc
    _ = ∑ q, ∑ a, p q a * (∑ r, ∑ b, V q r a b * s r b) := by
      apply sum_congr rfl
      intro q _
      rw [sum_comm]
      simp only [mul_sum]
      refine sum_congr rfl fun a _ => sum_congr rfl fun r _ => sum_congr rfl fun b _ => ?_
      ring
    _ ≤ ∑ q, ∑ r, ∑ b, V q r (f q) b * s r b := sum_le_sum fun q _ => hf q
    _ = ∑ r, ∑ b, s r b * ∑ q, V q r (f q) b := by
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      rw [sum_comm]
      simp [mul_sum, mul_comm]
    _ ≤ ∑ r, ∑ q, V q r (f q) (g r) := sum_le_sum fun r _ => hg r
    _ ≤ _ := by rw [sum_comm]; exact det f g

open MeasureTheory in
theorem shared_bound_rect {V : QA → QB → A → B → ℝ}
    (det : ∀ (f : QA → A) (g : QB → B),
      ∑ q, ∑ r, V q r (f q) (g r) ≤ (Fintype.card QA : ℝ) * (Fintype.card QB : ℝ) - 1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Ω → QA → A → ℝ) (s : Ω → QB → B → ℝ)
    (hp : ∀ z q a, 0 ≤ p z q a) (hs : ∀ z r b, 0 ≤ s z r b)
    (tp : ∀ z q, ∑ a, p z q a = 1) (ts : ∀ z r, ∑ b, s z r b = 1)
    (mp : ∀ q a, Measurable fun z => p z q a) (ms : ∀ r b, Measurable fun z => s z r b) :
    scoreRect V (fun q r a b => ∫ z, p z q a * s z r b ∂μ) ≤
      1 - 1 / ((Fintype.card QA : ℝ) * (Fintype.card QB : ℝ)) := by
  have probInt (q : QA) (r : QB) (a : A) (b : B) :
      Integrable (fun z => p z q a * s z r b) μ := by
    apply (integrable_const (1 : ℝ)).mono' ((mp q a).mul (ms r b)).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro z
    change ‖p z q a * s z r b‖ ≤ (1 : ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp z q a) (hs z r b))]
    have pa : p z q a ≤ 1 := (single_le_sum (fun x _ => hp z q x) (mem_univ a)).trans_eq (tp z q)
    have sb : s z r b ≤ 1 := (single_le_sum (fun x _ => hs z r x) (mem_univ b)).trans_eq (ts z r)
    exact (mul_le_of_le_one_left (hs z r b) pa).trans sb
  have h0 (q : QA) (r : QB) (a : A) (b : B) :
      Integrable (fun z => V q r a b * (p z q a * s z r b)) μ :=
    (probInt q r a b).const_mul _
  have h1 (q : QA) (r : QB) (a : A) := integrable_finsetSum univ fun b _ => h0 q r a b
  have h2 (q : QA) (r : QB) := integrable_finsetSum univ fun a _ => h1 q r a
  have h3 (q : QA) := integrable_finsetSum univ fun r _ => h2 q r
  have hi : Integrable (fun z => scoreRect V (fun q r a b => p z q a * s z r b)) μ :=
    (integrable_finsetSum univ fun q _ => h3 q).div_const _
  have h := integral_mono hi
    (integrable_const (1 - 1 / ((Fintype.card QA : ℝ) * (Fintype.card QB : ℝ))))
    (fun z => product_bound_rect det (p z) (s z) (hp z) (hs z) (tp z) (ts z))
  simp only [scoreRect, integral_div, integral_finsetSum univ (fun q _ => h3 q),
    fun q => integral_finsetSum univ (fun r _ => h2 q r),
    fun q r => integral_finsetSum univ (fun a _ => h1 q r a),
    fun q r a => integral_finsetSum univ (fun b _ => h0 q r a b), integral_const_mul] at h
  simpa [scoreRect] using h

open MeasureTheory in
theorem shared_bound {Q : Type} [Fintype Q] [Nonempty Q] {V : Q → Q → A → B → ℝ}
    (det : ∀ (f : Q → A) (g : Q → B),
      ∑ q, ∑ r, V q r (f q) (g r) ≤ (Fintype.card Q : ℝ) ^ 2 - 1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Ω → Q → A → ℝ) (s : Ω → Q → B → ℝ)
    (hp : ∀ z q a, 0 ≤ p z q a) (hs : ∀ z r b, 0 ≤ s z r b)
    (tp : ∀ z q, ∑ a, p z q a = 1) (ts : ∀ z r, ∑ b, s z r b = 1)
    (mp : ∀ q a, Measurable fun z => p z q a) (ms : ∀ r b, Measurable fun z => s z r b) :
    score V (fun q r a b => ∫ z, p z q a * s z r b ∂μ) ≤
      1 - 1 / (Fintype.card Q : ℝ) ^ 2 := by
  rw [score_eq_scoreRect, sq]
  exact shared_bound_rect (by simpa [sq] using det) μ p s hp hs tp ts mp ms

end Classical

section Entanglement

variable [Fintype I] {QA QB A B : Type} [Fintype QA] [Fintype QB] [Fintype A] [Fintype B]

/-- Set of normalized complex bipartite product density matrices on `I × I`. -/
def productStates (I : Type) [Fintype I] : Set (Matrix (I × I) (I × I) ℂ) :=
  {R | ∃ X Y : Matrix I I ℂ, X.PosSemidef ∧ X.trace = 1 ∧ Y.PosSemidef ∧ Y.trace = 1 ∧ R = X ⊗ₖ Y}

/-- Real-linear Bell functional associated with rectangular payoff `V` and POVMs `E`, `H`. -/
def bellRect (V : QA → QB → A → B → ℝ)
    (E : QA → A → Matrix I I ℂ) (H : QB → B → Matrix I I ℂ) :
    Matrix (I × I) (I × I) ℂ →ₗ[ℝ] ℝ where
  toFun R := scoreRect V fun q r a b => born R (E q a) (H r b)
  map_add' X Y := by
    simp only [scoreRect, born, Matrix.trace_add, Complex.add_re, mul_add,
      sum_add_distrib, add_div]
  map_smul' t X := by
    simp only [scoreRect, born, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul,
      Complex.re_ofReal_mul, RingHom.id_apply, smul_eq_mul, ← mul_div_assoc, mul_sum]
    refine congrArg (· / ((Fintype.card QA : ℝ) * (Fintype.card QB : ℝ))) ?_
    refine sum_congr rfl fun q _ => sum_congr rfl fun r _ =>
      sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    ring

/-- Real-linear Bell functional associated with symmetric payoff `V` and POVMs `E`, `H`. -/
def bell {Q : Type} [Fintype Q] (V : Q → Q → A → B → ℝ)
    (E : Q → A → Matrix I I ℂ) (H : Q → B → Matrix I I ℂ) :
    Matrix (I × I) (I × I) ℂ →ₗ[ℝ] ℝ where
  toFun R := score V fun q r a b => born R (E q a) (H r b)
  map_add' X Y := by
    simp only [score, born, Matrix.trace_add, Complex.add_re, mul_add,
      sum_add_distrib, add_div]
  map_smul' t X := by
    simp only [score, born, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul,
      Complex.re_ofReal_mul, RingHom.id_apply, smul_eq_mul, ← mul_div_assoc, mul_sum]
    refine congrArg (· / (Fintype.card Q : ℝ) ^ 2) ?_
    refine sum_congr rfl fun q _ => sum_congr rfl fun r _ =>
      sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    ring

theorem separable_bound_rect [DecidableEq I] [Nonempty QA] [Nonempty QB] [Nonempty A] [Nonempty B]
    {V : QA → QB → A → B → ℝ}
    (det : ∀ (f : QA → A) (g : QB → B),
      ∑ q, ∑ r, V q r (f q) (g r) ≤ (Fintype.card QA : ℝ) * (Fintype.card QB : ℝ) - 1)
    {E : QA → A → Matrix I I ℂ} {H : QB → B → Matrix I I ℂ}
    (he : ∀ q a, (E q a).PosSemidef) (hh : ∀ r b, (H r b).PosSemidef)
    (te : ∀ q, ∑ a, E q a = 1) (th : ∀ r, ∑ b, H r b = 1)
    {R : Matrix (I × I) (I × I) ℂ} (sep : R ∈ closure (convexHull ℝ (productStates I))) :
    bellRect V E H R ≤ 1 - 1 / ((Fintype.card QA : ℝ) * (Fintype.card QB : ℝ)) := by
  let C := {R | bellRect V E H R ≤ 1 - 1 / ((Fintype.card QA : ℝ) * (Fintype.card QB : ℝ))}
  have cl : IsClosed C :=
    isClosed_le (bellRect V E H).continuous_of_finiteDimensional continuous_const
  have cv : Convex ℝ C := convex_halfSpace_le (bellRect V E H).isLinear _
  suffices h : productStates I ⊆ C from closure_minimal (convexHull_min h cv) cl sep
  rintro _ ⟨X, Y, hx, tx, hy, ty, rfl⟩
  change scoreRect V (fun q r a b => born (X ⊗ₖ Y) (E q a) (H r b)) ≤ _
  simp_rw [fun q r a b => born_product hx hy (he q a) (hh r b)]
  exact product_bound_rect det _ _
    (fun q a => (Complex.nonneg_iff.mp (trace_mul_nonneg (he q a) hx)).1)
    (fun r b => (Complex.nonneg_iff.mp (trace_mul_nonneg (hh r b) hy)).1)
    (fun q => local_sum (te q) tx) (fun r => local_sum (th r) ty)

theorem separable_bound {Q : Type} [Fintype Q] [DecidableEq I]
    [Nonempty Q] [Nonempty A] [Nonempty B]
    {V : Q → Q → A → B → ℝ}
    (det : ∀ (f : Q → A) (g : Q → B),
      ∑ q, ∑ r, V q r (f q) (g r) ≤ (Fintype.card Q : ℝ) ^ 2 - 1)
    {E : Q → A → Matrix I I ℂ} {H : Q → B → Matrix I I ℂ}
    (he : ∀ q a, (E q a).PosSemidef) (hh : ∀ r b, (H r b).PosSemidef)
    (te : ∀ q, ∑ a, E q a = 1) (th : ∀ r, ∑ b, H r b = 1)
    {R : Matrix (I × I) (I × I) ℂ} (sep : R ∈ closure (convexHull ℝ (productStates I))) :
    bell V E H R ≤ 1 - 1 / (Fintype.card Q : ℝ) ^ 2 := by
  have h := separable_bound_rect (by simpa [sq] using det) he hh te th sep
  simpa [bell, bellRect, score_eq_scoreRect, sq] using h

end Entanglement

section Distillation

theorem ptB_filter {J U W : Type} [Fintype I] [Fintype J]
    (R : Matrix (I × J) (I × J) ℂ) (A : Matrix U I ℂ) (B : Matrix W J ℂ) :
    ptB ((A ⊗ₖ B) * R * (A ⊗ₖ B)ᴴ) =
      (A ⊗ₖ B.map star) * ptB R * (A ⊗ₖ B.map star)ᴴ := by
  apply Matrix.ext
  rintro ⟨i, j⟩ ⟨a, b⟩
  simp only [ptB, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.conjTranspose_apply, Matrix.map_apply, star_mul, star_star, sum_mul]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro l _
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  ring

theorem ptB_separable_map {J U W L : Type} [Fintype I] [Fintype J] [Fintype L]
    {R : Matrix (I × J) (I × J) ℂ} (h : (ptB R).PosSemidef)
    (A : L → Matrix U I ℂ) (B : L → Matrix W J ℂ) :
    (ptB (∑ l, (A l ⊗ₖ B l) * R * (A l ⊗ₖ B l)ᴴ)).PosSemidef := by
  have he : ptB (∑ l, (A l ⊗ₖ B l) * R * (A l ⊗ₖ B l)ᴴ) =
      ∑ l, ptB ((A l ⊗ₖ B l) * R * (A l ⊗ₖ B l)ᴴ) := by
    apply Matrix.ext
    intro p q
    simp [ptB, Matrix.sum_apply]
  rw [he]
  apply Matrix.posSemidef_sum
  intro l _
  rw [ptB_filter]
  exact h.mul_mul_conjTranspose_same _

/-- Single-qubit computational basis index `Fin 2`. -/
abbrev Bit := Fin 2

/-- Two-qubit maximally entangled singlet density matrix. -/
def singlet : Matrix (Bit × Bit) (Bit × Bit) ℂ :=
  let v : Bit × Bit → ℂ := fun p => if p.1 = p.2 then 0 else if p.1 = 0 then 1 else -1
  (1 / 2 : ℂ) • Matrix.vecMulVec v (star v)

theorem ppt_singlet_bound {R : Matrix (Bit × Bit) (Bit × Bit) ℂ} (h : (ptB R).PosSemidef) :
    (singlet * R).trace.re ≤ R.trace.re / 2 := by
  let v : Bit × Bit → ℂ := fun p => if p.1 = p.2 then 1 else 0
  have he : (Matrix.vecMulVec v (star v) * ptB R).trace =
      R.trace - 2 * (singlet * R).trace := by
    simp [Matrix.trace, Matrix.mul_apply, Matrix.vecMulVec, Fintype.sum_prod_type,
      Fin.sum_univ_two, ptB, singlet, v]
    ring
  have hp := (Complex.nonneg_iff.mp
    (trace_mul_nonneg (Matrix.posSemidef_vecMulVec_self_star v) h)).1
  rw [he, Complex.sub_re] at hp
  simp at hp
  linarith

variable [Fintype I] [Fintype T]

/-- Set of unnormalized two-qubit states reachable from copies of `E` by separable filtering. -/
def filtered (E : WState I T) : Set (Matrix (Bit × Bit) (Bit × Bit) ℂ) :=
  {R | ∃ (m k : ℕ) (A B : Fin k → Matrix Bit (Fin m → I) ℂ),
    R = ∑ l, (A l ⊗ₖ B l) * density (blocks (Fin m) E) * (A l ⊗ₖ B l)ᴴ}

theorem filtered_bound {E : WState I T} (h : Alive E) (pt : PT E)
    {R : Matrix (Bit × Bit) (Bit × Bit) ℂ} (hr : R ∈ closure (filtered E)) :
    (singlet * R).trace.re ≤ R.trace.re / 2 := by
  have cl : IsClosed {R : Matrix (Bit × Bit) (Bit × Bit) ℂ |
      (singlet * R).trace.re ≤ R.trace.re / 2} := by
    apply isClosed_le <;> simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply] <;> fun_prop
  refine closure_minimal ?_ cl hr
  rintro _ ⟨m, k, A, B, rfl⟩
  apply ppt_singlet_bound
  apply ptB_separable_map
  rw [ptB_density (pt.blocks (Fin m))]
  exact density_psd (h.blocks (Fin m))

theorem success_fidelity {E : WState I T} (h : Alive E) (pt : PT E)
    {R : Matrix (Bit × Bit) (Bit × Bit) ℂ} (hr : R ∈ closure (filtered E))
    (positive : 0 < R.trace.re) : (singlet * R).trace.re / R.trace.re ≤ 1 / 2 := by
  rw [div_le_iff₀ positive]
  linarith [filtered_bound h pt hr]

theorem singlet_checks : singlet.PosSemidef ∧ singlet.trace = 1 ∧ singlet * singlet = singlet := by
  refine ⟨?_, ?_, ?_⟩
  · apply (Matrix.posSemidef_vecMulVec_self_star _).smul
    norm_num [Complex.nonneg_iff]
  · norm_num [singlet, Matrix.trace, Matrix.vecMulVec, Fintype.sum_prod_type, Fin.sum_univ_two]
  · apply Matrix.ext
    rintro ⟨i, j⟩ ⟨a, b⟩
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      norm_num [singlet, Matrix.mul_apply, Matrix.vecMulVec, Fintype.sum_prod_type,
        Fin.sum_univ_two]

theorem no_singlet {E : WState I T} (h : Alive E) (pt : PT E) :
    singlet ∉ closure (filtered E) := by
  intro hr
  have hb := filtered_bound h pt hr
  rw [singlet_checks.2.2, singlet_checks.2.1, Complex.one_re] at hb
  norm_num at hb

end Distillation

section RationalPSD

open scoped MatrixOrder

/-- Entrywise coercion of a rational matrix `A` into a real matrix. -/
def realM (A : M I) : Matrix I I ℝ := Matrix.of fun i j => ↑(A i j)

theorem realM_injective : Function.Injective (realM (I := I)) := by
  intro A B h
  funext i j
  have e : (A i j : ℝ) = (B i j : ℝ) := congrArg (fun N => N i j) h
  exact_mod_cast e

theorem realM_diag [DecidableEq I] : realM (BoundGame.diag : M I) = 1 := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j <;> simp [realM, BoundGame.diag, Matrix.one_apply, h]

theorem realM_add (A B : M I) : realM (A + B) = realM A + realM B := by
  ext i j; simp [realM]

theorem realM_sub (A B : M I) : realM (A - B) = realM A - realM B := by
  ext i j; simp [realM]

theorem realM_smul (c : ℚ) (A : M I) : realM (c • A) = (c : ℝ) • realM A := by
  ext i j; simp [realM]

theorem realM_zero : realM (0 : M I) = 0 := by
  ext i j; simp [realM]

theorem cone_psd {P : V I → Prop} {A : M I} (h : Cone P A) :
    (realM A).PosSemidef := by
  induction h with
  | zero => rw [realM_zero]; exact .zero
  | gen x _ =>
    have e : realM (ket x) =
        Matrix.vecMulVec (fun i => (x i : ℝ)) (star fun i => (x i : ℝ)) := by
      ext i j; simp [realM, ket, Matrix.vecMulVec]
    rw [e]
    exact Matrix.posSemidef_vecMulVec_self_star _
  | add _ _ h1 h2 => rw [realM_add]; exact h1.add h2
  | scale c hc _ h => rw [realM_smul]; exact h.smul (by exact_mod_cast hc)

/-- Single Gaussian-elimination Schur-complement step peeling off index `k`. -/
def peel (A : M I) (k : I) : M I :=
  A - (A k k)⁻¹ • ket (A k)

theorem peel_add {A : M I} {k : I} (hk : 0 ≤ A k k) (hr : Positive (peel A k)) :
    Positive A := by
  have h : Positive ((A k k)⁻¹ • ket (A k)) :=
    .scale _ (inv_nonneg.mpr hk) (.gen _ trivial)
  simpa only [peel, sub_add_cancel] using hr.add h

theorem peel_psd [Finite I] {A : M I} (h : (realM A).PosSemidef) (k : I) :
    (realM (peel A k)).PosSemidef := by
  have := Fintype.ofFinite I
  classical
  let X := realM A
  have sym (i j : I) : X j i = X i j := by simpa using h.isHermitian.apply i j
  let U : Matrix I I ℝ := Matrix.of fun i j =>
    (if i = j then 1 else 0) - if j = k then (X k k)⁻¹ * X k i else 0
  have eq : realM (peel A k) = U * X * Uᴴ := by
    have ex (i j : I) : (U * X) i j = X i j - (X k k)⁻¹ * X k i * X k j := by
      simp [U, Matrix.mul_apply, sub_mul, ite_mul, sum_sub_distrib]
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    simp only [ex, Matrix.conjTranspose_apply, star_trivial]
    have u (l : I) : U j l = (if j = l then 1 else 0) -
        if l = k then (X k k)⁻¹ * X k j else 0 := rfl
    have e0 : realM (peel A k) i j = X i j - (X k k)⁻¹ * (X k i * X k j) := by
      simp [peel, realM, ket, X]
    rw [e0]
    simp only [u, mul_sub, mul_ite, mul_zero, mul_one, sum_sub_distrib,
      sum_ite_eq, sum_ite_eq', mem_univ, ↓reduceIte]
    rw [sym k i]
    by_cases hk : X k k = 0
    · simp [hk]
    · field_simp; ring
  rw [eq]
  exact h.mul_mul_conjTranspose_same _

theorem psd_cone [Finite I] {A : M I} (h : (realM A).PosSemidef) : Positive A := by
  have := Fintype.ofFinite I
  classical
  suffices step : ∀ s : Finset I, ∀ B : M I, (realM B).PosSemidef →
      (∀ i ∉ s, B i i = 0) → Positive B from
    step univ A h (fun _ hi => (hi (mem_univ _)).elim)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro B hb hz
    have tr : (realM B).trace = 0 := by simp [Matrix.trace, realM, hz]
    have he := realM_injective ((hb.trace_eq_zero_iff.mp tr).trans realM_zero.symm)
    rw [he]
    exact .zero
  | @insert k s _ ih =>
    intro B hb hz
    have hnn (C : M I) (hc : (realM C).PosSemidef) (i : I) : 0 ≤ C i i := by
      have h' : 0 ≤ (C i i : ℝ) := hc.diag_nonneg (i := i)
      exact_mod_cast h'
    have hk := hnn B hb k
    have hr := peel_psd hb k
    apply peel_add hk
    apply ih _ hr
    intro i hi
    apply le_antisymm _ (hnn _ hr i)
    by_cases e : i = k
    · subst i
      by_cases z : B k k = 0
      · simp [peel, z]
      · simp [peel, ket, ← mul_assoc, inv_mul_cancel₀ z]
    · have z := hz i (by simp [e, hi])
      change B i i - (B k k)⁻¹ * (B k i * B k i) ≤ 0
      rw [z]
      exact sub_nonpos.mpr (mul_nonneg (inv_nonneg.mpr hk) (mul_self_nonneg _))

/-- Exact three-pivot PSD check on `Fin 3`. -/
def checked3 (A : M (Fin 3)) : Prop :=
  0 ≤ A 0 0 ∧ 0 ≤ peel A 0 1 1 ∧ 0 ≤ peel (peel A 0) 1 2 2 ∧
    ∀ i j, peel (peel (peel A 0) 1) 2 i j = 0

theorem checked3_pos {A : M (Fin 3)} (h : checked3 A) : Positive A := by
  apply peel_add h.1
  apply peel_add h.2.1
  apply peel_add h.2.2.1
  have eq : peel (peel (peel A 0) 1) 2 = 0 := by funext i j; exact h.2.2.2 i j
  rw [eq]
  exact .zero

theorem checked3_le {A : M (Fin 3)} {c : ℚ} (h : checked3 (c • BoundGame.diag - A)) :
    realM A ≤ (c : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hp := cone_psd (checked3_pos h)
  rw [realM_sub, realM_smul, realM_diag] at hp
  exact Matrix.le_iff.mpr hp

end RationalPSD

section DualAndPolarization

open scoped MatrixOrder

/-- Pair of indexed rational vector families with positive weights for dual-frame bounds. -/
structure Twins (I : Type) where
  /-- First vector family. -/
  x : I → V I
  /-- Second (dual) vector family. -/
  y : I → V I
  /-- Positive rational weights. -/
  w : I → ℚ

/-- Weighted outer-product sum `∑ r, w r • ket (x r)`. -/
def gram [Fintype I] (w : I → ℚ) (x : I → V I) : M I :=
  fun i j => ∑ r, w r * (x r i * x r j)

/-- Real matrix whose columns are the vectors `x r`. -/
def col (x : I → V I) : Matrix I I ℝ := Matrix.of fun i r => (x r i : ℝ)

variable [Fintype I] [DecidableEq I]

theorem gram_matrix (w : I → ℚ) (x : I → V I) :
    realM (gram w x) = col x * Matrix.diagonal (fun r => (w r : ℝ)) * (col x)ᵀ := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, realM, gram, col,
    Matrix.of_apply, Rat.cast_sum, Rat.cast_mul]
  exact sum_congr rfl fun _ _ => by ring

omit [DecidableEq I] in
theorem gram_cone {P : V I → Prop} {w : I → ℚ} {x : I → V I}
    (hw : ∀ r, 0 ≤ w r) (hx : ∀ r, P (x r)) : Cone P (gram w x) :=
  Frame.cone ⟨I, inferInstance, x, w, hw⟩ (fun _ _ => rfl) hx

/-- Real weighted Gram matrix of the `x` family of `D`. -/
def Twins.F (D : Twins I) := realM (gram D.w D.x)
/-- Real inverse-weighted Gram matrix of the `y` family of `D`. -/
def Twins.G (D : Twins I) := realM (gram (fun i => (D.w i)⁻¹) D.y)

/-- Biorthogonality condition `x r ⋅ y s = δ_{r,s}` with positive weights. -/
def Dual (D : Twins I) : Prop :=
  (∀ r, 0 < D.w r) ∧ ∀ i j, (∑ r, D.x r i * D.y r j) = BoundGame.diag i j

/-- Dual pair `D` with real operator-norm upper bounds `F ≤ a·I` and `G ≤ b·I`. -/
def Bounded (D : Twins I) (a b : ℝ) : Prop :=
  Dual D ∧ D.F ≤ a • (1 : Matrix I I ℝ) ∧ D.G ≤ b • (1 : Matrix I I ℝ)

theorem Bounded.mono {D : Twins I} {a b a' b' : ℝ}
    (h : Bounded D a b) (ha : a ≤ a') (hb : b ≤ b') : Bounded D a' b' := by
  refine ⟨h.1, ?_, ?_⟩
  · exact h.2.1.trans (Matrix.le_iff.mpr (by
      have e : a' • (1 : Matrix I I ℝ) - a • 1 = (a' - a) • 1 := by
        ext i j; simp [sub_mul]
      rw [e]
      exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr ha)))
  · exact h.2.2.trans (Matrix.le_iff.mpr (by
      have e : b' • (1 : Matrix I I ℝ) - b • 1 = (b' - b) • 1 := by
        ext i j; simp [sub_mul]
      rw [e]
      exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hb)))

theorem Dual.FG {D : Twins I} (hd : Dual D) : D.F * D.G = 1 := by
  have xy : col D.x * (col D.y)ᵀ = 1 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    simp only [col, Matrix.of_apply, Matrix.transpose_apply, ← Rat.cast_mul,
      ← Rat.cast_sum, hd.2, BoundGame.diag, Matrix.one_apply]
    split <;> simp
  have yx : (col D.x)ᵀ * col D.y = 1 := by
    have t := congrArg Matrix.transpose (mul_eq_one_comm.mp xy)
    simpa using t
  let W := Matrix.diagonal fun i => (D.w i : ℝ)
  let Z := Matrix.diagonal fun i => ((D.w i)⁻¹ : ℝ)
  have wz : W * Z = 1 := by
    unfold W Z
    rw [Matrix.diagonal_mul_diagonal]
    have e : ∀ i, (D.w i : ℝ) * ((D.w i)⁻¹ : ℝ) = 1 :=
      fun i => mul_inv_cancel₀ (by exact_mod_cast (hd.1 i).ne')
    simp [e]
  rw [Twins.F, Twins.G, gram_matrix, gram_matrix]
  simp only [Rat.cast_inv]
  change col D.x * W * (col D.x)ᵀ * (col D.y * Z * (col D.y)ᵀ) = 1
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (col D.x)ᵀ, yx, Matrix.mul_one,
    Matrix.mul_assoc _ W, wz, Matrix.mul_one, xy]

theorem swap_bounded {D : Twins I} {a b : ℝ} (h : Bounded D a b) :
    Bounded ⟨D.y, D.x, fun i => (D.w i)⁻¹⟩ b a := by
  refine ⟨⟨fun i => inv_pos.mpr (h.1.1 i), ?_⟩, h.2.2, ?_⟩
  · intro i j
    simpa only [mul_comm, BoundGame.diag, eq_comm] using h.1.2 j i
  · simpa only [Twins.G, Twins.F, inv_inv] using h.2.1

omit [Fintype I] [DecidableEq I] in
theorem unscale_psd {c : ℝ} (hc : 0 < c) {X : Matrix I I ℝ} (h : (c • X).PosSemidef) :
    X.PosSemidef := by
  simpa only [inv_smul_smul₀ hc.ne'] using h.smul (inv_nonneg.mpr hc.le)

/-- General rational reciprocal bound: if `X * Y = 1`, `X ≤ M I`, `Y ≤ M I` with `M > 0`,
    and `M^2 + 1 ≤ S * M`, then `X + Y ≤ S I`. -/
theorem reciprocal_bound_gen {X Y : Matrix I I ℝ} {M S : ℝ} (hM : 0 < M)
    (hMS : M ^ 2 + 1 ≤ S * M)
    (xy : X * Y = 1) (hx : X ≤ M • (1 : Matrix I I ℝ)) (hy : Y ≤ M • (1 : Matrix I I ℝ)) :
    X + Y ≤ S • (1 : Matrix I I ℝ) := by
  have yx := mul_eq_one_comm.mp xy
  have expand (U V : Matrix I I ℝ) (e : U * V = 1) :
      (M • (1 : Matrix I I ℝ) - U) * (M • (1 : Matrix I I ℝ) - V) =
        (M ^ 2 + 1) • (1 : Matrix I I ℝ) - M • (U + V) := by
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      e, smul_add, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have comm : Commute (M • (1 : Matrix I I ℝ) - X) (M • (1 : Matrix I I ℝ) - Y) := by
    rw [commute_iff_eq, expand X Y xy, expand Y X yx, add_comm X Y]
  have h := Commute.mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy) comm
  rw [expand X Y xy] at h
  have h1 : (M • (S • (1 : Matrix I I ℝ) - (X + Y))).PosSemidef := by
    have hdiff : ((S * M - (M ^ 2 + 1)) • (1 : Matrix I I ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (sub_nonneg.mpr hMS)
    have hsum := (Matrix.nonneg_iff_posSemidef.mp h).add hdiff
    have heq : M • (S • (1 : Matrix I I ℝ) - (X + Y)) =
        ((M ^ 2 + 1) • (1 : Matrix I I ℝ) - M • (X + Y)) +
          (S * M - (M ^ 2 + 1)) • (1 : Matrix I I ℝ) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact hsum
  exact Matrix.le_iff.mpr (unscale_psd hM h1)

/-- Polarized sum of rank-one operators `ket (x r + t • y r)` scaled by `w r`. -/
def polarized (D : Twins I) (t : ℚ) : M I :=
  gram (fun r => D.w r / 4) (fun r => D.x r + (t / D.w r) • D.y r)

/-- Single polarized rank-one operator `w r • ket (x r + t • y r)`. -/
def leaf (D : Twins I) (t : ℚ) (r : I) : M I :=
  (D.w r / 4) • ket (D.x r + (t / D.w r) • D.y r)

omit [DecidableEq I] in
theorem leaf_sum (D : Twins I) (t : ℚ) : ∑ r, leaf D t r = polarized D t := by
  funext i j
  rw [sum_at]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem leaf_cone {P : V I → Prop} {D : Twins I} (r : I) (h : 0 < D.w r)
    (hp : ∀ a b : ℚ, P (a • D.x r + b • D.y r)) (t : ℚ) :
    Cone P (leaf D t r) := by
  apply Cone.scale _ (div_nonneg h.le (by norm_num))
  apply Cone.gen
  simpa only [one_smul] using hp 1 (t / D.w r)

omit [DecidableEq I] in
theorem polarized_cone {D : Twins I} (hw : ∀ i, 0 < D.w i) {P : V I → Prop}
    (hp : ∀ r (a b : ℚ), P (a • D.x r + b • D.y r)) (t : ℚ) :
    Cone P (polarized D t) := by
  apply gram_cone (fun r => div_nonneg (hw r).le (by norm_num))
  intro r
  simpa only [one_smul] using hp r (1 : ℚ) (t / D.w r)

theorem polarized_eq {D : Twins I} (hd : Dual D) (t : ℚ) (ht : t ^ 2 = 1) :
    (4 : ℚ) • polarized D t =
      gram D.w D.x + gram (fun i => (D.w i)⁻¹) D.y + (2 * t) • BoundGame.diag := by
  funext i j
  have e : (2 * t) * BoundGame.diag i j =
      t * (∑ r, D.x r i * D.y r j) + t * (∑ r, D.x r j * D.y r i) := by
    rw [hd.2, hd.2]
    have h : BoundGame.diag j i = BoundGame.diag i j := by simp [BoundGame.diag, eq_comm]
    rw [h]
    ring
  simp only [polarized, gram, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, mul_sum,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  have hn := hd.1 r
  field_simp
  ring_nf
  rw [ht]
  ring

theorem polarized_diff {D : Twins I} (hd : Dual D) :
    polarized D 1 - polarized D (-1) = BoundGame.diag := by
  have ex := polarized_eq hd 1 (by norm_num)
  have ey := polarized_eq hd (-1) (by norm_num)
  funext i j
  have hx' := congrFun (congrFun ex i) j
  have hy' := congrFun (congrFun ey i) j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx' hy'
  change polarized D 1 i j - polarized D (-1) i j = BoundGame.diag i j
  linarith

/-- General rational polarization upper bound `L • diag - polarized D 1 ≥ 0`. -/
theorem polarized_ub {D : Twins I} {M L : ℚ} (hM : 0 < M)
    (hML : M ^ 2 + 1 ≤ (4 * L - 2) * M)
    (hd : Bounded D (M : ℝ) (M : ℝ)) :
    Positive (L • BoundGame.diag - polarized D 1) := by
  apply psd_cone
  have ex := polarized_eq hd.1 1 (by norm_num)
  have hreal : (4 : ℝ) • realM (polarized D 1) =
      D.F + D.G + (2 : ℝ) • (1 : Matrix I I ℝ) := by
    have e := congrArg realM ex
    rw [realM_smul, realM_add, realM_add, realM_smul, realM_diag] at e
    norm_num at e
    exact e
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hMLR : (M : ℝ) ^ 2 + 1 ≤ (4 * (L : ℝ) - 2) * (M : ℝ) := by exact_mod_cast hML
  have h := Matrix.le_iff.mp (reciprocal_bound_gen hMR hMLR hd.1.FG hd.2.1 hd.2.2)
  apply unscale_psd (c := 4) (by norm_num)
  rw [realM_sub, realM_smul, realM_diag, smul_sub, hreal]
  have heq : (4 : ℝ) • ((L : ℝ) • (1 : Matrix I I ℝ)) - (D.F + D.G + (2 : ℝ) • 1) =
      (4 * (L : ℝ) - 2) • (1 : Matrix I I ℝ) - (D.F + D.G) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [heq]
  exact h

/-- General split at arbitrary rational gain `p ∈ (0, 1)` with cap `L = p⁻¹`. -/
theorem split_at_gain {D : Twins I} {M p : ℚ} (hM : 0 < M) (hp0 : 0 < p) (hp1 : p < 1)
    (hMp : M ^ 2 + 1 ≤ (4 * p⁻¹ - 2) * M)
    (hd : Bounded D (M : ℝ) (M : ℝ)) {P : V I → Prop}
    (hp : ∀ r (a b : ℚ), P (a • D.x r + b • D.y r)) :
    ∃ s : Split P, s.p = p := by
  let X := polarized D 1
  let Y := polarized D (-1)
  have hx : Cone P X := polarized_cone hd.1.1 hp _
  have hy : Cone P Y := polarized_cone hd.1.1 hp _
  have diff : X - Y = BoundGame.diag := polarized_diff hd.1
  have ub : Positive (p⁻¹ • BoundGame.diag - X) := polarized_ub hM hMp hd
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hfac : 0 ≤ p / (1 - p) := div_nonneg hp0.le h1p.le
  let C := (p / (1 - p)) • Y
  let R := (p / (1 - p)) • (p⁻¹ • BoundGame.diag - X)
  refine ⟨⟨C, R, p, hp0.le, ?_, .scale _ hfac hy, .scale _ hfac ub, ?_⟩, rfl⟩
  · unfold C R
    rw [← diff]
    funext i j
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    have hpne : p ≠ 0 := hp0.ne'
    have h1ne : 1 - p ≠ 0 := h1p.ne'
    field_simp
    ring
  · have e : C + p • R = p • X := by
      unfold C R
      rw [← diff]
      funext i j
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      have hpne : p ≠ 0 := hp0.ne'
      have h1ne : 1 - p ≠ 0 := h1p.ne'
      field_simp
      ring
    rw [e]
    exact .scale _ hp0.le hx

end DualAndPolarization

section Adaptive

variable {J : Type}

/-- Kronecker product of two rational vectors. -/
def pairVec (x : V I) (z : V J) : V (I × J) := fun u => x u.1 * z u.2

/-- Hierarchical branching product of dual pairs `D` and `E`. -/
def branch (D : Twins I) (E : I → Twins J) : Twins (I × J) where
  x r := pairVec (D.x r.1) ((E r.1).x r.2)
  y r := pairVec (D.y r.1) ((E r.1).y r.2)
  w r := D.w r.1 * (E r.1).w r.2

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem branch_dual {D : Twins I} {E : I → Twins J} (h : Dual D) (g : ∀ i, Dual (E i)) :
    Dual (branch D E) := by
  refine ⟨fun r => mul_pos (h.1 r.1) ((g r.1).1 r.2), ?_⟩
  rintro ⟨i, j⟩ ⟨k, l⟩
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ r, D.x r i * D.y r k * (∑ s, (E r).x s j * (E r).y s l) := by
      refine sum_congr rfl fun r _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun s _ => mul_mul_mul_comm _ _ _ _
    _ = BoundGame.diag i k * BoundGame.diag j l := by
      simp_rw [fun r => (g r).2 j l]
      rw [← sum_mul, h.2]
    _ = _ := by
      by_cases e : i = k <;> by_cases f : j = l <;> simp [BoundGame.diag, e, f]

open scoped MatrixOrder in
theorem branch_gram {x : I → V I} {w : I → ℚ} {y : I → J → V J} {v : I → J → ℚ}
    {a c : ℝ} (hw : ∀ i, 0 < w i) (hc : 0 ≤ c)
    (h : realM (gram w x) ≤ a • (1 : Matrix I I ℝ))
    (g : ∀ r, realM (gram (v r) (y r)) ≤ c • (1 : Matrix J J ℝ)) :
    realM (gram (fun r : I × J => w r.1 * v r.1 r.2)
      (fun r => pairVec (x r.1) (y r.1 r.2))) ≤ (a * c) • (1 : Matrix (I × J) (I × J) ℝ) := by
  let L := fun r => realM (w r • ket (x r))
  let R := fun r => realM (gram (v r) (y r))
  have lp (r : I) : (L r).PosSemidef :=
    cone_psd (P := fun _ => True) (.scale _ (hw r).le (.gen _ trivial))
  have hp := (Matrix.le_iff.mp h).kronecker
    ((Matrix.PosSemidef.one (n := J) (R := ℝ)).smul hc)
  have hq : (∑ r, L r ⊗ₖ (c • (1 : Matrix J J ℝ) - R r)).PosSemidef :=
    Matrix.posSemidef_sum _ fun r _ => (lp r).kronecker (Matrix.le_iff.mp (g r))
  apply Matrix.le_iff.mpr
  convert hp.add hq using 1
  apply Matrix.ext
  rintro ⟨i, j⟩ ⟨k, l⟩
  have d : (1 : Matrix (I × J) (I × J) ℝ) (i, j) (k, l) =
      (1 : Matrix I I ℝ) i k * (1 : Matrix J J ℝ) j l := by
    rw [← Matrix.one_kronecker_one]
    rfl
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply,
    Matrix.kronecker_apply, L, R, realM, Matrix.of_apply, d, gram, pairVec, ket, Pi.smul_apply,
    smul_eq_mul, Fintype.sum_prod_type, Rat.cast_sum, Rat.cast_mul, mul_sub, sum_sub_distrib]
  simp only [← sum_mul]
  have e : (∑ r, ∑ s, (w r : ℝ) * ↑(v r s) *
      (↑(x r i) * ↑(y r s j) * (↑(x r k) * ↑(y r s l)))) =
      ∑ r, (w r : ℝ) * (↑(x r i) * ↑(x r k)) *
        ∑ s, (v r s : ℝ) * (↑(y r s j) * ↑(y r s l)) := by
    apply sum_congr rfl
    intro r _
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [e]
  ring

theorem branch_bounded {D : Twins I} {E : I → Twins J} {a b c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : Bounded D a b) (g : ∀ i, Bounded (E i) c d) :
    Bounded (branch D E) (a * c) (b * d) := by
  refine ⟨branch_dual h.1 (fun i => (g i).1), ?_, ?_⟩
  · exact branch_gram (x := D.x) (v := fun r => (E r).w) (y := fun r => (E r).x)
      h.1.1 hc h.2.1 (fun r => (g r).2.1)
  · simp only [Twins.G, branch, mul_inv]
    exact branch_gram (x := D.y) (w := fun r => (D.w r)⁻¹)
      (v := fun r i => ((E r).w i)⁻¹) (y := fun r => (E r).y)
      (fun r => inv_pos.mpr (h.1.1 r)) hd h.2.2 (fun r => (g r).2.2)

/-- Reindexing of a `Twins` family along an equivalence `e : J ≃ I`. -/
def relabel (e : J ≃ I) (D : Twins I) : Twins J where
  x r i := D.x (e r) (e i)
  y r i := D.y (e r) (e i)
  w r := D.w (e r)

open scoped MatrixOrder in
theorem relabel_le (e : J ≃ I) {w : I → ℚ} {x : I → V I} {c : ℝ}
    (h : realM (gram w x) ≤ c • (1 : Matrix I I ℝ)) :
    realM (gram (fun r => w (e r)) (fun r i => x (e r) (e i))) ≤
      c • (1 : Matrix J J ℝ) := by
  apply Matrix.le_iff.mpr
  have hp := (Matrix.le_iff.mp h).submatrix e
  convert hp using 1
  apply Matrix.ext
  intro i j
  simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply,
    e.injective.eq_iff, realM, Matrix.of_apply, gram]
  rw [← Equiv.sum_comp e (fun r => w r * (x r (e i) * x r (e j)))]

theorem relabel_bounded (e : J ≃ I) {D : Twins I} {a b : ℝ} (h : Bounded D a b) :
    Bounded (relabel e D) a b := by
  refine ⟨⟨fun i => h.1.1 (e i), ?_⟩, relabel_le e (x := D.x) (w := D.w) h.2.1,
    relabel_le e (x := D.y) (w := fun i => (D.w i)⁻¹) h.2.2⟩
  intro i j
  have hxy := h.1.2 (e i) (e j)
  rw [← Equiv.sum_comp e (fun r => D.x r (e i) * D.y r (e j))] at hxy
  simpa only [relabel, BoundGame.diag, e.injective.eq_iff] using hxy

end Adaptive

section DirectTelescope

variable {I K T : Type} {m n : ℕ}

/-- Linear map inserting a matrix into slot `k` of a tensor product `tenM U`. -/
def slotAt [Fintype K] [DecidableEq K] (U : K → M I) (k : K) : M I →ₗ[ℚ] M (K → I) where
  toFun A := tenM (fun j => if j = k then A else U j)
  map_add' A B := by funext r s; simp only [Pi.add_apply, fiber, add_mul]
  map_smul' w A := by
    funext r s; simp only [fiber, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem slot_self [Fintype K] [DecidableEq K] (U : K → M I) (k : K) :
    slotAt U k (U k) = tenM U := by
  change tenM (fun j => if j = k then U k else U j) = _
  congr 1; funext j; by_cases h : j = k <;> simp [h]

/-- Prefix-switching profile taking `X k` for `k < d` and `Y k` otherwise. -/
def front (X Y : Fin n → M I) (d : ℕ) (k : Fin n) : M I :=
  if k.val < d then X k else Y k

theorem switch_at (X Y : Fin n → M I) (i : Fin n) :
    slotAt (front X Y i.val) i (Y i - X i) =
      tenM (front X Y i.val) - tenM (front X Y (i.val + 1)) := by
  rw [map_sub]
  have hy : Y i = front X Y i.val i := by simp [front]
  have hx : slotAt (front X Y i.val) i (X i) = tenM (front X Y (i.val + 1)) := by
    change tenM (fun k => if k = i then X i else front X Y i.val k) = _
    congr 1; funext k
    by_cases e : k = i
    · subst k; simp [front]
    · have ne : k.val ≠ i.val := fun he => e (Fin.ext he)
      have he : k.val < i.val + 1 ↔ k.val < i.val := by omega
      simp only [ite_eq_right e, front, he]
  rw [hx, hy, slot_self]

theorem telescope (X Y : Fin n → M I) :
    (∑ i : Fin n, slotAt (front X Y i.val) i (Y i - X i)) = tenM Y - tenM X := by
  have e₀ : front X Y 0 = Y := by funext k; simp [front]
  have e₁ : front X Y n = X := by funext k; simp [front, k.isLt]
  simp_rw [switch_at]
  rw [← Finset.sum_range
    (fun i => tenM (front X Y i) - tenM (front X Y (i + 1))),
    sum_range_sub' (fun i => tenM (front X Y i)), e₀, e₁]

theorem tensor_gap {X Y : Fin n → M I} {P : Fin n → V I → Prop}
    (hx : ∀ i, Cone (P i) (X i)) (hy : ∀ i, Cone (P i) (Y i))
    (hd : ∀ i, Cone (P i) (Y i - X i)) :
    Cone (fun z => ∃ x, z = ten x ∧ ∀ i, P i (x i)) (tenM Y - tenM X) := by
  rw [← telescope]
  apply Cone.sum
  intro i _
  apply Cone.tensor
  intro j
  by_cases h : j = i
  · subst j; simpa only [↓reduceIte] using hd i
  · rw [ite_eq_right h]; unfold front; split
    · exact hx j
    · exact hy j

variable [DecidableEq I]

/-- Telescoping POVM effect combining slot `i` choices `A` and `C` with residuals `R`. -/
def report (R : Fin n → M I) (i : Fin n) (A C : M I) : M (Fin n → I) :=
  slotAt R i A + (slotAt (front R (fun _ => BoundGame.diag) i.val) i C - slotAt R i C)

theorem report_cone [Finite I] {P : V I → Prop} {R : Fin n → M I}
    (hr : ∀ i, Positive (R i)) (hc : ∀ i, Positive (BoundGame.diag - R i))
    (i : Fin n) {A C : M I} (ha : Cone P A) (hb : Cone P C) :
    Cone (fun z => ∃ x, z = ten x ∧ P (x i)) (report R i A C) := by
  let Q : Fin n → V I → Prop := fun k x => k = i → P x
  let F := fun (Z : M I) (U : Fin n → M I) (k : Fin n) => if k = i then Z else U k
  let B := front R (fun _ => BoundGame.diag) i.val
  have lift (Z : M I) (hZ : Cone P Z) (U : Fin n → M I) (hU : ∀ k, Positive (U k)) :
      ∀ k, Cone (Q k) (F Z U k) := by
    intro k; unfold F
    by_cases h : k = i
    · rw [ite_eq_left h]; exact hZ.mono fun _ hp _ => hp
    · rw [ite_eq_right h]; exact (hU k).mono fun _ _ he => (h he).elim
  have pos : ∀ k, Positive (B k) := by
    intro k; unfold B front; split
    · exact hr k
    · exact Cone.all
  have diff : ∀ k, Cone (Q k) (F C B k - F C R k) := by
    intro k; unfold F
    by_cases h : k = i
    · rw [ite_eq_left h, ite_eq_left h, sub_self]; exact .zero
    · rw [ite_eq_right h, ite_eq_right h]; unfold B front; split
      · rw [sub_self]; exact .zero
      · exact (hc k).mono fun _ _ he => (h he).elim
  have cone := (Cone.tensor (lift A ha R hr)).add
    (tensor_gap (lift C hb R hr) (lift C hb B pos) diff)
  exact cone.mono fun _ ⟨x, e, hx⟩ => ⟨x, e, hx i rfl⟩

theorem report_zero (R : Fin n → M I) (i : Fin n) : report R i 0 0 = 0 := by
  simp [report]

/-- Uniform telescoping POVM completeness (for `m` chosen blocks out of `n`). -/
theorem report_sum {L : Type} [Fintype L] [NeZero m]
    (e : Fin m ↪o Fin n) (R : Fin n → M I) (A C : Fin m → L → M I)
    (ho : ∀ k ∉ Set.range e, R k = BoundGame.diag)
    (hc : ∀ i, ∑ a, C i a = BoundGame.diag - R (e i))
    (ha : ∀ i, ∑ a, A i a = (∑ a, C i a) + (1 / (m : ℚ)) • R (e i)) :
    ∑ a : Fin m × L, report R (e a.1) (A a.1 a.2) (C a.1 a.2) = BoundGame.diag := by
  let g (k : Fin n) :=
    slotAt (front R (fun _ => BoundGame.diag) k.val) k (BoundGame.diag - R k)
  have one (i : Fin m) :
      ∑ a, report R (e i) (A i a) (C i a) = g (e i) + (1 / (m : ℚ)) • tenM R := by
    simp only [report, sum_add_distrib, sum_sub_distrib, ← map_sum]
    rw [ha, map_add, map_smul, slot_self, hc]
    unfold g; abel
  have main : ∑ i, g (e i) = BoundGame.diag - tenM R := by
    have extg : ∑ i, g (e i) = ∑ k, g k := by
      refine Fintype.sum_of_injective e e.injective _ _ ?_ (fun _ => rfl)
      intro k hk; unfold g; rw [ho k hk, sub_self, map_zero]
    rw [extg]; unfold g; rw [telescope R (fun _ => BoundGame.diag), ten_diag]
  have extra : (∑ _ : Fin m, (1 / (m : ℚ)) • tenM R) = tenM R := by
    funext x y
    rw [sum_at, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hm : (m : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne m
    field_simp
  rw [Fintype.sum_prod_type]
  simp_rw [one]
  rw [sum_add_distrib, main, extra, sub_add_cancel]

/-- Weighted telescoping POVM completeness (for variable-gain 68-copy game!). -/
theorem report_sum_weighted {L : Type} [Fintype L]
    (R : Fin n → M I) (A C : Fin n → L → M I) (c : Fin n → ℚ)
    (hcsum : ∑ k, c k = 1)
    (hc : ∀ k, ∑ a, C k a = BoundGame.diag - R k)
    (ha : ∀ k, ∑ a, A k a = (∑ a, C k a) + c k • R k) :
    ∑ a : Fin n × L, report R a.1 (A a.1 a.2) (C a.1 a.2) = BoundGame.diag := by
  let g (k : Fin n) :=
    slotAt (front R (fun _ => BoundGame.diag) k.val) k (BoundGame.diag - R k)
  have one (k : Fin n) :
      ∑ a, report R k (A k a) (C k a) = g k + c k • tenM R := by
    simp only [report, sum_add_distrib, sum_sub_distrib, ← map_sum]
    rw [ha, map_add, map_smul, slot_self, hc]
    unfold g; abel
  have main : ∑ k, g k = BoundGame.diag - tenM R := by
    unfold g; rw [telescope R (fun _ => BoundGame.diag), ten_diag]
  have extra : (∑ k : Fin n, c k • tenM R) = tenM R := by
    funext x y
    rw [sum_at]
    simp only [Pi.smul_apply, smul_eq_mul, ← sum_mul, hcsum, one_mul]
  rw [Fintype.sum_prod_type]
  simp_rw [one]
  rw [sum_add_distrib, main, extra, sub_add_cancel]

end DirectTelescope

section LiftAndConsequences

variable {I T : Type}

/-- Coarse-grained complex POVM effect obtained by summing frame effects with label `a`. -/
def group {A : Type} [DecidableEq A] (F : Frame I) (f : F.L → A) (a : A) : Matrix I I ℂ :=
  ∑ l ∈ univ.filter (fun l => f l = a), effect F l

theorem group_psd {A : Type} [DecidableEq A] (F : Frame I) (f : F.L → A) (a : A) :
    (group F f a).PosSemidef :=
  Matrix.posSemidef_sum _ (fun l _ => effect_psd F l)

theorem group_identity [Fintype I] [Fintype T] {A : Type} [DecidableEq A]
    (E : WState I T) (F G : Frame I) (f : F.L → A) (g : G.L → A) (a b : A) :
    ((group F f a ⊗ₖ group G g b) * density E).trace =
      ↑(∑ i ∈ univ.filter (fun l => f l = a),
        ∑ j ∈ univ.filter (fun l => g l = b), prob E F G i j) := by
  have e : group F f a ⊗ₖ group G g b =
      ∑ i ∈ univ.filter (fun l => f l = a),
        ∑ j ∈ univ.filter (fun l => g l = b), effect F i ⊗ₖ effect G j := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [group, Matrix.kroneckerMap_apply, Matrix.sum_apply, sum_mul, mul_sum]
    exact sum_comm
  rw [e]
  simp only [Finset.sum_mul, Matrix.trace_sum, born_identity, Rat.cast_sum]

theorem group_zero [Fintype I] [Fintype T] {A : Type} [DecidableEq A]
    (E : WState I T) (F G : Frame I) (f : F.L → A) (g : G.L → A) (a b : A)
    (h : ∀ i j, f i = a → g j = b → blocked E (F.x i) (G.x j)) :
    born (density E) (group F f a) (group G g b) = 0 := by
  rw [born, group_identity]
  have z : (∑ i ∈ univ.filter (fun l => f l = a),
        ∑ j ∈ univ.filter (fun l => g l = b), prob E F G i j) = 0 :=
    sum_eq_zero fun i hi => sum_eq_zero fun j hj =>
      no_chance (h i j (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  rw [z, Rat.cast_zero, Complex.zero_re]

/-- Entrywise coercion of a rational matrix `U` into a complex matrix. -/
def toComplex (U : M I) : Matrix I I ℂ := Matrix.of fun i j => (U i j : ℂ)

theorem toComplex_zero : toComplex (0 : M I) = 0 := by
  ext i j; simp [toComplex]

theorem toComplex_sum {A : Type} [Fintype A] [DecidableEq I] {U : A → M I}
    (h : ∑ a, U a = BoundGame.diag) : ∑ a, toComplex (U a) = 1 := by
  ext i j
  rw [Matrix.sum_apply]
  simp only [toComplex, Matrix.of_apply, ← Rat.cast_sum, ← sum_at, h,
    BoundGame.diag, Matrix.one_apply]
  split <;> simp

theorem cone_frame {P : V I → Prop} {U : M I} (h : Cone P U) :
    ∃ F : Frame I, group F (fun _ => ()) () = toComplex U ∧ ∀ l, P (F.x l) := by
  obtain ⟨F, hF, hp⟩ := h.frame
  refine ⟨F, ?_, hp⟩
  have all : (univ : Finset F.L).filter (fun _ => () = ()) = univ :=
    filter_true_of_mem (fun _ _ => rfl)
  rw [group, all]
  ext i j
  simp only [Matrix.sum_apply, effect_entry, ← Rat.cast_sum, hF i j, toComplex, Matrix.of_apply]

theorem toComplex_pos {P : V I → Prop} {U : M I} (h : Cone P U) :
    (toComplex U).PosSemidef := by
  obtain ⟨F, he, _⟩ := cone_frame h
  rw [← he]
  exact group_psd _ _ _

theorem toComplex_trace [Fintype I] [Fintype T] (E : WState I T) {P Q : V I → Prop} {U V' : M I}
    (h : Cone P U) (g : Cone Q V') :
    (∃ z : ℚ, ((toComplex U ⊗ₖ toComplex V') * density E).trace = ↑z) ∧
    ((∀ x y, P x → Q y → blocked E x y) → born (density E) (toComplex U) (toComplex V') = 0) := by
  obtain ⟨F, hF, hp⟩ := cone_frame h
  obtain ⟨G, hG, hq⟩ := cone_frame g
  rw [← hF, ← hG]
  exact ⟨⟨_, group_identity _ _ _ _ _ _ _⟩, fun meet =>
    group_zero _ _ _ _ _ _ _ fun i j _ _ => meet _ _ (hp i) (hq j)⟩

theorem consequences_rect {QA QB A B : Type} [Fintype QA] [Nonempty QA] [Fintype QB] [Nonempty QB]
    [Fintype A] [Fintype B] [Fintype I] [DecidableEq I]
    (R : Matrix (I × I) (I × I) ℂ) (hR : R.PosSemidef) (ht : R.trace = 1)
    (V : QA → QB → A → B → ℝ) (lose : QA → QB → A → B → Prop) [∀ q r a b, Decidable (lose q r a b)]
    (rule : ∀ q r a b, V q r a b = if lose q r a b then 0 else 1)
    (E : QA → A → Matrix I I ℂ) (H : QB → B → Matrix I I ℂ)
    (he : ∀ q a, (E q a).PosSemidef) (hh : ∀ r b, (H r b).PosSemidef)
    (te : ∀ q, ∑ a, E q a = 1) (th : ∀ r, ∑ b, H r b = 1)
    (h : ∀ q r a b, (∃ z : ℚ, ((E q a ⊗ₖ H r b) * R).trace = ↑z) ∧
      (lose q r a b → born R (E q a) (H r b) = 0)) :
    (∀ q r a b, 0 ≤ born R (E q a) (H r b)) ∧
    (∀ q r a b, ∃ z : ℚ, ((E q a ⊗ₖ H r b) * R).trace = ↑z) ∧
    (∀ q r, ∑ a, ∑ b, born R (E q a) (H r b) = 1) ∧
    (∀ q r r' a, ∑ b, born R (E q a) (H r b) = ∑ b, born R (E q a) (H r' b)) ∧
    (∀ q q' r b, ∑ a, born R (E q a) (H r b) = ∑ a, born R (E q' a) (H r b)) ∧
    (∀ q r a b, lose q r a b → born R (E q a) (H r b) = 0) ∧
    (∀ q r, ∑ a, ∑ b, V q r a b * born R (E q a) (H r b) = 1) ∧
    scoreRect V (fun q r a b => born R (E q a) (H r b)) = 1 := by
  have total (q r) : ∑ a, ∑ b, born R (E q a) (H r b) = 1 := by
    simp_rw [born_sum_right, th r, born_sum_left, te q]
    rw [born, Matrix.one_kronecker_one, Matrix.one_mul, ht, Complex.one_re]
  have win1 (q r) : ∑ a, ∑ b, V q r a b * born R (E q a) (H r b) = 1 := by
    rw [← total q r]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [rule]
    split
    · next e => rw [(h q r a b).2 e, mul_zero]
    · exact one_mul _
  refine ⟨?_, fun q r a b => (h q r a b).1, total, ?_, ?_,
    fun q r a b => (h q r a b).2, win1, scoreRect_one win1⟩
  · intro q r a b
    exact (Complex.nonneg_iff.mp (trace_mul_nonneg ((he q a).kronecker (hh r b)) hR)).1
  · intro q r r' a
    rw [born_sum_right, born_sum_right, th, th]
  · intro q q' r b
    rw [born_sum_left, born_sum_left, te, te]

end LiftAndConsequences

section SupportGameCore

open MeasureTheory

variable [Fintype I] [DecidableEq I]

/-- Padding frames to a common answer alphabet across all questions. -/
def pad {Q : Type} [Fintype Q] [DecidableEq Q] (F : Q → Frame I) (q : Q) : Frame I where
  L := Σ r, (F r).L
  fin := inferInstance
  x := fun l => (F l.1).x l.2
  w := fun l => if l.1 = q then (F l.1).w l.2 else 0
  hw := by
    intro l
    split
    · exact (F l.1).hw _
    · exact le_rfl

omit [Fintype I] in
theorem pad_gives {Q : Type} [Fintype Q] [DecidableEq Q] {F : Q → Frame I}
    (h : ∀ q, (F q).gives BoundGame.diag) (q : Q) :
    (pad F q).gives BoundGame.diag := by
  intro i j
  change ∑ l : Σ r, (F r).L, (if l.1 = q then (F l.1).w l.2 else 0) *
    ((F l.1).x l.2 i * (F l.1).x l.2 j) = _
  rw [Fintype.sum_sigma, sum_eq_single q]
  · simpa using h q i j
  · intro r _ hr; simp [hr]
  · simp

omit [Fintype I] in
theorem pad_pick [Nonempty I] {Q : Type} [Fintype Q] [DecidableEq Q] {F : Q → Frame I}
    (h : ∀ q, (F q).gives BoundGame.diag) (q : Q) (a : (pad F q).L) :
    ∃ c : (F q).L, (pad F q).w a = 0 ∨
      (pad F q).w a = (F q).w c ∧ (pad F q).x a = (F q).x c := by
  obtain ⟨r, b⟩ := a
  by_cases e : r = q
  · subst r; exact ⟨b, .inr ⟨ite_eq_left rfl, rfl⟩⟩
  · obtain ⟨c⟩ := labels_nonempty (h q)
    exact ⟨c, .inl (ite_eq_right e)⟩

theorem pad_bound [Nonempty I] [Fintype T] {Q : Type} [Fintype Q] [DecidableEq Q]
    {F G : Q → Frame I} {E : WState I T}
    (hF : ∀ q, (F q).gives BoundGame.diag) (hG : ∀ r, (G r).gives BoundGame.diag)
    (det : ∀ (a : ∀ q, (F q).L) (b : ∀ r, (G r).L),
      ∑ q, ∑ r, win E (F q) (G r) (a q) (b r) ≤ (Fintype.card Q : ℚ) ^ 2 - 1)
    (f : Q → Σ q, (F q).L) (g : Q → Σ r, (G r).L) :
    ∑ q, ∑ r, win E (pad F q) (pad G r) (f q) (g r) ≤ (Fintype.card Q : ℚ) ^ 2 - 1 := by
  choose a ha using fun q => pad_pick hF q (f q)
  choose b hb using fun r => pad_pick hG r (g r)
  refine le_trans (sum_le_sum fun q _ => sum_le_sum fun r _ => ?_) (det a b)
  have hw : 0 ≤ win E (F q) (G r) (a q) (b r) := by unfold win; split <;> norm_num
  rcases ha q with h | ⟨wa, xa⟩
  · simpa [win, prob, h] using hw
  rcases hb r with h | ⟨wb, xb⟩
  · simpa [win, prob, h] using hw
  simp only [win, prob, wa, wb, xa, xb]
  exact le_rfl

/-- Certificate that bipartite state `R` wins a support game on `Q` beating all classical play. -/
def GameOn (R : Matrix (I × I) (I × I) ℂ) (Q : Type) [Fintype Q] : Prop :=
  ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B)
    (_ : Nonempty Q) (_ : Nonempty A) (_ : Nonempty B)
    (V : Q → Q → A → B → ℝ) (E : Q → A → Matrix I I ℂ) (H : Q → B → Matrix I I ℂ),
    (∀ q r a b, V q r a b = 0 ∨ V q r a b = 1) ∧
    (∀ q a, (E q a).PosSemidef) ∧ (∀ r b, (H r b).PosSemidef) ∧
    (∀ q, ∑ a, E q a = 1) ∧ (∀ r, ∑ b, H r b = 1) ∧
    (∀ q a, ∃ (w : ℚ) (x : I → ℚ), 0 ≤ w ∧ ∀ i j, E q a i j = ↑(w * (x i * x j))) ∧
    (∀ r b, ∃ (w : ℚ) (x : I → ℚ), 0 ≤ w ∧ ∀ i j, H r b i j = ↑(w * (x i * x j))) ∧
    (∀ q r a b, 0 ≤ born R (E q a) (H r b)) ∧
    (∀ q r a b, ∃ z : ℚ, ((E q a ⊗ₖ H r b) * R).trace = ↑z) ∧
    (∀ q r, ∑ a, ∑ b, born R (E q a) (H r b) = 1) ∧
    (∀ q r a b, V q r a b = 1 ↔ 0 < born R (E q a) (H r b)) ∧
    (∀ q r r' a, ∑ b, born R (E q a) (H r b) = ∑ b, born R (E q a) (H r' b)) ∧
    (∀ q q' r b, ∑ a, born R (E q a) (H r b) = ∑ a, born R (E q' a) (H r b)) ∧
    (∀ q r, (∑ a, ∑ b, V q r a b * born R (E q a) (H r b)) = 1) ∧
    score V (fun q r a b => born R (E q a) (H r b)) = 1 ∧
    (∀ (f : Q → A) (g : Q → B),
      ∑ q, ∑ r, V q r (f q) (g r) ≤ (Fintype.card Q : ℝ) ^ 2 - 1) ∧
    0 < 1 / (Fintype.card Q : ℝ) ^ 2 ∧
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (p : Ω → Q → A → ℝ) (s : Ω → Q → B → ℝ),
      (∀ z q a, 0 ≤ p z q a) → (∀ z r b, 0 ≤ s z r b) →
      (∀ z q, ∑ a, p z q a = 1) → (∀ z r, ∑ b, s z r b = 1) →
      (∀ q a, Measurable fun z => p z q a) → (∀ r b, Measurable fun z => s z r b) →
      score V (fun q r a b => ∫ z, p z q a * s z r b ∂μ) ≤
        1 - 1 / (Fintype.card Q : ℝ) ^ 2

omit [DecidableEq I] in
theorem prob_real [Fintype T] (E : WState I T) (F G : Frame I) (a : F.L) (b : G.L) :
    born (density E) (effect F a) (effect G b) = ↑(prob E F G a b) := by
  rw [born, born_identity, Complex.ratCast_re]

omit [DecidableEq I] in
theorem accept_iff [Fintype T] {E : WState I T} (h : Alive E) (F G : Frame I) (a : F.L) (b : G.L) :
    (win E F G a b : ℝ) = 1 ↔ 0 < born (density E) (effect F a) (effect G b) := by
  rw [prob_real, win]
  split
  · next he => simp [he]
  · next he =>
      have hp := lt_of_le_of_ne (born_nn h F G a b) (Ne.symm he)
      simp only [Rat.cast_one, true_iff]
      exact_mod_cast hp

theorem of_frames [Fintype T] {E : WState I T} (h : Alive E) {Q : Type} [Fintype Q]
    [nq : Nonempty Q]
    {F G : Q → Frame I}
    (hF : ∀ q, (F q).gives BoundGame.diag) (hG : ∀ r, (G r).gives BoundGame.diag)
    (det : ∀ (a : ∀ q, (F q).L) (b : ∀ r, (G r).L),
      ∑ q, ∑ r, win E (F q) (G r) (a q) (b r) ≤ (Fintype.card Q : ℚ) ^ 2 - 1) :
    GameOn (density E) Q := by
  classical
  have : Nonempty I := by obtain ⟨_, i, _, _, _⟩ := h; exact ⟨i⟩
  let A := Σ q, (F q).L
  let B := Σ r, (G r).L
  let EM : Q → A → Matrix I I ℂ := fun q => effect (pad F q)
  let HM : Q → B → Matrix I I ℂ := fun r => effect (pad G r)
  let V : Q → Q → A → B → ℝ := fun q r a b => ↑(win E (pad F q) (pad G r) a b)
  have hf := pad_gives hF
  have hg := pad_gives hG
  have : Nonempty A := labels_nonempty (hf (Classical.choice nq))
  have : Nonempty B := labels_nonempty (hg (Classical.choice nq))
  have te : ∀ q, ∑ a, EM q a = 1 := fun q => effect_sum (hf q)
  have th : ∀ r, ∑ b, HM r b = 1 := fun r => effect_sum (hg r)
  have hd : ∀ (f : Q → A) (g : Q → B),
      ∑ q, ∑ r, V q r (f q) (g r) ≤ (Fintype.card Q : ℝ) ^ 2 - 1 := by
    intro f g; unfold V; exact_mod_cast pad_bound hF hG det f g
  have hp (q r) (a : A) (b : B) : born (density E) (EM q a) (HM r b) =
      ↑(prob E (pad F q) (pad G r) a b) := prob_real _ _ _ _ _
  have hw : ∀ q r, (∑ a, ∑ b, V q r a b * born (density E) (EM q a) (HM r b)) = 1 := by
    intro q r; simp only [V, hp]; exact_mod_cast perfect_score h _ _ (hf q) (hg r)
  refine ⟨A, B, inferInstance, inferInstance, nq, inferInstance, inferInstance, V, EM, HM, ?_,
    fun q a => effect_psd _ _, fun r b => effect_psd _ _, te, th, ?_, ?_, ?_, ?_, ?_,
    fun q r a b => accept_iff h _ _ _ _, ?_, ?_, hw, score_one hw, hd, gap_pos,
    fun _ _ μ _ p s => shared_bound hd μ p s⟩
  · intro q r a b; unfold V win; split <;> simp
  · intro q a; exact ⟨_, _, (pad F q).hw a, effect_entry (pad F q) a⟩
  · intro r b; exact ⟨_, _, (pad G r).hw b, effect_entry (pad G r) b⟩
  · intro q r a b; simp only [hp]; exact_mod_cast born_nn h (pad F q) (pad G r) a b
  · intro q r a b; exact ⟨_, born_identity _ _ _ _ _⟩
  · intro q r
    simp_rw [born_sum_right, th r, born_sum_left, te q]
    rw [born, Matrix.one_kronecker_one, Matrix.one_mul, density_trace h, Complex.one_re]
  · intro q r r' a; rw [born_sum_right, born_sum_right, th, th]
  · intro q q' r b; rw [born_sum_left, born_sum_left, te, te]

theorem GameOn.entangled {R : Matrix (I × I) (I × I) ℂ} {Q : Type} [Fintype Q]
    (g : GameOn R Q) : R ∉ closure (convexHull ℝ (productStates I)) := by
  rintro sep
  obtain ⟨A, B, fa, fb, nq, na, nb, V, E, H, -, he, hh, te, th,
    -, -, -, -, -, -, -, -, -, h, det, gap, -⟩ := g
  have hl := separable_bound det he hh te th sep
  change bell V E H R = 1 at h
  rw [h] at hl
  exact (sub_lt_self (1 : ℝ) gap).not_ge hl

end SupportGameCore

end PPTCore
end


end Papers.quantum_game_68
