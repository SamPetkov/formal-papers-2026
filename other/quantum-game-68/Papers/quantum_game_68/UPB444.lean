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

public import Papers.quantum_game_68.PPTCore

/-!
# Theorem 1A: 444-Copy Exact Rational 5-Cycle UPB Pseudo-Telepathy (`r = 14/11`)

Sole Author: Samuil Petkov.
Standing on the verified `BoundGame`/`PPTGame` framework of Lucas Huff (`hexagon:2612.02235v1`).

We construct the exact rational 5-cycle unextendible product basis `U_{14/11}` on `ℂ³ ⊗ ℂ³`,
prove exact orthogonality (10/10 pairs), general position (20/20 triples), exact 4-term
orthogonal ensemble representation `sUpb`, partial-transpose invariance `PT sUpb`,
exact annihilation of all 5 UPB rays AND the exact rational 6th kernel product ray `u5 ⊗ v5`,
and certify via exact rational 3-pivot `LDL^T` (`checked3`) the single-slot bounds
`M_X ≤ (9371/5000) I₃` and `M_Y ≤ (3973/500) I₃`, yielding:
- universal 4-copy bound `P_+ ≤ 56 I₈₁` (`L = 56`, `n = 111` blocks, **444 copies**, `d = 3^444`),
- exact rational explicit POVM (`formula_perfect_444`, `direct_separation_444`),
- full `selection_bound_entanglement_444` (including arbitrary shared randomness,
  separable exclusion, and singlet-overlap obstruction `≤ 1/2`),
- exact classical value `ω_c = 1 - N⁻²` with `N = C(111, 56) · 10^2240` (`exact_classical_444`)
  and single-question deletion minimality (`deletion_444`).
-/

@[expose] public section

namespace Papers.quantum_game_68


open scoped BigOperators Kronecker ComplexOrder Matrix
open Finset BoundGame PPTCore

noncomputable section
namespace UPB444


/-- Local qutrit dimension index `Fin 3`. -/
abbrev D := Fin 3
/-- Five-cycle ray index `Fin 5`. -/
abbrev J := Fin 5
/-- Ensemble branch index `Fin 4` for the rank-4 UPB state. -/
abbrev T := Fin 4
/-- Four-tuple representing a 4-copy cell block. -/
abbrev Quad (X : Type) := X × X × X × X
/-- Single 4-copy local basis index `Cell → D`. -/
abbrev Block := Cell → D
/-- Local Hilbert-space basis index for 444 copies (`111` blocks of 4 qutrits). -/
abbrev Local := Fin 111 → Block

/-- Exact rational 5-cycle UPB parameter `r = 14/11`. -/
def rParam : ℚ := 14 / 11

/-- Alice's five rational 5-cycle UPB rays (`r = 14/11`). -/
def u : J → V D :=
  ![![1, 0, 0], ![0, -1, 14 / 11], ![14 / 11, 14 / 11, 1], ![-1, 0, 14 / 11], ![0, 1, 0]]

/-- Bob's five rational 5-cycle UPB rays (`r = 14/11`). -/
def v : J → V D :=
  ![![1, 0, 0], ![-1, 0, 14 / 11], ![0, -1, 14 / 11], ![0, 1, 0], ![14 / 11, 14 / 11, 1]]

/-- Exact rational 6th product ray `u5 ⊗ v5` lying in the 5-dimensional kernel of `sUpb`. -/
def u5 : V D := ![-2472283 / 1201872, -783840915 / 380893478, 1]
/-- Bob's factor of the sixth kernel product ray. -/
def v5 : V D := ![-484234531 / 235566912, -783713711 / 381155320, 1]

/-- Exact linear-combination coefficients expressing `u5 ⊗ v5 = ∑ k, c6 k • (u k ⊗ v k)`. -/
def c6 : J → ℚ :=
  ![1197164799004273 / 283121275659264,
    5326579841 / 3297936768,
    -299146243 / 235566912,
    -1197164799004273 / 458099906759040,
    13168812789047003 / 6408992886671424]

/-- Exact 4-term mutually orthogonal integer basis of the orthogonal complement of `U_{14/11}`. -/
def sMats : T → M D := ![
  ![![0, 0, -5643], ![2744, -4438, 2156], ![0, 0, 0]],
  ![![0, 0, 38416], ![79002, -30184, -62132], ![124205, 0, 0]],
  ![![0, 138964, 79002], ![23716, -62073, 48818], ![-30184, 109186, 0]],
  ![![0, 683452, -869848], ![-1106028, 683452, 537824], ![1407672, 536998, 2211407]]]

/-- Exact positive rational ensemble weights for `sUpb`. -/
def sWeights : T → ℚ :=
  ![1 / 63717165, 1 / 27915446365, 1 / 45183668861, 1 / 10363629638709]

/-- Exact rational PT-invariant two-qutrit 5-cycle UPB state (`r = 14/11`). -/
def sUpb : WState D T where
  w := sWeights
  hw := by intro t; fin_cases t <;> norm_num [sWeights]
  S := sMats

/-- Tensor power of `n` four-copy blocks of `sUpb`. -/
def upbPower (n : ℕ) := blocks (Fin n) (blocks Cell sUpb)

theorem alive : Alive sUpb := ⟨0, 0, 2, by decide +kernel, by decide +kernel⟩

theorem pt : PT sUpb := by
  intro i j a b
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  revert i j a b
  decide +kernel

theorem upb_orth : ∀ i j : J, i ≠ j →
    (∑ a : D, u i a * u j a) * (∑ b : D, v i b * v j b) = 0 := by
  intro i j hij
  simp only [Fin.sum_univ_three]
  revert i j hij
  decide +kernel

theorem zeros5 : ∀ j : J, blocked sUpb (u j) (v j) := by
  intro j t
  simp only [amp, Fin.sum_univ_three]
  revert j t
  decide +kernel

theorem sixth_ray_comb : ∀ i j : D, u5 i * v5 j = ∑ k : J, c6 k * (u k i * v k j) := by
  intro i j
  rw [Fin.sum_univ_five]
  revert i j
  decide +kernel

theorem zero6 : blocked sUpb u5 v5 := by
  intro t
  unfold amp
  have he : (∑ i : D, ∑ j : D, u5 i * v5 j * sUpb.S t i j) =
      ∑ k : J, c6 k * amp sUpb t (u k) (v k) := by
    simp_rw [sixth_ray_comb, sum_mul]
    simp only [amp, mul_sum]
    simp_rw [show ∀ i : D, (∑ j : D, ∑ k : J, c6 k * (u k i * v k j) * sUpb.S t i j) =
      ∑ k : J, ∑ j : D, c6 k * (u k i * v k j) * sUpb.S t i j from fun _ => sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  rw [he]
  exact sum_eq_zero fun k _ => by rw [zeros5 k t, mul_zero]

/-- Determinant of three rational 3-vectors. -/
def det3 (x y z : V D) : ℚ :=
  x 0 * (y 1 * z 2 - y 2 * z 1) +
  x 1 * (y 2 * z 0 - y 0 * z 2) +
  x 2 * (y 0 * z 1 - y 1 * z 0)

theorem general_position :
    ∀ i j k : J, i < j → j < k → det3 (u i) (u j) (u k) ≠ 0 ∧ det3 (v i) (v j) (v k) ≠ 0 := by
  decide +kernel

/-- Dual pair formed by three linearly independent rational 3-vectors and their cross products. -/
def triple (p q r : V D) : Twins D where
  x := ![p, q, r]
  y := ![fun i => det3 (basis i) q r / det3 p q r,
         fun i => det3 p (basis i) r / det3 p q r,
         fun i => det3 p q (basis i) / det3 p q r]
  w := fun i => (∑ j, (![p, q, r] i j) ^ 2)⁻¹

/-- Selects Alice's rays (`false`) or Bob's rays (`true`). -/
def family (s : Bool) : J → V D := if s then v else u

/-- Rational upper bound on the primal 3-ray Gram norm. -/
def alphaQ : ℚ := 9371 / 5000
/-- Rational upper bound on the dual 3-ray Gram norm. -/
def betaQ : ℚ := 3973 / 500
/-- Rational four-copy block polarization bound `(alphaQ * betaQ)^2`. -/
def capQ : ℚ := (alphaQ * betaQ) ^ 2

theorem capQ_pos : (0 : ℚ) < capQ := by norm_num [capQ, alphaQ, betaQ]

theorem capQ_bound_56 : capQ ^ 2 + 1 ≤ (4 * (56 : ℚ) - 2) * capQ := by
  norm_num [capQ, alphaQ, betaQ]

theorem tables_444 : ∀ (s : Bool) (i j k : J), i < j → j < k →
    let T := triple (family s i) (family s j) (family s k)
    Dual T ∧ checked3 (alphaQ • BoundGame.diag - gram T.w T.x) ∧
      checked3 (betaQ • BoundGame.diag - gram (fun r => (T.w r)⁻¹) T.y) := by
  unfold Dual checked3
  decide +kernel

theorem triple_bound_444 {T : Twins D}
    (h : Dual T)
    (hx : checked3 (alphaQ • BoundGame.diag - gram T.w T.x))
    (hy : checked3 (betaQ • BoundGame.diag - gram (fun r => (T.w r)⁻¹) T.y)) :
    Bounded T (alphaQ : ℝ) (betaQ : ℝ) :=
  ⟨h, checked3_le hx, checked3_le hy⟩

section SelectionRules

variable {m n : ℕ} {Q A L : Type}

/-- Type of `m`-element subsets of `Fin n`. -/
abbrev Pick (m n : ℕ) := ↥(powersetCard m (univ : Finset (Fin n)))

/-- Order embedding enumerating the elements of an `m`-subset of `Fin n`. -/
def enumPick (s : Pick m n) : Fin m ↪o Fin n :=
  s.val.orderEmbOfFin (mem_powersetCard.mp s.property).2

/-- Selection-tree node choosing an `m`-subset of `Fin n` with child labels in `Q`. -/
abbrev Node (m n : ℕ) (Q : Type) := Pick m n × (Fin m → Q)

/-- Leaf evaluation returning the `d`-th selected ray index from a 3-subset of `Fin 5`. -/
def first (s : Pick 3 5) (d : D) : J := enumPick s d

/-- Inductive evaluation lifting a child position map across a `Node`. -/
def step (p : Q → A → L) (q : Node m n Q) (a : Fin m × A) : Fin n × L :=
  (enumPick q.1 a.1, p (q.2 a.1) a.2)

/-- Depth-4 adaptive selection tree over 3-subsets of `Fin 5`. -/
abbrev Tree := Node 3 5 (Node 3 5 (Node 3 5 (Pick 3 5)))
/-- Question type for the 444-copy selection game (56 chosen blocks out of 111). -/
abbrev Question := Node 56 111 Tree
/-- Answer type `Fin 56 × Quad D` for the 444-copy selection game. -/
abbrev Answer := Fin 56 × Quad D
/-- Collision board `Fin 111 × Quad J` for the 444-copy selection game. -/
abbrev Board := Fin 111 × Quad J

/-- Evaluates a depth-4 selection tree on a 4-qutrit answer. -/
def word : Tree → Quad D → Quad J := step (step (step first))
/-- Maps a question and answer to its collision board coordinate. -/
def position : Question → Answer → Board := step word
/-- Binary selection-game payoff equal to `0` on board collisions and `1` otherwise. -/
def payoff (q r : Question) (a b : Answer) : ℝ :=
  if position q a = position r b then 0 else 1

theorem pick_card (m n : ℕ) : Fintype.card (Pick m n) = Nat.choose n m := by
  unfold Pick
  rw [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]

theorem node_card (m n : ℕ) (Q : Type) [Fintype Q] :
    Fintype.card (Node m n Q) = Nat.choose n m * (Fintype.card Q) ^ m := by
  unfold Node
  rw [Fintype.card_prod, pick_card, Fintype.card_fun, Fintype.card_fin]

theorem question_count :
    Fintype.card Question = Nat.choose 111 56 * 10 ^ 2240 := by
  have t : Nat.choose 5 3 = 10 := by decide
  have h : Fintype.card Tree = 10 ^ 40 := by
    unfold Tree
    rw [node_card, node_card, node_card, pick_card, t]
    norm_num
  unfold Question
  rw [node_card, h, ← pow_mul]

theorem answer_count : Fintype.card Answer = 4536 := by
  simp only [Answer, Quad, D, Fintype.card_prod, Fintype.card_fin]

theorem local_dimension : Fintype.card Local = 3 ^ 444 := by
  simp only [Local, Block, Cell, D, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin, ← pow_mul]

/-- Ramsey property asserting every 2-coloring admits a monochromatic question image. -/
def Monochromatic (p : Q → A → L) : Prop :=
  ∀ c : L → Prop, (∃ q, ∀ a, c (p q a)) ∨ ∃ q, ∀ a, ¬ c (p q a)

theorem pick_color (h : n + 1 = 2 * m) (c : Fin n → Prop) :
    (∃ s : Pick m n, ∀ i, c (enumPick s i)) ∨ ∃ s : Pick m n, ∀ i, ¬ c (enumPick s i) := by
  classical
  have pick (X : Finset (Fin n)) (hx : m ≤ X.card) :
      ∃ s : Pick m n, ∀ i, enumPick s i ∈ X := by
    obtain ⟨s, hs, he⟩ := exists_subset_card_eq hx
    let t : Pick m n := ⟨s, mem_powersetCard.mpr ⟨subset_univ _, he⟩⟩
    exact ⟨t, fun i => hs (orderEmbOfFin_mem s _ i)⟩
  have he := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) c
  rw [card_univ, Fintype.card_fin] at he
  by_cases hn : m ≤ (univ.filter c).card
  · obtain ⟨s, hs⟩ := pick _ hn
    exact .inl ⟨s, fun i => (mem_filter.mp (hs i)).2⟩
  · have aux (x y : ℕ) (e : x + y = n) (neg : ¬ m ≤ x) : m ≤ y := by omega
    obtain ⟨s, hs⟩ := pick _ (aux _ _ he hn)
    exact .inr ⟨s, fun i => (mem_filter.mp (hs i)).2⟩

theorem step_color (h : n + 1 = 2 * m) {p : Q → A → L} (hp : Monochromatic p) :
    Monochromatic (step (m := m) (n := n) p) := by
  intro c
  let color := fun k => ∃ q, ∀ a, c (k, p q a)
  rcases pick_color h color with ⟨s, hs⟩ | ⟨s, hs⟩
  · unfold color at hs
    choose q hq using hs
    exact .inl ⟨(s, q), fun a => hq a.1 a.2⟩
  · have neg := fun i => (hp fun j => c (enumPick s i, j)).resolve_left (hs i)
    choose q hq using neg
    exact .inr ⟨(s, q), fun a => hq a.1 a.2⟩

theorem monochromatic : Monochromatic position := by
  unfold position word
  apply step_color (by decide)
  apply step_color (by decide)
  apply step_color (by decide)
  apply step_color (by decide)
  exact pick_color (by decide)

theorem has_question : Nonempty Question := by
  rcases monochromatic (fun _ => True) with ⟨q, _⟩ | ⟨q, _⟩ <;> exact ⟨q⟩

theorem collision (f g : Question → Answer) :
    ∃ q r, position q (f q) = position r (g r) := by
  rcases monochromatic (fun z => ∃ r, z = position r (g r)) with ⟨q, hq⟩ | ⟨r, hr⟩
  · exact ⟨q, hq (f q)⟩
  · exact (hr (g r) ⟨r, rfl⟩).elim

theorem deterministic (f g : Question → Answer) :
    ∑ q, ∑ r, payoff q r (f q) (g r) ≤ (Fintype.card Question : ℝ) ^ 2 - 1 := by
  obtain ⟨q, r, h⟩ := collision f g
  let v : Question → Question → ℚ := fun i j =>
    if position i (f i) = position j (g j) then 0 else 1
  have hv := classical_bound v (fun i j => by unfold v; split <;> norm_num)
    (i := q) (j := r) (by simp [v, h])
  have e (i j) : payoff i j (f i) (g j) = (v i j : ℝ) := by unfold v payoff; split <;> simp
  simp only [e]
  exact_mod_cast hv

open MeasureTheory in
theorem randomized {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p s : Ω → Question → Answer → ℝ)
    (hp : ∀ z q a, 0 ≤ p z q a) (hs : ∀ z r b, 0 ≤ s z r b)
    (tp : ∀ z q, ∑ a, p z q a = 1) (ts : ∀ z r, ∑ b, s z r b = 1)
    (mp : ∀ q a, Measurable fun z => p z q a) (ms : ∀ r b, Measurable fun z => s z r b) :
    score payoff (fun q r a b => ∫ z, p z q a * s z r b ∂μ) ≤
      1 - 1 / (Fintype.card Question : ℝ) ^ 2 := by
  have : Nonempty Question := has_question
  exact shared_bound deterministic μ p s hp hs tp ts mp ms

theorem strict_gap :
    0 < 1 / (Fintype.card Question : ℝ) ^ 2 ∧
    1 / (Fintype.card Question : ℝ) ^ 2 = 1 / (((Nat.choose 111 56 : ℕ) : ℝ) * 10 ^ 2240) ^ 2 := by
  have : Nonempty Question := has_question
  exact ⟨gap_pos, by rw [question_count, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]⟩

end SelectionRules

section ExactClassical

variable {m n : ℕ} {Q A L : Type}

theorem paired_pick [NeZero m] (h : n + 1 = 2 * m) (s : Pick m n) :
    ∃ (t : Pick m n) (c : Fin n), c ∈ s.val ∧ c ∈ t.val ∧ ∀ k, k ∈ s.val ∨ k ∈ t.val := by
  let c := enumPick s 0
  have hc : c ∈ s.val := orderEmbOfFin_mem s.val _ _
  have hc' : c ∉ s.valᶜ := fun h' => mem_compl.mp h' hc
  have card : (insert c s.valᶜ).card = m := by
    rw [card_insert_of_notMem hc', card_compl, Fintype.card_fin,
      (mem_powersetCard.mp s.property).2]
    omega
  refine ⟨⟨insert c s.valᶜ, mem_powersetCard.mpr ⟨subset_univ _, card⟩⟩,
    c, hc, mem_insert_self _ _, fun k => ?_⟩
  by_cases hk : k ∈ s.val
  · exact .inl hk
  · exact .inr (mem_insert_of_mem (mem_compl.mpr hk))

theorem pick_rank (s : Pick m n) {c : Fin n} (hc : c ∈ s.val) (x : Pick m n) :
    ∃ i, enumPick x i ∈ s.val → x = s ∧ enumPick x i = c := by
  have rank (t : Pick m n) (k : Fin n) (hk : k ∈ t.val) : ∃ i, enumPick t i = k := by
    change k ∈ Set.range (enumPick t)
    rw [enumPick, range_orderEmbOfFin]
    exact hk
  by_cases he : x = s
  · subst x; obtain ⟨i, hi⟩ := rank s c hc; exact ⟨i, fun _ => ⟨rfl, hi⟩⟩
  · have hns : ¬ x.val ⊆ s.val := by
      intro ht; apply he; apply Subtype.ext
      apply eq_of_subset_of_card_le ht
      rw [(mem_powersetCard.mp x.property).2, (mem_powersetCard.mp s.property).2]
    obtain ⟨k, hk, hn⟩ := not_subset.mp hns
    obtain ⟨i, hi⟩ := rank x k hk
    exact ⟨i, fun h' => (hn (hi ▸ h')).elim⟩

theorem first_exception (s : Pick 3 5) :
    ∃ (t : Pick 3 5) (f g : Pick 3 5 → D),
      ∀ x y, first x (f x) = first y (g y) → x = s ∧ y = t := by
  obtain ⟨t, c, hc, hd, cover⟩ := paired_pick (by decide) s
  choose f hf using pick_rank s hc
  choose g hg using pick_rank t hd
  refine ⟨t, f, g, fun x y h => ?_⟩
  change enumPick x (f x) = enumPick y (g y) at h
  have hb := hg y; rw [← h] at hb
  have e : enumPick x (f x) = c :=
    (cover _).elim (fun k => (hf x k).2) (fun k => (hb k).2)
  exact ⟨(hf x (e.symm ▸ hc)).1, (hb (e.symm ▸ hd)).1⟩

theorem branch_rank (s : Pick m n) {c : Fin n} (hc : c ∈ s.val) (u : Fin n → Q)
    (x : Node m n Q) :
    ∃ i, enumPick x.1 i ∈ s.val → x.2 i = u (enumPick x.1 i) →
      x = (s, fun j => u (enumPick s j)) ∧ enumPick x.1 i = c := by
  by_cases h : ∀ j, x.2 j = u (enumPick x.1 j)
  · obtain ⟨i, hi⟩ := pick_rank s hc x.1
    refine ⟨i, fun hk _ => ⟨Prod.ext (hi hk).1 ?_, (hi hk).2⟩⟩
    change x.2 = (fun j => u (enumPick s j))
    rw [← (hi hk).1]; exact funext h
  · obtain ⟨j, hj⟩ := not_forall.mp h
    exact ⟨j, fun _ he => (hj he).elim⟩

theorem step_exception [NeZero m] (h : n + 1 = 2 * m) {p : Q → A → L}
    (hp : ∀ q, ∃ (r : Q) (f g : Q → A), ∀ x y, p x (f x) = p y (g y) → x = q ∧ y = r)
    (q : Node m n Q) :
    ∃ (r : Node m n Q) (f g : Node m n Q → Fin m × A),
      ∀ x y, step p x (f x) = step p y (g y) → x = q ∧ y = r := by
  obtain ⟨s, a⟩ := q
  obtain ⟨t, c, hc, hd, cover⟩ := paired_pick h s
  let u := Function.extend (enumPick s) a (fun _ => a 0)
  have hu : (fun i => u (enumPick s i)) = a :=
    funext ((enumPick s).injective.extend_apply a (fun _ => a 0))
  choose v f g hv using fun k => hp (u k)
  choose i hi using branch_rank s hc u
  choose j hj using branch_rank t hd v
  refine ⟨(t, fun l => v (enumPick t l)),
    fun x => (i x, f (enumPick x.1 (i x)) (x.2 (i x))),
    fun y => (j y, g (enumPick y.1 (j y)) (y.2 (j y))), fun x y e => ?_⟩
  have e₁ : enumPick x.1 (i x) = enumPick y.1 (j y) := congrArg Prod.fst e
  have e₂ : p (x.2 (i x)) (f (enumPick x.1 (i x)) (x.2 (i x))) =
      p (y.2 (j y)) (g (enumPick y.1 (j y)) (y.2 (j y))) := congrArg Prod.snd e
  have hb := hj y; rw [← e₁] at e₂ hb
  obtain ⟨hx, hy⟩ := hv _ _ _ e₂
  have ha := hi x; rw [hu] at ha
  have eq : enumPick x.1 (i x) = c :=
    (cover _).elim (fun k => (ha k hx).2) (fun k => (hb k hy).2)
  exact ⟨(ha (eq.symm ▸ hc) hx).1, (hb (eq.symm ▸ hd) hy).1⟩

theorem unique_loss (q : Question) :
    ∃ (r : Question) (f g : Question → Answer),
      ∀ x y, position x (f x) = position y (g y) ↔ x = q ∧ y = r := by
  have aux : ∀ s : Question, ∃ (t : Question) (f g : Question → Answer),
      ∀ x y, position x (f x) = position y (g y) → x = s ∧ y = t := by
    unfold position word
    apply step_exception (by decide)
    apply step_exception (by decide)
    apply step_exception (by decide)
    apply step_exception (by decide)
    exact first_exception
  obtain ⟨r, f, g, h⟩ := aux q
  obtain ⟨u, v, e⟩ := collision f g
  obtain ⟨hu, hv⟩ := h u v e
  subst u v
  refine ⟨r, f, g, fun x y => ⟨h x y, ?_⟩⟩
  rintro ⟨rfl, rfl⟩; exact e

theorem exact_classical_444 (q : Question) :
    ∃ (r : Question) (f g : Question → Answer),
      (∀ x y, payoff x y (f x) (g y) = 0 ↔ x = q ∧ y = r) ∧
      (∑ x, ∑ y, payoff x y (f x) (g y)) = (Fintype.card Question : ℝ) ^ 2 - 1 ∧
      score payoff (fun x y a b => (if a = f x then 1 else 0) * (if b = g y then 1 else 0)) =
        1 - 1 / (Fintype.card Question : ℝ) ^ 2 := by
  classical
  obtain ⟨r, f, g, h⟩ := unique_loss q
  have eq (x y : Question) : payoff x y (f x) (g y) =
      1 - (if y = r then (if x = q then 1 else 0) else 0) := by
    rw [payoff, if_congr (h x y) rfl rfl]
    by_cases hx : x = q <;> by_cases hy : y = r <;> simp [hx, hy]
  have total : (∑ x, ∑ y, payoff x y (f x) (g y)) = (Fintype.card Question : ℝ) ^ 2 - 1 := by
    simp_rw [eq]; simp [sum_sub_distrib, sq]
  refine ⟨r, f, g, fun x y => ?_, total, ?_⟩
  · simp [payoff, h]
  · have hc : (Fintype.card Question : ℝ) ≠ 0 := by
      have : Nonempty Question := ⟨q⟩; exact_mod_cast Fintype.card_ne_zero
    have e (x y : Question) :
        (∑ a, ∑ b, payoff x y a b * ((if a = f x then 1 else 0) * (if b = g y then 1 else 0))) =
        payoff x y (f x) (g y) := by simp [mul_ite]
    unfold score; simp_rw [e]; rw [total, sub_div, div_self (pow_ne_zero 2 hc)]

theorem deletion_444 (q : Question) :
    ∃ (f g : Question → Answer),
      (∀ x y, x ≠ q → payoff x y (f x) (g y) = 1) ∧
      (∀ x y, y ≠ q → payoff x y (g x) (f y) = 1) := by
  obtain ⟨r, f, g, h⟩ := unique_loss q
  refine ⟨f, g, fun x y hn => ?_, fun x y hn => ?_⟩
  · exact ite_eq_right (fun e => hn ((h x y).mp e).1)
  · exact ite_eq_right (fun e => hn ((h y x).mp e.symm).1)

end ExactClassical

section DirectPOVM444

/-- Single-coordinate predicate pinning either `x` (`false`) or `y` (`true`) to `f j`. -/
def tag (b : Bool) (f : J → V D) (j : J) (x y : V D) : Prop :=
  (if b then y else x) = f j

/-- Tensor-product combinator gluing two vector-pair predicates. -/
def glue {I1 I2 K1 K2 : Type} (P : K1 → V I1 → V I1 → Prop) (R : K2 → V I2 → V I2 → Prop)
    (w : K1 × K2) (x y : V (I1 × I2)) : Prop :=
  ∃ p q r s, P w.1 p q ∧ R w.2 r s ∧ x = pairVec p r ∧ y = pairVec q s

/-- Four-cell product predicate for a 4-copy block word `w`. -/
def grid (b : Cell → Bool) (f : J → V D) : Quad J → V (Quad D) → V (Quad D) → Prop :=
  glue (tag (b (false, false)) f)
    (glue (tag (b (false, true)) f)
      (glue (tag (b (true, false)) f) (tag (b (true, true)) f)))

/-- Converts a `Quad X` tuple into a function `Cell → X`. -/
def unpack {X : Type} (w : Quad X) : Cell → X
  | (false, false) => w.1
  | (false, true) => w.2.1
  | (true, false) => w.2.2.1
  | (true, true) => w.2.2.2

/-- Equivalence between `Cell → X` and `Quad X`. -/
def coords (X : Type) : (Cell → X) ≃ Quad X where
  toFun z := (z (false, false), z (false, true), z (true, false), z (true, true))
  invFun := unpack
  left_inv := by intro z; funext c; rcases c with ⟨a, b⟩; cases a <;> cases b <;> rfl
  right_inv := by rintro ⟨a, b, c, d⟩; rfl

theorem ten_four (w : Quad (V D)) :
    ten (unpack w) = (pairVec w.1 (pairVec w.2.1 (pairVec w.2.2.1 w.2.2.2))) ∘ coords D := by
  funext z
  simp [ten, Cell, Fintype.prod_prod_type, pairVec, coords, unpack]
  ring

theorem grid_plane {b : Cell → Bool} {f : J → V D} {w : Quad J} {x y : V (Quad D)}
    (h : grid b f w x y) (a d : ℚ) :
    plane b f (unpack w) (a • (x ∘ coords D) + d • (y ∘ coords D)) := by
  obtain ⟨x₀, y₀, _, _, h₀, ⟨x₁, y₁, _, _, h₁,
    ⟨x₂, y₂, x₃, y₃, h₂, h₃, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩ := h
  let v : Pair Cell D := fun s => if s then unpack (y₀, y₁, y₂, y₃) else unpack (x₀, x₁, x₂, x₃)
  refine ⟨v, a, d, ?_, ?_⟩
  · rintro ⟨s, t⟩
    cases s <;> cases t
    · simpa [v, unpack, tag, ite_apply] using h₀
    · simpa [v, unpack, tag, ite_apply] using h₁
    · simpa [v, unpack, tag, ite_apply] using h₂
    · simpa [v, unpack, tag, ite_apply] using h₃
  · simp only [v, Bool.false_eq_true, ↓reduceIte, ten_four]

/-- Allowed local measurement subspace `plane b f (unpack w)` for block word `w`. -/
def faces (b : Cell → Bool) (f : J → V D) (w : Quad J) := plane b f (unpack w)

/-- Per-node spectral norm bound (`alphaQ` for primal, `betaQ` for dual). -/
def cost (b : Bool) : ℝ := if b then (betaQ : ℝ) else (alphaQ : ℝ)

theorem cost_pos (b : Bool) : 0 ≤ cost b := by
  cases b <;> simp [cost] <;> norm_num [alphaQ, betaQ]

/-- Dual-frame data for a single 3-of-5 tree node. -/
def nodeData (s b : Bool) (q : Pick 3 5) : Twins D :=
  let T := triple (family s (first q 0)) (family s (first q 1)) (family s (first q 2))
  if b then ⟨T.y, T.x, fun i => (T.w i)⁻¹⟩ else T

theorem node_bound (s b : Bool) (q : Pick 3 5) :
    Bounded (nodeData s b q) (cost b) (cost (!b)) ∧
      ∀ r, tag b (family s) (first q r) ((nodeData s b q).x r) ((nodeData s b q).y r) := by
  have h := tables_444 s (first q 0) (first q 1) (first q 2)
    ((enumPick q).strictMono (show (0 : D) < 1 by decide))
    ((enumPick q).strictMono (show (1 : D) < 2 by decide))
  have hb := triple_bound_444 h.1 h.2.1 h.2.2
  constructor
  · cases b
    · exact hb
    · exact swap_bounded hb
  · intro r; cases b <;> fin_cases r <;> rfl

theorem join_bound {I1 I2 U W : Type} [Fintype I1] [DecidableEq I1] [Fintype I2] [DecidableEq I2]
    {P : U → V I1 → V I1 → Prop} {Q : W → V I2 → V I2 → Prop}
    {u : I1 → U} {v : I1 → I2 → W} {B : Twins I1} {E : I1 → Twins I2}
    {a b c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : Bounded B a b ∧ ∀ i, P (u i) (B.x i) (B.y i))
    (g : ∀ i, Bounded (E i) c d ∧ ∀ j, Q (v i j) ((E i).x j) ((E i).y j)) :
    Bounded (branch B E) (a * c) (b * d) ∧
      ∀ r, glue P Q (u r.1, v r.1 r.2) ((branch B E).x r) ((branch B E).y r) := by
  refine ⟨branch_bounded hc hd h.1 (fun i => (g i).1), ?_⟩
  rintro ⟨i, j⟩
  exact ⟨_, _, _, _, h.2 i, (g i).2 j, rfl, rfl⟩

/-- Cell orientation map selecting primal vs. dual orientation per cell. -/
def bit (s : Bool) : Cell → Bool := if s then Prod.snd else Prod.fst

/-- Hierarchical 4-level dual-frame data associated with a depth-4 `Tree`. -/
def treeData (s : Bool) (b : Cell → Bool) (q : Tree) : Twins (Quad D) :=
  branch (nodeData s (b (false, false)) q.1) fun i =>
    branch (nodeData s (b (false, true)) (q.2 i).1) fun j =>
      branch (nodeData s (b (true, false)) ((q.2 i).2 j).1) fun k =>
        nodeData s (b (true, true)) (((q.2 i).2 j).2 k)

/-- Product of the four per-cell spectral bounds. -/
def treeCost (b : Cell → Bool) : ℝ :=
  cost (b (false, false)) * (cost (b (false, true)) *
    (cost (b (true, false)) * cost (b (true, true))))

theorem tree_bound (s : Bool) (b : Cell → Bool) (q : Tree) :
    Bounded (treeData s b q) (treeCost b) (treeCost fun c => !(b c)) ∧
      ∀ r, grid b (family s) (word q r) ((treeData s b q).x r) ((treeData s b q).y r) :=
  join_bound (mul_nonneg (cost_pos _) (mul_nonneg (cost_pos _) (cost_pos _)))
    (mul_nonneg (cost_pos _) (mul_nonneg (cost_pos _) (cost_pos _)))
    (node_bound s (b (false, false)) q.1) fun i =>
      join_bound (mul_nonneg (cost_pos _) (cost_pos _)) (mul_nonneg (cost_pos _) (cost_pos _))
        (node_bound s (b (false, true)) (q.2 i).1) fun j =>
          join_bound (cost_pos _) (cost_pos _)
            (node_bound s (b (true, false)) ((q.2 i).2 j).1) fun k =>
              node_bound s (b (true, true)) (((q.2 i).2 j).2 k)

/-- Relabeled dual-frame data on `Block` for side `s` and tree `q`. -/
def dataAt (s : Bool) (q : Tree) : Twins Block :=
  relabel (coords D) (treeData s (bit s) q)

theorem data_bound (s : Bool) (q : Tree) : Bounded (dataAt s q) (capQ : ℝ) (capQ : ℝ) := by
  have h := (tree_bound s (bit s) q).1
  have e : treeCost (bit s) = (capQ : ℝ) := by
    cases s <;> simp [treeCost, bit, cost, capQ] <;> ring
  have f : treeCost (fun c => !(bit s c)) = (capQ : ℝ) := by
    cases s <;> simp [treeCost, bit, cost, capQ] <;> ring
  rw [e, f] at h
  exact relabel_bounded _ h

theorem data_plane (s : Bool) (q : Tree) (r : Quad D) (a b : ℚ) :
    faces (bit s) (family s) (word q r)
      (a • (dataAt s q).x (unpack r) + b • (dataAt s q).y (unpack r)) :=
  grid_plane ((tree_bound s (bit s) q).2 r) a b

/-- Positive-polarity leaf operator scaled by `1/56`. -/
def plus56 (B : Twins Block) (r : Block) : M Block := (1 / 56 : ℚ) • leaf B 1 r
/-- Negative-polarity leaf operator scaled by `1/55`. -/
def minus56 (B : Twins Block) (r : Block) : M Block := (1 / 55 : ℚ) • leaf B (-1) r
/-- Per-block telescoping residual operator for the 444-copy game. -/
def residual56 (B : Twins Block) : M Block :=
  (1 / 55 : ℚ) • ((56 : ℚ) • BoundGame.diag - polarized B 1)

theorem residual56_pos {B : Twins Block} (hd : Bounded B (capQ : ℝ) (capQ : ℝ)) :
    Positive (residual56 B) :=
  Cone.scale _ (by norm_num) (polarized_ub capQ_pos capQ_bound_56 hd)

theorem local_sum56 {B : Twins Block} (hd : Dual B) :
    (∑ r, minus56 B r) = BoundGame.diag - residual56 B ∧
    (∑ r, plus56 B r) = (∑ r, minus56 B r) + (1 / 56 : ℚ) • residual56 B := by
  have diff := polarized_diff hd
  simp only [plus56, minus56, ← Finset.smul_sum, leaf_sum, residual56, ← diff]
  constructor <;> funext i j <;>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> ring

theorem complement56_pos {B : Twins Block} (hd : Dual B) :
    Positive (BoundGame.diag - residual56 B) := by
  rw [← (local_sum56 hd).1]
  exact Cone.sum _ _ fun r _ =>
    .scale _ (by norm_num) (leaf_cone r (hd.1 r) (fun _ _ => trivial) (-1))

/-- 111-block residual profile placing `residual56` on chosen blocks and `diag` elsewhere. -/
def remaining (s : Bool) (q : Question) : Fin 111 → M Block :=
  Function.extend (enumPick q.1) (fun i => residual56 (dataAt s (q.2 i))) (fun _ => BoundGame.diag)

theorem remaining_in (s : Bool) (q : Question) (i : Fin 56) :
    remaining s q (enumPick q.1 i) = residual56 (dataAt s (q.2 i)) :=
  (enumPick q.1).injective.extend_apply _ _ _

theorem remaining_out (s : Bool) (q : Question) (k : Fin 111) (h : k ∉ Set.range (enumPick q.1)) :
    remaining s q k = BoundGame.diag :=
  Function.extend_apply' _ _ k h

theorem remaining_pos (s : Bool) (q : Question) (k : Fin 111) :
    Positive (remaining s q k) ∧ Positive (BoundGame.diag - remaining s q k) := by
  by_cases h : k ∈ Set.range (enumPick q.1)
  · obtain ⟨i, rfl⟩ := h
    rw [remaining_in]
    exact ⟨residual56_pos (data_bound s (q.2 i)), complement56_pos (data_bound s (q.2 i)).1⟩
  · rw [remaining_out s q k h, sub_self]
    exact ⟨Cone.all, .zero⟩

/-- Rational telescoping POVM entries for the 444-copy game. -/
def entries (s : Bool) (q : Question) (a : Answer) : M Local :=
  let B := dataAt s (q.2 a.1)
  report (remaining s q) (enumPick q.1 a.1) (plus56 B (unpack a.2)) (minus56 B (unpack a.2))

theorem entries_sum (s : Bool) (q : Question) : ∑ a, entries s q a = BoundGame.diag := by
  have reindex (Z : Block → M Block) : ∑ a : Quad D, Z (unpack a) = ∑ r, Z r :=
    Equiv.sum_comp (coords D).symm Z
  refine report_sum (enumPick q.1) (remaining s q)
    (fun i a => plus56 (dataAt s (q.2 i)) (unpack a))
    (fun i a => minus56 (dataAt s (q.2 i)) (unpack a))
    (remaining_out s q) ?_ ?_
  · intro i; rw [remaining_in, reindex]; exact (local_sum56 (data_bound s (q.2 i)).1).1
  · intro i; rw [remaining_in, reindex, reindex]
    simpa only [Nat.cast_ofNat] using (local_sum56 (data_bound s (q.2 i)).1).2

theorem entries_cone (s : Bool) (q : Question) (a : Answer) :
    Cone (fun z => ∃ x, z = ten x ∧
      faces (bit s) (family s) (position q a).2 (x (position q a).1)) (entries s q a) := by
  have h (t : ℚ) : Cone (faces (bit s) (family s) (word (q.2 a.1) a.2))
      (leaf (dataAt s (q.2 a.1)) t (unpack a.2)) :=
    leaf_cone _ ((data_bound s (q.2 a.1)).1.1 _) (data_plane s (q.2 a.1) a.2) t
  exact report_cone (fun k => (remaining_pos s q k).1) (fun k => (remaining_pos s q k).2)
    (enumPick q.1 a.1) (.scale _ (by norm_num) (h 1)) (.scale _ (by norm_num) (h (-1)))

/-- Complex POVM effects for the 444-copy game. -/
def povm (s : Bool) (q : Question) (a : Answer) : Matrix Local Local ℂ :=
  toComplex (entries s q a)

theorem povm_pos (s : Bool) (q : Question) (a : Answer) : (povm s q a).PosSemidef :=
  toComplex_pos (entries_cone s q a)

theorem povm_sum (s : Bool) (q : Question) : ∑ a, povm s q a = 1 :=
  toComplex_sum (entries_sum s q)

theorem povm_trace (q r : Question) (a b : Answer) :
    (∃ z : ℚ, ((povm false q a ⊗ₖ povm true r b) * density (upbPower 111)).trace = ↑z) ∧
    (position q a = position r b →
      born (density (upbPower 111)) (povm false q a) (povm true r b) = 0) := by
  have h := toComplex_trace (upbPower 111) (entries_cone false q a) (entries_cone true r b)
  refine ⟨h.1, fun eq => h.2 ?_⟩
  rintro _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
  rw [eq] at hx
  exact blocked.blocks (position r b).1 (corners zeros5 (unpack (position r b).2) _ _ hx hy)

/-- **Theorem 1A (Explicit 444-Copy Rational UPB POVM & Perfect Play).** -/
theorem formula_perfect_444 :
    (∀ s q a, (povm s q a).PosSemidef) ∧
    (∀ s q, ∑ a, povm s q a = 1) ∧
    (∀ s q a i j, ∃ t : ℚ, povm s q a i j = ↑t) ∧
    (∀ q r a b, 0 ≤ born (density (upbPower 111)) (povm false q a) (povm true r b)) ∧
    (∀ q r a b, ∃ z : ℚ,
      ((povm false q a ⊗ₖ povm true r b) * density (upbPower 111)).trace = ↑z) ∧
    (∀ q r, ∑ a, ∑ b, born (density (upbPower 111)) (povm false q a) (povm true r b) = 1) ∧
    (∀ q r r' a,
      ∑ b, born (density (upbPower 111)) (povm false q a) (povm true r b) =
      ∑ b, born (density (upbPower 111)) (povm false q a) (povm true r' b)) ∧
    (∀ q q' r b,
      ∑ a, born (density (upbPower 111)) (povm false q a) (povm true r b) =
      ∑ a, born (density (upbPower 111)) (povm false q' a) (povm true r b)) ∧
    (∀ q r a b, position q a = position r b →
      born (density (upbPower 111)) (povm false q a) (povm true r b) = 0) ∧
    (∀ q r, ∑ a, ∑ b, payoff q r a b *
      born (density (upbPower 111)) (povm false q a) (povm true r b) = 1) ∧
    score payoff (fun q r a b =>
      born (density (upbPower 111)) (povm false q a) (povm true r b)) = 1 := by
  have : Nonempty Question := has_question
  have halive : Alive (upbPower 111) := (alive.blocks Cell).blocks (Fin 111)
  have hc := consequences_rect _ (density_psd halive) (density_trace halive)
    payoff (fun q r a b => position q a = position r b) (fun _ _ _ _ => rfl)
    (povm false) (povm true) (povm_pos false) (povm_pos true)
    (povm_sum false) (povm_sum true) povm_trace
  rw [← score_eq_scoreRect] at hc
  exact ⟨povm_pos, povm_sum, fun s q a i j => ⟨entries s q a i j, rfl⟩, hc⟩

open MeasureTheory in
/-- **Theorem 1A Master Package (`selection_bound_entanglement_444`):**
    444 copies of the exact rational 5-cycle UPB state `sUpb` (`r = 14/11`) attain perfect play
    in the fixed selection game with 4,536 answers and `N = C(111,56) · 10^2240` questions,
    with exact classical value `1 - N⁻²` even under arbitrary shared randomness,
    partial-transpose invariance, entanglement, and singlet-overlap obstruction `≤ 1/2`. -/
theorem selection_bound_entanglement_444 :
    Nonempty Question ∧ Nonempty Answer ∧
    Fintype.card Question = Nat.choose 111 56 * 10 ^ 2240 ∧
    Fintype.card Answer = 4536 ∧
    Fintype.card Local = 3 ^ 444 ∧
    (density (upbPower 111)).PosSemidef ∧ (density (upbPower 111)).trace = 1 ∧
    ptA (density (upbPower 111)) = density (upbPower 111) ∧
    ptB (density (upbPower 111)) = density (upbPower 111) ∧
    bell payoff (povm false) (povm true) (density (upbPower 111)) = 1 ∧
    (∀ R ∈ closure (convexHull ℝ (productStates Local)),
      bell payoff (povm false) (povm true) R ≤ 1 - 1 / (Fintype.card Question : ℝ) ^ 2) ∧
    density (upbPower 111) ∉ closure (convexHull ℝ (productStates Local)) ∧
    singlet ∉ closure (filtered (upbPower 111)) ∧
    (∀ R ∈ closure (filtered (upbPower 111)), 0 < R.trace.re →
      (singlet * R).trace.re / R.trace.re ≤ 1 / 2) ∧
    (∀ f g : Question → Answer,
      ∑ q, ∑ r, payoff q r (f q) (g r) ≤ (Fintype.card Question : ℝ) ^ 2 - 1) ∧
    0 < 1 / (Fintype.card Question : ℝ) ^ 2 ∧
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (p s : Ω → Question → Answer → ℝ),
      (∀ z q a, 0 ≤ p z q a) → (∀ z r b, 0 ≤ s z r b) →
      (∀ z q, ∑ a, p z q a = 1) → (∀ z r, ∑ b, s z r b = 1) →
      (∀ q a, Measurable fun z => p z q a) → (∀ r b, Measurable fun z => s z r b) →
      score payoff (fun q r a b => ∫ z, p z q a * s z r b ∂μ) ≤
        1 - 1 / (Fintype.card Question : ℝ) ^ 2 := by
  have : Nonempty Question := has_question
  have halive : Alive (upbPower 111) := (alive.blocks Cell).blocks (Fin 111)
  have hpt : PT (upbPower 111) := (pt.blocks Cell).blocks (Fin 111)
  have bound : ∀ R ∈ closure (convexHull ℝ (productStates Local)),
      bell payoff (povm false) (povm true) R ≤ 1 - 1 / (Fintype.card Question : ℝ) ^ 2 :=
    fun _ sep => separable_bound deterministic (povm_pos false) (povm_pos true)
      (povm_sum false) (povm_sum true) sep
  have gap := sub_lt_self (1 : ℝ) strict_gap.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, avg⟩ := formula_perfect_444
  change bell payoff (povm false) (povm true) (density (upbPower 111)) = 1 at avg
  have hent : density (upbPower 111) ∉ closure (convexHull ℝ (productStates Local)) := by
    intro sep; have le := bound _ sep; rw [avg] at le; exact gap.not_ge le
  exact ⟨has_question, inferInstance, question_count, answer_count, local_dimension,
    density_psd halive, density_trace halive, ptA_density hpt, ptB_density hpt,
    avg, bound, hent, no_singlet halive hpt, fun _ hr => success_fidelity halive hpt hr,
    deterministic, strict_gap.1, fun _ _ μ _ p s => randomized μ p s⟩

end DirectPOVM444

end UPB444
end


end Papers.quantum_game_68
