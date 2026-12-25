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

public import Papers.quantum_game_68.IcoGame100

/-!
# Theorems 3A and 3B: 68-Copy Weighted Selection and Support Games

Continuation of `Papers.quantum_game_68.IcoGame100`: proves the 68-copy weighted selection game
(`formula_perfect_68`, `selection_bound_entanglement_68`) and the 68-copy quantitative support game
(`support_bound_entanglement_68`).
-/

@[expose] public section

namespace Papers.quantum_game_68


open scoped BigOperators Kronecker ComplexOrder Matrix
open Finset BoundGame PPTCore UPB444
noncomputable section
namespace IcoGame


/-! ### Section 6: Theorem 3A — 68-Copy Weighted Selection Game (`n = 17`, `1,377` Answers) -/

section Game68

/-- Per-block gain equal to `0` on `none` and `tierGain (minGood s t)` on `some t`. -/
def optGain (s : Bool) : Option (Tree6 4) → ℚ
  | none => 0
  | some t => tierGain (minGood s t)

/-- Valid 17-block weighted question with total gain at least `1`. -/
abbrev Q68 (s : Bool) :=
  { q : Fin 17 → Option (Tree6 4) // (1 : ℚ) ≤ ∑ k : Fin 17, optGain s (q k) }
/-- Alice's question type for the 68-copy weighted selection game. -/
abbrev QA68 := Q68 false
/-- Bob's question type for the 68-copy weighted selection game. -/
abbrev QB68 := Q68 true
/-- Answer type `Fin 17 × Quad D` for the 68-copy game. -/
abbrev Answer68 := Fin 17 × Quad D

/-- Optional collision board position produced by a 68-copy question and answer. -/
def pos68 (q : Fin 17 → Option (Tree6 4)) (a : Answer68) : Option (Fin 17 × Quad J6) :=
  (q a.1).map fun t => (a.1, word6 t a.2)

/-- Losing relation holding on unused blocks or board collisions. -/
def lose68 (q : QA68) (r : QB68) (a b : Answer68) : Prop :=
  match pos68 q.val a, pos68 r.val b with
  | some x, some y => x = y
  | _, _ => True

instance instDecidableLose68 (q : QA68) (r : QB68) (a b : Answer68) :
    Decidable (lose68 q r a b) := by
  unfold lose68
  cases pos68 q.val a <;> cases pos68 r.val b <;> infer_instance

/-- Binary payoff for the 68-copy weighted selection game. -/
def payoff68 (q : QA68) (r : QB68) (a b : Answer68) : ℝ :=
  if lose68 q r a b then 0 else 1

theorem answer68_count : Fintype.card Answer68 = 1377 := by
  simp only [Answer68, Quad, D, Fintype.card_prod, Fintype.card_fin]

theorem local68_dimension : Fintype.card Local68 = 3 ^ 68 := by
  simp only [Local68, Block, Cell, D, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin, ← pow_mul]

/-- Exact symmetry `|QA68| = |QB68|` via `mapTree`. -/
def q68Equiv : QA68 ≃ QB68 where
  toFun q := ⟨fun k => (q.val k).map mapTree, by
    have he : ∀ k, optGain true ((q.val k).map mapTree) = optGain false (q.val k) := by
      intro k; cases h : q.val k <;> simp [optGain, minGood_mapTree]
    simp_rw [he]; exact q.property⟩
  invFun r := ⟨fun k => (r.val k).map mapTreeInv, by
    have he : ∀ k, optGain false ((r.val k).map mapTreeInv) = optGain true (r.val k) := by
      intro k; cases h : r.val k
      · simp [optGain]
      · next t =>
        simp only [Option.map_some, optGain]
        have hm := minGood_mapTree (mapTreeInv t)
        rw [mapTree_right] at hm
        rw [hm]
    simp_rw [he]; exact r.property⟩
  left_inv q := by
    apply Subtype.ext; funext k; cases h : q.val k <;> simp [h, mapTree_left]
  right_inv r := by
    apply Subtype.ext; funext k; cases h : r.val k <;> simp [h, mapTree_right]

theorem question68_sym_card : Fintype.card QA68 = Fintype.card QB68 :=
  Fintype.card_congr q68Equiv

/-- On EVERY coloring of `Quad J6`, the Pareto frontier of the Icosahedral Conservation Law
    guarantees `optGain false tA + optGain true tB ≥ 151/1275`! -/
theorem block_pareto_gain (c : Quad J6 → Prop) :
    ∃ (tA tB : Option (Tree6 4)),
      (∀ t, tA = some t → ∀ a, c (word6 t a)) ∧
      (∀ t, tB = some t → ∀ a, ¬ c (word6 t a)) ∧
      (151 / 1275 : ℚ) ≤ optGain false tA + optGain true tB := by
  let cW (w : Word6 4) : Prop := c (fromWord6 w)
  by_cases hA4 : ∃ t : Tree6 4, 4 ≤ minGood false t ∧ ∀ a, cW (evalTree t a)
  · obtain ⟨t, ht1, ht2⟩ := hA4
    refine ⟨some t, none, fun _ he a => ?_, fun _ he => by simp at he, ?_⟩
    · cases he; exact ht2 (toAns6 a)
    · simp only [optGain, add_zero]
      exact le_trans (by norm_num [tierGain]) (tierGain_mono ht1)
  · rcases conservation_law 4 4 (by decide) cW with h | ⟨tB0, hB0_1, hB0_2⟩
    · exact (hA4 h).elim
    by_cases hA3 : ∃ t : Tree6 4, 3 ≤ minGood false t ∧ ∀ a, cW (evalTree t a)
    · obtain ⟨tA, hA1, hA2⟩ := hA3
      refine ⟨some tA, some tB0, fun _ he a => ?_, fun _ he a => ?_, ?_⟩
      · cases he; exact hA2 (toAns6 a)
      · cases he; exact hB0_2 (toAns6 a)
      · simp only [optGain]
        have h1 : tierGain 3 ≤ tierGain (minGood false tA) := tierGain_mono hA1
        have h2 : tierGain 0 ≤ tierGain (minGood true tB0) := tierGain_mono (Nat.zero_le _)
        have hsum : (151 / 1275 : ℚ) ≤ tierGain 3 + tierGain 0 := by norm_num [tierGain]
        linarith
    · rcases conservation_law 4 3 (by decide) cW with h | ⟨tB1, hB1_1, hB1_2⟩
      · exact (hA3 h).elim
      by_cases hA2 : ∃ t : Tree6 4, 2 ≤ minGood false t ∧ ∀ a, cW (evalTree t a)
      · obtain ⟨tA, hA1, hA2⟩ := hA2
        refine ⟨some tA, some tB1, fun _ he a => ?_, fun _ he a => ?_, ?_⟩
        · cases he; exact hA2 (toAns6 a)
        · cases he; exact hB1_2 (toAns6 a)
        · simp only [optGain]
          have h1 : tierGain 2 ≤ tierGain (minGood false tA) := tierGain_mono hA1
          have h2 : tierGain 1 ≤ tierGain (minGood true tB1) := tierGain_mono (by simpa using hB1_1)
          have hsum : (151 / 1275 : ℚ) ≤ tierGain 2 + tierGain 1 := by norm_num [tierGain]
          linarith
      · rcases conservation_law 4 2 (by decide) cW with h | ⟨tB2, hB2_1, hB2_2⟩
        · exact (hA2 h).elim
        by_cases hA1 : ∃ t : Tree6 4, 1 ≤ minGood false t ∧ ∀ a, cW (evalTree t a)
        · obtain ⟨tA, hA1, hA2⟩ := hA1
          refine ⟨some tA, some tB2, fun _ he a => ?_, fun _ he a => ?_, ?_⟩
          · cases he; exact hA2 (toAns6 a)
          · cases he; exact hB2_2 (toAns6 a)
          · simp only [optGain]
            have h1 : tierGain 1 ≤ tierGain (minGood false tA) := tierGain_mono hA1
            have h2 : tierGain 2 ≤ tierGain (minGood true tB2) :=
              tierGain_mono (by simpa using hB2_1)
            have hsum : (151 / 1275 : ℚ) ≤ tierGain 1 + tierGain 2 := by norm_num [tierGain]
            linarith
        · rcases conservation_law 4 1 (by decide) cW with h | ⟨tB3, hB3_1, hB3_2⟩
          · exact (hA1 h).elim
          by_cases hA0 : ∃ t : Tree6 4, 0 ≤ minGood false t ∧ ∀ a, cW (evalTree t a)
          · obtain ⟨tA, _, hA2⟩ := hA0
            refine ⟨some tA, some tB3, fun _ he a => ?_, fun _ he a => ?_, ?_⟩
            · cases he; exact hA2 (toAns6 a)
            · cases he; exact hB3_2 (toAns6 a)
            · simp only [optGain]
              have h1 : tierGain 0 ≤ tierGain (minGood false tA) := tierGain_mono (Nat.zero_le _)
              have h2 : tierGain 3 ≤ tierGain (minGood true tB3) :=
                tierGain_mono (by simpa using hB3_1)
              have hsum : (151 / 1275 : ℚ) ≤ tierGain 0 + tierGain 3 := by norm_num [tierGain]
              linarith
          · rcases conservation_law 4 0 (by decide) cW with h | ⟨tB4, hB4_1, hB4_2⟩
            · exact (hA0 h).elim
            refine ⟨none, some tB4, fun _ he => by simp at he, fun _ he a => ?_, ?_⟩
            · cases he; exact hB4_2 (toAns6 a)
            · simp only [optGain, zero_add]
              exact le_trans (show (151 / 1275 : ℚ) ≤ tierGain 4 by norm_num [tierGain])
                (tierGain_mono (by simpa using hB4_1))

/-- Across 17 blocks (`17 × 151/1275 = 151/75 > 2`), EVERY 2-coloring of `Fin 17 × Quad J6`
    yields either a valid `QA68` question all in `c` or a valid `QB68` question all in `¬ c`. -/
theorem monochromatic68 (c : Fin 17 × Quad J6 → Prop) :
    (∃ q : QA68, ∀ k t, q.val k = some t → ∀ a, c (k, word6 t a)) ∨
    (∃ r : QB68, ∀ k t, r.val k = some t → ∀ a, ¬ c (k, word6 t a)) := by
  choose tA tB hA hB hG using fun k : Fin 17 => block_pareto_gain (fun w => c (k, w))
  have hsum : (2 : ℚ) ≤
      (∑ k : Fin 17, optGain false (tA k)) + (∑ k : Fin 17, optGain true (tB k)) := by
    rw [← sum_add_distrib]
    calc (2 : ℚ) ≤ ∑ _k : Fin 17, (151 / 1275 : ℚ) := by norm_num
      _ ≤ ∑ k : Fin 17, (optGain false (tA k) + optGain true (tB k)) :=
          sum_le_sum fun k _ => hG k
  by_cases h1 : (1 : ℚ) ≤ ∑ k : Fin 17, optGain false (tA k)
  · exact .inl ⟨⟨tA, h1⟩, fun k t ht a => hA k t ht a⟩
  · exact .inr ⟨⟨tB, by linarith⟩, fun k t ht a => hB k t ht a⟩

theorem has_QA68 : Nonempty QA68 := by
  rcases monochromatic68 (fun _ => True) with ⟨q, _⟩ | ⟨r, hr⟩
  · exact ⟨q⟩
  · have hpos : (0 : ℚ) < ∑ k : Fin 17, optGain true (r.val k) :=
      lt_of_lt_of_le (by norm_num) r.property
    have hex : ∃ k : Fin 17, 0 < optGain true (r.val k) := by
      by_contra h
      push Not at h
      have hle : ∑ k : Fin 17, optGain true (r.val k) ≤ 0 :=
        sum_nonpos fun k _ => h k
      linarith
    obtain ⟨k, hk⟩ := hex
    cases he : r.val k with
    | none => simp [he, optGain] at hk
    | some t => exact (hr k t he (0, 0, 0, 0) trivial).elim

theorem has_QB68 : Nonempty QB68 := ⟨q68Equiv (Classical.choice has_QA68)⟩

theorem collision68 (f : QA68 → Answer68) (g : QB68 → Answer68) :
    ∃ q r, lose68 q r (f q) (g r) := by
  by_cases hqNone : ∃ q : QA68, q.val (f q).1 = none
  · obtain ⟨q, hq⟩ := hqNone
    obtain ⟨r⟩ := has_QB68
    refine ⟨q, r, ?_⟩
    simp [lose68, pos68, hq]
  · by_cases hrNone : ∃ r : QB68, r.val (g r).1 = none
    · obtain ⟨r, hr⟩ := hrNone
      obtain ⟨q⟩ := has_QA68
      refine ⟨q, r, ?_⟩
      simp [lose68, pos68, hr]
    · push Not at hqNone hrNone
      rcases monochromatic68 (fun z => ∃ r : QB68, pos68 r.val (g r) = some z) with
        ⟨q, hq⟩ | ⟨r, hr⟩
      · cases ht : q.val (f q).1 with
        | none => exact (hqNone q ht).elim
        | some t =>
          have hc := hq (f q).1 t ht (f q).2
          obtain ⟨r, hr⟩ := hc
          refine ⟨q, r, ?_⟩
          unfold lose68
          have hpq : pos68 q.val (f q) = some ((f q).1, word6 t (f q).2) := by simp [pos68, ht]
          rw [hpq, hr]
      · cases ht : r.val (g r).1 with
        | none => exact (hrNone r ht).elim
        | some t =>
          exact (hr (g r).1 t ht (g r).2 ⟨r, by simp [pos68, ht]⟩).elim

theorem deterministic68 (f : QA68 → Answer68) (g : QB68 → Answer68) :
    ∑ q, ∑ r, payoff68 q r (f q) (g r) ≤
      (Fintype.card QA68 : ℝ) * (Fintype.card QB68 : ℝ) - 1 := by
  obtain ⟨q, r, h⟩ := collision68 f g
  let v : QA68 → QB68 → ℚ := fun i j => if lose68 i j (f i) (g j) then 0 else 1
  have hv := classical_bound_rect v (fun i j => by unfold v; split <;> norm_num)
    (i := q) (j := r) (by simp [v, h])
  have e (i j) : payoff68 i j (f i) (g j) = (v i j : ℝ) := by unfold v payoff68; split <;> simp
  simp only [e]
  exact_mod_cast hv

/-! Explicit Weighted Telescoping POVM for the 68-Copy Selection Game (`report_sum_weighted`). -/

/-- Per-block residual operator for polarization gain `p`. -/
def blockResidual (p : ℚ) (B : Twins Block) : M Block :=
  (p / (1 - p)) • (p⁻¹ • BoundGame.diag - polarized B 1)

/-- Negative-polarity per-block leaf operator for gain `p`. -/
def blockMinus (p : ℚ) (B : Twins Block) (r : Block) : M Block :=
  (p / (1 - p)) • leaf B (-1) r

/-- Weighted positive/negative-polarity per-block leaf operator for gain `p` and weight `α`. -/
def blockPlus (p α : ℚ) (B : Twins Block) (r : Block) : M Block :=
  (1 - α) • blockMinus p B r + (α * p) • leaf B 1 r

theorem blockResidual_pos {g : ℕ} (hg : g ≤ 4) {B : Twins Block}
    (hd : Bounded B ((tierM g : ℚ) : ℝ) ((tierM g : ℚ) : ℝ)) :
    Positive (blockResidual (tierGain g) B) := by
  have hp0 := tierGain_pos g
  have hp1 := tierGain_lt_one g
  have hfac : 0 ≤ tierGain g / (1 - tierGain g) := div_nonneg hp0.le (sub_pos.mpr hp1).le
  exact Cone.scale _ hfac (polarized_ub (tierM_pos g) (tier_cap_bound g hg) hd)

theorem block_local_sums {p α : ℚ} (hp0 : 0 < p) (hp1 : p < 1) {B : Twins Block} (hd : Dual B) :
    (∑ r, blockMinus p B r) = BoundGame.diag - blockResidual p B ∧
    (∑ r, blockPlus p α B r) = (∑ r, blockMinus p B r) + (α * p) • blockResidual p B := by
  have diff := polarized_diff hd
  have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  have hpne : p ≠ 0 := hp0.ne'
  have hminus : (∑ r, blockMinus p B r) = BoundGame.diag - blockResidual p B := by
    simp only [blockMinus, ← Finset.smul_sum, leaf_sum, blockResidual, ← diff]
    funext i j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  refine ⟨hminus, ?_⟩
  simp only [blockPlus, sum_add_distrib, ← Finset.smul_sum, leaf_sum, hminus, blockResidual]
  funext i j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem blockComplement_pos {p : ℚ} (hp0 : 0 < p) (hp1 : p < 1) {B : Twins Block} (hd : Dual B) :
    Positive (BoundGame.diag - blockResidual p B) := by
  rw [← (block_local_sums (α := 1) hp0 hp1 hd).1]
  have hfac : 0 ≤ p / (1 - p) := div_nonneg hp0.le (sub_pos.mpr hp1).le
  exact Cone.sum _ _ fun r _ => .scale _ hfac (leaf_cone r (hd.1 r) (fun _ _ => trivial) (-1))

/-- Total gain across the 17 blocks of a 68-copy question. -/
def totGain68 (s : Bool) (q : Q68 s) : ℚ := ∑ k : Fin 17, optGain s (q.val k)

/-- 17-block residual profile for a 68-copy question. -/
def rem68 (s : Bool) (q : Q68 s) (k : Fin 17) : M Block :=
  match q.val k with
  | none => BoundGame.diag
  | some t => blockResidual (tierGain (minGood s t)) (icoDataAt s t)

/-- Weighted positive-polarity block operator for a 68-copy question. -/
def plus68 (s : Bool) (q : Q68 s) (k : Fin 17) (a : Quad D) : M Block :=
  match q.val k with
  | none => 0
  | some t => blockPlus (tierGain (minGood s t)) (totGain68 s q)⁻¹ (icoDataAt s t) (unpack a)

/-- Negative-polarity block operator for a 68-copy question. -/
def minus68 (s : Bool) (q : Q68 s) (k : Fin 17) (a : Quad D) : M Block :=
  match q.val k with
  | none => 0
  | some t => blockMinus (tierGain (minGood s t)) (icoDataAt s t) (unpack a)

/-- Normalized telescoping weight `optGain / totGain68` on block `k`. -/
def coeff68 (s : Bool) (q : Q68 s) (k : Fin 17) : ℚ :=
  (totGain68 s q)⁻¹ * optGain s (q.val k)

theorem rem68_pos (s : Bool) (q : Q68 s) (k : Fin 17) :
    Positive (rem68 s q k) ∧ Positive (BoundGame.diag - rem68 s q k) := by
  unfold rem68
  cases h : q.val k with
  | none => rw [sub_self]; exact ⟨Cone.all, .zero⟩
  | some t =>
    exact ⟨blockResidual_pos (minGood_le_depth s t) (icoData_bound s t),
      blockComplement_pos (tierGain_pos _) (tierGain_lt_one _) (icoData_bound s t).1⟩

/-- Rational weighted telescoping POVM entries for the 68-copy game. -/
def entries68 (s : Bool) (q : Q68 s) (a : Answer68) : M Local68 :=
  report (rem68 s q) a.1 (plus68 s q a.1 a.2) (minus68 s q a.1 a.2)

theorem entries68_sum (s : Bool) (q : Q68 s) : ∑ a, entries68 s q a = BoundGame.diag := by
  have hgt : 0 < totGain68 s q := lt_of_lt_of_le (by norm_num) q.property
  have reindex (Z : Block → M Block) : ∑ a : Quad D, Z (unpack a) = ∑ r, Z r :=
    Equiv.sum_comp (coords D).symm Z
  refine report_sum_weighted (rem68 s q) (plus68 s q) (minus68 s q) (coeff68 s q) ?_ ?_ ?_
  · unfold coeff68
    rw [← mul_sum]
    exact inv_mul_cancel₀ hgt.ne'
  · intro k
    unfold rem68 minus68
    cases h : q.val k with
    | none => simp [sub_self]
    | some t =>
      rw [reindex]
      exact (block_local_sums (α := (totGain68 s q)⁻¹) (tierGain_pos _) (tierGain_lt_one _)
        (icoData_bound s t).1).1
  · intro k
    unfold rem68 plus68 minus68 coeff68
    cases h : q.val k with
    | none => simp [optGain]
    | some t =>
      simp only [optGain]
      rw [reindex, reindex]
      exact (block_local_sums (α := (totGain68 s q)⁻¹) (tierGain_pos _) (tierGain_lt_one _)
        (icoData_bound s t).1).2

/-- Support predicate satisfied by vectors in the cone of `entries68 s q a`. -/
def pred68 (s : Bool) (q : Q68 s) (a : Answer68) (z : V Local68) : Prop :=
  match pos68 q.val a with
  | none => False
  | some p => ∃ x, z = ten x ∧ icoFaces s p.2 (x p.1)

theorem entries68_cone (s : Bool) (q : Q68 s) (a : Answer68) :
    Cone (pred68 s q a) (entries68 s q a) := by
  unfold entries68 pred68 pos68 plus68 minus68
  cases h : q.val a.1 with
  | none =>
    simp only [Option.map_none, report_zero]
    exact .zero
  | some t =>
    simp only [Option.map_some]
    have hleaf (u : ℚ) : Cone (icoFaces s (word6 t a.2))
        (leaf (icoDataAt s t) u (unpack a.2)) :=
      leaf_cone _ ((icoData_bound s t).1.1 _) (icoData_plane s t a.2) u
    have hp0 := tierGain_pos (minGood s t)
    have hp1 := tierGain_lt_one (minGood s t)
    have hfac : 0 ≤ tierGain (minGood s t) / (1 - tierGain (minGood s t)) :=
      div_nonneg hp0.le (sub_pos.mpr hp1).le
    have hmin : Cone (icoFaces s (word6 t a.2))
        (blockMinus (tierGain (minGood s t)) (icoDataAt s t) (unpack a.2)) :=
      .scale _ hfac (hleaf (-1))
    have hα0 : 0 ≤ (totGain68 s q)⁻¹ := inv_nonneg.mpr (le_trans (by norm_num) q.property)
    have hα1 : 0 ≤ 1 - (totGain68 s q)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ q.property)
    have hpl : Cone (icoFaces s (word6 t a.2))
        (blockPlus (tierGain (minGood s t)) (totGain68 s q)⁻¹ (icoDataAt s t) (unpack a.2)) :=
      (Cone.scale _ hα1 hmin).add (Cone.scale _ (mul_nonneg hα0 hp0.le) (hleaf 1))
    exact report_cone (fun k => (rem68_pos s q k).1) (fun k => (rem68_pos s q k).2)
      a.1 hpl hmin

/-- Alice's complex POVM effects for the 68-copy selection game. -/
def povm68A (q : QA68) (a : Answer68) : Matrix Local68 Local68 ℂ :=
  toComplex (entries68 false q a)

/-- Bob's complex POVM effects for the 68-copy selection game. -/
def povm68B (r : QB68) (b : Answer68) : Matrix Local68 Local68 ℂ :=
  toComplex (entries68 true r b)

theorem povm68A_pos (q : QA68) (a : Answer68) : (povm68A q a).PosSemidef :=
  toComplex_pos (entries68_cone false q a)

theorem povm68B_pos (r : QB68) (b : Answer68) : (povm68B r b).PosSemidef :=
  toComplex_pos (entries68_cone true r b)

theorem povm68A_sum (q : QA68) : ∑ a, povm68A q a = 1 :=
  toComplex_sum (entries68_sum false q)

theorem povm68B_sum (r : QB68) : ∑ b, povm68B r b = 1 :=
  toComplex_sum (entries68_sum true r)

theorem povm68_trace (q : QA68) (r : QB68) (a b : Answer68) :
    (∃ z : ℚ, ((povm68A q a ⊗ₖ povm68B r b) * density (icoPower 17)).trace = ↑z) ∧
    (lose68 q r a b →
      born (density (icoPower 17)) (povm68A q a) (povm68B r b) = 0) := by
  have h := toComplex_trace (icoPower 17) (entries68_cone false q a) (entries68_cone true r b)
  refine ⟨h.1, fun hl => h.2 ?_⟩
  intro x y hx hy
  unfold lose68 at hl
  unfold pred68 at hx hy
  cases hpa : pos68 q.val a with
  | none => simp [hpa] at hx
  | some pa =>
    cases hpb : pos68 r.val b with
    | none => simp [hpb] at hy
    | some pb =>
      simp only [hpa, hpb] at hl hx hy
      subst hl
      rcases hx with ⟨ux, rfl, hux⟩
      rcases hy with ⟨uy, rfl, huy⟩
      exact blocked.blocks pa.1 (corners zeros6 (unpack pa.2) _ _ hux huy)

/-- **Theorem 3A (Explicit 68-Copy Weighted Selection Game POVM & Perfect Play).** -/
theorem formula_perfect_68 :
    (∀ q a, (povm68A q a).PosSemidef) ∧
    (∀ r b, (povm68B r b).PosSemidef) ∧
    (∀ q, ∑ a, povm68A q a = 1) ∧
    (∀ r, ∑ b, povm68B r b = 1) ∧
    (∀ q a i j, ∃ t : ℚ, povm68A q a i j = ↑t) ∧
    (∀ r b i j, ∃ t : ℚ, povm68B r b i j = ↑t) ∧
    (∀ q r a b, 0 ≤ born (density (icoPower 17)) (povm68A q a) (povm68B r b)) ∧
    (∀ q r a b, ∃ z : ℚ,
      ((povm68A q a ⊗ₖ povm68B r b) * density (icoPower 17)).trace = ↑z) ∧
    (∀ q r, ∑ a, ∑ b, born (density (icoPower 17)) (povm68A q a) (povm68B r b) = 1) ∧
    (∀ q r r' a,
      ∑ b, born (density (icoPower 17)) (povm68A q a) (povm68B r b) =
      ∑ b, born (density (icoPower 17)) (povm68A q a) (povm68B r' b)) ∧
    (∀ q q' r b,
      ∑ a, born (density (icoPower 17)) (povm68A q a) (povm68B r b) =
      ∑ a, born (density (icoPower 17)) (povm68A q' a) (povm68B r b)) ∧
    (∀ q r a b, lose68 q r a b →
      born (density (icoPower 17)) (povm68A q a) (povm68B r b) = 0) ∧
    (∀ q r, ∑ a, ∑ b, payoff68 q r a b *
      born (density (icoPower 17)) (povm68A q a) (povm68B r b) = 1) ∧
    scoreRect payoff68 (fun q r a b =>
      born (density (icoPower 17)) (povm68A q a) (povm68B r b)) = 1 := by
  have : Nonempty QA68 := has_QA68
  have : Nonempty QB68 := has_QB68
  have halive : Alive (icoPower 17) := (alive_ico.blocks Cell).blocks (Fin 17)
  have hc := consequences_rect _ (density_psd halive) (density_trace halive)
    payoff68 lose68 (fun _ _ _ _ => rfl)
    povm68A povm68B povm68A_pos povm68B_pos povm68A_sum povm68B_sum povm68_trace
  exact ⟨povm68A_pos, povm68B_pos, povm68A_sum, povm68B_sum,
    fun q a i j => ⟨entries68 false q a i j, rfl⟩,
    fun r b i j => ⟨entries68 true r b i j, rfl⟩, hc⟩

open MeasureTheory in
/-- **Theorem 3A Master Package (`selection_bound_entanglement_68`):**
    68 copies (`17 × 4`) of the fixed, unfiltered, exact rational PT-invariant two-qutrit state
    `sIco` achieve perfect quantum play in a weighted fixed-payoff selection game (`1,377`
    answers, `|QA68| = |QB68|`, local dimension `3^68`), beating all classical and shared-randomness
    strategies, excluding separable states, and obeying the singlet-overlap bound `≤ 1/2`. -/
theorem selection_bound_entanglement_68 :
    Nonempty QA68 ∧ Nonempty QB68 ∧ Nonempty Answer68 ∧
    Fintype.card QA68 = Fintype.card QB68 ∧
    Fintype.card Answer68 = 1377 ∧
    Fintype.card Local68 = 3 ^ 68 ∧
    (density (icoPower 17)).PosSemidef ∧ (density (icoPower 17)).trace = 1 ∧
    ptA (density (icoPower 17)) = density (icoPower 17) ∧
    ptB (density (icoPower 17)) = density (icoPower 17) ∧
    bellRect payoff68 povm68A povm68B (density (icoPower 17)) = 1 ∧
    (∀ R ∈ closure (convexHull ℝ (productStates Local68)),
      bellRect payoff68 povm68A povm68B R ≤
        1 - 1 / ((Fintype.card QA68 : ℝ) * (Fintype.card QB68 : ℝ))) ∧
    density (icoPower 17) ∉ closure (convexHull ℝ (productStates Local68)) ∧
    singlet ∉ closure (filtered (icoPower 17)) ∧
    (∀ R ∈ closure (filtered (icoPower 17)), 0 < R.trace.re →
      (singlet * R).trace.re / R.trace.re ≤ 1 / 2) ∧
    (∀ (f : QA68 → Answer68) (g : QB68 → Answer68),
      ∑ q, ∑ r, payoff68 q r (f q) (g r) ≤
        (Fintype.card QA68 : ℝ) * (Fintype.card QB68 : ℝ) - 1) ∧
    0 < 1 / ((Fintype.card QA68 : ℝ) * (Fintype.card QB68 : ℝ)) ∧
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (p : Ω → QA68 → Answer68 → ℝ) (s : Ω → QB68 → Answer68 → ℝ),
      (∀ z q a, 0 ≤ p z q a) → (∀ z r b, 0 ≤ s z r b) →
      (∀ z q, ∑ a, p z q a = 1) → (∀ z r, ∑ b, s z r b = 1) →
      (∀ q a, Measurable fun z => p z q a) → (∀ r b, Measurable fun z => s z r b) →
      scoreRect payoff68 (fun q r a b => ∫ z, p z q a * s z r b ∂μ) ≤
        1 - 1 / ((Fintype.card QA68 : ℝ) * (Fintype.card QB68 : ℝ)) := by
  have : Nonempty QA68 := has_QA68
  have : Nonempty QB68 := has_QB68
  have halive : Alive (icoPower 17) := (alive_ico.blocks Cell).blocks (Fin 17)
  have hpt : PT (icoPower 17) := (pt_ico.blocks Cell).blocks (Fin 17)
  have hgap : 0 < 1 / ((Fintype.card QA68 : ℝ) * (Fintype.card QB68 : ℝ)) := gapRect_pos
  have bound : ∀ R ∈ closure (convexHull ℝ (productStates Local68)),
      bellRect payoff68 povm68A povm68B R ≤
        1 - 1 / ((Fintype.card QA68 : ℝ) * (Fintype.card QB68 : ℝ)) :=
    fun _ sep => separable_bound_rect deterministic68 povm68A_pos povm68B_pos
      povm68A_sum povm68B_sum sep
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, avg⟩ := formula_perfect_68
  change bellRect payoff68 povm68A povm68B (density (icoPower 17)) = 1 at avg
  have hent : density (icoPower 17) ∉ closure (convexHull ℝ (productStates Local68)) := by
    intro sep; have le := bound _ sep; rw [avg] at le
    exact (sub_lt_self (1 : ℝ) hgap).not_ge le
  exact ⟨has_QA68, has_QB68, inferInstance, question68_sym_card, answer68_count,
    local68_dimension, density_psd halive, density_trace halive, ptA_density hpt, ptB_density hpt,
    avg, bound, hent, no_singlet halive hpt, fun _ hr => success_fidelity halive hpt hr,
    deterministic68, hgap, fun _ _ μ _ p s => shared_bound_rect deterministic68 μ p s⟩

/-! ### Section 7: Theorem 3B — 68-Copy Quantitative Support Game (`2^22032` Questions) -/

/-- Binary coloring question space `Fin 17 × Quad J6 → Bool` of size `2^22032`. -/
abbrev SupportQ68 := Fin 17 × Quad J6 → Bool

theorem supportQ68_card : Fintype.card SupportQ68 = 2 ^ 22032 := by
  simp only [SupportQ68, Quad, J6, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin]

/-- Support predicate for coordinate `z` in the 68-copy quantitative support game. -/
def suppPred (s : Bool) (z : Fin 17 × Quad J6) (v : V Local68) : Prop :=
  ∃ x, v = ten x ∧ icoFaces s z.2 (x z.1)

theorem supp_cones (c : SupportQ68) :
    Cone (assigned (suppPred false) true c) BoundGame.diag ∨
    Cone (assigned (suppPred true) false c) BoundGame.diag := by
  rcases monochromatic68 (fun z => c z = true) with ⟨q, hq⟩ | ⟨r, hr⟩
  · left
    have hcone : Cone (fun v => ∃ x, v = ten x ∧ ∃ a : Answer68,
        ∃ t, q.val a.1 = some t ∧ icoFaces false (word6 t a.2) (x a.1)) BoundGame.diag := by
      rw [← entries68_sum false q]
      apply Cone.sum
      intro a _
      refine (entries68_cone false q a).mono ?_
      intro v hv
      unfold pred68 pos68 at hv
      cases ht : q.val a.1 with
      | none => simp [ht] at hv
      | some t =>
        simp only [ht, Option.map_some] at hv
        rcases hv with ⟨x, rfl, hux⟩
        exact ⟨x, rfl, a, t, ht, hux⟩
    exact hcone.mono (by
      rintro v ⟨x, rfl, a, t, ht, hux⟩
      exact ⟨(a.1, word6 t a.2), hq a.1 t ht a.2, ⟨x, rfl, hux⟩⟩)
  · right
    have hcone : Cone (fun v => ∃ x, v = ten x ∧ ∃ b : Answer68,
        ∃ t, r.val b.1 = some t ∧ icoFaces true (word6 t b.2) (x b.1)) BoundGame.diag := by
      rw [← entries68_sum true r]
      apply Cone.sum
      intro b _
      refine (entries68_cone true r b).mono ?_
      intro v hv
      unfold pred68 pos68 at hv
      cases ht : r.val b.1 with
      | none => simp [ht] at hv
      | some t =>
        simp only [ht, Option.map_some] at hv
        rcases hv with ⟨x, rfl, hux⟩
        exact ⟨x, rfl, b, t, ht, hux⟩
    exact hcone.mono (by
      rintro v ⟨x, rfl, b, t, ht, hux⟩
      exact ⟨(b.1, word6 t b.2), Bool.eq_false_iff.mpr (hr b.1 t ht b.2), ⟨x, rfl, hux⟩⟩)

/-- **Theorem 3B (`support_bound_entanglement_68`):**
    68 copies of `sIco` (`d_loc = 3^68`) win a quantitative support game on `2^22032`
    questions using rational-entry POVMs whose effects have rank at most one, with
    perfect quantum score and classical loss `≥ 2^-44064`. -/
theorem support_bound_entanglement_68 :
    Fintype.card SupportQ68 = 2 ^ 22032 ∧
    Fintype.card Local68 = 3 ^ 68 ∧
    (density (icoPower 17)).PosSemidef ∧ (density (icoPower 17)).trace = 1 ∧
    ptA (density (icoPower 17)) = density (icoPower 17) ∧
    ptB (density (icoPower 17)) = density (icoPower 17) ∧
    GameOn (density (icoPower 17)) SupportQ68 ∧
    density (icoPower 17) ∉ closure (convexHull ℝ (productStates Local68)) ∧
    singlet ∉ closure (filtered (icoPower 17)) ∧
    (∀ R ∈ closure (filtered (icoPower 17)), 0 < R.trace.re →
      (singlet * R).trace.re / R.trace.re ≤ 1 / 2) := by
  have halive : Alive (icoPower 17) := (alive_ico.blocks Cell).blocks (Fin 17)
  have hpt : PT (icoPower 17) := (pt_ico.blocks Cell).blocks (Fin 17)
  have hblk : ∀ z : Fin 17 × Quad J6, ∀ x y, suppPred false z x → suppPred true z y →
      blocked (icoPower 17) x y := by
    rintro z _ _ ⟨ux, rfl, hux⟩ ⟨uy, rfl, huy⟩
    exact blocked.blocks z.1 (corners zeros6 (unpack z.2) _ _ hux huy)
  have hgame : GameOn (density (icoPower 17)) SupportQ68 := by
    choose F G hF hG hP using fun c : SupportQ68 => menu (supp_cones c)
    refine of_frames halive hF hG fun a b => ?_
    classical
    let c : SupportQ68 := fun z => decide (∃ r, suppPred true z ((G r).x (b r)))
    rcases hP c with hA | hB
    · obtain ⟨z, hcz, hxz⟩ := hA (a c)
      obtain ⟨r, hry⟩ := of_decide_eq_true hcz
      refine classical_bound (fun q r => win (icoPower 17) (F q) (G r) (a q) (b r))
        (fun q r => by unfold win; split <;> norm_num) (i := c) (j := r) ?_
      simp [win, no_chance (hblk z _ _ hxz hry)]
    · obtain ⟨z, hcz, hyz⟩ := hB (b c)
      have hnot : ¬ ∃ r, suppPred true z ((G r).x (b r)) := of_decide_eq_false hcz
      exact (hnot ⟨c, hyz⟩).elim
  exact ⟨supportQ68_card, local68_dimension, density_psd halive, density_trace halive,
    ptA_density hpt, ptB_density hpt, hgame, hgame.entangled, no_singlet halive hpt,
    fun _ hr => success_fidelity halive hpt hr⟩

end Game68

end IcoGame
end


end Papers.quantum_game_68
