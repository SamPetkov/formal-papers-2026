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

public import Papers.quantum_game_68.UPB444

/-!
# Theorems 2, 3A, and 3B: Breaking the 444-Copy UPB Floor via Icosahedral Filtering
  (100-Copy Symmetric Selection Game, 68-Copy Weighted Selection Game, and 68-Copy Support Game)

Sole Author: Samuil Petkov.
Standing on the verified `BoundGame`/`PPTGame` framework of Lucas Huff (`hexagon:2612.02235v1`)
and our exact rational 5-cycle UPB state `UPB444.sUpb` (`r = 14/11`).

By applying the real rational local filter `G₁₂₀ ⊗ G₁₂₀` (`G₁₂₀ = R₁₂₀⁻ᵀ`) to `UPB444.sUpb`,
we obtain a fixed, unfiltered, exact rational, partial-transpose-invariant rank-4 two-qutrit
bound-entangled state `sIco` whose six kernel product rays `u6 j ⊗ v6 j` (`j : Fin 6`)
approximate the six equiangular lines of the regular icosahedron, with the
complement-exchanging 4-cycle permutation `π = (1 2 4 3) ∈ S₆` mapping
`H₁₀ ↔ H₁₀ᶜ` (note that the two rational sixth kernel vectors `u6 5` and `v6 5`
are distinct).

The 20 triples of `Fin 6` partition into the 10-triple hemi-icosahedron `H₁₀` (`goodA`) and its
10-triple complement (`goodB`), with every 4-subset of `Fin 6` containing both a `goodA` triple
and a `goodB` triple. Using exact balanced per-triple weights (`s_g = 979/1000, γ_g = 1861/1000`
on good triples; `s_b = 1283/500, γ_b = 1863/500` on bad triples), we prove:

1. **Icosahedral Conservation Law (`conservation_law`):**
   On every 2-coloring of `[6]^d` and every `0 ≤ k ≤ d`, either Alice has a monochromatic
   depth-`d` tree with `minGood ≥ k` or Bob has a monochromatic depth-`d` tree with
   `minGood ≥ d - k`.
2. **Theorem 2 (`selection_bound_entanglement_100` & `formula_perfect_100`):**
   At `d = 4, k = 2`, every tier-2 tree obeys `P_+ ≤ 13 I₈₁`, giving a **100-copy** (`n = 25`,
   `L = 13`, `d_loc = 3^100`) fixed-payoff selection game with `1,053` answers and isomorphic
   question sets `|QA₁₀₀| = |QB₁₀₀|`, classical value `≤ 1 - (|QA₁₀₀|·|QB₁₀₀|)⁻¹`, separable
   exclusion, and singlet-overlap obstruction `≤ 1/2`.
3. **Theorem 3A (`selection_bound_entanglement_68` & `formula_perfect_68`):**
   Exploiting all 6 Pareto cases of `g_A + g_B ≥ 3` with exact rational tier gains
   `(1/50, 1/25, 4/51, 1/7, 1/4)`, every 4-copy block obeys `p_A + p_B ≥ 151/1275`, so `n = 17`
   blocks (**68 copies**, `d_loc = 3^68`, `1,377` answers) satisfy `17 · (151/1275) = 151/75 > 2`,
   yielding an explicit rational weighted telescoping POVM (`report_sum_weighted`) with perfect
   quantum play, strict classical/shared-randomness gap, separable exclusion, and singlet-overlap
   obstruction `≤ 1/2`.
4. **Theorem 3B (`support_bound_entanglement_68`):**
   On the same 68-copy state `icoPower 17`, a quantitative support game `GameOn` with
   `2^22032` questions, rational-entry POVMs whose effects have rank at most one, and
   classical loss `≥ 2^-44064`.
-/

@[expose] public section

namespace Papers.quantum_game_68


open scoped BigOperators Kronecker ComplexOrder Matrix
open Finset BoundGame PPTCore UPB444

noncomputable section
namespace IcoGame


/-- Six-ray icosahedral index `Fin 6`. -/
abbrev J6 := Fin 6
/-- Single 4-copy local basis index `Cell → D`. -/
abbrev Block := Cell → D
/-- Local Hilbert-space basis index for 100 copies (`25` blocks of 4 qutrits). -/
abbrev Local100 := Fin 25 → Block
/-- Local Hilbert-space basis index for 68 copies (`17` blocks of 4 qutrits). -/
abbrev Local68 := Fin 17 → Block

/-! ### Section 1: Exact Rational Filtered Icosahedral State `sIco` -/

/-- Exact rational upper-triangular filter matrix `R₁₂₀`. -/
def R120 : M D :=
  ![![120, -54, 26], ![0, -107, -42], ![0, 0, 130]]

/-- Inverse-transpose rational filter matrix `G₁₂₀ = R₁₂₀⁻ᵀ`. -/
def G120 : M D :=
  ![![1 / 120, 0, 0], ![-9 / 2140, -1 / 107, 0], ![-101 / 33384, -21 / 6955, 1 / 130]]

theorem R120_G120_dual : ∀ p p' : D, (∑ i : D, R120 i p * G120 i p') = BoundGame.diag p p' := by
  intro p p'
  simp only [Fin.sum_univ_three]
  revert p p'
  decide +kernel

/-- The fixed, unfiltered, exact rational, PT-invariant rank-4 two-qutrit bound-entangled state. -/
def sIco : WState D T := filterState G120 G120 UPB444.sUpb

/-- Tensor power of `n` four-copy blocks of `sIco`. -/
def icoPower (n : ℕ) := blocks (Fin n) (blocks Cell sIco)

theorem pt_ico : PT sIco := PT.filter G120 G120 UPB444.pt

theorem alive_ico : Alive sIco :=
  ⟨0, 0, 2,
    by decide +kernel,
    by
      change (∑ p : D, ∑ q : D, G120 0 p * UPB444.sUpb.S 0 p q * G120 2 q) ≠ 0
      simp only [Fin.sum_univ_three]
      decide +kernel⟩

/-- Six pre-filter Alice kernel rays. -/
def u6raw : J6 → V D :=
  ![UPB444.u 0, UPB444.u 1, UPB444.u 2, UPB444.u 3, UPB444.u 4, UPB444.u5]

/-- Six pre-filter Bob kernel rays. -/
def v6raw : J6 → V D :=
  ![UPB444.v 0, UPB444.v 1, UPB444.v 2, UPB444.v 3, UPB444.v 4, UPB444.v5]

/-- Six post-filter Alice icosahedral kernel rays. -/
def u6 : J6 → V D := ![
  ![120, 0, 0],
  ![958 / 11, 589 / 11, 1820 / 11],
  ![110, -1960 / 11, 130],
  ![-956 / 11, -588 / 11, 1820 / 11],
  ![-54, -107, 0],
  ![-149484026467429 / 1362455970806, 67873451829 / 380893478, 130]]

/-- Six post-filter Bob icosahedral kernel rays. -/
def v6 : J6 → V D := ![
  ![120, 0, 0],
  ![-956 / 11, -588 / 11, 1820 / 11],
  ![958 / 11, 589 / 11, 1820 / 11],
  ![-54, -107, 0],
  ![110, -1960 / 11, 130],
  ![-149484207582797 / 1363392579640, 67848843637 / 381155320, 130]]

theorem u6_eq : ∀ j : J6, u6 j = matVec R120 (u6raw j) := by
  intro j
  funext i
  change u6 j i = ∑ p : D, R120 i p * u6raw j p
  rw [Fin.sum_univ_three]
  revert j i
  decide +kernel

theorem v6_eq : ∀ j : J6, v6 j = matVec R120 (v6raw j) := by
  intro j
  funext i
  change v6 j i = ∑ p : D, R120 i p * v6raw j p
  rw [Fin.sum_univ_three]
  revert j i
  decide +kernel

theorem zeros6 : ∀ j : J6, blocked sIco (u6 j) (v6 j) := by
  intro j
  rw [u6_eq, v6_eq]
  refine blocked.filter R120_G120_dual R120_G120_dual ?_
  fin_cases j
  · exact UPB444.zeros5 0
  · exact UPB444.zeros5 1
  · exact UPB444.zeros5 2
  · exact UPB444.zeros5 3
  · exact UPB444.zeros5 4
  · exact UPB444.zero6

/-! ### Section 2: Hemi-Icosahedron `H₁₀` and Exact Balanced Single-Slot Bounds -/

/-- Selects Alice's six rays (`false`) or Bob's six rays (`true`). -/
def fam6 (s : Bool) : J6 → V D := if s then v6 else u6

/-- Indicator of the 10 hemi-icosahedron triangular faces among 3-subsets of `Fin 6`. -/
def isH10Tri (a b c : J6) : Bool :=
  (a == 0 && b == 1 && c == 2) ||
  (a == 0 && b == 1 && c == 4) ||
  (a == 0 && b == 2 && c == 5) ||
  (a == 0 && b == 3 && c == 4) ||
  (a == 0 && b == 3 && c == 5) ||
  (a == 1 && b == 2 && c == 3) ||
  (a == 1 && b == 3 && c == 5) ||
  (a == 1 && b == 4 && c == 5) ||
  (a == 2 && b == 3 && c == 4) ||
  (a == 2 && b == 4 && c == 5)

/-- Good-triple predicate for Alice (`isH10Tri`) or Bob (`!isH10Tri`). -/
def isGoodTri (s : Bool) (a b c : J6) : Bool :=
  if s then !isH10Tri a b c else isH10Tri a b c

/-- Good-node predicate evaluated on a 3-subset `p : Pick 3 6`. -/
def isGoodNode (s : Bool) (p : Pick 3 6) : Bool :=
  isGoodTri s (enumPick p 0) (enumPick p 1) (enumPick p 2)

/-- Optimal rational balancing scale for good triples. -/
def sGood : ℚ := 979 / 1000
/-- Rational balanced Gram norm bound for good triples (`1861/1000`). -/
def gGood : ℚ := 1861 / 1000
/-- Optimal rational balancing scale for bad triples. -/
def sBad : ℚ := 1283 / 500
/-- Rational balanced Gram norm bound for bad triples (`1863/500`). -/
def gBad : ℚ := 1863 / 500

/-- Balanced dual-frame triple scaling primal/dual norms by `sVal`. -/
def balTriple (sVal : ℚ) (p q r : V D) : Twins D where
  x := ![p, q, r]
  y := ![fun i => UPB444.det3 (basis i) q r / UPB444.det3 p q r,
         fun i => UPB444.det3 p (basis i) r / UPB444.det3 p q r,
         fun i => UPB444.det3 p q (basis i) / UPB444.det3 p q r]
  w := fun i => sVal * (∑ j, (![p, q, r] i j) ^ 2)⁻¹

/-- Balancing scale selected for triple `(a, b, c)` on side `s`. -/
def slotScale (s : Bool) (a b c : J6) : ℚ :=
  if isGoodTri s a b c then sGood else sBad

/-- Balanced spectral bound selected for triple `(a, b, c)` on side `s`. -/
def slotGamma (s : Bool) (a b c : J6) : ℚ :=
  if isGoodTri s a b c then gGood else gBad

theorem tables_ico_false : ∀ (i j k : J6), i < j → j < k →
    let T := balTriple (slotScale false i j k) (u6 i) (u6 j) (u6 k)
    let γ := slotGamma false i j k
    Dual T ∧ checked3 (γ • BoundGame.diag - gram T.w T.x) ∧
      checked3 (γ • BoundGame.diag - gram (fun r => (T.w r)⁻¹) T.y) := by
  unfold Dual checked3
  decide +kernel

theorem tables_ico_true : ∀ (i j k : J6), i < j → j < k →
    let T := balTriple (slotScale true i j k) (v6 i) (v6 j) (v6 k)
    let γ := slotGamma true i j k
    Dual T ∧ checked3 (γ • BoundGame.diag - gram T.w T.x) ∧
      checked3 (γ • BoundGame.diag - gram (fun r => (T.w r)⁻¹) T.y) := by
  unfold Dual checked3
  decide +kernel

theorem tables_ico (s : Bool) (i j k : J6) (hij : i < j) (hjk : j < k) :
    let T := balTriple (slotScale s i j k) (fam6 s i) (fam6 s j) (fam6 s k)
    let γ := slotGamma s i j k
    Bounded T (γ : ℝ) (γ : ℝ) := by
  cases s
  · have h := tables_ico_false i j k hij hjk
    exact ⟨h.1, checked3_le h.2.1, checked3_le h.2.2⟩
  · have h := tables_ico_true i j k hij hjk
    exact ⟨h.1, checked3_le h.2.1, checked3_le h.2.2⟩

/-! ### Section 3: Depth-`d` Trees and the Icosahedral Conservation Law -/

/-- Depth-`d` adaptive selection tree over 3-subsets of `Fin 6`. -/
def Tree6 : ℕ → Type
  | 0 => PUnit
  | d + 1 => Node 3 6 (Tree6 d)

/-- Depth-`d` answer tuple over `D = Fin 3`. -/
def Ans6 : ℕ → Type
  | 0 => PUnit
  | d + 1 => D × Ans6 d

/-- Depth-`d` output word over `J6 = Fin 6`. -/
def Word6 : ℕ → Type
  | 0 => PUnit
  | d + 1 => J6 × Word6 d

instance instFintypeTree6 : ∀ d, Fintype (Tree6 d)
  | 0 => inferInstanceAs (Fintype PUnit)
  | d + 1 => let _ := instFintypeTree6 d; inferInstanceAs (Fintype (Node 3 6 (Tree6 d)))

instance instFintypeAns6 : ∀ d, Fintype (Ans6 d)
  | 0 => inferInstanceAs (Fintype PUnit)
  | d + 1 => let _ := instFintypeAns6 d; inferInstanceAs (Fintype (D × Ans6 d))

instance instFintypeWord6 : ∀ d, Fintype (Word6 d)
  | 0 => inferInstanceAs (Fintype PUnit)
  | d + 1 => let _ := instFintypeWord6 d; inferInstanceAs (Fintype (J6 × Word6 d))

instance instDecidableEqWord6 : ∀ d, DecidableEq (Word6 d)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | d + 1 => let _ := instDecidableEqWord6 d; inferInstanceAs (DecidableEq (J6 × Word6 d))

/-- Evaluates a depth-`d` selection tree `Tree6 d` on an answer in `Ans6 d`. -/
def evalTree : ∀ {d}, Tree6 d → Ans6 d → Word6 d
  | 0, _, _ => PUnit.unit
  | _ + 1, (p, ch), (a, rest) => (enumPick p a, evalTree (ch a) rest)

/-- Minimum of a function on `D = Fin 3`. -/
def min3 (f : D → ℕ) : ℕ := min (f 0) (min (f 1) (f 2))

theorem min3_le (f : D → ℕ) (a : D) : min3 f ≤ f a := by
  fin_cases a
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

theorem le_min3 {m : ℕ} {f : D → ℕ} (h : ∀ a, m ≤ f a) : m ≤ min3 f :=
  le_min (h 0) (le_min (h 1) (h 2))

/-- Binary good-node indicator (`1` if `isGoodNode s p`, else `0`). -/
def gBit (s : Bool) (p : Pick 3 6) : ℕ := if isGoodNode s p then 1 else 0

/-- Minimum number of good nodes along any root-to-leaf path of a `Tree6 d`. -/
def minGood (s : Bool) : ∀ {d}, Tree6 d → ℕ
  | 0, _ => 0
  | _ + 1, (p, ch) => gBit s p + min3 (fun a => minGood s (ch a))

theorem minGood_le_depth (s : Bool) : ∀ {d} (q : Tree6 d), minGood s q ≤ d
  | 0, _ => le_rfl
  | d + 1, (p, ch) => by
    have h1 : gBit s p ≤ 1 := by unfold gBit; split <;> omega
    have h2 : min3 (fun a => minGood s (ch a)) ≤ d :=
      (min3_le _ 0).trans (minGood_le_depth s (ch 0))
    simp only [minGood]
    omega

/-- Combinatorial core on `Fin 6`: every 4-subset contains both an `H₁₀` triple and a
    complement (`!H₁₀`) triple. -/
theorem four_subset_good_tri :
    ∀ (s : Bool) (X : Finset J6), 4 ≤ X.card →
      ∃ a b c : J6, a < b ∧ b < c ∧ a ∈ X ∧ b ∈ X ∧ c ∈ X ∧ isGoodTri s a b c = true := by
  decide +kernel

theorem pick_of_subset (X : Finset J6) (hx : 3 ≤ X.card) :
    ∃ p : Pick 3 6, ∀ a, enumPick p a ∈ X := by
  obtain ⟨s, hs, he⟩ := exists_subset_card_eq hx
  exact ⟨⟨s, mem_powersetCard.mpr ⟨subset_univ _, he⟩⟩, fun a => hs (orderEmbOfFin_mem s _ a)⟩

theorem pick_good_of_four (s : Bool) (X : Finset J6) (hx : 4 ≤ X.card) :
    ∃ p : Pick 3 6, isGoodNode s p = true ∧ ∀ a, enumPick p a ∈ X := by
  obtain ⟨a, b, c, hab, hbc, ha, hb, hc, hg⟩ := four_subset_good_tri s X hx
  have hcard : ({a, b, c} : Finset J6).card = 3 := by
    have h1 : a ≠ b := hab.ne
    have h2 : a ≠ c := (hab.trans hbc).ne
    have h3 : b ≠ c := hbc.ne
    simp [Finset.card_insert_of_notMem, h1, h2, h3]
  let p : Pick 3 6 := ⟨{a, b, c}, mem_powersetCard.mpr ⟨subset_univ _, hcard⟩⟩
  have hmem : ∀ i : D, enumPick p i ∈ X := by
    intro i
    have hm := orderEmbOfFin_mem p.val (mem_powersetCard.mp p.property).2 i
    simp only [p, mem_insert, mem_singleton] at hm
    unfold enumPick
    rcases hm with h | h | h <;> rw [h] <;> assumption
  have h01 : enumPick p 0 < enumPick p 1 := (enumPick p).strictMono (by decide)
  have h12 : enumPick p 1 < enumPick p 2 := (enumPick p).strictMono (by decide)
  have hm0 : enumPick p 0 ∈ ({a, b, c} : Finset J6) := orderEmbOfFin_mem p.val _ 0
  have hm1 : enumPick p 1 ∈ ({a, b, c} : Finset J6) := orderEmbOfFin_mem p.val _ 1
  have hm2 : enumPick p 2 ∈ ({a, b, c} : Finset J6) := orderEmbOfFin_mem p.val _ 2
  have heq : enumPick p 0 = a ∧ enumPick p 1 = b ∧ enumPick p 2 = c := by
    simp only [mem_insert, mem_singleton] at hm0 hm1 hm2
    simp only [Fin.ext_iff, Fin.lt_def] at hab hbc h01 h12 hm0 hm1 hm2 ⊢
    omega
  refine ⟨p, ?_, hmem⟩
  unfold isGoodNode
  rw [heq.1, heq.2.1, heq.2.2]
  exact hg

/-- **The Icosahedral Conservation Law (all depths `d` and all `k ≤ d`):**
    On EVERY 2-coloring of `[6]^d`, for every `0 ≤ k ≤ d`, either Alice has a monochromatic
    depth-`d` tree with `minGood ≥ k` or Bob has a monochromatic depth-`d` tree with
    `minGood ≥ d - k`. -/
theorem conservation_law :
    ∀ (d k : ℕ), k ≤ d → ∀ (c : Word6 d → Prop),
      (∃ q : Tree6 d, k ≤ minGood false q ∧ ∀ a, c (evalTree q a)) ∨
      (∃ q : Tree6 d, d - k ≤ minGood true q ∧ ∀ a, ¬ c (evalTree q a)) := by
  intro d
  induction d with
  | zero =>
    intro k hk c
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    by_cases h : c PUnit.unit
    · exact .inl ⟨PUnit.unit, le_rfl, fun _ => h⟩
    · exact .inr ⟨PUnit.unit, le_rfl, fun _ => h⟩
  | succ d ih =>
    intro k hk c
    classical
    cases k with
    | zero =>
      let A0 (j : J6) : Prop := ∃ q : Tree6 d, ∀ a, c (j, evalTree q a)
      let X := (univ : Finset J6).filter A0
      by_cases hX : 3 ≤ X.card
      · obtain ⟨p, hp⟩ := pick_of_subset X hX
        have hch : ∀ i : D, A0 (enumPick p i) := fun i => (mem_filter.mp (hp i)).2
        choose ch hch using hch
        exact .inl ⟨(p, ch), Nat.zero_le _, fun ⟨i, rest⟩ => hch i rest⟩
      · have hXc : 4 ≤ Xᶜ.card := by
          have := card_compl X
          simp only [Fintype.card_fin] at this
          omega
        obtain ⟨p, hgp, hp⟩ := pick_good_of_four true Xᶜ hXc
        have hch : ∀ i : D,
            ∃ q : Tree6 d, d ≤ minGood true q ∧ ∀ a, ¬ c (enumPick p i, evalTree q a) := by
          intro i
          have hnotA : ¬ A0 (enumPick p i) := by
            have hm := mem_compl.mp (hp i)
            intro ha; exact hm (mem_filter.mpr ⟨mem_univ _, ha⟩)
          rcases ih 0 (Nat.zero_le d) (fun w => c (enumPick p i, w)) with ⟨q, _, hq⟩ | ⟨q, hq1, hq2⟩
          · exact (hnotA ⟨q, hq⟩).elim
          · exact ⟨q, by simpa using hq1, hq2⟩
        choose ch hch using hch
        refine .inr ⟨(p, ch), ?_, fun ⟨i, rest⟩ => (hch i).2 rest⟩
        simp only [minGood, gBit, hgp, ↓reduceIte, Nat.sub_zero]
        have hm := le_min3 fun i => (hch i).1
        omega
    | succ k' =>
      have hk' : k' ≤ d := Nat.le_of_succ_le_succ hk
      let Yhi (j : J6) : Prop :=
        ∃ q : Tree6 d, d - k' ≤ minGood true q ∧ ∀ a, ¬ c (j, evalTree q a)
      let Y := (univ : Finset J6).filter Yhi
      by_cases hY : 3 ≤ Y.card
      · obtain ⟨p, hp⟩ := pick_of_subset Y hY
        have hch : ∀ i : D, Yhi (enumPick p i) := fun i => (mem_filter.mp (hp i)).2
        choose ch hch using hch
        refine .inr ⟨(p, ch), ?_, fun ⟨i, rest⟩ => (hch i).2 rest⟩
        simp only [minGood, Nat.succ_sub_succ_eq_sub]
        have hm := le_min3 fun i => (hch i).1
        omega
      · have hYc : 4 ≤ Yᶜ.card := by
          have := card_compl Y
          simp only [Fintype.card_fin] at this
          omega
        obtain ⟨p, hgp, hp⟩ := pick_good_of_four false Yᶜ hYc
        have hch : ∀ i : D,
            ∃ q : Tree6 d, k' ≤ minGood false q ∧ ∀ a, c (enumPick p i, evalTree q a) := by
          intro i
          have hnotY : ¬ Yhi (enumPick p i) := by
            have hm := mem_compl.mp (hp i)
            intro hy; exact hm (mem_filter.mpr ⟨mem_univ _, hy⟩)
          rcases ih k' hk' (fun w => c (enumPick p i, w)) with ⟨q, hq1, hq2⟩ | ⟨q, hq1, hq2⟩
          · exact ⟨q, hq1, hq2⟩
          · exact (hnotY ⟨q, hq1, hq2⟩).elim
        choose ch hch using hch
        refine .inl ⟨(p, ch), ?_, fun ⟨i, rest⟩ => (hch i).2 rest⟩
        simp only [minGood, gBit, hgp, ↓reduceIte]
        have hm := le_min3 fun i => (hch i).1
        omega

/-! ### Section 4: Depth-4 Tree Bounds & Rational Polarization Tiers -/

/-- Real polarization bound `gGood^k * gBad^(d - k)` at depth `d` and tier `k`. -/
def tierCap (d k : ℕ) : ℝ := (gGood : ℝ) ^ k * (gBad : ℝ) ^ (d - k)

/-- Rational depth-4 polarization bound `gGood^g * gBad^(4 - g)` for tier `g`. -/
def tierM (g : ℕ) : ℚ := gGood ^ g * gBad ^ (4 - g)

/-- Rational per-block polarization gain for a tier-`g` depth-4 tree. -/
def tierGain (g : ℕ) : ℚ :=
  if g = 0 then 1 / 50
  else if g = 1 then 1 / 25
  else if g = 2 then 4 / 51
  else if g = 3 then 1 / 7
  else 1 / 4

theorem tierCap_nonneg (d k : ℕ) : 0 ≤ tierCap d k := by
  unfold tierCap
  have hg : (0 : ℝ) ≤ (gGood : ℝ) := by norm_num [gGood]
  have hb : (0 : ℝ) ≤ (gBad : ℝ) := by norm_num [gBad]
  positivity

theorem tierCap_anti {d k1 k2 : ℕ} (h12 : k1 ≤ k2) (h2d : k2 ≤ d) :
    tierCap d k2 ≤ tierCap d k1 := by
  unfold tierCap
  have hg0 : (0 : ℝ) < (gGood : ℝ) := by norm_num [gGood]
  have hb0 : (0 : ℝ) < (gBad : ℝ) := by norm_num [gBad]
  have hgb : (gGood : ℝ) ≤ (gBad : ℝ) := by norm_num [gGood, gBad]
  have he1 : k2 = k1 + (k2 - k1) := by omega
  have he2 : d - k1 = (k2 - k1) + (d - k2) := by omega
  have hlhs : (gGood : ℝ) ^ k2 * (gBad : ℝ) ^ (d - k2) =
      (gGood : ℝ) ^ k1 * (gGood : ℝ) ^ (k2 - k1) * (gBad : ℝ) ^ (d - k2) := by
    rw [← pow_add, ← he1]
  have hrhs : (gGood : ℝ) ^ k1 * (gBad : ℝ) ^ (d - k1) =
      (gGood : ℝ) ^ k1 * (gBad : ℝ) ^ (k2 - k1) * (gBad : ℝ) ^ (d - k2) := by
    rw [mul_assoc, ← pow_add, ← he2]
  rw [hlhs, hrhs]
  have hpow : (gGood : ℝ) ^ (k2 - k1) ≤ (gBad : ℝ) ^ (k2 - k1) :=
    pow_le_pow_left₀ hg0.le hgb _
  have h1 : (0 : ℝ) ≤ (gGood : ℝ) ^ k1 := pow_nonneg hg0.le _
  have h2 : (0 : ℝ) ≤ (gBad : ℝ) ^ (d - k2) := pow_nonneg hb0.le _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow h1) h2

theorem tierCap_mul {d c m : ℕ} (hc : c ≤ 1) (hm : m ≤ d) :
    tierCap 1 c * tierCap d m = tierCap (d + 1) (c + m) := by
  unfold tierCap
  have he : (1 - c) + (d - m) = (d + 1) - (c + m) := by omega
  rw [← he, pow_add, pow_add]
  ring

theorem tierM_cast (g : ℕ) : ((tierM g : ℚ) : ℝ) = tierCap 4 g := by
  simp [tierM, tierCap]

theorem tierM_pos (g : ℕ) : (0 : ℚ) < tierM g := by
  unfold tierM
  have hg : (0 : ℚ) < gGood := by norm_num [gGood]
  have hb : (0 : ℚ) < gBad := by norm_num [gBad]
  positivity

theorem tierGain_pos (g : ℕ) : (0 : ℚ) < tierGain g := by
  unfold tierGain
  split_ifs <;> norm_num

theorem tierGain_lt_one (g : ℕ) : tierGain g < 1 := by
  unfold tierGain
  split_ifs <;> norm_num

theorem tierGain_mono {g1 g2 : ℕ} (h : g1 ≤ g2) : tierGain g1 ≤ tierGain g2 := by
  unfold tierGain
  split_ifs <;> first | (norm_num; done) | omega

theorem tier_cap_bound (g : ℕ) (hg : g ≤ 4) :
    (tierM g) ^ 2 + 1 ≤ (4 * (tierGain g)⁻¹ - 2) * tierM g := by
  interval_cases g <;> norm_num [tierM, tierGain, gGood, gBad]

theorem tier2_bound_13 : (tierM 2) ^ 2 + 1 ≤ (4 * (13 : ℚ) - 2) * tierM 2 := by
  norm_num [tierM, gGood, gBad]

/-! Connecting `Tree6 4` to `Quad D`, `Block = Cell → D`, and `Twins Block`. -/

/-- Converts a `Quad D` answer into an `Ans6 4` tuple. -/
def toAns6 (r : Quad D) : Ans6 4 := (r.1, r.2.1, r.2.2.1, r.2.2.2, PUnit.unit)

/-- Converts an `Ans6 4` tuple into a `Quad D` answer. -/
def fromAns6 (a : Ans6 4) : Quad D := (a.1, a.2.1, a.2.2.1, a.2.2.2.1)

/-- Equivalence between `Ans6 4` and `Quad D`. -/
def ans6Equiv : Ans6 4 ≃ Quad D where
  toFun := fromAns6
  invFun := toAns6
  left_inv := by rintro ⟨a, b, c, d, ⟨⟩⟩; rfl
  right_inv := by rintro ⟨a, b, c, d⟩; rfl

/-- Converts a `Word6 4` tuple into a `Quad J6` word. -/
def fromWord6 (w : Word6 4) : Quad J6 := (w.1, w.2.1, w.2.2.1, w.2.2.2.1)

/-- Converts a `Quad J6` word into a `Word6 4` tuple. -/
def toWord6 (w : Quad J6) : Word6 4 := (w.1, w.2.1, w.2.2.1, w.2.2.2, PUnit.unit)

theorem fromWord6_injective : Function.Injective fromWord6 := by
  rintro ⟨a1, b1, c1, d1, ⟨⟩⟩ ⟨a2, b2, c2, d2, ⟨⟩⟩ h
  simp only [fromWord6, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩
  rfl

/-- Evaluates a depth-4 icosahedral tree `q` on a `Quad D` answer. -/
def word6 (q : Tree6 4) (r : Quad D) : Quad J6 :=
  fromWord6 (evalTree q (toAns6 r))

/-- Single-coordinate predicate pinning `x` or `y` to `f j` for `j : J6`. -/
def tag6 (b : Bool) (f : J6 → V D) (j : J6) (x y : V D) : Prop :=
  (if b then y else x) = f j

/-- Four-cell product predicate for a 4-copy icosahedral block word. -/
def grid6 (b : Cell → Bool) (f : J6 → V D) : Quad J6 → V (Quad D) → V (Quad D) → Prop :=
  glue (tag6 (b (false, false)) f)
    (glue (tag6 (b (false, true)) f)
      (glue (tag6 (b (true, false)) f) (tag6 (b (true, true)) f)))

theorem grid6_plane {b : Cell → Bool} {f : J6 → V D} {w : Quad J6} {x y : V (Quad D)}
    (h : grid6 b f w x y) (a d : ℚ) :
    plane b f (unpack w) (a • (x ∘ coords D) + d • (y ∘ coords D)) := by
  obtain ⟨x₀, y₀, _, _, h₀, ⟨x₁, y₁, _, _, h₁,
    ⟨x₂, y₂, x₃, y₃, h₂, h₃, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩ := h
  let v : Pair Cell D := fun s => if s then unpack (y₀, y₁, y₂, y₃) else unpack (x₀, x₁, x₂, x₃)
  refine ⟨v, a, d, ?_, ?_⟩
  · rintro ⟨s, t⟩
    cases s <;> cases t
    · simpa [v, unpack, tag6, ite_apply] using h₀
    · simpa [v, unpack, tag6, ite_apply] using h₁
    · simpa [v, unpack, tag6, ite_apply] using h₂
    · simpa [v, unpack, tag6, ite_apply] using h₃
  · simp only [v, Bool.false_eq_true, ↓reduceIte, ten_four]

/-- Balanced dual-frame data for a single 3-of-6 tree node. -/
def icoNodeData (s b : Bool) (p : Pick 3 6) : Twins D :=
  let a0 := enumPick p 0
  let a1 := enumPick p 1
  let a2 := enumPick p 2
  let T := balTriple (slotScale s a0 a1 a2) (fam6 s a0) (fam6 s a1) (fam6 s a2)
  if b then ⟨T.y, T.x, fun i => (T.w i)⁻¹⟩ else T

theorem icoNode_bound (s b : Bool) (p : Pick 3 6) :
    Bounded (icoNodeData s b p) (tierCap 1 (gBit s p)) (tierCap 1 (gBit s p)) ∧
      ∀ r, tag6 b (fam6 s) (enumPick p r) ((icoNodeData s b p).x r) ((icoNodeData s b p).y r) := by
  have h01 : enumPick p 0 < enumPick p 1 := (enumPick p).strictMono (by decide)
  have h12 : enumPick p 1 < enumPick p 2 := (enumPick p).strictMono (by decide)
  have hb := tables_ico s (enumPick p 0) (enumPick p 1) (enumPick p 2) h01 h12
  dsimp only at hb
  have hγ : (slotGamma s (enumPick p 0) (enumPick p 1) (enumPick p 2) : ℝ) =
      tierCap 1 (gBit s p) := by
    unfold slotGamma gBit isGoodNode tierCap
    cases isGoodTri s (enumPick p 0) (enumPick p 1) (enumPick p 2) <;> simp
  rw [hγ] at hb
  constructor
  · cases b
    · exact hb
    · exact swap_bounded hb
  · intro r; cases b <;> fin_cases r <;> rfl

/-- Hierarchical 4-level dual-frame data for a depth-4 `Tree6 4`. -/
def icoTreeData (s : Bool) (b : Cell → Bool) (q : Tree6 4) : Twins (Quad D) :=
  branch (icoNodeData s (b (false, false)) q.1) fun i =>
    branch (icoNodeData s (b (false, true)) (q.2 i).1) fun j =>
      branch (icoNodeData s (b (true, false)) ((q.2 i).2 j).1) fun k =>
        icoNodeData s (b (true, true)) (((q.2 i).2 j).2 k).1

theorem icoTree_bound (s : Bool) (b : Cell → Bool) (q : Tree6 4) :
    Bounded (icoTreeData s b q) (tierCap 4 (minGood s q)) (tierCap 4 (minGood s q)) ∧
      ∀ r, grid6 b (fam6 s) (word6 q r) ((icoTreeData s b q).x r) ((icoTreeData s b q).y r) := by
  let p0 := q.1
  let c0 := gBit s p0
  let m1 := min3 (fun i => minGood s (q.2 i))
  have hm1_le : m1 ≤ 3 := (min3_le _ 0).trans (minGood_le_depth s (q.2 0))
  have hc0_le : c0 ≤ 1 := by unfold c0 gBit; split <;> omega
  have hsub1 : ∀ i : D,
      Bounded (branch (icoNodeData s (b (false, true)) (q.2 i).1) fun j =>
        branch (icoNodeData s (b (true, false)) ((q.2 i).2 j).1) fun k =>
          icoNodeData s (b (true, true)) (((q.2 i).2 j).2 k).1)
        (tierCap 3 m1) (tierCap 3 m1) ∧
      ∀ r : D × D × D,
        glue (tag6 (b (false, true)) (fam6 s))
          (glue (tag6 (b (true, false)) (fam6 s)) (tag6 (b (true, true)) (fam6 s)))
          (fromWord6 (evalTree q (toAns6 (i, r)))).2
          ((branch (icoNodeData s (b (false, true)) (q.2 i).1) fun j =>
            branch (icoNodeData s (b (true, false)) ((q.2 i).2 j).1) fun k =>
              icoNodeData s (b (true, true)) (((q.2 i).2 j).2 k).1).x r)
          ((branch (icoNodeData s (b (false, true)) (q.2 i).1) fun j =>
            branch (icoNodeData s (b (true, false)) ((q.2 i).2 j).1) fun k =>
              icoNodeData s (b (true, true)) (((q.2 i).2 j).2 k).1).y r) := by
    intro i
    let q1 := q.2 i
    let c1 := gBit s q1.1
    let m2 := min3 (fun j => minGood s (q1.2 j))
    have hm2_le : m2 ≤ 2 := (min3_le _ 0).trans (minGood_le_depth s (q1.2 0))
    have hc1_le : c1 ≤ 1 := by unfold c1 gBit; split <;> omega
    have hsub2 : ∀ j : D,
        Bounded (branch (icoNodeData s (b (true, false)) (q1.2 j).1) fun k =>
          icoNodeData s (b (true, true)) ((q1.2 j).2 k).1)
          (tierCap 2 m2) (tierCap 2 m2) ∧
        ∀ r : D × D,
          glue (tag6 (b (true, false)) (fam6 s)) (tag6 (b (true, true)) (fam6 s))
            (enumPick (q1.2 j).1 r.1, enumPick ((q1.2 j).2 r.1).1 r.2)
            ((branch (icoNodeData s (b (true, false)) (q1.2 j).1) fun k =>
              icoNodeData s (b (true, true)) ((q1.2 j).2 k).1).x r)
            ((branch (icoNodeData s (b (true, false)) (q1.2 j).1) fun k =>
              icoNodeData s (b (true, true)) ((q1.2 j).2 k).1).y r) := by
      intro j
      let q2 := q1.2 j
      let c2 := gBit s q2.1
      let m3 := min3 (fun k => minGood s (q2.2 k))
      have hm3_le : m3 ≤ 1 := (min3_le _ 0).trans (minGood_le_depth s (q2.2 0))
      have hc2_le : c2 ≤ 1 := by unfold c2 gBit; split <;> omega
      have hsub3 : ∀ k : D,
          Bounded (icoNodeData s (b (true, true)) (q2.2 k).1)
            (tierCap 1 m3) (tierCap 1 m3) ∧
          ∀ l, tag6 (b (true, true)) (fam6 s) (enumPick (q2.2 k).1 l)
            ((icoNodeData s (b (true, true)) (q2.2 k).1).x l)
            ((icoNodeData s (b (true, true)) (q2.2 k).1).y l) := by
        intro k
        have hk := icoNode_bound s (b (true, true)) (q2.2 k).1
        have hmg : minGood s (q2.2 k) = gBit s (q2.2 k).1 := by
          change gBit s (q2.2 k).1 + min3 (fun _ => 0) = gBit s (q2.2 k).1
          simp [min3]
        have hle : m3 ≤ gBit s (q2.2 k).1 := by rw [← hmg]; exact min3_le _ k
        have hgb : gBit s (q2.2 k).1 ≤ 1 := by unfold gBit; split <;> omega
        exact ⟨hk.1.mono (tierCap_anti hle hgb) (tierCap_anti hle hgb), hk.2⟩
      have h2 := join_bound (tierCap_nonneg 1 m3) (tierCap_nonneg 1 m3)
        (icoNode_bound s (b (true, false)) q2.1) hsub3
      have hmul2 : tierCap 1 c2 * tierCap 1 m3 = tierCap 2 (minGood s q2) := by
        have hq2 : minGood s q2 = c2 + m3 := by rcases q2 with ⟨_, _⟩; rfl
        rw [hq2]
        exact tierCap_mul hc2_le hm3_le
      rw [hmul2] at h2
      have hle2 : m2 ≤ minGood s q2 := min3_le _ j
      have hbd2 : minGood s q2 ≤ 2 := minGood_le_depth s q2
      exact ⟨h2.1.mono (tierCap_anti hle2 hbd2) (tierCap_anti hle2 hbd2), h2.2⟩
    have h1 := join_bound (tierCap_nonneg 2 m2) (tierCap_nonneg 2 m2)
      (icoNode_bound s (b (false, true)) q1.1) hsub2
    have hmul1 : tierCap 1 c1 * tierCap 2 m2 = tierCap 3 (minGood s q1) := by
      have hq1 : minGood s q1 = c1 + m2 := by rcases q1 with ⟨_, _⟩; rfl
      rw [hq1]
      exact tierCap_mul hc1_le hm2_le
    rw [hmul1] at h1
    have hle1 : m1 ≤ minGood s q1 := min3_le _ i
    have hbd1 : minGood s q1 ≤ 3 := minGood_le_depth s q1
    exact ⟨h1.1.mono (tierCap_anti hle1 hbd1) (tierCap_anti hle1 hbd1), h1.2⟩
  have h0 := join_bound (tierCap_nonneg 3 m1) (tierCap_nonneg 3 m1)
    (icoNode_bound s (b (false, false)) p0) hsub1
  have hmul0 : tierCap 1 c0 * tierCap 3 m1 = tierCap 4 (minGood s q) := by
    have hq0 : minGood s q = c0 + m1 := by rcases q with ⟨_, _⟩; rfl
    rw [hq0]
    exact tierCap_mul hc0_le hm1_le
  rw [hmul0] at h0
  exact h0

/-- Relabeled dual-frame data on `Block` for side `s` and icosahedral tree `q`. -/
def icoDataAt (s : Bool) (q : Tree6 4) : Twins Block :=
  relabel (coords D) (icoTreeData s (bit s) q)

theorem icoData_bound (s : Bool) (q : Tree6 4) :
    Bounded (icoDataAt s q) ((tierM (minGood s q) : ℚ) : ℝ) ((tierM (minGood s q) : ℚ) : ℝ) := by
  rw [tierM_cast]
  exact relabel_bounded _ (icoTree_bound s (bit s) q).1

theorem icoData_bound_of_ge {s : Bool} {q : Tree6 4} {g : ℕ} (hg : g ≤ minGood s q) :
    Bounded (icoDataAt s q) ((tierM g : ℚ) : ℝ) ((tierM g : ℚ) : ℝ) := by
  have hb := icoData_bound s q
  rw [tierM_cast] at hb ⊢
  have hle := tierCap_anti hg (minGood_le_depth s q)
  exact hb.mono hle hle

/-- Allowed local measurement subspace `plane (bit s) (fam6 s) (unpack w)`. -/
def icoFaces (s : Bool) (w : Quad J6) := plane (bit s) (fam6 s) (unpack w)

theorem icoData_plane (s : Bool) (q : Tree6 4) (r : Quad D) (a b : ℚ) :
    icoFaces s (word6 q r) (a • (icoDataAt s q).x (unpack r) + b • (icoDataAt s q).y (unpack r)) :=
  grid6_plane ((icoTree_bound s (bit s) q).2 r) a b

/-! ### Section 5: Theorem 2 — 100-Copy Symmetric Selection Game (`n = 25, L = 13`) -/

section Game100

/-- Subtype of depth-4 trees with at least 2 good nodes on every path. -/
abbrev GoodTree (s : Bool) := { q : Tree6 4 // 2 ≤ minGood s q }
/-- Alice's question type for the 100-copy selection game (13 of 25 blocks). -/
abbrev QA100 := Node 13 25 (GoodTree false)
/-- Bob's question type for the 100-copy selection game (13 of 25 blocks). -/
abbrev QB100 := Node 13 25 (GoodTree true)
/-- Answer type `Fin 13 × Quad D` for the 100-copy selection game. -/
abbrev Answer100 := Fin 13 × Quad D
/-- Collision board `Fin 25 × Quad J6` for the 100-copy selection game. -/
abbrev Board100 := Fin 25 × Quad J6

/-- Maps a 100-copy question and answer to its collision board coordinate. -/
def pos100 (s : Bool) (q : Node 13 25 (GoodTree s)) (a : Answer100) : Board100 :=
  (enumPick q.1 a.1, word6 (q.2 a.1).val a.2)

/-- Binary payoff for the 100-copy selection game. -/
def payoff100 (q : QA100) (r : QB100) (a b : Answer100) : ℝ :=
  if pos100 false q a = pos100 true r b then 0 else 1

/-- Explicit complement-exchanging 4-cycle permutation `π = (1 2 4 3) ∈ S₆` mapping `H₁₀ ↔ !H₁₀`,
    certifying `|QA100| = |QB100|`. -/
def piAut : J6 ≃ J6 where
  toFun := ![0, 2, 4, 1, 3, 5]
  invFun := ![0, 3, 1, 4, 2, 5]
  left_inv := by decide
  right_inv := by decide

/-- Image of a 3-subset of `Fin 6` under the complement-exchanging 4-cycle `piAut`. -/
def mapPick (p : Pick 3 6) : Pick 3 6 :=
  ⟨p.val.map piAut.toEmbedding, by
    rw [mem_powersetCard]
    exact ⟨subset_univ _, by rw [card_map, (mem_powersetCard.mp p.property).2]⟩⟩

/-- Inverse image of a 3-subset of `Fin 6` under `piAut`. -/
def mapPickInv (p : Pick 3 6) : Pick 3 6 :=
  ⟨p.val.map piAut.symm.toEmbedding, by
    rw [mem_powersetCard]
    exact ⟨subset_univ _, by rw [card_map, (mem_powersetCard.mp p.property).2]⟩⟩

/-- Equivalence on 3-subsets of `Fin 6` induced by `piAut`. -/
def pickEquiv : Pick 3 6 ≃ Pick 3 6 where
  toFun := mapPick
  invFun := mapPickInv
  left_inv := by
    intro p; apply Subtype.ext; ext x
    simp [mapPick, mapPickInv]
  right_inv := by
    intro p; apply Subtype.ext; ext x
    simp [mapPick, mapPickInv]

theorem isGoodTri_piAut :
    ∀ a b c a' b' c' : J6, a < b → b < c → a' < b' → b' < c' →
      (∀ y : J6, (y = piAut a ∨ y = piAut b ∨ y = piAut c) ↔ (y = a' ∨ y = b' ∨ y = c')) →
      isGoodTri true a' b' c' = isGoodTri false a b c := by
  decide +kernel

theorem isGoodNode_mapPick (p : Pick 3 6) : isGoodNode true (mapPick p) = isGoodNode false p := by
  unfold isGoodNode
  refine isGoodTri_piAut _ _ _ _ _ _
    ((enumPick p).strictMono (by decide)) ((enumPick p).strictMono (by decide))
    ((enumPick (mapPick p)).strictMono (by decide))
    ((enumPick (mapPick p)).strictMono (by decide)) ?_
  have mem_iff (q : Pick 3 6) (x : J6) :
      x ∈ q.val ↔ x = enumPick q 0 ∨ x = enumPick q 1 ∨ x = enumPick q 2 := by
    have hrange : Set.range (enumPick q) = (q.val : Set J6) := range_orderEmbOfFin _ _
    constructor
    · intro hx
      have : x ∈ Set.range (enumPick q) := by rw [hrange]; exact hx
      obtain ⟨i, rfl⟩ := this
      fin_cases i <;> simp
    · rintro (rfl | rfl | rfl) <;> exact orderEmbOfFin_mem _ _ _
  intro y
  have hy1 : y ∈ (mapPick p).val ↔ y = enumPick (mapPick p) 0 ∨
      y = enumPick (mapPick p) 1 ∨ y = enumPick (mapPick p) 2 := mem_iff (mapPick p) y
  have hy2 : y ∈ (mapPick p).val ↔ y = piAut (enumPick p 0) ∨
      y = piAut (enumPick p 1) ∨ y = piAut (enumPick p 2) := by
    simp only [mapPick, mem_map, Equiv.toEmbedding_apply, mem_iff p]
    constructor
    · rintro ⟨x, rfl | rfl | rfl, rfl⟩ <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨enumPick p 0, .inl rfl, rfl⟩
      · exact ⟨enumPick p 1, .inr (.inl rfl), rfl⟩
      · exact ⟨enumPick p 2, .inr (.inr rfl), rfl⟩
  exact hy2.symm.trans hy1

/-- Action of `piAut` on depth-`d` trees swapping Alice and Bob good tiers. -/
def mapTree : ∀ {d}, Tree6 d → Tree6 d
  | 0, _ => PUnit.unit
  | _ + 1, (p, ch) => (mapPick p, fun a => mapTree (ch a))

/-- Inverse action of `piAut` on depth-`d` trees. -/
def mapTreeInv : ∀ {d}, Tree6 d → Tree6 d
  | 0, _ => PUnit.unit
  | _ + 1, (p, ch) => (mapPickInv p, fun a => mapTreeInv (ch a))

theorem mapTree_left : ∀ {d} (q : Tree6 d), mapTreeInv (mapTree q) = q
  | 0, PUnit.unit => rfl
  | _ + 1, (p, ch) => Prod.ext (pickEquiv.left_inv p) (funext fun a => mapTree_left (ch a))

theorem mapTree_right : ∀ {d} (q : Tree6 d), mapTree (mapTreeInv q) = q
  | 0, PUnit.unit => rfl
  | _ + 1, (p, ch) => Prod.ext (pickEquiv.right_inv p) (funext fun a => mapTree_right (ch a))

theorem minGood_mapTree : ∀ {d} (q : Tree6 d), minGood true (mapTree q) = minGood false q
  | 0, PUnit.unit => rfl
  | _ + 1, (p, ch) => by
    simp only [mapTree, minGood, gBit, isGoodNode_mapPick]
    congr 1
    unfold min3
    simp only [minGood_mapTree]

/-- Bijection between Alice's and Bob's tier-2 good trees. -/
def goodTreeEquiv : GoodTree false ≃ GoodTree true where
  toFun q := ⟨mapTree q.val, by rw [minGood_mapTree]; exact q.property⟩
  invFun q := ⟨mapTreeInv q.val, by
    have h := minGood_mapTree (mapTreeInv q.val)
    rw [mapTree_right] at h
    rw [← h]; exact q.property⟩
  left_inv q := Subtype.ext (mapTree_left q.val)
  right_inv q := Subtype.ext (mapTree_right q.val)

/-- Bijection certifying `|QA100| = |QB100|`. -/
def question100Equiv : QA100 ≃ QB100 :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.piCongrRight fun _ => goodTreeEquiv)

theorem question100_sym_card : Fintype.card QA100 = Fintype.card QB100 :=
  Fintype.card_congr question100Equiv

theorem answer100_count : Fintype.card Answer100 = 1053 := by
  simp only [Answer100, Quad, D, Fintype.card_prod, Fintype.card_fin]

theorem local100_dimension : Fintype.card Local100 = 3 ^ 100 := by
  simp only [Local100, Block, Cell, D, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin, ← pow_mul]

/-- Every 2-coloring of `Fin 25 × Quad J6` has either an Alice `QA100` question all in `c`
    or a Bob `QB100` question all in `¬ c`! -/
theorem monochromatic100 (c : Board100 → Prop) :
    (∃ q : QA100, ∀ a, c (pos100 false q a)) ∨ (∃ r : QB100, ∀ b, ¬ c (pos100 true r b)) := by
  let colA (k : Fin 25) : Prop :=
    ∃ q : GoodTree false, ∀ r : Quad D, c (k, word6 q.val r)
  rcases pick_color (m := 13) (n := 25) (by decide) colA with ⟨s, hs⟩ | ⟨s, hs⟩
  · choose q hq using hs
    exact .inl ⟨(s, q), fun a => hq a.1 a.2⟩
  · have hB : ∀ i : Fin 13,
        ∃ r : GoodTree true, ∀ a : Quad D, ¬ c (enumPick s i, word6 r.val a) := by
      intro i
      rcases conservation_law 4 2 (by decide) (fun w => c (enumPick s i, fromWord6 w)) with
        ⟨q, hq1, hq2⟩ | ⟨r, hr1, hr2⟩
      · exact (hs i ⟨⟨q, hq1⟩, fun a => hq2 (toAns6 a)⟩).elim
      · exact ⟨⟨r, by simpa using hr1⟩, fun a => hr2 (toAns6 a)⟩
    choose r hr using hB
    exact .inr ⟨(s, r), fun b => hr b.1 b.2⟩

theorem has_QA100 : Nonempty QA100 := by
  rcases monochromatic100 (fun _ => True) with ⟨q, _⟩ | ⟨r, hr⟩
  · exact ⟨q⟩
  · exact (hr (0, (0, 0, 0, 0)) trivial).elim

theorem has_QB100 : Nonempty QB100 := ⟨question100Equiv (Classical.choice has_QA100)⟩

theorem collision100 (f : QA100 → Answer100) (g : QB100 → Answer100) :
    ∃ q r, pos100 false q (f q) = pos100 true r (g r) := by
  rcases monochromatic100 (fun z => ∃ r : QB100, z = pos100 true r (g r)) with ⟨q, hq⟩ | ⟨r, hr⟩
  · exact ⟨q, hq (f q)⟩
  · exact (hr (g r) ⟨r, rfl⟩).elim

theorem deterministic100 (f : QA100 → Answer100) (g : QB100 → Answer100) :
    ∑ q, ∑ r, payoff100 q r (f q) (g r) ≤
      (Fintype.card QA100 : ℝ) * (Fintype.card QB100 : ℝ) - 1 := by
  obtain ⟨q, r, h⟩ := collision100 f g
  let v : QA100 → QB100 → ℚ := fun i j =>
    if pos100 false i (f i) = pos100 true j (g j) then 0 else 1
  have hv := classical_bound_rect v (fun i j => by unfold v; split <;> norm_num)
    (i := q) (j := r) (by simp [v, h])
  have e (i j) : payoff100 i j (f i) (g j) = (v i j : ℝ) := by unfold v payoff100; split <;> simp
  simp only [e]
  exact_mod_cast hv

/-- Positive-polarity leaf operator scaled by `1/13` for the 100-copy game. -/
def plus13 (B : Twins Block) (r : Block) : M Block := (1 / 13 : ℚ) • leaf B 1 r
/-- Negative-polarity leaf operator scaled by `1/12` for the 100-copy game. -/
def minus13 (B : Twins Block) (r : Block) : M Block := (1 / 12 : ℚ) • leaf B (-1) r
/-- Per-block telescoping residual operator for the 100-copy game. -/
def residual13 (B : Twins Block) : M Block :=
  (1 / 12 : ℚ) • ((13 : ℚ) • BoundGame.diag - polarized B 1)

theorem residual13_pos {B : Twins Block} (hd : Bounded B ((tierM 2 : ℚ) : ℝ) ((tierM 2 : ℚ) : ℝ)) :
    Positive (residual13 B) :=
  Cone.scale _ (by norm_num) (polarized_ub (tierM_pos 2) tier2_bound_13 hd)

theorem local_sum13 {B : Twins Block} (hd : Dual B) :
    (∑ r, minus13 B r) = BoundGame.diag - residual13 B ∧
    (∑ r, plus13 B r) = (∑ r, minus13 B r) + (1 / 13 : ℚ) • residual13 B := by
  have diff := polarized_diff hd
  simp only [plus13, minus13, ← Finset.smul_sum, leaf_sum, residual13, ← diff]
  constructor <;> funext i j <;>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> ring

theorem complement13_pos {B : Twins Block} (hd : Dual B) :
    Positive (BoundGame.diag - residual13 B) := by
  rw [← (local_sum13 hd).1]
  exact Cone.sum _ _ fun r _ =>
    .scale _ (by norm_num) (leaf_cone r (hd.1 r) (fun _ _ => trivial) (-1))

/-- 25-block residual profile placing `residual13` on chosen blocks and `diag` elsewhere. -/
def rem100 (s : Bool) (q : Node 13 25 (GoodTree s)) : Fin 25 → M Block :=
  Function.extend (enumPick q.1)
    (fun i => residual13 (icoDataAt s (q.2 i).val)) (fun _ => BoundGame.diag)

theorem rem100_in (s : Bool) (q : Node 13 25 (GoodTree s)) (i : Fin 13) :
    rem100 s q (enumPick q.1 i) = residual13 (icoDataAt s (q.2 i).val) :=
  (enumPick q.1).injective.extend_apply _ _ _

theorem rem100_out (s : Bool) (q : Node 13 25 (GoodTree s)) (k : Fin 25)
    (h : k ∉ Set.range (enumPick q.1)) : rem100 s q k = BoundGame.diag :=
  Function.extend_apply' _ _ k h

theorem rem100_pos (s : Bool) (q : Node 13 25 (GoodTree s)) (k : Fin 25) :
    Positive (rem100 s q k) ∧ Positive (BoundGame.diag - rem100 s q k) := by
  by_cases h : k ∈ Set.range (enumPick q.1)
  · obtain ⟨i, rfl⟩ := h
    rw [rem100_in]
    exact ⟨residual13_pos (icoData_bound_of_ge (q.2 i).property),
      complement13_pos (icoData_bound_of_ge (q.2 i).property).1⟩
  · rw [rem100_out s q k h, sub_self]
    exact ⟨Cone.all, .zero⟩

/-- Rational telescoping POVM entries for the 100-copy game. -/
def entries100 (s : Bool) (q : Node 13 25 (GoodTree s)) (a : Answer100) : M Local100 :=
  let B := icoDataAt s (q.2 a.1).val
  report (rem100 s q) (enumPick q.1 a.1) (plus13 B (unpack a.2)) (minus13 B (unpack a.2))

theorem entries100_sum (s : Bool) (q : Node 13 25 (GoodTree s)) :
    ∑ a, entries100 s q a = BoundGame.diag := by
  have reindex (Z : Block → M Block) : ∑ a : Quad D, Z (unpack a) = ∑ r, Z r :=
    Equiv.sum_comp (coords D).symm Z
  refine report_sum (enumPick q.1) (rem100 s q)
    (fun i a => plus13 (icoDataAt s (q.2 i).val) (unpack a))
    (fun i a => minus13 (icoDataAt s (q.2 i).val) (unpack a))
    (rem100_out s q) ?_ ?_
  · intro i; rw [rem100_in, reindex]
    exact (local_sum13 (icoData_bound_of_ge (q.2 i).property).1).1
  · intro i; rw [rem100_in, reindex, reindex]
    simpa only [Nat.cast_ofNat] using (local_sum13 (icoData_bound_of_ge (q.2 i).property).1).2

theorem entries100_cone (s : Bool) (q : Node 13 25 (GoodTree s)) (a : Answer100) :
    Cone (fun z => ∃ x, z = ten x ∧
      icoFaces s (pos100 s q a).2 (x (pos100 s q a).1)) (entries100 s q a) := by
  have h (t : ℚ) : Cone (icoFaces s (word6 (q.2 a.1).val a.2))
      (leaf (icoDataAt s (q.2 a.1).val) t (unpack a.2)) :=
    leaf_cone _ ((icoData_bound_of_ge (q.2 a.1).property).1.1 _)
      (icoData_plane s (q.2 a.1).val a.2) t
  exact report_cone (fun k => (rem100_pos s q k).1) (fun k => (rem100_pos s q k).2)
    (enumPick q.1 a.1) (.scale _ (by norm_num) (h 1)) (.scale _ (by norm_num) (h (-1)))

/-- Alice's complex POVM effects for the 100-copy selection game. -/
def povm100A (q : QA100) (a : Answer100) : Matrix Local100 Local100 ℂ :=
  toComplex (entries100 false q a)

/-- Bob's complex POVM effects for the 100-copy selection game. -/
def povm100B (r : QB100) (b : Answer100) : Matrix Local100 Local100 ℂ :=
  toComplex (entries100 true r b)

theorem povm100A_pos (q : QA100) (a : Answer100) : (povm100A q a).PosSemidef :=
  toComplex_pos (entries100_cone false q a)

theorem povm100B_pos (r : QB100) (b : Answer100) : (povm100B r b).PosSemidef :=
  toComplex_pos (entries100_cone true r b)

theorem povm100A_sum (q : QA100) : ∑ a, povm100A q a = 1 :=
  toComplex_sum (entries100_sum false q)

theorem povm100B_sum (r : QB100) : ∑ b, povm100B r b = 1 :=
  toComplex_sum (entries100_sum true r)

theorem povm100_trace (q : QA100) (r : QB100) (a b : Answer100) :
    (∃ z : ℚ, ((povm100A q a ⊗ₖ povm100B r b) * density (icoPower 25)).trace = ↑z) ∧
    (pos100 false q a = pos100 true r b →
      born (density (icoPower 25)) (povm100A q a) (povm100B r b) = 0) := by
  have h := toComplex_trace (icoPower 25) (entries100_cone false q a) (entries100_cone true r b)
  refine ⟨h.1, fun eq => h.2 ?_⟩
  rintro _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
  rw [eq] at hx
  exact blocked.blocks (pos100 true r b).1 (corners zeros6 (unpack (pos100 true r b).2) _ _ hx hy)

/-- **Theorem 2A (Explicit 100-Copy Symmetric Selection Game POVM & Perfect Play).** -/
theorem formula_perfect_100 :
    (∀ q a, (povm100A q a).PosSemidef) ∧
    (∀ r b, (povm100B r b).PosSemidef) ∧
    (∀ q, ∑ a, povm100A q a = 1) ∧
    (∀ r, ∑ b, povm100B r b = 1) ∧
    (∀ q a i j, ∃ t : ℚ, povm100A q a i j = ↑t) ∧
    (∀ r b i j, ∃ t : ℚ, povm100B r b i j = ↑t) ∧
    (∀ q r a b, 0 ≤ born (density (icoPower 25)) (povm100A q a) (povm100B r b)) ∧
    (∀ q r a b, ∃ z : ℚ,
      ((povm100A q a ⊗ₖ povm100B r b) * density (icoPower 25)).trace = ↑z) ∧
    (∀ q r, ∑ a, ∑ b, born (density (icoPower 25)) (povm100A q a) (povm100B r b) = 1) ∧
    (∀ q r r' a,
      ∑ b, born (density (icoPower 25)) (povm100A q a) (povm100B r b) =
      ∑ b, born (density (icoPower 25)) (povm100A q a) (povm100B r' b)) ∧
    (∀ q q' r b,
      ∑ a, born (density (icoPower 25)) (povm100A q a) (povm100B r b) =
      ∑ a, born (density (icoPower 25)) (povm100A q' a) (povm100B r b)) ∧
    (∀ q r a b, pos100 false q a = pos100 true r b →
      born (density (icoPower 25)) (povm100A q a) (povm100B r b) = 0) ∧
    (∀ q r, ∑ a, ∑ b, payoff100 q r a b *
      born (density (icoPower 25)) (povm100A q a) (povm100B r b) = 1) ∧
    scoreRect payoff100 (fun q r a b =>
      born (density (icoPower 25)) (povm100A q a) (povm100B r b)) = 1 := by
  have : Nonempty QA100 := has_QA100
  have : Nonempty QB100 := has_QB100
  have halive : Alive (icoPower 25) := (alive_ico.blocks Cell).blocks (Fin 25)
  have hc := consequences_rect _ (density_psd halive) (density_trace halive)
    payoff100 (fun q r a b => pos100 false q a = pos100 true r b) (fun _ _ _ _ => rfl)
    povm100A povm100B povm100A_pos povm100B_pos povm100A_sum povm100B_sum povm100_trace
  exact ⟨povm100A_pos, povm100B_pos, povm100A_sum, povm100B_sum,
    fun q a i j => ⟨entries100 false q a i j, rfl⟩,
    fun r b i j => ⟨entries100 true r b i j, rfl⟩, hc⟩

open MeasureTheory in
/-- **Theorem 2 Master Package (`selection_bound_entanglement_100`):**
    100 copies (`25 × 4`) of the fixed, unfiltered, exact rational PT-invariant two-qutrit state
    `sIco` achieve perfect quantum play in a symmetric selection game (`1,053` answers,
    `|QA100| = |QB100|`, local dimension `3^100`), beating all classical and shared-randomness
    strategies, excluding separable states, and obeying the singlet-overlap bound `≤ 1/2`. -/
theorem selection_bound_entanglement_100 :
    Nonempty QA100 ∧ Nonempty QB100 ∧ Nonempty Answer100 ∧
    Fintype.card QA100 = Fintype.card QB100 ∧
    Fintype.card Answer100 = 1053 ∧
    Fintype.card Local100 = 3 ^ 100 ∧
    (density (icoPower 25)).PosSemidef ∧ (density (icoPower 25)).trace = 1 ∧
    ptA (density (icoPower 25)) = density (icoPower 25) ∧
    ptB (density (icoPower 25)) = density (icoPower 25) ∧
    bellRect payoff100 povm100A povm100B (density (icoPower 25)) = 1 ∧
    (∀ R ∈ closure (convexHull ℝ (productStates Local100)),
      bellRect payoff100 povm100A povm100B R ≤
        1 - 1 / ((Fintype.card QA100 : ℝ) * (Fintype.card QB100 : ℝ))) ∧
    density (icoPower 25) ∉ closure (convexHull ℝ (productStates Local100)) ∧
    singlet ∉ closure (filtered (icoPower 25)) ∧
    (∀ R ∈ closure (filtered (icoPower 25)), 0 < R.trace.re →
      (singlet * R).trace.re / R.trace.re ≤ 1 / 2) ∧
    (∀ (f : QA100 → Answer100) (g : QB100 → Answer100),
      ∑ q, ∑ r, payoff100 q r (f q) (g r) ≤
        (Fintype.card QA100 : ℝ) * (Fintype.card QB100 : ℝ) - 1) ∧
    0 < 1 / ((Fintype.card QA100 : ℝ) * (Fintype.card QB100 : ℝ)) ∧
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (p : Ω → QA100 → Answer100 → ℝ) (s : Ω → QB100 → Answer100 → ℝ),
      (∀ z q a, 0 ≤ p z q a) → (∀ z r b, 0 ≤ s z r b) →
      (∀ z q, ∑ a, p z q a = 1) → (∀ z r, ∑ b, s z r b = 1) →
      (∀ q a, Measurable fun z => p z q a) → (∀ r b, Measurable fun z => s z r b) →
      scoreRect payoff100 (fun q r a b => ∫ z, p z q a * s z r b ∂μ) ≤
        1 - 1 / ((Fintype.card QA100 : ℝ) * (Fintype.card QB100 : ℝ)) := by
  have : Nonempty QA100 := has_QA100
  have : Nonempty QB100 := has_QB100
  have halive : Alive (icoPower 25) := (alive_ico.blocks Cell).blocks (Fin 25)
  have hpt : PT (icoPower 25) := (pt_ico.blocks Cell).blocks (Fin 25)
  have hgap : 0 < 1 / ((Fintype.card QA100 : ℝ) * (Fintype.card QB100 : ℝ)) := gapRect_pos
  have bound : ∀ R ∈ closure (convexHull ℝ (productStates Local100)),
      bellRect payoff100 povm100A povm100B R ≤
        1 - 1 / ((Fintype.card QA100 : ℝ) * (Fintype.card QB100 : ℝ)) :=
    fun _ sep => separable_bound_rect deterministic100 povm100A_pos povm100B_pos
      povm100A_sum povm100B_sum sep
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, avg⟩ := formula_perfect_100
  change bellRect payoff100 povm100A povm100B (density (icoPower 25)) = 1 at avg
  have hent : density (icoPower 25) ∉ closure (convexHull ℝ (productStates Local100)) := by
    intro sep; have le := bound _ sep; rw [avg] at le
    exact (sub_lt_self (1 : ℝ) hgap).not_ge le
  exact ⟨has_QA100, has_QB100, inferInstance, question100_sym_card, answer100_count,
    local100_dimension, density_psd halive, density_trace halive, ptA_density hpt, ptB_density hpt,
    avg, bound, hent, no_singlet halive hpt, fun _ hr => success_fidelity halive hpt hr,
    deterministic100, hgap, fun _ _ μ _ p s => shared_bound_rect deterministic100 μ p s⟩

end Game100

end IcoGame

end

end Papers.quantum_game_68
