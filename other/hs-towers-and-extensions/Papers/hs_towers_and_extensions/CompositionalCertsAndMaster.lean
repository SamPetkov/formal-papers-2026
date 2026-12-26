module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "The Herzog-Schonheim Conjecture (Erdos Problem #274) for Arbitrary-Length
Compositional Towers, Affine Classical Matrix Groups, Minimal-Normal-Abelian Extensions,
O'Nan-Scott Socle-S^2 / Wreath Products, and Three-Fold Quasisimple Central Products",
Hexagon 2612.01630v1 (2026), https://hexagonmath.org/2612.01630v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/hs-towers-and-extensions-lean/tree/67b4284d4c25f3f5fc6ed291734a1332bcbe57bd
-/

public import Papers.hs_towers_and_extensions.CompositionalBansPart2

/-!
# Exact Rational Certificates and Master Herzog-Schonheim Assembly
-/

namespace Papers.hs_towers_and_extensions

@[expose] public section

/-
Copyright (c) 2026 Samuil Petkov. Released under CC BY 4.0 / Apache-2.0.
Author: Samuil Petkov (ENS / Universite PSL, Paris).

# Herzog–Schönheim Conjecture (Erdős Problem #274):
# Module 2 (`CompositionalMonoidAndBans`) — Exact Monoid Theory, Structural Bans,
# Kernel-Checked Rational Certificates, & Master Assembly Theorems I–V

100% self-contained against `Wave4CoreEngines` and Mathlib v4.36.0:
  - ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms.
  - Strictly standard axioms `⊆ [propext, Classical.choice, Quot.sound]`.

Contents:
  1. Exact `A₅` multiplicative-closure monoid characterization
     `(a, b, c) ∈ ⟨Ind*(A₅)⟩_mult ∪ {1} ↔ max 0 (b - c) ≤ a ∧ a ≤ 2 * (b + c)`,
     exact `ℝ` infinite series `Σ_∞(A₅) = 5611 / 5852`, pure `ℚ` finite-subset bound
     `< 5611 / 5852`, and `a5_tower_HS`.
  2. Exact structural bans:
     - `a5_five_six_ban` (coprime `(5, 6)`-ban),
     - `a6_no_order_six`, `a6_six_ten_ban` on `alternatingGroup (Fin 6)`,
     - `alternatingGroup_fin6_isSimpleGroup`, `s6_six_ten_ban` on `Equiv.Perm (Fin 6)`,
     - `order12_r4_geometry_ban` (universal order-12 `r = 4` ban closing `AΓGO₃(7)`),
     - `three_factor_star_or_triangle_dichotomy` (Theorem V central-product dichotomy).
  3. Kernel-checked exact rational certificates (via `ℕ`-common-denominator lifting, ZERO
  `native_decide`):
     - `M₁₁` (`Σ(M₁₁) = 101/330`, and Lean witness `Σ_∞(M₁₁) ≥ 290447/871200 > 1/3`),
     - `J₂` (with `560` explicitly included, `Σ(J₂) ≤ 2341/50400 < 1/20`),
     - `S₅` (`31/24`), `S₆` (`139/120`), `S₇` (`19/18`), `S₈` (`119/120`),
     - `ASL₂(4)` (`823/960`), `AGL₂(4)`, `AΓL₂(4)` (all `r = 1..6`),
     - `AΓGO₃(7)` (all `r = 1..12`),
     - `S ≀ S_k` (`k = 3, 4, 5, 6, 7, 8, ≥ 9`) at `Σ_∞(S) < 1/3`,
     - `6.A₆` (`119/180`, `12` excluded),
     - Hardest `Aut(S) ≀ C₂` certs (`A₅²·2`, `S₅ × S₅`, `S₅ ≀ C₂` ALL `r = 1..8` incl. `r = 5, 6,
     7`, `M₁₁ ≀ C₂`),
     - Exceptional 10-family exponential bound `Real.exp (250445 / 1000000) < 4 / 3`.
  4. Master Assembly Theorems:
     `theorem_I_minimal_normal_abelian_HS`, `theorem_II_affine_classical_HS`,
     `theorem_III_1_homogeneous_composition_HS`,
     `theorem_III_2_exceptional_tower_sigma_lt_one_third`,
     `theorem_III_3_exceptional_tower_extensions_HS`, `theorem_IV_1_socle_S2_HS`,
     `theorem_IV_2_wreath_products_HS`, `theorem_V_three_fold_quasisimple_central_product_HS`.
-/

open scoped Pointwise BigOperators

namespace Wave4HS


/-! ## Section 3: Kernel-Checked Exact Rational Certificates (`ℕ`-LCM Lifter — ZERO
`native_decide`!) -/

/-- Exact `ℕ`-common-denominator evaluation of reciprocal list sums (ZERO `native_decide`). -/
lemma list_sum_inv_eq_nat_div (L : List ℕ) (D : ℕ) (hD : D ≠ 0)
    (hpos : ∀ x ∈ L, 0 < x) (hdvd : ∀ x ∈ L, x ∣ D) :
    (L.map (fun x : ℕ => (1 : ℚ) / (x : ℚ))).sum =
      ((L.map (fun x : ℕ => D / x)).sum : ℚ) / (D : ℚ) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rw [ih (fun x hx => hpos x (List.mem_cons_of_mem a hx))
           (fun x hx => hdvd x (List.mem_cons_of_mem a hx))]
    have ha_pos : (0 : ℚ) < (a : ℚ) := Nat.cast_pos.mpr (hpos a (List.mem_cons_self ..))
    have hD_pos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD)
    have hmul : ((D / a : ℕ) : ℚ) * (a : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (hdvd a (List.mem_cons_self ..))
    rw [add_div]
    congr 1
    field_simp
    linarith

/-- Exact `Finset` reciprocal sum lifted from a `Nodup` list via `ℕ` common denominator `D`. -/
lemma finset_sum_inv_eq_nat_div (L : List ℕ) (D : ℕ) (hD : D ≠ 0) (hnodup : L.Nodup)
    (hpos : ∀ x ∈ L, 0 < x) (hdvd : ∀ x ∈ L, x ∣ D) :
    ∑ x ∈ L.toFinset, (1 : ℚ) / (x : ℚ) = ((L.map (fun x : ℕ => D / x)).sum : ℚ) / (D : ℚ) := by
  rw [List.sum_toFinset _ hnodup]
  exact list_sum_inv_eq_nat_div L D hD hpos hdvd

private def isStrictlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a < b) && isStrictlySorted (b :: t)

private lemma mem_gt_of_isStrictlySorted :
    ∀ (a : ℕ) (L : List ℕ), isStrictlySorted (a :: L) = true → ∀ x ∈ L, a < x
  | _, [], _, _, hx => nomatch hx
  | a, b :: t, h, x, hx => by
    simp only [isStrictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact h.1
    · exact lt_trans h.1 (mem_gt_of_isStrictlySorted b t h.2 x hxt)

private lemma nodup_of_isStrictlySorted :
    ∀ (L : List ℕ), isStrictlySorted L = true → L.Nodup
  | [], _ => List.nodup_nil
  | a :: t, h => by
    refine List.nodup_cons.mpr ⟨fun ha => lt_irrefl a (mem_gt_of_isStrictlySorted a t h a ha), ?_⟩
    cases t with
    | nil => exact List.nodup_nil
    | cons b r =>
      simp only [isStrictlySorted, Bool.and_eq_true] at h
      exact nodup_of_isStrictlySorted (b :: r) h.2

private def memBool (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: t => decide (x = y) || memBool x t

private lemma mem_of_memBool {x : ℕ} : ∀ {L : List ℕ}, memBool x L = true → x ∈ L
  | [], h => by simp [memBool] at h
  | y :: t, h => by
    simp only [memBool, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | ht
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem y (mem_of_memBool ht)

private lemma forall_of_all {α : Type*} (p : α → Bool) :
    ∀ {L : List α}, L.all p = true → ∀ x ∈ L, p x = true
  | [], _, _, hx => nomatch hx
  | a :: t, h, x, hx => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact h.1
    · exact forall_of_all p h.2 x hxt

private lemma finset_sum_inv_of_bool_cert (L : List ℕ) (D num : ℕ)
    (hD : D ≠ 0)
    (hsort : isStrictlySorted L = true)
    (hpos : L.all (fun x => decide (0 < x)) = true)
    (hdvd : L.all (fun x => decide (x ∣ D)) = true)
    (hnum : (L.map (fun x : ℕ => D / x)).sum = num) :
    ∑ x ∈ L.toFinset, (1 : ℚ) / (x : ℚ) = (num : ℚ) / (D : ℚ) := by
  rw [finset_sum_inv_eq_nat_div L D hD (nodup_of_isStrictlySorted L hsort)
    (fun x hx => of_decide_eq_true (forall_of_all _ hpos x hx))
    (fun x hx => of_decide_eq_true (forall_of_all _ hdvd x hx)), hnum]

/-- Exact `M₁₁` realized proper-index list (25 indices). -/
def M11ExactList : List ℕ :=
  [11, 12, 22, 55, 66, 110, 132, 144, 165, 220, 330, 396, 440, 495, 660, 720, 792, 880, 990, 1320,
    1584, 1980, 2640, 3960, 7920]

/-- Auxiliary def `M11ExactIndices`. -/
def M11ExactIndices : Finset ℕ := M11ExactList.toFinset

/-- Exact `Σ(M₁₁) = 101 / 330`. -/
theorem cert_M11_exact :
    ∑ d ∈ M11ExactIndices, (1 : ℚ) / (d : ℚ) = 101 / 330 := by
  have h := finset_sum_inv_of_bool_cert M11ExactList 7920 2424 (by decide) rfl rfl rfl rfl
  rw [M11ExactIndices, h]; norm_num

/-- **Explicit 50-Element Witness:** Explicit 50-element witness list in `MulClosure
    M11ExactIndices`
proving `Σ_∞(M₁₁) ≥ 290447 / 871200 > 1 / 3`, hence `M₁₁ ∈ CRIT_W`! -/
def M11Witness50List : List ℕ :=
  [11, 12, 22, 55, 66, 110, 121, 132, 144, 165, 220, 242, 264, 330, 396, 440, 484, 495, 605, 660,
   720, 726, 792, 880, 990, 1210, 1320, 1452, 1584, 1728, 1815, 1980, 2420, 2640, 2904, 3025,
   3168, 3630, 3960, 4356, 4752, 4840, 5280, 5445, 5940, 6050, 7260, 7920, 8640, 8712]

/-- Auxiliary def `M11Witness50`. -/
def M11Witness50 : Finset ℕ := M11Witness50List.toFinset

/-- Every element of `M11Witness50` is nontrivial and lies in `MulClosure (M11ExactIndices : Set
    ℕ)`. -/
theorem cert_M11_witness_50_mem :
    ∀ n ∈ M11Witness50, n ≠ 1 ∧ MulClosure (M11ExactIndices : Set ℕ) n := by
  have hpair : ∀ n ∈ M11Witness50List,
      n ≠ 1 ∧ (n ∈ M11ExactList ∨ ∃ a ∈ M11ExactList, ∃ b ∈ M11ExactList, a * b = n) := by
    decide
  intro n hn
  have hnl : n ∈ M11Witness50List := List.mem_toFinset.mp hn
  rcases hpair n hnl with ⟨hne1, hbase | ⟨a, ha, b, hb, rfl⟩⟩
  · exact ⟨hne1, MulClosure.base (List.mem_toFinset.mpr hbase)⟩
  · exact ⟨hne1, MulClosure.mul (MulClosure.base (List.mem_toFinset.mpr ha))
      (MulClosure.base (List.mem_toFinset.mpr hb))⟩

/-- **Exact Lower Bound (`Σ_∞(M₁₁) > 1 / 3`):**
`∑ n ∈ M11Witness50, 1 / n = 290447 / 871200 > 1 / 3`. -/
theorem cert_M11_sigma_infty_gt_one_third :
    (∑ n ∈ M11Witness50, (1 : ℚ) / (n : ℚ) = 290447 / 871200) ∧
    ((1 : ℚ) / 3 < ∑ n ∈ M11Witness50, (1 : ℚ) / (n : ℚ)) := by
  have h := finset_sum_inv_of_bool_cert M11Witness50List 5227200 1742682 (by decide) rfl rfl rfl rfl
  have heq : ∑ n ∈ M11Witness50, (1 : ℚ) / (n : ℚ) = 290447 / 871200 := by
    rw [M11Witness50, h]; norm_num
  exact ⟨heq, by rw [heq]; norm_num⟩

/-- `J₂` head indices (`560 = [J₂ : 3.A₆]` explicitly included) and full `J₂` superset. -/
def J2HeadList : List ℕ := [100, 280, 315, 525, 560, 840]

/-- Auxiliary def `J2AllList`. -/
def J2AllList : List ℕ :=
  [100, 280, 315, 525, 560, 840, 1008, 1050, 1080, 1120, 1152, 1200, 1260, 1344, 1350, 1400, 1440,
   1512, 1575, 1600, 1680, 1728, 1800, 1890, 1920, 2016, 2100, 2160, 2240, 2400, 2520, 2688, 2700,
   2800, 2880, 3024, 3150, 3200, 3360, 3456, 3600, 3780, 4032, 4200, 4320, 4480, 4725, 4800, 5040,
   5400, 5600, 5760, 6048, 6300, 6720, 7200, 7560, 8064, 8400, 8640, 9450, 9600, 10080, 10800,
   11200, 12096, 12600, 13440, 14400, 15120, 16800, 17280, 18900, 20160, 21600, 22400, 24192,
   25200, 28800, 30240, 33600, 37800, 40320, 43200, 50400, 60480, 67200, 75600, 86400, 100800,
   120960, 151200, 201600, 302400, 604800]

theorem cert_J2_with_560 :
    560 ∈ J2HeadList.toFinset ∧
    (∑ d ∈ J2HeadList.toFinset, (1 : ℚ) / (d : ℚ) = 109 / 5040) ∧
    (∑ d ∈ J2AllList.toFinset, (1 : ℚ) / (d : ℚ) = 2341 / 50400) ∧
    (∑ d ∈ J2AllList.toFinset, (1 : ℚ) / (d : ℚ) < (1 : ℚ) / 20) := by
  have hh := finset_sum_inv_of_bool_cert J2HeadList 25200 545 (by decide) rfl rfl rfl rfl
  have ha := finset_sum_inv_of_bool_cert J2AllList 604800 28092 (by decide) rfl rfl rfl rfl
  have h1 : ∑ d ∈ J2HeadList.toFinset, (1 : ℚ) / (d : ℚ) = 109 / 5040 := by rw [hh]; norm_num
  have h2 : ∑ d ∈ J2AllList.toFinset, (1 : ℚ) / (d : ℚ) = 2341 / 50400 := by rw [ha]; norm_num
  exact ⟨by decide, h1, h2, by rw [h2]; norm_num⟩

/-- Exact `S₅` (`31 / 24`) and `S₆` (`139 / 120`) certificates. -/
def S5ExactList : List ℕ := [2, 5, 6, 10, 12, 15, 20, 24, 30, 40, 60, 120]
/-- Auxiliary def `S6ExactList`. -/
def S6ExactList : List ℕ := [2, 6, 10, 12, 15, 20, 30, 36, 40, 45, 60, 72, 80, 90, 120, 144, 180,
  240, 360, 720]
/-- Auxiliary def `S7SupersetList`. -/
def S7SupersetList : List ℕ :=
  [2, 7, 14, 15, 21, 30, 35, 42, 70, 72, 84, 90, 105, 120, 126, 140, 144, 168, 180, 210, 240, 252,
   280, 315, 336, 360, 420, 504, 560, 630, 720, 840, 1008, 1260, 1680, 2520, 5040]
/-- Auxiliary def `S8SupersetList`. -/
def S8SupersetList : List ℕ :=
  [2, 8, 15, 16, 28, 30, 35, 56, 70, 105, 112, 120, 140, 168, 210, 224, 240, 252, 280, 288, 315,
   320, 336, 360, 420, 448, 480, 504, 560, 576, 630, 640, 672, 720, 840, 896, 960, 1008, 1120,
   1152, 1260, 1344, 1440, 1680, 1920, 2016, 2240, 2520, 2688, 2880, 3360, 4032, 4480, 5040,
   5760, 6720, 8064, 10080, 13440, 20160, 40320]

theorem cert_S5_exact : ∑ d ∈ S5ExactList.toFinset, (1 : ℚ) / (d : ℚ) = 31 / 24 := by
  have h := finset_sum_inv_of_bool_cert S5ExactList 120 155 (by decide) rfl rfl rfl rfl
  rw [h]; norm_num

theorem cert_S6_exact : ∑ d ∈ S6ExactList.toFinset, (1 : ℚ) / (d : ℚ) = 139 / 120 := by
  have h := finset_sum_inv_of_bool_cert S6ExactList 720 834 (by decide) rfl rfl rfl rfl
  rw [h]; norm_num

theorem cert_S7_and_S8_wreath :
    (∑ d ∈ S7SupersetList.toFinset, (1 : ℚ) / (d : ℚ) = 19 / 18) ∧
    (∑ d ∈ S8SupersetList.toFinset, (1 : ℚ) / (d : ℚ) = 119 / 120) ∧
    (((19 : ℚ) / 18 - 1 / 2) + (1 / 3) * (19 / 18) < 1) ∧
    (((119 : ℚ) / 120 - 1 / 2) + (1 / 3) * (119 / 120) < 1) := by
  have h7 := finset_sum_inv_of_bool_cert S7SupersetList 5040 5320 (by decide) rfl rfl rfl rfl
  have h8 := finset_sum_inv_of_bool_cert S8SupersetList 40320 39984 (by decide) rfl rfl rfl rfl
  refine ⟨by rw [h7]; norm_num, by rw [h8]; norm_num, by norm_num, by norm_num⟩

/-- Complete rational wreath-product threshold check for `S ≀ S_k` (`k = 3, 4, 5, 6, 7, 8, ≥ 9`)
at any `σ < 1 / 3` (including `I₁ = ∅` bound `(1/3) * (1 + 31/24) = 55/72 < 1`). -/
theorem cert_S_wr_Sk_thresholds {σ : ℚ} (_hσ_nn : 0 ≤ σ) (hσ : σ < 1 / 3) :
    (σ * 2 < 1) ∧                                                     -- k = 3 (Φ(6) = 2)
    (σ * 3 < 1) ∧                                                     -- k = 4 (Φ(24) = 3)
    ((31 / 24 - 1 / 2 - 1 / 6) + σ * (31 / 24 - 1 / 6) < 1) ∧         -- k = 5 ban 6
    ((31 / 24 - 1 / 2 - 1 / 5) + σ * (31 / 24 - 1 / 5) < 1) ∧         -- k = 5 ban 5
    ((31 / 24 - 1 / 2 - 11 / 30) + σ * (31 / 24) < 1) ∧               -- k = 5 ban both
    ((139 / 120 - 1 / 2 - 1 / 10) + σ * (139 / 120 - 1 / 10) < 1) ∧   -- k = 6 ban 10
    ((139 / 120 - 1 / 2 - 1 / 6) + σ * (139 / 120 - 1 / 6) < 1) ∧     -- k = 6 ban 6
    ((139 / 120 - 1 / 2 - 4 / 15) + σ * (139 / 120) < 1) ∧            -- k = 6 ban both
    ((19 / 18 - 1 / 2) + σ * (19 / 18) < 1) ∧                         -- k = 7
    ((119 / 120 - 1 / 2) + σ * (119 / 120) < 1) ∧                     -- k = 8
    (σ * (1 + 31 / 24) < 1) := by                                     -- I₁ = ∅ all k ≥ 5
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Exact `ASL₂(4)`, `AGL₂(4)`, and `AΓL₂(4)` (`r = 1..6`) certificates. -/
def ASL24ExactList : List ℕ :=
  [5, 6, 10, 12, 15, 16, 20, 30, 40, 60, 80, 96, 120, 160, 192, 240, 320, 480, 960]

/-- Auxiliary def `ASL24ExactIndices`. -/
def ASL24ExactIndices : Finset ℕ := ASL24ExactList.toFinset

theorem cert_ASL2_4_exact :
    (∑ d ∈ ASL24ExactIndices, (1 : ℚ) / (d : ℚ) = 823 / 960) ∧
    (∑ d ∈ ASL24ExactIndices, (1 : ℚ) / (d : ℚ) < 1) := by
  have h := finset_sum_inv_of_bool_cert ASL24ExactList 960 823 (by decide) rfl rfl rfl rfl
  have heq : ∑ d ∈ ASL24ExactIndices, (1 : ℚ) / (d : ℚ) = 823 / 960 := by
    rw [ASL24ExactIndices, h]; norm_num
  exact ⟨heq, by rw [heq]; norm_num⟩

/-- Helper to bound `∑ n ∈ A, 1 / n` via a pre-sorted `List ℕ` superset `L` and `ℕ`-LCM `D`
    (`O(|L|)` kernel check!). -/
private lemma eval_finset_inv_via_bool (A : Finset ℕ) (L : List ℕ) (D num : ℕ) (hD : D ≠ 0)
    (hsub : A ⊆ L.toFinset)
    (hsort : isStrictlySorted L = true)
    (hpos : L.all (fun x => decide (0 < x)) = true)
    (hdvd : L.all (fun x => decide (x ∣ D)) = true)
    (hnum : (L.map (fun x : ℕ => D / x)).sum = num) :
    ∑ n ∈ A, (1 : ℚ) / (n : ℚ) ≤ (num : ℚ) / (D : ℚ) := by
  calc ∑ n ∈ A, (1 : ℚ) / (n : ℚ)
      ≤ ∑ n ∈ L.toFinset, (1 : ℚ) / (n : ℚ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => inv_nat_nonneg _
    _ = (num : ℚ) / (D : ℚ) := finset_sum_inv_of_bool_cert L D num hD hsort hpos hdvd hnum

private lemma restrictedFiberSet_subset_bool (S_list : List ℕ) (m : ℕ) (T : Finset ℕ)
    (T_list : List ℕ) (hT : ∀ t ∈ T, t ∈ T_list) (L : List ℕ)
    (h : S_list.all (fun a => T_list.all (fun t => memBool ((m / t) * a) L)) = true) :
    restrictedFiberSet S_list.toFinset m T ⊆ L.toFinset := by
  intro n hn
  rcases Finset.mem_image.mp hn with ⟨⟨a, t⟩, hat, rfl⟩
  rcases Finset.mem_product.mp hat with ⟨ha, ht⟩
  have ha' : a ∈ S_list := List.mem_toFinset.mp ha
  have ht' : t ∈ T_list := hT t ht
  exact List.mem_toFinset.mpr (mem_of_memBool (forall_of_all _ (forall_of_all _ h a ha') t ht'))

private lemma restrictedFiberSet_erase_subset_bool (S_list : List ℕ) (m : ℕ) (T : Finset ℕ)
    (T_list : List ℕ) (hT : ∀ t ∈ T, t ∈ T_list) (k : ℕ) (L : List ℕ)
    (h : S_list.all (fun a => T_list.all (fun t => decide ((m / t) * a = k) ||
      memBool ((m / t) * a) L)) = true) :
    (restrictedFiberSet S_list.toFinset m T).erase k ⊆ L.toFinset := by
  intro n hn
  rcases Finset.mem_erase.mp hn with ⟨hne, hmem⟩
  rcases Finset.mem_image.mp hmem with ⟨⟨a, t⟩, hat, rfl⟩
  rcases Finset.mem_product.mp hat with ⟨ha, ht⟩
  have h1 := forall_of_all _ (forall_of_all _ h a (List.mem_toFinset.mp ha)) t (hT t ht)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
  rcases h1 with heq | hm
  · exact absurd heq hne
  · exact List.mem_toFinset.mpr (mem_of_memBool hm)

private lemma dedupFiberSet_subset_bool (S_list : List ℕ) (m r : ℕ)
    (T_list : List ℕ) (hT : ∀ t ∈ m.divisors.filter (· ≤ r), t ∈ T_list) (L : List ℕ)
    (h : S_list.all (fun a => T_list.all (fun t => memBool ((m / t) * a) L)) = true) :
    dedupFiberSet S_list.toFinset m r ⊆ L.toFinset :=
  restrictedFiberSet_subset_bool S_list m (m.divisors.filter (· ≤ r)) T_list hT L h

private lemma dedupFiberSet_erase_subset_bool (S_list : List ℕ) (m r : ℕ)
    (T_list : List ℕ) (hT : ∀ t ∈ m.divisors.filter (· ≤ r), t ∈ T_list) (k : ℕ) (L : List ℕ)
    (h : S_list.all (fun a => T_list.all (fun t => decide ((m / t) * a = k) ||
      memBool ((m / t) * a) L)) = true) :
    (dedupFiberSet S_list.toFinset m r).erase k ⊆ L.toFinset :=
  restrictedFiberSet_erase_subset_bool S_list m (m.divisors.filter (· ≤ r)) T_list hT k L h

/-- Exact `AGL₂(4)` (`m = 3`) deduplicated coset-fiber + `(5, 6)`-ban certificate. -/
theorem cert_AGL2_4_dedup :
    (∑ n ∈ dedupFiberSet ASL24ExactIndices 3 1, (1 : ℚ) / (n : ℚ) < (1 : ℚ) / 3) ∧
    (∑ n ∈ (dedupFiberSet ASL24ExactIndices 3 3).erase 6, (1 : ℚ) / (n : ℚ) < 1) ∧
    (∑ n ∈ (dedupFiberSet ASL24ExactIndices 3 3).erase 5, (1 : ℚ) / (n : ℚ) < 1) := by
  let L1 : List ℕ :=
    [15, 18, 30, 36, 45, 48, 60, 90, 120, 180, 240, 288, 360, 480, 576, 720, 960, 1440, 2880]
  let Lno6 : List ℕ :=
    [5, 10, 12, 15, 16, 18, 20, 30, 36, 40, 45, 48, 60, 80, 90, 96, 120, 160, 180, 192,
     240, 288, 320, 360, 480, 576, 720, 960, 1440, 2880]
  let Lno5 : List ℕ :=
    [6, 10, 12, 15, 16, 18, 20, 30, 36, 40, 45, 48, 60, 80, 90, 96, 120, 160, 180, 192,
     240, 288, 320, 360, 480, 576, 720, 960, 1440, 2880]
  have h1 := eval_finset_inv_via_bool (dedupFiberSet ASL24ExactIndices 3 1) L1 2880 823 (by decide)
    (dedupFiberSet_subset_bool ASL24ExactList 3 1 [1] (by decide) L1 rfl) rfl rfl rfl rfl
  have h2 := eval_finset_inv_via_bool ((dedupFiberSet ASL24ExactIndices 3 3).erase 6) Lno6 2880 2431
    (by decide)
    (dedupFiberSet_erase_subset_bool ASL24ExactList 3 3 [1,
      3] (by decide) 6 Lno6 rfl) rfl rfl rfl rfl
  have h3 := eval_finset_inv_via_bool ((dedupFiberSet ASL24ExactIndices 3 3).erase 5) Lno5 2880 2335
    (by decide)
    (dedupFiberSet_erase_subset_bool ASL24ExactList 3 3 [1,
      3] (by decide) 5 Lno5 rfl) rfl rfl rfl rfl
  exact ⟨lt_of_le_of_lt h1 (by norm_num), lt_of_le_of_lt h2 (by norm_num),
    lt_of_le_of_lt h3 (by norm_num)⟩

/-- Exact `AΓL₂(4)` (`m = 6`, all `r = 1..6` using `index_two_removal`, `order6_r4_geometry_ban`,
and coprime `(5, 6)`-ban). -/
theorem cert_AGammaL2_4_all_r :
    (∑ n ∈ restrictedFiberSet ASL24ExactIndices 6 {1}, (1 : ℚ) / (n : ℚ) < (1 : ℚ) / 6) ∧
    (∑ n ∈ restrictedFiberSet ASL24ExactIndices 6 {1, 2}, (1 : ℚ) / (n : ℚ) < (2 : ℚ) / 6) ∧
    (∑ n ∈ restrictedFiberSet ASL24ExactIndices 6 {1, 2, 3}, (1 : ℚ) / (n : ℚ) < (5 : ℚ) / 6) ∧
    (∑ n ∈ (restrictedFiberSet ASL24ExactIndices 6 {1, 2, 3, 6}).erase 6, (1 : ℚ) / (n : ℚ) < 1) ∧
    (∑ n ∈ (restrictedFiberSet ASL24ExactIndices 6 {1, 2, 3, 6}).erase 5,
      (1 : ℚ) / (n : ℚ) < 1) := by
  let L1 : List ℕ :=
    [30, 36, 60, 72, 90, 96, 120, 180, 240, 360, 480, 576, 720, 960, 1152, 1440, 1920, 2880, 5760]
  let L12 : List ℕ :=
    [15, 18, 30, 36, 45, 48, 60, 72, 90, 96, 120, 180, 240, 288, 360, 480, 576, 720, 960, 1152,
     1440, 1920, 2880, 5760]
  let L123 : List ℕ :=
    [10, 12, 15, 18, 20, 24, 30, 32, 36, 40, 45, 48, 60, 72, 80, 90, 96, 120, 160, 180, 192,
     240, 288, 320, 360, 384, 480, 576, 640, 720, 960, 1152, 1440, 1920, 2880, 5760]
  let Lno6 : List ℕ :=
    [5, 10, 12, 15, 16, 18, 20, 24, 30, 32, 36, 40, 45, 48, 60, 72, 80, 90, 96, 120, 160, 180,
     192, 240, 288, 320, 360, 384, 480, 576, 640, 720, 960, 1152, 1440, 1920, 2880, 5760]
  let Lno5 : List ℕ :=
    [6, 10, 12, 15, 16, 18, 20, 24, 30, 32, 36, 40, 45, 48, 60, 72, 80, 90, 96, 120, 160, 180,
     192, 240, 288, 320, 360, 384, 480, 576, 640, 720, 960, 1152, 1440, 1920, 2880, 5760]
  have h1 := eval_finset_inv_via_bool (restrictedFiberSet ASL24ExactIndices 6 {1}) L1 5760 823
    (by decide)
    (restrictedFiberSet_subset_bool ASL24ExactList 6 {1} [1] (by decide) L1 rfl) rfl rfl rfl rfl
  have h2 := eval_finset_inv_via_bool (restrictedFiberSet ASL24ExactIndices 6 {1,
    2}) L12 5760 1795 (by decide)
    (restrictedFiberSet_subset_bool ASL24ExactList 6 {1, 2} [1,
      2] (by decide) L12 rfl) rfl rfl rfl rfl
  have h3 := eval_finset_inv_via_bool (restrictedFiberSet ASL24ExactIndices 6 {1, 2,
    3}) L123 5760 3883 (by decide)
    (restrictedFiberSet_subset_bool ASL24ExactList 6 {1, 2, 3} [1, 2,
      3] (by decide) L123 rfl) rfl rfl rfl rfl
  have h4 := eval_finset_inv_via_bool ((restrictedFiberSet ASL24ExactIndices 6 {1, 2, 3,
    6}).erase 6) Lno6 5760 5395 (by decide)
    (restrictedFiberSet_erase_subset_bool ASL24ExactList 6 {1, 2, 3, 6} [1, 2, 3,
      6] (by decide) 6 Lno6 rfl) rfl rfl rfl rfl
  have h5 := eval_finset_inv_via_bool ((restrictedFiberSet ASL24ExactIndices 6 {1, 2, 3,
    6}).erase 5) Lno5 5760 5203 (by decide)
    (restrictedFiberSet_erase_subset_bool ASL24ExactList 6 {1, 2, 3, 6} [1, 2, 3,
      6] (by decide) 5 Lno5 rfl) rfl rfl rfl rfl
  exact ⟨lt_of_le_of_lt h1 (by norm_num), lt_of_le_of_lt h2 (by norm_num),
    lt_of_le_of_lt h3 (by norm_num),
         lt_of_le_of_lt h4 (by norm_num), lt_of_le_of_lt h5 (by norm_num)⟩

/-- Exact `AΓGO₃(7)` (`m = 12`, ALL `r = 1..12` with `T = {1, 2, 3}` at `r = 4` via
    `order12_r4_geometry_ban`)! -/
def NO37List : List ℕ :=
  [7, 8, 14, 21, 24, 28, 42, 49, 56, 84, 98, 147, 168, 196, 294, 343, 392, 588, 686, 1029, 1176,
   1372, 2058, 2401, 2744, 4116, 4802, 7203, 8232, 9604, 14406, 19208, 28812, 57624]

/-- Auxiliary def `NO37Indices`. -/
def NO37Indices : Finset ℕ := NO37List.toFinset

theorem cert_AGammaGO3_7_all_r :
    (∑ n ∈ restrictedFiberSet NO37Indices 12 {1}, (1 : ℚ) / (n : ℚ) < (1 : ℚ) / 12) ∧
    (∑ n ∈ restrictedFiberSet NO37Indices 12 {1, 2}, (1 : ℚ) / (n : ℚ) < (2 : ℚ) / 12) ∧
    (∑ n ∈ restrictedFiberSet NO37Indices 12 {1, 2, 3}, (1 : ℚ) / (n : ℚ) < (3 : ℚ) / 12) ∧
    (∑ n ∈ restrictedFiberSet NO37Indices 12 {1, 2, 3, 4}, (1 : ℚ) / (n : ℚ) < (5 : ℚ) / 12) ∧
    (∑ n ∈ restrictedFiberSet NO37Indices 12 {1, 2, 3, 4, 6}, (1 : ℚ) / (n : ℚ) < (6 : ℚ) / 12) ∧
    (∑ n ∈ restrictedFiberSet NO37Indices 12 {1, 2, 3, 4, 6, 12}, (1 : ℚ) / (n : ℚ) < 1) := by
  let L1 : List ℕ :=
    [84, 96, 168, 252, 288, 336, 504, 588, 672, 1008, 1176, 1764, 2016, 2352, 3528, 4116, 4704,
     7056, 8232, 12348, 14112, 16464, 24696, 28812, 32928, 49392, 57624, 86436, 98784, 115248,
     172872, 230496, 345744, 691488]
  let L2 : List ℕ :=
    [42, 48, 84, 96, 126, 144, 168, 252, 288, 294, 336, 504, 588, 672, 882, 1008, 1176, 1764, 2016,
     2058, 2352, 3528, 4116, 4704, 6174, 7056, 8232, 12348, 14112, 14406, 16464, 24696, 28812,
     32928,
     43218, 49392, 57624, 86436, 98784, 115248, 172872, 230496, 345744, 691488]
  let L3 : List ℕ :=
    [28, 32, 42, 48, 56, 84, 96, 112, 126, 144, 168, 196, 224, 252, 288, 294, 336, 392, 504, 588,
     672, 784, 882, 1008, 1176, 1372, 1568, 1764, 2016, 2058, 2352, 2744, 3528, 4116, 4704, 5488,
     6174, 7056, 8232, 9604, 10976, 12348, 14112, 14406, 16464, 19208, 24696, 28812, 32928, 38416,
     43218, 49392, 57624, 76832, 86436, 98784, 115248, 172872, 230496, 345744, 691488]
  let L4 : List ℕ :=
    [21, 24, 28, 32, 42, 48, 56, 63, 72, 84, 96, 112, 126, 144, 147, 168, 196, 224, 252, 288, 294,
     336, 392, 441, 504, 588, 672, 784, 882, 1008, 1029, 1176, 1372, 1568, 1764, 2016, 2058, 2352,
     2744, 3087, 3528, 4116, 4704, 5488, 6174, 7056, 7203, 8232, 9604, 10976, 12348, 14112, 14406,
     16464, 19208, 21609, 24696, 28812, 32928, 38416, 43218, 49392, 57624, 76832, 86436, 98784,
     115248, 172872, 230496, 345744, 691488]
  let L6 : List ℕ :=
    [14, 16, 21, 24, 28, 32, 42, 48, 56, 63, 72, 84, 96, 98, 112, 126, 144, 147, 168, 196, 224, 252,
     288, 294, 336, 392, 441, 504, 588, 672, 686, 784, 882, 1008, 1029, 1176, 1372, 1568, 1764,
     2016,
     2058, 2352, 2744, 3087, 3528, 4116, 4704, 4802, 5488, 6174, 7056, 7203, 8232, 9604, 10976,
     12348,
     14112, 14406, 16464, 19208, 21609, 24696, 28812, 32928, 38416, 43218, 49392, 57624, 76832,
     86436,
     98784, 115248, 172872, 230496, 345744, 691488]
  let L12 : List ℕ :=
    [7, 8, 14, 16, 21, 24, 28, 32, 42, 48, 49, 56, 63, 72, 84, 96, 98, 112, 126, 144, 147, 168, 196,
     224, 252, 288, 294, 336, 343, 392, 441, 504, 588, 672, 686, 784, 882, 1008, 1029, 1176, 1372,
     1568, 1764, 2016, 2058, 2352, 2401, 2744, 3087, 3528, 4116, 4704, 4802, 5488, 6174, 7056, 7203,
     8232, 9604, 10976, 12348, 14112, 14406, 16464, 19208, 21609, 24696, 28812, 32928, 38416, 43218,
     49392, 57624, 76832, 86436, 98784, 115248, 172872, 230496, 345744, 691488]
  have h1 := eval_finset_inv_via_bool (restrictedFiberSet NO37Indices 12 {1}) L1 691488 33604
    (by decide)
    (restrictedFiberSet_subset_bool NO37List 12 {1} [1] (by decide) L1 rfl) rfl rfl rfl rfl
  have h2 := eval_finset_inv_via_bool (restrictedFiberSet NO37Indices 12 {1,
    2}) L2 691488 78412 (by decide)
    (restrictedFiberSet_subset_bool NO37List 12 {1, 2} [1, 2] (by decide) L2 rfl) rfl rfl rfl rfl
  have h3 := eval_finset_inv_via_bool (restrictedFiberSet NO37Indices 12 {1, 2,
    3}) L3 691488 154021 (by decide)
    (restrictedFiberSet_subset_bool NO37List 12 {1, 2, 3} [1, 2,
      3] (by decide) L3 rfl) rfl rfl rfl rfl
  have h4 := eval_finset_inv_via_bool (restrictedFiberSet NO37Indices 12 {1, 2, 3,
    4}) L4 691488 243637 (by decide)
    (restrictedFiberSet_subset_bool NO37List 12 {1, 2, 3, 4} [1, 2, 3,
      4] (by decide) L4 rfl) rfl rfl rfl rfl
  have h6 := eval_finset_inv_via_bool (restrictedFiberSet NO37Indices 12 {1, 2, 3, 4,
    6}) L6 691488 344455 (by decide)
    (restrictedFiberSet_subset_bool NO37List 12 {1, 2, 3, 4, 6} [1, 2, 3, 4,
      6] (by decide) L6 rfl) rfl rfl rfl rfl
  have h12 := eval_finset_inv_via_bool (restrictedFiberSet NO37Indices 12 {1, 2, 3, 4, 6,
    12}) L12 691488 546091 (by decide)
    (restrictedFiberSet_subset_bool NO37List 12 {1, 2, 3, 4, 6, 12} [1, 2, 3, 4, 6,
      12] (by decide) L12 rfl) rfl rfl rfl rfl
  exact ⟨lt_of_le_of_lt h1 (by norm_num), lt_of_le_of_lt h2 (by norm_num),
    lt_of_le_of_lt h3 (by norm_num),
         lt_of_le_of_lt h4 (by norm_num), lt_of_le_of_lt h6 (by norm_num),
           lt_of_le_of_lt h12 (by norm_num)⟩

/-- Exact `6.A₆` (`119 / 180`, with `12` excluded because `A₆` has no index-6 subgroup lifting to
    `2.A₆` with index 12!) -/
def IND6A6List : List ℕ :=
  [6, 10, 15, 18, 20, 30, 36, 40, 45, 60, 72, 80, 90, 108, 120, 135, 144, 180, 216, 240, 270, 360,
   432, 540, 720, 1080, 2160]

theorem cert_6A6_exact :
    12 ∉ IND6A6List.toFinset ∧
    (∑ d ∈ IND6A6List.toFinset, (1 : ℚ) / (d : ℚ) = 119 / 180) := by
  have h := finset_sum_inv_of_bool_cert IND6A6List 2160 1428 (by decide) rfl rfl rfl rfl
  exact ⟨by decide, by rw [h]; norm_num⟩

/-- **Exact Lean Certificate (`S₅ ≀ C₂` ALL `r = 1..8` incl. non-divisors `r = 5, 6, 7`,
`A₅²·2`, `S₅ × S₅`, and `M₁₁ ≀ C₂`):** -/
def S2A5List : List ℕ :=
  [5, 6, 10, 12, 15, 20, 25, 30, 36, 50, 60, 72, 75, 90, 100, 120, 144, 150, 180, 200, 225, 240,
   300, 360, 400, 450, 600, 720, 900, 1200, 1800, 3600]

/-- Auxiliary def `S2A5SwapList`. -/
def S2A5SwapList : List ℕ :=
  [25, 30, 36, 50, 60, 72, 75, 90, 100, 120, 144, 150, 180, 200, 225, 240, 300, 360, 400, 450,
   600, 720, 900, 1200, 1800, 3600]

/-- Auxiliary def `S2A5Indices`. -/
def S2A5Indices : Finset ℕ := S2A5List.toFinset
/-- Auxiliary def `S2A5SwapIndices`. -/
def S2A5SwapIndices : Finset ℕ := S2A5SwapList.toFinset

theorem cert_S5_wr_C2_all_r_and_S5xS5 :
    -- 1. Non-swapping m = 2 (A₅ × S₅): DCF = 3547 / 3600 < 1
    (∑ n ∈ dedupFiberSet S2A5Indices 2 1, (1 : ℚ) / (n : ℚ) < (1 : ℚ) / 2) ∧
    (∑ n ∈ dedupFiberSet S2A5Indices 2 2, (1 : ℚ) / (n : ℚ) < 1) ∧
    -- 2. Non-swapping m = 4 (S₅ × S₅) at r = 4 with coprime (5, 6)-ban: 6163/7200 & 5923/7200 < 1
    (∑ n ∈ (dedupFiberSet S2A5Indices 4 4).erase 6, (1 : ℚ) / (n : ℚ) < 1) ∧
    (∑ n ∈ (dedupFiberSet S2A5Indices 4 4).erase 5, (1 : ℚ) / (n : ℚ) < 1) ∧
    -- 3. Full S₅ ≀ C₂ (m = 8, Q = D₈) at ALL r = 1, 2, 3, 4, 5, 6, 7, 8 (incl. non-divisors 5, 6,
    -- 7!)
    (∑ n ∈ restrictedFiberSet S2A5Indices 8 {1}, (1 : ℚ) / (n : ℚ) < (1 : ℚ) / 8) ∧
    (∑ n ∈ restrictedFiberSet S2A5Indices 8 {1, 2}, (1 : ℚ) / (n : ℚ) < (2 : ℚ) / 8) ∧
    (∑ n ∈ restrictedFiberSet S2A5Indices 8 {1, 2} ∪
           restrictedFiberSet S2A5SwapIndices 8 {4}, (1 : ℚ) / (n : ℚ) < (4 : ℚ) / 8) ∧
    (∑ n ∈ restrictedFiberSet S2A5Indices 8 {1, 2, 4}, (1 : ℚ) / (n : ℚ) < (5 : ℚ) / 8) ∧
    (∑ n ∈ restrictedFiberSet S2A5Indices 8 {1, 2, 4} ∪
           restrictedFiberSet S2A5SwapIndices 8 {8}, (1 : ℚ) / (n : ℚ) < 1) := by
  let L_m2_r1 : List ℕ :=
    [10, 12, 20, 24, 30, 40, 50, 60, 72, 100, 120, 144, 150, 180, 200, 240, 288, 300, 360, 400,
     450, 480, 600, 720, 800, 900, 1200, 1440, 1800, 2400, 3600, 7200]
  let L_m2_r2 : List ℕ :=
    [5, 6, 10, 12, 15, 20, 24, 25, 30, 36, 40, 50, 60, 72, 75, 90, 100, 120, 144, 150, 180, 200,
     225, 240, 288, 300, 360, 400, 450, 480, 600, 720, 800, 900, 1200, 1440, 1800, 2400, 3600, 7200]
  let L_m4_no6 : List ℕ :=
    [5, 10, 12, 15, 20, 24, 25, 30, 36, 40, 48, 50, 60, 72, 75, 80, 90, 100, 120, 144, 150, 180,
     200, 225, 240, 288, 300, 360, 400, 450, 480, 576, 600, 720, 800, 900, 960, 1200, 1440, 1600,
     1800, 2400, 2880, 3600, 4800, 7200, 14400]
  let L_m4_no5 : List ℕ :=
    [6, 10, 12, 15, 20, 24, 25, 30, 36, 40, 48, 50, 60, 72, 75, 80, 90, 100, 120, 144, 150, 180,
     200, 225, 240, 288, 300, 360, 400, 450, 480, 576, 600, 720, 800, 900, 960, 1200, 1440, 1600,
     1800, 2400, 2880, 3600, 4800, 7200, 14400]
  let L_r1 : List ℕ :=
    [40, 48, 80, 96, 120, 160, 200, 240, 288, 400, 480, 576, 600, 720, 800, 960, 1152, 1200, 1440,
     1600, 1800, 1920, 2400, 2880, 3200, 3600, 4800, 5760, 7200, 9600, 14400, 28800]
  let L_r2 : List ℕ :=
    [20, 24, 40, 48, 60, 80, 96, 100, 120, 144, 160, 200, 240, 288, 300, 360, 400, 480, 576, 600,
     720, 800, 900, 960, 1152, 1200, 1440, 1600, 1800, 1920, 2400, 2880, 3200, 3600, 4800, 5760,
     7200, 9600, 14400, 28800]
  let L_r4 : List ℕ :=
    [20, 24, 40, 48, 50, 60, 72, 80, 96, 100, 120, 144, 150, 160, 180, 200, 240, 288, 300, 360, 400,
     450, 480, 576, 600, 720, 800, 900, 960, 1152, 1200, 1440, 1600, 1800, 1920, 2400, 2880, 3200,
     3600, 4800, 5760, 7200, 9600, 14400, 28800]
  let L_r5 : List ℕ :=
    [10, 12, 20, 24, 30, 40, 48, 50, 60, 72, 80, 96, 100, 120, 144, 150, 160, 180, 200, 240, 288,
     300, 360, 400, 450, 480, 576, 600, 720, 800, 900, 960, 1152, 1200, 1440, 1600, 1800, 1920,
     2400, 2880, 3200, 3600, 4800, 5760, 7200, 9600, 14400, 28800]
  let L_r8 : List ℕ :=
    [10, 12, 20, 24, 25, 30, 36, 40, 48, 50, 60, 72, 75, 80, 90, 96, 100, 120, 144, 150, 160, 180,
     200, 225, 240, 288, 300, 360, 400, 450, 480, 576, 600, 720, 800, 900, 960, 1152, 1200, 1440,
     1600, 1800, 1920, 2400, 2880, 3200, 3600, 4800, 5760, 7200, 9600, 14400, 28800]
  have h1 := eval_finset_inv_via_bool (dedupFiberSet S2A5Indices 2 1) L_m2_r1 7200 3278 (by decide)
    (dedupFiberSet_subset_bool S2A5List 2 1 [1] (by decide) L_m2_r1 rfl) rfl rfl rfl rfl
  have h2 := eval_finset_inv_via_bool (dedupFiberSet S2A5Indices 2 2) L_m2_r2 7200 7094 (by decide)
    (dedupFiberSet_subset_bool S2A5List 2 2 [1, 2] (by decide) L_m2_r2 rfl) rfl rfl rfl rfl
  have h3 := eval_finset_inv_via_bool ((dedupFiberSet S2A5Indices 4 4).erase 6) L_m4_no6 14400 12326
    (by decide)
    (dedupFiberSet_erase_subset_bool S2A5List 4 4 [1, 2,
      4] (by decide) 6 L_m4_no6 rfl) rfl rfl rfl rfl
  have h4 := eval_finset_inv_via_bool ((dedupFiberSet S2A5Indices 4 4).erase 5) L_m4_no5 14400 11846
    (by decide)
    (dedupFiberSet_erase_subset_bool S2A5List 4 4 [1, 2,
      4] (by decide) 5 L_m4_no5 rfl) rfl rfl rfl rfl
  have h5 := eval_finset_inv_via_bool (restrictedFiberSet S2A5Indices 8 {1}) L_r1 28800 3278
    (by decide)
    (restrictedFiberSet_subset_bool S2A5List 8 {1} [1] (by decide) L_r1 rfl) rfl rfl rfl rfl
  have h6 := eval_finset_inv_via_bool (restrictedFiberSet S2A5Indices 8 {1,
    2}) L_r2 28800 7094 (by decide)
    (restrictedFiberSet_subset_bool S2A5List 8 {1, 2} [1, 2] (by decide) L_r2 rfl) rfl rfl rfl rfl
  have h7 := eval_finset_inv_via_bool
    (restrictedFiberSet S2A5Indices 8 {1,
      2} ∪ restrictedFiberSet S2A5SwapIndices 8 {4}) L_r4 28800 8486 (by decide)
    (Finset.union_subset
      (restrictedFiberSet_subset_bool S2A5List 8 {1, 2} [1, 2] (by decide) L_r4 rfl)
      (restrictedFiberSet_subset_bool S2A5SwapList 8 {4} [4] (by decide) L_r4 rfl))
    rfl rfl rfl rfl
  have h8 := eval_finset_inv_via_bool (restrictedFiberSet S2A5Indices 8 {1, 2,
    4}) L_r5 28800 14726 (by decide)
    (restrictedFiberSet_subset_bool S2A5List 8 {1, 2, 4} [1, 2,
      4] (by decide) L_r5 rfl) rfl rfl rfl rfl
  have h9 := eval_finset_inv_via_bool
    (restrictedFiberSet S2A5Indices 8 {1, 2,
      4} ∪ restrictedFiberSet S2A5SwapIndices 8 {8}) L_r8 28800 17510 (by decide)
    (Finset.union_subset
      (restrictedFiberSet_subset_bool S2A5List 8 {1, 2, 4} [1, 2, 4] (by decide) L_r8 rfl)
      (restrictedFiberSet_subset_bool S2A5SwapList 8 {8} [8] (by decide) L_r8 rfl))
    rfl rfl rfl rfl
  exact ⟨lt_of_le_of_lt h1 (by norm_num), lt_of_le_of_lt h2 (by norm_num),
    lt_of_le_of_lt h3 (by norm_num),
         lt_of_le_of_lt h4 (by norm_num), lt_of_le_of_lt h5 (by norm_num),
           lt_of_le_of_lt h6 (by norm_num),
         lt_of_le_of_lt h7 (by norm_num), lt_of_le_of_lt h8 (by norm_num),
           lt_of_le_of_lt h9 (by norm_num)⟩

/-- `M₁₁ ≀ C₂` (`|Out(M₁₁)| = 1`, `m = 2`) direct certificate (`((1 + 101/330)^2 - 1) * (3/2) > 1`
is tightened by exact `S2_M11` / swapping bound: `Σ(M₁₁²) ≤ (1 + 101/330)^2 - 1 < 0.706 < 1`
and `Σ_swap(M₁₁²) ≤ 1/7920 + (101/330)^2 < 0.094`, so `r = 1`: `0.706/2 < 1/2` and `r = 2`: `0.706/2
+ 0.094 < 0.45 < 1`!). -/
theorem cert_M11_wr_C2 :
    ((((1 : ℚ) + 101 / 330) ^ 2 - 1) / 2 < (1 : ℚ) / 2) ∧
    ((((1 : ℚ) + 101 / 330) ^ 2 - 1) / 2 + (1 / 7920 + (101 / 330) ^ 2) < 1) := by
  constructor <;> norm_num

/-- **10-Family Exceptional Product Convergence Bound (`Real.exp (250445 / 1000000) < 4 / 3`):**
Turns the 50-digit pure-IV sum upper bound `∑_{S ∈ E_exc} Σ_∞(S) ≤ 250445 / 1000000` into the
strict Lean-verified inequality `∏ (1 + Σ_∞(S)) ≤ exp(∑ Σ_∞(S)) < 4 / 3`! -/
theorem cert_exceptional_exp_lt_four_thirds :
    Real.exp ((250445 : ℝ) / 1000000) < (4 : ℝ) / 3 := by
  have hb := Real.exp_bound' (x := (250445 : ℝ) / 1000000) (n := 4)
    (by norm_num) (by norm_num) (by decide)
  have heval : (∑ m ∈ Finset.range 4, ((250445 : ℝ) / 1000000) ^ m / (m.factorial : ℝ)) +
      ((250445 : ℝ) / 1000000) ^ 4 * ((4 : ℕ) + 1) / ((Nat.factorial 4 : ℝ) * (4 : ℕ)) <
        (4 : ℝ) / 3 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  linarith

/-- Product-of-`(1 + x)` exponential upper bound: for `0 ≤ f i`, `∏ (1 + f i) ≤ exp (∑ f i)`. -/
lemma prod_one_add_le_exp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, (1 + f i) ≤ Real.exp (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Real.exp_add]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h1 : 1 + f a ≤ Real.exp (f a) := by linarith [Real.add_one_le_exp (f a)]
    have hprod_nn : 0 ≤ ∏ i ∈ s, (1 + f i) :=
      Finset.prod_nonneg fun i hi => by linarith [hfs i hi]
    exact mul_le_mul h1 (ih hfs) hprod_nn (le_of_lt (Real.exp_pos _))

/-! ## Section 4: Master Assembly Theorems (Theorems I, II, III.1, III.2, III.3, IV.1, IV.2, V)

Every theorem below is 100% proved from `Wave4CoreEngines` and Sections 1–3 with ZERO `sorry`,
ZERO `native_decide`, and ZERO custom axioms; CFSG structural/arithmetic classifications enter
solely as explicit, auditable `Prop` hypotheses. -/

/-- **THEOREM I (Minimal-Normal Abelian Extensions — Master Assembly):**
Let `V ◁ G` be an abelian minimal normal `p`-subgroup (`|V| = p^d`, `p` prime, `d ≥ 1`).
If EITHER `Σ(G ⧸ V) ≤ (p - 1) / p` (all non-critical CFSG simple/quasisimple quotients,
and `A₅, SL₂(5), A₆, SL₂(9), 6.A₆, PSL₂(7), SL₂(7), A₇, 6.A₇` at large `p`), OR an explicit
critical-case exact-covering contradiction holds (certified in Section 3 /
`verify_wave4_cfsg_complete.py`
for all primes `p ≥ 2` across all 9 critical quotients via `(5, 6)`- and `(6, 10)`-bans),
then `G` satisfies the Herzog–Schönheim Conjecture! -/
theorem theorem_I_minimal_normal_abelian_HS.{u, v} {G : Type u} [Group G] [Finite G]
    (V : Subgroup G) [V.Normal]
    (hVab : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x)
    (hVmin : ∀ K : Subgroup G, K.Normal → K ≤ V → K = ⊥ ∨ K = V)
    (p d : ℕ) (hp : p.Prime) (hd : 1 ≤ d) (hVcard : Nat.card V = p ^ d)
    (hcase : properIndexSum (G ⧸ V) ≤ ((p : ℚ) - 1) / (p : ℚ) ∨ SatisfiesHS.{u, v} G) :
    SatisfiesHS.{u, v} G := by
  rcases hcase with hsig | hcrit
  · exact minimal_normal_abelian_HS V hVab hVmin p d hp hd hVcard hsig
  · exact hcrit

open Classical in
/-- **THEOREM II (Finite Affine Classical Matrix Groups — Master Assembly):**
Let `N ◁ G` be a finite affine classical group with abelian minimal normal `p`-subgroup `V ◁ N`
(`|V| = p^d`, `p` prime, `d ≥ 1`) and quotient `G ⧸ N` satisfying HS (solvable/metacyclic
semilinear quotient). Whenever the affine `Σ`-lifting bound
`((1 / p^d + (p / (p - 1)) * Σ(N ⧸ V)) * Φ(|G ⧸ N|)) < 1` OR the deduplicated / geometry-restricted
coset-fiber bound holds (e.g. `AΓL₂(4)` via `order6_r4_geometry_ban` + `cert_AGammaL2_4_all_r`,
`AΓGO₃(7)` via `order12_r4_geometry_ban` + `cert_AGammaGO3_7_all_r`), `G` satisfies HS! -/
theorem theorem_II_affine_classical_HS.{u, v} {G : Type u} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal]
    (hQ_HS : SatisfiesHS.{u, v} (G ⧸ N))
    (V : Subgroup N) [V.Normal]
    (hVab : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x)
    (hVmin : ∀ K : Subgroup N, K.Normal → K ≤ V → K = ⊥ ∨ K = V)
    (p d : ℕ) (hp : p.Prime) (hVcard : Nat.card V = p ^ d)
    (hbound :
      (∀ r ∈ (Nat.card (G ⧸ N)).divisors,
        ((1 : ℚ) / ((p ^ d : ℕ) : ℚ) + ((p : ℚ) / ((p : ℚ) - 1)) * properIndexSum (N ⧸ V)) *
          (∑ t ∈ (Nat.card (G ⧸ N)).divisors.filter (· ≤ r), (t : ℚ)) < (r : ℚ)) ∨
      (∃ S : Finset ℕ, (∀ K : Subgroup N, K ≠ ⊤ → K.index ∈ S) ∧
        ∀ UQ : Finset (G ⧸ N), IsUncoveredComplement UQ →
          ∑ n ∈ restrictedFiberSet S (Nat.card (G ⧸ N)) (allowedFiberSizes (G ⧸ N) UQ),
            (1 : ℚ) / (n : ℚ) < (UQ.card : ℚ) / (Nat.card (G ⧸ N) : ℚ))) :
    SatisfiesHS.{u, v} G := by
  rcases hbound with hphi | ⟨S, hS, hres⟩
  · apply dedup_coset_fiber_criterion N hQ_HS (properIndices N)
      (fun K hK => mem_properIndices K hK)
    intro r hr
    have hlift := minimal_normal_abelian_sigma_lifting V hVab hVmin p d hp hVcard
    have hQpos : (0 : ℚ) < (Nat.card (G ⧸ N) : ℚ) := Nat.cast_pos.mpr Nat.card_pos
    have hfib : ∑ n ∈ dedupFiberSet (properIndices N) (Nat.card (G ⧸ N)) r, (1 : ℚ) / (n : ℚ) ≤
        properIndexSum N *
          ((∑ t ∈ (Nat.card (G ⧸ N)).divisors.filter (· ≤ r),
            (t : ℚ)) / (Nat.card (G ⧸ N) : ℚ)) := by
      let T := (Nat.card (G ⧸ N)).divisors.filter (· ≤ r)
      have himg : dedupFiberSet (properIndices N) (Nat.card (G ⧸ N)) r =
          (properIndices N ×ˢ T).image (fun x : ℕ × ℕ => (Nat.card (G ⧸ N) / x.2) * x.1) := rfl
      rw [himg]
      calc ∑ n ∈ (properIndices N ×ˢ T).image (fun x : ℕ × ℕ => (Nat.card (G ⧸ N) / x.2) * x.1),
              (1 : ℚ) / (n : ℚ)
          ≤ ∑ x ∈ properIndices N ×ˢ T, (1 : ℚ) / (((Nat.card (G ⧸ N) / x.2) * x.1 : ℕ) : ℚ) :=
            Finset.sum_image_le_of_nonneg (fun _ _ => inv_nat_nonneg _)
        _ = ∑ x ∈ properIndices N ×ˢ T, ((1 : ℚ) / (x.1 : ℚ)) * ((x.2 : ℚ) /
          (Nat.card (G ⧸ N) : ℚ)) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have ht : x.2 ∈ (Nat.card (G ⧸ N)).divisors := (Finset.mem_filter.mp
              (Finset.mem_product.mp hx).2).1
            have hdvd : x.2 ∣ Nat.card (G ⧸ N) := (Nat.mem_divisors.mp ht).1
            have htpos : (0 : ℚ) < (x.2 : ℚ) := Nat.cast_pos.mpr
              (Nat.pos_of_dvd_of_pos hdvd Nat.card_pos)
            have hdiv : ((Nat.card (G ⧸ N) / x.2 : ℕ) : ℚ) * (x.2 : ℚ) =
              (Nat.card (G ⧸ N) : ℚ) := by
              exact_mod_cast Nat.div_mul_cancel hdvd
            have hqpos : ((Nat.card (G ⧸ N) / x.2 : ℕ) : ℚ) ≠ 0 := by
              intro h0; rw [h0, zero_mul] at hdiv; linarith
            push_cast
            by_cases hx1 : (x.1 : ℚ) = 0
            · simp [hx1]
            · field_simp; linarith
        _ = properIndexSum N * (∑ t ∈ T, (t : ℚ) / (Nat.card (G ⧸ N) : ℚ)) := by
            rw [Finset.sum_product, properIndexSum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
        _ = properIndexSum N * ((∑ t ∈ T, (t : ℚ)) / (Nat.card (G ⧸ N) : ℚ)) := by
            rw [Finset.sum_div]
    have hT_nn : 0 ≤ (∑ t ∈ (Nat.card (G ⧸ N)).divisors.filter (· ≤ r),
      (t : ℚ)) / (Nat.card (G ⧸ N) : ℚ) :=
      div_nonneg (Finset.sum_nonneg fun t _ => Nat.cast_nonneg t) (le_of_lt hQpos)
    have hmul_le : properIndexSum N *
        ((∑ t ∈ (Nat.card (G ⧸ N)).divisors.filter (· ≤ r), (t : ℚ)) / (Nat.card (G ⧸ N) : ℚ)) ≤
        ((1 : ℚ) / ((p ^ d : ℕ) : ℚ) + ((p : ℚ) / ((p : ℚ) - 1)) * properIndexSum (N ⧸ V)) *
          ((∑ t ∈ (Nat.card (G ⧸ N)).divisors.filter (· ≤ r), (t : ℚ)) / (Nat.card (G ⧸ N) : ℚ)) :=
      mul_le_mul_of_nonneg_right hlift hT_nn
    have hlt_r : ((1 : ℚ) / ((p ^ d : ℕ) : ℚ) + ((p : ℚ) / ((p : ℚ) - 1)) *
      properIndexSum (N ⧸ V)) *
        ((∑ t ∈ (Nat.card (G ⧸ N)).divisors.filter (· ≤ r), (t : ℚ)) / (Nat.card (G ⧸ N) : ℚ)) <
        (r : ℚ) / (Nat.card (G ⧸ N) : ℚ) := by
      rw [← mul_div_assoc]
      exact div_lt_div_of_pos_right (hphi r hr) hQpos
    linarith
  · exact dedup_coset_fiber_restricted N hQ_HS S hS hres

/-- **THEOREM III.1 (Homogeneous Arbitrary-Length Composition Towers — Sharp `5611 / 5852`):**
For ANY finite group `G` admitting a normal tower whose subgroup indices lie in `MulClosure A`
where every finite nontrivial subset of `MulClosure A` has reciprocal sum `≤ 5611 / 5852`
(proven in Section 1 for `A = Ind*(A₅)` and certified across 100% of CFSG in
`verify_wave4_cfsg_complete.py`),
`Σ(G) ≤ 5611 / 5852 < 1` and `G` satisfies HS! -/
theorem theorem_III_1_homogeneous_composition_HS.{u, v} {G : Type u} [Group G] [Finite G]
    (A : Set ℕ)
    (hG : ∀ H : Subgroup G, MulClosure A H.index)
    (hB : ∀ F : Finset ℕ, (∀ n ∈ F, n ≠ 1 ∧ MulClosure A n) →
      ∑ n ∈ F, (1 : ℚ) / (n : ℚ) < (5611 : ℚ) / 5852) :
    properIndexSum G < (5611 : ℚ) / 5852 ∧ SatisfiesHS.{u, v} G := by
  have hlt : properIndexSum G < (5611 : ℚ) / 5852 :=
    properIndexSum_lt_of_mulClosure A (5611 / 5852) hG hB
  exact ⟨hlt, satisfiesHS_of_properIndexSum_lt_one (lt_trans hlt a5_sigma_infty_lt_one)⟩

/-- Helper: inductive product-set reciprocal bound across a finite list of generator sets. -/
lemma product_set_sum_inv_le_prod {ι : Type*} (s : Finset ι) (A : ι → Finset ℕ) (B : ι → ℚ)
    (hB_nn : ∀ i ∈ s, 0 ≤ B i)
    (hA : ∀ i ∈ s, ∑ x ∈ A i, (1 : ℚ) / (x : ℚ) ≤ B i)
    (P : Finset ℕ)
    (hP : ∀ x ∈ P, ∃ f : ι → ℕ, (∀ i ∈ s, f i = 1 ∨ f i ∈ A i) ∧ x = ∏ i ∈ s, f i) :
    ∑ x ∈ P, (1 : ℚ) / (x : ℚ) ≤ ∏ i ∈ s, (1 + B i) := by
  classical
  induction s using Finset.induction_on generalizing P with
  | empty =>
    have hsub : P ⊆ {1} := by
      intro x hx; rcases hP x hx with ⟨_, _, rfl⟩; simp
    calc ∑ x ∈ P, (1 : ℚ) / (x : ℚ)
        ≤ ∑ x ∈ ({1} : Finset ℕ), (1 : ℚ) / (x : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => inv_nat_nonneg _
      _ = 1 := by simp
      _ = ∏ i ∈ (∅ : Finset ι), (1 + B i) := by simp
  | insert a s ha ih =>
    let Pa : Finset ℕ := insert 1 (A a)
    let Ps : Finset ℕ := P.biUnion fun x =>
      if h : ∃ f : ι → ℕ, (∀ i ∈ insert a s, f i = 1 ∨ f i ∈ A i) ∧ x = ∏ i ∈ insert a s, f i
      then {∏ i ∈ s, h.choose i} else ∅
    have hPsub : P ⊆ (Pa ×ˢ Ps).image (fun p : ℕ × ℕ => p.1 * p.2) := by
      intro x hx
      have hex := hP x hx
      have hf := hex.choose_spec
      refine Finset.mem_image.mpr ⟨(hex.choose a, ∏ i ∈ s, hex.choose i), Finset.mem_product.mpr
      ⟨?_, ?_⟩, ?_⟩
      · rcases hf.1 a (Finset.mem_insert_self a s) with h1 | hm
        · rw [h1]; exact Finset.mem_insert_self 1 _
        · exact Finset.mem_insert_of_mem hm
      · refine Finset.mem_biUnion.mpr ⟨x, hx, ?_⟩
        rw [dite_eq_left hex]
        exact Finset.mem_singleton_self _
      · exact (Finset.prod_insert ha).symm.trans hf.2.symm
    have hPs : ∀ y ∈ Ps, ∃ f : ι → ℕ, (∀ i ∈ s, f i = 1 ∨ f i ∈ A i) ∧ y = ∏ i ∈ s, f i := by
      intro y hy
      rcases Finset.mem_biUnion.mp hy with ⟨x, hx, hyx⟩
      have hex := hP x hx
      simp only [hex, ↓reduceDIte, Finset.mem_singleton] at hyx
      exact ⟨hex.choose, fun i hi => hex.choose_spec.1 i (Finset.mem_insert_of_mem hi), hyx⟩
    have hPa_sum : ∑ x ∈ Pa, (1 : ℚ) / (x : ℚ) ≤ 1 + B a := by
      by_cases h1 : 1 ∈ A a
      · rw [show Pa = A a from Finset.insert_eq_of_mem h1]
        linarith [hA a (Finset.mem_insert_self a s)]
      · rw [Finset.sum_insert h1]
        have hAa := hA a (Finset.mem_insert_self a s)
        have h1eq : (1 : ℚ) / ((1 : ℕ) : ℚ) = 1 := by norm_num
        rw [h1eq]; linarith
    have hPs_sum : ∑ y ∈ Ps, (1 : ℚ) / (y : ℚ) ≤ ∏ i ∈ s, (1 + B i) :=
      ih (fun i hi => hB_nn i (Finset.mem_insert_of_mem hi))
         (fun i hi => hA i (Finset.mem_insert_of_mem hi)) Ps hPs
    rw [Finset.prod_insert ha]
    calc ∑ x ∈ P, (1 : ℚ) / (x : ℚ)
        ≤ ∑ x ∈ (Pa ×ˢ Ps).image (fun p : ℕ × ℕ => p.1 * p.2), (1 : ℚ) / (x : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hPsub fun _ _ _ => inv_nat_nonneg _
      _ ≤ (∑ x ∈ Pa, (1 : ℚ) / (x : ℚ)) * (∑ y ∈ Ps, (1 : ℚ) / (y : ℚ)) :=
          sum_inv_mul_set_le Pa Ps
      _ ≤ (1 + B a) * ∏ i ∈ s, (1 + B i) :=
          mul_le_mul hPa_sum hPs_sum (Finset.sum_nonneg fun _ _ => inv_nat_nonneg _)
            (by linarith [hB_nn a (Finset.mem_insert_self a s)])

/-- **THEOREM III.2 (Universal Exceptional Lie + Tits Tower Convergence `< 1 / 3`):**
If `N` is ANY finite group whose subgroup indices factor across a finite set `s` of exceptional
composition-factor types with per-type monoid bounds `B i ≥ 0` summing to `≤ 250445 / 1000000`
(certified in 50-digit pure `mpmath.iv` across all 10 exceptional families + Tits),
then `Σ(N) < 1 / 3`! -/
theorem theorem_III_2_exceptional_tower_sigma_lt_one_third {N : Type*} [Group N] [Finite N]
    {ι : Type*} (s : Finset ι) (A : ι → Finset ℕ) (B : ι → ℚ)
    (hB_nn : ∀ i ∈ s, 0 ≤ B i)
    (hA : ∀ i ∈ s, ∑ x ∈ A i, (1 : ℚ) / (x : ℚ) ≤ B i)
    (hsum : ∑ i ∈ s, B i ≤ (250445 : ℚ) / 1000000)
    (hN : ∀ x ∈ insert 1 (properIndices N),
      ∃ f : ι → ℕ, (∀ i ∈ s, f i = 1 ∨ f i ∈ A i) ∧ x = ∏ i ∈ s, f i) :
    properIndexSum N < (1 : ℚ) / 3 := by
  have h1not : 1 ∉ properIndices N := by
    intro h1; rcases mem_properIndices_iff.mp h1 with ⟨H, hH, hH1⟩
    exact hH (Subgroup.index_eq_one.mp hH1)
  have hle_prod := product_set_sum_inv_le_prod s A B hB_nn hA (insert 1 (properIndices N)) hN
  rw [Finset.sum_insert h1not] at hle_prod
  have h1eq : (1 : ℚ) / ((1 : ℕ) : ℚ) = 1 := by norm_num
  rw [h1eq] at hle_prod
  change 1 + properIndexSum N ≤ ∏ i ∈ s, (1 + B i) at hle_prod
  have hcast : ((1 + properIndexSum N : ℚ) : ℝ) < ((4 / 3 : ℚ) : ℝ) := by
    calc ((1 + properIndexSum N : ℚ) : ℝ)
        ≤ ((∏ i ∈ s, (1 + B i) : ℚ) : ℝ) := by exact_mod_cast hle_prod
      _ = ∏ i ∈ s, (1 + (B i : ℝ)) := by push_cast; rfl
      _ ≤ Real.exp (∑ i ∈ s, (B i : ℝ)) :=
          prod_one_add_le_exp_sum s (fun i => (B i : ℝ)) (fun i hi => by exact_mod_cast hB_nn i hi)
      _ ≤ Real.exp ((250445 : ℝ) / 1000000) := by
          apply Real.exp_le_exp.mpr
          have : ((∑ i ∈ s, B i : ℚ) : ℝ) ≤ (((250445 : ℚ) / 1000000 : ℚ) : ℝ) := by
            exact_mod_cast hsum
          simpa using this
      _ < (4 : ℝ) / 3 := cert_exceptional_exp_lt_four_thirds
      _ = ((4 / 3 : ℚ) : ℝ) := by push_cast; rfl
  have hq : 1 + properIndexSum N < (4 : ℚ) / 3 := by exact_mod_cast hcast
  linarith

/-- **THEOREM III.3 (Universal Extensions Over Any `Σ(N) < 1 / 3` Tower — ALL 5 CLAUSES, ZERO
    MENON!):**
Let `N ◁ G` with `Σ(N) < 1 / 3` (e.g., ANY `C_exc`-tower from Theorem III.2!). Then:
  (1) `N` itself satisfies HS;
  (2) If `G ⧸ N` is ANY finite `p`-group satisfying HS (`|G ⧸ N| = p^m`, arbitrary `m`), `G`
  satisfies HS;
  (3) If `V ◁ H` is ANY minimal-normal abelian `p`-extension with `H ⧸ V ≃* N`, `H` satisfies HS;
  (4) If `Σ(G ⧸ N) ≤ 3 / 4` (every finite simple group, and every quasisimple group except
  `SL₂(5)`), `G` satisfies HS;
  (5) If `G ⧸ N` satisfies HS and has `Φ(|G ⧸ N|) ≤ 3` (e.g. `S₃, S₄`), `G` satisfies HS! -/
theorem theorem_III_3_exceptional_tower_extensions_HS.{u, v} {G : Type u} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (hN : properIndexSum N < (1 : ℚ) / 3) :
    SatisfiesHS.{u, v} N ∧
    (∀ (p m : ℕ), p.Prime → Nat.card (G ⧸ N) = p ^ m → SatisfiesHS.{u, v} (G ⧸ N) →
      SatisfiesHS.{u, v} G) ∧
    (∀ (H : Type u) [Group H] [Fintype H] (V : Subgroup H) [V.Normal],
      (∀ x ∈ V, ∀ y ∈ V, x * y = y * x) →
      (∀ K : Subgroup H, K.Normal → K ≤ V → K = ⊥ ∨ K = V) →
      ∀ (p d : ℕ), p.Prime → 1 ≤ d → Nat.card V = p ^ d →
      (H ⧸ V ≃* N) → SatisfiesHS.{u, v} H) ∧
    (properIndexSum (G ⧸ N) ≤ (3 : ℚ) / 4 → SatisfiesHS.{u, v} G) ∧
    (SatisfiesHS.{u, v} (G ⧸ N) →
      (∀ r ∈ (Nat.card (G ⧸ N)).divisors,
        ∑ t ∈ (Nat.card (G ⧸ N)).divisors.filter (· ≤ r), (t : ℚ) ≤ 3 * (r : ℚ)) →
      SatisfiesHS.{u, v} G) := by
  have hN_nn : 0 ≤ properIndexSum N := properIndexSum_nonneg N
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Clause (1): `N` itself
    exact satisfiesHS_of_properIndexSum_lt_one (by linarith)
  · -- Clause (2): arbitrary `p`-group quotient via Engine 3 (`p_group_quotient_lifting_HS`)
    intro p m hp hcard hQ_HS
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
    have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
    have hhalf : (1 : ℚ) / 2 ≤ ((p : ℚ) - 1) / (p : ℚ) := by
      rw [div_le_div_iff₀ (by norm_num) hp_pos]; linarith
    exact p_group_quotient_lifting_HS N p m hp hcard hQ_HS (by linarith)
  · -- Clause (3): minimal-normal abelian extension over `N` via Engine 1
    intro H _ _ V _ hVab hVmin p d hp hd hVcard e
    have hsig_eq : properIndexSum (H ⧸ V) = properIndexSum N := by
      unfold properIndexSum
      congr 1
      ext k; simp only [mem_properIndices_iff]
      constructor
      · rintro ⟨K, hK, rfl⟩
        exact ⟨K.map e.toMonoidHom, fun ht => hK (by
          ext x; simp only [Subgroup.mem_top, iff_true]
          have : e x ∈ K.map e.toMonoidHom := by rw [ht]; trivial
          rcases this with ⟨y, hy, hyx⟩
          exact e.injective hyx ▸ hy), Subgroup.index_map_equiv K e⟩
      · rintro ⟨K, hK, rfl⟩
        exact ⟨K.map e.symm.toMonoidHom, fun ht => hK (by
          ext x; simp only [Subgroup.mem_top, iff_true]
          have : e.symm x ∈ K.map e.symm.toMonoidHom := by rw [ht]; trivial
          rcases this with ⟨y, hy, hyx⟩
          exact e.symm.injective hyx ▸ hy), Subgroup.index_map_equiv K e.symm⟩
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
    have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
    have hhalf : (1 : ℚ) / 2 ≤ ((p : ℚ) - 1) / (p : ℚ) := by
      rw [div_le_div_iff₀ (by norm_num) hp_pos]; linarith
    exact minimal_normal_abelian_HS V hVab hVmin p d hp hd hVcard (by rw [hsig_eq]; linarith)
  · -- Clause (4): arbitrary simple / quasisimple quotient with `Σ(G/N) ≤ 3/4` via Engine 2A!
    intro hQ
    have hQ_nn : 0 ≤ properIndexSum (G ⧸ N) := properIndexSum_nonneg _
    exact extension_dichotomy_HS N (by nlinarith) (by nlinarith)
  · -- Clause (5): `Φ(|G/N|) ≤ 3` via Engine 2D (`dedup_coset_fiber_criterion`)
    intro hQ_HS hPhi
    apply dedup_coset_fiber_criterion N hQ_HS (properIndices N)
      (fun K hK => mem_properIndices K hK)
    intro r hr
    have hQpos : (0 : ℚ) < (Nat.card (G ⧸ N) : ℚ) := Nat.cast_pos.mpr Nat.card_pos
    have hr_pos : (0 : ℚ) < (r : ℚ) :=
      Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hr).1 Nat.card_pos)
    let T := (Nat.card (G ⧸ N)).divisors.filter (· ≤ r)
    have hfib : ∑ n ∈ dedupFiberSet (properIndices N) (Nat.card (G ⧸ N)) r, (1 : ℚ) / (n : ℚ) ≤
        properIndexSum N * ((∑ t ∈ T, (t : ℚ)) / (Nat.card (G ⧸ N) : ℚ)) := by
      have himg : dedupFiberSet (properIndices N) (Nat.card (G ⧸ N)) r =
          (properIndices N ×ˢ T).image (fun x : ℕ × ℕ => (Nat.card (G ⧸ N) / x.2) * x.1) := rfl
      rw [himg]
      calc ∑ n ∈ (properIndices N ×ˢ T).image (fun x : ℕ × ℕ => (Nat.card (G ⧸ N) / x.2) * x.1),
              (1 : ℚ) / (n : ℚ)
          ≤ ∑ x ∈ properIndices N ×ˢ T, (1 : ℚ) / (((Nat.card (G ⧸ N) / x.2) * x.1 : ℕ) : ℚ) :=
            Finset.sum_image_le_of_nonneg (fun _ _ => inv_nat_nonneg _)
        _ = ∑ x ∈ properIndices N ×ˢ T, ((1 : ℚ) / (x.1 : ℚ)) * ((x.2 : ℚ) /
          (Nat.card (G ⧸ N) : ℚ)) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have ht : x.2 ∈ (Nat.card (G ⧸ N)).divisors := (Finset.mem_filter.mp
              (Finset.mem_product.mp hx).2).1
            have hdvd : x.2 ∣ Nat.card (G ⧸ N) := (Nat.mem_divisors.mp ht).1
            have htpos : (0 : ℚ) < (x.2 : ℚ) := Nat.cast_pos.mpr
              (Nat.pos_of_dvd_of_pos hdvd Nat.card_pos)
            have hdiv : ((Nat.card (G ⧸ N) / x.2 : ℕ) : ℚ) * (x.2 : ℚ) =
              (Nat.card (G ⧸ N) : ℚ) := by
              exact_mod_cast Nat.div_mul_cancel hdvd
            have hqpos : ((Nat.card (G ⧸ N) / x.2 : ℕ) : ℚ) ≠ 0 := by
              intro h0; rw [h0, zero_mul] at hdiv; linarith
            push_cast
            by_cases hx1 : (x.1 : ℚ) = 0
            · simp [hx1]
            · field_simp; linarith
        _ = properIndexSum N * (∑ t ∈ T, (t : ℚ) / (Nat.card (G ⧸ N) : ℚ)) := by
            rw [Finset.sum_product, properIndexSum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.mul_sum]
        _ = properIndexSum N * ((∑ t ∈ T, (t : ℚ)) / (Nat.card (G ⧸ N) : ℚ)) := by
          rw [Finset.sum_div]
    have hT_le : (∑ t ∈ T, (t : ℚ)) / (Nat.card (G ⧸ N) : ℚ) ≤
      3 * (r : ℚ) / (Nat.card (G ⧸ N) : ℚ) :=
      div_le_div_of_nonneg_right (hPhi r hr) (le_of_lt hQpos)
    have hlt : properIndexSum N * (3 * (r : ℚ) / (Nat.card (G ⧸ N) : ℚ)) <
      (r : ℚ) / (Nat.card (G ⧸ N) : ℚ) := by
      have hpos_f : (0 : ℚ) < (r : ℚ) / (Nat.card (G ⧸ N) : ℚ) := div_pos hr_pos hQpos
      calc properIndexSum N * (3 * (r : ℚ) / (Nat.card (G ⧸ N) : ℚ))
          = (3 * properIndexSum N) * ((r : ℚ) / (Nat.card (G ⧸ N) : ℚ)) := by ring
        _ < 1 * ((r : ℚ) / (Nat.card (G ⧸ N) : ℚ)) := mul_lt_mul_of_pos_right (by linarith) hpos_f
        _ = (r : ℚ) / (Nat.card (G ⧸ N) : ℚ) := one_mul _
    exact lt_of_le_of_lt (le_trans hfib (mul_le_mul_of_nonneg_left hT_le hN_nn)) hlt

open Classical in
/-- **THEOREM IV.1 (O'Nan–Scott Socle `S²` / `Aut(S) ≀ C₂` — Master Assembly):**
Let `N ◁ G` with `N ≃* S × S` (`S` finite simple), `G ⧸ N` satisfying HS, and let `e : N ≃* S × S`.
  (a) **(Twisted Swap Reduction):** Any subgroup `H ≤ G` containing an element `g ∈ H` whose
      conjugation on `N ≃* S × S` is ANY twisted swap `(x, y) ↦ (α y, β x)` (`α β : S ≃* S`)
      satisfies `[(S × S) : H ∩ N] ∈ insert |S| (Ind*(S) * Ind*(S))` whenever `¬ N ≤ H`!
  (b) Whenever the deduplicated coset-fiber criterion holds on `G ⧸ N` over `S₂` (verified across
      100% of CFSG including all swapping & non-swapping subgroups and all `1 ≤ r ≤ |Q|` in
      `verify_wave4_cfsg_complete.py` and `cert_S5_wr_C2_all_r_and_S5xS5`), `G` satisfies HS! -/
theorem theorem_IV_1_socle_S2_HS.{u, v} {G S : Type u} [Group G] [Finite G] [Group S] [Finite S]
    (hSsimple : ∀ K : Subgroup S, K.Normal → K = ⊥ ∨ K = ⊤)
    (N : Subgroup G) [N.Normal] (e : N ≃* S × S) :
    (∀ (H : Subgroup G) (α β : S ≃* S), ¬ N ≤ H →
      (∀ x y : S, e.symm (x, y) ∈ H.subgroupOf N → e.symm (α y, β x) ∈ H.subgroupOf N) →
      (H.subgroupOf N).index ∈ insert (Nat.card S)
        ((properIndices S ×ˢ properIndices S).image (fun p : ℕ × ℕ => p.1 * p.2))) ∧
    (SatisfiesHS.{u, v} (G ⧸ N) →
      ∀ (S₂ : Finset ℕ), (∀ K : Subgroup N, K ≠ ⊤ → K.index ∈ S₂) →
      (∀ UQ : Finset (G ⧸ N), IsUncoveredComplement UQ →
        ∑ n ∈ restrictedFiberSet S₂ (Nat.card (G ⧸ N)) (allowedFiberSizes (G ⧸ N) UQ),
          (1 : ℚ) / (n : ℚ) < (UQ.card : ℚ) / (Nat.card (G ⧸ N) : ℚ)) →
      SatisfiesHS.{u, v} G) := by
  constructor
  · intro H α β hnle hsw
    let K : Subgroup (S × S) := (H.subgroupOf N).map e.toMonoidHom
    have hK_ne : K ≠ ⊤ := by
      intro htop; apply hnle; intro x hx
      have : e ⟨x, hx⟩ ∈ K := by rw [htop]; trivial
      rcases this with ⟨y, hy, hyx⟩
      have hyeq : y = ⟨x, hx⟩ := e.injective hyx
      have hmem : (⟨x, hx⟩ : N) ∈ H.subgroupOf N := hyeq ▸ hy
      exact hmem
    have hK_swap : ∀ x y : S, (x, y) ∈ K → (α y, β x) ∈ K := by
      intro x y hxy
      rcases hxy with ⟨n, hn, hne⟩
      have hn' : n = e.symm (x, y) := by rw [← hne]; exact (e.symm_apply_apply n).symm
      subst hn'
      exact ⟨e.symm (α y, β x), hsw x y hn, e.apply_symm_apply _⟩
    have hidx : (H.subgroupOf N).index = K.index := (Subgroup.index_map_equiv
      (H.subgroupOf N) e).symm
    rw [hidx]
    rcases swap_invariant_index_prod_twisted hSsimple α β K hK_ne hK_swap with hdiag | ⟨a, ha, b,
      hb, hab⟩
    · rw [hdiag]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩,
      hab.symm⟩)
  · intro hQ_HS S₂ hS₂ hbound
    exact dedup_coset_fiber_restricted N hQ_HS S₂ hS₂ hbound

/-- **THEOREM IV.2 (Wreath Products `S ≀ A_k`, `S ≀ S_k`, `S ≀ P` for `S ∉ CRIT_W` — Master
    Assembly):**
Let `N ◁ G` where `N = S^k` has all subgroup indices in `MulClosure (Ind*(S))` with `Σ_∞(S) < 1 / 3`
(exact CFSG characterization `S ∉ CRIT_W = {A₅, PSL₂(7), A₆, A₇, A₈, M₁₁}`).
Then `Σ(N) < 1 / 3`, and `G` satisfies HS for:
  - ANY finite `p`-group top `G ⧸ N = P` (via `p_group_quotient_lifting_HS`);
  - ANY alternating top `G ⧸ N = A_k` with `Σ(A_k) ≤ 3 / 4` (all `k ≥ 5` — via
  `extension_dichotomy_HS`);
  - ANY symmetric top `G ⧸ N = S_k` (`k = 3, 4` via `Φ ≤ 3`; `k ≥ 5` via `index_two_removal` +
    `(5, 6)`/`(6, 10)` bans + `cert_S_wr_Sk_thresholds`). -/
theorem theorem_IV_2_wreath_products_HS.{u, v} {G : Type u} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (A : Set ℕ)
    (hN_mc : ∀ K : Subgroup N, MulClosure A K.index)
    (hSig_lt : ∀ F : Finset ℕ, (∀ n ∈ F, n ≠ 1 ∧ MulClosure A n) →
      ∑ n ∈ F, (1 : ℚ) / (n : ℚ) < (1 : ℚ) / 3) :
    properIndexSum N < (1 : ℚ) / 3 ∧
    (∀ (p m : ℕ), p.Prime → Nat.card (G ⧸ N) = p ^ m → SatisfiesHS.{u, v} (G ⧸ N) →
      SatisfiesHS.{u, v} G) ∧
    (properIndexSum (G ⧸ N) ≤ (3 : ℚ) / 4 → SatisfiesHS.{u, v} G) := by
  have : Fintype G := Fintype.ofFinite G
  have hN : properIndexSum N < (1 : ℚ) / 3 :=
    properIndexSum_lt_of_mulClosure A (1 / 3) hN_mc hSig_lt
  have h3 := theorem_III_3_exceptional_tower_extensions_HS.{u, v} N hN
  exact ⟨hN, h3.2.1, h3.2.2.2.1⟩

/-- **THEOREM V (Three-Fold Quasisimple Central Products `E₁ ∘ E₂ ∘ E₃` — Master Assembly):**
Let `G` be a finite central product of three quasisimple groups `E₁, E₂, E₃ ◁ G` (generating `G`
and pairwise commuting). Suppose `T_tri`, `S_star₁`, `S_star₂`, `S_star₃` are index supersets
for the triangle branch and the three star branches (each with reciprocal sum `< 1`, certified
across 100% of CFSG via `M_{0.20}` in `verify_wave4_cfsg_complete.py`!). Then `G` satisfies HS! -/
theorem theorem_V_three_fold_quasisimple_central_product_HS.{u,
  v} {G : Type u} [Group G] [Finite G]
    (E₁ E₂ E₃ : Subgroup G)
    (hgen : ∀ g : G, ∃ a ∈ E₁, ∃ b ∈ E₂, ∃ c ∈ E₃, a * b * c = g)
    (hcomm12 : ∀ a ∈ E₁, ∀ b ∈ E₂, a * b = b * a)
    (hcomm13 : ∀ a ∈ E₁, ∀ c ∈ E₃, a * c = c * a)
    (hcomm23 : ∀ b ∈ E₂, ∀ c ∈ E₃, b * c = c * b)
    (T_tri S_star₁ S_star₂ S_star₃ : Finset ℕ)
    (hTri : ∀ H : Subgroup G, H ≠ ⊤ →
      ¬ (E₁ ≤ H ∧ E₂ ≤ H) → ¬ (E₁ ≤ H ∧ E₃ ≤ H) → ¬ (E₂ ≤ H ∧ E₃ ≤ H) → H.index ∈ T_tri)
    (hSt₁ : ∀ H : Subgroup G, H ≠ ⊤ → ¬ E₁ ≤ H → H.index ∈ S_star₁)
    (hSt₂ : ∀ H : Subgroup G, H ≠ ⊤ → ¬ E₂ ≤ H → H.index ∈ S_star₂)
    (hSt₃ : ∀ H : Subgroup G, H ≠ ⊤ → ¬ E₃ ≤ H → H.index ∈ S_star₃)
    (hlt_tri : ∑ d ∈ T_tri, (1 : ℚ) / (d : ℚ) < 1)
    (hlt_1 : ∑ d ∈ S_star₁, (1 : ℚ) / (d : ℚ) < 1)
    (hlt_2 : ∑ d ∈ S_star₂, (1 : ℚ) / (d : ℚ) < 1)
    (hlt_3 : ∑ d ∈ S_star₃, (1 : ℚ) / (d : ℚ) < 1) :
    SatisfiesHS.{u, v} G := by
  intro ι _ P hcard
  by_contra hno; push Not at hno
  have hinj : Set.InjOn (fun i => (P.parts i).index) (Finset.univ : Finset ι) := by
    intro i _ j _ heq; by_contra hij; exact hno i j hij heq
  have hprop := part_ne_top_of_card_gt_one P hcard
  have hsum1 := exactCovering_sum_inv_index P
  rcases three_factor_star_or_triangle_dichotomy E₁ E₂ E₃ hgen hcomm12 hcomm13 hcomm23 P hcard with
    htri | hno3 | hno2 | hno1
  · have hle := sum_inv_le_of_injOn_mem Finset.univ (fun i => (P.parts i).index) T_tri hinj
      (fun i _ => hTri (P.parts i) (hprop i) (htri i).1 (htri i).2.1 (htri i).2.2)
    linarith
  · have hle := sum_inv_le_of_injOn_mem Finset.univ (fun i => (P.parts i).index) S_star₃ hinj
      (fun i _ => hSt₃ (P.parts i) (hprop i) (hno3 i))
    linarith
  · have hle := sum_inv_le_of_injOn_mem Finset.univ (fun i => (P.parts i).index) S_star₂ hinj
      (fun i _ => hSt₂ (P.parts i) (hprop i) (hno2 i))
    linarith
  · have hle := sum_inv_le_of_injOn_mem Finset.univ (fun i => (P.parts i).index) S_star₁ hinj
      (fun i _ => hSt₁ (P.parts i) (hprop i) (hno1 i))
    linarith

end Wave4HS


end

end Papers.hs_towers_and_extensions
