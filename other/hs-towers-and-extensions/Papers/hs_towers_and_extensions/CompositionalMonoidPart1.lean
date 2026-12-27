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

public import Papers.hs_towers_and_extensions.Wave4CoreEnginesPart2
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Ring


/-!
# CompositionalMonoidPart1
-/
namespace Papers.hs_towers_and_extensions

@[expose] public section

/-
Copyright (c) 2026 Samuil Petkov. Released under CC BY 4.0 / Apache-2.0.
Author: Samuil Petkov (ENS / Universite PSL, Paris).

# Herzog–Schönheim Conjecture (Erdős Problem #274):
# Module 2 (`CompositionalMonoidAndBans`) — Exact Monoid Theory, Structural Bans,
# Kernel-Checked Rational Certificates, & Master Assembly Theorems I–V

100% self-contained against `Wave4CoreEngines` and Mathlib v4.37.0:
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

/-! ## Section 1: Exact `A₅` Multiplicative-Closure Monoid & `Σ_∞(A₅) = 5611 / 5852` -/

/-- Exact proper-index set `Ind*(A₅) = {5, 6, 10, 12, 15, 20, 30, 60}`. -/
def A5IndFinset : Finset ℕ := {5, 6, 10, 12, 15, 20, 30, 60}

/-- Set view of `Ind*(A₅)`. -/
def A5IndSet : Set ℕ := (A5IndFinset : Set ℕ)

/-- Predicate characterizing exponent triples `(a, b, c)` of `2^a * 3^b * 5^c` in `MulClosure
    A5IndSet`. -/
def A5ValidTriple (t : ℕ × ℕ × ℕ) : Prop :=
  t.2.1 ≤ t.1 + t.2.2 ∧ t.1 ≤ 2 * (t.2.1 + t.2.2)

/-- Nontrivial valid exponent triples `(a, b, c) ≠ (0, 0, 0)`. -/
def A5NontrivTriple (t : ℕ × ℕ × ℕ) : Prop :=
  A5ValidTriple t ∧ t ≠ (0, 0, 0)

/-- Unique factorization injectivity for `2^a * 3^b * 5^c`. -/
theorem a5_triple_val_inj :
    Function.Injective (fun t : ℕ × ℕ × ℕ => 2 ^ t.1 * 3 ^ t.2.1 * 5 ^ t.2.2) := by
  rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ heq
  have hf := congrArg Nat.factorization heq
  have hfac : ∀ a b c : ℕ, (2 ^ a * 3 ^ b * 5 ^ c).factorization =
      a • Finsupp.single 2 1 + b • Finsupp.single 3 1 + c • Finsupp.single 5 1 := by
    intro a b c
    rw [Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow,
        Nat.Prime.factorization (by decide : Nat.Prime 2),
        Nat.Prime.factorization (by decide : Nat.Prime 3),
        Nat.Prime.factorization (by decide : Nat.Prime 5)]
  rw [hfac, hfac] at hf
  have h2 := congrArg (fun f : ℕ →₀ ℕ => f 2) hf
  have h3 := congrArg (fun f : ℕ →₀ ℕ => f 3) hf
  have h5 := congrArg (fun f : ℕ →₀ ℕ => f 5) hf
  simp only [add_apply, smul_apply, Finsupp.single_apply, smul_eq_mul] at h2 h3 h5
  norm_num at h2 h3 h5
  exact Prod.ext h2 (Prod.ext h3 h5)

lemma mulClosure_A5_forward {n : ℕ} (h : MulClosure A5IndSet n) :
    ∃ a b c : ℕ, n = 2 ^ a * 3 ^ b * 5 ^ c ∧ b ≤ a + c ∧ a ≤ 2 * (b + c) := by
  induction h with
  | one => exact ⟨0, 0, 0, by norm_num, by omega, by omega⟩
  | base hn =>
    have hm : _ ∈ A5IndFinset := hn
    simp only [A5IndFinset, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, 0, 1, by norm_num, by omega, by omega⟩
    · exact ⟨1, 1, 0, by norm_num, by omega, by omega⟩
    · exact ⟨1, 0, 1, by norm_num, by omega, by omega⟩
    · exact ⟨2, 1, 0, by norm_num, by omega, by omega⟩
    · exact ⟨0, 1, 1, by norm_num, by omega, by omega⟩
    · exact ⟨2, 0, 1, by norm_num, by omega, by omega⟩
    · exact ⟨1, 1, 1, by norm_num, by omega, by omega⟩
    · exact ⟨2, 1, 1, by norm_num, by omega, by omega⟩
  | mul _ _ ih1 ih2 =>
    rcases ih1 with ⟨a₁, b₁, c₁, rfl, h11, h12⟩
    rcases ih2 with ⟨a₂, b₂, c₂, rfl, h21, h22⟩
    refine ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, ?_, by omega, by omega⟩
    rw [pow_add, pow_add, pow_add]; ring

lemma mulClosure_A5_backward :
    ∀ s a b c : ℕ, b + c = s → b ≤ a + c → a ≤ 2 * (b + c) →
      MulClosure A5IndSet (2 ^ a * 3 ^ b * 5 ^ c) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro a b c hs h1 h2
    have hmem : ∀ k : ℕ, k ∈ A5IndFinset → MulClosure A5IndSet k := fun k hk => MulClosure.base hk
    by_cases hs0 : s = 0
    · have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      have hc0 : c = 0 := by omega
      subst ha0; subst hb0; subst hc0
      simpa using MulClosure.one (A := A5IndSet)
    · by_cases hc0 : c = 0
      · subst hc0
        have hb1 : 1 ≤ b := by omega
        by_cases ha_top : a = 2 * b
        · have hsub := ih (b - 1) (by omega) (a - 2) (b - 1) 0 (by omega) (by omega) (by omega)
          have h12 : MulClosure A5IndSet 12 := hmem 12 (by decide)
          have heq : 2 ^ a * 3 ^ b * 5 ^ 0 = 12 * (2 ^ (a - 2) * 3 ^ (b - 1) * 5 ^ 0) := by
            have ha2 : a = (a - 2) + 2 := by omega
            have hb' : b = (b - 1) + 1 := by omega
            conv_lhs => rw [ha2, hb', pow_add, pow_add]
            ring
          rw [heq]; exact MulClosure.mul h12 hsub
        · have hsub := ih (b - 1) (by omega) (a - 1) (b - 1) 0 (by omega) (by omega) (by omega)
          have h6 : MulClosure A5IndSet 6 := hmem 6 (by decide)
          have heq : 2 ^ a * 3 ^ b * 5 ^ 0 = 6 * (2 ^ (a - 1) * 3 ^ (b - 1) * 5 ^ 0) := by
            have ha1 : a = (a - 1) + 1 := by omega
            have hb' : b = (b - 1) + 1 := by omega
            conv_lhs => rw [ha1, hb', pow_add, pow_add]
            ring
          rw [heq]; exact MulClosure.mul h6 hsub
      · by_cases hb0 : b = 0
        · subst hb0
          have hc1 : 1 ≤ c := by omega
          by_cases ha0 : a = 0
          · subst ha0
            have hsub := ih (c - 1) (by omega) 0 0 (c - 1) (by omega) (by omega) (by omega)
            have h5 : MulClosure A5IndSet 5 := hmem 5 (by decide)
            have heq : 2 ^ 0 * 3 ^ 0 * 5 ^ c = 5 * (2 ^ 0 * 3 ^ 0 * 5 ^ (c - 1)) := by
              have hc' : c = (c - 1) + 1 := by omega
              conv_lhs => rw [hc', pow_add]
              ring
            rw [heq]; exact MulClosure.mul h5 hsub
          · by_cases ha1 : a = 1
            · subst ha1
              have hsub := ih (c - 1) (by omega) 0 0 (c - 1) (by omega) (by omega) (by omega)
              have h10 : MulClosure A5IndSet 10 := hmem 10 (by decide)
              have heq : 2 ^ 1 * 3 ^ 0 * 5 ^ c = 10 * (2 ^ 0 * 3 ^ 0 * 5 ^ (c - 1)) := by
                have hc' : c = (c - 1) + 1 := by omega
                conv_lhs => rw [hc', pow_add]
                ring
              rw [heq]; exact MulClosure.mul h10 hsub
            · have hsub := ih (c - 1) (by omega) (a - 2) 0 (c - 1) (by omega) (by omega) (by omega)
              have h20 : MulClosure A5IndSet 20 := hmem 20 (by decide)
              have heq : 2 ^ a * 3 ^ 0 * 5 ^ c = 20 * (2 ^ (a - 2) * 3 ^ 0 * 5 ^ (c - 1)) := by
                have ha2 : a = (a - 2) + 2 := by omega
                have hc' : c = (c - 1) + 1 := by omega
                conv_lhs => rw [ha2, hc', pow_add, pow_add]
                ring
              rw [heq]; exact MulClosure.mul h20 hsub
        · -- Both b ≥ 1 and c ≥ 1
          by_cases ha0 : a = 0
          · subst ha0
            have hsub := ih (b - 1 + (c - 1)) (by omega) 0 (b - 1) (c - 1) rfl (by omega) (by omega)
            have h15 : MulClosure A5IndSet 15 := hmem 15 (by decide)
            have heq : 2 ^ 0 * 3 ^ b * 5 ^ c = 15 * (2 ^ 0 * 3 ^ (b - 1) * 5 ^ (c - 1)) := by
              have hb' : b = (b - 1) + 1 := by omega
              have hc' : c = (c - 1) + 1 := by omega
              conv_lhs => rw [hb', hc', pow_add, pow_add]
              ring
            rw [heq]; exact MulClosure.mul h15 hsub
          · by_cases ha_hi : 2 * (b + c) ≤ a + 2
            · have hsub := ih (b - 1 + c) (by omega) (a - 2) (b - 1) c rfl (by omega) (by omega)
              have h12 : MulClosure A5IndSet 12 := hmem 12 (by decide)
              have heq : 2 ^ a * 3 ^ b * 5 ^ c = 12 * (2 ^ (a - 2) * 3 ^ (b - 1) * 5 ^ c) := by
                have ha2 : a = (a - 2) + 2 := by omega
                have hb' : b = (b - 1) + 1 := by omega
                conv_lhs => rw [ha2, hb', pow_add, pow_add]
                ring
              rw [heq]; exact MulClosure.mul h12 hsub
            · have hsub := ih (b - 1 + c) (by omega) (a - 1) (b - 1) c rfl (by omega) (by omega)
              have h6 : MulClosure A5IndSet 6 := hmem 6 (by decide)
              have heq : 2 ^ a * 3 ^ b * 5 ^ c = 6 * (2 ^ (a - 1) * 3 ^ (b - 1) * 5 ^ c) := by
                have ha1 : a = (a - 1) + 1 := by omega
                have hb' : b = (b - 1) + 1 := by omega
                conv_lhs => rw [ha1, hb', pow_add, pow_add]
                ring
              rw [heq]; exact MulClosure.mul h6 hsub

/-- **Exact `A₅` Monoid Characterization (Natural Form):**
`2^a * 3^b * 5^c ∈ ⟨Ind*(A₅)⟩_mult ∪ {1} ↔ b ≤ a + c ∧ a ≤ 2 * (b + c)`. -/
theorem mem_mulClosure_A5_iff (a b c : ℕ) :
    MulClosure A5IndSet (2 ^ a * 3 ^ b * 5 ^ c) ↔ b ≤ a + c ∧ a ≤ 2 * (b + c) := by
  constructor
  · intro h
    rcases mulClosure_A5_forward h with ⟨a', b', c', heq, h1, h2⟩
    have htrip := a5_triple_val_inj (a₁ := (a, b, c)) (a₂ := (a', b', c')) heq
    have ha : a = a' := congrArg Prod.fst htrip
    have hb : b = b' := congrArg (fun p => p.2.1) htrip
    have hc : c = c' := congrArg (fun p => p.2.2) htrip
    subst ha; subst hb; subst hc
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact mulClosure_A5_backward (b + c) a b c rfl h1 h2

/-- **Exact `A₅` Monoid Characterization (Integer `max` Form):**
`2^a * 3^b * 5^c ∈ ⟨Ind*(A₅)⟩_mult ∪ {1} ↔ max 0 (b - c) ≤ a ∧ a ≤ 2 * (b + c)`. -/
theorem mem_mulClosure_A5_int_iff (a b c : ℕ) :
    MulClosure A5IndSet (2 ^ a * 3 ^ b * 5 ^ c) ↔
      max (0 : ℤ) ((b : ℤ) - (c : ℤ)) ≤ (a : ℤ) ∧ (a : ℤ) ≤ 2 * ((b : ℤ) + (c : ℤ)) := by
  rw [mem_mulClosure_A5_iff]
  omega

/-- Full element characterization of `MulClosure A5IndSet`. -/
theorem mulClosure_A5_iff_exists (n : ℕ) :
    MulClosure A5IndSet n ↔
      ∃ a b c : ℕ, n = 2 ^ a * 3 ^ b * 5 ^ c ∧ b ≤ a + c ∧ a ≤ 2 * (b + c) := by
  constructor
  · exact mulClosure_A5_forward
  · rintro ⟨a, b, c, rfl, h1, h2⟩
    exact (mem_mulClosure_A5_iff a b c).mpr ⟨h1, h2⟩

/-- Exact finite geometric sum `∑_{a = L}^{U} 1 / 2^a = 2 / 2^L - 1 / 2^U` for `L ≤ U`. -/
lemma sum_inv_two_pow_Icc (L U : ℕ) (hLU : L ≤ U) :
    ∑ a ∈ Finset.Icc L U, ((1 : ℝ) / ((2 ^ a : ℕ) : ℝ)) =
      (2 : ℝ) / ((2 ^ L : ℕ) : ℝ) - (1 : ℝ) / ((2 ^ U : ℕ) : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hLU
  induction k with
  | zero =>
    simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
    have hpos : ((2 ^ L : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp; ring
  | succ k ih =>
    have hIcc : Finset.Icc L (L + (k + 1)) = insert (L + k + 1) (Finset.Icc L (L + k)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : L + k + 1 ∉ Finset.Icc L (L + k) := by simp
    rw [hIcc, Finset.sum_insert hnot, ih (by omega)]
    have hpow : (2 ^ (L + k + 1) : ℕ) = 2 * 2 ^ (L + k) := by rw [pow_succ]; ring
    rw [hpow]
    push_cast
    have h1 : (2 : ℝ) ^ (L + k) ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ L ≠ 0 := by positivity
    field_simp; ring

/-- Inner-fiber closed form for every `(b, c) ∈ ℕ × ℕ`:
`∑_{a ∈ [b - c, 2*(b + c)]} 1 / (2^a * 3^b * 5^c) = 2 / (2^(b - c) * 3^b * 5^c) - 1 / (12^b *
20^c)`. -/
lemma a5_fiber_sum_eq (b c : ℕ) :
    ∑ a ∈ Finset.Icc (b - c) (2 * (b + c)),
        ((1 : ℝ) / ((2 ^ a * 3 ^ b * 5 ^ c : ℕ) : ℝ)) =
      (2 : ℝ) / ((2 ^ (b - c) * 3 ^ b * 5 ^ c : ℕ) : ℝ) -
        ((1 : ℝ) / 12) ^ b * ((1 : ℝ) / 20) ^ c := by
  have hle : b - c ≤ 2 * (b + c) := by omega
  have hfac : ∀ a : ℕ, ((1 : ℝ) / ((2 ^ a * 3 ^ b * 5 ^ c : ℕ) : ℝ)) =
      ((1 : ℝ) / ((3 ^ b * 5 ^ c : ℕ) : ℝ)) * ((1 : ℝ) / ((2 ^ a : ℕ) : ℝ)) := by
    intro a; push_cast; ring
  calc ∑ a ∈ Finset.Icc (b - c) (2 * (b + c)), ((1 : ℝ) / ((2 ^ a * 3 ^ b * 5 ^ c : ℕ) : ℝ))
      = ∑ a ∈ Finset.Icc (b - c) (2 * (b + c)),
          ((1 : ℝ) / ((3 ^ b * 5 ^ c : ℕ) : ℝ)) * ((1 : ℝ) / ((2 ^ a : ℕ) : ℝ)) :=
        Finset.sum_congr rfl fun a _ => hfac a
    _ = ((1 : ℝ) / ((3 ^ b * 5 ^ c : ℕ) : ℝ)) *
          ∑ a ∈ Finset.Icc (b - c) (2 * (b + c)), ((1 : ℝ) / ((2 ^ a : ℕ) : ℝ)) :=
        (Finset.mul_sum _ _ _).symm
    _ = ((1 : ℝ) / ((3 ^ b * 5 ^ c : ℕ) : ℝ)) *
          ((2 : ℝ) / ((2 ^ (b - c) : ℕ) : ℝ) - (1 : ℝ) / ((2 ^ (2 * (b + c)) : ℕ) : ℝ)) := by
        rw [sum_inv_two_pow_Icc (b - c) (2 * (b + c)) hle]
    _ = (2 : ℝ) / ((2 ^ (b - c) * 3 ^ b * 5 ^ c : ℕ) : ℝ) -
          ((1 : ℝ) / 12) ^ b * ((1 : ℝ) / 20) ^ c := by
        have h2pow : (2 ^ (2 * (b + c)) : ℕ) = 4 ^ b * 4 ^ c := by
          rw [show 2 * (b + c) = 2 * b + 2 * c by omega, pow_add, pow_mul, pow_mul]
          norm_num
        rw [h2pow]
        push_cast
        have h3 : (3 : ℝ) ^ b ≠ 0 := by positivity
        have h5 : (5 : ℝ) ^ c ≠ 0 := by positivity
        have h4b : (4 : ℝ) ^ b ≠ 0 := by positivity
        have h4c : (4 : ℝ) ^ c ≠ 0 := by positivity
        have h12 : (12 : ℝ) ^ b = (4 : ℝ) ^ b * (3 : ℝ) ^ b := by rw [← mul_pow]; norm_num
        have h20 : (20 : ℝ) ^ c = (4 : ℝ) ^ c * (5 : ℝ) ^ c := by rw [← mul_pow]; norm_num
        rw [one_div_pow, one_div_pow, h12, h20]
        field_simp

lemma hasSum_prod_geom (r₁ r₂ : ℝ) (hr₁ : 0 ≤ r₁) (h1 : r₁ < 1) (hr₂ : 0 ≤ r₂) (h2 : r₂ < 1) :
    HasSum (fun p : ℕ × ℕ => r₁ ^ p.1 * r₂ ^ p.2) ((1 - r₁)⁻¹ * (1 - r₂)⁻¹) := by
  have hs₁ : HasSum (fun n : ℕ => r₁ ^ n) (1 - r₁)⁻¹ :=
    hasSum_geometric_of_abs_lt_one (by rw [abs_of_nonneg hr₁]; exact h1)
  have hs₂ : HasSum (fun n : ℕ => r₂ ^ n) (1 - r₂)⁻¹ :=
    hasSum_geometric_of_abs_lt_one (by rw [abs_of_nonneg hr₂]; exact h2)
  have hsum_prod : Summable (fun p : ℕ × ℕ => r₁ ^ p.1 * r₂ ^ p.2) := by
    rw [summable_prod_of_nonneg (fun p => mul_nonneg (pow_nonneg hr₁ _) (pow_nonneg hr₂ _))]
    refine ⟨fun x => hs₂.summable.mul_left (r₁ ^ x), ?_⟩
    have heq : (fun x : ℕ => ∑' y : ℕ, r₁ ^ x * r₂ ^ y) = (fun x : ℕ => r₁ ^ x * (1 - r₂)⁻¹) := by
      ext x; rw [tsum_mul_left, hs₂.tsum_eq]
    rw [heq]
    exact hs₁.summable.mul_right (1 - r₂)⁻¹
  exact hs₁.mul hs₂ hsum_prod

/-- Exact `HasSum` over `(b, c) : ℕ × ℕ` of the `A₅` fiber sums `= 11463 / 5852`. -/
lemma a5_bc_hasSum :
    HasSum (fun p : ℕ × ℕ =>
      ∑ a ∈ Finset.Icc (p.1 - p.2) (2 * (p.1 + p.2)),
        ((1 : ℝ) / ((2 ^ a * 3 ^ p.1 * 5 ^ p.2 : ℕ) : ℝ))) ((11463 : ℝ) / 5852) := by
  have hterm : (fun p : ℕ × ℕ =>
      ∑ a ∈ Finset.Icc (p.1 - p.2) (2 * (p.1 + p.2)),
        ((1 : ℝ) / ((2 ^ a * 3 ^ p.1 * 5 ^ p.2 : ℕ) : ℝ))) =
      fun p : ℕ × ℕ =>
        (2 : ℝ) / ((2 ^ (p.1 - p.2) * 3 ^ p.1 * 5 ^ p.2 : ℕ) : ℝ) -
          ((1 : ℝ) / 12) ^ p.1 * ((1 : ℝ) / 20) ^ p.2 := by
    ext ⟨b, c⟩; exact a5_fiber_sum_eq b c
  rw [hterm]
  -- Part 2: ∑_{b,c} (1/12)^b * (1/20)^c = 240 / 209
  have hsub_sum : HasSum (fun p : ℕ × ℕ => ((1 : ℝ) / 12) ^ p.1 * ((1 : ℝ) / 20) ^ p.2)
      ((240 : ℝ) / 209) := by
    convert hasSum_prod_geom (1 / 12) (1 / 20) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) using 1
    norm_num
  -- Part 1: split ℕ × ℕ into {b ≤ c} ⊕ {b > c} via explicit bijection (ℕ × ℕ) ⊕ (ℕ × ℕ) ≃ ℕ × ℕ!
  let e : (ℕ × ℕ) ⊕ (ℕ × ℕ) ≃ ℕ × ℕ :=
    { toFun := fun s => match s with
        | Sum.inl (b, k) => (b, b + k)
        | Sum.inr (c, j) => (c + j + 1, c)
      invFun := fun (b, c) => if b ≤ c then Sum.inl (b, c - b) else Sum.inr (c, b - c - 1)
      left_inv := fun s => by
        cases s with
        | inl p =>
          rcases p with ⟨b, k⟩
          dsimp only
          rw [ite_eq_left (by omega : b ≤ b + k)]
          exact congrArg Sum.inl (Prod.ext rfl (by omega))
        | inr p =>
          rcases p with ⟨c, j⟩
          dsimp only
          rw [ite_eq_right (by omega : ¬ c + j + 1 ≤ c)]
          exact congrArg Sum.inr (Prod.ext rfl (by omega))
      right_inv := fun ⟨b, c⟩ => by
        by_cases h : b ≤ c
        · dsimp only; rw [ite_eq_left h]; dsimp only; exact Prod.ext rfl (by omega)
        · dsimp only; rw [ite_eq_right h]; dsimp only; exact Prod.ext (by omega) rfl }
  have hl : HasSum (fun p : ℕ × ℕ => (2 : ℝ) * (((1 : ℝ) / 15) ^ p.1 * ((1 : ℝ) / 5) ^ p.2))
      ((75 : ℝ) / 28) := by
    have h := (hasSum_prod_geom (1 / 15) (1 / 5) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).mul_left 2
    convert h using 1; norm_num
  have hr : HasSum (fun p : ℕ × ℕ => ((1 : ℝ) / 3) * (((1 : ℝ) / 15) ^ p.1 * ((1 : ℝ) / 6) ^ p.2))
      ((3 : ℝ) / 7) := by
    have h := (hasSum_prod_geom (1 / 15) (1 / 6) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).mul_left (1 / 3)
    convert h using 1; norm_num
  have hsum_main : HasSum (fun p : ℕ × ℕ => (2 : ℝ) / ((2 ^ (p.1 - p.2) * 3 ^ p.1 *
    5 ^ p.2 : ℕ) : ℝ))
      ((75 : ℝ) / 28 + (3 : ℝ) / 7) := by
    rw [← e.hasSum_iff]
    let fl : (ℕ × ℕ) ⊕ (ℕ × ℕ) → ℝ := fun s =>
      match s with
      | Sum.inl p => (2 : ℝ) * (((1 : ℝ) / 15) ^ p.1 * ((1 : ℝ) / 5) ^ p.2)
      | Sum.inr _ => 0
    let fr : (ℕ × ℕ) ⊕ (ℕ × ℕ) → ℝ := fun s =>
      match s with
      | Sum.inl _ => 0
      | Sum.inr p => ((1 : ℝ) / 3) * (((1 : ℝ) / 15) ^ p.1 * ((1 : ℝ) / 6) ^ p.2)
    have hfl : HasSum fl ((75 : ℝ) / 28) := by
      have hiff := (Function.Injective.hasSum_iff Sum.inl_injective (f := fl) (a := (75 : ℝ) /
        28) (by
        intro s hs; cases s with
        | inl p => exact absurd ⟨p, rfl⟩ hs
        | inr _ => rfl))
      exact hiff.mp hl
    have hfr : HasSum fr ((3 : ℝ) / 7) := by
      have hiff := (Function.Injective.hasSum_iff Sum.inr_injective (f := fr) (a := (3 : ℝ) / 7) (by
        intro s hs; cases s with
        | inl _ => rfl
        | inr p => exact absurd ⟨p, rfl⟩ hs))
      exact hiff.mp hr
    have hcomp : ((fun p : ℕ × ℕ => (2 : ℝ) / ((2 ^ (p.1 - p.2) * 3 ^ p.1 *
      5 ^ p.2 : ℕ) : ℝ)) ∘ e) =
        fun s => fl s + fr s := by
      funext s
      cases s with
      | inl p =>
        rcases p with ⟨b, k⟩
        simp only [Function.comp_apply, e, Equiv.coe_fn_mk, fl, fr, add_zero]
        have hsub0 : b - (b + k) = 0 := by omega
        rw [hsub0, pow_zero, one_mul, pow_add]
        push_cast
        have h15 : (15 : ℝ) ^ b = (3 : ℝ) ^ b * (5 : ℝ) ^ b := by rw [← mul_pow]; norm_num
        rw [one_div_pow, one_div_pow, h15]
        have : (3 : ℝ) ^ b ≠ 0 := by positivity
        have : (5 : ℝ) ^ b ≠ 0 := by positivity
        have : (5 : ℝ) ^ k ≠ 0 := by positivity
        field_simp
      | inr p =>
        rcases p with ⟨c, j⟩
        simp only [Function.comp_apply, e, Equiv.coe_fn_mk, fl, fr, zero_add]
        have h1 : 2 ^ (c + j + 1 - c) = 2 ^ j * 2 := by
          rw [show c + j + 1 - c = j + 1 by omega, pow_succ]
        have h2 : 3 ^ (c + j + 1) = 3 ^ c * 3 ^ j * 3 := by
          rw [pow_succ, pow_add]
        rw [h1, h2]
        push_cast
        have h15 : (15 : ℝ) ^ c = (3 : ℝ) ^ c * (5 : ℝ) ^ c := by rw [← mul_pow]; norm_num
        have h6 : (6 : ℝ) ^ j = (2 : ℝ) ^ j * (3 : ℝ) ^ j := by rw [← mul_pow]; norm_num
        rw [one_div_pow, one_div_pow, h15, h6]
        have : (2 : ℝ) ^ j ≠ 0 := by positivity
        have : (3 : ℝ) ^ j ≠ 0 := by positivity
        have : (3 : ℝ) ^ c ≠ 0 := by positivity
        have : (5 : ℝ) ^ c ≠ 0 := by positivity
        field_simp
    rw [hcomp]
    exact hfl.add hfr
  convert hsum_main.sub hsub_sum using 1
  norm_num

/-- **Exact `HasSum` over all valid `A₅` triples `(a, b, c)`: `1 + Σ_∞(A₅) = 11463 / 5852`.** -/
theorem a5_all_triples_hasSum :
    HasSum (fun t : {t : ℕ × ℕ × ℕ // A5ValidTriple t} =>
      (1 : ℝ) / ((2 ^ t.val.1 * 3 ^ t.val.2.1 * 5 ^ t.val.2.2 : ℕ) : ℝ)) ((11463 : ℝ) / 5852) := by
  let S_fib : (ℕ × ℕ) → Type := fun p => {a : ℕ // a ∈ Finset.Icc (p.1 - p.2) (2 * (p.1 + p.2))}
  let : ∀ p : ℕ × ℕ, Fintype (S_fib p) := fun p => Finset.Subtype.fintype _
  let e : (Σ p : ℕ × ℕ, S_fib p) ≃ {t : ℕ × ℕ × ℕ // A5ValidTriple t} :=
    { toFun := fun ⟨⟨b, c⟩, ⟨a, ha⟩⟩ =>
        ⟨(a, b, c), by
          rw [Finset.mem_Icc] at ha
          exact ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
      invFun := fun ⟨⟨a, b, c⟩, ht⟩ =>
        ⟨(b, c), ⟨a, Finset.mem_Icc.mpr ⟨by have h1 := ht.1; dsimp only at h1; omega, ht.2⟩⟩⟩
      left_inv := fun ⟨⟨b, c⟩, ⟨a, ha⟩⟩ => rfl
      right_inv := fun ⟨⟨a, b, c⟩, ht⟩ => rfl }
  rw [← e.hasSum_iff]
  have hf_nonneg : ∀ x : Σ p : ℕ × ℕ, S_fib p,
      0 ≤ (1 : ℝ) / ((2 ^ (e x).val.1 * 3 ^ (e x).val.2.1 *
        5 ^ (e x).val.2.2 : ℕ) : ℝ) := fun _ => by positivity
  have hfib_has : ∀ p : ℕ × ℕ,
      HasSum (fun a : S_fib p => (1 : ℝ) / ((2 ^ a.val * 3 ^ p.1 * 5 ^ p.2 : ℕ) : ℝ))
        (∑ a ∈ Finset.Icc (p.1 - p.2) (2 * (p.1 + p.2)),
          (1 : ℝ) / ((2 ^ a * 3 ^ p.1 * 5 ^ p.2 : ℕ) : ℝ)) := by
    intro p
    have h := hasSum_fintype (fun a : S_fib p => (1 : ℝ) / ((2 ^ a.val * 3 ^ p.1 *
      5 ^ p.2 : ℕ) : ℝ))
    have hsum_eq : (∑ a : S_fib p, (1 : ℝ) / ((2 ^ a.val * 3 ^ p.1 * 5 ^ p.2 : ℕ) : ℝ)) =
        ∑ a ∈ Finset.Icc (p.1 - p.2) (2 * (p.1 + p.2)),
          (1 : ℝ) / ((2 ^ a * 3 ^ p.1 * 5 ^ p.2 : ℕ) : ℝ) :=
      Finset.sum_coe_sort (Finset.Icc (p.1 - p.2) (2 * (p.1 + p.2)))
        (fun a => (1 : ℝ) / ((2 ^ a * 3 ^ p.1 * 5 ^ p.2 : ℕ) : ℝ))
    rwa [hsum_eq] at h
  have hsumm : Summable (fun x : Σ p : ℕ × ℕ, S_fib p =>
      (1 : ℝ) / ((2 ^ (e x).val.1 * 3 ^ (e x).val.2.1 * 5 ^ (e x).val.2.2 : ℕ) : ℝ)) := by
    rw [summable_sigma_of_nonneg hf_nonneg]
    refine ⟨fun p => (hfib_has p).summable, ?_⟩
    have hts : (fun p : ℕ × ℕ => ∑' a : S_fib p,
        (1 : ℝ) / ((2 ^ (e ⟨p, a⟩).val.1 * 3 ^ (e ⟨p, a⟩).val.2.1 * 5 ^ (e ⟨p, a⟩).val.2.2 : ℕ) :
        ℝ)) =
        fun p : ℕ × ℕ => ∑ a ∈ Finset.Icc (p.1 - p.2) (2 * (p.1 + p.2)),
          (1 : ℝ) / ((2 ^ a * 3 ^ p.1 * 5 ^ p.2 : ℕ) : ℝ) := by
      ext p; exact (hfib_has p).tsum_eq
    rw [hts]
    exact a5_bc_hasSum.summable
  have hts_sig := hsumm.tsum_sigma
  have hts_eq : ∑' x : Σ p : ℕ × ℕ, S_fib p,
      (1 : ℝ) / ((2 ^ (e x).val.1 * 3 ^ (e x).val.2.1 * 5 ^ (e x).val.2.2 : ℕ) : ℝ) =
      (11463 : ℝ) / 5852 := by
    rw [hts_sig]
    have hcongr : (fun p : ℕ × ℕ => ∑' a : S_fib p,
        (1 : ℝ) / ((2 ^ (e ⟨p, a⟩).val.1 * 3 ^ (e ⟨p, a⟩).val.2.1 * 5 ^ (e ⟨p, a⟩).val.2.2 : ℕ) :
        ℝ)) =
        fun p : ℕ × ℕ => ∑ a ∈ Finset.Icc (p.1 - p.2) (2 * (p.1 + p.2)),
          (1 : ℝ) / ((2 ^ a * 3 ^ p.1 * 5 ^ p.2 : ℕ) : ℝ) := by
      ext p; exact (hfib_has p).tsum_eq
    rw [hcongr]
    exact a5_bc_hasSum.tsum_eq
  rw [← hts_eq]
  exact hsumm.hasSum

/-- **THEOREM (Exact `A₅` Compositional Constant `Σ_∞(A₅) = 5611 / 5852`):**
The infinite reciprocal sum over all nontrivial elements of `⟨Ind*(A₅)⟩_mult` converges to
exactly `5611 / 5852`. -/
theorem a5_sigma_infty_hasSum :
    HasSum (fun t : {t : ℕ × ℕ × ℕ // A5NontrivTriple t} =>
      (1 : ℝ) / ((2 ^ t.val.1 * 3 ^ t.val.2.1 * 5 ^ t.val.2.2 : ℕ) : ℝ)) ((5611 : ℝ) / 5852) := by
  let t0 : {t : ℕ × ℕ × ℕ // A5ValidTriple t} := ⟨(0, 0, 0), by simp [A5ValidTriple]⟩
  let incl : {t : ℕ × ℕ × ℕ // A5NontrivTriple t} → {t : ℕ × ℕ × ℕ // A5ValidTriple t} :=
    fun t => ⟨t.val, t.property.1⟩
  have hinj : Function.Injective incl := fun a b h =>
    Subtype.ext (congrArg (fun x : {t : ℕ × ℕ × ℕ // A5ValidTriple t} => x.val) h)
  let g : {t : ℕ × ℕ × ℕ // A5ValidTriple t} → ℝ :=
    fun t => if t = t0 then 0 else (1 : ℝ) / ((2 ^ t.val.1 * 3 ^ t.val.2.1 * 5 ^ t.val.2.2 : ℕ) : ℝ)
  have hg_sub : g = fun t => (1 : ℝ) / ((2 ^ t.val.1 * 3 ^ t.val.2.1 * 5 ^ t.val.2.2 : ℕ) : ℝ) -
      (if t = t0 then (1 : ℝ) else 0) := by
    funext t
    by_cases ht : t = t0
    · subst ht; simp [g, t0]
    · simp [g, ht]
  have hg_has : HasSum g ((5611 : ℝ) / 5852) := by
    rw [hg_sub]
    convert a5_all_triples_hasSum.sub (hasSum_ite_eq t0 (1 : ℝ)) using 1
    norm_num
  have hiff := Function.Injective.hasSum_iff hinj (f := g) (a := (5611 : ℝ) / 5852) (by
    intro t ht
    by_cases h0 : t = t0
    · simp [g, h0]
    · exfalso; apply ht
      exact ⟨⟨t.val, ⟨t.property, fun heq => h0 (Subtype.ext heq)⟩⟩, rfl⟩)
  have hcomp : g ∘ incl = fun t : {t : ℕ × ℕ × ℕ // A5NontrivTriple t} =>
      (1 : ℝ) / ((2 ^ t.val.1 * 3 ^ t.val.2.1 * 5 ^ t.val.2.2 : ℕ) : ℝ) := by
    funext t
    have hne : incl t ≠ t0 := fun h => t.property.2 (congrArg Subtype.val h)
    simp [g, incl, hne]
  rw [← hcomp]
  exact hiff.mpr hg_has

/-- `tsum` form of `Σ_∞(A₅) = 5611 / 5852`. -/
theorem a5_sigma_infty_tsum :
    (∑' t : {t : ℕ × ℕ × ℕ // A5NontrivTriple t},
      (1 : ℝ) / ((2 ^ t.val.1 * 3 ^ t.val.2.1 * 5 ^ t.val.2.2 : ℕ) : ℝ)) = (5611 : ℝ) / 5852 :=
  a5_sigma_infty_hasSum.tsum_eq

/-- Strict rational inequality `5611 / 5852 < 1`. -/
theorem a5_sigma_infty_lt_one : (5611 : ℚ) / 5852 < 1 := by norm_num

/-- **Pure-`ℚ` Finite-Subset Bound (`< 5611 / 5852`):**
Every finite set `F` of nontrivial elements of `MulClosure A5IndSet` has reciprocal sum
strictly less than `5611 / 5852`. -/
theorem a5_mulClosure_finite_sum_lt (F : Finset ℕ)
    (hF : ∀ n ∈ F, n ≠ 1 ∧ MulClosure A5IndSet n) :
    ∑ n ∈ F, (1 : ℚ) / (n : ℚ) < (5611 : ℚ) / 5852 := by
  have hcast : ((∑ n ∈ F, (1 : ℚ) / (n : ℚ) : ℚ) : ℝ) < (((5611 : ℚ) / 5852 : ℚ) : ℝ) := by
    push_cast
    let f : {t : ℕ × ℕ × ℕ // A5NontrivTriple t} → ℝ :=
      fun t => (1 : ℝ) / ((2 ^ t.val.1 * 3 ^ t.val.2.1 * 5 ^ t.val.2.2 : ℕ) : ℝ)
    have htoTrip : ∀ n : {n : ℕ // n ∈ F}, ∃ t : {t : ℕ × ℕ × ℕ // A5NontrivTriple t},
        2 ^ t.val.1 * 3 ^ t.val.2.1 * 5 ^ t.val.2.2 = n.val := by
      intro ⟨n, hn⟩
      rcases hF n hn with ⟨hne1, hmc⟩
      rcases (mulClosure_A5_iff_exists n).mp hmc with ⟨a, b, c, rfl, h1, h2⟩
      have hne0 : (a, b, c) ≠ (0, 0, 0) := by
        intro h0
        have ha : a = 0 := congrArg Prod.fst h0
        have hb : b = 0 := congrArg (fun p => p.2.1) h0
        have hc : c = 0 := congrArg (fun p => p.2.2) h0
        subst ha; subst hb; subst hc
        exact hne1 (by norm_num)
      exact ⟨⟨(a, b, c), ⟨⟨h1, h2⟩, hne0⟩⟩, rfl⟩
    choose g hg using htoTrip
    have hginj : Function.Injective g := by
      intro x y hxy
      apply Subtype.ext
      rw [← hg x, ← hg y, hxy]
    let F' : Finset {t : ℕ × ℕ × ℕ // A5NontrivTriple t} := F.attach.image g
    have hsum_eq : ∑ n ∈ F, (1 : ℝ) / (n : ℝ) = ∑ t ∈ F', f t := by
      rw [← Finset.sum_attach F (fun n => (1 : ℝ) / (n : ℝ)),
          Finset.sum_image (fun x _ y _ h => hginj h)]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [f, hg x]
    rw [hsum_eq]
    -- Pick a witness triple `(0, 0, F.sup id + 1)` outside `F'`
    let c0 : ℕ := F.sup id + 1
    let t_extra : {t : ℕ × ℕ × ℕ // A5NontrivTriple t} :=
      ⟨(0, 0, c0), ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, by simp [c0]⟩⟩
    have hnot : t_extra ∉ F' := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨x, hx, hgx⟩
      have hval : 5 ^ c0 = x.val := by
        have := congrArg (fun t : {t : ℕ × ℕ × ℕ // A5NontrivTriple t} =>
          2 ^ t.val.1 * 3 ^ t.val.2.1 * 5 ^ t.val.2.2) hgx
        simpa [t_extra, hg x] using this.symm
      have hle : x.val ≤ F.sup id := Finset.le_sup (f := id) x.property
      have hgt : F.sup id < 5 ^ c0 := by
        calc F.sup id < c0 := by omega
          _ < 5 ^ c0 := Nat.lt_pow_self (by decide : 1 < 5)
      omega
    have hpos_extra : 0 < f t_extra := by simp only [f]; positivity
    have hsumm : Summable f := a5_sigma_infty_hasSum.summable
    have hle_ins : ∑ t ∈ insert t_extra F', f t ≤ ∑' t, f t :=
      hsumm.sum_le_tsum (insert t_extra F') (fun t _ => by simp only [f]; positivity)
    rw [Finset.sum_insert hnot, a5_sigma_infty_tsum] at hle_ins
    linarith
  exact_mod_cast hcast

/-- Every finite group `G` whose subgroup indices lie in `MulClosure A5IndSet`
(e.g. arbitrary-length composition towers of `A₅`) satisfies `Σ(G) < 5611 / 5852`. -/
theorem a5_tower_properIndexSum_lt {G : Type*} [Group G] [Finite G]
    (hG : ∀ H : Subgroup G, MulClosure A5IndSet H.index) :
    properIndexSum G < (5611 : ℚ) / 5852 :=
  properIndexSum_lt_of_mulClosure A5IndSet (5611 / 5852) hG a5_mulClosure_finite_sum_lt

/-- Every finite group `G` whose subgroup indices lie in `MulClosure A5IndSet` satisfies HS! -/
theorem a5_tower_HS.{u, v} {G : Type u} [Group G] [Finite G]
    (hG : ∀ H : Subgroup G, MulClosure A5IndSet H.index) :
    SatisfiesHS.{u, v} G :=
  satisfiesHS_of_properIndexSum_lt_one (lt_trans (a5_tower_properIndexSum_lt hG)
  a5_sigma_infty_lt_one)

/-! ## Section 2: Exact Structural Bans (`A₅`, `A₆`, `S₆`, Order-12 `r = 4`, & 3-Fold Central
Products) -/

/-- Coprime `(5, 6)`-ban in any finite group (used for `A₅`, `SL₂(5)`, `S₅`, `ASL₂(4)`, `AΓL₂(4)`).
-/
theorem a5_five_six_ban {G : Type*} [Group G] [Finite G]
    (H K : Subgroup G) (hH : H.index = 5) (hK : K.index = 6) :
    ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, h * k = g :=
  coprime_index_mul_univ H K (by rw [hH, hK]; decide)

lemma a5_five_six_coset_inter {G : Type*} [Group G] [Finite G]
    (H K : Subgroup G) (hH : H.index = 5) (hK : K.index = 6) (a b : G) :
    ∃ x : G, x ∈ a • (H : Set G) ∧ x ∈ b • (K : Set G) :=
  coset_inter_nonempty_of_mul_univ H K (a5_five_six_ban H K hH hK) a b

/-- `|A₆| = 360`. -/
theorem alternatingGroup_fin6_card : Nat.card (alternatingGroup (Fin 6)) = 360 := by
  have hS6 : Nat.card (Equiv.Perm (Fin 6)) = 720 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  have h := Subgroup.card_mul_index (alternatingGroup (Fin 6))
  rw [alternatingGroup.index_eq_two, hS6] at h
  omega

lemma perm_fin6_even_no_six_cycle (σ : Equiv.Perm (Fin 6))
    (hsign : Equiv.Perm.sign σ = 1) (hpow6 : ∀ x : Fin 6, (σ ^ 6) x = x)
    (x : Fin 6) (hx1 : σ x ≠ x) (hx2 : σ (σ x) ≠ x) (hx3 : σ (σ (σ x)) ≠ x) : False := by
  let x1 := σ x
  let x2 := σ x1
  let x3 := σ x2
  let x4 := σ x3
  let x5 := σ x4
  have hx6 : σ x5 = x := by
    have := hpow6 x
    simpa [pow_succ, Equiv.Perm.mul_apply, x1, x2, x3, x4, x5] using this
  have h4ne : x4 ≠ x := by
    intro h4
    have : x = x2 := by
      calc x = σ x5 := hx6.symm
        _ = σ (σ x4) := rfl
        _ = σ (σ x) := by rw [h4]
    exact hx2 this.symm
  have h1x : x1 ≠ x := hx1
  have h2x : x2 ≠ x := hx2
  have h3x : x3 ≠ x := hx3
  have h5ne : x5 ≠ x := fun h5 => hx1 ((congrArg σ h5.symm).trans hx6)
  have h12 : x1 ≠ x2 := fun h => hx1 (σ.injective h).symm
  have h13 : x1 ≠ x3 := fun h => hx2 (σ.injective h).symm
  have h14 : x1 ≠ x4 := fun h => hx3 (σ.injective h).symm
  have h15 : x1 ≠ x5 := fun h => h4ne (σ.injective h).symm
  have h23 : x2 ≠ x3 := fun h => h12 (σ.injective h)
  have h24 : x2 ≠ x4 := fun h => h13 (σ.injective h)
  have h25 : x2 ≠ x5 := fun h => h14 (σ.injective h)
  have h34 : x3 ≠ x4 := fun h => h23 (σ.injective h)
  have h35 : x3 ≠ x5 := fun h => h24 (σ.injective h)
  have h45 : x4 ≠ x5 := fun h => h34 (σ.injective h)
  have huniv : ({x, x1, x2, x3, x4, x5} : Finset (Fin 6)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Fintype.card_fin, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h45]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h34, h35⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h23, h24, h25⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13, h14, h15⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h1x.symm, h2x.symm, h3x.symm, h4ne.symm, h5ne.symm⟩
  have hgeq : σ = Equiv.swap x x5 * Equiv.swap x x4 * Equiv.swap x x3 *
      Equiv.swap x x2 * Equiv.swap x x1 := by
    refine Equiv.ext fun y => ?_
    have hy : y ∈ ({x, x1, x2, x3, x4, x5} : Finset (Fin 6)) := by
      rw [huniv]; exact Finset.mem_univ y
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with hy | hy | hy | hy | hy | hy
    · rw [hy]; simp only [Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1x h12,
          Equiv.swap_apply_of_ne_of_ne h1x h13, Equiv.swap_apply_of_ne_of_ne h1x h14,
          Equiv.swap_apply_of_ne_of_ne h1x h15]
    · rw [hy]; simp only [Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_right, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h2x h23,
          Equiv.swap_apply_of_ne_of_ne h2x h24, Equiv.swap_apply_of_ne_of_ne h2x h25]
    · rw [hy]; simp only [Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne h2x h12.symm, Equiv.swap_apply_right, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne h3x h34, Equiv.swap_apply_of_ne_of_ne h3x h35]
    · rw [hy]; simp only [Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne h3x h13.symm, Equiv.swap_apply_of_ne_of_ne h3x h23.symm,
          Equiv.swap_apply_right, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h4ne h45]
    · rw [hy]; simp only [Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne h4ne h14.symm, Equiv.swap_apply_of_ne_of_ne h4ne h24.symm,
          Equiv.swap_apply_of_ne_of_ne h4ne h34.symm, Equiv.swap_apply_right, Equiv.swap_apply_left]
    · rw [hy]; simp only [Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne h5ne h15.symm, Equiv.swap_apply_of_ne_of_ne h5ne h25.symm,
          Equiv.swap_apply_of_ne_of_ne h5ne h35.symm, Equiv.swap_apply_of_ne_of_ne h5ne h45.symm,
          Equiv.swap_apply_right, hx6]
  rw [hgeq, map_mul, map_mul, map_mul, map_mul,
      Equiv.Perm.sign_swap h5ne.symm, Equiv.Perm.sign_swap h4ne.symm,
      Equiv.Perm.sign_swap hx3.symm, Equiv.Perm.sign_swap hx2.symm,
      Equiv.Perm.sign_swap hx1.symm] at hsign
  norm_num at hsign

lemma perm_fin6_even_no_three_two (σ : Equiv.Perm (Fin 6))
    (hsign : Equiv.Perm.sign σ = 1) (a u : Fin 6)
    (ha1 : σ a ≠ a) (ha2 : σ (σ a) ≠ a) (ha3 : σ (σ (σ a)) = a)
    (hu1 : σ u ≠ u) (hu2 : σ (σ u) = u) (hu3 : σ (σ (σ u)) ≠ u) : False := by
  let a1 := σ a
  let a2 := σ a1
  let u1 := σ u
  have ha1a : a1 ≠ a := ha1
  have ha2a : a2 ≠ a := ha2
  have hu1u : u1 ≠ u := hu1
  have ha12 : a1 ≠ a2 := fun h => ha1 (σ.injective h).symm
  have hua : u ≠ a := fun h => hu3 (h ▸ ha3)
  have hua1 : u ≠ a1 := fun h => hu3 (by rw [h]; change σ (σ (σ (σ a))) = σ a; rw [ha3])
  have hua2 : u ≠ a2 := fun h => hu3 (by rw [h]; change σ (σ (σ (σ (σ a)))) = σ (σ a); rw [ha3])
  have hu1a : u1 ≠ a := fun h => hua2 (σ.injective (h.trans ha3.symm))
  have hu1a1 : u1 ≠ a1 := fun h => hua (σ.injective h)
  have hu1a2 : u1 ≠ a2 := fun h => hua1 (σ.injective h)
  have hcard5 : ({a, a1, a2, u, u1} : Finset (Fin 6)).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_pair hu1u.symm]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hua2.symm, hu1a2.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ha12, hua1.symm,
      hu1a1.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ha1a.symm, ha2a.symm,
      hua.symm, hu1a.symm⟩
  have hcomp : (Finset.univ \ ({a, a1, a2, u, u1} : Finset (Fin 6))).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, hcard5]
  rcases Finset.card_eq_one.mp hcomp with ⟨z, hz_eq⟩
  have hz_not : z ∉ ({a, a1, a2, u, u1} : Finset (Fin 6)) :=
    (Finset.mem_sdiff.mp (hz_eq ▸ Finset.mem_singleton_self z)).2
  have hza : z ≠ a := fun h => hz_not (by simp [h])
  have hza1 : z ≠ a1 := fun h => hz_not (by simp [h])
  have hza2 : z ≠ a2 := fun h => hz_not (by simp [h])
  have hzu : z ≠ u := fun h => hz_not (by simp [h])
  have hzu1 : z ≠ u1 := fun h => hz_not (by simp [h])
  have hgz : σ z = z := by
    have hgz_not : σ z ∉ ({a, a1, a2, u, u1} : Finset (Fin 6)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hza2 (σ.injective (h.trans ha3.symm)),
             fun h => hza (σ.injective h),
             fun h => hza1 (σ.injective h),
             fun h => hzu1 (σ.injective (h.trans hu2.symm)),
             fun h => hzu (σ.injective h)⟩
    exact Finset.mem_singleton.mp (hz_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hgz_not⟩)
  have huniv : ({a, a1, a2, u, u1, z} : Finset (Fin 6)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Fintype.card_fin, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hzu1.symm]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hu1u.symm, hzu.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hua2.symm, hu1a2.symm,
      hza2.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ha12, hua1.symm,
      hu1a1.symm, hza1.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ha1a.symm, ha2a.symm, hua.symm, hu1a.symm, hza.symm⟩
  have hgeq : σ = Equiv.swap a a2 * Equiv.swap a a1 * Equiv.swap u u1 := by
    refine Equiv.ext fun y => ?_
    have hy : y ∈ ({a, a1, a2, u, u1, z} : Finset (Fin 6)) := by rw [huniv]; exact Finset.mem_univ y
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with hy | hy | hy | hy | hy | hy
    · rw [hy]; simp only [Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne hua.symm hu1a.symm, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne ha1a ha12]
    · rw [hy]; simp only [Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne hua1.symm hu1a1.symm, Equiv.swap_apply_right,
        Equiv.swap_apply_left]
    · rw [hy]; simp only [Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne hua2.symm hu1a2.symm,
          Equiv.swap_apply_of_ne_of_ne ha2a ha12.symm, Equiv.swap_apply_right, ha3]
    · rw [hy]; simp only [Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hu1a hu1a1,
          Equiv.swap_apply_of_ne_of_ne hu1a hu1a2]
    · rw [hy]; simp only [Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hua hua1,
          Equiv.swap_apply_of_ne_of_ne hua hua2, hu2]
    · rw [hy]; simp only [Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne hzu hzu1, Equiv.swap_apply_of_ne_of_ne hza hza1,
          Equiv.swap_apply_of_ne_of_ne hza hza2, hgz]
  rw [hgeq, map_mul, map_mul, Equiv.Perm.sign_swap ha2.symm,
      Equiv.Perm.sign_swap ha1.symm, Equiv.Perm.sign_swap hu1.symm] at hsign
  norm_num at hsign

/-- Pure-algebra proof that `A₆` contains NO element of order `6`. -/
theorem a6_no_order_six (g : alternatingGroup (Fin 6)) : orderOf g ≠ 6 := by
  intro hord
  have hsign : Equiv.Perm.sign g.val = 1 := Equiv.Perm.mem_alternatingGroup.mp g.property
  have hg6 : g ^ 6 = 1 :=
    (congrArg (g ^ ·) hord.symm).trans (pow_orderOf_eq_one g)
  have hg2 : g ^ 2 ≠ 1 := by
    intro h2
    have hdvd : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one h2
    rw [hord] at hdvd; omega
  have hg3 : g ^ 3 ≠ 1 := by
    intro h3
    have hdvd : orderOf g ∣ 3 := orderOf_dvd_of_pow_eq_one h3
    rw [hord] at hdvd; omega
  have hpow6 : ∀ x : Fin 6, (g.val ^ 6) x = x := fun x =>
    congrArg (fun p : alternatingGroup (Fin 6) => p.val x) hg6
  have hex_a : ∃ a : Fin 6, g.val (g.val a) ≠ a := by
    by_contra hall; push Not at hall
    apply hg2; apply Subtype.ext; refine Equiv.ext fun x => ?_
    change (g.val * g.val) x = x; exact hall x
  have hex_u : ∃ u : Fin 6, g.val (g.val (g.val u)) ≠ u := by
    by_contra hall; push Not at hall
    apply hg3; apply Subtype.ext; refine Equiv.ext fun x => ?_
    change (g.val * (g.val * g.val)) x = x; exact hall x
  obtain ⟨a, ha2⟩ := hex_a
  obtain ⟨u, hu3⟩ := hex_u
  have ha1 : g.val a ≠ a := fun h => ha2 (by rw [h, h])
  have ha3 : g.val (g.val (g.val a)) = a := by
    by_contra hne; exact perm_fin6_even_no_six_cycle g.val hsign hpow6 a ha1 ha2 hne
  have hu1 : g.val u ≠ u := fun h => hu3 (by rw [h, h, h])
  have hu2 : g.val (g.val u) = u := by
    by_contra hne; exact perm_fin6_even_no_six_cycle g.val hsign hpow6 u hu1 hne hu3
  exact perm_fin6_even_no_three_two g.val hsign a u ha1 ha2 ha3 hu1 hu2 hu3

lemma a6_no_comm_order3_order2 (x y : alternatingGroup (Fin 6))
    (hcomm : Commute x y) (hx : orderOf x = 3) (hy : orderOf y = 2) : False := by
  have h6 : orderOf (x * y) = 6 := by
    rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx, hy]; decide), hx, hy]
  exact a6_no_order_six (x * y) h6

/-- Helper: If `K ≤ A₆` has order `36`, then `K` has NO normal subgroup `R ◁ K` of order `3`. -/
lemma a6_order36_no_normal_order3 (K : Subgroup (alternatingGroup (Fin 6)))
    (hK : Nat.card K = 36) (R : Subgroup K) [R.Normal] (hR : Nat.card R = 3) : False := by
  classical
  -- Action of `K` on `R` by conjugation has kernel `C := C_K(R)` with `[K : C] ∣ |Aut(R)| ≤ 2`
  -- More concretely, `K` acts on `{r : R // r ≠ 1}` (card 2) so `|K ⧸ φ.ker| ∣ 2! = 2`!
  let X := {r : R // r ≠ 1}
  have : Fintype X := inferInstanceAs (Fintype {r : R // r ≠ 1})
  have : DecidableEq X := Classical.decEq X
  have hX2 : Fintype.card X = 2 := by
    have hc := Fintype.card_subtype_compl (fun r : R => r = 1)
    have hc1 : Fintype.card {r : R // r = 1} = 1 := Fintype.card_unique
    have hRf : Fintype.card R = 3 := by rw [← Nat.card_eq_fintype_card]; exact hR
    dsimp [X]; omega
  let conjAut : K →* Equiv.Perm X :=
    { toFun := fun k =>
        { toFun := fun ⟨r, hr⟩ =>
            ⟨⟨k * r.val * k⁻¹, ‹R.Normal›.conj_mem r.val r.property k⟩, by
              intro h1
              apply hr; apply Subtype.ext
              have hval : k * r.val * k⁻¹ = 1 := congrArg Subtype.val h1
              calc r.val = k⁻¹ * (k * r.val * k⁻¹) * k := by group
                _ = k⁻¹ * 1 * k := by rw [hval]
                _ = 1 := by group⟩
          invFun := fun ⟨r, hr⟩ =>
            ⟨⟨k⁻¹ * r.val * k, by simpa using ‹R.Normal›.conj_mem r.val r.property k⁻¹⟩, by
              intro h1
              apply hr; apply Subtype.ext
              have hval : k⁻¹ * r.val * k = 1 := congrArg Subtype.val h1
              calc r.val = k * (k⁻¹ * r.val * k) * k⁻¹ := by group
                _ = k * 1 * k⁻¹ := by rw [hval]
                _ = 1 := by group⟩
          left_inv := fun ⟨r, hr⟩ => by ext; simp [mul_assoc]
          right_inv := fun ⟨r, hr⟩ => by ext; simp [mul_assoc] }
      map_one' := by ext ⟨r, hr⟩; simp
      map_mul' := fun k₁ k₂ => by ext ⟨r, hr⟩; simp [mul_assoc] }
  have hdvd_quot : Nat.card (K ⧸ conjAut.ker) ∣ 2 := by
    have hq : Nat.card (K ⧸ conjAut.ker) = Nat.card conjAut.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange conjAut).toEquiv
    rw [hq]
    have hd := Subgroup.card_subgroup_dvd_card conjAut.range
    have hp2 : Nat.card (Equiv.Perm X) = 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, hX2]; rfl
    rwa [hp2] at hd
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup conjAut.ker
  rw [hK] at hlag
  have h2dvd : 2 ∣ Nat.card conjAut.ker := by
    rcases hdvd_quot with ⟨m, hm⟩
    have hq_pos : 0 < Nat.card (K ⧸ conjAut.ker) := Nat.card_pos
    have hq_le : Nat.card (K ⧸ conjAut.ker) ≤ 2 := Nat.le_of_dvd (by decide) ⟨m, hm⟩
    interval_cases hq : Nat.card (K ⧸ conjAut.ker) <;> omega
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' 2 h2dvd
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 3 (by rw [hR])
  have hx_ne1 : x ≠ 1 := by
    intro h1; rw [h1, orderOf_one] at hx; omega
  have hy_ker : conjAut y.val = 1 := y.property
  have hconj_eq : conjAut y.val ⟨x, hx_ne1⟩ = ⟨x, hx_ne1⟩ := by rw [hy_ker]; rfl
  have hcomm_K : y.val * x.val * y.val⁻¹ = x.val := congrArg (fun p : X => p.val.val) hconj_eq
  have hcomm_A6 : Commute x.val.val y.val.val := by
    change x.val.val * y.val.val = y.val.val * x.val.val
    have hval : y.val.val * x.val.val * y.val.val⁻¹ = x.val.val := congrArg Subtype.val hcomm_K
    calc x.val.val * y.val.val = (y.val.val * x.val.val * y.val.val⁻¹) * y.val.val := by rw [hval]
      _ = y.val.val * x.val.val := by group
  have hox : orderOf x.val.val = 3 := by
    calc orderOf x.val.val = orderOf x.val := Subgroup.orderOf_coe x.val
      _ = orderOf x := Subgroup.orderOf_coe x
      _ = 3 := hx
  have hoy : orderOf y.val.val = 2 := by
    calc orderOf y.val.val = orderOf y.val := Subgroup.orderOf_coe y.val
      _ = orderOf y := Subgroup.orderOf_coe y
      _ = 2 := hy
  exact a6_no_comm_order3_order2 x.val.val y.val.val hcomm_A6 hox hoy

/-- Helper: If `K ≤ A₆` has order `36`, then `K` has NO normal subgroup `V ◁ K` of order `4`. -/
lemma a6_order36_no_normal_order4 (K : Subgroup (alternatingGroup (Fin 6)))
    (hK : Nat.card K = 36) (V : Subgroup K) [V.Normal] (hV : Nat.card V = 4) : False := by
  classical
  let X := {v : V // v ≠ 1}
  have : Fintype X := inferInstanceAs (Fintype {v : V // v ≠ 1})
  have : DecidableEq X := Classical.decEq X
  have hX3 : Fintype.card X = 3 := by
    have hc := Fintype.card_subtype_compl (fun v : V => v = 1)
    have hc1 : Fintype.card {v : V // v = 1} = 1 := Fintype.card_unique
    have hVf : Fintype.card V = 4 := by rw [← Nat.card_eq_fintype_card]; exact hV
    dsimp [X]; omega
  let conjAut : K →* Equiv.Perm X :=
    { toFun := fun k =>
        { toFun := fun ⟨v, hv⟩ =>
            ⟨⟨k * v.val * k⁻¹, ‹V.Normal›.conj_mem v.val v.property k⟩, by
              intro h1; apply hv; apply Subtype.ext
              have hval : k * v.val * k⁻¹ = 1 := congrArg Subtype.val h1
              calc v.val = k⁻¹ * (k * v.val * k⁻¹) * k := by group
                _ = k⁻¹ * 1 * k := by rw [hval]
                _ = 1 := by group⟩
          invFun := fun ⟨v, hv⟩ =>
            ⟨⟨k⁻¹ * v.val * k, by simpa using ‹V.Normal›.conj_mem v.val v.property k⁻¹⟩, by
              intro h1; apply hv; apply Subtype.ext
              have hval : k⁻¹ * v.val * k = 1 := congrArg Subtype.val h1
              calc v.val = k * (k⁻¹ * v.val * k) * k⁻¹ := by group
                _ = k * 1 * k⁻¹ := by rw [hval]
                _ = 1 := by group⟩
          left_inv := fun ⟨v, hv⟩ => by ext; simp [mul_assoc]
          right_inv := fun ⟨v, hv⟩ => by ext; simp [mul_assoc] }
      map_one' := by ext ⟨v, hv⟩; simp
      map_mul' := fun k₁ k₂ => by ext ⟨v, hv⟩; simp [mul_assoc] }
  have hdvd_quot : Nat.card (K ⧸ conjAut.ker) ∣ 6 := by
    have hq : Nat.card (K ⧸ conjAut.ker) = Nat.card conjAut.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange conjAut).toEquiv
    rw [hq]
    have hd := Subgroup.card_subgroup_dvd_card conjAut.range
    have hp6 : Nat.card (Equiv.Perm X) = 6 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, hX3]; rfl
    rwa [hp6] at hd
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup conjAut.ker
  rw [hK] at hlag
  have h3dvd : 3 ∣ Nat.card conjAut.ker := by
    have hq_pos : 0 < Nat.card (K ⧸ conjAut.ker) := Nat.card_pos
    have hq_le : Nat.card (K ⧸ conjAut.ker) ≤ 6 := Nat.le_of_dvd (by decide) hdvd_quot
    interval_cases hq : Nat.card (K ⧸ conjAut.ker) <;> omega
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 3 h3dvd
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' 2 (by rw [hV]; decide)
  have hy_ne1 : y ≠ 1 := by intro h1; rw [h1, orderOf_one] at hy; omega
  have hx_ker : conjAut x.val = 1 := x.property
  have hconj_eq : conjAut x.val ⟨y, hy_ne1⟩ = ⟨y, hy_ne1⟩ := by rw [hx_ker]; rfl
  have hcomm_K : x.val * y.val * x.val⁻¹ = y.val := congrArg (fun p : X => p.val.val) hconj_eq
  have hcomm_A6 : Commute x.val.val y.val.val := by
    change x.val.val * y.val.val = y.val.val * x.val.val
    have hval : x.val.val * y.val.val * x.val.val⁻¹ = y.val.val := congrArg Subtype.val hcomm_K
    calc x.val.val * y.val.val = (x.val.val * y.val.val * x.val.val⁻¹) * x.val.val := by group
      _ = y.val.val * x.val.val := by rw [hval]
  have hox : orderOf x.val.val = 3 := by
    calc orderOf x.val.val = orderOf x.val := Subgroup.orderOf_coe x.val
      _ = orderOf x := Subgroup.orderOf_coe x
      _ = 3 := hx
  have hoy : orderOf y.val.val = 2 := by
    calc orderOf y.val.val = orderOf y.val := Subgroup.orderOf_coe y.val
      _ = orderOf y := Subgroup.orderOf_coe y
      _ = 2 := hy
  exact a6_no_comm_order3_order2 x.val.val y.val.val hcomm_A6 hox hoy

/-- Helper: Any normal subgroup `N ◁ K` with `|N| = p^a * m` (`p ∤ m`) having a unique Sylow
    `p`-subgroup
gives a normal subgroup of `K` of order `p^a`. -/
lemma unique_sylow_normal_in_ambient {K : Type*} [Group K] [Finite K]
    (N : Subgroup K) [N.Normal] (p : ℕ) [hp : Fact p.Prime]
    (huniq : Nat.card (Sylow p N) = 1) :
    ∃ R : Subgroup K, R.Normal ∧ Nat.card R = p ^ (Nat.card N).factorization p := by
  classical
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p N))
  have hP_uniq : ∀ Q : Sylow p N, Q = P := by
    have : Subsingleton (Sylow p N) :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; omega)
    intro Q; exact Subsingleton.elim Q P
  let R : Subgroup K := (P : Subgroup N).map N.subtype
  have hR_card : Nat.card R = p ^ (Nat.card N).factorization p := by
    have h1 : Nat.card R = Nat.card (P : Subgroup N) :=
      Nat.card_congr (Equiv.ofBijective (fun x : (P : Subgroup N) => (⟨x.val.val, ⟨x.val,
        x.property,
        rfl⟩⟩ : R)) ⟨
        fun a b h => Subtype.ext (Subtype.ext (congrArg (fun z : R => z.val) h)),
        fun ⟨y, ⟨z, hz, hyz⟩⟩ => ⟨⟨z, hz⟩, Subtype.ext hyz⟩⟩).symm
    rw [h1]
    exact Sylow.card_eq_multiplicity P
  have hR_norm : R.Normal := by
    constructor
    intro r hr k
    -- Conjugation by `k` induces an automorphism of `N`, mapping `P` to another Sylow `p`-subgroup
    -- of `N`!
    let conjN : N ≃* N :=
      { toFun := fun n => ⟨k * n.val * k⁻¹, ‹N.Normal›.conj_mem n.val n.property k⟩
        invFun := fun n => ⟨k⁻¹ * n.val * k,
          by simpa using ‹N.Normal›.conj_mem n.val n.property k⁻¹⟩
        left_inv := fun n => by ext; simp [mul_assoc]
        right_inv := fun n => by ext; simp [mul_assoc]
        map_mul' := fun a b => by ext; simp [mul_assoc] }
    let Q : Sylow p N := conjN • P
    have hQP : Q = P := hP_uniq Q
    rcases hr with ⟨n, hnP, rfl⟩
    have hkn : conjN n ∈ (P : Subgroup N) := by
      rw [← hQP]
      exact ⟨n, hnP, rfl⟩
    exact ⟨conjN n, hkn, rfl⟩
  exact ⟨R, hR_norm, hR_card⟩

lemma nat_fac_6_3 : (6 : ℕ).factorization 3 = 1 := by
  have h6 : (6 : ℕ) = 2 * 3 := rfl
  rw [h6, Nat.factorization_mul (by decide) (by decide), add_apply,
      (by decide : Nat.Prime 2).factorization, (by decide : Nat.Prime 3).factorization]
  simp

lemma nat_fac_12_3 : (12 : ℕ).factorization 3 = 1 := by
  have h12 : (12 : ℕ) = 2 ^ 2 * 3 := rfl
  rw [h12, Nat.factorization_mul (by decide) (by decide), add_apply,
      Nat.Prime.factorization_pow (by decide : Nat.Prime 2),
      (by decide : Nat.Prime 3).factorization]
  simp

lemma nat_fac_12_2 : (12 : ℕ).factorization 2 = 2 := by
  have h12 : (12 : ℕ) = 2 ^ 2 * 3 := rfl
  rw [h12, Nat.factorization_mul (by decide) (by decide), add_apply,
      Nat.Prime.factorization_pow (by decide : Nat.Prime 2),
      (by decide : Nat.Prime 3).factorization]
  simp

lemma card_sylow_dvd_index {G : Type*} [Group G] [Finite G]
    (p : ℕ) [Fact p.Prime] (P : Sylow p G) :
    Nat.card (Sylow p G) ∣ (P : Subgroup G).index := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hcard_eq : Nat.card (Sylow p G) = (Subgroup.normalizer
    ((P : Subgroup G) : Set G)).index := by
    have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (G := G) P
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at horb
    have htr : MulAction.orbit G P = Set.univ := by
      ext Q; simp only [Set.mem_univ, iff_true]; exact MulAction.exists_smul_eq G P Q
    have hstab : MulAction.stabilizer G P = Subgroup.normalizer ((P : Subgroup G) : Set G) :=
      Sylow.stabilizer_eq_normalizer P
    have h1 : Nat.card (MulAction.orbit G P) = Nat.card (Sylow p G) := by
      rw [htr]; exact Nat.card_congr (Equiv.Set.univ (Sylow p G))
    have h2 : Nat.card (MulAction.stabilizer G P) =
      Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)) := by
      rw [hstab]
    rw [h1, h2] at horb
    have hlag_n := Subgroup.index_mul_card (Subgroup.normalizer ((P : Subgroup G) : Set G))
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (horb.trans hlag_n.symm)
  rw [hcard_eq]
  exact Subgroup.index_dvd_of_le Subgroup.le_normalizer

lemma order12_unique_sylow2_of_four_sylow3 {G : Type*} [Group G] [Finite G]
    (h12 : Nat.card G = 12) (hn3 : Nat.card (Sylow 3 G) = 4) :
    Nat.card (Sylow 2 G) = 1 := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  let ord3 : Finset G :=
    (Finset.univ : Finset (Sylow 3 G)).biUnion fun P =>
      (Finset.univ.filter fun x : G => x ∈ (P : Subgroup G) ∧ x ≠ 1)
  have hdisj : ((Finset.univ : Finset (Sylow 3 G)) : Set (Sylow 3 G)).PairwiseDisjoint
      fun P => Finset.univ.filter fun x : G => x ∈ (P : Subgroup G) ∧ x ≠ 1 := by
    intro P _ Q _ hPQ
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxP hxQ
    rcases (Finset.mem_filter.mp hxP).2 with ⟨hPmem, hx1⟩
    rcases (Finset.mem_filter.mp hxQ).2 with ⟨hQmem, _⟩
    have hP3 : Nat.card (P : Subgroup G) = 3 := by
      rw [Sylow.card_eq_multiplicity, h12, nat_fac_12_3]; norm_num
    have hQ3 : Nat.card (Q : Subgroup G) = 3 := by
      rw [Sylow.card_eq_multiplicity, h12, nat_fac_12_3]; norm_num
    have hI_dvd : Nat.card ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) ∣ 3 := by
      have hd := Subgroup.card_dvd_of_le (inf_le_left : (P : Subgroup G) ⊓ (Q : Subgroup G) ≤ P)
      rwa [hP3] at hd
    have hI_ge2 : 2 ≤ Nat.card ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) := by
      rw [Nat.card_eq_fintype_card]
      have h12ne : (⟨1, ⟨(P : Subgroup G).one_mem, (Q : Subgroup G).one_mem⟩⟩ :
          ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G)) ≠
          ⟨x, ⟨hPmem, hQmem⟩⟩ := fun h => hx1 (congrArg Subtype.val h).symm
      exact Fintype.one_lt_card_iff.mpr ⟨_, _, h12ne⟩
    have hI3 : Nat.card ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) = 3 := by
      have hle3 : Nat.card ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) ≤ 3 :=
        Nat.le_of_dvd (by decide) hI_dvd
      interval_cases hi : Nat.card ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G)
      · exact absurd hI_dvd (by decide)
      · rfl
    have hPeq : ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) = P :=
      Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hI3, hP3])
    have hQeq : ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) = Q :=
      Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hI3, hQ3])
    exact hPQ (Sylow.ext (hPeq.symm.trans hQeq))
  have hcard_each : ∀ P : Sylow 3 G,
      (Finset.univ.filter fun x : G => x ∈ (P : Subgroup G) ∧ x ≠ 1).card = 2 := by
    intro P
    have hP3 : Nat.card (P : Subgroup G) = 3 := by
      rw [Sylow.card_eq_multiplicity, h12, nat_fac_12_3]; norm_num
    have hfilt : (Finset.univ.filter fun x : G => x ∈ (P : Subgroup G)) =
        insert 1 (Finset.univ.filter fun x : G => x ∈ (P : Subgroup G) ∧ x ≠ 1) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hx
        by_cases h1 : x = 1
        · exact Or.inl h1
        · exact Or.inr ⟨hx, h1⟩
      · rintro (rfl | ⟨hx, _⟩)
        · exact (P : Subgroup G).one_mem
        · exact hx
    have h1not : (1 : G) ∉ Finset.univ.filter fun x : G => x ∈ (P : Subgroup G) ∧ x ≠ 1 := by
      simp
    have htot : (Finset.univ.filter fun x : G => x ∈ (P : Subgroup G)).card = 3 := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact hP3
    rw [hfilt, Finset.card_insert_of_notMem h1not] at htot; omega
  have hord3_card : ord3.card = 8 := by
    rw [Finset.card_biUnion hdisj]
    calc ∑ P : Sylow 3 G, (Finset.univ.filter fun x : G => x ∈ (P : Subgroup G) ∧ x ≠ 1).card
        = ∑ _P : Sylow 3 G, 2 := Finset.sum_congr rfl fun P _ => hcard_each P
      _ = Fintype.card (Sylow 3 G) * 2 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = 8 := by rw [← Nat.card_eq_fintype_card, hn3]
  have hsylow2_eq : ∀ S : Sylow 2 G,
      (Finset.univ.filter fun x : G => x ∈ (S : Subgroup G)) = Finset.univ \ ord3 := by
    intro S
    have hS4 : Nat.card (S : Subgroup G) = 4 := by
      rw [Sylow.card_eq_multiplicity, h12, nat_fac_12_2]; norm_num
    have hsub : (Finset.univ.filter fun x : G => x ∈ (S : Subgroup G)) ⊆ Finset.univ \ ord3 := by
      intro x hx
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ x, ?_⟩
      intro hx3
      rcases Finset.mem_biUnion.mp hx3 with ⟨P, _, hxP⟩
      rcases (Finset.mem_filter.mp hxP).2 with ⟨hPmem, hx1⟩
      have hP3 : Nat.card (P : Subgroup G) = 3 := by
        rw [Sylow.card_eq_multiplicity, h12, nat_fac_12_3]; norm_num
      have hdvd3 : orderOf x ∣ 3 := by
        have h := orderOf_dvd_card (x := (⟨x, hPmem⟩ : (P : Subgroup G)))
        rw [← Subgroup.orderOf_coe, ← Nat.card_eq_fintype_card, hP3] at h; exact h
      have hdvd4 : orderOf x ∣ 4 := by
        have h := orderOf_dvd_card (x := (⟨x, (Finset.mem_filter.mp hx).2⟩ : (S : Subgroup G)))
        rw [← Subgroup.orderOf_coe, ← Nat.card_eq_fintype_card, hS4] at h; exact h
      have hdvd1 : orderOf x ∣ 1 := Nat.dvd_gcd hdvd3 hdvd4
      exact hx1 (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd1))
    apply Finset.eq_of_subset_of_card_le hsub
    have hc1 : (Finset.univ.filter fun x : G => x ∈ (S : Subgroup G)).card = 4 := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact hS4
    have hc2 : (Finset.univ \ ord3).card = 4 := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ord3)
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, h12, hord3_card] at this; omega
    omega
  have : Subsingleton (Sylow 2 G) := ⟨fun S₁ S₂ => by
    apply Sylow.ext; ext x
    have h1 := hsylow2_eq S₁
    have h2 := hsylow2_eq S₂
    have heq := h1.trans h2.symm
    have hiff : x ∈ Finset.univ.filter (fun y : G => y ∈ (S₁ : Subgroup G)) ↔
        x ∈ Finset.univ.filter (fun y : G => y ∈ (S₂ : Subgroup G)) := by rw [heq]
    simpa using hiff⟩
  exact Nat.card_unique

/-- **THEOREM (`A₆` `(6, 10)`-Ban on `alternatingGroup (Fin 6)` — Pure Algebra, ZERO
    `native_decide`!):**
For ANY subgroups `H, K ≤ A₆` with `[A₆ : H] = 6` and `[A₆ : K] = 10`, we have `H * K = A₆`! -/
theorem a6_six_ten_ban (H K : Subgroup (alternatingGroup (Fin 6)))
    (hH : H.index = 6) (hK : K.index = 10) :
    ∀ g : alternatingGroup (Fin 6), ∃ h ∈ H, ∃ k ∈ K, h * k = g := by
  classical
  apply mul_univ_of_card_inf_le H K
  rw [hH, hK, alternatingGroup_fin6_card]
  have hcardH : Nat.card H = 60 := by
    have := Subgroup.index_mul_card H; rw [hH, alternatingGroup_fin6_card] at this; omega
  have hcardK : Nat.card K = 36 := by
    have := Subgroup.index_mul_card K; rw [hK, alternatingGroup_fin6_card] at this; omega
  have hdvd60 : Nat.card (H ⊓ K : Subgroup (alternatingGroup (Fin 6))) ∣ 60 :=
    hcardH ▸ Subgroup.card_dvd_of_le inf_le_left
  have hdvd36 : Nat.card (H ⊓ K : Subgroup (alternatingGroup (Fin 6))) ∣ 36 :=
    hcardK ▸ Subgroup.card_dvd_of_le inf_le_right
  have hdvd12 : Nat.card (H ⊓ K : Subgroup (alternatingGroup (Fin 6))) ∣ 12 :=
    Nat.dvd_gcd hdvd60 hdvd36
  by_contra hgt
  have h12 : Nat.card (H ⊓ K : Subgroup (alternatingGroup (Fin 6))) = 12 := by
    have hle12 : Nat.card (H ⊓ K : Subgroup (alternatingGroup (Fin 6))) ≤ 12 :=
      Nat.le_of_dvd (by decide) hdvd12
    have hge7 : 7 ≤ Nat.card (H ⊓ K : Subgroup (alternatingGroup (Fin 6))) := by omega
    interval_cases hm : Nat.card (H ⊓ K : Subgroup (alternatingGroup (Fin 6))) <;>
      first | rfl | exact absurd hdvd12 (by decide)
  -- Set `L = (H ⊓ K).subgroupOf K` (`|L| = 12`, `[K : L] = 3`)
  let L : Subgroup K := (H ⊓ K).subgroupOf K
  have hL_card : Nat.card L = 12 := by
    rw [← h12]
    refine Nat.card_congr
      { toFun := fun x => ⟨x.val.val, x.property⟩
        invFun := fun y => ⟨⟨y.val, y.property.2⟩, y.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hL_idx : L.index = 3 := by
    have := Subgroup.index_mul_card L; rw [hL_card, hcardK] at this; omega
  -- Left-multiplication action `φ : K →* Perm (K ⧸ L)` (`|Perm (K ⧸ L)| = 3! = 6`)
  let φ : K →* Equiv.Perm (K ⧸ L) := MulAction.toPermHom K (K ⧸ L)
  have hker_le : φ.ker ≤ L := by
    intro k hk
    have h1 : k • (QuotientGroup.mk (1 : K) : K ⧸ L) = QuotientGroup.mk (1 : K) := by
      have hk1 : φ k = 1 := hk
      exact congrArg (fun f : Equiv.Perm (K ⧸ L) => f (QuotientGroup.mk (1 : K))) hk1
    have h2 : (QuotientGroup.mk k : K ⧸ L) = QuotientGroup.mk (1 : K) := by
      simpa using h1
    have h3 : k⁻¹ * 1 ∈ L := QuotientGroup.eq.mp h2
    simpa using L.inv_mem h3
  have hker_dvd12 : Nat.card φ.ker ∣ 12 := hL_card ▸ Subgroup.card_dvd_of_le hker_le
  have hquot_dvd6 : Nat.card (K ⧸ φ.ker) ∣ 6 := by
    have hq : Nat.card (K ⧸ φ.ker) = Nat.card φ.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
    rw [hq]
    have hd := Subgroup.card_subgroup_dvd_card φ.range
    have hp6 : Nat.card (Equiv.Perm (K ⧸ L)) = 6 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card,
          ← Subgroup.index_eq_card, hL_idx]; rfl
    rwa [hp6] at hd
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  rw [hcardK] at hlag
  have hker_cases : Nat.card φ.ker = 6 ∨ Nat.card φ.ker = 12 := by
    have hq_le : Nat.card (K ⧸ φ.ker) ≤ 6 := Nat.le_of_dvd (by decide) hquot_dvd6
    have hk_le : Nat.card φ.ker ≤ 12 := Nat.le_of_dvd (by decide) hker_dvd12
    have hq_pos : 0 < Nat.card (K ⧸ φ.ker) := Nat.card_pos
    interval_cases hq : Nat.card (K ⧸ φ.ker) <;> omega
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  rcases hker_cases with h6 | h12_ker
  · -- Case `|φ.ker| = 6`: unique Sylow 3-subgroup `R ◁ K` of order `3` → contradiction!
    have hmod := card_sylow_modEq_one 3 φ.ker
    obtain ⟨P0⟩ := (inferInstance : Nonempty (Sylow 3 φ.ker))
    have hdvd_idx : Nat.card (Sylow 3 φ.ker) ∣ (P0 : Subgroup φ.ker).index :=
      card_sylow_dvd_index 3 P0
    have hP0_card : Nat.card (P0 : Subgroup φ.ker) = 3 := by
      rw [Sylow.card_eq_multiplicity, h6, nat_fac_6_3]; norm_num
    have hP0_idx : (P0 : Subgroup φ.ker).index = 2 := by
      have := Subgroup.index_mul_card (P0 : Subgroup φ.ker); rw [hP0_card, h6] at this; omega
    rw [hP0_idx] at hdvd_idx
    have huniq3 : Nat.card (Sylow 3 φ.ker) = 1 := by
      have hle2 : Nat.card (Sylow 3 φ.ker) ≤ 2 := Nat.le_of_dvd (by decide) hdvd_idx
      have hpos : 0 < Nat.card (Sylow 3 φ.ker) := Nat.card_pos
      have hm1 : Nat.card (Sylow 3 φ.ker) % 3 = 1 := hmod
      omega
    obtain ⟨R, hRnorm, hRcard⟩ := unique_sylow_normal_in_ambient φ.ker 3 huniq3
    have hR3 : Nat.card R = 3 := by rw [hRcard, h6, nat_fac_6_3]; norm_num
    exact a6_order36_no_normal_order3 K hcardK R hR3
  · -- Case `|φ.ker| = 12`: `n₃(φ.ker) ∈ {1, 4}`! Normal order 3 or unique Sylow 2 `V ◁ K`.
    have hmod := card_sylow_modEq_one 3 φ.ker
    obtain ⟨P0⟩ := (inferInstance : Nonempty (Sylow 3 φ.ker))
    have hdvd_idx : Nat.card (Sylow 3 φ.ker) ∣ (P0 : Subgroup φ.ker).index :=
      card_sylow_dvd_index 3 P0
    have hP0_card : Nat.card (P0 : Subgroup φ.ker) = 3 := by
      rw [Sylow.card_eq_multiplicity, h12_ker, nat_fac_12_3]; norm_num
    have hP0_idx : (P0 : Subgroup φ.ker).index = 4 := by
      have := Subgroup.index_mul_card (P0 : Subgroup φ.ker); rw [hP0_card, h12_ker] at this; omega
    rw [hP0_idx] at hdvd_idx
    have hn3_cases : Nat.card (Sylow 3 φ.ker) = 1 ∨ Nat.card (Sylow 3 φ.ker) = 4 := by
      have hle4 : Nat.card (Sylow 3 φ.ker) ≤ 4 := Nat.le_of_dvd (by decide) hdvd_idx
      have hpos : 0 < Nat.card (Sylow 3 φ.ker) := Nat.card_pos
      have hm1 : Nat.card (Sylow 3 φ.ker) % 3 = 1 := hmod
      omega
    rcases hn3_cases with huniq3 | hn3_4
    · obtain ⟨R, hRnorm, hRcard⟩ := unique_sylow_normal_in_ambient φ.ker 3 huniq3
      have hR3 : Nat.card R = 3 := by rw [hRcard, h12_ker, nat_fac_12_3]; norm_num
      exact a6_order36_no_normal_order3 K hcardK R hR3
    · -- `n₃(φ.ker) = 4` ⇒ 8 elements of order 3 ⇒ unique Sylow 2-subgroup `V ◁ K` of order 4!
      have huniq2 : Nat.card (Sylow 2 φ.ker) = 1 :=
        order12_unique_sylow2_of_four_sylow3 h12_ker hn3_4
      obtain ⟨V, hVnorm, hVcard⟩ := unique_sylow_normal_in_ambient φ.ker 2 huniq2
      have hV4 : Nat.card V = 4 := by rw [hVcard, h12_ker, nat_fac_12_2]; norm_num
      exact a6_order36_no_normal_order4 K hcardK V hV4

/-- Coset-intersection form of the `A₆` `(6, 10)`-ban. -/
lemma a6_six_ten_coset_inter (H K : Subgroup (alternatingGroup (Fin 6)))
    (hH : H.index = 6) (hK : K.index = 10) (a b : alternatingGroup (Fin 6)) :
    ∃ x : alternatingGroup (Fin 6), x ∈ a • (H : Set (alternatingGroup (Fin 6))) ∧
      x ∈ b • (K : Set (alternatingGroup (Fin 6))) :=
  coset_inter_nonempty_of_mul_univ H K (a6_six_ten_ban H K hH hK) a b

end Wave4HS

end

end Papers.hs_towers_and_extensions
