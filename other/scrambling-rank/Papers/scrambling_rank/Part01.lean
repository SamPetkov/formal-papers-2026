module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "A Sharp Dimension Dichotomy for Rank-Deficiency Bounds under Random Linear
Scrambling",
Hexagon 2612.01050v1 (29 November 2026), https://hexagonmath.org/2612.01050v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/scrambling-rank-lean/tree/8fa88acc21e33ab0ff116648288bb11fc07ecd5a
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

/-!
# A Sharp Dimension Dichotomy for Rank-Deficiency Bounds under Random Linear Scrambling (Part 1)

Part 1 of 4 of the Lean 4 formalization of Hexagon `2612.01050v1`.
-/

namespace Papers.scrambling_rank

@[expose] public section

namespace SolveAll.LinearScramblingRankDeficiency

open scoped BigOperators Matrix

/-- Field structure on `ZMod 2`. -/
scoped instance instFieldZModTwo : Field (ZMod 2) :=
  { (inferInstance : CommRing (ZMod 2)) with
    inv := id
    exists_pair_ne := ⟨0, 1, by decide⟩
    mul_inv_cancel := fun a ha => by revert a ha; decide
    inv_zero := rfl
    nnqsmul := _
    nnqsmul_def := fun _ _ => rfl
    qsmul := _
    qsmul_def := fun _ _ => rfl }

/-! ### Section 0: Exact Real Base-2 Logarithm (`log2`) and `ZMod 2` Utilities -/

/-- Exact real base-2 logarithm on `(0, ∞)` defined via its Dedekind cut over `ℚ`
(`p / q ≤ log₂ x ↔ 2^p ≤ x^q`), extended by `0` on `x ≤ 0`.
Uniqueness (`log2_unique`) certifies that `log2` agrees identically with the standard
real base-2 logarithm on all of `(0, ∞)`. -/
noncomputable def log2 (x : ℝ) : ℝ :=
  if 0 < x then
    sSup { t : ℝ | ∃ (p : ℤ) (q : ℕ), 0 < q ∧ t = (p : ℝ) / (q : ℝ) ∧ (2 : ℝ) ^ p ≤ x ^ q }
  else 0

lemma two_zpow_pos (z : ℤ) : (0 : ℝ) < (2 : ℝ) ^ z :=
  zpow_pos (by norm_num : (0 : ℝ) < 2) z

lemma two_zpow_nonneg (z : ℤ) : (0 : ℝ) ≤ (2 : ℝ) ^ z :=
  le_of_lt (two_zpow_pos z)

lemma two_zpow_le_iff {a b : ℤ} : ((2 : ℝ) ^ a ≤ (2 : ℝ) ^ b) ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hgt : (2 : ℝ) ^ b < (2 : ℝ) ^ a :=
      zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hlt
    linarith
  · intro h
    exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h

lemma nat_le_two_pow (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    push_cast
    rw [pow_succ]
    linarith

lemma log2_cut_nonempty {x : ℝ} (hx : 0 < x) :
    { t : ℝ | ∃ (p : ℤ) (q : ℕ), 0 < q ∧ t = (p : ℝ) / (q : ℝ) ∧ (2 : ℝ) ^ p ≤ x ^ q }.Nonempty :=
      by
  obtain ⟨N, hN⟩ := exists_nat_gt x⁻¹
  let p : ℤ := -(N : ℤ)
  refine ⟨(p : ℝ) / (1 : ℕ), p, 1, by omega, rfl, ?_⟩
  have h1 : x⁻¹ ≤ (2 : ℝ) ^ N := le_trans (le_of_lt hN) (nat_le_two_pow N)
  have h2 : ((2 : ℝ) ^ N)⁻¹ ≤ x := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    rw [inv_le_comm₀ hpos hx]
    exact h1
  simpa [p, zpow_neg, zpow_natCast] using h2

lemma log2_cut_bddAbove {x : ℝ} (hx : 0 < x) :
    BddAbove { t : ℝ | ∃ (p : ℤ) (q : ℕ), 0 < q ∧ t = (p : ℝ) / (q : ℝ) ∧ (2 : ℝ) ^ p ≤ x ^ q } :=
      by
  obtain ⟨M, hM⟩ := exists_nat_gt x
  refine ⟨(M : ℝ), ?_⟩
  rintro t ⟨p, q, hq, rfl, hpq⟩
  have hxM : x ≤ (2 : ℝ) ^ M := le_trans (le_of_lt hM) (nat_le_two_pow M)
  have hpow : (2 : ℝ) ^ p ≤ (2 : ℝ) ^ ((M * q : ℕ) : ℤ) := by
    calc (2 : ℝ) ^ p ≤ x ^ q := hpq
      _ ≤ ((2 : ℝ) ^ M) ^ q := pow_le_pow_left₀ (le_of_lt hx) hxM q
      _ = (2 : ℝ) ^ (M * q) := by rw [← pow_mul]
      _ = (2 : ℝ) ^ ((M * q : ℕ) : ℤ) := by rw [zpow_natCast]
  have hp_le : p ≤ (M * q : ℕ) := two_zpow_le_iff.mp hpow
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [div_le_iff₀ hqpos]
  have hp_real : (p : ℝ) ≤ ((M * q : ℕ) : ℝ) := by exact_mod_cast hp_le
  simpa [Nat.cast_mul] using hp_real

lemma div_le_log2_of_zpow_le {x : ℝ} (hx : 0 < x) {p : ℤ} {q : ℕ} (hq : 0 < q)
    (h : (2 : ℝ) ^ p ≤ x ^ q) : (p : ℝ) / (q : ℝ) ≤ log2 x := by
  unfold log2
  rw [ite_eq_left hx]
  exact le_csSup (log2_cut_bddAbove hx) ⟨p, q, hq, rfl, h⟩

lemma log2_le_div_of_le_zpow {x : ℝ} (hx : 0 < x) {p : ℤ} {q : ℕ} (hq : 0 < q)
    (h : x ^ q ≤ (2 : ℝ) ^ p) : log2 x ≤ (p : ℝ) / (q : ℝ) := by
  unfold log2
  rw [ite_eq_left hx]
  apply csSup_le (log2_cut_nonempty hx)
  rintro t ⟨p', q', hq', rfl, hpq'⟩
  have h1 : (2 : ℝ) ^ (p' * (q : ℤ)) ≤ (2 : ℝ) ^ (p * (q' : ℤ)) := by
    calc (2 : ℝ) ^ (p' * (q : ℤ))
        = ((2 : ℝ) ^ p') ^ q := by rw [zpow_mul, zpow_natCast]
      _ ≤ (x ^ q') ^ q := pow_le_pow_left₀ (two_zpow_nonneg p') hpq' q
      _ = (x ^ q) ^ q' := by rw [← pow_mul, mul_comm q' q, pow_mul]
      _ ≤ ((2 : ℝ) ^ p) ^ q' := pow_le_pow_left₀ (pow_nonneg (le_of_lt hx) q) h q'
      _ = (2 : ℝ) ^ (p * (q' : ℤ)) := by rw [zpow_mul, zpow_natCast]
  have h2 : p' * (q : ℤ) ≤ p * (q' : ℤ) := two_zpow_le_iff.mp h1
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq'pos : (0 : ℝ) < (q' : ℝ) := Nat.cast_pos.mpr hq'
  rw [div_le_div_iff₀ hq'pos hqpos]
  exact_mod_cast h2

lemma log2_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2 x ≤ log2 y := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  unfold log2
  rw [ite_eq_left hx, ite_eq_left hy]
  apply csSup_le_csSup (log2_cut_bddAbove hy) (log2_cut_nonempty hx)
  rintro t ⟨p, q, hq, rfl, hpq⟩
  exact ⟨p, q, hq, rfl, le_trans hpq (pow_le_pow_left₀ (le_of_lt hx) hxy q)⟩

lemma log2_two_zpow (z : ℤ) : log2 ((2 : ℝ) ^ z) = (z : ℝ) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ z := two_zpow_pos z
  apply le_antisymm
  · have h := log2_le_div_of_le_zpow hpos (p := z) (q := 1) (by omega) (by simp)
    simpa using h
  · have h := div_le_log2_of_zpow_le hpos (p := z) (q := 1) (by omega) (by simp)
    simpa using h

lemma log2_two_pow (n : ℕ) : log2 ((2 : ℝ) ^ n) = (n : ℝ) := by
  simpa [zpow_natCast] using log2_two_zpow (n : ℤ)

lemma log2_one : log2 1 = 0 := by
  simpa using log2_two_zpow 0

lemma log2_two : log2 2 = 1 := by
  simpa using log2_two_zpow 1

lemma exists_zpow_bracket {x : ℝ} (hx : 0 < x) :
    ∃ p : ℤ, (2 : ℝ) ^ p ≤ x ∧ x < (2 : ℝ) ^ (p + 1) := by
  obtain ⟨N, hN⟩ := exists_nat_gt x⁻¹
  obtain ⟨M, hM⟩ := exists_nat_gt x
  have hlow : (2 : ℝ) ^ (-(N : ℤ)) ≤ x := by
    have h1 : x⁻¹ ≤ (2 : ℝ) ^ N := le_trans (le_of_lt hN) (nat_le_two_pow N)
    have h2 : ((2 : ℝ) ^ N)⁻¹ ≤ x := (inv_le_comm₀ (by positivity) hx).mpr h1
    simpa [zpow_neg, zpow_natCast] using h2
  have hhigh : x < (2 : ℝ) ^ (M : ℤ) := by
    calc x < (M : ℝ) := hM
      _ ≤ (2 : ℝ) ^ M := nat_le_two_pow M
      _ = (2 : ℝ) ^ (M : ℤ) := by rw [zpow_natCast]
  have hex : ∀ d : ℕ, (2 : ℝ) ^ (-(N : ℤ)) ≤ x → x < (2 : ℝ) ^ (-(N : ℤ) + (d : ℤ)) →
      ∃ p : ℤ, (2 : ℝ) ^ p ≤ x ∧ x < (2 : ℝ) ^ (p + 1) := by
    intro d
    induction d with
    | zero =>
      intro h1 h2
      rw [Nat.cast_zero, add_zero] at h2
      linarith
    | succ d ih =>
      intro h1 h2
      by_cases hmid : (2 : ℝ) ^ (-(N : ℤ) + (d : ℤ)) ≤ x
      · exact ⟨-(N : ℤ) + (d : ℤ), hmid, by
          simpa [Nat.cast_add, add_assoc] using h2⟩
      · push Not at hmid
        exact ih h1 hmid
  exact hex (N + M) hlow (by
    have heq : -(N : ℤ) + ((N + M : ℕ) : ℤ) = (M : ℤ) := by omega
    rw [heq]
    exact hhigh)

lemma eq_of_abs_le_div {a c : ℝ} (hc : 0 ≤ c)
    (h : ∀ q : ℕ, 0 < q → |a| ≤ c / (q : ℝ)) : a = 0 := by
  by_contra hne
  have ha : 0 < |a| := abs_pos.mpr hne
  obtain ⟨q, hq⟩ := exists_nat_gt (c / |a|)
  have hqpos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    subst hq0
    have : 0 ≤ c / |a| := div_nonneg hc (le_of_lt ha)
    simp at hq
    linarith
  have h1 : |a| ≤ c / (q : ℝ) := h q hqpos
  have h2 : c < |a| * (q : ℝ) := (div_lt_iff₀ ha).mp hq |> fun ht => by linarith
  have h3 : |a| * (q : ℝ) ≤ c := (le_div_iff₀ (Nat.cast_pos.mpr hqpos)).mp h1
  linarith

/-- Multiplicativity `log₂(x * y) = log₂ x + log₂ y` on `(0, ∞)`. -/
theorem log2_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2 (x * y) = log2 x + log2 y := by
  suffices h : log2 (x * y) - (log2 x + log2 y) = 0 by linarith
  apply eq_of_abs_le_div (c := 2) (by norm_num)
  intro q hq
  obtain ⟨p₁, hx1, hx2⟩ := exists_zpow_bracket (pow_pos hx q)
  obtain ⟨p₂, hy1, hy2⟩ := exists_zpow_bracket (pow_pos hy q)
  have hxy1 : (2 : ℝ) ^ (p₁ + p₂) ≤ (x * y) ^ q := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_pow]
    exact mul_le_mul hx1 hy1 (two_zpow_nonneg p₂) (pow_nonneg (le_of_lt hx) q)
  have hxy2 : (x * y) ^ q ≤ (2 : ℝ) ^ (p₁ + p₂ + 2) := by
    have hlt : (x * y) ^ q < (2 : ℝ) ^ (p₁ + 1) * (2 : ℝ) ^ (p₂ + 1) := by
      rw [mul_pow]
      exact mul_lt_mul'' hx2 hy2 (pow_nonneg (le_of_lt hx) q) (pow_nonneg (le_of_lt hy) q)
    have heq : (2 : ℝ) ^ (p₁ + 1) * (2 : ℝ) ^ (p₂ + 1) = (2 : ℝ) ^ (p₁ + p₂ + 2) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; omega
    exact le_of_lt (heq ▸ hlt)
  have hlx1 : (p₁ : ℝ) / q ≤ log2 x := div_le_log2_of_zpow_le hx hq hx1
  have hlx2 : log2 x ≤ ((p₁ + 1 : ℤ) : ℝ) / q := log2_le_div_of_le_zpow hx hq (le_of_lt hx2)
  have hly1 : (p₂ : ℝ) / q ≤ log2 y := div_le_log2_of_zpow_le hy hq hy1
  have hly2 : log2 y ≤ ((p₂ + 1 : ℤ) : ℝ) / q := log2_le_div_of_le_zpow hy hq (le_of_lt hy2)
  have hlxy1 : ((p₁ + p₂ : ℤ) : ℝ) / q ≤ log2 (x * y) :=
    div_le_log2_of_zpow_le (mul_pos hx hy) hq hxy1
  have hlxy2 : log2 (x * y) ≤ ((p₁ + p₂ + 2 : ℤ) : ℝ) / q :=
    log2_le_div_of_le_zpow (mul_pos hx hy) hq hxy2
  push_cast at hlx2 hly2 hlxy1 hlxy2
  rw [abs_le]
  constructor
  · have : ((p₁ + p₂ : ℝ) / q) - ((p₁ + 1 : ℝ) / q + (p₂ + 1 : ℝ) / q) = -(2 / (q : ℝ)) := by
      ring
    linarith
  · have : ((p₁ + p₂ + 2 : ℝ) / q) - ((p₁ : ℝ) / q + (p₂ : ℝ) / q) = 2 / (q : ℝ) := by
      ring
    linarith

/-- Characterization / uniqueness of `log2`: any monotone homomorphism `(ℝ_{>0}, *) → (ℝ, +)`
sending `2 ↦ 1` agrees with `log2` on all of `(0, ∞)`. -/
theorem log2_unique (f : ℝ → ℝ)
    (hmono : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → f x ≤ f y)
    (hmul : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → f (x * y) = f x + f y)
    (htwo : f 2 = 1) : ∀ ⦃x : ℝ⦄, 0 < x → f x = log2 x := by
  have hone : f 1 = 0 := by
    have := hmul (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
    simpa using this
  have hpow : ∀ (x : ℝ), 0 < x → ∀ n : ℕ, f (x ^ n) = (n : ℝ) * f x := by
    intro x hx n
    induction n with
    | zero => simp [hone]
    | succ k ih =>
      rw [pow_succ, hmul (pow_pos hx k) hx, ih]
      push_cast; ring
  have hzpow2 : ∀ z : ℤ, f ((2 : ℝ) ^ z) = (z : ℝ) := by
    intro z
    cases z with
    | ofNat n =>
      change f ((2 : ℝ) ^ (n : ℤ)) = ((n : ℤ) : ℝ)
      rw [zpow_natCast, hpow 2 (by norm_num) n, htwo, mul_one, Int.cast_natCast]
    | negSucc n =>
      have hprod : f ((2 : ℝ) ^ Int.negSucc n * (2 : ℝ) ^ (n + 1)) = f 1 := by
        congr 1
        rw [zpow_negSucc, inv_mul_cancel₀ (by positivity)]
      rw [hmul (two_zpow_pos (Int.negSucc n)) (by positivity),
        hpow 2 (by norm_num) (n + 1), htwo, mul_one, hone] at hprod
      push_cast at hprod ⊢
      linarith
  intro x hx
  suffices h : f x - log2 x = 0 by linarith
  apply eq_of_abs_le_div (c := 1) (by norm_num)
  intro q hq
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  obtain ⟨p, hx1, hx2⟩ := exists_zpow_bracket (pow_pos hx q)
  have hf1 : (p : ℝ) / q ≤ f x := by
    rw [div_le_iff₀ hqpos, mul_comm, ← hpow x hx q, ← hzpow2 p]
    exact hmono (two_zpow_pos p) hx1
  have hf2 : f x ≤ ((p + 1 : ℤ) : ℝ) / q := by
    rw [le_div_iff₀ hqpos, mul_comm, ← hpow x hx q, ← hzpow2 (p + 1)]
    exact hmono (pow_pos hx q) (le_of_lt hx2)
  have hl1 : (p : ℝ) / q ≤ log2 x := div_le_log2_of_zpow_le hx hq hx1
  have hl2 : log2 x ≤ ((p + 1 : ℤ) : ℝ) / q := log2_le_div_of_le_zpow hx hq (le_of_lt hx2)
  push_cast at hf2 hl2
  rw [abs_le]
  constructor
  · have : (p : ℝ) / q - (p + 1 : ℝ) / q = -(1 / (q : ℝ)) := by ring
    linarith
  · have : (p + 1 : ℝ) / q - (p : ℝ) / q = 1 / (q : ℝ) := by ring
    linarith

lemma log2_le_zpow_iff {x : ℝ} (hx : 0 < x) (z : ℤ) :
    log2 x ≤ (z : ℝ) ↔ x ≤ (2 : ℝ) ^ z := by
  constructor
  · intro h
    by_contra hgt
    push Not at hgt
    have hratio : 1 < x / (2 : ℝ) ^ z := (one_lt_div (two_zpow_pos z)).mpr hgt
    set ε := x / (2 : ℝ) ^ z - 1
    have hε : 0 < ε := by linarith
    obtain ⟨q, hq⟩ := exists_nat_gt (1 / ε)
    have hqpos : 0 < q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      subst hq0
      have : 0 < 1 / ε := by positivity
      simp at hq; linarith
    have hbern : ∀ n : ℕ, 1 + (n : ℝ) * ε ≤ (1 + ε) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ]
        have hkε : 0 ≤ (k : ℝ) * ε := mul_nonneg (Nat.cast_nonneg k) (le_of_lt hε)
        have h1le : 1 ≤ (1 + ε) ^ k := by linarith
        push_cast
        nlinarith
    have htwo_le : (2 : ℝ) ≤ (x / (2 : ℝ) ^ z) ^ q := by
      have h1 : 1 < (q : ℝ) * ε := (div_lt_iff₀ hε).mp hq |> fun ht => by linarith
      have h2 : 1 + (q : ℝ) * ε ≤ (1 + ε) ^ q := hbern q
      have h3 : 1 + ε = x / (2 : ℝ) ^ z := by ring
      rw [h3] at h2
      linarith
    have hpow : (2 : ℝ) ^ (z * (q : ℤ) + 1) ≤ x ^ q := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_mul, zpow_natCast]
      rw [div_pow] at htwo_le
      have hpos : (0 : ℝ) < ((2 : ℝ) ^ z) ^ q := pow_pos (two_zpow_pos z) q
      have := (le_div_iff₀ hpos).mp htwo_le
      linarith
    have hlog := div_le_log2_of_zpow_le hx hqpos hpow
    have hqreal : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqpos
    have hlt : (z : ℝ) < ((z * (q : ℤ) + 1 : ℤ) : ℝ) / (q : ℝ) := by
      rw [lt_div_iff₀ hqreal]
      push_cast; linarith
    linarith
  · intro h
    calc log2 x ≤ log2 ((2 : ℝ) ^ z) := log2_mono hx h
      _ = (z : ℝ) := log2_two_zpow z

/-! ### `ZMod 2` and Finite-Dimensional Utilities -/

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  revert x; decide

lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

lemma zmod2_ne_zero_iff (x : ZMod 2) : x ≠ 0 ↔ x = 1 := by
  revert x; decide

lemma zmod2_add_eq_zero_iff (x y : ZMod 2) : x + y = 0 ↔ x = y := by
  revert x y; decide

lemma card_eq_two_pow_finrank (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] :
    Fintype.card V = 2 ^ Module.finrank (ZMod 2) V := by
  let b := Module.finBasis (ZMod 2) V
  rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-! ### Section 1: Exact `E = ∞` Model, Frequencies, and Projective Level-Invariance -/

/-- Frequencies `k ∈ ℕ₀^s` represented via their binary expansions as finitely supported
`ZMod 2`-valued sequences per coordinate. Addition is bitwise XOR `⊕`. -/
abbrev Freq (s : ℕ) := Fin s → (ℕ →₀ ZMod 2)

/-- Maximum 1-indexed active bit position `max_j ⌈κ_j⌉` of a frequency `k`. -/
def freqHeight {s : ℕ} (k : Freq s) : ℕ :=
  Finset.univ.sup fun j : Fin s => (k j).support.sup (fun l => l + 1)

/-- Maximum active bit height across a finite set `V` of frequencies. -/
def finsetHeight {s : ℕ} (V : Finset (Freq s)) : ℕ :=
  V.sup freqHeight

lemma lt_freqHeight_of_ne_zero {s : ℕ} {k : Freq s} {j : Fin s} {l : ℕ}
    (h : k j l ≠ 0) : l < freqHeight k := by
  have hmem : l ∈ (k j).support := Finsupp.mem_support_iff.mpr h
  have h1 : l + 1 ≤ (k j).support.sup (fun n => n + 1) :=
    Finset.le_sup (f := fun n => n + 1) hmem
  have h2 : (k j).support.sup (fun n => n + 1) ≤ freqHeight k :=
    Finset.le_sup (f := fun j' : Fin s => (k j').support.sup (fun n => n + 1)) (Finset.mem_univ j)
  omega

lemma apply_eq_zero_of_freqHeight_le {s : ℕ} {k : Freq s} {L : ℕ}
    (hL : freqHeight k ≤ L) (j : Fin s) {l : ℕ} (hl : L ≤ l) : k j l = 0 := by
  by_contra hne
  have := lt_freqHeight_of_ne_zero hne
  omega

lemma apply_eq_zero_of_finsetHeight_le {s : ℕ} {V : Finset (Freq s)} {L : ℕ}
    (hL : finsetHeight V ≤ L) {k : Freq s} (hk : k ∈ V) (j : Fin s) {l : ℕ}
    (hl : L ≤ l) : k j l = 0 := by
  apply apply_eq_zero_of_freqHeight_le _ j hl
  exact le_trans (Finset.le_sup (f := freqHeight) hk) hL

/-- The collection `𝒱_r = {V ⊂ ℕ_*^s : |V| = rank_{𝔽₂}(V) = r}` of rank-`r` frequency sets. -/
def IsValidFreqSet {s : ℕ} (r : ℕ) (V : Finset (Freq s)) : Prop :=
  (∀ k ∈ V, k ≠ 0) ∧ V.card = r ∧ LinearIndependent (ZMod 2) (fun k : V => (k : Freq s))

/-- Exact equivalence with the literal cardinality-and-rank formulation `|V| = rank(V) = r`. -/
theorem isValidFreqSet_iff_card_and_finrank {s r : ℕ} {V : Finset (Freq s)} :
    IsValidFreqSet r V ↔
      V.card = r ∧ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (V : Set (Freq s))) = r := by
  constructor
  · rintro ⟨_, hcard, hli⟩
    refine ⟨hcard, ?_⟩
    have hspan : Set.range (fun k : V => (k : Freq s)) = (V : Set (Freq s)) := by
      ext x; simp
    rw [← hspan, finrank_span_eq_card hli, Fintype.card_coe, hcard]
  · rintro ⟨hcard, hrank⟩
    have hli : LinearIndependent (ZMod 2) (fun k : V => (k : Freq s)) := by
      rw [linearIndependent_iff_card_eq_finrank_span]
      have hspan : Set.range (fun k : V => (k : Freq s)) = (V : Set (Freq s)) := by
        ext x; simp
      rw [hspan, Set.finrank, Fintype.card_coe, hcard, hrank]
    refine ⟨?_, hcard, hli⟩
    intro k hk
    exact hli.ne_zero ⟨k, hk⟩

/-- Predicate that `M ∈ 𝔽₂^{L × m}` is unit lower-triangular on its top `m` rows
(1s on the diagonal `i = c`, 0s strictly above `i < c`, free bits strictly below `c < i`,
including all `m` entries of every row `i ≥ m`). -/
def IsUnitLowerTri {L m : ℕ} (M : Matrix (Fin L) (Fin m) (ZMod 2)) : Prop :=
  (∀ (i : Fin L) (c : Fin m), i.val = c.val → M i c = 1) ∧
  (∀ (i : Fin L) (c : Fin m), i.val < c.val → M i c = 0)

open Classical in
noncomputable instance instDecidableIsUnitLowerTri {L m : ℕ}
    (M : Matrix (Fin L) (Fin m) (ZMod 2)) :
    Decidable (IsUnitLowerTri M) := by
  unfold IsUnitLowerTri
  infer_instance

/-- Finite-level `L × m` unit lower-triangular linear scrambler over `𝔽₂`. -/
abbrev Scrambler (L m : ℕ) := { M : Matrix (Fin L) (Fin m) (ZMod 2) // IsUnitLowerTri M }

/-- Free strictly lower-triangular positions in an `L × m` scrambler. -/
abbrev FreePos (L m : ℕ) := { p : Fin L × Fin m // p.2.val < p.1.val }

/-- Explicit bijection between `Scrambler L m` and assignments to its strictly lower-triangular
entries `FreePos L m → ZMod 2`. -/
def scramblerEquivFree (L m : ℕ) : Scrambler L m ≃ (FreePos L m → ZMod 2) where
  toFun M p := M.val p.val.1 p.val.2
  invFun f :=
    ⟨Matrix.of fun i c =>
      if h : c.val < i.val then f ⟨(i, c), h⟩
      else if i.val = c.val then 1 else 0,
     ⟨fun i c heq => by simp [Matrix.of_apply, heq],
      fun i c hlt => by
        have h1 : ¬ c.val < i.val := by omega
        have h2 : i.val ≠ c.val := by omega
        simp [Matrix.of_apply, h1, h2]⟩⟩
  left_inv M := by
    apply Subtype.ext
    ext i c
    simp only [Matrix.of_apply]
    split_ifs with h1 h2
    · rfl
    · exact (M.property.1 i c h2).symm
    · exact (M.property.2 i c (by omega)).symm
  right_inv f := by
    funext ⟨⟨i, c⟩, h⟩
    simp [Matrix.of_apply, h]

lemma card_scrambler (L m : ℕ) :
    Fintype.card (Scrambler L m) = 2 ^ Fintype.card (FreePos L m) := by
  rw [Fintype.card_congr (scramblerEquivFree L m), Fintype.card_fun, ZMod.card]

lemma card_scrambler_pos (L m : ℕ) : 0 < Fintype.card (Scrambler L m) := by
  rw [card_scrambler]
  positivity

/-- Restrict a level-`L₂` scrambler to its top `L₁` rows (`L₁ ≤ L₂`). -/
def restrictScrambler {L₁ L₂ m : ℕ} (h : L₁ ≤ L₂) (M : Scrambler L₂ m) : Scrambler L₁ m :=
  ⟨Matrix.of fun i c => M.val (Fin.castLE h i) c,
   ⟨fun i c heq => M.property.1 (Fin.castLE h i) c heq,
    fun i c hlt => M.property.2 (Fin.castLE h i) c hlt⟩⟩

/-- Projective fiber splitting: for `m ≤ L₁ ≤ L₂`, a level-`L₂` scrambler is canonically
equivalent to its level-`L₁` restriction together with `(L₂ - L₁) × m` completely free bits. -/
def scramblerSplit {L₁ L₂ m : ℕ} (hm : m ≤ L₁) (h : L₁ ≤ L₂) :
    Scrambler L₂ m ≃ Scrambler L₁ m × (Fin (L₂ - L₁) → Fin m → ZMod 2) where
  toFun M :=
    (restrictScrambler h M, fun r c => M.val ⟨L₁ + r.val, by omega⟩ c)
  invFun p :=
    ⟨Matrix.of fun i c =>
      if hi : i.val < L₁ then p.1.val ⟨i.val, hi⟩ c
      else p.2 ⟨i.val - L₁, by omega⟩ c,
     ⟨fun i c heq => by
        have hi : i.val < L₁ := by omega
        simp only [Matrix.of_apply, dite_eq_left hi]
        exact p.1.property.1 ⟨i.val, hi⟩ c heq,
      fun i c hlt => by
        have hi : i.val < L₁ := by omega
        simp only [Matrix.of_apply, dite_eq_left hi]
        exact p.1.property.2 ⟨i.val, hi⟩ c hlt⟩⟩
  left_inv M := by
    apply Subtype.ext
    ext i c
    simp only [Matrix.of_apply, restrictScrambler]
    split_ifs with hi
    · rfl
    · have hidx : (⟨L₁ + (i.val - L₁), by omega⟩ : Fin L₂) = i := Fin.ext (by dsimp; omega)
      rw [hidx]
  right_inv p := by
    rcases p with ⟨M₁, R⟩
    apply Prod.ext
    · apply Subtype.ext
      ext i c
      simp [restrictScrambler, Matrix.of_apply]
    · funext r c
      have hnot : ¬ (L₁ + r.val < L₁) := by omega
      simp only [Matrix.of_apply, dite_eq_right hnot]
      have hidx : (⟨L₁ + r.val - L₁, by omega⟩ : Fin (L₂ - L₁)) = r := Fin.ext (by dsimp; omega)
      rw [hidx]

/-- Coordinatewise `ZMod 2`-linear evaluation of a frequency `k` against scrambled matrices
`C_j = M_j * G_j` truncated at level `L`. -/
def evalFreqAtLinear {s m L : ℕ} (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (M : Fin s → Scrambler L m) : Freq s →ₗ[ZMod 2] (Fin m → ZMod 2) where
  toFun k := ∑ j : Fin s, (fun i : Fin L => k j i.val) ᵥ* ((M j).val * G j)
  map_add' k₁ k₂ := by
    ext c
    simp only [Pi.add_apply, Finset.sum_apply, Matrix.vecMul, dotProduct, add_apply,
      add_mul, Finset.sum_add_distrib]
  map_smul' a k := by
    ext c
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.sum_apply, Matrix.vecMul,
      dotProduct, smul_apply, mul_assoc, Finset.mul_sum]

/-- Evaluation of a frequency `k` at level `L`: `Z(k) = 1` iff `evalFreqAt G M k = 0`. -/
def evalFreqAt {s m L : ℕ} (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (M : Fin s → Scrambler L m) (k : Freq s) : Fin m → ZMod 2 :=
  evalFreqAtLinear G M k

/-- The event `{Z(k) = 1 for all k ∈ V}` at level `L`. -/
def AllSurviveAt {s m L : ℕ} (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (M : Fin s → Scrambler L m) (V : Finset (Freq s)) : Prop :=
  ∀ k ∈ V, evalFreqAt G M k = 0

instance instDecidableAllSurviveAt {s m L : ℕ} (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (M : Fin s → Scrambler L m) (V : Finset (Freq s)) :
    Decidable (AllSurviveAt G M V) := by
  unfold AllSurviveAt
  infer_instance

lemma allSurviveAt_iff_span_le_ker {s m L : ℕ} (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (M : Fin s → Scrambler L m) (V : Finset (Freq s)) :
    AllSurviveAt G M V ↔
      Submodule.span (ZMod 2) (V : Set (Freq s)) ≤ LinearMap.ker (evalFreqAtLinear G M) := by
  rw [Submodule.span_le]
  rfl

lemma allSurviveAt_of_span_eq {s m L : ℕ} (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (M : Fin s → Scrambler L m) {V₁ V₂ : Finset (Freq s)}
    (hspan : Submodule.span (ZMod 2) (V₁ : Set (Freq s)) =
             Submodule.span (ZMod 2) (V₂ : Set (Freq s))) :
    AllSurviveAt G M V₁ ↔ AllSurviveAt G M V₂ := by
  rw [allSurviveAt_iff_span_le_ker, allSurviveAt_iff_span_le_ker, hspan]

lemma evalFreqAt_restrict {s m L₁ L₂ : ℕ} (h : L₁ ≤ L₂)
    (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (M : Fin s → Scrambler L₂ m) {k : Freq s} (hk : freqHeight k ≤ L₁) :
    evalFreqAt G (fun j => restrictScrambler h (M j)) k = evalFreqAt G M k := by
  ext c
  simp only [evalFreqAt, evalFreqAtLinear, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
    Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_subset (s₁ := Finset.univ.image (Fin.castLE h)) (Finset.subset_univ _)]
  · rw [Finset.sum_image (by intro a _ b _ hab; exact Fin.castLE_injective h hab)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mul_apply, restrictScrambler, Matrix.of_apply, Fin.val_castLE]
  · intro i _ hi
    have hge : L₁ ≤ i.val := by
      by_contra hlt
      push Not at hlt
      apply hi
      refine Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, rfl⟩
    rw [apply_eq_zero_of_freqHeight_le hk j hge, zero_mul]

lemma allSurviveAt_restrict {s m L₁ L₂ : ℕ} (h : L₁ ≤ L₂)
    (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (M : Fin s → Scrambler L₂ m) {V : Finset (Freq s)} (hV : finsetHeight V ≤ L₁) :
    AllSurviveAt G (fun j => restrictScrambler h (M j)) V ↔ AllSurviveAt G M V := by
  constructor <;> intro hS k hk
  · rw [← evalFreqAt_restrict h G M (le_trans (Finset.le_sup (f := freqHeight) hk) hV)]
    exact hS k hk
  · rw [evalFreqAt_restrict h G M (le_trans (Finset.le_sup (f := freqHeight) hk) hV)]
    exact hS k hk

/-- Finite-level survival probability `ℙ(Z(k) = 1 ∀ k ∈ V)` at precision level `L`. -/
noncomputable def survivalProbAt {s m : ℕ} (L : ℕ)
    (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) (V : Finset (Freq s)) : ℝ :=
  ((Finset.univ.filter (fun M : Fin s → Scrambler L m => AllSurviveAt G M V)).card : ℝ) /
    (Fintype.card (Fin s → Scrambler L m) : ℝ)

/-- Exact `E = ∞` survival probability `ℙ(Z(k) = 1 ∀ k ∈ V)`, evaluated at canonical level
`max m (finsetHeight V)`. Projective invariance (`survivalProbAt_eq_of_le`) proves it equals
`survivalProbAt L G V` for every `L ≥ max m (finsetHeight V)`. -/
noncomputable def survivalProb {s m : ℕ}
    (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) (V : Finset (Freq s)) : ℝ :=
  survivalProbAt (max m (finsetHeight V)) G V

/-- Projective level-invariance: for any `m ≤ L₁ ≤ L₂` with `finsetHeight V ≤ L₁`,
`survivalProbAt L₂ G V = survivalProbAt L₁ G V`. -/
theorem survivalProbAt_eq_of_le {s m L₁ L₂ : ℕ} (hm : m ≤ L₁) (h : L₁ ≤ L₂)
    (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) (V : Finset (Freq s))
    (hV : finsetHeight V ≤ L₁) :
    survivalProbAt L₂ G V = survivalProbAt L₁ G V := by
  unfold survivalProbAt
  let e : (Fin s → Scrambler L₂ m) ≃
      (Fin s → Scrambler L₁ m) × (Fin s → Fin (L₂ - L₁) → Fin m → ZMod 2) :=
    (Equiv.piCongrRight fun _ => scramblerSplit hm h).trans (Equiv.arrowProdEquivProdArrow _ _ _)
  have hcard_tot :
      Fintype.card (Fin s → Scrambler L₂ m) =
        Fintype.card (Fin s → Scrambler L₁ m) *
          Fintype.card (Fin s → Fin (L₂ - L₁) → Fin m → ZMod 2) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hcard_filt :
      (Finset.univ.filter (fun M : Fin s → Scrambler L₂ m => AllSurviveAt G M V)).card =
        (Finset.univ.filter (fun M₁ : Fin s → Scrambler L₁ m => AllSurviveAt G M₁ V)).card *
          Fintype.card (Fin s → Fin (L₂ - L₁) → Fin m → ZMod 2) := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_prod]
    apply Fintype.card_congr
    refine
      { toFun := fun ⟨M, hM⟩ =>
          (⟨(e M).1, (allSurviveAt_restrict h G M hV).mpr hM⟩, (e M).2)
        invFun := fun ⟨⟨M₁, hM₁⟩, R⟩ =>
          ⟨e.symm (M₁, R), by
            have hfst : (fun j => restrictScrambler h (e.symm (M₁, R) j)) = M₁ := by
              funext j
              exact congrFun (congrArg Prod.fst (e.apply_symm_apply (M₁, R))) j
            exact (allSurviveAt_restrict h G (e.symm (M₁, R)) hV).mp (hfst.symm ▸ hM₁)⟩
        left_inv := fun ⟨M, _⟩ => by
          apply Subtype.ext
          exact e.symm_apply_apply M
        right_inv := fun ⟨⟨M₁, _⟩, R⟩ => by
          dsimp only
          rw [Prod.mk.injEq]
          exact ⟨Subtype.ext (congrArg Prod.fst (e.apply_symm_apply (M₁, R))),
                 congrArg Prod.snd (e.apply_symm_apply (M₁, R))⟩ }
  have hpos : (0 : ℝ) < (Fintype.card (Fin s → Fin (L₂ - L₁) → Fin m → ZMod 2) : ℝ) := by
    exact Nat.cast_pos.mpr Fintype.card_pos
  rw [hcard_filt, hcard_tot, Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_right _ _ (ne_of_gt hpos)

theorem survivalProbAt_eq_survivalProb {s m L : ℕ}
    (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) (V : Finset (Freq s))
    (hmL : m ≤ L) (hVL : finsetHeight V ≤ L) :
    survivalProbAt L G V = survivalProb G V :=
  survivalProbAt_eq_of_le (le_max_left m _) (max_le hmL hVL) G V (le_max_right m _)

theorem survivalProb_eq_of_span_eq {s m : ℕ}
    (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) {V₁ V₂ : Finset (Freq s)}
    (hspan : Submodule.span (ZMod 2) (V₁ : Set (Freq s)) =
             Submodule.span (ZMod 2) (V₂ : Set (Freq s))) :
    survivalProb G V₁ = survivalProb G V₂ := by
  let L := max m (max (finsetHeight V₁) (finsetHeight V₂))
  have h1 : survivalProbAt L G V₁ = survivalProb G V₁ :=
    survivalProbAt_eq_survivalProb G V₁ (le_max_left _ _)
      (le_trans (le_max_left _ _) (le_max_right _ _))
  have h2 : survivalProbAt L G V₂ = survivalProb G V₂ :=
    survivalProbAt_eq_survivalProb G V₂ (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))
  rw [← h1, ← h2]
  unfold survivalProbAt
  have hfilt :
      Finset.univ.filter (fun M : Fin s → Scrambler L m => AllSurviveAt G M V₁) =
        Finset.univ.filter (fun M : Fin s → Scrambler L m => AllSurviveAt G M V₂) := by
    ext M
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact allSurviveAt_of_span_eq G M hspan
  rw [hfilt]

lemma survivalProbAt_nonneg {s m L : ℕ} (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (V : Finset (Freq s)) : 0 ≤ survivalProbAt L G V := by
  unfold survivalProbAt
  positivity

lemma survivalProb_nonneg {s m : ℕ} (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (V : Finset (Freq s)) : 0 ≤ survivalProb G V :=
  survivalProbAt_nonneg G V

lemma survivalProbAt_le_one {s m L : ℕ} (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (V : Finset (Freq s)) : survivalProbAt L G V ≤ 1 := by
  unfold survivalProbAt
  have hpos : (0 : ℝ) < (Fintype.card (Fin s → Scrambler L m) : ℝ) := by
    rw [Fintype.card_fun]
    exact Nat.cast_pos.mpr (pow_pos (card_scrambler_pos L m) _)
  rw [div_le_one hpos]
  exact_mod_cast (Finset.card_filter_le _ _)

lemma survivalProb_le_one {s m : ℕ} (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (V : Finset (Freq s)) : survivalProb G V ≤ 1 :=
  survivalProbAt_le_one G V

/-- The `r`-way rank deficiency `R_{m,r} = m*r + sup_{V ∈ 𝒱_r, ℙ(V) > 0} log₂ ℙ(Z(k) = 1 ∀ k ∈ V)`.
Restricting the supremum to `{V ∈ 𝒱_r | 0 < survivalProb G V}` encodes `log₂ 0 = -∞` faithfully
and avoids any `log₂ 0 = 0` junk value. -/
noncomputable def rankDeficiency {s m : ℕ}
    (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) (r : ℕ) : ℝ :=
  (m * r : ℝ) +
    sSup { x : ℝ | ∃ V : Finset (Freq s),
      IsValidFreqSet r V ∧ 0 < survivalProb G V ∧ x = log2 (survivalProb G V) }

/-- Explicit high-bit witness `V₀ = {e_{0, m+i} | i < r}` proving that the supremum set in
`rankDeficiency` is ALWAYS nonempty (even for singular generating matrices!) when `1 ≤ s`. -/
lemma exists_valid_pos_survivalProb {s m r : ℕ} (hs : 1 ≤ s)
    (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) :
    ∃ V : Finset (Freq s), IsValidFreqSet r V ∧ 0 < survivalProb G V := by
  let j₀ : Fin s := ⟨0, hs⟩
  let vec : Fin r → Freq s := fun i => Pi.single j₀ (Finsupp.single (m + i.val) 1)
  have hinj : Function.Injective vec := by
    intro a b hab
    have h1 : vec a j₀ (m + a.val) = vec b j₀ (m + a.val) := by rw [hab]
    simp only [vec, Pi.single_eq_same, Finsupp.single_eq_same, Finsupp.single_apply] at h1
    by_contra hne
    have hne' : m + a.val ≠ m + b.val := by omega
    rw [ite_eq_right hne'] at h1
    exact one_ne_zero h1
  have hli : LinearIndependent (ZMod 2) vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 : (∑ x : Fin r, c x • vec x) j₀ (m + i.val) = 0 := by rw [hc]; rfl
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, FunLike.coe_sum,
      FunLike.coe_smul, Pi.single_apply, vec] at h1
    simp only [↓reduceIte, Finsupp.single_apply] at h1
    rw [Finset.sum_eq_single i] at h1
    · simpa using h1
    · intro x _ hxi
      have hne : m + i.val ≠ m + x.val := by
        intro heq
        exact hxi (Fin.ext (by omega))
      rw [ite_eq_right hne, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  let V : Finset (Freq s) := Finset.univ.image vec
  refine ⟨V, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro k hk
      rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
      exact hli.ne_zero i
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    · let e := Equiv.ofBijective
          (fun i : Fin r => (⟨vec i, Finset.mem_image_of_mem vec (Finset.mem_univ i)⟩ : V))
          ⟨fun a b h => hinj (congrArg Subtype.val h),
           fun ⟨k, hk⟩ => by
             rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
             exact ⟨i, rfl⟩⟩
      have heq : (fun k : V => (k : Freq s)) = vec ∘ e.symm := by
        funext ⟨k, hk⟩
        rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
        exact congrArg vec (e.symm_apply_apply i).symm
      rw [heq]
      exact hli.comp _ e.symm.injective
  · have hV : finsetHeight V ≤ m + r := by
      apply Finset.sup_le
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
      apply Finset.sup_le
      intro j _
      apply Finset.sup_le
      intro l hl
      rw [Finsupp.mem_support_iff] at hl
      by_cases hj : j = j₀
      · subst hj
        simp only [vec, Pi.single_eq_same, Finsupp.single_apply] at hl
        split_ifs at hl with hlm
        · omega
        · exact absurd rfl hl
      · simp [vec, Pi.single_eq_of_ne hj] at hl
    rw [← survivalProbAt_eq_survivalProb G V (Nat.le_add_right m r) hV]
    unfold survivalProbAt
    apply div_pos
    · rw [Nat.cast_pos, Finset.card_pos]
      let M₀ : Fin s → Scrambler (m + r) m :=
        fun _ => (scramblerEquivFree (m + r) m).symm (fun _ => 0)
      refine ⟨M₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
      ext c
      simp only [evalFreqAt, evalFreqAtLinear, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
        Matrix.vecMul, dotProduct, Pi.zero_apply]
      rw [Finset.sum_eq_single j₀]
      · rw [Finset.sum_eq_single (⟨m + i.val, by omega⟩ : Fin (m + r))]
        · have hrow : ((M₀ j₀).val * G j₀) ⟨m + i.val, by omega⟩ c = 0 := by
            simp only [Matrix.mul_apply, M₀, scramblerEquivFree, Equiv.coe_fn_symm_mk,
              Matrix.of_apply]
            apply Finset.sum_eq_zero
            intro b _
            have hlt : b.val < m + i.val := by omega
            simp [hlt]
          rw [hrow, mul_zero]
        · intro a _ ha
          have hne : a.val ≠ m + i.val := fun h => ha (Fin.ext h)
          simp only [vec, Pi.single_eq_same, Finsupp.single_apply, ite_eq_right hne, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro j _ hj
        simp [vec, Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Fintype.card_fun]
      exact Nat.cast_pos.mpr (pow_pos (card_scrambler_pos (m + r) m) _)

lemma rankDeficiency_set_bddAbove {s m r : ℕ}
    (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) :
    BddAbove { x : ℝ | ∃ V : Finset (Freq s),
      IsValidFreqSet r V ∧ 0 < survivalProb G V ∧ x = log2 (survivalProb G V) } := by
  refine ⟨0, ?_⟩
  rintro x ⟨V, _, hpos, rfl⟩
  calc log2 (survivalProb G V)
      ≤ log2 1 := log2_mono hpos (survivalProb_le_one G V)
    _ = 0 := log2_one

lemma le_rankDeficiency_of_valid {s m r : ℕ}
    (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) {V : Finset (Freq s)}
    (hV : IsValidFreqSet r V) {p : ℝ} (hp : 0 < p) (hle : p ≤ survivalProb G V) :
    (m * r : ℝ) + log2 p ≤ rankDeficiency G r := by
  unfold rankDeficiency
  have hpos : 0 < survivalProb G V := lt_of_lt_of_le hp hle
  have h1 : log2 p ≤ sSup _ :=
    le_trans (log2_mono hp hle) (le_csSup (rankDeficiency_set_bddAbove G) ⟨V, hV, hpos, rfl⟩)
  linarith

theorem rankDeficiency_le_int_iff {s m r : ℕ} (hs : 1 ≤ s)
    (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) (B : ℤ) :
    rankDeficiency G r ≤ (B : ℝ) ↔
      ∀ V : Finset (Freq s), IsValidFreqSet r V →
        survivalProb G V ≤ (2 : ℝ) ^ (B - (m * r : ℤ)) := by
  let S : Set ℝ := { x : ℝ | ∃ V : Finset (Freq s),
      IsValidFreqSet r V ∧ 0 < survivalProb G V ∧ x = log2 (survivalProb G V) }
  have hne : S.Nonempty := by
    rcases exists_valid_pos_survivalProb (r := r) hs G with ⟨V, hV, hpos⟩
    exact ⟨log2 (survivalProb G V), V, hV, hpos, rfl⟩
  unfold rankDeficiency
  change (m * r : ℝ) + sSup S ≤ (B : ℝ) ↔ _
  constructor
  · intro hle V hV
    by_cases hpos : 0 < survivalProb G V
    · rw [← log2_le_zpow_iff hpos]
      have h1 : log2 (survivalProb G V) ≤ sSup S :=
        le_csSup (rankDeficiency_set_bddAbove G) ⟨V, hV, hpos, rfl⟩
      push_cast
      linarith
    · have hzero : survivalProb G V = 0 :=
        le_antisymm (not_lt.mp hpos) (survivalProb_nonneg G V)
      rw [hzero]
      exact two_zpow_nonneg _
  · intro hall
    have hsup : sSup S ≤ (B : ℝ) - (m * r : ℝ) := by
      apply csSup_le hne
      rintro x ⟨V, hV, hpos, rfl⟩
      have h1 := (log2_le_zpow_iff hpos (B - (m * r : ℤ))).mpr (hall V hV)
      push_cast at h1
      linarith
    linarith

/-! ### Section 2: Monotonicity in `r`, Case-1 High-Bit Induction, and Exact `s = 1` Theorem -/

lemma zmod2_eq_one_of_isUnit {x : ZMod 2} (hx : IsUnit x) : x = 1 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl
  · exact absurd hx not_isUnit_zero
  · rfl

lemma mul_adjugate_eq_one_of_isUnit_det {m : ℕ} {A : Matrix (Fin m) (Fin m) (ZMod 2)}
    (hA : IsUnit A.det) : A * A.adjugate = 1 := by
  rw [Matrix.mul_adjugate, zmod2_eq_one_of_isUnit hA, one_smul]

lemma adjugate_mul_eq_one_of_isUnit_det {m : ℕ} {A : Matrix (Fin m) (Fin m) (ZMod 2)}
    (hA : IsUnit A.det) : A.adjugate * A = 1 := by
  rw [Matrix.adjugate_mul, zmod2_eq_one_of_isUnit hA, one_smul]

lemma vecMul_bijective_of_isUnit_det {m : ℕ} {A : Matrix (Fin m) (Fin m) (ZMod 2)}
    (hA : IsUnit A.det) : Function.Bijective (fun v : Fin m → ZMod 2 => v ᵥ* A) := by
  refine ⟨?_, ?_⟩
  · intro u v huv
    have := congrArg (fun w => w ᵥ* A.adjugate) huv
    simpa [Matrix.vecMul_vecMul, mul_adjugate_eq_one_of_isUnit_det hA] using this
  · intro w
    refine ⟨w ᵥ* A.adjugate, ?_⟩
    simp [Matrix.vecMul_vecMul, adjugate_mul_eq_one_of_isUnit_det hA]

lemma vecMul_eq_zero_of_unitLowerTri {m : ℕ} (M : Scrambler m m) {v : Fin m → ZMod 2}
    (hv : v ᵥ* M.val = 0) : v = 0 := by
  suffices h : ∀ k : ℕ, ∀ j : Fin m, m - k ≤ j.val → v j = 0 by
    ext j
    exact h m j (by omega)
  intro k
  induction k with
  | zero =>
    intro j hj
    omega
  | succ k ih =>
    intro j hj
    by_cases hgt : m - k ≤ j.val
    · exact ih j hgt
    · have hj_eq : j.val = m - (k + 1) := by omega
      have h0 : (v ᵥ* M.val) j = 0 := by rw [hv]; rfl
      simp only [Matrix.vecMul, dotProduct] at h0
      rw [Finset.sum_eq_single j] at h0
      · rw [M.property.1 j j rfl, mul_one] at h0
        exact h0
      · intro i _ hij
        by_cases hlt : i.val < j.val
        · rw [M.property.2 i j hlt, mul_zero]
        · have hbig : m - k ≤ i.val := by
            have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
            omega
          rw [ih i hbig, zero_mul]
      · intro h; exact absurd (Finset.mem_univ j) h

/-- Splitting a single top row `L ≥ m` off a `Scrambler (L + 1) m`. -/
def scramblerSnoc {L m : ℕ} (hm : m ≤ L) :
    Scrambler (L + 1) m ≃ Scrambler L m × (Fin m → ZMod 2) where
  toFun M := (restrictScrambler (Nat.le_succ L) M, fun c => M.val (Fin.last L) c)
  invFun p :=
    ⟨Matrix.of fun i c =>
      if hi : i.val < L then p.1.val ⟨i.val, hi⟩ c else p.2 c,
     ⟨fun i c heq => by
        have hi : i.val < L := by omega
        simp only [Matrix.of_apply, dite_eq_left hi]
        exact p.1.property.1 ⟨i.val, hi⟩ c heq,
      fun i c hlt => by
        have hi : i.val < L := by omega
        simp only [Matrix.of_apply, dite_eq_left hi]
        exact p.1.property.2 ⟨i.val, hi⟩ c hlt⟩⟩
  left_inv M := by
    apply Subtype.ext
    ext i c
    simp only [Matrix.of_apply, restrictScrambler]
    split_ifs with hi
    · rfl
    · have hlast : i = Fin.last L := Fin.ext (by dsimp [Fin.last]; omega)
      rw [hlast]
  right_inv p := by
    rcases p with ⟨M₀, v⟩
    apply Prod.ext
    · apply Subtype.ext
      ext i c
      simp [restrictScrambler, Matrix.of_apply]
    · funext c
      simp [Matrix.of_apply]

/-- Splitting off ONLY row `L` of coordinate `j₀` from `Fin s → Scrambler (L + 1) m`. -/
def splitCoordTopRow {s m L : ℕ} (hm : m ≤ L) (j₀ : Fin s) :
    (Fin s → Scrambler (L + 1) m) ≃
      (({ j : Fin s // j ≠ j₀ } → Scrambler (L + 1) m) × Scrambler L m) × (Fin m → ZMod 2) where
  toFun M :=
    ((fun j => M j.val, (scramblerSnoc hm (M j₀)).1), (scramblerSnoc hm (M j₀)).2)
  invFun p j :=
    if h : j = j₀ then (scramblerSnoc hm).symm (p.1.2, p.2)
    else p.1.1 ⟨j, h⟩
  left_inv M := by
    funext j
    by_cases h : j = j₀
    · subst h
      simp
    · simp [h]
  right_inv p := by
    rcases p with ⟨⟨M_rest, M₀⟩, v⟩
    dsimp only
    apply Prod.ext
    · apply Prod.ext
      · funext ⟨j, hj⟩
        simp [hj]
      · simp
    · simp

lemma evalFreqAt_splitCoordTopRow {s m L : ℕ} (hm : m ≤ L) (j₀ : Fin s)
    (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (base : ({ j : Fin s // j ≠ j₀ } → Scrambler (L + 1) m) × Scrambler L m)
    (v : Fin m → ZMod 2) (k : Freq s) :
    evalFreqAt G ((splitCoordTopRow hm j₀).symm (base, v)) k =
      (k j₀ L) • (v ᵥ* G j₀) + evalFreqAt G ((splitCoordTopRow hm j₀).symm (base, 0)) k := by
  ext c
  simp only [evalFreqAt, evalFreqAtLinear, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Matrix.vecMul, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase (s := Finset.univ) (a := j₀) _ (Finset.mem_univ j₀)]
  have hrest :
      ∑ j ∈ Finset.univ.erase j₀,
          ∑ i : Fin (L + 1), k j i.val *
            (((splitCoordTopRow hm j₀).symm (base, v) j).val * G j) i c =
      ∑ j ∈ Finset.univ.erase j₀,
          ∑ i : Fin (L + 1), k j i.val *
            (((splitCoordTopRow hm j₀).symm (base, 0) j).val * G j) i c := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
    simp [splitCoordTopRow, hne]
  rw [hrest]
  suffices h0 :
      ∑ i : Fin (L + 1), k j₀ i.val *
          (((splitCoordTopRow hm j₀).symm (base, v) j₀).val * G j₀) i c =
      k j₀ L * ∑ b : Fin m, v b * G j₀ b c +
        ∑ i : Fin (L + 1), k j₀ i.val *
          (((splitCoordTopRow hm j₀).symm (base, 0) j₀).val * G j₀) i c by
    rw [h0]
    ring
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hcast :
      ∑ i : Fin L, k j₀ i.castSucc.val *
          (((splitCoordTopRow hm j₀).symm (base, v) j₀).val * G j₀) i.castSucc c =
      ∑ i : Fin L, k j₀ i.castSucc.val *
          (((splitCoordTopRow hm j₀).symm (base, 0) j₀).val * G j₀) i.castSucc c := by
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp only [Matrix.mul_apply, splitCoordTopRow, Equiv.coe_fn_symm_mk, ↓reduceDIte,
      scramblerSnoc, Matrix.of_apply, Fin.val_castSucc, i.isLt]
  have hlast_v :
      (((splitCoordTopRow hm j₀).symm (base, v) j₀).val * G j₀) (Fin.last L) c =
        ∑ b : Fin m, v b * G j₀ b c := by
    simp only [Matrix.mul_apply, splitCoordTopRow, Equiv.coe_fn_symm_mk, ↓reduceDIte,
      scramblerSnoc, Matrix.of_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
  have hlast_0 :
      (((splitCoordTopRow hm j₀).symm (base, 0) j₀).val * G j₀) (Fin.last L) c = 0 := by
    simp only [Matrix.mul_apply, splitCoordTopRow, Equiv.coe_fn_symm_mk, ↓reduceDIte,
      scramblerSnoc, Matrix.of_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
      Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  rw [hcast, hlast_v, hlast_0, Fin.val_last, mul_zero, add_zero]
  ring


end SolveAll.LinearScramblingRankDeficiency

end

end Papers.scrambling_rank
