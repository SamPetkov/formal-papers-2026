module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Finite-Sample Error-Rate Control, Exact Support Recovery, and Sharpness
Obstructions under the Linear Subspace Model",
Hexagon 2612.01056v1 (30 November 2026), https://hexagonmath.org/2612.01056v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/subspace-detection-fwer-lean/tree/bdd162c927c4953f0bd04006cdcbb2a1427ad6a1
-/

public import Papers.subspace_detection_fwer.Part03

/-!
# Finite-Sample Error-Rate Control, Exact Support Recovery, and Sharpness Obstructions under the
Linear Subspace Model (Part 4)

Part 4 of 14 of the Lean 4 formalization of Hexagon `2612.01056v1`.
-/

namespace Papers.subspace_detection_fwer

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology Matrix
open Filter Set Function
namespace SolveAll.LinearSubspaceFiniteSampleFWERPower
section CantorProduct

/-- On an infinite index set, if each coordinate singleton has probability `≤ 1/2`,
every point singleton in the product space has probability `0`. -/
lemma cantorProb_singleton_eq_zero {ι : Type*} [Infinite ι] {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, DiscreteMeasurableSpace (X i)]
    (w : ∀ i, ProbMeas (X i)) (x : ∀ i, X i) (hw : ∀ i, w i {x i} ≤ (2 : ℝ≥0∞)⁻¹) :
    ∀ _hms : MeasurableSet ({x} : Set (∀ i, X i)), cantorProb w {x} = 0 := by
  intro hms
  apply le_antisymm _ (zero_le)
  refine le_of_forall_add_inv_two_pow fun n => ?_
  rw [zero_add]
  obtain ⟨F, hF⟩ := Infinite.exists_subset_card_eq ι n
  have hsub : ({x} : Set (∀ i, X i)) ⊆ (F : Set ι).pi (fun i => {x i}) := by
    intro y hy; rw [Set.mem_singleton_iff] at hy; subst hy; intro i _; rfl
  have hmeasF : MeasurableSet ((F : Set ι).pi (fun i => {x i})) :=
    MeasurableSet.pi F.countable_toSet fun _ _ => MeasurableSet.of_discrete
  calc cantorProb w {x}
      ≤ cantorProb w ((F : Set ι).pi (fun i => {x i})) := (cantorProb w).mono hms hmeasF hsub
    _ = ∏ i ∈ F, w i {x i} := cantorProb_pi w F (fun i => {x i})
    _ ≤ ∏ _i ∈ F, (2 : ℝ≥0∞)⁻¹ := Finset.prod_le_prod fun i _ => hw i
    _ = ((2 : ℝ≥0∞)⁻¹) ^ n := by rw [Finset.prod_const, hF]
    _ = ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by rw [Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]

end CantorProduct

/-! ### Section 3: Dyadic Real Expansions, Uniform `[0, 1]` and `[-1/2, 1/2]` Laws, Shift-TV
Bound, and Unit-Cube Integral -/

/-- Infinite binary shift space `𝔽_2^ℕ`. -/
abbrev ShiftSpace : Type := ℕ → ZMod 2

/-- Fair coin-flip probability measure on `ShiftSpace = ℕ → ZMod 2`. -/
noncomputable def shiftMeasure : ProbMeas ShiftSpace :=
  cantorProb fun _ : ℕ => ProbMeas.uniformFintype (ZMod 2)

/-- Real number in `[0, 1]` with binary expansion `∑_{ℓ=0}^∞ b_ℓ 2^{-(ℓ+1)}`. -/
noncomputable def dyadicReal (bits : ℕ → ZMod 2) : ℝ :=
  ∑' ℓ : ℕ, ((bits ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ + 1)

lemma zmod2_val_eq_zero_or_one (z : ZMod 2) : z.val = 0 ∨ z.val = 1 := by
  have hlt : z.val < 2 := z.val_lt
  omega

lemma zmod2_val_le_one (z : ZMod 2) : (z.val : ℝ) ≤ 1 := by
  rcases zmod2_val_eq_zero_or_one z with h | h <;> simp [h]

lemma zmod2_val_nonneg (z : ZMod 2) : (0 : ℝ) ≤ (z.val : ℝ) :=
  Nat.cast_nonneg _

lemma summable_inv_two_pow_succ : Summable (fun ℓ : ℕ => ((2 : ℝ)⁻¹) ^ (ℓ + 1)) := by
  have h : (fun ℓ : ℕ => ((2 : ℝ)⁻¹) ^ (ℓ + 1)) = fun ℓ => (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ ℓ := by
    ext ℓ; rw [pow_succ']
  rw [h]
  exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _

lemma tsum_inv_two_pow_succ : ∑' ℓ : ℕ, ((2 : ℝ)⁻¹) ^ (ℓ + 1) = 1 := by
  have h : (fun ℓ : ℕ => ((2 : ℝ)⁻¹) ^ (ℓ + 1)) = fun ℓ => (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ ℓ := by
    ext ℓ; rw [pow_succ']
  rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
  norm_num

lemma tsum_inv_two_pow_tail (m : ℕ) :
    ∑' j : ℕ, ((2 : ℝ)⁻¹) ^ (m + j + 1) = ((2 : ℝ)⁻¹) ^ m := by
  have h : (fun j : ℕ => ((2 : ℝ)⁻¹) ^ (m + j + 1)) =
      fun j => ((2 : ℝ)⁻¹) ^ m * ((2 : ℝ)⁻¹) ^ (j + 1) := by
    ext j; rw [add_assoc, pow_add]
  rw [h, tsum_mul_left, tsum_inv_two_pow_succ, mul_one]

lemma summable_dyadicTerm (bits : ℕ → ZMod 2) :
    Summable (fun ℓ : ℕ => ((bits ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ + 1)) := by
  refine Summable.of_nonneg_of_le (fun ℓ => by positivity) (fun ℓ => ?_) summable_inv_two_pow_succ
  calc ((bits ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ + 1)
      ≤ 1 * ((2 : ℝ)⁻¹) ^ (ℓ + 1) := mul_le_mul_of_nonneg_right (zmod2_val_le_one _) (by positivity)
    _ = ((2 : ℝ)⁻¹) ^ (ℓ + 1) := one_mul _

lemma dyadicReal_nonneg (bits : ℕ → ZMod 2) : 0 ≤ dyadicReal bits :=
  tsum_nonneg fun ℓ => by positivity

lemma dyadicReal_le_one (bits : ℕ → ZMod 2) : dyadicReal bits ≤ 1 := by
  rw [← tsum_inv_two_pow_succ]
  refine (summable_dyadicTerm bits).tsum_le_tsum (fun ℓ => ?_) summable_inv_two_pow_succ
  calc ((bits ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ + 1)
      ≤ 1 * ((2 : ℝ)⁻¹) ^ (ℓ + 1) := mul_le_mul_of_nonneg_right (zmod2_val_le_one _) (by positivity)
    _ = ((2 : ℝ)⁻¹) ^ (ℓ + 1) := one_mul _

lemma dyadicReal_eq_one_iff (bits : ℕ → ZMod 2) :
    dyadicReal bits = 1 ↔ ∀ ℓ, bits ℓ = 1 := by
  constructor
  · intro h ℓ
    by_contra hne
    have h0 : (bits ℓ).val = 0 := by
      rcases zmod2_val_eq_zero_or_one (bits ℓ) with hv | hv
      · exact hv
      · exfalso; apply hne
        have : (bits ℓ).val = (1 : ZMod 2).val := hv
        exact ZMod.val_injective 2 this
    have hlt : dyadicReal bits < ∑' k : ℕ, ((2 : ℝ)⁻¹) ^ (k + 1) := by
      refine Summable.tsum_lt_tsum (i :=
        ℓ) (fun k => ?_) ?_ (summable_dyadicTerm bits) summable_inv_two_pow_succ
      · calc ((bits k).val : ℝ) * ((2 : ℝ)⁻¹) ^ (k + 1)
            ≤ 1 * ((2 : ℝ)⁻¹) ^ (k + 1) := mul_le_mul_of_nonneg_right (zmod2_val_le_one _) (by
              positivity)
          _ = ((2 : ℝ)⁻¹) ^ (k + 1) := one_mul _
      · simp only [h0, Nat.cast_zero, zero_mul]; positivity
    rw [tsum_inv_two_pow_succ] at hlt
    linarith
  · intro h
    unfold dyadicReal
    have h1 : ∀ ℓ, ((bits ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ + 1) = ((2 : ℝ)⁻¹) ^ (ℓ + 1) := by
      intro ℓ; rw [h ℓ, ZMod.val_one]; simp
    simp_rw [h1]
    exact tsum_inv_two_pow_succ

lemma dyadicReal_lt_one_iff (bits : ℕ → ZMod 2) :
    dyadicReal bits < 1 ↔ bits ≠ fun _ => 1 := by
  rw [lt_iff_le_and_ne]
  constructor
  · rintro ⟨_, hne⟩ heq; exact hne ((dyadicReal_eq_one_iff bits).mpr (fun ℓ => congr_fun heq ℓ))
  · intro hne
    refine ⟨dyadicReal_le_one bits, fun heq => hne (funext ((dyadicReal_eq_one_iff bits).mp heq))⟩

/-- Binary-expansion uniqueness: if two distinct bit sequences have the same `dyadicReal`,
then one is eventually `0` and the other is eventually `1`. -/
lemma dyadicReal_eq_imp_eventually_const {b₁ b₂ : ℕ → ZMod 2}
    (hne : b₁ ≠ b₂) (heq : dyadicReal b₁ = dyadicReal b₂) :
    ∃ n₀ : ℕ, ((∀ ℓ > n₀, b₁ ℓ = 0) ∧ (∀ ℓ > n₀, b₂ ℓ = 1)) ∨
              ((∀ ℓ > n₀, b₁ ℓ = 1) ∧ (∀ ℓ > n₀, b₂ ℓ = 0)) := by
  have hex : ∃ ℓ, b₁ ℓ ≠ b₂ ℓ := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  let n₀ := Nat.find hex
  have hspec : b₁ n₀ ≠ b₂ n₀ := Nat.find_spec hex
  have hmin : ∀ ℓ < n₀, b₁ ℓ = b₂ ℓ := fun ℓ hℓ => by
    by_contra h; exact Nat.find_min hex hℓ h
  -- Helper: assuming `b₁ n₀ = 1` and `b₂ n₀ = 0`, prove `∀ ℓ > n₀, b₁ ℓ = 0 ∧ b₂ ℓ = 1`
  have hdir : ∀ (u v : ℕ → ZMod 2), (∀ ℓ < n₀, u ℓ = v ℓ) → u n₀ = 1 → v n₀ = 0 →
      dyadicReal u = dyadicReal v → (∀ ℓ > n₀, u ℓ = 0) ∧ (∀ ℓ > n₀, v ℓ = 1) := by
    intro u v hpre hu1 hv0 huv
    have hsplit_u := (summable_dyadicTerm u).sum_add_tsum_nat_add (n₀ + 1)
    have hsplit_v := (summable_dyadicTerm v).sum_add_tsum_nat_add (n₀ + 1)
    have hsum_eq : ∑ ℓ ∈ Finset.range n₀, ((u ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ + 1) =
        ∑ ℓ ∈ Finset.range n₀, ((v ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ + 1) :=
      Finset.sum_congr rfl fun ℓ hℓ => by rw [hpre ℓ (Finset.mem_range.mp hℓ)]
    have htail_eq : ((2 : ℝ)⁻¹) ^ (n₀ + 1) +
        ∑' j : ℕ, ((u (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + (n₀ + 1) + 1) =
        ∑' j : ℕ, ((v (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + (n₀ + 1) + 1) := by
      have hu' : dyadicReal u = (∑ ℓ ∈ Finset.range n₀, ((u ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ + 1)) +
          ((2 : ℝ)⁻¹) ^ (n₀ + 1) +
          ∑' j : ℕ, ((u (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + (n₀ + 1) + 1) := by
        unfold dyadicReal
        rw [← hsplit_u, Finset.sum_range_succ, hu1, ZMod.val_one]; simp [add_assoc]
      have hv' : dyadicReal v = (∑ ℓ ∈ Finset.range n₀, ((v ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ + 1)) +
          ∑' j : ℕ, ((v (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + (n₀ + 1) + 1) := by
        unfold dyadicReal
        rw [← hsplit_v, Finset.sum_range_succ, hv0]; simp
      linarith
    have htu_nn : 0 ≤ ∑' j : ℕ, ((u (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + (n₀ + 1) + 1) :=
      tsum_nonneg fun j => by positivity
    have htv_le : ∑' j : ℕ, ((v (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + (n₀ + 1) + 1) ≤
        ((2 : ℝ)⁻¹) ^ (n₀ + 1) := by
      have hs1 :
        Summable (fun j : ℕ => ((v (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + (n₀ + 1) + 1)) :=
        (summable_dyadicTerm v).comp_injective (add_left_injective (n₀ + 1))
      have hs2 : Summable (fun j : ℕ => ((2 : ℝ)⁻¹) ^ (n₀ + 1 + j + 1)) :=
        summable_inv_two_pow_succ.comp_injective (add_right_injective (n₀ + 1))
      calc ∑' j : ℕ, ((v (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + (n₀ + 1) + 1)
          ≤ ∑' j : ℕ, ((2 : ℝ)⁻¹) ^ (n₀ + 1 + j + 1) := by
            refine hs1.tsum_le_tsum (fun j => ?_) hs2
            have hpow : j + (n₀ + 1) + 1 = n₀ + 1 + j + 1 := by omega
            rw [hpow]
            calc ((v (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (n₀ + 1 + j + 1)
                ≤ 1 * ((2 : ℝ)⁻¹) ^ (n₀ + 1 + j + 1) :=
                  mul_le_mul_of_nonneg_right (zmod2_val_le_one _) (by positivity)
              _ = ((2 : ℝ)⁻¹) ^ (n₀ + 1 + j + 1) := one_mul _
        _ = ((2 : ℝ)⁻¹) ^ (n₀ + 1) := tsum_inv_two_pow_tail (n₀ + 1)
    have htu_zero : ∑' j : ℕ,
      ((u (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + (n₀ + 1) + 1) = 0 := by
      linarith
    have htv_eq : ∑' j : ℕ, ((v (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + (n₀ + 1) + 1) =
        ((2 : ℝ)⁻¹) ^ (n₀ + 1) := by linarith
    constructor
    · intro ℓ hℓ
      obtain ⟨j, rfl⟩ : ∃ j, ℓ = j + (n₀ + 1) := ⟨ℓ - (n₀ + 1), by omega⟩
      have hterm0 : ((u (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + (n₀ + 1) + 1) = 0 := by
        have hle := ((summable_dyadicTerm u).comp_injective (add_left_injective (n₀ + 1))).le_tsum j
          (fun k _ => mul_nonneg (Nat.cast_nonneg _) (by positivity))
        have hnn : 0 ≤ ((u (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + (n₀ + 1) + 1) :=
          mul_nonneg (Nat.cast_nonneg _) (by positivity)
        have hle' : ((u (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + (n₀ + 1) + 1) ≤
            ∑' i : ℕ, ((u (i + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (i + (n₀ + 1) + 1) := hle
        linarith
      have hval0 : ((u (j + (n₀ + 1))).val : ℝ) = 0 :=
        (mul_eq_zero.mp hterm0).resolve_right (by positivity)
      exact ZMod.val_injective 2 (by exact_mod_cast hval0)
    · intro ℓ hℓ
      obtain ⟨j, rfl⟩ : ∃ j, ℓ = j + (n₀ + 1) := ⟨ℓ - (n₀ + 1), by omega⟩
      by_contra hne1
      have h0 : (v (j + (n₀ + 1))).val = 0 := by
        rcases zmod2_val_eq_zero_or_one (v (j + (n₀ + 1))) with hv | hv
        · exact hv
        · exact (hne1 (ZMod.val_injective 2 hv)).elim
      have hs1 :
        Summable (fun i : ℕ => ((v (i + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (i + (n₀ + 1) + 1)) :=
        (summable_dyadicTerm v).comp_injective (add_left_injective (n₀ + 1))
      have hs2 : Summable (fun i : ℕ => ((2 : ℝ)⁻¹) ^ (n₀ + 1 + i + 1)) :=
        summable_inv_two_pow_succ.comp_injective (add_right_injective (n₀ + 1))
      have hlt : ∑' i : ℕ, ((v (i + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (i + (n₀ + 1) + 1) <
          ∑' i : ℕ, ((2 : ℝ)⁻¹) ^ (n₀ + 1 + i + 1) := by
        refine Summable.tsum_lt_tsum (i := j) (fun i => ?_) ?_ hs1 hs2
        · have hpow : i + (n₀ + 1) + 1 = n₀ + 1 + i + 1 := by omega
          rw [hpow]
          calc ((v (i + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (n₀ + 1 + i + 1)
              ≤ 1 * ((2 : ℝ)⁻¹) ^ (n₀ + 1 + i + 1) :=
                mul_le_mul_of_nonneg_right (zmod2_val_le_one _) (by positivity)
            _ = ((2 : ℝ)⁻¹) ^ (n₀ + 1 + i + 1) := one_mul _
        · simp only [h0, Nat.cast_zero, zero_mul]; positivity
      rw [tsum_inv_two_pow_tail (n₀ + 1)] at hlt
      linarith
  rcases zmod2_val_eq_zero_or_one (b₁ n₀) with h1 | h1 <;>
    rcases zmod2_val_eq_zero_or_one (b₂ n₀) with h2 | h2
  · exact (hspec (ZMod.val_injective 2 (h1.trans h2.symm))).elim
  · have hb1 : b₁ n₀ = 0 := ZMod.val_injective 2 h1
    have hb2 : b₂ n₀ = 1 := ZMod.val_injective 2 h2
    have h := hdir b₂ b₁ (fun ℓ hℓ => (hmin ℓ hℓ).symm) hb2 hb1 heq.symm
    exact ⟨n₀, Or.inr ⟨h.2, h.1⟩⟩
  · have hb1 : b₁ n₀ = 1 := ZMod.val_injective 2 h1
    have hb2 : b₂ n₀ = 0 := ZMod.val_injective 2 h2
    exact ⟨n₀, Or.inl (hdir b₁ b₂ hmin hb1 hb2 heq)⟩
  · exact (hspec (ZMod.val_injective 2 (h1.trans h2.symm))).elim

/-- Every real number has at most two binary expansions in `ℕ → ZMod 2`. -/
lemma dyadicReal_fiber_finite (a : ℝ) : {b : ℕ → ZMod 2 | dyadicReal b = a}.Finite := by
  by_cases h1 : ∃ b₁ : ℕ → ZMod 2, dyadicReal b₁ = a
  · obtain ⟨b₁, hb1⟩ := h1
    by_cases h2 : ∃ b₂ : ℕ → ZMod 2, dyadicReal b₂ = a ∧ b₂ ≠ b₁
    · obtain ⟨b₂, hb2, hne12⟩ := h2
      have hsub : {b : ℕ → ZMod 2 | dyadicReal b = a} ⊆ ({b₁, b₂} : Set (ℕ → ZMod 2)) := by
        intro b₃ hb3
        by_cases h31 : b₃ = b₁
        · exact Or.inl h31
        · by_cases h32 : b₃ = b₂
          · exact Or.inr h32
          · exfalso
            obtain ⟨n12, h12⟩ := dyadicReal_eq_imp_eventually_const hne12 (hb2.trans hb1.symm)
            obtain ⟨n31, h31'⟩ := dyadicReal_eq_imp_eventually_const h31 (hb3.trans hb1.symm)
            obtain ⟨n32, h32'⟩ := dyadicReal_eq_imp_eventually_const h32 (hb3.trans hb2.symm)
            let N := max n12 (max n31 n32) + 1
            have hN12 : n12 < N := by omega
            have hN31 : n31 < N := by omega
            have hN32 : n32 < N := by omega
            have h01 : (0 : ZMod 2) ≠ 1 := by decide
            rcases h12 with ⟨h2z, h1o⟩ | ⟨h2o, h1z⟩
            · rcases h31' with ⟨h3z, _⟩ | ⟨_, h1z'⟩
              · rcases h32' with ⟨_, h2o'⟩ | ⟨h3o, _⟩
                · exact h01 ((h2z N hN12).symm.trans (h2o' N hN32))
                · exact h01 ((h3z N hN31).symm.trans (h3o N hN32))
              · exact h01 ((h1z' N hN31).symm.trans (h1o N hN12))
            · rcases h31' with ⟨_, h1o'⟩ | ⟨h3o, _⟩
              · exact h01 ((h1z N hN12).symm.trans (h1o' N hN31))
              · rcases h32' with ⟨h3z', _⟩ | ⟨_, h2z'⟩
                · exact h01 ((h3z' N hN32).symm.trans (h3o N hN31))
                · exact h01 ((h2z' N hN32).symm.trans (h2o N hN12))
      exact (Set.finite_singleton b₂ |>.insert b₁).subset hsub
    · push Not at h2
      have hsub : {b : ℕ → ZMod 2 | dyadicReal b = a} ⊆ ({b₁} : Set (ℕ → ZMod 2)) :=
        fun b hb => by rw [Set.mem_singleton_iff]; exact h2 b hb
      exact (Set.finite_singleton b₁).subset hsub
  · push Not at h1
    have hempty : {b : ℕ → ZMod 2 | dyadicReal b = a} = ∅ := by
      ext b; simp [h1 b]
    rw [hempty]; exact Set.finite_empty

/-- `borelMS ℝ` is generated by open intervals `Ioo a b`. -/
lemma isPiSystem_Ioo_real :
    IsPiSystem (Set.range fun p : ℝ × ℝ => Set.Ioo p.1 p.2) := by
  rintro _ ⟨⟨a1, b1⟩, rfl⟩ _ ⟨⟨a2, b2⟩, rfl⟩ _
  exact ⟨⟨max a1 a2, min b1 b2⟩, by ext x; simp; tauto⟩

lemma generateFrom_Ioo_real :
    (borelMS ℝ) = MeasurableSpace.generateFrom (Set.range fun p : ℝ × ℝ => Set.Ioo p.1 p.2) := by
  apply le_antisymm
  · refine MeasurableSpace.generateFrom_le fun s hs => ?_
    have hs' : IsOpen s := hs
    let Q := {q : ℚ × ℚ | Set.Ioo (q.1 : ℝ) (q.2 : ℝ) ⊆ s}
    have heq : s = ⋃ q ∈ Q, Set.Ioo (q.1 : ℝ) (q.2 : ℝ) := by
      ext x
      constructor
      · intro hx
        rw [Metric.isOpen_iff] at hs'
        obtain ⟨ε, hε, hball⟩ := hs' x hx
        obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (sub_lt_self x hε)
        obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (lt_add_of_pos_right x hε)
        refine Set.mem_biUnion (x := (a, b)) (fun y hy => hball ?_) ⟨ha2, hb1⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      · rintro ⟨_, ⟨q, rfl⟩, _, ⟨hq, rfl⟩, hx⟩; exact hq hx
    rw [heq]
    exact MeasurableSet.biUnion (Set.to_countable Q) fun q _ =>
      MeasurableSpace.measurableSet_generateFrom ⟨((q.1 : ℝ), (q.2 : ℝ)), rfl⟩
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨⟨a, b⟩, rfl⟩
    exact measurableSet_Ioo_real a b

/-- `dyadicReal` is measurable from `ShiftSpace` to `(ℝ, borelMS ℝ)`. -/
lemma measurable_dyadicReal : Measurable dyadicReal := by
  -- Show preimages of `Ioi a` are measurable, hence `Ioo a b = Ioi a ∩ Iio b` are measurable
  have hIoi : ∀ a : ℝ, MeasurableSet (dyadicReal ⁻¹' Set.Ioi a) := by
    intro a
    have heq : dyadicReal ⁻¹' Set.Ioi a =
        ⋃ N : ℕ,
          {b : ℕ → ZMod 2 | a < ∑ ℓ ∈ Finset.range N, ((b ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ + 1)} := by
      ext b
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · intro h
        have htend := (summable_dyadicTerm b).hasSum.tendsto_sum_nat
        have hev := htend.eventually (isOpen_Ioi.mem_nhds h)
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
        exact ⟨N, hN N le_rfl⟩
      · rintro ⟨N, hN⟩
        exact lt_of_lt_of_le hN ((summable_dyadicTerm b).sum_le_tsum (Finset.range N)
          (fun _ _ => by positivity))
    rw [heq]
    refine MeasurableSet.iUnion fun N => ?_
    -- Depends only on the first `N` coordinates `Fin N` -> finite union of cylinders!
    let S : Set (Fin N → ZMod 2) :=
      {v | a < ∑ ℓ : Fin N, ((v ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ.val + 1)}
    have hcyl :
      {b : ℕ → ZMod 2 | a < ∑ ℓ ∈ Finset.range N, ((b ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ + 1)} =
        (fun b : ℕ → ZMod 2 => fun ℓ : Fin N => b ℓ.val) ⁻¹' S := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, S]
      rw [Fin.sum_univ_eq_sum_range (fun ℓ => ((b ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ + 1)) N]
    rw [hcyl]
    exact (measurable_pi_iff.mpr fun ℓ => measurable_pi_apply ℓ.val) MeasurableSet.of_discrete
  have hIio : ∀ b : ℝ, MeasurableSet (dyadicReal ⁻¹' Set.Iio b) := by
    intro b
    have heq : dyadicReal ⁻¹' Set.Iio b =
        ⋃ k : ℕ, (dyadicReal ⁻¹' Set.Ioi (b - ((k + 1 : ℕ) : ℝ)⁻¹))ᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_compl_iff, Set.mem_Ioi,
        not_lt]
      constructor
      · intro hlt
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        refine ⟨k, ?_⟩
        rw [one_div] at hk
        have : ((k + 1 : ℕ) : ℝ)⁻¹ = ((k : ℝ) + 1)⁻¹ := by norm_cast
        rw [this]; linarith
      · rintro ⟨k, hk⟩
        have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ := by positivity
        linarith
    rw [heq]
    exact MeasurableSet.iUnion fun k => (hIoi _).compl
  change @Measurable ShiftSpace ℝ _ (borelMS ℝ) dyadicReal
  rw [generateFrom_Ioo_real]
  refine measurable_generateFrom ?_
  rintro _ ⟨⟨a, b⟩, rfl⟩
  have heq : dyadicReal ⁻¹' Set.Ioo a b =
    (dyadicReal ⁻¹' Set.Ioi a) ∩ (dyadicReal ⁻¹' Set.Iio b) := by
    ext x; simp [Set.mem_Ioo]
  rw [heq]; exact (hIoi a).inter (hIio b)

/-- Canonical uniform probability measure on `[0, 1]` (Lebesgue measure on `[0, 1]`),
constructed as the pushforward of fair coin flips under `dyadicReal`. -/
noncomputable def unif01 : ProbMeas ℝ :=
  shiftMeasure.map dyadicReal measurable_dyadicReal

/-- Canonical uniform probability measure on `[-1/2, 1/2]`. -/
noncomputable def unifHalf : ProbMeas ℝ :=
  shiftMeasure.map (fun b => dyadicReal b - 1 / 2)
    ((measurable_of_continuous_borel (continuous_id.sub continuous_const)).comp
      measurable_dyadicReal)

/-- Every singleton in `ShiftSpace` is measurable and has `shiftMeasure = 0`. -/
lemma measurableSet_singleton_shift (b : ShiftSpace) : MeasurableSet ({b} : Set ShiftSpace) := by
  have heq : ({b} : Set ShiftSpace) = ⋂ ℓ : ℕ, (fun x : ShiftSpace => x ℓ) ⁻¹' {b ℓ} := by
    ext x; simp [funext_iff]
  rw [heq]
  exact MeasurableSet.iInter fun ℓ => (measurable_pi_apply ℓ) MeasurableSet.of_discrete

lemma uniformFintype_zmod2_singleton (z : ZMod 2) :
    ProbMeas.uniformFintype (ZMod 2) {z} = (2 : ℝ≥0∞)⁻¹ := by
  simp [ProbMeas.uniformFintype, ProbMeas.dirac, ZMod.card, Finset.filter_eq']

lemma shiftMeasure_singleton (b : ShiftSpace) : shiftMeasure {b} = 0 :=
  cantorProb_singleton_eq_zero _ b (fun ℓ => (uniformFintype_zmod2_singleton (b ℓ)).le)
    (measurableSet_singleton_shift b)

lemma unif01_singleton (a : ℝ) : unif01 {a} = 0 := by
  change shiftMeasure (dyadicReal ⁻¹' {a}) = 0
  have hfin := dyadicReal_fiber_finite a
  have heq : dyadicReal ⁻¹' {a} = ⋃ b ∈ hfin.toFinset, ({b} : Set ShiftSpace) := by
    ext b; simp [Set.Finite.mem_toFinset]
  rw [heq]
  apply le_antisymm _ (zero_le)
  calc shiftMeasure (⋃ b ∈ hfin.toFinset, ({b} : Set ShiftSpace))
      ≤ ∑ b ∈ hfin.toFinset, shiftMeasure {b} :=
        shiftMeasure.biUnion_finset_le hfin.toFinset _ fun b _ => measurableSet_singleton_shift b
    _ = 0 := by simp [shiftMeasure_singleton]

/-- MSB-first `n`-bit binary expansion of `k < 2^n`. -/
def msbBit (n k : ℕ) (ℓ : Fin n) : ZMod 2 :=
  if Nat.testBit k (n - 1 - ℓ.val) then 1 else 0

lemma sum_msbBit (n : ℕ) : ∀ k < 2 ^ n,
    ∑ ℓ : Fin n,
      ((msbBit n k ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ.val + 1) = (k : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; simp
  | succ n ih =>
    intro k hk
    have hq_lt : k / 2 < 2 ^ n := by
      have : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
      omega
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hfirst : ∑ ℓ : Fin n, ((msbBit (n + 1) k ℓ.castSucc).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ.val + 1) =
        ((k / 2 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
      rw [← ih (k / 2) hq_lt]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      have hbit : msbBit (n + 1) k ℓ.castSucc = msbBit n (k / 2) ℓ := by
        unfold msbBit
        simp only [Fin.val_castSucc]
        have hidx : n + 1 - 1 - ℓ.val = (n - 1 - ℓ.val) + 1 := by omega
        simp only [hidx, Nat.testBit_succ]
      rw [hbit]
    have hlast : ((msbBit (n + 1) k (Fin.last n)).val : ℝ) * ((2 : ℝ)⁻¹) ^ (n + 1) =
        ((k % 2 : ℕ) : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ) := by
      unfold msbBit
      have h0 : n + 1 - 1 - (Fin.last n).val = 0 := by simp
      rw [h0, Nat.testBit_zero]
      by_cases hodd : k % 2 = 1
      · simp [hodd, ZMod.val_one, div_eq_mul_inv]
      · have heven : k % 2 = 0 := by omega
        simp [heven]
    rw [hfirst, hlast]
    have hdiv : (k : ℝ) = 2 * ((k / 2 : ℕ) : ℝ) + ((k % 2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod k 2).symm
    have hpow : ((2 ^ (n + 1) : ℕ) : ℝ) = 2 * ((2 ^ n : ℕ) : ℝ) := by
      rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat]
    have h2n : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hdiv, hpow]
    field_simp

/-- Prefix-bit value of `b` on its first `n` bits as an integer in `{0, ..., 2^n - 1}`. -/
def prefixNat (n : ℕ) (b : ShiftSpace) : ℕ :=
  ∑ ℓ : Fin n, (b ℓ.val).val * 2 ^ (n - 1 - ℓ.val)

lemma prefixNat_lt (n : ℕ) (b : ShiftSpace) : prefixNat n b < 2 ^ n := by
  induction n with
  | zero => simp [prefixNat]
  | succ n ih =>
    unfold prefixNat
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h1 : ∑ ℓ : Fin n, (b ℓ.val).val * 2 ^ (n + 1 - 1 - ℓ.val) = 2 * prefixNat n b := by
      unfold prefixNat
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      have hidx : n + 1 - 1 - ℓ.val = (n - 1 - ℓ.val) + 1 := by omega
      rw [hidx, pow_succ]; ring
    have h2 : (b n).val * 2 ^ (n + 1 - 1 - n) ≤ 1 := by
      have hlt := (b n).val_lt
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      omega
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
    omega

lemma prefixNat_sum_real (n : ℕ) (b : ShiftSpace) :
    ∑ ℓ ∈ Finset.range n, ((b ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ + 1) =
      ((prefixNat n b : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
  rw [← Fin.sum_univ_eq_sum_range]
  unfold prefixNat
  rw [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1 - ℓ.val) * (2 : ℝ) ^ (ℓ.val + 1) := by
    rw [← pow_add]; congr 1; omega
  have h2n : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by norm_cast
  rw [h2n, hpow]
  have hnz : (2 : ℝ) ^ (n - 1 - ℓ.val) ≠ 0 := by positivity
  have hnz2 : (2 : ℝ) ^ (ℓ.val + 1) ≠ 0 := by positivity
  rw [mul_inv, ← mul_assoc, mul_assoc (((b ℓ.val).val : ℝ)), mul_inv_cancel₀ hnz, mul_one, inv_pow]

lemma prefixNat_eq_iff (n : ℕ) (b : ShiftSpace) {k : ℕ} (hk : k < 2 ^ n) :
    prefixNat n b = k ↔ ∀ ℓ : Fin n, b ℓ.val = msbBit n k ℓ := by
  constructor
  · intro heq
    induction n generalizing k with
    | zero => intro ℓ; exact Fin.elim0 ℓ
    | succ n ih =>
      have hsplit : prefixNat (n + 1) b = 2 * prefixNat n b + (b n).val := by
        conv_lhs => unfold prefixNat
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        have h1 : ∑ ℓ : Fin n, (b ℓ.val).val * 2 ^ (n + 1 - 1 - ℓ.val) = 2 * prefixNat n b := by
          unfold prefixNat; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          have hidx : n + 1 - 1 - ℓ.val = (n - 1 - ℓ.val) + 1 := by omega
          rw [hidx, pow_succ]; ring
        rw [h1]; simp
      have hbv := (b n).val_lt
      have hdiv : prefixNat n b = k / 2 := by omega
      have hmod : (b n).val = k % 2 := by omega
      have hqlt : k / 2 < 2 ^ n := by have : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n; omega
      have hpre := ih hqlt hdiv
      intro ℓ
      refine Fin.lastCases ?_ (fun i => ?_) ℓ
      · unfold msbBit
        simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, Nat.testBit_zero]
        by_cases h1 : k % 2 = 1
        · rw [ite_eq_left (by simp [h1])]
          exact ZMod.val_injective 2 (by rw [ZMod.val_one]; omega)
        · rw [ite_eq_right (by simp [h1])]
          exact ZMod.val_injective 2 (by rw [ZMod.val_zero]; omega)
      · have hbit : msbBit (n + 1) k i.castSucc = msbBit n (k / 2) i := by
          unfold msbBit
          simp only [Fin.val_castSucc]
          have hidx : n + 1 - 1 - i.val = (n - 1 - i.val) + 1 := by omega
          simp only [hidx, Nat.testBit_succ]
        rw [hbit]; exact hpre i
  · intro hall
    have hsum : ((prefixNat n b : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) = (k : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
      rw [← prefixNat_sum_real, ← sum_msbBit n k hk, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun ℓ _ => by rw [hall ℓ]
    have h2n : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
    have hreal : ((prefixNat n b : ℕ) : ℝ) = (k : ℝ) := (div_left_inj₀ h2n).mp hsum
    exact_mod_cast hreal

/-- Exact measure of every dyadic half-open cell `[k / 2^n, (k + 1) / 2^n)` under `unif01`. -/
lemma unif01_Ico_dyadic (n k : ℕ) (hk : k < 2 ^ n) :
    unif01 (Set.Ico ((k : ℝ) / ((2 ^ n : ℕ) : ℝ)) (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))) =
      ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
  let cyl : Set ShiftSpace := ((Finset.range n : Finset ℕ) : Set ℕ).pi
    (fun ℓ => if h : ℓ < n then {msbBit n k ⟨ℓ, h⟩} else Set.univ)
  have hcyl_m : MeasurableSet cyl :=
    MeasurableSet.pi (Finset.range n).countable_toSet fun _ _ => MeasurableSet.of_discrete
  have hcyl_prob : shiftMeasure cyl = ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [shiftMeasure, cantorProb_pi]
    have hterm : ∀ ℓ ∈ Finset.range n,
        ProbMeas.uniformFintype (ZMod 2) (if h : ℓ < n then {msbBit n k ⟨ℓ, h⟩} else Set.univ) =
        (2 : ℝ≥0∞)⁻¹ := by
      intro ℓ hℓ
      rw [dite_eq_left (Finset.mem_range.mp hℓ)]
      exact uniformFintype_zmod2_singleton _
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range,
      Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]
  -- Compare `dyadicReal ⁻¹' Ico (k/2^n) ((k+1)/2^n)` with `cyl`: they differ only on `dyadicReal
  -- ⁻¹' {k/2^n, (k+1)/2^n}`!
  let A := dyadicReal ⁻¹' Set.Ico ((k : ℝ) / ((2 ^ n : ℕ) : ℝ)) (((k + 1 : ℕ) : ℝ) /
    ((2 ^ n : ℕ) : ℝ))
  let E := (dyadicReal ⁻¹' {((k : ℝ) / ((2 ^ n : ℕ) : ℝ))}) ∪
           (dyadicReal ⁻¹' {(((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))})
  have hAm : MeasurableSet A := measurable_dyadicReal (measurableSet_Ico_real _ _)
  have hEm : MeasurableSet E :=
    (measurable_dyadicReal (measurableSet_singleton_real _)).union
    (measurable_dyadicReal (measurableSet_singleton_real _))
  have hE0 : shiftMeasure E = 0 := by
    apply le_antisymm _ (zero_le)
    have hsub := shiftMeasure.biUnion_finset_le ({0, 1} : Finset ℕ)
      (fun i => if i = 0 then dyadicReal ⁻¹' {((k : ℝ) / ((2 ^ n : ℕ) : ℝ))}
                else dyadicReal ⁻¹' {(((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))})
      (fun i _ =>
        by split_ifs <;> exact measurable_dyadicReal (measurableSet_singleton_real _))
    have hu : (⋃ i ∈ ({0, 1} : Finset ℕ),
        if i = 0 then dyadicReal ⁻¹' {((k : ℝ) / ((2 ^ n : ℕ) : ℝ))}
        else dyadicReal ⁻¹' {(((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))}) = E := by
      ext x; simp [E]
    rw [hu] at hsub
    refine hsub.trans ?_
    have h0 := unif01_singleton ((k : ℝ) / ((2 ^ n : ℕ) : ℝ))
    have h1 := unif01_singleton (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))
    simp only [Finset.sum_insert, Finset.mem_singleton, zero_ne_one, not_false_eq_true,
      Finset.sum_singleton, ↓reduceIte, one_ne_zero]
    change unif01 _ + unif01 _ ≤ 0
    rw [h0, h1, add_zero]
  have hdiff1 : A ⊆ cyl ∪ E := by
    intro b hb
    by_cases hcylb : b ∈ cyl
    · exact Or.inl hcylb
    · right
      have hne : prefixNat n b ≠ k := by
        intro heq; apply hcylb
        intro ℓ hℓ
        have hlt := Finset.mem_range.mp hℓ
        dsimp only
        rw [dite_eq_left hlt, Set.mem_singleton_iff]
        exact (prefixNat_eq_iff n b hk).mp heq ⟨ℓ, hlt⟩
      have hdecomp : dyadicReal b = ((prefixNat n b : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) +
          ∑' j : ℕ, ((b (j + n)).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + n + 1) := by
        unfold dyadicReal
        rw [← (summable_dyadicTerm b).sum_add_tsum_nat_add n, prefixNat_sum_real]
      have htail_nn : 0 ≤ ∑' j : ℕ, ((b (j + n)).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + n + 1) :=
        tsum_nonneg fun _ => by positivity
      have htail_le : ∑' j : ℕ, ((b (j + n)).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + n + 1) ≤
          ((2 ^ n : ℕ) : ℝ)⁻¹ := by
        have hs1 := (summable_dyadicTerm b).comp_injective (add_left_injective n)
        have hs2 := summable_inv_two_pow_succ.comp_injective (add_right_injective n)
        calc ∑' j : ℕ, ((b (j + n)).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + n + 1)
            ≤ ∑' j : ℕ, ((2 : ℝ)⁻¹) ^ (n + j + 1) := by
              refine hs1.tsum_le_tsum (fun j => ?_) hs2
              have : j + n + 1 = n + j + 1 := by omega
              rw [this]
              calc ((b (j + n)).val : ℝ) * ((2 : ℝ)⁻¹) ^ (n + j + 1)
                  ≤ 1 * ((2 : ℝ)⁻¹) ^ (n + j + 1) :=
                    mul_le_mul_of_nonneg_right (zmod2_val_le_one _) (by positivity)
                _ = ((2 : ℝ)⁻¹) ^ (n + j + 1) := one_mul _
          _ = ((2 : ℝ)⁻¹) ^ n := tsum_inv_two_pow_tail n
          _ = ((2 ^ n : ℕ) : ℝ)⁻¹ := by rw [inv_pow]; norm_cast
      have h2n_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left
        have hle1 : prefixNat n b + 1 ≤ k := hlt
        have hupper : dyadicReal b ≤ (k : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
          rw [hdecomp]
          calc ((prefixNat n b : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) +
                ∑' j : ℕ, ((b (j + n)).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + n + 1)
              ≤ ((prefixNat n b : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) + ((2 ^ n : ℕ) : ℝ)⁻¹ :=
                add_le_add_right htail_le _
            _ = ((prefixNat n b + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
                rw [Nat.cast_add, Nat.cast_one, add_div, one_div]
            _ ≤ (k : ℝ) / ((2 ^ n : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right (by exact_mod_cast hle1) h2n_pos.le
        exact le_antisymm hupper hb.1
      · exfalso
        have hge1 : k + 1 ≤ prefixNat n b := hgt
        have hlower : (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) ≤ dyadicReal b := by
          rw [hdecomp]
          calc (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))
              ≤ ((prefixNat n b : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right (by exact_mod_cast hge1) h2n_pos.le
            _ ≤ ((prefixNat n b : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) +
                ∑' j : ℕ, ((b (j + n)).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + n + 1) :=
                le_add_of_nonneg_right htail_nn
        exact not_le_of_gt hb.2 hlower
  have hdiff2 : cyl ⊆ A ∪ E := by
    intro b hcylb
    have heq_pre : prefixNat n b = k := (prefixNat_eq_iff n b hk).mpr fun ℓ => by
      have hmem := hcylb ℓ.val (Finset.mem_range.mpr ℓ.isLt)
      dsimp only at hmem
      rw [dite_eq_left ℓ.isLt, Set.mem_singleton_iff] at hmem
      exact hmem
    have hdecomp : dyadicReal b = (k : ℝ) / ((2 ^ n : ℕ) : ℝ) +
        ∑' j : ℕ, ((b (j + n)).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + n + 1) := by
      unfold dyadicReal
      rw [← (summable_dyadicTerm b).sum_add_tsum_nat_add n, prefixNat_sum_real, heq_pre]
    have htail_nn : 0 ≤ ∑' j : ℕ, ((b (j + n)).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + n + 1) :=
      tsum_nonneg fun _ => by positivity
    have htail_le : ∑' j : ℕ, ((b (j + n)).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + n + 1) ≤
        ((2 ^ n : ℕ) : ℝ)⁻¹ := by
      have hs1 := (summable_dyadicTerm b).comp_injective (add_left_injective n)
      have hs2 := summable_inv_two_pow_succ.comp_injective (add_right_injective n)
      calc ∑' j : ℕ, ((b (j + n)).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + n + 1)
          ≤ ∑' j : ℕ, ((2 : ℝ)⁻¹) ^ (n + j + 1) := by
            refine hs1.tsum_le_tsum (fun j => ?_) hs2
            have : j + n + 1 = n + j + 1 := by omega
            rw [this]
            calc ((b (j + n)).val : ℝ) * ((2 : ℝ)⁻¹) ^ (n + j + 1)
                ≤ 1 * ((2 : ℝ)⁻¹) ^ (n + j + 1) :=
                  mul_le_mul_of_nonneg_right (zmod2_val_le_one _) (by positivity)
              _ = ((2 : ℝ)⁻¹) ^ (n + j + 1) := one_mul _
        _ = ((2 : ℝ)⁻¹) ^ n := tsum_inv_two_pow_tail n
        _ = ((2 ^ n : ℕ) : ℝ)⁻¹ := by rw [inv_pow]; norm_cast
    have hlo : (k : ℝ) / ((2 ^ n : ℕ) : ℝ) ≤ dyadicReal b := by rw [hdecomp]; linarith
    have hhi : dyadicReal b ≤ ((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
      rw [hdecomp, Nat.cast_add, Nat.cast_one, add_div, one_div]; linarith
    rcases lt_or_eq_of_le hhi with hlt | heq_hi
    · exact Or.inl ⟨hlo, hlt⟩
    · exact Or.inr (Or.inr heq_hi)
  have hle1 : shiftMeasure A ≤ shiftMeasure cyl := by
    calc shiftMeasure A ≤ shiftMeasure (cyl ∪ E) := shiftMeasure.mono hAm (hcyl_m.union hEm) hdiff1
      _ = shiftMeasure (cyl ∪ (E \ cyl)) := by congr 1; ext x; by_cases h : x ∈ cyl <;> simp [h]
      _ = shiftMeasure cyl + shiftMeasure (E \ cyl) :=
          shiftMeasure.union_disjoint hcyl_m (hEm.diff hcyl_m) disjoint_sdiff_self_right
      _ ≤ shiftMeasure cyl + shiftMeasure E :=
          add_le_add_right (shiftMeasure.mono (hEm.diff hcyl_m) hEm Set.sdiff_subset) _
      _ = shiftMeasure cyl := by rw [hE0, add_zero]
  have hle2 : shiftMeasure cyl ≤ shiftMeasure A := by
    calc shiftMeasure cyl ≤ shiftMeasure (A ∪ E) := shiftMeasure.mono hcyl_m (hAm.union hEm) hdiff2
      _ = shiftMeasure (A ∪ (E \ A)) := by congr 1; ext x; by_cases h : x ∈ A <;> simp [h]
      _ = shiftMeasure A + shiftMeasure (E \ A) :=
          shiftMeasure.union_disjoint hAm (hEm.diff hAm) disjoint_sdiff_self_right
      _ ≤ shiftMeasure A + shiftMeasure E :=
          add_le_add_right (shiftMeasure.mono (hEm.diff hAm) hEm Set.sdiff_subset) _
      _ = shiftMeasure A := by rw [hE0, add_zero]
  exact (le_antisymm hle1 hle2).trans hcyl_prob

/-- Exact length formula for intervals inside `[0, 1]` under `unif01`. -/
lemma unif01_Ioo_of_subset {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unif01 (Set.Ioo a b) = ENNReal.ofReal (b - a) := by
  have hle_diff : ∀ ε : ℝ, 0 < ε →
      ENNReal.ofReal (b - a) ≤ unif01 (Set.Ioo a b) + ENNReal.ofReal ε ∧
      unif01 (Set.Ioo a b) ≤ ENNReal.ofReal (b - a) + ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (4 : ℝ) / ((2 ^ n : ℕ) : ℝ) < ε := by
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε / 4 by linarith)
      refine ⟨n + 1, ?_⟩
      have h1 : ((n : ℝ) + 1) ≤ ((2 ^ (n + 1) : ℕ) : ℝ) := by
        have hnat : n + 1 ≤ 2 ^ (n + 1) := le_of_lt (Nat.lt_two_pow_self (n := n + 1))
        exact_mod_cast hnat
      have h2 : (1 : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) h1
      have h4 : (4 : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ) = 4 * (1 / ((2 ^ (n + 1) : ℕ) : ℝ)) := by ring
      linarith
    have h2n_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
    have hb0 : 0 ≤ b := le_trans ha hab
    let K_hi : Finset ℕ := (Finset.range (2 ^ n)).filter fun k : ℕ =>
      a < (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) ∧ ((k : ℝ) / ((2 ^ n : ℕ) : ℝ)) < b
    let K_lo : Finset ℕ := (Finset.range (2 ^ n)).filter fun k : ℕ =>
      a < ((k : ℝ) / ((2 ^ n : ℕ) : ℝ)) ∧ (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) < b
    have hcov_hi : Set.Ioo a b ⊆ ⋃ k ∈ K_hi,
        Set.Ico ((k : ℝ) / ((2 ^ n : ℕ) : ℝ)) (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) := by
      intro x hx
      have hx0 : 0 ≤ x := le_trans ha hx.1.le
      have hx1 : x < 1 := lt_of_lt_of_le hx.2 hb
      let k : ℕ := Nat.floor (x * ((2 ^ n : ℕ) : ℝ))
      have hk_lt : k < 2 ^ n := by
        rw [Nat.floor_lt (by positivity)]
        have : x * ((2 ^ n : ℕ) : ℝ) < 1 * ((2 ^ n : ℕ) : ℝ) :=
          mul_lt_mul_of_pos_right hx1 h2n_pos
        simpa using this
      have hk_lo : (k : ℝ) / ((2 ^ n : ℕ) : ℝ) ≤ x := by
        rw [div_le_iff₀ h2n_pos]; exact Nat.floor_le (by positivity)
      have hk_hi : x < (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) := by
        rw [lt_div_iff₀ h2n_pos, Nat.cast_add, Nat.cast_one]
        exact Nat.lt_floor_add_one (x * ((2 ^ n : ℕ) : ℝ))
      refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt,
        lt_trans hx.1 hk_hi, lt_of_le_of_lt hk_lo hx.2⟩) ⟨hk_lo, hk_hi⟩
    have hcov_lo : (⋃ k ∈ K_lo,
        Set.Ico ((k : ℝ) / ((2 ^ n : ℕ) : ℝ)) (((k + 1 : ℕ) : ℝ) /
          ((2 ^ n : ℕ) : ℝ))) ⊆ Set.Ioo a b := by
      intro x hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨k, hk, hx1, hx2⟩ := hx
      have hkf := (Finset.mem_filter.mp hk).2
      exact ⟨lt_of_lt_of_le hkf.1 hx1, lt_trans hx2 hkf.2⟩
    have hdisj : ∀ (K : Finset ℕ), (K : Set ℕ).PairwiseDisjoint
        (fun k => Set.Ico ((k : ℝ) / ((2 ^ n : ℕ) : ℝ)) (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))) :=
          by
      intro K k1 _ k2 _ hne
      change Disjoint _ _
      rw [Set.disjoint_left]
      intro x h1 h2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((k1 + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) ≤ (k2 : ℝ) / ((2 ^ n : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hlt) h2n_pos.le
        linarith [h1.2, h2.1]
      · have hle : ((k2 + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) ≤ (k1 : ℝ) / ((2 ^ n : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hgt) h2n_pos.le
        linarith [h2.2, h1.1]
    have hmeas_union : ∀ K : Finset ℕ, K ⊆ Finset.range (2 ^ n) →
        unif01 (⋃ k ∈ K,
          Set.Ico ((k : ℝ) / ((2 ^ n : ℕ) : ℝ)) (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))) =
          ENNReal.ofReal ((K.card : ℝ) / ((2 ^ n : ℕ) : ℝ)) := by
      intro K hK
      rw [unif01.biUnion_finset_disjoint K _ (fun _ _ => measurableSet_Ico_real _ _) (hdisj K)]
      have hterm : ∀ k ∈ K,
          unif01 (Set.Ico ((k : ℝ) / ((2 ^ n : ℕ) : ℝ)) (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))) =
            ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ :=
        fun k hk => unif01_Ico_dyadic n k (Finset.mem_range.mp (hK hk))
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        ENNReal.ofReal_div_of_pos h2n_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
        div_eq_mul_inv]
    have hKhi_card : (K_hi.card : ℝ) / ((2 ^ n : ℕ) : ℝ) ≤ (b - a) + 4 / ((2 ^ n : ℕ) : ℝ) := by
      let lo := Nat.floor (a * ((2 ^ n : ℕ) : ℝ))
      let hi := Nat.floor (b * ((2 ^ n : ℕ) : ℝ)) + 1
      have hsub : K_hi ⊆ Finset.Ico lo hi := by
        intro k hk
        have hf := (Finset.mem_filter.mp hk).2
        rw [Finset.mem_Ico]
        constructor
        · by_contra hlt; push Not at hlt
          have h1 : ((k + 1 : ℕ) : ℝ) ≤ a * ((2 ^ n : ℕ) : ℝ) := by
            have hle : k + 1 ≤ lo := hlt
            exact (by
              exact_mod_cast hle : ((k + 1 : ℕ) : ℝ) ≤
              (lo : ℝ)).trans (Nat.floor_le (by positivity))
          have := (lt_div_iff₀ h2n_pos).mp hf.1; linarith
        · have h1 : (k : ℝ) < b * ((2 ^ n : ℕ) : ℝ) := (div_lt_iff₀ h2n_pos).mp hf.2
          have h2 : (k : ℝ) < (hi : ℝ) := by
            have := Nat.lt_floor_add_one (b * ((2 ^ n : ℕ) : ℝ))
            have hhi : (hi : ℝ) = (Nat.floor (b * ((2 ^ n : ℕ) : ℝ)) : ℝ) + 1 := by simp [hi]
            linarith
          exact_mod_cast h2
      have hcard : K_hi.card ≤ hi - lo := (Finset.card_le_card hsub).trans_eq (Nat.card_Ico lo hi)
      have hlo_ge : a * ((2 ^ n : ℕ) : ℝ) - 1 < (lo : ℝ) := by
        have := Nat.lt_floor_add_one (a * ((2 ^ n : ℕ) : ℝ)); linarith
      have hhi_le : (hi : ℝ) ≤ b * ((2 ^ n : ℕ) : ℝ) + 1 := by
        have hfl := Nat.floor_le (mul_nonneg hb0 h2n_pos.le)
        have hhi : (hi : ℝ) = (Nat.floor (b * ((2 ^ n : ℕ) : ℝ)) : ℝ) + 1 := by simp [hi]
        linarith
      have hcard_r : (K_hi.card : ℝ) ≤ (b - a) * ((2 ^ n : ℕ) : ℝ) + 4 := by
        by_cases hle : lo ≤ hi
        · have : (K_hi.card : ℝ) ≤ (hi : ℝ) - (lo : ℝ) := by
            have := Nat.cast_sub (R := ℝ) hle
            have h1 : (K_hi.card : ℝ) ≤ ((hi - lo : ℕ) : ℝ) := by exact_mod_cast hcard
            linarith
          linarith
        · have : hi - lo = 0 := Nat.sub_eq_zero_of_le (by omega)
          have hk0 : K_hi.card = 0 := by omega
          rw [hk0]
          simp only [CharP.cast_eq_zero, Nat.cast_pow, Nat.cast_ofNat, ge_iff_le]
          have hba0 : 0 ≤ (b - a) * ((2 ^ n : ℕ) : ℝ) := mul_nonneg (sub_nonneg.mpr hab) h2n_pos.le
          push_cast at hba0
          linarith
      rw [div_le_iff₀ h2n_pos]
      have : ((b - a) + 4 / ((2 ^ n : ℕ) : ℝ)) * ((2 ^ n : ℕ) : ℝ) =
          (b - a) * ((2 ^ n : ℕ) : ℝ) + 4 := by field_simp
      linarith
    have hKlo_card : (b - a) ≤ (K_lo.card : ℝ) / ((2 ^ n : ℕ) : ℝ) + 4 / ((2 ^ n : ℕ) : ℝ) := by
      let lo := Nat.floor (a * ((2 ^ n : ℕ) : ℝ)) + 1
      let hi := Nat.floor (b * ((2 ^ n : ℕ) : ℝ))
      by_cases hsmall : hi ≤ lo + 1
      · have h1 : b * ((2 ^ n : ℕ) : ℝ) < (hi : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (lo : ℝ) ≤ a * ((2 ^ n : ℕ) : ℝ) + 1 := by
          have := Nat.floor_le (show 0 ≤ a * ((2 ^ n : ℕ) : ℝ) by positivity)
          have hlo : (lo : ℝ) = (Nat.floor (a * ((2 ^ n : ℕ) : ℝ)) : ℝ) + 1 := by simp [lo]
          linarith
        have h3 : (hi : ℝ) ≤ (lo : ℝ) + 1 := by exact_mod_cast hsmall
        have hba : (b - a) * ((2 ^ n : ℕ) : ℝ) ≤ 4 := by linarith
        have hba' : b - a ≤ 4 / ((2 ^ n : ℕ) : ℝ) := (le_div_iff₀ h2n_pos).mpr hba
        have hnn : 0 ≤ (K_lo.card : ℝ) / ((2 ^ n : ℕ) : ℝ) := by positivity
        linarith
      · push Not at hsmall
        have hsub : Finset.Ico lo (hi - 1) ⊆ K_lo := by
          intro k hk
          rw [Finset.mem_Ico] at hk
          have hlt2n : k < 2 ^ n := by
            have hhi_le : (hi : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
              calc (hi : ℝ) ≤ b * ((2 ^ n : ℕ) : ℝ) := Nat.floor_le (mul_nonneg hb0 h2n_pos.le)
                _ ≤ 1 * ((2 ^ n : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hb h2n_pos.le
                _ = ((2 ^ n : ℕ) : ℝ) := one_mul _
            have hhi_nat : hi ≤ 2 ^ n := by exact_mod_cast hhi_le
            omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt2n, ?_, ?_⟩
          · rw [lt_div_iff₀ h2n_pos]
            have hlo_gt : a * ((2 ^ n : ℕ) : ℝ) < (lo : ℝ) := by
              have := Nat.lt_floor_add_one (a * ((2 ^ n : ℕ) : ℝ))
              have hlo : (lo : ℝ) = (Nat.floor (a * ((2 ^ n : ℕ) : ℝ)) : ℝ) + 1 := by simp [lo]
              linarith
            exact lt_of_lt_of_le hlo_gt (by exact_mod_cast hk.1)
          · rw [div_lt_iff₀ h2n_pos]
            have hhi_le : (hi : ℝ) ≤ b * ((2 ^ n : ℕ) : ℝ) :=
              Nat.floor_le (mul_nonneg hb0 h2n_pos.le)
            have hk_lt : k + 1 < hi := by omega
            exact lt_of_lt_of_le (by exact_mod_cast hk_lt) hhi_le
        have hcard : hi - 1 - lo ≤ K_lo.card := by
          simpa [Nat.card_Ico] using Finset.card_le_card hsub
        have h1 : b * ((2 ^ n : ℕ) : ℝ) < (hi : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (lo : ℝ) ≤ a * ((2 ^ n : ℕ) : ℝ) + 1 := by
          have := Nat.floor_le (show 0 ≤ a * ((2 ^ n : ℕ) : ℝ) by positivity)
          have hlo : (lo : ℝ) = (Nat.floor (a * ((2 ^ n : ℕ) : ℝ)) : ℝ) + 1 := by simp [lo]
          linarith
        have hcard_r : (hi : ℝ) - 1 - (lo : ℝ) ≤ (K_lo.card : ℝ) := by
          have hle1 : 1 ≤ hi := by omega
          have hle2 : lo ≤ hi - 1 := by omega
          have hc : ((hi - 1 - lo : ℕ) : ℝ) ≤ (K_lo.card : ℝ) := by exact_mod_cast hcard
          rw [Nat.cast_sub hle2, Nat.cast_sub hle1] at hc
          simpa using hc
        have hmul : (b - a) * ((2 ^ n : ℕ) : ℝ) ≤ (K_lo.card : ℝ) + 4 := by linarith
        rw [← mul_le_mul_iff_left₀ h2n_pos]
        have : ((K_lo.card : ℝ) / ((2 ^ n : ℕ) : ℝ) + 4 / ((2 ^ n : ℕ) : ℝ)) * ((2 ^ n : ℕ) : ℝ) =
            (K_lo.card : ℝ) + 4 := by field_simp
        linarith
    constructor
    · calc ENNReal.ofReal (b - a)
          ≤ ENNReal.ofReal ((K_lo.card : ℝ) / ((2 ^ n : ℕ) : ℝ) + 4 / ((2 ^ n : ℕ) : ℝ)) :=
            ENNReal.ofReal_le_ofReal hKlo_card
        _ = ENNReal.ofReal ((K_lo.card : ℝ) / ((2 ^ n : ℕ) : ℝ)) +
            ENNReal.ofReal (4 / ((2 ^ n : ℕ) : ℝ)) := ENNReal.ofReal_add (by positivity) (by
              positivity)
        _ = unif01 (⋃ k ∈ K_lo,
          Set.Ico ((k : ℝ) / ((2 ^ n : ℕ) : ℝ)) (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))) +
            ENNReal.ofReal (4 / ((2 ^ n : ℕ) : ℝ)) := by
            rw [hmeas_union K_lo (Finset.filter_subset _ _)]
        _ ≤ unif01 (Set.Ioo a b) + ENNReal.ofReal ε := by
            refine add_le_add (unif01.mono (MeasurableSet.biUnion K_lo.countable_toSet fun _ _ =>
              measurableSet_Ico_real _ _)
              (measurableSet_Ioo_real a b) hcov_lo) (ENNReal.ofReal_le_ofReal hn.le)
    · calc unif01 (Set.Ioo a b)
          ≤ unif01 (⋃ k ∈ K_hi,
            Set.Ico ((k : ℝ) / ((2 ^ n : ℕ) : ℝ)) (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))) :=
            unif01.mono (measurableSet_Ioo_real a b)
              (MeasurableSet.biUnion K_hi.countable_toSet fun _ _ =>
                measurableSet_Ico_real _ _) hcov_hi
        _ = ENNReal.ofReal ((K_hi.card : ℝ) / ((2 ^ n : ℕ) : ℝ)) :=
            hmeas_union K_hi (Finset.filter_subset _ _)
        _ ≤ ENNReal.ofReal ((b - a) + 4 / ((2 ^ n : ℕ) : ℝ)) := ENNReal.ofReal_le_ofReal hKhi_card
        _ = ENNReal.ofReal (b - a) + ENNReal.ofReal (4 / ((2 ^ n : ℕ) : ℝ)) :=
            ENNReal.ofReal_add (sub_nonneg.mpr hab) (by positivity)
        _ ≤ ENNReal.ofReal (b - a) + ENNReal.ofReal ε :=
            add_le_add_right (ENNReal.ofReal_le_ofReal hn.le) _
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have h := (hle_diff (ε : ℝ) (NNReal.coe_pos.mpr hε)).2
    simpa [ENNReal.ofReal_coe_nnreal] using h
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have h := (hle_diff (ε : ℝ) (NNReal.coe_pos.mpr hε)).1
    simpa [ENNReal.ofReal_coe_nnreal] using h

lemma unif01_Ioo (a b : ℝ) :
    unif01 (Set.Ioo a b) = ENNReal.ofReal (min 1 b - max 0 a) := by
  -- `dyadicReal` takes values in `[0, 1]`, and endpoints `{0}, {1}` have measure `0`
  have h01 : unif01 (Set.Ioo (0 : ℝ) 1) = 1 := by
    simpa using unif01_Ioo_of_subset le_rfl zero_le_one le_rfl
  have hcompl0 : unif01 (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
    rw [unif01.compl_eq (measurableSet_Ioo_real 0 1), h01, tsub_self]
  have hinter : unif01 (Set.Ioo a b) = unif01 (Set.Ioo a b ∩ Set.Ioo (0 : ℝ) 1) := by
    have hsplit : Set.Ioo a b =
      (Set.Ioo a b ∩ Set.Ioo (0 : ℝ) 1) ∪ (Set.Ioo a b ∩ (Set.Ioo (0 : ℝ) 1)ᶜ) := by
      ext x; by_cases h : x ∈ Set.Ioo (0 : ℝ) 1 <;> simp
    conv_lhs => rw [hsplit]
    rw [unif01.union_disjoint ((measurableSet_Ioo_real a b).inter (measurableSet_Ioo_real 0 1))
      ((measurableSet_Ioo_real a b).inter (measurableSet_Ioo_real 0 1).compl)
      (by rw [Set.disjoint_left]; rintro x ⟨_, h1⟩ ⟨_, h2⟩; exact h2 h1)]
    have hnull : unif01 (Set.Ioo a b ∩ (Set.Ioo (0 : ℝ) 1)ᶜ) = 0 :=
      le_antisymm
        ((unif01.mono ((measurableSet_Ioo_real a b).inter (measurableSet_Ioo_real 0 1).compl)
        (measurableSet_Ioo_real 0 1).compl Set.inter_subset_right).trans_eq hcompl0) (zero_le)
    rw [hnull, add_zero]
  rw [hinter]
  have heq : Set.Ioo a b ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (max 0 a) (min 1 b) := by
    ext x; simp; tauto
  rw [heq]
  by_cases hle : max 0 a ≤ min 1 b
  · exact unif01_Ioo_of_subset (le_max_left 0 a) hle (min_le_left 1 b)
  · have hempty : Set.Ioo (max 0 a) (min 1 b) = ∅ :=
      Set.Ioo_eq_empty (not_lt_of_ge (le_of_not_ge hle))
    rw [hempty, unif01.empty, ENNReal.ofReal_of_nonpos (by linarith)]


/-- Lebesgue integral of a nonnegative function on a probability space via dyadic scaling. -/
noncomputable def nnIntegral {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ K : ℕ, ((2 ^ K : ℕ) : ℝ≥0∞) * probExpect μ (fun x => min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)))

lemma measurable_pi_of_continuous {s : ℕ} {f : (Fin s → ℝ) → ℝ} (hf : Continuous f) :
    Measurable f := by
  have h := measurable_of_continuous_borel hf
  rwa [borelMS_pi_fin_eq s] at h

lemma measurable_add_real {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => f x + g x) := by
  let pair : α → (Fin 2 → ℝ) := fun x i => Fin.cases (f x) (fun _ => g x) i
  have hp : Measurable pair :=
    measurable_pi_iff.mpr fun i => Fin.cases hf (fun _ => hg) i
  have hsum : Measurable (fun v : Fin 2 → ℝ => v 0 + v 1) :=
    measurable_pi_of_continuous ((continuous_apply 0).add (continuous_apply 1))
  exact hsum.comp hp

lemma measurable_mul_real {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => f x * g x) := by
  let pair : α → (Fin 2 → ℝ) := fun x i => Fin.cases (f x) (fun _ => g x) i
  have hp : Measurable pair :=
    measurable_pi_iff.mpr fun i => Fin.cases hf (fun _ => hg) i
  have hmul : Measurable (fun v : Fin 2 → ℝ => v 0 * v 1) :=
    measurable_pi_of_continuous ((continuous_apply 0).mul (continuous_apply 1))
  exact hmul.comp hp

lemma measurable_neg_real {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) : Measurable (fun x => -f x) :=
  (measurable_of_continuous_borel continuous_neg).comp hf

lemma measurable_const_mul_real {α : Type*} [MeasurableSpace α] (c : ℝ) {f : α → ℝ}
    (hf : Measurable f) : Measurable (fun x => c * f x) :=
  (measurable_of_continuous_borel (continuous_const.mul continuous_id)).comp hf

lemma measurable_div_const_real {α : Type*} [MeasurableSpace α] (c : ℝ) {f : α → ℝ}
    (hf : Measurable f) : Measurable (fun x => f x / c) :=
  (measurable_of_continuous_borel (continuous_id.div_const c)).comp hf

lemma measurable_ite_real {α : Type*} [MeasurableSpace α] {S : Set α}
    [DecidablePred (· ∈ S)] (hS : MeasurableSet S) {f : α → ℝ} (hf : Measurable f) :
    Measurable (fun x => if x ∈ S then f x else 0) := by
  intro E hE
  have hpre : (fun x => if x ∈ S then f x else 0) ⁻¹' E =
      (f ⁻¹' E ∩ S) ∪ ((fun _ : α => (0 : ℝ)) ⁻¹' E ∩ Sᶜ) := by
    ext x; by_cases hx : x ∈ S
    · simp only [Set.mem_preimage, hx, ↓reduceIte, Set.mem_union, Set.mem_inter_iff,
        Set.mem_compl_iff,
        and_true, not_true_eq_false, and_false, or_false]
    · simp only [Set.mem_preimage, hx, ↓reduceIte, Set.mem_union, Set.mem_inter_iff,
        Set.mem_compl_iff,
        and_false, not_false_eq_true, and_true, false_or]
  rw [hpre]
  exact ((hf hE).inter hS).union ((measurable_const hE).inter hS.compl)

lemma measurable_finset_sum_real {α ι : Type*} [MeasurableSpace α] (I : Finset ι)
    (f : ι → α → ℝ) (hm : ∀ i ∈ I, Measurable (f i)) :
    Measurable (fun x => ∑ i ∈ I, f i x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [measurable_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact measurable_add_real (hm a (Finset.mem_insert_self a s))
      (ih fun i hi => hm i (Finset.mem_insert_of_mem hi))


/-! #### Exact `nnIntegral` and `unitCubeIntegral` Evaluation -/

lemma ennreal_div_div_nat (a : ℝ≥0∞) {m n : ℕ} (hm : m ≠ 0) (_hn : n ≠ 0) :
    a / (m : ℝ≥0∞) / (n : ℝ≥0∞) = a / ((m * n : ℕ) : ℝ≥0∞) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hm)) (Or.inl (ENNReal.natCast_ne_top m))]

/-- Halving identity `2 * probExpect μ (g / 2) = probExpect μ g` for `[0, 1]`-valued functions. -/
lemma probExpect_div_two {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {g : α → ℝ≥0∞} (hg : IsUnitMeasurable g) :
    (2 : ℝ≥0∞) * probExpect μ (fun x => g x / 2) = probExpect μ g := by
  have hg2 : IsUnitMeasurable (fun x => g x / 2) := by
    refine ⟨fun x => (ENNReal.div_le_of_le_mul (by
        calc g x ≤ 1 := hg.1 x
          _ ≤ 1 * 2 := by norm_num)),
      fun c => ?_, fun c => ?_⟩
    · have heq : {x | c ≤ g x / 2} = {x | c * 2 ≤ g x} := by
        ext x; simp only [Set.mem_ofPred_eq]
        rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      rw [heq]; exact hg.2.1 _
    · have heq : {x | c < g x / 2} = {x | c * 2 < g x} := by
        ext x; simp only [Set.mem_ofPred_eq]
        rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      rw [heq]; exact hg.2.2 _
  have hstep : ∀ n : ℕ, (2 : ℝ≥0∞) * dyadicL (n + 1) μ (fun x => g x / 2) = dyadicL n μ g := by
    intro n
    unfold dyadicL
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ, mul_two]
    rw [hpow, Finset.sum_range_add]
    have hzero : ∑ k ∈ Finset.range (2 ^ n),
        μ {x | ((2 ^ n + k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n + 2 ^ n : ℕ) : ℝ≥0∞) ≤ g x / 2} = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hempty : {x | ((2 ^ n + k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n + 2 ^ n : ℕ) : ℝ≥0∞) ≤ g x / 2} =
        ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        rw [← hpow]
        have h1 : (1 : ℝ≥0∞) / 2 < ((2 ^ n + k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ (n + 1) : ℕ) : ℝ≥0∞) := by
          have h12 : (1 : ℝ≥0∞) / 2 = ((2 ^ n : ℕ) : ℝ≥0∞) / ((2 ^ (n + 1) : ℕ) : ℝ≥0∞) := by
            rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv, one_mul, div_eq_mul_inv,
              ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
              mul_left_comm ((2 ^ n : ℕ) : ℝ≥0∞),
              ENNReal.mul_inv_cancel (ennreal_two_pow_ne_zero n) (ennreal_two_pow_ne_top n),
                mul_one]
          rw [h12]
          exact ennreal_div_lt_div_of_lt (by omega : 2 ^ n < 2 ^ n + k + 1) (n + 1)
        exact lt_of_le_of_lt (ENNReal.div_le_div_right (hg.1 x) 2) h1
      rw [hempty, μ.empty]
    rw [hzero, add_zero]
    have hlow : ∀ k ∈ Finset.range (2 ^ n),
        μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n + 2 ^ n : ℕ) : ℝ≥0∞) ≤ g x / 2} =
        μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ g x} := by
      intro k _
      congr 1; ext x; simp only [Set.mem_ofPred_eq]
      rw [← hpow, ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      have heq : ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ (n + 1) : ℕ) : ℝ≥0∞) * 2 =
          ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) := by
        rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
          mul_assoc, mul_assoc, mul_comm ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ (2 : ℝ≥0∞),
          ← mul_assoc (2 : ℝ≥0∞)⁻¹, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
          one_mul, div_eq_mul_inv]
      rw [heq]
    rw [Finset.sum_congr rfl hlow, ← hpow, pow_succ', Nat.cast_mul, Nat.cast_ofNat,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  unfold probExpect
  rw [ENNReal.mul_iSup]
  apply le_antisymm
  · refine iSup_le fun n => ?_
    calc (2 : ℝ≥0∞) * dyadicL n μ (fun x => g x / 2)
        ≤ (2 : ℝ≥0∞) * dyadicL (n + 1) μ (fun x => g x / 2) :=
          mul_le_mul_right (dyadicL_mono_step n μ hg2) 2
      _ = dyadicL n μ g := hstep n
      _ ≤ ⨆ m, dyadicL m μ g := le_iSup (fun m => dyadicL m μ g) n
  · refine iSup_le fun n => ?_
    rw [← hstep n]
    exact le_iSup (fun m => (2 : ℝ≥0∞) * dyadicL m μ (fun x => g x / 2)) (n + 1)

lemma probExpect_div_two_pow {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    (d : ℕ) {g : α → ℝ≥0∞} (hg : IsUnitMeasurable g) :
    ((2 ^ d : ℕ) : ℝ≥0∞) * probExpect μ (fun x => g x / ((2 ^ d : ℕ) : ℝ≥0∞)) = probExpect μ g := by
  induction d generalizing g with
  | zero => simp
  | succ d ih =>
    have hg2 : IsUnitMeasurable (fun x => g x / 2) := by
      refine ⟨fun x => ENNReal.div_le_of_le_mul (by
          calc g x ≤ 1 := hg.1 x
            _ ≤ 1 * 2 := by norm_num),
        fun c => ?_, fun c => ?_⟩
      · have : {x | c ≤ g x / 2} = {x | c * 2 ≤ g x} := by
          ext x; simp only [Set.mem_ofPred_eq]
          exact ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))
        rw [this]; exact hg.2.1 _
      · have : {x | c < g x / 2} = {x | c * 2 < g x} := by
          ext x; simp only [Set.mem_ofPred_eq]
          exact ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))
        rw [this]; exact hg.2.2 _
    have hdiv : (fun x => g x / ((2 ^ (d + 1) : ℕ) : ℝ≥0∞)) =
        fun x => (g x / 2) / ((2 ^ d : ℕ) : ℝ≥0∞) := by
      ext x
      rw [pow_succ', show ((2 : ℝ≥0∞)) = ((2 : ℕ) : ℝ≥0∞) from rfl,
        ennreal_div_div_nat (g x) (by norm_num) (pow_ne_zero d (by norm_num))]
    rw [hdiv, pow_succ', Nat.cast_mul, Nat.cast_ofNat, mul_assoc, ih hg2, probExpect_div_two μ hg]

lemma isUnitMeasurable_div_two_pow {α : Type*} [MeasurableSpace α]
    {f : α → ℝ≥0∞} {K : ℕ}
    (hle : ∀ x, f x ≤ ((2 ^ K : ℕ) : ℝ≥0∞))
    (hm1 : ∀ c : ℝ≥0∞, MeasurableSet {x | c ≤ f x})
    (hm2 : ∀ c : ℝ≥0∞, MeasurableSet {x | c < f x}) :
    IsUnitMeasurable (fun x => f x / ((2 ^ K : ℕ) : ℝ≥0∞)) := by
  have hnz := ennreal_two_pow_ne_zero K
  have hnt := ennreal_two_pow_ne_top K
  refine ⟨fun x => ENNReal.div_le_of_le_mul (by simpa using hle x), fun c => ?_, fun c => ?_⟩
  · have : {x | c ≤ f x / ((2 ^ K : ℕ) : ℝ≥0∞)} = {x | c * ((2 ^ K : ℕ) : ℝ≥0∞) ≤ f x} := by
      ext x; simp only [Set.mem_ofPred_eq]
      exact ENNReal.le_div_iff_mul_le (Or.inl hnz) (Or.inl hnt)
    rw [this]; exact hm1 _
  · have : {x | c < f x / ((2 ^ K : ℕ) : ℝ≥0∞)} = {x | c * ((2 ^ K : ℕ) : ℝ≥0∞) < f x} := by
      ext x; simp only [Set.mem_ofPred_eq]
      exact ENNReal.lt_div_iff_mul_lt (Or.inl hnz) (Or.inl hnt)
    rw [this]; exact hm2 _


end SolveAll.LinearSubspaceFiniteSampleFWERPower

end

end Papers.subspace_detection_fwer
