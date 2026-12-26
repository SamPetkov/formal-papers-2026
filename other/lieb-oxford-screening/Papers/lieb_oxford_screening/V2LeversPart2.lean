module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Local Charge Fluctuations and a Screening Bound for the Lieb-Oxford Constant",
Hexagon 2612.03324v1 (2026), https://hexagonmath.org/2612.03324v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/lieb-oxford-screening/tree/98e163b25435f85fc38aae70f351b424f0ceaa53
-/

public import Papers.lieb_oxford_screening.V2LeversPart1

/-!
# Lieb-Oxford V2 Frontier Levers (Part 2: Tent Packing, Directional Gradient, Frontier Closure)
-/

namespace Papers.lieb_oxford_screening

@[expose] public section

namespace LiebOxford
open scoped BigOperators

/-! ### 2. Lever 2: Linear Tent `Ω_tent`, Triple Sum-of-Squares Packing, and Shifted Slab Lens -/

/-- Linear-tent compact packing weight `Ω_tent(r) = min(1, max(0, (D - r) / (2 (D - a))))`. -/
noncomputable def omegaTent (D a r : ℝ) : ℝ :=
  min 1 (max 0 ((D - r) / (2 * (D - a))))

/-- Expansion of `normSq3 (sum3 Finset.univ u)` into diagonal + twice upper-triangular inner
    products. -/
lemma normSq3_sum3_eq {k : ℕ} (u : Fin k → Vec3) :
    normSq3 (sum3 Finset.univ u) =
      (∑ i : Fin k, normSq3 (u i)) +
        2 * ∑ i : Fin k, ∑ j : Fin k, if i < j then dot3 (u i) (u j) else 0 := by
  have h1d : ∀ a : Fin k → ℝ,
      (∑ i : Fin k, a i) ^ 2 =
        (∑ i : Fin k, (a i) ^ 2) +
          2 * ∑ i : Fin k, ∑ j : Fin k, if i < j then a i * a j else 0 := by
    intro a
    have hsq : (∑ i : Fin k, a i) ^ 2 = ∑ i : Fin k, ∑ j : Fin k, a i * a j := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    have hsplit : ∀ i j : Fin k,
        a i * a j = (if i = j then a i * a j else 0) + (if i = j then 0 else a i * a j) := by
      intro i j; split_ifs <;> ring
    have hsum : ∑ i : Fin k, ∑ j : Fin k, a i * a j =
        (∑ i : Fin k, ∑ j : Fin k, if i = j then a i * a j else 0) +
        (∑ i : Fin k, ∑ j : Fin k, if i = j then 0 else a i * a j) := by
      calc ∑ i : Fin k, ∑ j : Fin k, a i * a j
          = ∑ i : Fin k, ∑ j : Fin k,
              ((if i = j then a i * a j else 0) + (if i = j then 0 else a i * a j)) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
        _ = (∑ i : Fin k, ∑ j : Fin k, if i = j then a i * a j else 0) +
            (∑ i : Fin k, ∑ j : Fin k, if i = j then 0 else a i * a j) := by
            simp_rw [Finset.sum_add_distrib]
    have hdiag : (∑ i : Fin k, ∑ j : Fin k, if i = j then a i * a j else 0) =
        ∑ i : Fin k, (a i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i), sq]
    let g : Fin k → Fin k → ℝ := fun i j => if i = j then 0 else a i * a j
    have hsym : ∀ i j, g j i = g i j := by
      intro i j; dsimp only [g]; by_cases h : i = j <;> simp [h, eq_comm, mul_comm]
    have hg0 : ∀ i, g i i = 0 := by intro i; simp [g]
    have hoff := double_sum_symm_eq_two_mul_lt g hsym hg0
    have hlt : (∑ i : Fin k, ∑ j : Fin k, if i < j then g i j else 0) =
        ∑ i : Fin k, ∑ j : Fin k, if i < j then a i * a j else 0 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i < j
      · rw [ite_eq_left h, ite_eq_left h]; dsimp only [g]; rw [ite_eq_right (ne_of_lt h)]
      · rw [ite_eq_right h, ite_eq_right h]
    rw [hsq, hsum, hdiag, show (∑ i : Fin k, ∑ j : Fin k, if i = j then 0 else a i * a j) =
      ∑ i : Fin k, ∑ j : Fin k, g i j from rfl, hoff, hlt]
  have hx := h1d (fun i => (u i).1)
  have hy := h1d (fun i => (u i).2.1)
  have hz := h1d (fun i => (u i).2.2)
  have hlhs : normSq3 (sum3 Finset.univ u) =
      (∑ i : Fin k, (u i).1) ^ 2 + (∑ i : Fin k, (u i).2.1) ^ 2 + (∑ i : Fin k,
        (u i).2.2) ^ 2 := rfl
  have hd : (∑ i : Fin k, normSq3 (u i)) =
      (∑ i : Fin k, (u i).1 ^ 2) + (∑ i : Fin k, (u i).2.1 ^ 2) + (∑ i : Fin k, (u i).2.2 ^ 2) := by
    unfold normSq3
    simp_rw [Finset.sum_add_distrib]
  have hcross :
      (∑ i : Fin k, ∑ j : Fin k, if i < j then dot3 (u i) (u j) else 0) =
      (∑ i : Fin k, ∑ j : Fin k, if i < j then (u i).1 * (u j).1 else 0) +
      (∑ i : Fin k, ∑ j : Fin k, if i < j then (u i).2.1 * (u j).2.1 else 0) +
      (∑ i : Fin k, ∑ j : Fin k, if i < j then (u i).2.2 * (u j).2.2 else 0) := by
    have hpt : ∀ i j : Fin k,
        (if i < j then dot3 (u i) (u j) else 0) =
        (if i < j then (u i).1 * (u j).1 else 0) +
        (if i < j then (u i).2.1 * (u j).2.1 else 0) +
        (if i < j then (u i).2.2 * (u j).2.2 else 0) := by
      intro i j
      split_ifs
      · unfold dot3; ring
      · ring
    simp_rw [hpt, Finset.sum_add_distrib]
  rw [hlhs, hd, hcross]
  linarith

/-- **Exact Unit-Vector `S₁ · H` Identity (Lever 2):**
For `k` sites `x : Fin k → Vec3`, center `y : Vec3`, and positive radii `r i > 0` satisfying
`‖x_i - y‖² = r_i²`, setting `u_i = r_i⁻¹ (x_i - y)` yields
`(∑ r_i)(∑ r_i⁻¹) = ‖∑ u_i‖² + ∑_{i < j} ‖x_i - x_j‖² / (r_i r_j)`. -/
theorem unit_vector_S1_H_identity {k : ℕ} (x : Fin k → Vec3) (y : Vec3) (r : Fin k → ℝ)
    (hr : ∀ i, 0 < r i) (hdist : ∀ i, normSq3 (sub3 (x i) y) = (r i) ^ 2) :
    (∑ i : Fin k, r i) * (∑ i : Fin k, (r i)⁻¹) =
      normSq3 (sum3 Finset.univ (fun i => smul3 (r i)⁻¹ (sub3 (x i) y))) +
        ∑ i : Fin k, ∑ j : Fin k, if i < j then normSq3 (sub3 (x i) (x j)) / (r i *
          r j) else 0 := by
  set u : Fin k → Vec3 := fun i => smul3 (r i)⁻¹ (sub3 (x i) y)
  have hu_norm : ∀ i : Fin k, normSq3 (u i) = 1 := by
    intro i
    have hexp : normSq3 (u i) = ((r i)⁻¹) ^ 2 * normSq3 (sub3 (x i) y) := by
      dsimp only [u]; unfold normSq3 smul3; ring
    rw [hexp, hdist i]
    field [(hr i).ne']
  have hpair : ∀ i j : Fin k,
      2 * dot3 (u i) (u j) + normSq3 (sub3 (x i) (x j)) / (r i * r j) =
        r i / r j + r j / r i := by
    intro i j
    have hcos : normSq3 (sub3 (x i) (x j)) =
        normSq3 (sub3 (x i) y) + normSq3 (sub3 (x j) y) - 2 *
          dot3 (sub3 (x i) y) (sub3 (x j) y) := by
      unfold normSq3 sub3 dot3; ring
    have hdot : dot3 (u i) (u j) = dot3 (sub3 (x i) y) (sub3 (x j) y) / (r i * r j) := by
      dsimp only [u]; unfold dot3 smul3; field [(hr i).ne', (hr j).ne']
    rw [hdot, hcos, hdist i, hdist j]
    field [(hr i).ne', (hr j).ne']
  rw [normSq3_sum3_eq u]
  have hsum_u : (∑ i : Fin k, normSq3 (u i)) = (k : ℝ) := by
    simp_rw [hu_norm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hrhs_comb :
      2 * (∑ i : Fin k, ∑ j : Fin k, if i < j then dot3 (u i) (u j) else 0) +
        (∑ i : Fin k, ∑ j : Fin k, if i < j then normSq3 (sub3 (x i) (x j)) / (r i * r j) else 0) =
      ∑ i : Fin k, ∑ j : Fin k, if i < j then (r i / r j + r j / r i) else 0 := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · exact hpair i j
    · ring
  have hlhs_exp :
      (∑ i : Fin k, r i) * (∑ j : Fin k, (r j)⁻¹) =
        (k : ℝ) + ∑ i : Fin k, ∑ j : Fin k, if i < j then (r i / r j + r j / r i) else 0 := by
    have hprod : (∑ i : Fin k, r i) * (∑ j : Fin k, (r j)⁻¹) =
        ∑ i : Fin k, ∑ j : Fin k, r i / r j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hsplit : ∀ i j : Fin k,
        r i / r j = (if i = j then (1 : ℝ) else 0) + (if i < j then r i / r j else 0) +
          (if j < i then r i / r j else 0) := by
      intro i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [ite_eq_right (ne_of_lt hij), ite_eq_left hij,
        ite_eq_right (not_lt.mpr (le_of_lt hij))]; ring
      · rw [ite_eq_left rfl, ite_eq_right (lt_irrefl i), div_self (hr i).ne']; ring
      · rw [ite_eq_right (ne_of_gt hji), ite_eq_right (not_lt.mpr (le_of_lt hji)),
        ite_eq_left hji]; ring
    have hsum_all : ∑ i : Fin k, ∑ j : Fin k, r i / r j =
        (∑ i : Fin k, ∑ j : Fin k, if i = j then (1 : ℝ) else 0) +
        (∑ i : Fin k, ∑ j : Fin k, if i < j then r i / r j else 0) +
        (∑ i : Fin k, ∑ j : Fin k, if j < i then r i / r j else 0) := by
      calc ∑ i : Fin k, ∑ j : Fin k, r i / r j
          = ∑ i : Fin k, ∑ j : Fin k,
              ((if i = j then (1 : ℝ) else 0) + (if i < j then r i / r j else 0) +
                (if j < i then r i / r j else 0)) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
        _ = (∑ i : Fin k, ∑ j : Fin k, if i = j then (1 : ℝ) else 0) +
            (∑ i : Fin k, ∑ j : Fin k, if i < j then r i / r j else 0) +
            (∑ i : Fin k, ∑ j : Fin k, if j < i then r i / r j else 0) := by
            simp_rw [Finset.sum_add_distrib]
    have hdiag : (∑ i : Fin k, ∑ j : Fin k, if i = j then (1 : ℝ) else 0) = (k : ℝ) := by
      have hrow : ∀ i : Fin k, (∑ j : Fin k, if i = j then (1 : ℝ) else 0) = 1 := fun i => by
        rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hswap : (∑ i : Fin k, ∑ j : Fin k, if j < i then r i / r j else 0) =
        ∑ i : Fin k, ∑ j : Fin k, if i < j then r j / r i else 0 := by
      rw [Finset.sum_comm]
    rw [hprod, hsum_all, hdiag, hswap, add_assoc]
    congr 1
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [hsum_u, add_assoc, hrhs_comb, hlhs_exp]

/-- **Triple Sum-of-Squares Identity (Unordered Form, Lever 2):**
For any `r : Fin k → ℝ` with `∀ i, 0 < r i`,
`2 (2 S₁ ∑_{i<j} (r_i r_j)⁻¹ - k(k-1) H) = ∑_{α,β,γ : γ ≠ α ∧ γ ≠ β} (r_α - r_β)² / (r_α r_β r_γ)`.
-/
theorem triple_sos_identity_all {k : ℕ} (r : Fin k → ℝ) (hr : ∀ i, 0 < r i) :
    2 * (2 * (∑ i : Fin k, r i) *
          (∑ i : Fin k, ∑ j : Fin k, if i < j then 1 / (r i * r j) else 0) -
        (k : ℝ) * ((k : ℝ) - 1) * (∑ i : Fin k, (r i)⁻¹)) =
      ∑ α : Fin k, ∑ β : Fin k, ∑ γ : Fin k,
        if γ ≠ α ∧ γ ≠ β then (r α - r β) ^ 2 / (r α * r β * r γ) else 0 := by
  set S₁ : ℝ := ∑ i : Fin k, r i
  set H : ℝ := ∑ i : Fin k, (r i)⁻¹
  set Q2 : ℝ := ∑ i : Fin k, (r i)⁻¹ ^ 2
  have hPinv : 2 * (∑ i : Fin k, ∑ j : Fin k, if i < j then 1 / (r i * r j) else 0) =
    H ^ 2 - Q2 := by
    let g : Fin k → Fin k → ℝ := fun i j => if i = j then 0 else 1 / (r i * r j)
    have hsym : ∀ i j, g j i = g i j := by
      intro i j; dsimp only [g]; by_cases h : i = j <;> simp [h, eq_comm, mul_comm]
    have hg0 : ∀ i, g i i = 0 := by intro i; simp [g]
    have hdbl := double_sum_symm_eq_two_mul_lt g hsym hg0
    have hlt : (∑ i : Fin k, ∑ j : Fin k, if i < j then g i j else 0) =
        ∑ i : Fin k, ∑ j : Fin k, if i < j then 1 / (r i * r j) else 0 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i < j
      · rw [ite_eq_left h, ite_eq_left h]; dsimp only [g]; rw [ite_eq_right (ne_of_lt h)]
      · rw [ite_eq_right h, ite_eq_right h]
    have hH2 : H ^ 2 = ∑ i : Fin k, ∑ j : Fin k, 1 / (r i * r j) := by
      dsimp only [H]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by field [(hr i).ne', (hr j).ne']
    have hsplit : ∀ i j : Fin k,
        1 / (r i * r j) = g i j + (if i = j then (r i)⁻¹ ^ 2 else 0) := by
      intro i j; dsimp only [g]
      by_cases h : i = j
      · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, zero_add]; field [(hr i).ne']
      · rw [ite_eq_right h, ite_eq_right h, add_zero]
    have hsum : H ^ 2 = (∑ i : Fin k, ∑ j : Fin k, g i j) + Q2 := by
      rw [hH2]
      simp_rw [hsplit, Finset.sum_add_distrib]
      congr 1
      dsimp only [Q2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]
    linarith
  have hinner : ∀ α β : Fin k,
      (∑ γ : Fin k, if γ ≠ α ∧ γ ≠ β then (r α - r β) ^ 2 / (r α * r β * r γ) else 0) =
        ((r α - r β) ^ 2 / (r α * r β)) * (H - (r α)⁻¹ - (r β)⁻¹) := by
    intro α β
    by_cases hab : α = β
    · subst hab
      simp
    · have hfac : ∀ γ : Fin k,
          (if γ ≠ α ∧ γ ≠ β then (r α - r β) ^ 2 / (r α * r β * r γ) else 0) =
          ((r α - r β) ^ 2 / (r α * r β)) * (if γ ≠ α ∧ γ ≠ β then (r γ)⁻¹ else 0) := by
        intro γ; split_ifs
        · field [(hr α).ne', (hr β).ne', (hr γ).ne']
        · ring
      simp_rw [hfac, ← Finset.mul_sum]
      congr 1
      have hpart : ∀ γ : Fin k,
          (r γ)⁻¹ = (if γ ≠ α ∧ γ ≠ β then (r γ)⁻¹ else 0) +
            (if α = γ then (r γ)⁻¹ else 0) + (if β = γ then (r γ)⁻¹ else 0) := by
        intro γ
        by_cases h1 : α = γ
        · subst h1
          rw [ite_eq_right (by intro h; exact h.1 rfl), ite_eq_left rfl,
            ite_eq_right (Ne.symm hab)]; ring
        · by_cases h2 : β = γ
          · subst h2
            rw [ite_eq_right (by intro h; exact h.2 rfl), ite_eq_right h1, ite_eq_left rfl]; ring
          · rw [ite_eq_left ⟨Ne.symm h1, Ne.symm h2⟩, ite_eq_right h1, ite_eq_right h2]; ring
      have htot : H =
          (∑ γ : Fin k, if γ ≠ α ∧ γ ≠ β then (r γ)⁻¹ else 0) +
          (∑ γ : Fin k, if α = γ then (r γ)⁻¹ else 0) +
          (∑ γ : Fin k, if β = γ then (r γ)⁻¹ else 0) := by
        calc H = ∑ γ : Fin k, (r γ)⁻¹ := rfl
          _ = ∑ γ : Fin k,
                ((if γ ≠ α ∧ γ ≠ β then (r γ)⁻¹ else 0) +
                  (if α = γ then (r γ)⁻¹ else 0) + (if β = γ then (r γ)⁻¹ else 0)) :=
              Finset.sum_congr rfl fun γ _ => hpart γ
          _ = (∑ γ : Fin k, if γ ≠ α ∧ γ ≠ β then (r γ)⁻¹ else 0) +
              (∑ γ : Fin k, if α = γ then (r γ)⁻¹ else 0) +
              (∑ γ : Fin k, if β = γ then (r γ)⁻¹ else 0) := by
              simp_rw [Finset.sum_add_distrib]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ α),
          Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ β)] at htot
      linarith
  have hexp : ∀ α β : Fin k,
      ((r α - r β) ^ 2 / (r α * r β)) * (H - (r α)⁻¹ - (r β)⁻¹) =
        H * (r α * (r β)⁻¹ - 2 + r β * (r α)⁻¹) -
        ((r β)⁻¹ - 2 * (r α)⁻¹ + r β * (r α)⁻¹ ^ 2) -
        ((r α)⁻¹ - 2 * (r β)⁻¹ + r α * (r β)⁻¹ ^ 2) := by
    intro α β
    field [(hr α).ne', (hr β).ne']
  have hrhs_step :
      (∑ α : Fin k, ∑ β : Fin k, ∑ γ : Fin k,
        if γ ≠ α ∧ γ ≠ β then (r α - r β) ^ 2 / (r α * r β * r γ) else 0) =
      H * (∑ α : Fin k, ∑ β : Fin k, (r α * (r β)⁻¹ - 2 + r β * (r α)⁻¹)) -
      (∑ α : Fin k, ∑ β : Fin k, ((r β)⁻¹ - 2 * (r α)⁻¹ + r β * (r α)⁻¹ ^ 2)) -
      (∑ α : Fin k, ∑ β : Fin k, ((r α)⁻¹ - 2 * (r β)⁻¹ + r α * (r β)⁻¹ ^ 2)) := by
    simp_rw [hinner, hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hterm1 : (∑ α : Fin k, ∑ β : Fin k, (r α * (r β)⁻¹ - 2 + r β * (r α)⁻¹)) =
      2 * S₁ * H - 2 * (k : ℝ) ^ 2 := by
    have ha : (∑ α : Fin k, ∑ β : Fin k, r α * (r β)⁻¹) = S₁ * H := by
      dsimp only [S₁, H]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => (Finset.mul_sum Finset.univ _ _).symm
    have hb : (∑ α : Fin k, ∑ β : Fin k, r β * (r α)⁻¹) = S₁ * H := by
      rw [Finset.sum_comm]; exact ha
    have hc : (∑ _α : Fin k, ∑ _β : Fin k, (2 : ℝ)) = 2 * (k : ℝ) ^ 2 := by
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [ha, hb, hc]; ring
  have hterm2 : (∑ α : Fin k, ∑ β : Fin k, ((r β)⁻¹ - 2 * (r α)⁻¹ + r β * (r α)⁻¹ ^ 2)) =
      -(k : ℝ) * H + S₁ * Q2 := by
    have ha : (∑ _α : Fin k, ∑ β : Fin k, (r β)⁻¹) = (k : ℝ) * H := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hb : (∑ α : Fin k, ∑ _β : Fin k, 2 * (r α)⁻¹) = 2 * (k : ℝ) * H := by
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      dsimp only [H]; ring
    have hc : (∑ α : Fin k, ∑ β : Fin k, r β * (r α)⁻¹ ^ 2) = S₁ * Q2 := by
      have hswap : (∑ α : Fin k, ∑ β : Fin k, r β * (r α)⁻¹ ^ 2) =
          ∑ β : Fin k, ∑ α : Fin k, r β * (r α)⁻¹ ^ 2 := Finset.sum_comm
      rw [hswap]; dsimp only [S₁, Q2]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ => (Finset.mul_sum Finset.univ _ _).symm
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [ha, hb, hc]; ring
  have hterm3 : (∑ α : Fin k, ∑ β : Fin k, ((r α)⁻¹ - 2 * (r β)⁻¹ + r α * (r β)⁻¹ ^ 2)) =
      -(k : ℝ) * H + S₁ * Q2 := by
    rw [Finset.sum_comm]; exact hterm2
  rw [hrhs_step, hterm1, hterm2, hterm3]
  have hlhs_eq :
      2 * (2 * S₁ * (∑ i : Fin k, ∑ j : Fin k, if i < j then 1 / (r i * r j) else 0) -
        (k : ℝ) * ((k : ℝ) - 1) * H) =
      2 * (S₁ * (H ^ 2 - Q2) - (k : ℝ) * ((k : ℝ) - 1) * H) := by
    have hmul : 2 * S₁ * (∑ i : Fin k, ∑ j : Fin k, if i < j then 1 / (r i * r j) else 0) =
        S₁ * (2 * (∑ i : Fin k, ∑ j : Fin k, if i < j then 1 / (r i * r j) else 0)) := by ring
    rw [hmul, hPinv]
  rw [hlhs_eq]
  ring

/-- **Exact Ordered Triple Sum-of-Squares Identity (Lever 2, `V2_HOSTILE_AUDIT.md`):**
`2 S₁ ∑_{i<j} (r_i r_j)⁻¹ - k(k-1) H = ∑_{α<β<γ} ((r_α-r_β)² + (r_β-r_γ)² + (r_γ-r_α)²) / (r_α r_β
r_γ)`. -/
theorem triple_sos_identity_ordered {k : ℕ} (r : Fin k → ℝ) (hr : ∀ i, 0 < r i) :
    2 * (∑ i : Fin k, r i) *
        (∑ i : Fin k, ∑ j : Fin k, if i < j then 1 / (r i * r j) else 0) -
      (k : ℝ) * ((k : ℝ) - 1) * (∑ i : Fin k, (r i)⁻¹) =
    ∑ α : Fin k, ∑ β : Fin k, ∑ γ : Fin k,
      if α < β ∧ β < γ then
        ((r α - r β) ^ 2 + (r β - r γ) ^ 2 + (r γ - r α) ^ 2) / (r α * r β * r γ)
      else 0 := by
  set f : Fin k → Fin k → Fin k → ℝ := fun a b c => (r a - r b) ^ 2 / (r a * r b * r c)
  have hf_sym : ∀ a b c : Fin k, f b a c = f a b c := by
    intro a b c; dsimp only [f]; ring
  have hf_diag : ∀ a c : Fin k, f a a c = 0 := by
    intro a c; dsimp only [f]; ring
  have hsplit : ∀ α β γ : Fin k,
      (if γ ≠ α ∧ γ ≠ β then f α β γ else 0) =
        (if α < β ∧ β < γ then f α β γ else 0) +
        (if β < α ∧ α < γ then f α β γ else 0) +
        (if α < γ ∧ γ < β then f α β γ else 0) +
        (if γ < α ∧ α < β then f α β γ else 0) +
        (if β < γ ∧ γ < α then f α β γ else 0) +
        (if γ < β ∧ β < α then f α β γ else 0) := by
    intro α β γ
    rcases lt_trichotomy α β with hab | rfl | hba
    · rcases lt_trichotomy β γ with hbc | rfl | hcb
      · have hac : α < γ := lt_trans hab hbc
        simp [hab, hbc, ne_of_gt hac, ne_of_gt hbc, not_lt.mpr (le_of_lt hab),
          not_lt.mpr (le_of_lt hbc), not_lt.mpr (le_of_lt hac)]
      · simp [not_lt.mpr (le_of_lt hab)]
      · rcases lt_trichotomy α γ with hac | rfl | hca
        · simp [hab, hac, hcb, ne_of_gt hac, ne_of_lt hcb, not_lt.mpr (le_of_lt hab),
            not_lt.mpr (le_of_lt hac), not_lt.mpr (le_of_lt hcb)]
        · simp [not_lt.mpr (le_of_lt hab)]
        · simp [hab, hca, hcb, ne_of_lt hca, ne_of_lt hcb, not_lt.mpr (le_of_lt hab),
            not_lt.mpr (le_of_lt hca), not_lt.mpr (le_of_lt hcb)]
    · simp [hf_diag]
    · rcases lt_trichotomy α γ with hac | rfl | hca
      · have hbc : β < γ := lt_trans hba hac
        simp [hba, hac, ne_of_gt hac, ne_of_gt hbc, not_lt.mpr (le_of_lt hba),
          not_lt.mpr (le_of_lt hac), not_lt.mpr (le_of_lt hbc)]
      · simp [not_lt.mpr (le_of_lt hba)]
      · rcases lt_trichotomy β γ with hbc | rfl | hcb
        · simp [hba, hbc, hca, ne_of_lt hca, ne_of_gt hbc, not_lt.mpr (le_of_lt hba),
            not_lt.mpr (le_of_lt hbc), not_lt.mpr (le_of_lt hca)]
        · simp [not_lt.mpr (le_of_lt hba)]
        · simp [hba, hcb, hca, ne_of_lt hca, ne_of_lt hcb, not_lt.mpr (le_of_lt hba),
            not_lt.mpr (le_of_lt hcb), not_lt.mpr (le_of_lt hca)]
  have hall := triple_sos_identity_all r hr
  have hsum6 :
      (∑ α : Fin k, ∑ β : Fin k, ∑ γ : Fin k, if γ ≠ α ∧ γ ≠ β then f α β γ else 0) =
      (∑ α : Fin k, ∑ β : Fin k, ∑ γ : Fin k, if α < β ∧ β < γ then f α β γ else 0) +
      (∑ α : Fin k, ∑ β : Fin k, ∑ γ : Fin k, if β < α ∧ α < γ then f α β γ else 0) +
      (∑ α : Fin k, ∑ β : Fin k, ∑ γ : Fin k, if α < γ ∧ γ < β then f α β γ else 0) +
      (∑ α : Fin k, ∑ β : Fin k, ∑ γ : Fin k, if γ < α ∧ α < β then f α β γ else 0) +
      (∑ α : Fin k, ∑ β : Fin k, ∑ γ : Fin k, if β < γ ∧ γ < α then f α β γ else 0) +
      (∑ α : Fin k, ∑ β : Fin k, ∑ γ : Fin k, if γ < β ∧ β < α then f α β γ else 0) := by
    simp_rw [hsplit, Finset.sum_add_distrib]
  have hp2 :
      (∑ α : Fin k, ∑ β : Fin k, ∑ γ : Fin k, if β < α ∧ α < γ then f α β γ else 0) =
      ∑ α : Fin k, ∑ β : Fin k, ∑ γ : Fin k, if α < β ∧ β < γ then f α β γ else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
      Finset.sum_congr rfl fun γ _ => ?_
    split_ifs <;> [exact hf_sym α β γ; rfl]
  have hp3 :
      (∑ α : Fin k, ∑ β : Fin k, ∑ γ : Fin k, if α < γ ∧ γ < β then f α β γ else 0) =
      ∑ α : Fin k, ∑ β : Fin k, ∑ γ : Fin k, if α < β ∧ β < γ then f α γ β else 0 := by
    refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
  have hp4 :
      (∑ α : Fin k, ∑ β : Fin k, ∑ γ : Fin k, if γ < α ∧ α < β then f α β γ else 0) =
      ∑ α : Fin k, ∑ β : Fin k, ∑ γ : Fin k, if α < β ∧ β < γ then f β γ α else 0 := by
    calc (∑ α : Fin k, ∑ β : Fin k, ∑ γ : Fin k, if γ < α ∧ α < β then f α β γ else 0)
        = ∑ α : Fin k, ∑ γ : Fin k, ∑ β : Fin k, if γ < α ∧ α < β then f α β γ else 0 := by
            refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
      _ = ∑ γ : Fin k, ∑ α : Fin k, ∑ β : Fin k, if γ < α ∧ α < β then f α β γ else 0 :=
            Finset.sum_comm
  have hp5 :
      (∑ α : Fin k, ∑ β : Fin k, ∑ γ : Fin k, if β < γ ∧ γ < α then f α β γ else 0) =
      ∑ α : Fin k, ∑ β : Fin k, ∑ γ : Fin k, if α < β ∧ β < γ then f α γ β else 0 := by
    calc (∑ α : Fin k, ∑ β : Fin k, ∑ γ : Fin k, if β < γ ∧ γ < α then f α β γ else 0)
        = ∑ β : Fin k, ∑ α : Fin k, ∑ γ : Fin k, if β < γ ∧ γ < α then f α β γ else 0 :=
            Finset.sum_comm
      _ = ∑ β : Fin k, ∑ γ : Fin k, ∑ α : Fin k, if β < γ ∧ γ < α then f α β γ else 0 := by
            refine Finset.sum_congr rfl fun β _ => Finset.sum_comm
      _ = ∑ α : Fin k, ∑ β : Fin k, ∑ γ : Fin k, if α < β ∧ β < γ then f α γ β else 0 := by
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
              Finset.sum_congr rfl fun γ _ => ?_
            split_ifs <;> [exact hf_sym α γ β; rfl]
  have hp6 :
      (∑ α : Fin k, ∑ β : Fin k, ∑ γ : Fin k, if γ < β ∧ β < α then f α β γ else 0) =
      ∑ α : Fin k, ∑ β : Fin k, ∑ γ : Fin k, if α < β ∧ β < γ then f β γ α else 0 := by
    calc (∑ α : Fin k, ∑ β : Fin k, ∑ γ : Fin k, if γ < β ∧ β < α then f α β γ else 0)
        = ∑ α : Fin k, ∑ γ : Fin k, ∑ β : Fin k, if γ < β ∧ β < α then f α β γ else 0 := by
            refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
      _ = ∑ γ : Fin k, ∑ α : Fin k, ∑ β : Fin k, if γ < β ∧ β < α then f α β γ else 0 :=
            Finset.sum_comm
      _ = ∑ γ : Fin k, ∑ β : Fin k, ∑ α : Fin k, if γ < β ∧ β < α then f α β γ else 0 := by
            refine Finset.sum_congr rfl fun γ _ => Finset.sum_comm
      _ = ∑ α : Fin k, ∑ β : Fin k, ∑ γ : Fin k, if α < β ∧ β < γ then f β γ α else 0 := by
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
              Finset.sum_congr rfl fun γ _ => ?_
            split_ifs <;> [exact hf_sym β γ α; rfl]
  have hcomb :
      (∑ α : Fin k, ∑ β : Fin k, ∑ γ : Fin k, if γ ≠ α ∧ γ ≠ β then f α β γ else 0) =
      2 * ∑ α : Fin k, ∑ β : Fin k, ∑ γ : Fin k,
        if α < β ∧ β < γ then
          ((r α - r β) ^ 2 + (r β - r γ) ^ 2 + (r γ - r α) ^ 2) / (r α * r β * r γ)
        else 0 := by
    rw [hsum6, hp2, hp3, hp4, hp5, hp6, Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
      Finset.sum_congr rfl fun γ _ => ?_
    split_ifs
    · dsimp only [f]
      field [(hr α).ne', (hr β).ne', (hr γ).ne']
    · ring
  change 2 * _ = ∑ α : Fin k, ∑ β : Fin k, ∑ γ : Fin k, if γ ≠ α ∧ γ ≠ β then f α β γ else 0 at hall
  linarith

/-- Nonnegative corollary `k (k - 1) H ≤ 2 S₁ ∑_{i<j} (r_i r_j)⁻¹`. -/
lemma triple_sos_ineq {k : ℕ} (r : Fin k → ℝ) (hr : ∀ i, 0 < r i) :
    (k : ℝ) * ((k : ℝ) - 1) * (∑ i : Fin k, (r i)⁻¹) ≤
      2 * (∑ i : Fin k, r i) *
        (∑ i : Fin k, ∑ j : Fin k, if i < j then 1 / (r i * r j) else 0) := by
  have hall := triple_sos_identity_all r hr
  have hnn : 0 ≤ ∑ α : Fin k, ∑ β : Fin k, ∑ γ : Fin k,
      if γ ≠ α ∧ γ ≠ β then (r α - r β) ^ 2 / (r α * r β * r γ) else 0 := by
    refine Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun β _ => Finset.sum_nonneg fun γ _ => ?_
    split_ifs
    · have hden : 0 < r α * r β * r γ := mul_pos (mul_pos (hr α) (hr β)) (hr γ)
      exact div_nonneg (sq_nonneg _) (le_of_lt hden)
    · exact le_rfl
  linarith

/-- **Quadratic-Overlap Lower Bound on `S₁ = ∑ r_i` (Lever 2):**
For `k ≥ 1` sites with `‖x_i - y‖² = r_i²` (`r_i > 0`), `a > 0`, and overlap defects
`Δ_{ij} := max(0, 1 - ‖x_i - x_j‖² / (4 a²))`,
`2 k (k - 1) a² ≤ S₁² + (4 a² S₁ / H) ∑_{i<j} Δ_{ij} / (r_i r_j)`. -/
theorem S1_sq_overlap_bound {k : ℕ} (hk : 1 ≤ k) (x : Fin k → Vec3) (y : Vec3)
    (r : Fin k → ℝ) {a : ℝ} (ha : 0 < a)
    (hr : ∀ i, 0 < r i) (hdist : ∀ i, normSq3 (sub3 (x i) y) = (r i) ^ 2) :
    let S₁ := ∑ i : Fin k, r i
    let H := ∑ i : Fin k, (r i)⁻¹
    let Δ := fun i j : Fin k => max 0 (1 - normSq3 (sub3 (x i) (x j)) / (4 * a ^ 2))
    2 * (k : ℝ) * ((k : ℝ) - 1) * a ^ 2 ≤
      S₁ ^ 2 + (4 * a ^ 2 * S₁ / H) *
        ∑ i : Fin k, ∑ j : Fin k, if i < j then Δ i j / (r i * r j) else 0 := by
  set S₁ : ℝ := ∑ i : Fin k, r i
  set H : ℝ := ∑ i : Fin k, (r i)⁻¹
  set Δ : Fin k → Fin k → ℝ := fun i j => max 0 (1 - normSq3 (sub3 (x i) (x j)) / (4 * a ^ 2))
  have hS1_pos : 0 < S₁ := by
    have h0 : (⟨0, by omega⟩ : Fin k) ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
    exact Finset.sum_pos (fun i _ => hr i) ⟨⟨0, by omega⟩, h0⟩
  have hH_pos : 0 < H := by
    have h0 : (⟨0, by omega⟩ : Fin k) ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
    exact Finset.sum_pos (fun i _ => inv_pos.mpr (hr i)) ⟨⟨0, by omega⟩, h0⟩
  have hid := unit_vector_S1_H_identity x y r hr hdist
  have hnorm_nn : 0 ≤ normSq3 (sum3 Finset.univ (fun i => smul3 (r i)⁻¹ (sub3 (x i) y))) :=
    normSq3_nonneg _
  have hpair_lb :
      4 * a ^ 2 * (∑ i : Fin k, ∑ j : Fin k, if i < j then (1 - Δ i j) / (r i * r j) else 0) ≤
        ∑ i : Fin k, ∑ j : Fin k, if i < j then normSq3 (sub3 (x i) (x j)) / (r i *
          r j) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · have hΔ : 1 - normSq3 (sub3 (x i) (x j)) / (4 * a ^ 2) ≤ Δ i j := le_max_right _ _
      have h4a : 4 * a ^ 2 * (1 - Δ i j) ≤ normSq3 (sub3 (x i) (x j)) := by
        have hm := mul_le_mul_of_nonneg_left hΔ (show (0 : ℝ) ≤ 4 * a ^ 2 by positivity)
        have hrew : 4 * a ^ 2 * (1 - normSq3 (sub3 (x i) (x j)) / (4 * a ^ 2)) =
            4 * a ^ 2 - normSq3 (sub3 (x i) (x j)) := by
          field [ha.ne']
        linarith
      have hdiv := div_le_div_of_nonneg_right h4a (le_of_lt (mul_pos (hr i) (hr j)))
      have heq : 4 * a ^ 2 * ((1 - Δ i j) / (r i * r j)) =
          4 * a ^ 2 * (1 - Δ i j) / (r i * r j) := by ring
      linarith
    · rw [mul_zero]
  have hS1H : 4 * a ^ 2 * (∑ i : Fin k, ∑ j : Fin k,
    if i < j then (1 - Δ i j) / (r i * r j) else 0) ≤
      S₁ * H := by
    linarith
  have hsplit_Δ :
      (∑ i : Fin k, ∑ j : Fin k, if i < j then (1 - Δ i j) / (r i * r j) else 0) =
      (∑ i : Fin k, ∑ j : Fin k, if i < j then 1 / (r i * r j) else 0) -
      (∑ i : Fin k, ∑ j : Fin k, if i < j then Δ i j / (r i * r j) else 0) := by
    have hpt : ∀ i j : Fin k,
        (if i < j then (1 - Δ i j) / (r i * r j) else 0) =
        (if i < j then 1 / (r i * r j) else 0) - (if i < j then Δ i j / (r i * r j) else 0) := by
      intro i j; split_ifs <;> ring
    simp_rw [hpt, Finset.sum_sub_distrib]
  rw [hsplit_Δ] at hS1H
  have hmulS := mul_le_mul_of_nonneg_left hS1H (le_of_lt hS1_pos)
  have htsos := triple_sos_ineq r hr
  have h2a2 : 2 * a ^ 2 * ((k : ℝ) * ((k : ℝ) - 1) * H) ≤
      2 * a ^ 2 * (2 * S₁ * (∑ i : Fin k, ∑ j : Fin k, if i < j then 1 / (r i * r j) else 0)) :=
    mul_le_mul_of_nonneg_left htsos (by positivity)
  have hmulS_l :
      S₁ * (4 * a ^ 2 * ((∑ i : Fin k, ∑ j : Fin k, if i < j then 1 / (r i * r j) else 0) -
        (∑ i : Fin k, ∑ j : Fin k, if i < j then Δ i j / (r i * r j) else 0))) =
      4 * a ^ 2 * S₁ * (∑ i : Fin k, ∑ j : Fin k, if i < j then 1 / (r i * r j) else 0) -
        4 * a ^ 2 * S₁ * (∑ i : Fin k, ∑ j : Fin k, if i < j then Δ i j / (r i * r j) else 0) := by
    ring
  have hmulS_r : S₁ * (S₁ * H) = S₁ ^ 2 * H := by ring
  have h2a2_l : 2 * a ^ 2 * ((k : ℝ) * ((k : ℝ) - 1) * H) =
      2 * (k : ℝ) * ((k : ℝ) - 1) * a ^ 2 * H := by ring
  have h2a2_r :
      2 * a ^ 2 * (2 * S₁ * (∑ i : Fin k, ∑ j : Fin k, if i < j then 1 / (r i * r j) else 0)) =
      4 * a ^ 2 * S₁ * (∑ i : Fin k, ∑ j : Fin k, if i < j then 1 / (r i * r j) else 0) := by ring
  have hH_ineq :
      2 * (k : ℝ) * ((k : ℝ) - 1) * a ^ 2 * H ≤
        S₁ ^ 2 * H + 4 * a ^ 2 * S₁ *
          (∑ i : Fin k, ∑ j : Fin k, if i < j then Δ i j / (r i * r j) else 0) := by
    linarith
  have hdiv := div_le_div_of_nonneg_right hH_ineq (le_of_lt hH_pos)
  have hlhs_div : 2 * (k : ℝ) * ((k : ℝ) - 1) * a ^ 2 * H / H =
      2 * (k : ℝ) * ((k : ℝ) - 1) * a ^ 2 := by
    field [hH_pos.ne']
  have hrhs_div :
      (S₁ ^ 2 * H + 4 * a ^ 2 * S₁ *
        (∑ i : Fin k, ∑ j : Fin k, if i < j then Δ i j / (r i * r j) else 0)) / H =
      S₁ ^ 2 + (4 * a ^ 2 * S₁ / H) *
        (∑ i : Fin k, ∑ j : Fin k, if i < j then Δ i j / (r i * r j) else 0) := by
    field [hH_pos.ne']
  rw [hlhs_div, hrhs_div] at hdiv
  exact hdiv

/-- **Completing-the-Square Linear Lower Bound on `S₁ = ∑ r_i` (Lever 2):**
From `2 k (k - 1) a² ≤ S₁² + (4 a² S₁ / H) R`, completing the square immediately yields
`√(2 k (k - 1)) a - (2 a² / H) R ≤ S₁`. -/
theorem S1_sqrt_overlap_bound {k : ℕ} (hk : 1 ≤ k) {S₁ H a R : ℝ}
    (hS₁ : 0 ≤ S₁) (hH : 0 < H) (ha : 0 < a) (hR : 0 ≤ R)
    (hsq : 2 * (k : ℝ) * ((k : ℝ) - 1) * a ^ 2 ≤ S₁ ^ 2 + (4 * a ^ 2 * S₁ / H) * R) :
    Real.sqrt (2 * (k : ℝ) * ((k : ℝ) - 1)) * a - (2 * a ^ 2 / H) * R ≤ S₁ := by
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have h2k_nn : 0 ≤ 2 * (k : ℝ) * ((k : ℝ) - 1) := by positivity
  set A : ℝ := (2 * a ^ 2 / H) * R
  set B : ℝ := Real.sqrt (2 * (k : ℝ) * ((k : ℝ) - 1)) * a
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  have hB_sq : B ^ 2 = 2 * (k : ℝ) * ((k : ℝ) - 1) * a ^ 2 := by
    dsimp only [B]
    rw [mul_pow, Real.sq_sqrt h2k_nn]
  have h2AS : 2 * A * S₁ = (4 * a ^ 2 * S₁ / H) * R := by
    dsimp only [A]; ring
  have hcomp : B ^ 2 ≤ (S₁ + A) ^ 2 := by
    have hA2 : 0 ≤ A ^ 2 := sq_nonneg A
    linarith [show (S₁ + A) ^ 2 = S₁ ^ 2 + 2 * A * S₁ + A ^ 2 by ring]
  have hle : B ≤ S₁ + A := by
    by_contra hlt
    push Not at hlt
    have hpos : 0 < (B - (S₁ + A)) * (B + (S₁ + A)) := mul_pos (by linarith) (by linarith)
    have hsq_diff : (B - (S₁ + A)) * (B + (S₁ + A)) = B ^ 2 - (S₁ + A) ^ 2 := by ring
    linarith
  linarith

/-- **Linear-Tent Case A Pointwise Bound (`r₁ ≤ r₀ = 2a - D`):**
If `r₁ ≤ 2a - D` and `2 s ≤ r₁ + r_j`, then `Ω_tent(r_j) ≤ 2 B_t max(0, a - s)`. -/
theorem tent_caseA_pointwise {D a r₁ r_j s : ℝ}
    (haD : a < D) (hr₁ : r₁ ≤ 2 * a - D) (htri : 2 * s ≤ r₁ + r_j) :
    omegaTent D a r_j ≤ (1 / (D - a)) * max 0 (a - s) := by
  have hDa : 0 < D - a := sub_pos.mpr haD
  have hr_lb : 2 * s - (2 * a - D) ≤ r_j := by linarith
  have hlin : (D - r_j) / (2 * (D - a)) ≤ (a - s) / (D - a) := by
    have hnum : D - r_j ≤ 2 * (a - s) := by linarith
    have hdiv := div_le_div_of_nonneg_right hnum (show (0 : ℝ) ≤ 2 * (D - a) by linarith)
    have hrhs_eq : 2 * (a - s) / (2 * (D - a)) = (a - s) / (D - a) := by
      field [hDa.ne']
    linarith
  have hmax : max 0 ((D - r_j) / (2 * (D - a))) ≤ (1 / (D - a)) * max 0 (a - s) := by
    refine max_le (by positivity) ?_
    have h1 : (a - s) / (D - a) = (1 / (D - a)) * (a - s) := by ring
    have h2 : (1 / (D - a)) * (a - s) ≤ (1 / (D - a)) * max 0 (a - s) :=
      mul_le_mul_of_nonneg_left (le_max_right 0 (a - s)) (by positivity)
    linarith
  exact le_trans (min_le_right _ _) hmax

/-- **Blichfeldt Dominance over Linear Tent (Lever 2):**
On `r ∈ [r₀, D]` (`r₀ = 2a - D`, `0 < a < D`), setting `B_t = 1/(2(D-a))` and
`c_blich = B_t D² / (2a)` yields `Ω_tent(r) ≤ c_blich (1 - r² / D²)`. -/
theorem tent_blichfeldt_dominance {D a r : ℝ}
    (ha : 0 < a) (haD : a < D) (hr0 : 2 * a - D ≤ r) (hrD : r ≤ D) :
    omegaTent D a r ≤ ((1 / (2 * (D - a))) * D ^ 2 / (2 * a)) * (1 - r ^ 2 / D ^ 2) := by
  have hD : 0 < D := lt_trans ha haD
  have hDa : 0 < D - a := sub_pos.mpr haD
  have hdiff :
      ((1 / (2 * (D - a))) * D ^ 2 / (2 * a)) * (1 - r ^ 2 / D ^ 2) -
        (D - r) / (2 * (D - a)) =
      (D - r) * (r - (2 * a - D)) / (4 * a * (D - a)) := by
    field [ha.ne', hD.ne', hDa.ne']
  have hnn : 0 ≤ (D - r) * (r - (2 * a - D)) / (4 * a * (D - a)) := by
    have h1 : 0 ≤ D - r := sub_nonneg.mpr hrD
    have h2 : 0 ≤ r - (2 * a - D) := sub_nonneg.mpr hr0
    positivity
  have hle : (D - r) / (2 * (D - a)) ≤
      ((1 / (2 * (D - a))) * D ^ 2 / (2 * a)) * (1 - r ^ 2 / D ^ 2) := by linarith
  have h0 : 0 ≤ (D - r) / (2 * (D - a)) := div_nonneg (sub_nonneg.mpr hrD) (by linarith)
  unfold omegaTent
  rw [max_eq_right h0]
  exact le_trans (min_le_right _ _) hle

/-- **Case-B Exact Convex-Combination Cancellation (Lever 2):**
Combining `S_tent - 1 ≤ -slack + R_uv` and `S_tent - 1 ≤ e_blich + R_blich` with
`λ = slack / (slack + e_blich)` cancels the constant term identically. -/
theorem tent_caseB_convex_comb {S_tent slack e_blich R_uv R_blich : ℝ}
    (hsl : 0 < slack) (heb : 0 < e_blich)
    (huv : S_tent - 1 ≤ -slack + R_uv)
    (hbl : S_tent - 1 ≤ e_blich + R_blich) :
    let lam := slack / (slack + e_blich)
    S_tent - 1 ≤ lam * R_blich + (1 - lam) * R_uv := by
  dsimp only
  set lam : ℝ := slack / (slack + e_blich)
  have hden : 0 < slack + e_blich := by linarith
  have hlam0 : 0 ≤ lam := div_nonneg (le_of_lt hsl) (le_of_lt hden)
  have h1lam0 : 0 ≤ 1 - lam := by
    have hle : lam ≤ 1 := (div_le_one hden).mpr (by linarith)
    linarith
  have h1 := mul_le_mul_of_nonneg_left hbl hlam0
  have h2 := mul_le_mul_of_nonneg_left huv h1lam0
  have hcancel : lam * e_blich + (1 - lam) * (-slack) = 0 := by
    dsimp only [lam]
    field [hden.ne']
  have hlhs_comb : lam * (S_tent - 1) + (1 - lam) * (S_tent - 1) = S_tent - 1 := by ring
  have hrhs_comb :
      lam * (e_blich + R_blich) + (1 - lam) * (-slack + R_uv) =
        (lam * e_blich + (1 - lam) * (-slack)) + (lam * R_blich + (1 - lam) * R_uv) := by ring
  linarith

/-- **Strict Harmonic Sum Lower Bound (`H > k / D` for `r_i < D`, Lever 2):** -/
theorem tent_harmonic_gt {k : ℕ} (hk : 1 ≤ k) (r : Fin k → ℝ) {D : ℝ}
    (hD : 0 < D) (hr_pos : ∀ i, 0 < r i) (hr_lt : ∀ i, r i < D) :
    (k : ℝ) / D < ∑ i : Fin k, (r i)⁻¹ := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hlt : ∑ _i : Fin k, D⁻¹ < ∑ i : Fin k, (r i)⁻¹ :=
    Finset.sum_lt_sum_of_nonempty hne fun i _ =>
      (inv_lt_inv₀ hD (hr_pos i)).mpr (hr_lt i)
  have hlhs : (∑ _i : Fin k, D⁻¹) = (k : ℝ) / D := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv]
  linarith

/-- **Monotonicity of `slack_k` in `k ≥ 1` under `D² ≤ 2 a²` (Lever 2):**
For `1 ≤ k₁ ≤ k₂`, `a > 0`, `a < D`, `D² ≤ 2 a²`,
`k₂ D - √(2 k₂ (k₂ - 1)) a ≤ k₁ D - √(2 k₁ (k₁ - 1)) a`, hence `slack_{k₁} ≤ slack_{k₂}`. -/
theorem tent_slack_mono {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₁₂ : k₁ ≤ k₂) {D a : ℝ}
    (ha : 0 < a) (hD : 0 < D) (hDa : D ^ 2 ≤ 2 * a ^ 2) :
    (k₂ : ℝ) * D - Real.sqrt (2 * (k₂ : ℝ) * ((k₂ : ℝ) - 1)) * a ≤
      (k₁ : ℝ) * D - Real.sqrt (2 * (k₁ : ℝ) * ((k₁ : ℝ) - 1)) * a := by
  have hD_le : D ≤ Real.sqrt 2 * a := by
    have hsq : D ^ 2 ≤ (Real.sqrt 2 * a) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num1 : (0 : ℝ) ≤ 2)]
      exact hDa
    by_contra hlt
    push Not at hlt
    have hrhs_nn : 0 ≤ Real.sqrt 2 * a := by positivity
    have hpos : 0 < (D - Real.sqrt 2 * a) * (D + Real.sqrt 2 * a) :=
      mul_pos (by linarith) (by linarith)
    have hsq_diff : (D - Real.sqrt 2 * a) * (D + Real.sqrt 2 * a) =
        D ^ 2 - (Real.sqrt 2 * a) ^ 2 := by ring
    linarith
  have hk1_pos : (0 : ℝ) < (k₁ : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num1 : 0 < 1) hk₁)
  have hk1_le : (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk₁₂
  have hk2_pos : (0 : ℝ) < (k₂ : ℝ) := lt_of_lt_of_le hk1_pos hk1_le
  have hk1_ge1 : (1 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk₁
  have hk2_ge1 : (1 : ℝ) ≤ (k₂ : ℝ) := le_trans hk1_ge1 hk1_le
  have hdecomp : ∀ m : ℝ, 1 ≤ m →
      m * D - Real.sqrt (2 * m * (m - 1)) * a =
        m * (D - Real.sqrt 2 * a) +
          (Real.sqrt 2 * a) / (1 + Real.sqrt (1 - 1 / m)) := by
    intro m hm1
    have hm_pos : 0 < m := by linarith
    have hm_sub : 0 ≤ m - 1 := by linarith
    have h1m_nn : 0 ≤ 1 - 1 / m := by
      have : 1 / m ≤ 1 := (div_le_one hm_pos).mpr hm1
      linarith
    have hsq_eq : Real.sqrt (2 * m * (m - 1)) =
        Real.sqrt 2 * m * Real.sqrt (1 - 1 / m) := by
      have hrew : 2 * m * (m - 1) = 2 * (m ^ 2 * (1 - 1 / m)) := by
        field [hm_pos.ne']
      rw [hrew, Real.sqrt_mul (by norm_num1 : (0 : ℝ) ≤ 2),
          Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq (le_of_lt hm_pos)]
      ring
    have hden_pos : 0 < 1 + Real.sqrt (1 - 1 / m) := by positivity
    have hrat : m * (1 - Real.sqrt (1 - 1 / m)) = 1 / (1 + Real.sqrt (1 - 1 / m)) := by
      have hsq1 : Real.sqrt (1 - 1 / m) ^ 2 = 1 - 1 / m := Real.sq_sqrt h1m_nn
      have hprod : (1 - Real.sqrt (1 - 1 / m)) * (1 + Real.sqrt (1 - 1 / m)) = 1 / m := by
        have hdiff : (1 - Real.sqrt (1 - 1 / m)) * (1 + Real.sqrt (1 - 1 / m)) =
            1 - Real.sqrt (1 - 1 / m) ^ 2 := by ring
        rw [hdiff, hsq1]; ring
      have hmul : m * (1 - Real.sqrt (1 - 1 / m)) * (1 + Real.sqrt (1 - 1 / m)) = 1 := by
        calc m * (1 - Real.sqrt (1 - 1 / m)) * (1 + Real.sqrt (1 - 1 / m))
            = m * ((1 - Real.sqrt (1 - 1 / m)) * (1 + Real.sqrt (1 - 1 / m))) := by ring
          _ = m * (1 / m) := by rw [hprod]
          _ = 1 := mul_div_cancel₀ 1 hm_pos.ne'
      exact eq_div_of_mul_eq hden_pos.ne' hmul
    rw [hsq_eq]
    calc m * D - Real.sqrt 2 * m * Real.sqrt (1 - 1 / m) * a
        = m * (D - Real.sqrt 2 * a) + (Real.sqrt 2 * a) * (m * (1 - Real.sqrt (1 - 1 / m))) := by
          ring
      _ = m * (D - Real.sqrt 2 * a) + (Real.sqrt 2 * a) * (1 / (1 + Real.sqrt (1 - 1 / m))) := by
            rw [hrat]
      _ = m * (D - Real.sqrt 2 * a) + (Real.sqrt 2 * a) / (1 + Real.sqrt (1 - 1 / m)) := by ring
  rw [hdecomp (k₁ : ℝ) hk1_ge1, hdecomp (k₂ : ℝ) hk2_ge1]
  have hlin_part : (k₂ : ℝ) * (D - Real.sqrt 2 * a) ≤ (k₁ : ℝ) * (D - Real.sqrt 2 * a) := by
    have hnp : 0 ≤ Real.sqrt 2 * a - D := by linarith
    have hm := mul_le_mul_of_nonneg_right hk1_le hnp
    have heq1 : (k₁ : ℝ) * (Real.sqrt 2 * a - D) = -((k₁ : ℝ) * (D - Real.sqrt 2 * a)) := by ring
    have heq2 : (k₂ : ℝ) * (Real.sqrt 2 * a - D) = -((k₂ : ℝ) * (D - Real.sqrt 2 * a)) := by ring
    linarith
  have hinv : 1 / (k₂ : ℝ) ≤ 1 / (k₁ : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num1) hk1_pos hk1_le
  have hsqrt_le : Real.sqrt (1 - 1 / (k₁ : ℝ)) ≤ Real.sqrt (1 - 1 / (k₂ : ℝ)) :=
    Real.sqrt_le_sqrt (by linarith)
  have hden_pos1 : 0 < 1 + Real.sqrt (1 - 1 / (k₁ : ℝ)) := by positivity
  have hfrac_part :
      (Real.sqrt 2 * a) / (1 + Real.sqrt (1 - 1 / (k₂ : ℝ))) ≤
        (Real.sqrt 2 * a) / (1 + Real.sqrt (1 - 1 / (k₁ : ℝ))) :=
    div_le_div_of_nonneg_left (by positivity) hden_pos1 (by linarith)
  linarith

/-- **Universal `k ≥ 45` Case-B Envelope (Lever 2):**
Whenever `0 < slack_45 ≤ slack_k`, `0 < e_blich`, `c_blich ≤ slope_inf`, and
`slope_uv ≤ slope_inf` (certified via `H > k / D`), the `k = 45` convex combination bounds all
`k ≥ 45` uniformly. -/
theorem tent_universal_k45_envelope {slack_45 slack_k e_blich c_blich slope_uv slope_inf : ℝ}
    (hs45 : 0 < slack_45) (hsl_le : slack_45 ≤ slack_k) (heb : 0 < e_blich)
    (hcb_le : c_blich ≤ slope_inf) (huv_le : slope_uv ≤ slope_inf) :
    let lam_45 := slack_45 / (slack_45 + e_blich)
    let lam_k := slack_k / (slack_k + e_blich)
    lam_k * c_blich + (1 - lam_k) * slope_uv ≤
      lam_45 * c_blich + (1 - lam_45) * slope_inf := by
  dsimp only
  set lam_45 : ℝ := slack_45 / (slack_45 + e_blich)
  set lam_k : ℝ := slack_k / (slack_k + e_blich)
  have hd45 : 0 < slack_45 + e_blich := by linarith
  have hdk : 0 < slack_k + e_blich := by linarith
  have hlam_le : lam_45 ≤ lam_k := by
    have hdiff : lam_k - lam_45 =
        e_blich * (slack_k - slack_45) / ((slack_k + e_blich) * (slack_45 + e_blich)) := by
      dsimp only [lam_k, lam_45]
      field [hd45.ne', hdk.ne']
    have hnn : 0 ≤ e_blich * (slack_k - slack_45) / ((slack_k + e_blich) * (slack_45 + e_blich)) :=
      div_nonneg (mul_nonneg (le_of_lt heb) (sub_nonneg.mpr hsl_le)) (le_of_lt (mul_pos hdk hd45))
    linarith
  have h1lamk_nn : 0 ≤ 1 - lam_k := by
    have hle : lam_k ≤ 1 := (div_le_one hdk).mpr (by linarith)
    linarith
  have hstep1 : (1 - lam_k) * slope_uv ≤ (1 - lam_k) * slope_inf :=
    mul_le_mul_of_nonneg_left huv_le h1lamk_nn
  have hstep2 : (lam_k - lam_45) * c_blich ≤ (lam_k - lam_45) * slope_inf :=
    mul_le_mul_of_nonneg_left hcb_le (sub_nonneg.mpr hlam_le)
  have hring1 : (lam_k - lam_45) * c_blich = lam_k * c_blich - lam_45 * c_blich := by ring
  have hring2 : (1 - lam_k) * slope_inf + (lam_k - lam_45) * slope_inf =
      (1 - lam_45) * slope_inf := by ring
  linarith

/-- **3D Shifted Contracted Slab Lens Containment in BOTH `L_{ij}` AND `B(y, ℓ)` (Lever 2):**
Extends `contracted_half_lens_containment` to the shifted slab `⟨c - y, t₂ (v - o)⟩ ≤ c_dist · δ_s`.
-/
theorem shifted_slab_lens_containment {xi xj v y c : Vec3} {s l t₂ c_dist δ_s ell : ℝ}
    (ht0 : 0 ≤ t₂) (ht1 : t₂ ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hl0 : 0 ≤ l) (hls : l ≤ s)
    (hs_eq : normSq3 (sub3 xi xj) = 4 * s ^ 2)
    (hvi : normSq3 (sub3 v xi) ≤ 1) (hvj : normSq3 (sub3 v xj) ≤ 1)
    (hu_def : ∃ u : Vec3,
      c = add3 (smul3 (1 - t₂) u) (smul3 t₂ (smul3 ((1 : ℝ) / 2) (add3 xi xj))) ∧
      Real.sqrt (normSq3 (sub3 u (smul3 ((1 : ℝ) / 2) (add3 xi xj)))) ≤ 1 - s)
    (hslab : dot3 (sub3 c y) (smul3 t₂ (sub3 v (smul3 ((1 : ℝ) / 2) (add3 xi xj)))) ≤ c_dist * δ_s)
    (hcy_sq : normSq3 (sub3 c y) ≤ c_dist ^ 2)
    (hcert : c_dist ^ 2 + 2 * c_dist * δ_s + t₂ ^ 2 * (1 - l ^ 2) ≤ ell ^ 2) :
    let o : Vec3 := smul3 ((1 : ℝ) / 2) (add3 xi xj)
    let w : Vec3 := add3 c (smul3 t₂ (sub3 v o))
    normSq3 (sub3 w xi) ≤ 1 ∧ normSq3 (sub3 w xj) ≤ 1 ∧
      normSq3 (sub3 w y) ≤ ell ^ 2 := by
  set o : Vec3 := smul3 ((1 : ℝ) / 2) (add3 xi xj)
  set w : Vec3 := add3 c (smul3 t₂ (sub3 v o))
  obtain ⟨u, hc_eq, hu_in⟩ := hu_def
  obtain ⟨hui, huj⟩ := lens_inscribed_ball hs0 hs1 hs_eq hu_in
  have hw_conv : w = add3 (smul3 (1 - t₂) u) (smul3 t₂ v) := by
    dsimp only [w]; rw [hc_eq]; unfold add3 smul3 sub3
    exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  have hwi : normSq3 (sub3 w xi) ≤ 1 := by
    rw [hw_conv]; exact unit_ball_convex_vec3 ht0 ht1 hui hvi
  have hwj : normSq3 (sub3 w xj) ≤ 1 := by
    rw [hw_conv]; exact unit_ball_convex_vec3 ht0 ht1 huj hvj
  have hwy : normSq3 (sub3 w y) ≤ ell ^ 2 := by
    have hsplit : sub3 w y = add3 (sub3 c y) (smul3 t₂ (sub3 v o)) := by
      dsimp only [w]; unfold sub3 add3 smul3
      exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
    have hexp : normSq3 (sub3 w y) =
        normSq3 (sub3 c y) + 2 * dot3 (sub3 c y) (smul3 t₂ (sub3 v o)) +
          t₂ ^ 2 * normSq3 (sub3 v o) := by
      rw [hsplit]; unfold normSq3 add3 smul3 dot3; ring
    have hcirc : normSq3 (sub3 v o) ≤ 1 - s ^ 2 := by
      have hc := lens_circumscribed_ball hvi hvj
      rw [hs_eq] at hc
      linarith
    have hl2s2 : l ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hl0 hls 2
    have hvo_le : normSq3 (sub3 v o) ≤ 1 - l ^ 2 := by linarith
    have ht2_vo : t₂ ^ 2 * normSq3 (sub3 v o) ≤ t₂ ^ 2 * (1 - l ^ 2) :=
      mul_le_mul_of_nonneg_left hvo_le (sq_nonneg t₂)
    linarith
  exact ⟨hwi, hwj, hwy⟩

/-- **Brunn–Minkowski Shifted Contracted Slab Lens Volume Inequality (Lever 2):**
Under even, nonnegative, nonincreasing 2D slice area `A(z)` on `[0, h_max]` (`0 < h_max ≤ t₂ r_hi`)
and any shift `δ ∈ [0, t₂ r_hi]` (covering both `δ ≤ h_max` and the thin-axis regime `h_max < δ`),
`∫_{-min δ h_max}^{h_max} A(z) dz ≥ (1/2) (1 + δ / (t₂ r_hi)) t₂³ V`. -/
theorem shifted_slab_lens_volume_lb {A : ℝ → ℝ} {h_max t₂ r_hi δ V : ℝ}
    (hh_pos : 0 < h_max) (hh_le : h_max ≤ t₂ * r_hi)
    (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ t₂ * r_hi)
    (heven : ∀ z : ℝ, A (-z) = A z)
    (hnn : ∀ z ∈ Set.Icc 0 h_max, 0 ≤ A z)
    (hanti : AntitoneOn A (Set.Icc 0 h_max))
    (hint : IntervalIntegrable A MeasureTheory.volume (-h_max) h_max)
    (hV_le : t₂ ^ 3 * V ≤ ∫ z in (-h_max)..h_max, A z) :
    ((1 : ℝ) / 2) * (1 + δ / (t₂ * r_hi)) * (t₂ ^ 3 * V) ≤
      ∫ z in (-min δ h_max)..h_max, A z := by
  set m : ℝ := min δ h_max
  have hm0 : 0 ≤ m := le_min hδ0 (le_of_lt hh_pos)
  have hm_le : m ≤ h_max := min_le_right δ h_max
  have ht2r_pos : 0 < t₂ * r_hi := lt_of_lt_of_le hh_pos hh_le
  have hneg_le : -h_max ≤ h_max := by linarith
  have hint_0h : IntervalIntegrable A MeasureTheory.volume 0 h_max :=
    hint.mono_set (by
      rw [Set.uIcc_of_le (le_of_lt hh_pos), Set.uIcc_of_le hneg_le]
      exact Set.Icc_subset_Icc (by linarith) le_rfl)
  have hint_nh0 : IntervalIntegrable A MeasureTheory.volume (-h_max) 0 :=
    hint.mono_set (by
      rw [Set.uIcc_of_le (show -h_max ≤ 0 by linarith), Set.uIcc_of_le hneg_le]
      exact Set.Icc_subset_Icc le_rfl (le_of_lt hh_pos))
  have hint_0m : IntervalIntegrable A MeasureTheory.volume 0 m :=
    hint.mono_set (by
      rw [Set.uIcc_of_le hm0, Set.uIcc_of_le hneg_le]
      exact Set.Icc_subset_Icc (by linarith) hm_le)
  have hint_mh : IntervalIntegrable A MeasureTheory.volume m h_max :=
    hint.mono_set (by
      rw [Set.uIcc_of_le hm_le, Set.uIcc_of_le hneg_le]
      exact Set.Icc_subset_Icc (by linarith) le_rfl)
  have hint_nm0 : IntervalIntegrable A MeasureTheory.volume (-m) 0 :=
    hint.mono_set (by
      rw [Set.uIcc_of_le (show -m ≤ 0 by linarith), Set.uIcc_of_le hneg_le]
      exact Set.Icc_subset_Icc (by linarith) (le_of_lt hh_pos))
  have heven_fun : (fun z : ℝ => A (-z)) = A := funext heven
  have hsym_h : (∫ z in (-h_max)..(0 : ℝ), A z) = ∫ z in (0 : ℝ)..h_max, A z := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := h_max) A
    rw [heven_fun, neg_zero] at hcomp
    exact hcomp.symm
  have hsym_m : (∫ z in (-m)..(0 : ℝ), A z) = ∫ z in (0 : ℝ)..m, A z := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := m) A
    rw [heven_fun, neg_zero] at hcomp
    exact hcomp.symm
  have hfull : (∫ z in (-h_max)..h_max, A z) = 2 * ∫ z in (0 : ℝ)..h_max, A z := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint_nh0 hint_0h
    linarith
  have hslab_eq : (∫ z in (-m)..h_max, A z) =
      (∫ z in (0 : ℝ)..m, A z) + ∫ z in (0 : ℝ)..h_max, A z := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint_nm0 hint_0h
    linarith
  have hlow : m * A m ≤ ∫ z in (0 : ℝ)..m, A z := by
    have hmono := intervalIntegral.integral_mono_on hm0
      (continuous_const.intervalIntegrable 0 m) hint_0m
      fun z hz => hanti ⟨hz.1, le_trans hz.2 hm_le⟩ ⟨hm0, hm_le⟩ hz.2
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    exact hmono
  have hhigh : (∫ z in m..h_max, A z) ≤ (h_max - m) * A m := by
    have hmono := intervalIntegral.integral_mono_on hm_le hint_mh
      (continuous_const.intervalIntegrable m h_max)
      fun z hz => hanti ⟨hm0, hm_le⟩ ⟨le_trans hm0 hz.1, hz.2⟩ hz.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact hmono
  have hsplit : (∫ z in (0 : ℝ)..m, A z) + ∫ z in m..h_max, A z = ∫ z in (0 : ℝ)..h_max, A z :=
    intervalIntegral.integral_add_adjacent_intervals hint_0m hint_mh
  have hcheb_mul : m * ∫ z in (0 : ℝ)..h_max, A z ≤ h_max * ∫ z in (0 : ℝ)..m, A z := by
    have h1 : (h_max - m) * (m * A m) ≤ (h_max - m) * ∫ z in (0 : ℝ)..m, A z :=
      mul_le_mul_of_nonneg_left hlow (sub_nonneg.mpr hm_le)
    have h2 : m * ∫ z in m..h_max, A z ≤ m * ((h_max - m) * A m) :=
      mul_le_mul_of_nonneg_left hhigh hm0
    have hr1 : (h_max - m) * (m * A m) = m * ((h_max - m) * A m) := by ring
    have hr2 : m * ∫ z in (0 : ℝ)..h_max, A z =
        m * (∫ z in (0 : ℝ)..m, A z) + m * (∫ z in m..h_max, A z) := by
      rw [← hsplit]; ring
    have hr3 : (h_max - m) * (∫ z in (0 : ℝ)..m, A z) + m * (∫ z in (0 : ℝ)..m, A z) =
        h_max * ∫ z in (0 : ℝ)..m, A z := by ring
    linarith
  have hcheb : (m / h_max) * ∫ z in (0 : ℝ)..h_max, A z ≤ ∫ z in (0 : ℝ)..m, A z := by
    have hdiv := div_le_div_of_nonneg_right hcheb_mul (le_of_lt hh_pos)
    have hlhs_eq : m * (∫ z in (0 : ℝ)..h_max, A z) / h_max =
        (m / h_max) * ∫ z in (0 : ℝ)..h_max, A z := by ring
    have hrhs_eq : h_max * (∫ z in (0 : ℝ)..m, A z) / h_max = ∫ z in (0 : ℝ)..m, A z := by
      field [hh_pos.ne']
    linarith
  have hratio : δ / (t₂ * r_hi) ≤ m / h_max := by
    by_cases hdm : δ ≤ h_max
    · have hm_eq : m = δ := min_eq_left hdm
      rw [hm_eq]
      exact div_le_div_of_nonneg_left hδ0 hh_pos hh_le
    · push Not at hdm
      have hm_eq : m = h_max := min_eq_right (le_of_lt hdm)
      rw [hm_eq, div_self hh_pos.ne']
      exact (div_le_one ht2r_pos).mpr hδ_le
  have hint_nn : 0 ≤ ∫ z in (0 : ℝ)..h_max, A z :=
    intervalIntegral.integral_nonneg (le_of_lt hh_pos) hnn
  have hfac_nn : 0 ≤ ((1 : ℝ) / 2) * (1 + δ / (t₂ * r_hi)) := by positivity
  have hstep1 : (δ / (t₂ * r_hi)) * ∫ z in (0 : ℝ)..h_max, A z ≤ ∫ z in (0 : ℝ)..m, A z :=
    le_trans (mul_le_mul_of_nonneg_right hratio hint_nn) hcheb
  have hstep2 : ((1 : ℝ) / 2) * (1 + δ / (t₂ * r_hi)) * (t₂ ^ 3 * V) ≤
      ((1 : ℝ) / 2) * (1 + δ / (t₂ * r_hi)) * (∫ z in (-h_max)..h_max, A z) :=
    mul_le_mul_of_nonneg_left hV_le hfac_nn
  have hcomb :
      ((1 : ℝ) / 2) * (1 + δ / (t₂ * r_hi)) * (∫ z in (-h_max)..h_max, A z) =
        (δ / (t₂ * r_hi)) * (∫ z in (0 : ℝ)..h_max, A z) + ∫ z in (0 : ℝ)..h_max, A z := by
    rw [hfull]; ring
  linarith


/-! ### 3. Lever 3: Exact Directional-Mean `C_g = 1` Layer-Cake `L_grad` -/

/-- Exact secant linear-envelope identity on `[-s, s]` for the unclipped gradient square
`(1 - u_k (1 - x))²`: the residual is `u_k² (s² - x²) ≥ 0` with zero division by `s`. -/
theorem grad_linear_envelope_identity (u_k s x : ℝ) :
    ((1 - u_k) ^ 2 + u_k ^ 2 * s ^ 2 + 2 * u_k * (1 - u_k) * x) -
      (1 - u_k * (1 - x)) ^ 2 = u_k ^ 2 * (s ^ 2 - x ^ 2) := by
  ring

/-- **Pointwise Sharp `C_g = 1` Linear Majorant (Lever 3):**
For ALL `u_k, s, x ∈ ℝ` with `x ∈ [-s, s]`,
`(max 0 (1 - u_k (1 - x)))² ≤ (1 - u_k)² + u_k² s² + 2 u_k (1 - u_k) x`. -/
theorem grad_pos_part_sq_le_linear_envelope (u_k : ℝ) {s x : ℝ}
    (hx_lo : -s ≤ x) (hx_hi : x ≤ s) :
    (max 0 (1 - u_k * (1 - x))) ^ 2 ≤
      (1 - u_k) ^ 2 + u_k ^ 2 * s ^ 2 + 2 * u_k * (1 - u_k) * x := by
  have hx2 : x ^ 2 ≤ s ^ 2 := by
    have h1 : 0 ≤ (s - x) * (s + x) := mul_nonneg (by linarith) (by linarith)
    linarith [show (s - x) * (s + x) = s ^ 2 - x ^ 2 by ring]
  have hid := grad_linear_envelope_identity u_k s x
  have hrem_nn : 0 ≤ u_k ^ 2 * (s ^ 2 - x ^ 2) := mul_nonneg (sq_nonneg u_k) (sub_nonneg.mpr hx2)
  have hsq_nn : 0 ≤ (1 - u_k * (1 - x)) ^ 2 := sq_nonneg _
  by_cases hneg : 1 - u_k * (1 - x) ≤ 0
  · rw [max_eq_left hneg]
    linarith [show (0 : ℝ) ^ 2 = 0 by ring]
  · push Not at hneg
    rw [max_eq_right (le_of_lt hneg)]
    linarith

/-- Exact evaluation of the linear majorant at the directional mean `x = s² = d_u`. -/
theorem grad_linear_envelope_at_sq (u_k s : ℝ) :
    (1 - u_k) ^ 2 + u_k ^ 2 * s ^ 2 + 2 * u_k * (1 - u_k) * s ^ 2 =
      (1 - s ^ 2) * (1 - u_k) ^ 2 + s ^ 2 := by
  ring

/-- Exact two-point extreme-law polynomial identity (`FRONTIER_REPORT.md` Section 2.3). -/
theorem grad_two_point_extreme_identity (u_k s : ℝ) :
    ((1 + s) / 2) * (1 - u_k * (1 - s)) ^ 2 + ((1 - s) / 2) * (1 - u_k * (1 + s)) ^ 2 =
      (1 - s ^ 2) * (1 - u_k) ^ 2 + s ^ 2 := by
  ring

/-- **Sharp `C_g = 1` Expectation Bound (Finite Probability Law, Lever 3):**
For any finite probability distribution `(w_i)` on `[-s, s]` with mean `∑ w_i X_i = s²`,
`∑ w_i (max 0 (1 - u_k (1 - X_i)))² ≤ (1 - s²)(1 - u_k)² + s²`. -/
theorem grad_Cg_eq_one_finset {ι : Type*} (S : Finset ι) (w X : ι → ℝ) (u_k s : ℝ)
    (hw_nn : ∀ i ∈ S, 0 ≤ w i) (hw_sum : ∑ i ∈ S, w i = 1)
    (hX_range : ∀ i ∈ S, -s ≤ X i ∧ X i ≤ s)
    (hX_mean : ∑ i ∈ S, w i * X i = s ^ 2) :
    ∑ i ∈ S, w i * (max 0 (1 - u_k * (1 - X i))) ^ 2 ≤
      (1 - s ^ 2) * (1 - u_k) ^ 2 + s ^ 2 := by
  have hle :
      (∑ i ∈ S, w i * (max 0 (1 - u_k * (1 - X i))) ^ 2) ≤
      ∑ i ∈ S, w i * ((1 - u_k) ^ 2 + u_k ^ 2 * s ^ 2 + 2 * u_k * (1 - u_k) * X i) := by
    refine Finset.sum_le_sum fun i hi => ?_
    exact mul_le_mul_of_nonneg_left
      (grad_pos_part_sq_le_linear_envelope u_k (hX_range i hi).1 (hX_range i hi).2)
      (hw_nn i hi)
  have heval :
      (∑ i ∈ S, w i * ((1 - u_k) ^ 2 + u_k ^ 2 * s ^ 2 + 2 * u_k * (1 - u_k) * X i)) =
      (1 - s ^ 2) * (1 - u_k) ^ 2 + s ^ 2 := by
    have hpt : ∀ i ∈ S,
        w i * ((1 - u_k) ^ 2 + u_k ^ 2 * s ^ 2 + 2 * u_k * (1 - u_k) * X i) =
        ((1 - u_k) ^ 2 + u_k ^ 2 * s ^ 2) * w i + (2 * u_k * (1 - u_k)) * (w i * X i) := by
      intro i _; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hw_sum, hX_mean]
    ring
  linarith

/-- **Sharp `C_g = 1` Expectation Bound (General Probability Measure, Lever 3):**
For ANY probability measure `μ` and integrable random variable `X ∈ [-s, s]` with `∫ X ∂μ = s²`,
`∫ (max 0 (1 - u_k (1 - X)))² ∂μ ≤ (1 - s²)(1 - u_k)² + s²`. -/
theorem grad_Cg_eq_one_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (X : Ω → ℝ) (u_k s : ℝ)
    (hX_int : MeasureTheory.Integrable X μ)
    (hg_int : MeasureTheory.Integrable (fun ω => (max 0 (1 - u_k * (1 - X ω))) ^ 2) μ)
    (hX_range : ∀ ω, -s ≤ X ω ∧ X ω ≤ s)
    (hX_mean : ∫ ω, X ω ∂μ = s ^ 2) :
    ∫ ω, (max 0 (1 - u_k * (1 - X ω))) ^ 2 ∂μ ≤
      (1 - s ^ 2) * (1 - u_k) ^ 2 + s ^ 2 := by
  set c₀ : ℝ := (1 - u_k) ^ 2 + u_k ^ 2 * s ^ 2
  set c₁ : ℝ := 2 * u_k * (1 - u_k)
  have hc₀_int : MeasureTheory.Integrable (fun _ : Ω => c₀) μ :=
    MeasureTheory.integrable_const c₀
  have hc₁_int : MeasureTheory.Integrable (fun ω => c₁ * X ω) μ :=
    hX_int.const_mul c₁
  have hlin_int : MeasureTheory.Integrable (fun ω => c₀ + c₁ * X ω) μ :=
    hc₀_int.add hc₁_int
  have hle : ∫ ω, (max 0 (1 - u_k * (1 - X ω))) ^ 2 ∂μ ≤ ∫ ω, (c₀ + c₁ * X ω) ∂μ :=
    MeasureTheory.integral_mono hg_int hlin_int fun ω => by
      dsimp only [c₀, c₁]
      exact grad_pos_part_sq_le_linear_envelope u_k (hX_range ω).1 (hX_range ω).2
  have heval : ∫ ω, (c₀ + c₁ * X ω) ∂μ = (1 - s ^ 2) * (1 - u_k) ^ 2 + s ^ 2 := by
    rw [MeasureTheory.integral_add hc₀_int hc₁_int, MeasureTheory.integral_const,
        MeasureTheory.probReal_univ, smul_eq_mul, one_mul, MeasureTheory.integral_const_mul,
        hX_mean]
    dsimp only [c₀, c₁]
    ring
  linarith

/-- **Exact Completing-the-Square Separation for `L_grad` (Lever 3):**
For `0 ≤ a₁`, `0 < b`, `0 ≤ t`, and `0 < C < a₁ + b`,
`C² - (C² b² / ((a₁ + b)² - C²)) (max 0 (1 - t))² ≤ (a₁ + b t)²`. -/
theorem grad_completing_square_sep {a₁ b C t : ℝ}
    (_ha₁ : 0 ≤ a₁) (hb : 0 < b) (hC : 0 < C) (hC_lt : C < a₁ + b) (_ht : 0 ≤ t) :
    C ^ 2 - (C ^ 2 * b ^ 2 / ((a₁ + b) ^ 2 - C ^ 2)) * (max 0 (1 - t)) ^ 2 ≤
      (a₁ + b * t) ^ 2 := by
  have hS_pos : 0 < a₁ + b := lt_trans hC hC_lt
  have hden_pos : 0 < (a₁ + b) ^ 2 - C ^ 2 := by
    have hprod : 0 < (a₁ + b - C) * (a₁ + b + C) := mul_pos (by linarith) (by linarith)
    linarith [show (a₁ + b - C) * (a₁ + b + C) = (a₁ + b) ^ 2 - C ^ 2 by ring]
  by_cases ht1 : 1 - t ≤ 0
  · rw [max_eq_left ht1]
    have h1 : C ^ 2 - (C ^ 2 * b ^ 2 / ((a₁ + b) ^ 2 - C ^ 2)) * (0 : ℝ) ^ 2 = C ^ 2 := by ring
    rw [h1]
    have hle : C ≤ a₁ + b * t := by
      have hbt : b * 1 ≤ b * t := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hb)
      rw [mul_one] at hbt
      linarith
    exact pow_le_pow_left₀ (le_of_lt hC) hle 2
  · push Not at ht1
    rw [max_eq_right (le_of_lt ht1)]
    have hdiff :
        (a₁ + b * t) ^ 2 - (C ^ 2 - (C ^ 2 * b ^ 2 / ((a₁ + b) ^ 2 - C ^ 2)) * (1 - t) ^ 2) =
        (((a₁ + b) ^ 2 - C ^ 2) - (a₁ + b) * (b * (1 - t))) ^ 2 / ((a₁ + b) ^ 2 - C ^ 2) := by
      field [hden_pos.ne']
    have hnn : 0 ≤ (((a₁ + b) ^ 2 - C ^ 2) - (a₁ + b) * (b * (1 - t))) ^ 2 / ((a₁ + b) ^ 2 -
      C ^ 2) :=
      div_nonneg (sq_nonneg _) (le_of_lt hden_pos)
    linarith

/-- Radial profile `a₁(z³) = 1 - F(z³) = (1 - z)² (2 + z) / 2`. -/
noncomputable def a1Poly (z : ℝ) : ℝ :=
  (1 - z) ^ 2 * (2 + z) / 2

/-- Gradient profile `b_max(z³) = 3 z³ f(z³) = (3/2) (z - z³)`. -/
noncomputable def bMaxPoly (z : ℝ) : ℝ :=
  (3 / 2 : ℝ) * (z - z ^ 3)

/-- Exact radial-plus-gradient sum identity `a₁(z³) + b_max(z³) = 1 - z³`. -/
theorem a1_add_bMax_eq (z : ℝ) : a1Poly z + bMaxPoly z = 1 - z ^ 3 := by
  unfold a1Poly bMaxPoly
  ring

/-- **Exact Tail Polynomial Identity for `Φ_{v,grad}` on `[z_g, 1]` (Lever 3):**
With `C(z³) = c_fac (1 - z³)`, `(9/8) ec(z³) z⁴ = (81/32)(c_fac² / (1 - c_fac²))(z⁶ - 2z⁸ + z¹⁰)`.
-/
theorem grad_tail_error_poly_eq {z c_fac : ℝ}
    (hz : 1 - z ^ 3 ≠ 0) (hc : 1 - c_fac ^ 2 ≠ 0) :
    let C := c_fac * (1 - z ^ 3)
    ((9 : ℝ) / 8) *
        (C ^ 2 * (bMaxPoly z) ^ 2 / ((a1Poly z + bMaxPoly z) ^ 2 - C ^ 2)) * z ^ 4 =
      ((81 : ℝ) / 32) * (c_fac ^ 2 / (1 - c_fac ^ 2)) * (z ^ 6 - 2 * z ^ 8 + z ^ 10) := by
  dsimp only
  rw [a1_add_bMax_eq z]
  unfold bMaxPoly
  have hden : (1 - z ^ 3) ^ 2 - (c_fac * (1 - z ^ 3)) ^ 2 =
      (1 - z ^ 3) ^ 2 * (1 - c_fac ^ 2) := by ring
  rw [hden]
  field [hz, hc]

/-- Exact closed-form antiderivative of the `L_grad` tail polynomial on `[l, h]`. -/
theorem grad_tail_error_integral_eq (l h : ℝ) :
    ∫ z in l..h, (z ^ 6 - 2 * z ^ 8 + z ^ 10) =
      (h ^ 7 - l ^ 7) / 7 - 2 * ((h ^ 9 - l ^ 9) / 9) + (h ^ 11 - l ^ 11) / 11 := by
  have h6 : IntervalIntegrable (fun z : ℝ => z ^ 6) MeasureTheory.volume l h :=
    (continuous_pow 6).intervalIntegrable l h
  have h8 : IntervalIntegrable (fun z : ℝ => 2 * z ^ 8) MeasureTheory.volume l h :=
    (continuous_const.mul (continuous_pow 8)).intervalIntegrable l h
  have h10 : IntervalIntegrable (fun z : ℝ => z ^ 10) MeasureTheory.volume l h :=
    (continuous_pow 10).intervalIntegrable l h
  rw [intervalIntegral.integral_add (h6.sub h8) h10,
      intervalIntegral.integral_sub h6 h8,
      intervalIntegral.integral_const_mul,
      integral_pow, integral_pow, integral_pow,
      show (6 + 1 : ℕ) = 7 from rfl,
      show (8 + 1 : ℕ) = 9 from rfl,
      show (10 + 1 : ℕ) = 11 from rfl]
  push_cast
  ring

/-- Exact Layer-Cake `W₀` weight integral in `run.py`. -/
theorem grad_layer_cake_W0_eq (c_fac zl zh : ℝ) :
    ∫ z in zl..zh, (c_fac ^ 2 / 3) * (1 - z ^ 3) * (3 * z ^ 2) =
      (c_fac ^ 2 / 6) * ((1 - zl ^ 3) ^ 2 - (1 - zh ^ 3) ^ 2) := by
  have hrew : ∀ z : ℝ, (c_fac ^ 2 / 3) * (1 - z ^ 3) * (3 * z ^ 2) =
      c_fac ^ 2 * (z ^ 2 - z ^ 5) := fun z => by ring
  simp_rw [hrew]
  rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub
        ((continuous_pow 2).intervalIntegrable zl zh)
        ((continuous_pow 5).intervalIntegrable zl zh),
      integral_pow, integral_pow,
      show (2 + 1 : ℕ) = 3 from rfl,
      show (5 + 1 : ℕ) = 6 from rfl]
  push_cast
  ring

/-- Exact Layer-Cake `W₂` weight integral in `run.py`. -/
theorem grad_layer_cake_W2_eq (c_fac zl zh : ℝ) :
    ∫ z in zl..zh, (c_fac ^ 2 / 3) * (1 - z ^ 3) * z ^ 2 * (3 * z ^ 2) =
      c_fac ^ 2 * ((zh ^ 5 - zl ^ 5) / 5 - (zh ^ 8 - zl ^ 8) / 8) := by
  have hrew : ∀ z : ℝ, (c_fac ^ 2 / 3) * (1 - z ^ 3) * z ^ 2 * (3 * z ^ 2) =
      c_fac ^ 2 * (z ^ 4 - z ^ 7) := fun z => by ring
  simp_rw [hrew]
  rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub
        ((continuous_pow 4).intervalIntegrable zl zh)
        ((continuous_pow 7).intervalIntegrable zl zh),
      integral_pow, integral_pow,
      show (4 + 1 : ℕ) = 5 from rfl,
      show (7 + 1 : ℕ) = 8 from rfl]
  push_cast
  ring


/-! ### 4. Lever 4: Exact V2 Frontier Domination (`30.20×` PR `#301894`, `2.420×` V1) -/

/-- Certified V2 30-decimal upper endpoint `1.450792753073456318164256229312` in atomic units. -/
noncomputable def upperCertV2 : ℝ :=
  (1450792753073456318164256229312 : ℝ) / 10 ^ 30

/-- Exact 30-decimal downward floor of the V2 certified normalized decrement `δ_V2`. -/
noncomputable def deltaCertLoV2 : ℝ :=
  (3437589340737117644006 : ℝ) / 10 ^ 30

/-- 15-digit rational lower bracket on `π`. -/
noncomputable def piLo15 : ℝ :=
  (314159265358979 : ℝ) / 10 ^ 14

/-- 15-digit rational upper bracket on `π`. -/
noncomputable def piHi15 : ℝ :=
  (314159265358980 : ℝ) / 10 ^ 14

/-- 15-digit rational lower bound on the ion-sphere constant `C_0 = (9/10)(4 π / 3)^(1/3)`. -/
noncomputable def c0LoCert : ℝ :=
  (145079275861482 : ℝ) / 10 ^ 14

/-- 15-digit rational upper bound on the ion-sphere constant `C_0 = (9/10)(4 π / 3)^(1/3)`. -/
noncomputable def c0HiCert : ℝ :=
  (145079275861483 : ℝ) / 10 ^ 14

/-- Ion-sphere constant `C_0(π) = (9/10)(4 π / 3)^(1/3)`. -/
noncomputable def ionSphereC0 (pi : ℝ) : ℝ :=
  ((9 : ℝ) / 10) * ((4 * pi / 3) ^ ((1 : ℝ) / 3))

/-- Kernel-verified 15-digit rational enclosure `c0LoCert ≤ C_0(π) ≤ c0HiCert`. -/
theorem ionSphereC0_bounds {pi : ℝ} (hpi_lo : piLo15 ≤ pi) (hpi_hi : pi ≤ piHi15) :
    c0LoCert ≤ ionSphereC0 pi ∧ ionSphereC0 pi ≤ c0HiCert := by
  have hpi_pos : 0 < pi := by
    have h0 : (0 : ℝ) < piLo15 := by unfold piLo15; norm_num1
    linarith
  have h4pi_pos : 0 < 4 * pi / 3 := by positivity
  have hrpow_pos : 0 < (4 * pi / 3) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos h4pi_pos _
  have hC0_nn : 0 ≤ ionSphereC0 pi := by
    unfold ionSphereC0
    positivity
  have hrpow_cube : ((4 * pi / 3) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 4 * pi / 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt h4pi_pos)]
    have hexp : ((1 : ℝ) / 3) * (3 : ℕ) = 1 := by norm_num1
    rw [hexp, Real.rpow_one]
  have hC0_cube : (ionSphereC0 pi) ^ 3 = ((9 : ℝ) / 10) ^ 3 * (4 * pi / 3) := by
    unfold ionSphereC0
    rw [mul_pow, hrpow_cube]
  have hlo_cube : c0LoCert ^ 3 ≤ ((9 : ℝ) / 10) ^ 3 * (4 * piLo15 / 3) := by
    unfold c0LoCert piLo15
    norm_num1
  have hhi_cube : ((9 : ℝ) / 10) ^ 3 * (4 * piHi15 / 3) ≤ c0HiCert ^ 3 := by
    unfold c0HiCert piHi15
    norm_num1
  have hlo_nn : 0 ≤ c0LoCert := by unfold c0LoCert; norm_num1
  have hhi_nn : 0 ≤ c0HiCert := by unfold c0HiCert; norm_num1
  constructor
  · refine le_of_cube_le_cube hlo_nn hC0_nn ?_
    rw [hC0_cube]
    have hpi_step : ((9 : ℝ) / 10) ^ 3 * (4 * piLo15 / 3) ≤ ((9 : ℝ) / 10) ^ 3 * (4 * pi / 3) := by
      linarith
    exact le_trans hlo_cube hpi_step
  · refine le_of_cube_le_cube hC0_nn hhi_nn ?_
    rw [hC0_cube]
    have hpi_step : ((9 : ℝ) / 10) ^ 3 * (4 * pi / 3) ≤ ((9 : ℝ) / 10) ^ 3 * (4 * piHi15 / 3) := by
      linarith
    exact le_trans hpi_step hhi_cube

/-- Strict improvement of V2 over V1 (`C_hi_V2 < C_hi_V1`). -/
theorem v2_strictly_beats_v1 : upperCertV2 < upperCert := by
  unfold upperCertV2 upperCert
  norm_num1

/-- Strict chain `C_hi_V2 < C_hi_V1 < C_hi_PR301894 < C_0`. -/
theorem v2_chain_lt_C0 {pi : ℝ} (hpi_lo : piLo15 ≤ pi) (hpi_hi : pi ≤ piHi15) :
    upperCertV2 < upperCert ∧ upperCert < pr301894Upper ∧ pr301894Upper < ionSphereC0 pi := by
  have hC0 := (ionSphereC0_bounds hpi_lo hpi_hi).1
  have hpr_lt : pr301894Upper < c0LoCert := by
    unfold pr301894Upper c0LoCert
    norm_num1
  exact ⟨v2_strictly_beats_v1, certified_beats_pr301894, lt_of_lt_of_le hpr_lt hC0⟩

/-- **Exact `> 30×` PR `#301894` Frontier Domination (Lever 4):**
`ΔC_V2 = C_0 - C_hi_V2 > 30 · (C_0 - C_hi_PR301894) = 30 · ΔC_PR301894`. -/
theorem v2_beats_30x_pr301894 {pi : ℝ} (hpi_lo : piLo15 ≤ pi) (hpi_hi : pi ≤ piHi15) :
    30 * (ionSphereC0 pi - pr301894Upper) < ionSphereC0 pi - upperCertV2 := by
  have hC0_hi := (ionSphereC0_bounds hpi_lo hpi_hi).2
  have hnum : 29 * c0HiCert < 30 * pr301894Upper - upperCertV2 := by
    unfold c0HiCert pr301894Upper upperCertV2
    norm_num1
  linarith

/-- **Exact `> 2.4×` V1 Frontier Domination (Lever 4):**
`ΔC_V2 = C_0 - C_hi_V2 > (24/10) · (C_0 - C_hi_V1) = 2.4 · ΔC_V1`. -/
theorem v2_beats_24_tenths_v1 {pi : ℝ} (hpi_lo : piLo15 ≤ pi) (hpi_hi : pi ≤ piHi15) :
    ((24 : ℝ) / 10) * (ionSphereC0 pi - upperCert) < ionSphereC0 pi - upperCertV2 := by
  have hC0_hi := (ionSphereC0_bounds hpi_lo hpi_hi).2
  have hnum : ((14 : ℝ) / 10) * c0HiCert < ((24 : ℝ) / 10) * upperCert - upperCertV2 := by
    unfold c0HiCert upperCert upperCertV2
    norm_num1
  linarith

/-- `deltaCertLoV2` is strictly below the Case-1 reserve `1 / 15000000`, so Case 2 governs. -/
theorem deltaCertLoV2_le_case1 :
    deltaCertLoV2 ≤ (4 / 3 : ℝ) * ((1 : ℝ) / 10000) * ((1 : ℝ) / 2000) := by
  unfold deltaCertLoV2
  norm_num1

private lemma v2_cube_step1 :
    ((9 : ℝ) / 10 - deltaCertLoV2) ^ 3 ≤
      (72899999164665793391475936842688 : ℝ) / 10 ^ 32 := by
  unfold deltaCertLoV2
  norm_num1

private lemma v2_cube_step2 :
    ((72899999164665793391475936842688 : ℝ) / 10 ^ 32) * (4 * piHiCert / 3) <
      upperCertV2 ^ 3 := by
  unfold piHiCert upperCertV2
  norm_num1

/-- **Heartbeat-Safe Split 35-Digit Cube Inequality for V2:**
`((9/10) - deltaCertLoV2)³ (4 piHiCert / 3) < upperCertV2³`. -/
theorem v2_certified_cube_ineq :
    ((9 : ℝ) / 10 - deltaCertLoV2) ^ 3 * (4 * piHiCert / 3) < upperCertV2 ^ 3 := by
  have hpi_pos : (0 : ℝ) ≤ 4 * piHiCert / 3 := by
    unfold piHiCert
    norm_num1
  have h1 := mul_le_mul_of_nonneg_right v2_cube_step1 hpi_pos
  exact lt_of_le_of_lt h1 v2_cube_step2

/-- **Master V2 Upper-Endpoint Closure Theorem:**
Given Pálsson's physical closure `C_LO ≤ (9/10 - δ) (4 π / 3)^(1/3)`, `0 < π ≤ piHiCert`, and
`deltaCertLoV2 ≤ δ ≤ 9/10`, concludes `C_LO ≤ 1.450792753073456318164256229312`. -/
theorem v2_certified_upper_endpoint_closure {C_LO δ pi : ℝ}
    (hδ_le : δ ≤ (9 : ℝ) / 10)
    (hδ_lo : deltaCertLoV2 ≤ δ)
    (hpi_pos : 0 < pi)
    (hpi_le : pi ≤ piHiCert)
    (hpalsson : C_LO ≤ ((9 : ℝ) / 10 - δ) * ((4 * pi / 3) ^ ((1 : ℝ) / 3))) :
    C_LO ≤ upperCertV2 := by
  have hChi_nn : 0 ≤ upperCertV2 := by
    unfold upperCertV2
    norm_num1
  exact ion_sphere_upper_closure hδ_le hδ_lo hpi_pos hpi_le hChi_nn hpalsson
    (le_of_lt v2_certified_cube_ineq)

end LiebOxford

end

end Papers.lieb_oxford_screening
