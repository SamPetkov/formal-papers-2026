module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Decision-Optimal Conformal Prediction Sets under Group-, Label-, and
Localized-Conditional Guarantees",
Hexagon 2612.01048v1 (30 November 2026), https://hexagonmath.org/2612.01048v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/group-rocp-lean/tree/79d1c9dd4ef29f8d925ca70cd71126a58a00d10d
-/

public import Papers.group_rocp.Part03

/-!
# Decision-Optimal Conformal Prediction Sets under Group-, Label-, and Localized-Conditional
Guarantees (Part 4)

Part 4 of 6 of the Lean 4 formalization of Hexagon `2612.01048v1`.
-/

namespace Papers.group_rocp

@[expose] public section

open scoped BigOperators

namespace SolveAll.GroupLabelConditionalROCP

/-- **Lemma 5(4): Rare-Group Tail and Unconditional Expectation Bounds for `η_hi(D_cal)`.**
For any fixed anchor policy `κ` with induced kernel `π`, positive weight masses `μ_m > 0`,
targets `α_m ∈ (0, 1)`, calibration size `n > 0`, and grid resolution `L > 0`:
1. For every `t > 0`, `Pr(c₀ + t < η_hi(D_cal)) ≤ (1 / (t^2 * n)) * ∑ m, 1 / (α_m^2 * μ_m)`,
2. Unconditionally in expectation,
   `E[η_hi(D_cal)] ≤ c₀ + 2 * √((2 / n) * ∑ m, 1 / (α_m^2 * μ_m))`,
where `c₀ = 1/L + max_m ((max 0 (g_m(π)) + (1 - α_m)/n) / (α_m * μ_m))`. -/
theorem mixEtaHi_concentration {X Y A U : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype U]
    [DecidableEq Y] [DecidableEq A] {n M L : ℕ}
    (hn : 0 < n) (hM : 0 < M) (hL : 0 < L)
    (ℓ : A → Y → ℝ)
    {P_X : X → ℝ} (hPX : IsProbDist P_X)
    {P_cond : X → Y → ℝ} (hPcond : ∀ x, IsProbDist (P_cond x))
    {w : Fin M → X → Y → ℝ} (hw : ∀ m x y, 0 ≤ w m x y ∧ w m x y ≤ 1)
    {α : Fin M → ℝ} (hα : ∀ m, 0 < α m ∧ α m < 1)
    (hμ : ∀ m : Fin M, 0 < weightMass P_X P_cond w m)
    (κ : X → U → Anchor A Y) {pU : U → ℝ} (hpU : IsProbDist pU) :
    let π := inducedKernel κ pU
    let q := calSampleDist (L := L) P_X P_cond pU
    let η_hi : (Fin n → (X × Y) × (U × Fin L)) → ℝ := fun D_cal =>
      mixEtaHi (fun m i => w m (D_cal i).1.1 (D_cal i).1.2)
        (fun i =>
          mixScore ℓ κ (gridVal L) (D_cal i).1.1 (D_cal i).2.1 (D_cal i).2.2 (D_cal i).1.2) α
    let hMne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
    let c₀ : ℝ := (1 / (L : ℝ)) + Finset.univ.sup' hMne fun m : Fin M =>
      (max 0 (kernelShortfall ℓ P_X P_cond w α π m) + (1 - α m) / (n : ℝ)) /
        (α m * weightMass P_X P_cond w m)
    let C_cal : ℝ := (1 / (n : ℝ)) * ∑ m : Fin M, 1 / ((α m) ^ 2 * weightMass P_X P_cond w m)
    (∀ t : ℝ, 0 < t →
      ∑ D_cal : Fin n → (X × Y) × (U × Fin L),
        prodDist n q D_cal * (if c₀ + t < η_hi D_cal then (1 : ℝ) else 0) ≤ C_cal / t ^ 2) ∧
    (∑ D_cal : Fin n → (X × Y) × (U × Fin L), prodDist n q D_cal * η_hi D_cal ≤
      c₀ + 2 * Real.sqrt (2 * C_cal)) := by
  dsimp only
  set π := inducedKernel κ pU
  set q := calSampleDist (L := L) P_X P_cond pU
  set η_hi : (Fin n → (X × Y) × (U × Fin L)) → ℝ := fun D_cal =>
    mixEtaHi (fun m i => w m (D_cal i).1.1 (D_cal i).1.2)
      (fun i => mixScore ℓ κ (gridVal L) (D_cal i).1.1 (D_cal i).2.1 (D_cal i).2.2 (D_cal i).1.2) α
  have hMne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  set c₀ : ℝ := (1 / (L : ℝ)) + Finset.univ.sup' hMne fun m : Fin M =>
    (max 0 (kernelShortfall ℓ P_X P_cond w α π m) + (1 - α m) / (n : ℝ)) /
      (α m * weightMass P_X P_cond w m)
  set C_cal : ℝ := (1 / (n : ℝ)) * ∑ m : Fin M, 1 / ((α m) ^ 2 * weightMass P_X P_cond w m)
  have hq : IsProbDist q := isProbDist_calSampleDist hL hPX hPcond hpU
  have hV := gridVal_bounds hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have htail : ∀ t : ℝ, 0 < t →
      ∑ D_cal : Fin n → (X × Y) × (U × Fin L),
        prodDist n q D_cal * (if c₀ + t < η_hi D_cal then (1 : ℝ) else 0) ≤ C_cal / t ^ 2 := by
    intro t ht
    set η := c₀ + t
    have hc₀_ge : 1 / (L : ℝ) ≤ c₀ := by
      have hterm0 : 0 ≤
        (max 0 (kernelShortfall ℓ P_X P_cond w α π ⟨0, hM⟩) + (1 - α ⟨0, hM⟩) / (n : ℝ)) /
          (α ⟨0, hM⟩ * weightMass P_X P_cond w ⟨0, hM⟩) := by
        have h1 : 0 ≤ max 0 (kernelShortfall ℓ P_X P_cond w α π ⟨0, hM⟩) := le_max_left _ _
        have h2 : 0 < 1 - α ⟨0, hM⟩ := by linarith [(hα ⟨0, hM⟩).2]
        have h3 : 0 < α ⟨0, hM⟩ := (hα ⟨0, hM⟩).1
        have h4 : 0 < weightMass P_X P_cond w ⟨0, hM⟩ := hμ ⟨0, hM⟩
        positivity
      have hsup0 : 0 ≤ Finset.univ.sup' hMne fun m : Fin M =>
          (max 0 (kernelShortfall ℓ P_X P_cond w α π m) + (1 - α m) / (n : ℝ)) /
            (α m * weightMass P_X P_cond w m) :=
        le_trans hterm0 (Finset.le_sup' (fun m : Fin M =>
          (max 0 (kernelShortfall ℓ P_X P_cond w α π m) + (1 - α m) / (n : ℝ)) /
            (α m * weightMass P_X P_cond w m)) (Finset.mem_univ (⟨0, hM⟩ : Fin M)))
      linarith
    have hη_pos : 0 ≤ η := by linarith [show (0 : ℝ) < 1 / (L : ℝ) by positivity]
    by_cases hη1 : 1 ≤ η
    · -- Since η_hi ≤ 1 always, Pr(η < η_hi) = 0 ≤ C_cal / t^2
      have hzero : ∑ D_cal : Fin n → (X × Y) × (U × Fin L),
          prodDist n q D_cal * (if η < η_hi D_cal then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun D_cal _ => ?_
        have hle1 : η_hi D_cal ≤ 1 := (mixEtaHi_bounds fun i => mixScore_bounds ℓ κ hV _ _ _ _).2
        rw [ite_eq_right (by linarith), mul_zero]
      rw [hzero]
      have hC0 : 0 ≤ C_cal := mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => by
        have h1 := (hα m).1; have h2 := hμ m; positivity)
      exact div_nonneg hC0 (sq_nonneg t)
    · push Not at hη1
      -- Union bound over m : Fin M
      have hunion : ∀ D_cal : Fin n → (X × Y) × (U × Fin L),
          (if η < η_hi D_cal then (1 : ℝ) else 0) ≤
            ∑ m : Fin M, if η < calQuantileHi (fun i => w m (D_cal i).1.1 (D_cal i).1.2)
              (fun i =>
                mixScore ℓ κ (gridVal L) (D_cal i).1.1 (D_cal i).2.1 (D_cal i).2.2 (D_cal i).1.2)
                (α m)
            then (1 : ℝ) else 0 := by
        intro D_cal
        by_cases hlt : η < η_hi D_cal
        · rw [ite_eq_left hlt]
          have hη_eq : η_hi D_cal = Finset.univ.sup' hMne fun m : Fin M =>
              calQuantileHi (fun i => w m (D_cal i).1.1 (D_cal i).1.2)
                (fun i =>
                  mixScore ℓ κ (gridVal L) (D_cal i).1.1 (D_cal i).2.1 (D_cal i).2.2 (D_cal i).1.2)
                  (α m) := by
            simp only [η_hi, mixEtaHi, dite_eq_left hMne]
          obtain ⟨m₀, _, hm₀⟩ := Finset.exists_mem_eq_sup' hMne (fun m : Fin M =>
            calQuantileHi (fun i => w m (D_cal i).1.1 (D_cal i).1.2)
              (fun i =>
                mixScore ℓ κ (gridVal L) (D_cal i).1.1 (D_cal i).2.1 (D_cal i).2.2 (D_cal i).1.2)
                (α m))
          have hm₀_gt : η < calQuantileHi (fun i => w m₀ (D_cal i).1.1 (D_cal i).1.2)
              (fun i =>
                mixScore ℓ κ (gridVal L) (D_cal i).1.1 (D_cal i).2.1 (D_cal i).2.2 (D_cal i).1.2)
                (α m₀) := by
            linarith
          calc
            (1 : ℝ) = if η < calQuantileHi (fun i => w m₀ (D_cal i).1.1 (D_cal i).1.2)
                (fun i =>
                  mixScore ℓ κ (gridVal L) (D_cal i).1.1 (D_cal i).2.1 (D_cal i).2.2 (D_cal i).1.2)
                  (α m₀)
              then (1 : ℝ) else 0 := (ite_eq_left hm₀_gt).symm
            _ ≤ ∑ m : Fin M, if η < calQuantileHi (fun i => w m (D_cal i).1.1 (D_cal i).1.2)
                (fun i =>
                  mixScore ℓ κ (gridVal L) (D_cal i).1.1 (D_cal i).2.1 (D_cal i).2.2 (D_cal i).1.2)
                  (α m)
              then (1 : ℝ) else 0 :=
              Finset.single_le_sum
                (f := fun m : Fin M =>
                  if η < calQuantileHi (fun i => w m (D_cal i).1.1 (D_cal i).1.2)
                  (fun i =>
                    mixScore ℓ κ (gridVal L) (D_cal i).1.1 (D_cal i).2.1 (D_cal i).2.2
                    (D_cal i).1.2) (α m)
                  then (1 : ℝ) else 0)
                (fun m _ => by split_ifs <;> linarith) (Finset.mem_univ m₀)
        · rw [ite_eq_right hlt]
          exact Finset.sum_nonneg fun m _ => by split_ifs <;> linarith
      -- Bound each coordinate m via iid_chebyshev_lower
      have hcoord : ∀ m : Fin M,
          ∑ D_cal : Fin n → (X × Y) × (U × Fin L),
            prodDist n q D_cal *
              (if η < calQuantileHi (fun i => w m (D_cal i).1.1 (D_cal i).1.2)
                (fun i =>
                  mixScore ℓ κ (gridVal L) (D_cal i).1.1 (D_cal i).2.1 (D_cal i).2.2 (D_cal i).1.2)
                  (α m)
              then (1 : ℝ) else 0) ≤
            (1 / ((n : ℝ) * t ^ 2)) * (1 / ((α m) ^ 2 * weightMass P_X P_cond w m)) := by
        intro m
        let A_m : (X × Y) × (U × Fin L) → ℝ := fun z =>
          w m z.1.1 z.1.2 *
            ((if mixScore ℓ κ (gridVal L) z.1.1 z.2.1 z.2.2 z.1.2 ≤ η then (1 : ℝ) else 0) -
            (1 - α m))
        set μ_A := ∑ z : (X × Y) × (U × Fin L), q z * A_m z
        -- Step 1: Lower bound on μ_A
        have hμ_A_ge : (η - 1 / (L : ℝ)) * α m * weightMass P_X P_cond w m -
            max 0 (kernelShortfall ℓ P_X P_cond w α π m) ≤ μ_A := by
          set pL := (1 / (L : ℝ)) * ∑ v : Fin L, if gridVal L v ≤ η then (1 : ℝ) else 0
          have hpL_b := gridVal_cdf_bounds hL hη_pos (le_of_lt hη1)
          have hpL_nn : 0 ≤ pL := mul_nonneg (by positivity)
            (Finset.sum_nonneg fun v _ => by split_ifs <;> linarith)
          have hpL_le1 : pL ≤ 1 := le_trans hpL_b.2 (le_of_lt hη1)
          have hμ_A_eq : μ_A = (1 - pL) * kernelCov ℓ P_X P_cond w π m +
              pL * weightMass P_X P_cond w m - (1 - α m) * weightMass P_X P_cond w m := by
            -- Evaluate ∑_z q z * A_m z by integrating out v : Fin L, then u : U, then y : Y, then
            -- x : X
            have hstep1 : ∀ (x : X) (y : Y) (u : U),
                ∑ v : Fin L, q ((x, y), (u, v)) * A_m ((x, y), (u, v)) =
                  P_X x * P_cond x y * pU u * w m x y *
                    (((1 - pL) * (if y ∈ sublevelSet ℓ (κ x u) then (1 : ℝ) else 0) + pL) -
                      (1 - α m)) := by
              intro x y u
              unfold q calSampleDist A_m mixScore
              by_cases hy : y ∈ sublevelSet ℓ (κ x u)
              · simp only [ite_eq_left hy, hη_pos, ↓reduceIte, mul_one]
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                have hL0 : (L : ℝ) ≠ 0 := ne_of_gt hLpos
                field_simp
                ring
              · simp only [ite_eq_right hy, mul_zero, zero_add]
                have hsumv : ∑ v : Fin L, P_X x * P_cond x y * pU u * (1 / (L : ℝ)) *
                    (w m x y * ((if gridVal L v ≤ η then (1 : ℝ) else 0) - (1 - α m))) =
                    P_X x * P_cond x y * pU u * w m x y *
                      (((1 / (L : ℝ)) * ∑ v : Fin L, if gridVal L v ≤ η then (1 : ℝ) else 0) -
                        (1 / (L : ℝ)) * ∑ _ : Fin L, (1 - α m)) := by
                  rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
                    ← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun v _ => by ring
                rw [hsumv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                have hL0 : (L : ℝ) ≠ 0 := ne_of_gt hLpos
                have hLcancel : (1 / (L : ℝ)) * ((L : ℝ) * (1 - α m)) = 1 - α m := by field_simp
                rw [hLcancel]
            have htotal : μ_A = ∑ x : X, ∑ y : Y, ∑ u : U, ∑ v : Fin L,
                q ((x, y), (u, v)) * A_m ((x, y), (u, v)) := by
              unfold μ_A
              rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
              rw [Fintype.sum_prod_type]
            rw [htotal]
            simp_rw [hstep1]
            have hstep2 : ∀ x : X, ∑ y : Y, ∑ u : U,
                P_X x * P_cond x y * pU u * w m x y *
                  (((1 - pL) * (if y ∈ sublevelSet ℓ (κ x u) then (1 : ℝ) else 0) + pL) -
                    (1 - α m)) =
                P_X x * ((1 - pL) * ∑ k : Anchor A Y,
                  π x k * covWeight P_cond w m x (sublevelSet ℓ k) +
                  (pL - (1 - α m)) * ∑ y : Y, w m x y * P_cond x y) := fun x => by
              rw [Finset.sum_comm]
              have hinner_u : ∀ u : U, ∑ y : Y,
                  P_X x * P_cond x y * pU u * w m x y *
                    (((1 - pL) * (if y ∈ sublevelSet ℓ (κ x u) then (1 : ℝ) else 0) + pL) -
                      (1 - α m)) =
                  P_X x * (1 - pL) * (pU u * covWeight P_cond w m x (sublevelSet ℓ (κ x u))) +
                  P_X x * (pL - (1 - α m)) * (pU u * ∑ y : Y, w m x y * P_cond x y) := fun u => by
                have hsplit : ∀ y : Y,
                    P_X x * P_cond x y * pU u * w m x y *
                      (((1 - pL) * (if y ∈ sublevelSet ℓ (κ x u) then (1 : ℝ) else 0) + pL) -
                        (1 - α m)) =
                    (P_X x * (1 - pL) * pU u) *
                      (if y ∈ sublevelSet ℓ (κ x u) then w m x y * P_cond x y else 0) +
                    (P_X x * (pL - (1 - α m)) * pU u) * (w m x y * P_cond x y) := fun y => by
                  split_ifs <;> ring
                simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
                have hfilt : (Finset.univ.filter fun y : Y => y ∈ sublevelSet ℓ (κ x u)) =
                  sublevelSet ℓ (κ x u) := by
                  ext y; simp
                rw [hfilt]
                unfold covWeight
                ring
              simp_rw [hinner_u, Finset.sum_add_distrib, ← Finset.mul_sum]
              rw [← sum_inducedKernel κ pU x (fun k => covWeight P_cond w m x (sublevelSet ℓ k)),
                ← Finset.sum_mul, hpU.2, one_mul]
              ring
            simp_rw [hstep2, mul_add, Finset.sum_add_distrib]
            unfold kernelCov weightMass
            have hpart1 : ∑ x : X,
              P_X x * ((1 - pL) * ∑ k : Anchor A Y,
              π x k * covWeight P_cond w m x (sublevelSet ℓ k)) =
                (1 - pL) * ∑ x : X, P_X x * ∑ k : Anchor A Y,
                  π x k * covWeight P_cond w m x (sublevelSet ℓ k) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
            have hpart2 : ∑ x : X, P_X x * ((pL - (1 - α m)) * ∑ y : Y, w m x y * P_cond x y) =
                (pL - (1 - α m)) * ∑ x : X, P_X x * ∑ y : Y, w m x y * P_cond x y := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
            rw [hpart1, hpart2]
            ring
          rw [hμ_A_eq]
          have hshort : kernelShortfall ℓ P_X P_cond w α π m =
              (1 - α m) * weightMass P_X P_cond w m - kernelCov ℓ P_X P_cond w π m :=
            kernelShortfall_eq ℓ P_X P_cond w α π m
          have hident : (1 - pL) * kernelCov ℓ P_X P_cond w π m + pL * weightMass P_X P_cond w m -
              (1 - α m) * weightMass P_X P_cond w m =
              pL * α m * weightMass P_X P_cond w m -
                (1 - pL) * kernelShortfall ℓ P_X P_cond w α π m := by
            rw [hshort]; ring
          rw [hident]
          have h1 : (1 - pL) * kernelShortfall ℓ P_X P_cond w α π m ≤
              max 0 (kernelShortfall ℓ P_X P_cond w α π m) := by
            have hnn : 0 ≤ max 0 (kernelShortfall ℓ P_X P_cond w α π m) := le_max_left _ _
            have hle : kernelShortfall ℓ P_X P_cond w α π m ≤
              max 0 (kernelShortfall ℓ P_X P_cond w α π m) := le_max_right _ _
            nlinarith
          have h2 : (η - 1 / (L : ℝ)) * α m * weightMass P_X P_cond w m ≤
              pL * α m * weightMass P_X P_cond w m := by
            have hpos : 0 ≤ α m * weightMass P_X P_cond w m :=
              mul_nonneg (le_of_lt (hα m).1) (le_of_lt (hμ m))
            nlinarith [hpL_b.1]
          linarith
        -- Step 2: Variance bound Var(A_m) ≤ μ_m
        have hvar_A : ∑ z : (X × Y) × (U × Fin L),
          q z * (A_m z - μ_A) ^ 2 ≤ weightMass P_X P_cond w m := by
          refine le_trans (var_le_second_moment hq A_m) ?_
          have hsq_le : ∀ z : (X × Y) × (U × Fin L), (A_m z) ^ 2 ≤ w m z.1.1 z.1.2 := fun z => by
            dsimp only [A_m]
            have hw0 := (hw m z.1.1 z.1.2).1
            have hw1 := (hw m z.1.1 z.1.2).2
            have hα0 := (hα m).1
            have hα1 := (hα m).2
            have hind_sq :
              ((if mixScore ℓ κ (gridVal L) z.1.1 z.2.1 z.2.2 z.1.2 ≤ η then (1 : ℝ) else 0) -
              (1 - α m)) ^ 2 ≤ 1 := by
              split_ifs <;> nlinarith
            rw [mul_pow]
            nlinarith
          calc
            ∑ z : (X × Y) × (U × Fin L), q z * (A_m z) ^ 2
              ≤ ∑ z : (X × Y) × (U × Fin L), q z * w m z.1.1 z.1.2 :=
                Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hsq_le z) (hq.1 z)
            _ = weightMass P_X P_cond w m := by
                unfold q calSampleDist weightMass
                rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun y _ => ?_
                rw [Fintype.sum_prod_type]
                have hinner : ∀ u : U, ∑ _ : Fin L,
                  P_X x * P_cond x y * pU u * (1 / (L : ℝ)) * w m x y =
                    P_X x * P_cond x y * pU u * w m x y := fun u => by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  have hL0 : (L : ℝ) ≠ 0 := ne_of_gt hLpos
                  field_simp
                simp_rw [hinner]
                have hpull : ∑ u : U, P_X x * P_cond x y * pU u * w m x y =
                    (∑ u : U, pU u) * (P_X x * (w m x y * P_cond x y)) := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun u _ => by ring
                rw [hpull, hpU.2, one_mul]
        -- Step 3: Margin μ_A - (1 - α m)/n ≥ t * α m * μ m
        have hmargin : t * α m * weightMass P_X P_cond w m ≤ μ_A - (1 - α m) / (n : ℝ) := by
          have hc₀_m : (max 0 (kernelShortfall ℓ P_X P_cond w α π m) + (1 - α m) / (n : ℝ)) /
              (α m * weightMass P_X P_cond w m) ≤ c₀ - 1 / (L : ℝ) := by
            have := Finset.le_sup' (fun m' : Fin M =>
              (max 0 (kernelShortfall ℓ P_X P_cond w α π m') + (1 - α m') / (n : ℝ)) /
                (α m' * weightMass P_X P_cond w m')) (Finset.mem_univ m)
            linarith
          have hpos_m : 0 < α m * weightMass P_X P_cond w m := mul_pos (hα m).1 (hμ m)
          have hmul := (div_le_iff₀ hpos_m).mp hc₀_m
          have hη_sub : η - 1 / (L : ℝ) = (c₀ - 1 / (L : ℝ)) + t := by ring
          rw [hη_sub] at hμ_A_ge
          nlinarith
        -- Step 4: Apply Chebyshev with tm = t * α m * μ m > 0
        set tm : ℝ := t * α m * weightMass P_X P_cond w m
        have htm_pos : 0 < tm := mul_pos (mul_pos ht (hα m).1) (hμ m)
        have hcheb := iid_chebyshev_lower hq hn A_m htm_pos hvar_A
        have hdom : ∀ D_cal : Fin n → (X × Y) × (U × Fin L),
            (if η < calQuantileHi (fun i => w m (D_cal i).1.1 (D_cal i).1.2)
              (fun i =>
                mixScore ℓ κ (gridVal L) (D_cal i).1.1 (D_cal i).2.1 (D_cal i).2.2 (D_cal i).1.2)
                (α m)
            then (1 : ℝ) else 0) ≤
            (if (1 / (n : ℝ)) * ∑ i : Fin n, A_m (D_cal i) < μ_A - tm then (1 : ℝ) else 0) := by
          intro D_cal
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; apply h2
            have himp := calQuantileHi_gt_implies hn (fun i => (hw m (D_cal i).1.1 (D_cal i).1.2).1)
              (hα m).2 h1
            linarith
          · exact zero_le_one
          · exact le_rfl
        calc
          ∑ D_cal : Fin n → (X × Y) × (U × Fin L), prodDist n q D_cal *
              (if η < calQuantileHi (fun i => w m (D_cal i).1.1 (D_cal i).1.2)
                (fun i =>
                  mixScore ℓ κ (gridVal L) (D_cal i).1.1 (D_cal i).2.1 (D_cal i).2.2 (D_cal i).1.2)
                  (α m)
              then (1 : ℝ) else 0)
            ≤ ∑ D_cal : Fin n → (X × Y) × (U × Fin L), prodDist n q D_cal *
                (if (1 / (n : ℝ)) * ∑ i : Fin n, A_m (D_cal i) < μ_A - tm then (1 : ℝ) else 0) :=
              Finset.sum_le_sum fun D_cal _ =>
                mul_le_mul_of_nonneg_left (hdom D_cal) (prodDist_nonneg hq D_cal)
          _ ≤ weightMass P_X P_cond w m / ((n : ℝ) * tm ^ 2) := hcheb
          _ = (1 / ((n : ℝ) * t ^ 2)) * (1 / ((α m) ^ 2 * weightMass P_X P_cond w m)) := by
              dsimp only [tm]
              have hμ0 : weightMass P_X P_cond w m ≠ 0 := ne_of_gt (hμ m)
              have hα0 : α m ≠ 0 := ne_of_gt (hα m).1
              have ht0 : t ≠ 0 := ne_of_gt ht
              have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
              field_simp
      calc
        ∑ D_cal : Fin n →
          (X × Y) × (U × Fin L), prodDist n q D_cal * (if η < η_hi D_cal then (1 : ℝ) else 0)
          ≤ ∑ D_cal : Fin n → (X × Y) × (U × Fin L), prodDist n q D_cal *
              ∑ m : Fin M, if η < calQuantileHi (fun i => w m (D_cal i).1.1 (D_cal i).1.2)
                (fun i =>
                  mixScore ℓ κ (gridVal L) (D_cal i).1.1 (D_cal i).2.1 (D_cal i).2.2 (D_cal i).1.2)
                  (α m)
              then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun D_cal _ =>
              mul_le_mul_of_nonneg_left (hunion D_cal) (prodDist_nonneg hq D_cal)
        _ = ∑ m : Fin M, ∑ D_cal : Fin n → (X × Y) × (U × Fin L), prodDist n q D_cal *
              (if η < calQuantileHi (fun i => w m (D_cal i).1.1 (D_cal i).1.2)
                (fun i =>
                  mixScore ℓ κ (gridVal L) (D_cal i).1.1 (D_cal i).2.1 (D_cal i).2.2 (D_cal i).1.2)
                  (α m)
              then (1 : ℝ) else 0) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        _ ≤ ∑ m : Fin M, (1 / ((n : ℝ) * t ^ 2)) * (1 / ((α m) ^ 2 * weightMass P_X P_cond w m)) :=
            Finset.sum_le_sum fun m _ => hcoord m
        _ = C_cal / t ^ 2 := by
            rw [← Finset.mul_sum]
            dsimp only [C_cal]
            have ht0 : t ≠ 0 := ne_of_gt ht
            have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
            field_simp
  refine ⟨htail, ?_⟩
  have hc₀_nn : 0 ≤ c₀ := by
    have hterm0 : 0 ≤
      (max 0 (kernelShortfall ℓ P_X P_cond w α π ⟨0, hM⟩) + (1 - α ⟨0, hM⟩) / (n : ℝ)) /
        (α ⟨0, hM⟩ * weightMass P_X P_cond w ⟨0, hM⟩) := by
      have h1 : 0 ≤ max 0 (kernelShortfall ℓ P_X P_cond w α π ⟨0, hM⟩) := le_max_left _ _
      have h2 : 0 < 1 - α ⟨0, hM⟩ := by linarith [(hα ⟨0, hM⟩).2]
      have h3 : 0 < α ⟨0, hM⟩ := (hα ⟨0, hM⟩).1
      have h4 : 0 < weightMass P_X P_cond w ⟨0, hM⟩ := hμ ⟨0, hM⟩
      positivity
    have hsup0 : 0 ≤ Finset.univ.sup' hMne fun m : Fin M =>
        (max 0 (kernelShortfall ℓ P_X P_cond w α π m) + (1 - α m) / (n : ℝ)) /
          (α m * weightMass P_X P_cond w m) :=
      le_trans hterm0 (Finset.le_sup' (fun m : Fin M =>
        (max 0 (kernelShortfall ℓ P_X P_cond w α π m) + (1 - α m) / (n : ℝ)) /
          (α m * weightMass P_X P_cond w m)) (Finset.mem_univ (⟨0, hM⟩ : Fin M)))
    linarith [show (0 : ℝ) < 1 / (L : ℝ) by positivity]
  have hC_pos : 0 < C_cal := by
    have hterm0 : 0 <
      1 / ((α (⟨0, hM⟩ : Fin M)) ^ 2 * weightMass P_X P_cond w (⟨0, hM⟩ : Fin M)) := by
      have h1 := (hα (⟨0, hM⟩ : Fin M)).1; have h2 := hμ (⟨0, hM⟩ : Fin M); positivity
    have hle : 1 / ((α (⟨0, hM⟩ : Fin M)) ^ 2 * weightMass P_X P_cond w (⟨0, hM⟩ : Fin M)) ≤
        ∑ m : Fin M, 1 / ((α m) ^ 2 * weightMass P_X P_cond w m) :=
      Finset.single_le_sum
        (f := fun m : Fin M => 1 / ((α m) ^ 2 * weightMass P_X P_cond w m))
        (fun m _ => by have h1 := (hα m).1; have h2 := hμ m; positivity)
        (Finset.mem_univ (⟨0, hM⟩ : Fin M))
    exact mul_pos (by positivity) (lt_of_lt_of_le hterm0 hle)
  exact dyadic_expect_le (isProbDist_prodDist n hq)
    (fun D_cal => mixEtaHi_bounds fun i => mixScore_bounds ℓ κ hV _ _ _ _)
    hc₀_nn hC_pos htail

/-! ### Lemma 6C: Sharp Factor-1 TV Perturbation & Perturbed-to-True Transfer -/

/-- Total variation distance `‖p - q‖_TV = (1/2) ∑_y |p(y) - q(y)|`. -/
noncomputable def tvDist {Y : Type*} [Fintype Y] (p q : Y → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ y : Y, |p y - q y|

/-- Mean total variation estimation error `ε_est = E_X[‖f_hat_X - P(· | X)‖_TV]`. -/
noncomputable def meanTVErr {X Y : Type*} [Fintype X] [Fintype Y]
    (P_X : X → ℝ) (f_hat P_cond : X → Y → ℝ) : ℝ :=
  ∑ x : X, P_X x * tvDist (f_hat x) (P_cond x)

lemma tvDist_nonneg {Y : Type*} [Fintype Y] (p q : Y → ℝ) : 0 ≤ tvDist p q :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

lemma meanTVErr_nonneg {X Y : Type*} [Fintype X] [Fintype Y]
    {P_X : X → ℝ} (hPX : IsProbDist P_X) (f_hat P_cond : X → Y → ℝ) :
    0 ≤ meanTVErr P_X f_hat P_cond :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hPX.1 x) (tvDist_nonneg _ _)

/-- Factor-1 TV bound: for any `φ : Y → [0, 1]` and probability laws `p, q`,
`|∑_y φ(y) (p(y) - q(y))| ≤ ‖p - q‖_TV`. -/
lemma abs_sum_mul_sub_le_tv {Y : Type*} [Fintype Y]
    {p q φ : Y → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hφ : ∀ y, 0 ≤ φ y ∧ φ y ≤ 1) :
    |∑ y : Y, φ y * (p y - q y)| ≤ tvDist p q := by
  have hshift : ∑ y : Y, φ y * (p y - q y) = ∑ y : Y, (φ y - 1 / 2) * (p y - q y) := by
    have h0 : ∑ y : Y, (1 / 2 : ℝ) * (p y - q y) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hp.2, hq.2, sub_self, mul_zero]
    have hsub : ∑ y : Y, (φ y - 1 / 2) * (p y - q y) =
        (∑ y : Y, φ y * (p y - q y)) - ∑ y : Y, (1 / 2 : ℝ) * (p y - q y) := by
      simp_rw [sub_mul]
      simp [Finset.sum_sub_distrib]
    linarith
  rw [hshift]
  calc
    |∑ y : Y, (φ y - 1 / 2) * (p y - q y)|
      ≤ ∑ y : Y, |(φ y - 1 / 2) * (p y - q y)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y : Y, |φ y - 1 / 2| * |p y - q y| := Finset.sum_congr rfl fun y _ => abs_mul _ _
    _ ≤ ∑ y : Y, (1 / 2 : ℝ) * |p y - q y| := by
        refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [abs_le]
        exact ⟨by linarith [(hφ y).1], by linarith [(hφ y).2]⟩
    _ = tvDist p q := by rw [← Finset.mul_sum]; rfl

open Classical in
/-- **Lemma 6C: Sharp Factor-1 TV Perturbation & Perturbed-to-True Transfer.**
For EVERY anchor kernel `π` and EVERY `m : Fin M`:
1. `|μ_hat_m - μ_m| ≤ ε_est`,
2. `|g_hat_m(π) - g_m(π)| ≤ ε_est`,
3. `|R_hat(π) - R(π)| ≤ L_r * ε_est`,
4. `OPT_hat ≤ OPT_rand + L_r * ε_est + M_min * min 1 (max_m ε_est / (α_m * μ_hat_m))`. -/
theorem tv_perturbation_transfer {X Y A : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    [Fintype A] [Nonempty A] {M : ℕ} (hM : 0 < M)
    (ℓ : A → Y → ℝ) (hℓ : ∀ a y, 0 ≤ ℓ a y) (mode : RiskMode X)
    {P_X : X → ℝ} (hPX : IsProbDist P_X)
    {P_cond f_hat : X → Y → ℝ}
    (hPcond : ∀ x, IsProbDist (P_cond x)) (hfhat : ∀ x, IsProbDist (f_hat x))
    {w : Fin M → X → Y → ℝ} (hw : ∀ m x y, 0 ≤ w m x y ∧ w m x y ≤ 1)
    {α : Fin M → ℝ} (hα : ∀ m, 0 < α m ∧ α m < 1)
    (hμhat : ∀ m : Fin M, 0 < weightMass P_X f_hat w m) :
    let ε := meanTVErr P_X f_hat P_cond
    let hMne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
    (∀ m : Fin M, |weightMass P_X f_hat w m - weightMass P_X P_cond w m| ≤ ε) ∧
    (∀ π : X → Anchor A Y → ℝ, IsAnchorKernel π →
      (∀ m : Fin M,
        |kernelShortfall ℓ P_X f_hat w α π m - kernelShortfall ℓ P_X P_cond w α π m| ≤ ε) ∧
      |kernelRisk ℓ mode P_X f_hat π - kernelRisk ℓ mode P_X P_cond π| ≤ riskLip ℓ mode * ε) ∧
    (optRand ℓ mode P_X f_hat w α ≤
      optRand ℓ mode P_X P_cond w α + riskLip ℓ mode * ε +
        Mmin ℓ *
          min 1 (Finset.univ.sup' hMne fun m : Fin M => ε / (α m * weightMass P_X f_hat w m))) := by
  dsimp only
  set ε := meanTVErr P_X f_hat P_cond
  have hMne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  have hμ_bound : ∀ m : Fin M, |weightMass P_X f_hat w m - weightMass P_X P_cond w m| ≤ ε := by
    intro m
    have hdiff : weightMass P_X f_hat w m - weightMass P_X P_cond w m =
        ∑ x : X, P_X x * ∑ y : Y, w m x y * (f_hat x y - P_cond x y) := by
      unfold weightMass
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hdiff]
    calc
      |∑ x : X, P_X x * ∑ y : Y, w m x y * (f_hat x y - P_cond x y)|
        ≤ ∑ x : X, |P_X x * ∑ y : Y, w m x y * (f_hat x y - P_cond x y)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x : X, P_X x * |∑ y : Y, w m x y * (f_hat x y - P_cond x y)| := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [abs_mul, abs_of_nonneg (hPX.1 x)]
      _ ≤ ∑ x : X, P_X x * tvDist (f_hat x) (P_cond x) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
            (abs_sum_mul_sub_le_tv (hfhat x) (hPcond x) (fun y => hw m x y)) (hPX.1 x)
  have hker_bound : ∀ π : X → Anchor A Y → ℝ, IsAnchorKernel π →
      (∀ m : Fin M,
        |kernelShortfall ℓ P_X f_hat w α π m - kernelShortfall ℓ P_X P_cond w α π m| ≤ ε) ∧
      |kernelRisk ℓ mode P_X f_hat π - kernelRisk ℓ mode P_X P_cond π| ≤ riskLip ℓ mode * ε := by
    intro π hπ
    constructor
    · intro m
      -- Pointwise shift trick: ψ(y) = w m x y * ((1 - α m) - 1_{y ∈ S_k}) + α m ∈ [0, 1]
      have hpt : ∀ (x : X) (k : Anchor A Y),
          |(targetRHS f_hat w α m x - covWeight f_hat w m x (sublevelSet ℓ k)) -
            (targetRHS P_cond w α m x - covWeight P_cond w m x (sublevelSet ℓ k))| ≤
            tvDist (f_hat x) (P_cond x) := by
        intro x k
        let ψ : Y → ℝ :=
          fun y => w m x y * ((1 - α m) - (if y ∈ sublevelSet ℓ k then (1 : ℝ) else 0)) + α m
        have hψ : ∀ y : Y, 0 ≤ ψ y ∧ ψ y ≤ 1 := fun y => by
          dsimp only [ψ]
          have hw0 := (hw m x y).1; have hw1 := (hw m x y).2
          have hα0 := (hα m).1; have hα1 := (hα m).2
          split_ifs <;> constructor <;> nlinarith
        have heq : (targetRHS f_hat w α m x - covWeight f_hat w m x (sublevelSet ℓ k)) -
            (targetRHS P_cond w α m x - covWeight P_cond w m x (sublevelSet ℓ k)) =
            ∑ y : Y, ψ y * (f_hat x y - P_cond x y) := by
          unfold targetRHS covWeight
          have hcov_f : ∑ y ∈ sublevelSet ℓ k, w m x y * f_hat x y =
              ∑ y : Y, w m x y * (if y ∈ sublevelSet ℓ k then (1 : ℝ) else 0) * f_hat x y := by
            have : ∀ y : Y, w m x y * (if y ∈ sublevelSet ℓ k then (1 : ℝ) else 0) * f_hat x y =
                if y ∈ sublevelSet ℓ k then w m x y * f_hat x y else 0 :=
                  fun y => by split_ifs <;> ring
            simp_rw [this, ← Finset.sum_filter]
            congr 1; ext y; simp
          have hcov_p : ∑ y ∈ sublevelSet ℓ k, w m x y * P_cond x y =
              ∑ y : Y, w m x y * (if y ∈ sublevelSet ℓ k then (1 : ℝ) else 0) * P_cond x y := by
            have : ∀ y : Y, w m x y * (if y ∈ sublevelSet ℓ k then (1 : ℝ) else 0) * P_cond x y =
                if y ∈ sublevelSet ℓ k then w m x y * P_cond x y else 0 :=
                  fun y => by split_ifs <;> ring
            simp_rw [this, ← Finset.sum_filter]
            congr 1; ext y; simp
          have hα0sum : ∑ y : Y, α m * (f_hat x y - P_cond x y) = 0 := by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib, (hfhat x).2, (hPcond x).2, sub_self,
              mul_zero]
          rw [hcov_f, hcov_p, Finset.mul_sum, Finset.mul_sum]
          have hcomb : ∑ y : Y, ψ y * (f_hat x y - P_cond x y) =
              (∑ y : Y,
                ((1 - α m) * (w m x y * f_hat x y) -
                w m x y * (if y ∈ sublevelSet ℓ k then (1 : ℝ) else 0) * f_hat x y) -
               ∑ y : Y,
                 ((1 - α m) * (w m x y * P_cond x y) -
                 w m x y * (if y ∈ sublevelSet ℓ k then (1 : ℝ) else 0) * P_cond x y)) +
              ∑ y : Y, α m * (f_hat x y - P_cond x y) := by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun y _ => by dsimp only [ψ]; ring
          rw [hcomb, hα0sum, add_zero, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        rw [heq]
        exact abs_sum_mul_sub_le_tv (hfhat x) (hPcond x) hψ
      have hdiff : kernelShortfall ℓ P_X f_hat w α π m - kernelShortfall ℓ P_X P_cond w α π m =
          ∑ x : X, P_X x * ∑ k : Anchor A Y, π x k *
            ((targetRHS f_hat w α m x - covWeight f_hat w m x (sublevelSet ℓ k)) -
             (targetRHS P_cond w α m x - covWeight P_cond w m x (sublevelSet ℓ k))) := by
        unfold kernelShortfall
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← mul_sub]
        congr 1
        have h1 : ∀ a b : ℝ, a - ∑ k : Anchor A Y, π x k * covWeight f_hat w m x (sublevelSet ℓ k) =
            ∑ k : Anchor A Y, π x k * (a - covWeight f_hat w m x (sublevelSet ℓ k)) := fun a _ => by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hπ x).2, one_mul]
        have h2 : targetRHS P_cond w α m x - ∑ k : Anchor A Y,
          π x k * covWeight P_cond w m x (sublevelSet ℓ k) =
            ∑ k : Anchor A Y,
              π x k * (targetRHS P_cond w α m x - covWeight P_cond w m x (sublevelSet ℓ k)) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hπ x).2, one_mul]
        rw [h1 (targetRHS f_hat w α m x) 0, h2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hdiff]
      calc
        |∑ x : X, P_X x * ∑ k : Anchor A Y, π x k *
            ((targetRHS f_hat w α m x - covWeight f_hat w m x (sublevelSet ℓ k)) -
             (targetRHS P_cond w α m x - covWeight P_cond w m x (sublevelSet ℓ k)))|
          ≤ ∑ x : X, P_X x * ∑ k : Anchor A Y, π x k *
              |(targetRHS f_hat w α m x - covWeight f_hat w m x (sublevelSet ℓ k)) -
               (targetRHS P_cond w α m x - covWeight P_cond w m x (sublevelSet ℓ k))| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun x _ => ?_)
            rw [abs_mul, abs_of_nonneg (hPX.1 x)]
            refine mul_le_mul_of_nonneg_left ?_ (hPX.1 x)
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
            rw [abs_mul, abs_of_nonneg ((hπ x).1 k)]
        _ ≤ ∑ x : X, P_X x * ∑ k : Anchor A Y, π x k * tvDist (f_hat x) (P_cond x) := by
            refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hPX.1 x)
            exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hpt x k) ((hπ x).1 k)
        _ = ε := by
            have h1 : ∀ x : X, ∑ k : Anchor A Y, π x k * tvDist (f_hat x) (P_cond x) =
                tvDist (f_hat x) (P_cond x) := fun x => by
              rw [← Finset.sum_mul, (hπ x).2, one_mul]
            simp_rw [h1]; rfl
    · -- Risk perturbation |R_hat(π) - R(π)| ≤ riskLip * ε
      have hpt : ∀ (x : X) (k : Anchor A Y),
          |anchorRisk ℓ mode (f_hat x) x k - anchorRisk ℓ mode (P_cond x) x k| ≤
            riskLip ℓ mode * tvDist (f_hat x) (P_cond x) := by
        intro x k
        cases mode with
        | fixedGroup α_eff hαeff =>
          simp [anchorRisk, riskAlpha, riskLip]
        | localCov =>
          unfold anchorRisk riskLip
          have h1 := riskAlpha_bounds RiskMode.localCov (hfhat x) x (sublevelSet ℓ k)
          have h2 := riskAlpha_bounds RiskMode.localCov (hPcond x) x (sublevelSet ℓ k)
          have hlip :=
            robustLoss_lipschitz_alpha ℓ hℓ (sublevelSet ℓ k) (sublevelSet_nonempty ℓ k) k.1 h1 h2
          have hαdiff : |riskAlpha RiskMode.localCov (f_hat x) x (sublevelSet ℓ k) -
              riskAlpha RiskMode.localCov (P_cond x) x (sublevelSet ℓ k)| ≤
                tvDist (f_hat x) (P_cond x) := by
            simp only [riskAlpha]
            have hsub : (1 - ∑ y ∈ sublevelSet ℓ k, f_hat x y) -
              (1 - ∑ y ∈ sublevelSet ℓ k, P_cond x y) =
                -(∑ y : Y,
                  (if y ∈ sublevelSet ℓ k then (1 : ℝ) else 0) * (f_hat x y - P_cond x y)) := by
              have hs1 : ∑ y ∈ sublevelSet ℓ k, f_hat x y =
                  ∑ y : Y, (if y ∈ sublevelSet ℓ k then (1 : ℝ) else 0) * f_hat x y := by
                have : ∀ y : Y, (if y ∈ sublevelSet ℓ k then (1 : ℝ) else 0) * f_hat x y =
                    if y ∈ sublevelSet ℓ k then f_hat x y else 0 := fun y => by split_ifs <;> ring
                simp_rw [this, ← Finset.sum_filter]; congr 1; ext y; simp
              have hs2 : ∑ y ∈ sublevelSet ℓ k, P_cond x y =
                  ∑ y : Y, (if y ∈ sublevelSet ℓ k then (1 : ℝ) else 0) * P_cond x y := by
                have : ∀ y : Y, (if y ∈ sublevelSet ℓ k then (1 : ℝ) else 0) * P_cond x y =
                    if y ∈ sublevelSet ℓ k then P_cond x y else 0 := fun y => by split_ifs <;> ring
                simp_rw [this, ← Finset.sum_filter]; congr 1; ext y; simp
              rw [hs1, hs2]
              simp_rw [mul_sub, Finset.sum_sub_distrib]
              ring
            rw [hsub, abs_neg]
            exact abs_sum_mul_sub_le_tv (hfhat x) (hPcond x) (fun y => by split_ifs <;> norm_num)
          exact le_trans hlip (mul_le_mul_of_nonneg_left hαdiff (Mmax_nonneg ℓ hℓ))
      have hdiff : kernelRisk ℓ mode P_X f_hat π - kernelRisk ℓ mode P_X P_cond π =
          ∑ x : X, P_X x * ∑ k : Anchor A Y, π x k *
            (anchorRisk ℓ mode (f_hat x) x k - anchorRisk ℓ mode (P_cond x) x k) := by
        unfold kernelRisk
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hdiff]
      calc
        |∑ x : X, P_X x * ∑ k : Anchor A Y, π x k *
            (anchorRisk ℓ mode (f_hat x) x k - anchorRisk ℓ mode (P_cond x) x k)|
          ≤ ∑ x : X, P_X x * ∑ k : Anchor A Y, π x k *
              |anchorRisk ℓ mode (f_hat x) x k - anchorRisk ℓ mode (P_cond x) x k| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun x _ => ?_)
            rw [abs_mul, abs_of_nonneg (hPX.1 x)]
            refine mul_le_mul_of_nonneg_left ?_ (hPX.1 x)
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
            rw [abs_mul, abs_of_nonneg ((hπ x).1 k)]
        _ ≤ ∑ x : X, P_X x * ∑ k : Anchor A Y,
          π x k * (riskLip ℓ mode * tvDist (f_hat x) (P_cond x)) := by
            refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hPX.1 x)
            exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hpt x k) ((hπ x).1 k)
        _ = riskLip ℓ mode * ε := by
            have h1 : ∀ x : X, ∑ k : Anchor A Y,
              π x k * (riskLip ℓ mode * tvDist (f_hat x) (P_cond x)) =
                riskLip ℓ mode * tvDist (f_hat x) (P_cond x) := fun x => by
              rw [← Finset.sum_mul, (hπ x).2, one_mul]
            simp_rw [h1]
            unfold ε meanTVErr
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
  refine ⟨hμ_bound, hker_bound, ?_⟩
  -- Part 4: OPT_hat ≤ OPT_rand + L_r * ε + M_min * λ
  set lam : ℝ := min 1 (Finset.univ.sup' hMne fun m : Fin M => ε / (α m * weightMass P_X f_hat w m))
  have hε0 : 0 ≤ ε := meanTVErr_nonneg hPX f_hat P_cond
  have hlam0 : 0 ≤ lam := by
    refine le_min zero_le_one ?_
    have h0 : 0 ≤ ε / (α (⟨0, hM⟩ : Fin M) * weightMass P_X f_hat w (⟨0, hM⟩ : Fin M)) :=
      div_nonneg hε0 (mul_nonneg (le_of_lt (hα _).1) (le_of_lt (hμhat _)))
    exact le_trans h0 (Finset.le_sup' (fun m : Fin M => ε / (α m * weightMass P_X f_hat w m))
      (Finset.mem_univ (⟨0, hM⟩ : Fin M)))
  have hlam1 : lam ≤ 1 := min_le_left _ _
  have hα0 : ∀ m, 0 ≤ α m := fun m => le_of_lt (hα m).1
  have hw0 : ∀ m x y, 0 ≤ w m x y := fun m x y => (hw m x y).1
  obtain ⟨hne, _⟩ := optRand_nonempty_bddBelow ℓ hℓ mode hPX hPcond hw0 hα0
  obtain ⟨_, hbdd_hat⟩ := optRand_nonempty_bddBelow ℓ hℓ mode hPX hfhat hw0 hα0
  have hle_all :
    ∀ v ∈ {v | ∃ π, IsFeasibleKernel ℓ P_X P_cond w α π ∧ kernelRisk ℓ mode P_X P_cond π = v},
      optRand ℓ mode P_X f_hat w α - riskLip ℓ mode * ε - Mmin ℓ * lam ≤ v := by
    rintro _ ⟨π, ⟨hπ, hfeas⟩, rfl⟩
    let π_lam : X → Anchor A Y → ℝ := fun x k => (1 - lam) * π x k + lam * fullSetKernel ℓ x k
    have hπ_lam : IsAnchorKernel π_lam := fun x => by
      refine ⟨fun k => by nlinarith [(hπ x).1 k, (isAnchorKernel_fullSet ℓ x).1 k], ?_⟩
      dsimp only [π_lam]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        (hπ x).2, (isAnchorKernel_fullSet ℓ x).2]
      ring
    have hfeas_hat : IsFeasibleKernel ℓ P_X f_hat w α π_lam := by
      refine ⟨hπ_lam, fun m => ?_⟩
      have hshort_lam : kernelShortfall ℓ P_X f_hat w α π_lam m =
          (1 - lam) * kernelShortfall ℓ P_X f_hat w α π m - lam * α m * weightMass P_X f_hat w m :=
            by
        rw [kernelShortfall_eq, kernelShortfall_eq]
        have hcov : kernelCov ℓ P_X f_hat w π_lam m =
            (1 - lam) * kernelCov ℓ P_X f_hat w π m + lam * weightMass P_X f_hat w m := by
          unfold kernelCov π_lam fullSetKernel
          simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
            mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
          · rw [weightMass_eq_sum_covWeight, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [sum_dirac_mul, sublevelSet_anchorUniv]; ring
        rw [hcov]; ring
      rw [hshort_lam]
      by_cases hlam_eq1 : lam = 1
      · rw [hlam_eq1, sub_self, zero_mul, zero_sub, one_mul]
        have hpos := mul_pos (hα m).1 (hμhat m)
        linarith
      · have hlam_lt1 : lam < 1 := lt_of_le_of_ne hlam1 hlam_eq1
        have hlam_eq_sup : lam = Finset.univ.sup' hMne fun m' : Fin M =>
          ε / (α m' * weightMass P_X f_hat w m') := by
          set supv := Finset.univ.sup' hMne fun m' : Fin M => ε / (α m' * weightMass P_X f_hat w m')
          by_cases h1 : 1 ≤ supv
          · exfalso; apply hlam_eq1; exact min_eq_left h1
          · exact min_eq_right (le_of_lt (not_le.mp h1))
        have hε_le : ε ≤ lam * (α m * weightMass P_X f_hat w m) := by
          have h1 : ε / (α m * weightMass P_X f_hat w m) ≤ lam := by
            rw [hlam_eq_sup]
            exact Finset.le_sup' (fun m' : Fin M =>
              ε / (α m' * weightMass P_X f_hat w m')) (Finset.mem_univ m)
          exact (div_le_iff₀ (mul_pos (hα m).1 (hμhat m))).mp h1
        have hghat_le : kernelShortfall ℓ P_X f_hat w α π m ≤ ε := by
          have hdiff := (abs_sub_le_iff.mp ((hker_bound π hπ).1 m)).1
          linarith [hfeas m]
        nlinarith
    have hrisk_lam : kernelRisk ℓ mode P_X f_hat π_lam =
        (1 - lam) * kernelRisk ℓ mode P_X f_hat π + lam * Mmin ℓ := by
      unfold kernelRisk π_lam
      simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
        mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      · rw [← kernelRisk_fullSet ℓ mode hPX hfhat]
        unfold kernelRisk
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
    have hopt_le : optRand ℓ mode P_X f_hat w α ≤ kernelRisk ℓ mode P_X f_hat π_lam :=
      csInf_le hbdd_hat ⟨π_lam, hfeas_hat, rfl⟩
    have hRhat_le : kernelRisk ℓ mode P_X f_hat π ≤
      kernelRisk ℓ mode P_X P_cond π + riskLip ℓ mode * ε := by
      linarith [(abs_sub_le_iff.mp (hker_bound π hπ).2).1]
    have hRhat_nn : 0 ≤ kernelRisk ℓ mode P_X f_hat π := kernelRisk_nonneg ℓ hℓ mode hPX hfhat hπ
    linarith [mul_le_mul_of_nonneg_left hRhat_nn hlam0]
  have hinf := le_csInf hne hle_all
  change optRand ℓ mode P_X f_hat w α - riskLip ℓ mode * ε - Mmin ℓ * lam ≤
    optRand ℓ mode P_X P_cond w α at hinf
  linarith

/-! ### Lemma 6A: Data-Driven Pilot Slater-Box Concentration -/

/-- Empirical pilot weight mass `tilde_μ_m = (1/m₀) ∑_i c_hat_m(X_i, Y)`. -/
noncomputable def pilotMu {X Y : Type*} [Fintype Y] {M m₀ : ℕ}
    (f_hat : X → Y → ℝ) (w : Fin M → X → Y → ℝ) (X_pil : Fin m₀ → X) (m : Fin M) : ℝ :=
  (1 / (m₀ : ℝ)) * ∑ i : Fin m₀, covWeight f_hat w m (X_pil i) Finset.univ

/-- Data-driven pilot box radius `B_hat_m = 2 M_min / (α_m * max(tilde_μ_m, 1/m₀))`. -/
noncomputable def pilotBoxRadius {X Y A : Type*} [Fintype Y] [Nonempty Y] [Fintype A] [Nonempty A]
    {M m₀ : ℕ} (ℓ : A → Y → ℝ) (f_hat : X → Y → ℝ) (w : Fin M → X → Y → ℝ)
    (α : Fin M → ℝ) (X_pil : Fin m₀ → X) (m : Fin M) : ℝ :=
  2 * Mmin ℓ / (α m * max (pilotMu f_hat w X_pil m) (1 / (m₀ : ℝ)))

/-- Good two-sided pilot concentration event: `(1/2) μ_hat_m ≤ tilde_μ_m ≤ 2 μ_hat_m` for all `m`.
-/
def pilotGood {X Y : Type*} [Fintype X] [Fintype Y] {M m₀ : ℕ}
    (P_X : X → ℝ) (f_hat : X → Y → ℝ) (w : Fin M → X → Y → ℝ) (X_pil : Fin m₀ → X) : Prop :=
  ∀ m : Fin M,
    (1 / 2 : ℝ) * weightMass P_X f_hat w m ≤ pilotMu f_hat w X_pil m ∧
    pilotMu f_hat w X_pil m ≤ 2 * weightMass P_X f_hat w m

open Classical in
/-- **Lemma 6A: Pilot Slater-Box Two-Sided Concentration.** -/
theorem pilot_box_concentration {X Y A : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    [Fintype A] [Nonempty A] {M m₀ : ℕ} (hm₀ : 0 < m₀)
    (ℓ : A → Y → ℝ) (hℓ : ∀ a y, 0 ≤ ℓ a y)
    {P_X : X → ℝ} (hPX : IsProbDist P_X)
    {f_hat : X → Y → ℝ} (hfhat : ∀ x, IsProbDist (f_hat x))
    {w : Fin M → X → Y → ℝ} (hw : ∀ m x y, 0 ≤ w m x y ∧ w m x y ≤ 1)
    {α : Fin M → ℝ} (hα : ∀ m, 0 < α m)
    (hμhat : ∀ m : Fin M, 0 < weightMass P_X f_hat w m) :
    (∑ X_pil : Fin m₀ → X, prodDist m₀ P_X X_pil *
        (if ¬ pilotGood P_X f_hat w X_pil then (1 : ℝ) else 0) ≤
      (4 / (m₀ : ℝ)) * ∑ m : Fin M, 1 / weightMass P_X f_hat w m) ∧
    (∀ X_pil : Fin m₀ → X, pilotGood P_X f_hat w X_pil →
      (∀ m : Fin M, 2 / (m₀ : ℝ) ≤ weightMass P_X f_hat w m) →
      ∀ m : Fin M,
        Mmin ℓ / (α m * weightMass P_X f_hat w m) ≤ pilotBoxRadius ℓ f_hat w α X_pil m ∧
        pilotBoxRadius ℓ f_hat w α X_pil m ≤ 4 * Mmin ℓ / (α m * weightMass P_X f_hat w m)) := by
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm₀
  constructor
  · have hunion : ∀ X_pil : Fin m₀ → X,
        (if ¬ pilotGood P_X f_hat w X_pil then (1 : ℝ) else 0) ≤
          ∑ m : Fin M, if (1 / 2 : ℝ) * weightMass P_X f_hat w m <
            |pilotMu f_hat w X_pil m - weightMass P_X f_hat w m| then (1 : ℝ) else 0 := by
      intro X_pil
      by_cases hgood : pilotGood P_X f_hat w X_pil
      · rw [ite_eq_right (not_not.mpr hgood)]
        exact Finset.sum_nonneg fun m _ => by split_ifs <;> linarith
      · rw [ite_eq_left hgood]
        have hex : ∃ m : Fin M, (1 / 2 : ℝ) * weightMass P_X f_hat w m <
            |pilotMu f_hat w X_pil m - weightMass P_X f_hat w m| := by
          by_contra hall
          push Not at hall
          apply hgood
          intro m
          have hm := abs_sub_le_iff.mp (hall m)
          exact ⟨by linarith, by linarith [hμhat m]⟩
        obtain ⟨m₀_bad, hm₀_bad⟩ := hex
        calc
          (1 : ℝ) = if (1 / 2 : ℝ) * weightMass P_X f_hat w m₀_bad <
              |pilotMu f_hat w X_pil m₀_bad - weightMass P_X f_hat w m₀_bad| then (1 : ℝ) else 0 :=
            (ite_eq_left hm₀_bad).symm
          _ ≤ ∑ m : Fin M, if (1 / 2 : ℝ) * weightMass P_X f_hat w m <
              |pilotMu f_hat w X_pil m - weightMass P_X f_hat w m| then (1 : ℝ) else 0 :=
            Finset.single_le_sum
              (f := fun m : Fin M => if (1 / 2 : ℝ) * weightMass P_X f_hat w m <
                |pilotMu f_hat w X_pil m - weightMass P_X f_hat w m| then (1 : ℝ) else 0)
              (fun m _ => by split_ifs <;> linarith) (Finset.mem_univ m₀_bad)
    have hcoord : ∀ m : Fin M,
        ∑ X_pil : Fin m₀ → X, prodDist m₀ P_X X_pil *
          (if (1 / 2 : ℝ) * weightMass P_X f_hat w m <
            |pilotMu f_hat w X_pil m - weightMass P_X f_hat w m| then (1 : ℝ) else 0) ≤
        (4 / (m₀ : ℝ)) * (1 / weightMass P_X f_hat w m) := by
      intro m
      let f : X → ℝ := fun x => covWeight f_hat w m x Finset.univ
      have hf_b : ∀ x : X, 0 ≤ f x ∧ f x ≤ 1 := fun x => by
        unfold f covWeight
        constructor
        · exact Finset.sum_nonneg fun y _ => mul_nonneg (hw m x y).1 ((hfhat x).1 y)
        · calc
            ∑ y : Y, w m x y * f_hat x y ≤ ∑ y : Y, 1 * f_hat x y :=
              Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hw m x y).2 ((hfhat x).1 y)
            _ = 1 := by simp [(hfhat x).2]
      have hvar : ∑ x : X,
        P_X x * (f x - ∑ x' : X, P_X x' * f x') ^ 2 ≤ weightMass P_X f_hat w m := by
        refine le_trans (var_le_second_moment hPX f) ?_
        rw [weightMass_eq_sum_covWeight]
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hPX.1 x)
        have := hf_b x; nlinarith
      have ht : 0 < (1 / 2 : ℝ) * weightMass P_X f_hat w m := by linarith [hμhat m]
      have hcheb := iid_chebyshev_abs hPX hm₀ f ht hvar
      have hmean_eq : ∑ x : X, P_X x * f x = weightMass P_X f_hat w m := rfl
      rw [hmean_eq] at hcheb
      calc
        ∑ X_pil : Fin m₀ → X, prodDist m₀ P_X X_pil *
            (if (1 / 2 : ℝ) * weightMass P_X f_hat w m <
              |pilotMu f_hat w X_pil m - weightMass P_X f_hat w m| then (1 : ℝ) else 0)
          ≤ weightMass P_X f_hat w m / ((m₀ : ℝ) * ((1 / 2 : ℝ) * weightMass P_X f_hat w m) ^ 2) :=
            hcheb
        _ = (4 / (m₀ : ℝ)) * (1 / weightMass P_X f_hat w m) := by
            have hμ0 : weightMass P_X f_hat w m ≠ 0 := ne_of_gt (hμhat m)
            have hm0 : (m₀ : ℝ) ≠ 0 := ne_of_gt hm₀_pos
            field_simp; ring
    calc
      ∑ X_pil : Fin m₀ → X, prodDist m₀ P_X X_pil *
          (if ¬ pilotGood P_X f_hat w X_pil then (1 : ℝ) else 0)
        ≤ ∑ X_pil : Fin m₀ → X, prodDist m₀ P_X X_pil *
            ∑ m : Fin M, if (1 / 2 : ℝ) * weightMass P_X f_hat w m <
              |pilotMu f_hat w X_pil m - weightMass P_X f_hat w m| then (1 : ℝ) else 0 :=
          Finset.sum_le_sum fun X_pil _ =>
            mul_le_mul_of_nonneg_left (hunion X_pil) (prodDist_nonneg hPX X_pil)
      _ = ∑ m : Fin M, ∑ X_pil : Fin m₀ → X, prodDist m₀ P_X X_pil *
            (if (1 / 2 : ℝ) * weightMass P_X f_hat w m <
              |pilotMu f_hat w X_pil m - weightMass P_X f_hat w m| then (1 : ℝ) else 0) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      _ ≤ ∑ m : Fin M, (4 / (m₀ : ℝ)) * (1 / weightMass P_X f_hat w m) :=
          Finset.sum_le_sum fun m _ => hcoord m
      _ = (4 / (m₀ : ℝ)) * ∑ m : Fin M, 1 / weightMass P_X f_hat w m := (Finset.mul_sum _ _ _).symm
  · intro X_pil hgood hm₀_big m
    have h1 := (hgood m).1
    have h2 := (hgood m).2
    have hlow : 1 / (m₀ : ℝ) ≤ pilotMu f_hat w X_pil m := by
      have : 1 / (m₀ : ℝ) = (1 / 2 : ℝ) * (2 / (m₀ : ℝ)) := by ring
      linarith [hm₀_big m]
    have hmax_eq : max (pilotMu f_hat w X_pil m) (1 / (m₀ : ℝ)) = pilotMu f_hat w X_pil m :=
      max_eq_left hlow
    unfold pilotBoxRadius
    rw [hmax_eq]
    have hMmin0 : 0 ≤ Mmin ℓ := Mmin_nonneg ℓ hℓ
    have hα_pos := hα m
    have hμ_pos := hμhat m
    have htil_pos : 0 < pilotMu f_hat w X_pil m := by linarith
    have hMa : 0 ≤ Mmin ℓ * α m := mul_nonneg hMmin0 (le_of_lt hα_pos)
    constructor
    · rw [div_le_div_iff₀ (mul_pos hα_pos hμ_pos) (mul_pos hα_pos htil_pos)]
      nlinarith
    · rw [div_le_div_iff₀ (mul_pos hα_pos htil_pos) (mul_pos hα_pos hμ_pos)]
      nlinarith

/-! ### Lemma 6B: Single-Pass Coordinate-Wise OGD Regret & Martingale Shortfall -/

/-- Box projection onto `[0, hi]`. -/
def clipBox (hi x : ℝ) : ℝ := max 0 (min hi x)

lemma clipBox_bounds {hi : ℝ} (hhi : 0 ≤ hi) (x : ℝ) :
    0 ≤ clipBox hi x ∧ clipBox hi x ≤ hi := by
  unfold clipBox
  exact ⟨le_max_left _ _, max_le hhi (min_le_left _ _)⟩

lemma clipBox_nonexpansive {hi z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ hi) (y : ℝ) :
    (clipBox hi y - z) ^ 2 ≤ (y - z) ^ 2 := by
  unfold clipBox
  by_cases hy0 : y ≤ 0
  · have hmin : min hi y = y := min_eq_right (by linarith)
    rw [hmin, max_eq_left hy0]
    nlinarith
  · push Not at hy0
    by_cases hyhi : hi ≤ y
    · rw [min_eq_left hyhi, max_eq_right (by linarith)]
      nlinarith
    · push Not at hyhi
      rw [min_eq_right (le_of_lt hyhi), max_eq_right (le_of_lt hy0)]

/-- Deterministic pointwise best-response canonical anchor `k*(x; ν) ∈ argmin_{k ∈ K} L(x, k; ν)`.
-/
noncomputable def bestRespAnchor {X Y A : Type*} [Fintype Y] [Nonempty Y] [Fintype A] [Nonempty A]
    {M : ℕ} (ℓ : A → Y → ℝ) (mode : RiskMode X) (f_hat : X → Y → ℝ)
    (w : Fin M → X → Y → ℝ) (α : Fin M → ℝ) (ν : Fin M → ℝ) (x : X) : Anchor A Y :=
  (Finset.exists_mem_eq_inf' Finset.univ_nonempty (pointwiseLag ℓ mode f_hat w α ν x)).choose

lemma bestRespAnchor_spec {X Y A : Type*} [Fintype Y] [Nonempty Y] [Fintype A] [Nonempty A]
    {M : ℕ} (ℓ : A → Y → ℝ) (mode : RiskMode X) (f_hat : X → Y → ℝ)
    (w : Fin M → X → Y → ℝ) (α : Fin M → ℝ) (ν : Fin M → ℝ) (x : X) :
    pointwiseLag ℓ mode f_hat w α ν x (bestRespAnchor ℓ mode f_hat w α ν x) =
      Finset.univ.inf' Finset.univ_nonempty (pointwiseLag ℓ mode f_hat w α ν x) :=
  (Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (pointwiseLag ℓ mode f_hat w α ν x)).choose_spec.2.symm

/-- Stochastic dual subgradient `g_m(x, k) = b_hat_m(x) - c_hat_m(x, S_k) ∈ [-α_m, 1 - α_m]`. -/
noncomputable def ogdSubgrad {X Y A : Type*} [Fintype Y] {M : ℕ}
    (ℓ : A → Y → ℝ) (f_hat : X → Y → ℝ) (w : Fin M → X → Y → ℝ)
    (α : Fin M → ℝ) (x : X) (k : Anchor A Y) (m : Fin M) : ℝ :=
  targetRHS f_hat w α m x - covWeight f_hat w m x (sublevelSet ℓ k)

lemma ogdSubgrad_abs_le_one {X Y A : Type*} [Fintype Y] {M : ℕ}
    (ℓ : A → Y → ℝ) {f_hat : X → Y → ℝ} (hfhat : ∀ x, IsProbDist (f_hat x))
    {w : Fin M → X → Y → ℝ} (hw : ∀ m x y, 0 ≤ w m x y ∧ w m x y ≤ 1)
    {α : Fin M → ℝ} (hα : ∀ m, 0 ≤ α m ∧ α m ≤ 1) (x : X) (k : Anchor A Y) (m : Fin M) :
    |ogdSubgrad ℓ f_hat w α x k m| ≤ 1 := by
  unfold ogdSubgrad targetRHS covWeight
  have hc0 : 0 ≤ ∑ y ∈ sublevelSet ℓ k, w m x y * f_hat x y :=
    Finset.sum_nonneg fun y _ => mul_nonneg (hw m x y).1 ((hfhat x).1 y)
  have hc_le_tot : ∑ y ∈ sublevelSet ℓ k, w m x y * f_hat x y ≤ ∑ y : Y, w m x y * f_hat x y :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ =>
      mul_nonneg (hw m x y).1 ((hfhat x).1 y)
  have htot_le1 : ∑ y : Y, w m x y * f_hat x y ≤ 1 := by
    calc
      ∑ y : Y, w m x y * f_hat x y ≤ ∑ y : Y, 1 * f_hat x y :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hw m x y).2 ((hfhat x).1 y)
      _ = 1 := by simp [(hfhat x).2]
  rw [abs_le]
  constructor <;> nlinarith [(hα m).1, (hα m).2]

/-- Single-pass coordinate-wise projected OGD dual iterate `ν^{(t)}` after `t` samples. -/
noncomputable def ogdDualIterate {X Y A : Type*} [Fintype Y] [Nonempty Y] [Fintype A] [Nonempty A]
    {M : ℕ} (ℓ : A → Y → ℝ) (mode : RiskMode X) (f_hat : X → Y → ℝ)
    (w : Fin M → X → Y → ℝ) (α : Fin M → ℝ) (B : Fin M → ℝ) (T : ℕ) :
    ∀ t : ℕ, (Fin t → X) → (Fin M → ℝ)
  | 0, _ => 0
  | t + 1, hist =>
    let ν := ogdDualIterate ℓ mode f_hat w α B T t (Fin.init hist)
    let x := hist (Fin.last t)
    let k := bestRespAnchor ℓ mode f_hat w α ν x
    fun m => clipBox (2 * B m) (ν m + (2 * B m / Real.sqrt (T : ℝ)) * ogdSubgrad ℓ f_hat w α x k m)

lemma ogdDualIterate_bounds {X Y A : Type*} [Fintype Y] [Nonempty Y] [Fintype A] [Nonempty A]
    {M : ℕ} (ℓ : A → Y → ℝ) (mode : RiskMode X) (f_hat : X → Y → ℝ)
    (w : Fin M → X → Y → ℝ) (α : Fin M → ℝ) {B : Fin M → ℝ} (hB : ∀ m, 0 ≤ B m) (T : ℕ) :
    ∀ (t : ℕ) (hist : Fin t → X) (m : Fin M),
      0 ≤ ogdDualIterate ℓ mode f_hat w α B T t hist m ∧
      ogdDualIterate ℓ mode f_hat w α B T t hist m ≤ 2 * B m
  | 0, _, m => by simp only [ogdDualIterate, Pi.zero_apply]; exact ⟨le_rfl, by linarith [hB m]⟩
  | t + 1, hist, m => clipBox_bounds (by linarith [hB m]) _

/-- Uniform-mixture anchor selector `κ_{OPD}(x, t) = k^{(t)}(x)` over `t ∈ Fin T`. -/
noncomputable def ogdAnchorMap {X Y A : Type*} [Fintype Y] [Nonempty Y] [Fintype A] [Nonempty A]
    {M T : ℕ} (ℓ : A → Y → ℝ) (mode : RiskMode X) (f_hat : X → Y → ℝ)
    (w : Fin M → X → Y → ℝ) (α : Fin M → ℝ) (B : Fin M → ℝ)
    (X_seq : Fin T → X) (x : X) (t : Fin T) : Anchor A Y :=
  bestRespAnchor ℓ mode f_hat w α
    (ogdDualIterate ℓ mode f_hat w α B T t.val (takePrefix X_seq t.val (le_of_lt t.isLt))) x

/-- Uniform distribution `1/T` on `Fin T`. -/
noncomputable def uniformFin (T : ℕ) : Fin T → ℝ := fun _ => 1 / (T : ℝ)

lemma isProbDist_uniformFin {T : ℕ} (hT : 0 < T) : IsProbDist (uniformFin T) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  refine ⟨fun _ => by unfold uniformFin; positivity, ?_⟩
  unfold uniformFin
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hT0 : (T : ℝ) ≠ 0 := ne_of_gt hTpos
  field_simp

/-- Trained OPD uniform-mixture anchor kernel `π_bar = (1/T) ∑_{t=1}^T δ_{k^{(t)}}`. -/
noncomputable def ogdKernel {X Y A : Type*} [Fintype Y] [Nonempty Y] [Fintype A] [Nonempty A]
    [DecidableEq Y] [DecidableEq A] {M T : ℕ}
    (ℓ : A → Y → ℝ) (mode : RiskMode X) (f_hat : X → Y → ℝ)
    (w : Fin M → X → Y → ℝ) (α : Fin M → ℝ) (B : Fin M → ℝ)
    (X_seq : Fin T → X) : X → Anchor A Y → ℝ :=
  inducedKernel (ogdAnchorMap ℓ mode f_hat w α B X_seq) (uniformFin T)

/-- Deterministic coordinate-wise OGD telescoping regret bound: `≤ 2 S_B / √T`. -/
lemma ogd_telescoping_regret {X Y A : Type*} [Fintype Y] [Nonempty Y] [Fintype A] [Nonempty A]
    {M T : ℕ} (hT : 0 < T)
    (ℓ : A → Y → ℝ) (mode : RiskMode X)
    {f_hat : X → Y → ℝ} (hfhat : ∀ x, IsProbDist (f_hat x))
    {w : Fin M → X → Y → ℝ} (hw : ∀ m x y, 0 ≤ w m x y ∧ w m x y ≤ 1)
    {α : Fin M → ℝ} (hα : ∀ m, 0 ≤ α m ∧ α m ≤ 1)
    {B : Fin M → ℝ} (hB : ∀ m, 0 ≤ B m)
    (X_seq : Fin T → X) {ν : Fin M → ℝ} (hν : ∀ m, 0 ≤ ν m ∧ ν m ≤ 2 * B m) :
    (1 / (T : ℝ)) * ∑ t : Fin T, ∑ m : Fin M,
      (ν m - ogdDualIterate ℓ mode f_hat w α B T t.val (takePrefix X_seq t.val (le_of_lt t.isLt))
        m) *
        ogdSubgrad ℓ f_hat w α (X_seq t) (ogdAnchorMap ℓ mode f_hat w α B X_seq (X_seq t) t) m ≤
      2 * (∑ m : Fin M, B m) / Real.sqrt (T : ℝ) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hsqT : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hTpos
  rw [Finset.sum_comm, Finset.mul_sum]
  have hrhs_split : 2 * (∑ m : Fin M, B m) / Real.sqrt (T : ℝ) =
      ∑ m : Fin M, 2 * B m * (Real.sqrt (T : ℝ))⁻¹ := by
    rw [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  rw [hrhs_split]
  refine Finset.sum_le_sum fun m _ => ?_
  by_cases hBm0 : B m = 0
  · have hνm0 : ν m = 0 := by linarith [(hν m).1, (hν m).2]
    have hzero : ∀ t : Fin T,
        ogdDualIterate ℓ mode f_hat w α B T t.val (takePrefix X_seq t.val (le_of_lt t.isLt)) m =
          0 := by
      intro t
      have hb :=
        ogdDualIterate_bounds ℓ mode f_hat w α hB T t.val
        (takePrefix X_seq t.val (le_of_lt t.isLt)) m
      linarith
    simp [hνm0, hzero, hBm0]
  · have hBm_pos : 0 < B m := lt_of_le_of_ne (hB m) (Ne.symm hBm0)
    set γ : ℝ := 2 * B m / Real.sqrt (T : ℝ)
    have hγ_pos : 0 < γ := div_pos (by linarith) hsqT
    -- Define sequence a k = (ν m - ν^{(k)} m)^2 for k ≤ T
    let a : Fin (T + 1) → ℝ := fun k =>
      (ν m - ogdDualIterate ℓ mode f_hat w α B T k.val
        (takePrefix X_seq k.val (Nat.le_of_lt_succ k.isLt)) m) ^ 2
    have hstep : ∀ t : Fin T,
        2 * γ * (ν m -
          ogdDualIterate ℓ mode f_hat w α B T t.val (takePrefix X_seq t.val (le_of_lt t.isLt)) m) *
          ogdSubgrad ℓ f_hat w α (X_seq t) (ogdAnchorMap ℓ mode f_hat w α B X_seq (X_seq t) t) m ≤
        a t.castSucc - a t.succ + γ ^ 2 := by
      intro t
      set hist_t := takePrefix X_seq t.val (le_of_lt t.isLt)
      set hist_next := takePrefix X_seq (t.val + 1) (Nat.succ_le_of_lt t.isLt)
      have hinit : Fin.init hist_next = hist_t := by
        funext j; rfl
      have hlast : hist_next (Fin.last t.val) = X_seq t := by
        simp [hist_next, takePrefix]
      set νt := ogdDualIterate ℓ mode f_hat w α B T t.val hist_t m
      set gt :=
        ogdSubgrad ℓ f_hat w α (X_seq t) (ogdAnchorMap ℓ mode f_hat w α B X_seq (X_seq t) t) m
      have ha_next : a t.succ = (clipBox (2 * B m) (νt + γ * gt) - ν m) ^ 2 := by
        dsimp only [a, Fin.val_succ, ogdDualIterate]
        have h1 : (ν m - clipBox (2 * B m) (νt + γ * gt)) ^ 2 =
          (clipBox (2 * B m) (νt + γ * gt) - ν m) ^ 2 := by ring
        rw [← h1]
        congr 2
      have hnonexp : a t.succ ≤ (νt + γ * gt - ν m) ^ 2 := by
        rw [ha_next]
        exact clipBox_nonexpansive (hν m).1 (hν m).2 (νt + γ * gt)
      have hgt_sq : gt ^ 2 ≤ 1 := by
        have habs : |gt| ≤ 1 :=
          ogdSubgrad_abs_le_one ℓ hfhat hw hα (X_seq t)
            (ogdAnchorMap ℓ mode f_hat w α B X_seq (X_seq t) t) m
        have h1 : |gt| ^ 2 ≤ 1 ^ 2 := by nlinarith [abs_nonneg gt]
        rw [sq_abs, one_pow] at h1
        exact h1
      have ha_t : a t.castSucc = (ν m - νt) ^ 2 := rfl
      have hexp : (νt + γ * gt - ν m) ^ 2 =
        (ν m - νt) ^ 2 - 2 * γ * (ν m - νt) * gt + γ ^ 2 * gt ^ 2 := by ring
      nlinarith [sq_nonneg γ]
    have htele : ∑ t : Fin T, (a t.castSucc - a t.succ) = a 0 - a (Fin.last T) := by
      have hsum : ∀ (N : ℕ) (f : Fin (N + 1) → ℝ),
          ∑ t : Fin N, (f t.castSucc - f t.succ) = f 0 - f (Fin.last N) := by
        intro N f
        induction N with
        | zero => simp
        | succ k ih =>
          rw [Fin.sum_univ_castSucc]
          have hih := ih (fun j => f j.castSucc)
          simp only [Fin.castSucc_zero] at hih
          have h1 : ∑ i : Fin k, (f i.castSucc.castSucc - f i.castSucc.succ) =
              ∑ i : Fin k, (f i.castSucc.castSucc - f i.succ.castSucc) := rfl
          rw [h1, hih]
          have h2 : (Fin.last k).succ = Fin.last (k + 1) := rfl
          rw [h2]
          ring
      exact hsum T a
    have hsum_bound : 2 * γ * ∑ t : Fin T,
        (ν m - ogdDualIterate ℓ mode f_hat w α B T t.val (takePrefix X_seq t.val (le_of_lt t.isLt))
          m) *
          ogdSubgrad ℓ f_hat w α (X_seq t) (ogdAnchorMap ℓ mode f_hat w α B X_seq (X_seq t) t) m ≤
        a 0 + (T : ℝ) * γ ^ 2 := by
      have h1 : 2 * γ * ∑ t : Fin T,
          (ν m - ogdDualIterate ℓ mode f_hat w α B T t.val
            (takePrefix X_seq t.val (le_of_lt t.isLt)) m) *
            ogdSubgrad ℓ f_hat w α (X_seq t) (ogdAnchorMap ℓ mode f_hat w α B X_seq (X_seq t) t) m =
          ∑ t : Fin T, 2 * γ *
            (ν m - ogdDualIterate ℓ mode f_hat w α B T t.val
              (takePrefix X_seq t.val (le_of_lt t.isLt)) m) *
              ogdSubgrad ℓ f_hat w α (X_seq t) (ogdAnchorMap ℓ mode f_hat w α B X_seq (X_seq t) t)
                m := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
      rw [h1]
      calc
        ∑ t : Fin T, 2 * γ *
            (ν m - ogdDualIterate ℓ mode f_hat w α B T t.val
              (takePrefix X_seq t.val (le_of_lt t.isLt)) m) *
              ogdSubgrad ℓ f_hat w α (X_seq t) (ogdAnchorMap ℓ mode f_hat w α B X_seq (X_seq t) t) m
          ≤ ∑ t : Fin T, (a t.castSucc - a t.succ + γ ^ 2) :=
            Finset.sum_le_sum fun t _ => hstep t
        _ = (a 0 - a (Fin.last T)) + (T : ℝ) * γ ^ 2 := by
            rw [Finset.sum_add_distrib, htele, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
        _ ≤ a 0 + (T : ℝ) * γ ^ 2 := by
            have ha_last_nn : 0 ≤ a (Fin.last T) := sq_nonneg _
            linarith
    have ha0_le : a 0 ≤ 4 * (B m) ^ 2 := by
      have ha0_eq : a 0 = (ν m) ^ 2 := by simp [a, ogdDualIterate]
      rw [ha0_eq]
      nlinarith [(hν m).1, (hν m).2]
    have hfinal : 2 * γ * (T : ℝ) * ((1 / (T : ℝ)) * ∑ t : Fin T,
        (ν m - ogdDualIterate ℓ mode f_hat w α B T t.val (takePrefix X_seq t.val (le_of_lt t.isLt))
          m) *
          ogdSubgrad ℓ f_hat w α (X_seq t) (ogdAnchorMap ℓ mode f_hat w α B X_seq (X_seq t) t) m) ≤
        2 * γ * (T : ℝ) * (2 * B m * (Real.sqrt (T : ℝ))⁻¹) := by
      have hT0 : (T : ℝ) ≠ 0 := ne_of_gt hTpos
      have hsq0 : Real.sqrt (T : ℝ) ≠ 0 := ne_of_gt hsqT
      have hsq2 : (Real.sqrt (T : ℝ)) ^ 2 = (T : ℝ) := Real.sq_sqrt (le_of_lt hTpos)
      have hlhs_eq : 2 * γ * (T : ℝ) * ((1 / (T : ℝ)) * ∑ t : Fin T,
          (ν m - ogdDualIterate ℓ mode f_hat w α B T t.val
            (takePrefix X_seq t.val (le_of_lt t.isLt)) m) *
            ogdSubgrad ℓ f_hat w α (X_seq t) (ogdAnchorMap ℓ mode f_hat w α B X_seq (X_seq t) t) m)
              =
          2 * γ * ∑ t : Fin T,
            (ν m - ogdDualIterate ℓ mode f_hat w α B T t.val
              (takePrefix X_seq t.val (le_of_lt t.isLt)) m) *
              ogdSubgrad ℓ f_hat w α (X_seq t) (ogdAnchorMap ℓ mode f_hat w α B X_seq (X_seq t) t)
                m := by
        field_simp
      have hrhs_eq : 2 * γ * (T : ℝ) * (2 * B m * (Real.sqrt (T : ℝ))⁻¹) =
          4 * (B m) ^ 2 + (T : ℝ) * γ ^ 2 := by
        dsimp only [γ]
        field_simp
        nlinarith [hsq2]
      linarith
    exact le_of_mul_le_mul_left hfinal (mul_pos (by positivity) hTpos)


end SolveAll.GroupLabelConditionalROCP

end

end Papers.group_rocp
